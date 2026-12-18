module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import OAI.Grouped.G005
public import OAI.Compact.P002
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import OAI.Grouped.G002
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Div
public import OAI.Compact.P013
public import OAI.Compact.P004
public import OAI.Grouped.G004
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Nat.Size
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.Tactic.Ring
public import Mathlib.RingTheory.Polynomial.Ideal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section

-- ORIGINAL MODULE OAI.Fused.B0108x10
section


-- SOURCE OAI.Computability.BorderVNP.BranchSpecialization
section
/-!
# Preserving a rational row relation in small prime characteristic

The coefficient matrix in Lemma 9.1 of *An explicit VNP family requires
superpolynomial border circuit size over every field* has many more columns
than rows. A maximal minor of the original matrix preserves the rank on
reduction. Since adjoining the target row did not increase the rational rank,
it cannot increase the rank modulo the chosen prime either.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Specialization

open Set VPVNP VPVNP.CertificateReduction VPVNP.Crossing VPVNP.RankQuery

private theorem cast_augment {n m : ℕ} (R : Type*) [CommRing R]
    (M : Matrix (Fin n) (Fin m) ℤ) (v : Fin m → ℤ) :
    castMatrix R (augment M v) = augment (castMatrix R M) (fun j => (v j : R)) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

/-- Any prime preserving a maximal minor of the coefficient matrix preserves
membership of the target in its row span. -/
theorem rowSpan_of_not_dvd_minor {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ)
    (v : Fin m → ℤ)
    (hv : (fun j => (v j : ℚ)) ∈ Submodule.span ℚ (range (castMatrix ℚ M).row))
    (I : powersetCard (Fin n) (castMatrix ℚ M).rank)
    (J : powersetCard (Fin m) (castMatrix ℚ M).rank)
    (p : ℕ) [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ compound _ M I J) :
    (fun j => (v j : ZMod p)) ∈ Submodule.span (ZMod p) (range (castMatrix (ZMod p) M).row) := by
  have hr : (castMatrix ℚ (augment M v)).rank ≤ (castMatrix ℚ M).rank := by
    rw [cast_augment, ← not_lt, rank_lt_augment_iff]
    exact not_not_intro hv
  have hn : compound _ (castMatrix (ZMod p) M) I J ≠ 0 := by
    rw [cast_compound]
    exact fun h => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hle : (castMatrix ℚ M).rank ≤ (castMatrix (ZMod p) M).rank :=
    le_of_not_gt (fun hlt => hn (compound_eq_zero_of_rank_lt _ hlt I J))
  by_contra h
  have hlt := (rank_lt_augment_iff _ _).mpr h
  rw [← cast_augment] at hlt
  exact hlt.not_ge ((rank_mod_le_rat (augment M v) p).trans (hr.trans hle))

private theorem prime_size {a b e q p : ℕ} (hq : q ≤ 2 ^ a)
    (hp : p ≤ 2 * ((a+b)*q + e + 2)^2) :
    p ≤ 2 ^ (2*(a + Nat.clog 2 (a+b+e+2)) + 1) := by
  have hbase : (a+b)*q + e + 2 ≤ 2 ^ (a + Nat.clog 2 (a+b+e+2)) := calc
    (a+b)*q + e + 2 ≤ (a+b)*2^a + (e+2)*2^a := by
      have h := Nat.mul_le_mul_left (a+b) hq
      have h' := Nat.le_mul_of_pos_right (e+2) (by positivity : 0 < 2^a)
      omega
    _ = (a+b+e+2)*2^a := by ring
    _ ≤ 2 ^ Nat.clog 2 (a+b+e+2) * 2^a :=
      Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ = _ := by rw [← pow_add, Nat.add_comm]
  refine hp.trans ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbase 2)).trans ?_)
  rw [← pow_mul, Nat.mul_comm (a + _), pow_succ, Nat.mul_comm]

private theorem good_prime_fin {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ)
    (v : Fin m → ℤ) (exclusion : ℤ) (a b e : ℕ)
    (hn : n ≤ 2 ^ a) (hM : ∀ i j, (M i j).natAbs ≤ 2 ^ b)
    (hex : exclusion ≠ 0) (he : exclusion.natAbs ≤ 2 ^ e)
    (hv : (fun j => (v j : ℚ)) ∈ Submodule.span ℚ (range (castMatrix ℚ M).row)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ (2*(a + Nat.clog 2 (a+b+e+2)) + 1) ∧
      ¬ (p : ℤ) ∣ exclusion ∧
      (fun j => (v j : ZMod p)) ∈ Submodule.span (ZMod p) (range (castMatrix (ZMod p) M).row) := by
  let N := castMatrix ℚ M
  let q := N.rank
  have hq : q ≤ 2 ^ a := (by simpa [q] using N.rank_le_card_height : q ≤ n).trans hn
  obtain ⟨I, hI, _⟩ := exists_isolatedBasis ℚ N.row N.rank_eq_finrank_span_row
  obtain ⟨J, hJ, _⟩ := exists_isolatedBasis ℚ N.col N.rank_eq_finrank_span_cols
  have hIJ := (compound_ne_zero_iff N rfl I J).mpr ⟨hI, hJ⟩
  let D := compound q M I J
  have hD : D ≠ 0 := by
    intro h
    apply hIJ
    rw [cast_compound]
    change (D : ℚ) = 0
    rw [h, Int.cast_zero]
  have hsize : D.natAbs ≤ 2 ^ ((a+b)*q) := calc
    D.natAbs ≤ q.factorial * (2 ^ b)^q := natAbs_compound_le M _ hM I J
    _ ≤ (2 ^ a)^q * (2 ^ b)^q :=
      Nat.mul_le_mul_right _ (q.factorial_le_pow.trans (Nat.pow_le_pow_left hq q))
    _ = 2 ^ ((a+b)*q) := by rw [← mul_pow, ← pow_add, pow_mul]
  have hprod : (D * exclusion).natAbs ≤ 2 ^ ((a+b)*q + e) := by
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul hsize he
  obtain ⟨p, hp, hbound, havoid⟩ :=
    exists_small_prime_not_dvd_int (mul_ne_zero hD hex) hprod
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨p, hp, prime_size hq hbound, fun h => havoid (dvd_mul_of_dvd_right h _),
    rowSpan_of_not_dvd_minor M v hv I J p (fun h => havoid (dvd_mul_of_dvd_left h _))⟩

private theorem rowSpan_reindex {K I J I' J' : Type*} [Field K]
    (M : Matrix I J K) (v : J → K) (rows : I' ≃ I) (cols : J' ≃ J) :
    v ∘ cols ∈ Submodule.span K (range (M.submatrix rows cols).row) ↔
      v ∈ Submodule.span K (range M.row) := by
  let E := LinearEquiv.funCongrLeft K K cols
  change E v ∈ Submodule.span K (range ((E ∘ M.row) ∘ rows)) ↔ _
  rw [rows.surjective.range_comp, range_comp]
  change E v ∈ Submodule.span K (E.toLinearMap '' range M.row) ↔ _
  rw [← Submodule.map_span]
  constructor
  · rintro ⟨w, hw, he⟩
    exact E.injective he ▸ hw
  · exact fun hv => ⟨v, hv, rfl⟩

/-- Row relations survive scalar extension along any ring homomorphism. -/
theorem rowSpan_map {I J R S : Type*} [Fintype I] [CommRing R] [CommRing S]
    (M : Matrix I J R) (v : J → R) (f : R →+* S)
    (hv : v ∈ Submodule.span R (range M.row)) :
    f ∘ v ∈ Submodule.span S (range (M.map f).row) := by
  rw [← range_vecMulLinear] at hv ⊢
  obtain ⟨w, rfl⟩ := hv
  refine ⟨f ∘ w, ?_⟩
  funext j
  simp [Matrix.vecMul, dotProduct, Matrix.map_apply]

/-- With at most `2^a` rows, `b` bits per entry and a fixed exclusion integer
of absolute value at most `2^e`, one prime of the displayed size preserves
the target row relation over every field of that characteristic. -/
theorem exists_bounded_rowSpan_prime {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℤ) (v : J → ℤ) (exclusion : ℤ) (a b e : ℕ)
    (hn : Fintype.card I ≤ 2 ^ a) (hM : ∀ i j, (M i j).natAbs ≤ 2 ^ b)
    (hex : exclusion ≠ 0) (he : exclusion.natAbs ≤ 2 ^ e)
    (hv : (fun j => (v j : ℚ)) ∈ Submodule.span ℚ (range (M.map (Int.castRingHom ℚ)).row)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ (2*(a + Nat.clog 2 (a+b+e+2)) + 1) ∧
      ¬ (p : ℤ) ∣ exclusion ∧ ∀ (K : Type*) [Field K] [CharP K p],
      (fun j => (v j : K)) ∈ Submodule.span K (range (M.map (Int.castRingHom K)).row) := by
  classical
  let rows := (Fintype.equivFin I).symm
  let cols := (Fintype.equivFin J).symm
  obtain ⟨p, hp, hsize, hnot, hm⟩ := good_prime_fin (M.submatrix rows cols) (v ∘ cols)
    exclusion a b e hn (fun i j => hM _ _) hex he
    ((rowSpan_reindex (M.map (Int.castRingHom ℚ)) (fun j => (v j : ℚ)) rows cols).mpr hv)
  refine ⟨p, hp, hsize, hnot, ?_⟩
  intro K _ _
  let : Fact p.Prime := ⟨hp⟩
  have h := (rowSpan_reindex (M.map (Int.castRingHom (ZMod p))) (fun j => (v j : ZMod p))
    rows cols).mp hm
  have hh := rowSpan_map _ _ (ZMod.castHom (dvd_refl p) K) h
  simpa only [Function.comp_def, map_intCast, Int.coe_castRingHom,
    Matrix.map, Matrix.of_apply] using hh

end Specialization

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchPoleMinor
section
/-! # A bounded polynomial vanishing on finite rank jumps

The maximal minors of an augmented Macaulay matrix need not be recorded. We only use
one of them to find a maximal-rank specialization away from the finite zero fiber.
A minor of the original matrix at that specialization then vanishes at every point of
the fiber and has explicit bidegree bounds in the original coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Polynomial VPVNP.Crossing VPVNP.RankQuery

private theorem exists_full_minor {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (M : Matrix I J K) : ∃ (rows : Fin M.rank → I) (cols : Fin M.rank → J),
      (M.submatrix rows cols).det ≠ 0 := by
  classical
  let e := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  let A := M.submatrix e f
  have hr : A.rank = M.rank := Matrix.rank_submatrix _ _ _
  obtain ⟨U, hu, _⟩ := exists_isolatedBasis K A.row (hr.symm.trans A.rank_eq_finrank_span_row)
  obtain ⟨V, hv, _⟩ := exists_isolatedBasis K A.col (hr.symm.trans A.rank_eq_finrank_span_cols)
  exact ⟨e ∘ Set.powersetCard.ofFinEmbEquiv.symm U, f ∘ Set.powersetCard.ofFinEmbEquiv.symm V,
    (compound_ne_zero_iff A hr U V).mpr ⟨hu, hv⟩⟩

private theorem rank_ge_of_minor {K I J : Type*} [Field K] [Fintype J]
    (M : Matrix I J K) {r : ℕ} (rows : Fin r → I) (cols : Fin r → J)
    (hn : (M.submatrix rows cols).det ≠ 0) : r ≤ M.rank := by
  have he := M.rank_submatrix_le rows cols
  rwa [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at he

private theorem exists_max_rank_away {K I J : Type*} [Field K] [Infinite K] [Fintype I] [Fintype J]
    (M : Matrix I J (Polynomial K)) (S : Set K) (hS : S.Finite) :
    ∃ a ∉ S, ∀ b, (M.map (Polynomial.eval b)).rank ≤ (M.map (Polynomial.eval a)).rank := by
  classical
  let ρ (a : K) := (M.map (Polynomial.eval a)).rank
  have hb : BddAbove (Set.range ρ) :=
    ⟨Fintype.card J, fun _ ⟨a, ha⟩ ↦ ha ▸ (M.map (Polynomial.eval a)).rank_le_card_width⟩
  obtain ⟨a₀, ha₀⟩ := Nat.sSup_mem (Set.range_nonempty ρ) hb
  have hmax (b : K) : ρ b ≤ ρ a₀ := ha₀ ▸ le_csSup hb (Set.mem_range_self b)
  obtain ⟨rows, cols, hn⟩ := exists_full_minor (M.map (Polynomial.eval a₀))
  let D := (M.submatrix rows cols).det
  have he (a : K) : D.eval a = ((M.map (Polynomial.eval a)).submatrix rows cols).det :=
    (Polynomial.evalRingHom a).map_det _
  have hD : D ≠ 0 := by
    intro hz
    apply hn
    rw [← he, hz, Polynomial.eval_zero]
  have hfin := hS.union (Polynomial.finite_setOfPred_isRoot hD)
  obtain ⟨a, ha⟩ := hfin.exists_notMem
  have has : a ∉ S := fun h ↦ ha (Or.inl h)
  have hd : D.eval a ≠ 0 := fun h ↦ ha (Or.inr h)
  refine ⟨a, has, fun b ↦ (hmax b).trans ?_⟩
  exact rank_ge_of_minor _ rows cols ((he a) ▸ hd)

/-- A finite strict rank-jump locus over the generic coefficient field is annihilated by
a nonzero determinant in the original parameter and value indeterminates. -/
theorem rank_jump_eliminant {K L I I' J : Type*} [Field K] [Field L] [Infinite L]
    [Fintype I] [Fintype I'] [Fintype J] (φ : Polynomial K →+* L)
    (M : Matrix I J (Polynomial (Polynomial K))) (N : Matrix I' J (Polynomial (Polynomial K)))
    {e : ℕ} (hw : ∀ i j, (M i j).natDegree ≤ 1)
    (ht : ∀ i j k, ((M i j).coeff k).natDegree ≤ e)
    (hfin : {a : L | (M.map (Polynomial.eval₂RingHom φ a)).rank <
      (N.map (Polynomial.eval₂RingHom φ a)).rank}.Finite) :
    ∃ D : Polynomial (Polynomial K), D ≠ 0 ∧ D.natDegree ≤ Fintype.card J ∧
      (∀ k, (D.coeff k).natDegree ≤ Fintype.card J * e) ∧
      ∀ a : L, (M.map (Polynomial.eval₂RingHom φ a)).rank <
        (N.map (Polynomial.eval₂RingHom φ a)).rank → D.eval₂ φ a = 0 := by
  classical
  let S := {a : L | (M.map (Polynomial.eval₂RingHom φ a)).rank <
    (N.map (Polynomial.eval₂RingHom φ a)).rank}
  let N' := N.map (Polynomial.map φ)
  have hN (a : L) : N'.map (Polynomial.eval a) = N.map (Polynomial.eval₂RingHom φ a) := by
    ext i j
    exact Polynomial.eval_map φ a
  obtain ⟨a, ha, hmax⟩ := exists_max_rank_away N' S hfin
  simp_rw [hN] at hmax
  let A := M.map (Polynomial.eval₂RingHom φ a)
  obtain ⟨rows, cols, hn⟩ := exists_full_minor A
  let T := M.submatrix rows cols
  let D := T.det
  have he (w : L) : D.eval₂ φ w =
      ((M.map (Polynomial.eval₂RingHom φ w)).submatrix rows cols).det :=
    (Polynomial.eval₂RingHom φ w).map_det _
  have hD : D ≠ 0 := by
    intro hz
    apply hn
    rw [← he, hz, Polynomial.eval₂_zero]
  refine ⟨D, hD, ?_, ?_, ?_⟩
  · exact (natDegree_det_le T (fun i j ↦ hw (rows i) (cols j))).trans
      (by simpa using A.rank_le_card_width)
  · exact fun k ↦ (coeff_natDegree_det_le T (fun i j ↦ ht (rows i) (cols j)) k).trans
      (Nat.mul_le_mul_right _ A.rank_le_card_width)
  · intro w hw'
    by_contra hn'
    have hle := rank_ge_of_minor (M.map (Polynomial.eval₂RingHom φ w)) rows cols ((he w) ▸ hn')
    exact ha (lt_of_le_of_lt hle (hw'.trans_le (hmax w)))

end Branch

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.LinearNormalizationStep
section


/-!
# A linear shear eliminating one generator

Given a relation on generators `g₀,…,gₙ`, choose a direction where the
highest homogeneous component of the relation is nonzero. Its restriction to
a line through the sheared generators gives an integral equation. Each original
generator is then integral over the algebra of the `n` sheared generators.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

open MvPolynomial

private theorem aeval_line {K B A I : Type*} [CommSemiring K] [CommSemiring B] [CommSemiring A]
    [Algebra K B] [Algebra K A] [Algebra B A] [IsScalarTower K B A]
    (p : MvPolynomial I K) (h : I → B) (v : I → K) (x : A) :
    Polynomial.aeval x (line p h v) =
      aeval (fun i => algebraMap B A (h i) + v i • x) p := by
  let f : Polynomial B →ₐ[K] A := (Polynomial.aeval x).restrictScalars K
  change f (aeval _ p) = _
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun z : I → A => aeval z p)
  funext i
  simp [f, Algebra.smul_def, ← IsScalarTower.algebraMap_apply K B A]

/-- A nontrivial polynomial relation permits removing one generator by a linear
change of coordinates, with an integral extension of the resulting algebra. -/
theorem exists_integral_shear {K A : Type*} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {n : ℕ} (g : Fin (n + 1) → A)
    (hg : ¬ Function.Injective (aeval g : MvPolynomial (Fin (n + 1)) K →ₐ[K] A)) :
    ∃ v : Fin n → K, ∀ i : Fin (n + 1),
      IsIntegral (Algebra.adjoin K (Set.range (fun j : Fin n => g j.succ - v j • g 0))) (g i) := by
  classical
  rcases subsingleton_or_nontrivial A with hs | hs
  · refine ⟨0, fun i => ?_⟩
    rw [Subsingleton.elim (g i) 0]
    exact isIntegral_zero
  rw [injective_iff_map_eq_zero] at hg
  push Not at hg
  obtain ⟨p, hp, hne⟩ := hg
  obtain ⟨v, hv, htop⟩ := exists_direction hne
  let w (j : Fin n) := v j.succ * (v 0)⁻¹
  let sh (j : Fin n) := g j.succ - w j • g 0
  let B := Algebra.adjoin K (Set.range sh)
  let h : Fin (n + 1) → B :=
    Fin.cons 0 (fun j => ⟨sh j, Algebra.subset_adjoin ⟨j, rfl⟩⟩)
  let x := (v 0)⁻¹ • g 0
  have coords (i : Fin (n + 1)) : algebraMap B A (h i) + v i • x = g i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0 : A) + v 0 • ((v 0)⁻¹ • g 0) = g 0
      simp [smul_smul, hv]
    · change sh j + v j.succ • ((v 0)⁻¹ • g 0) = g j.succ
      simp [sh, w, smul_smul]
  have hroot : Polynomial.aeval x (line p h v) = 0 := by
    rw [aeval_line, funext coords]
    exact hp
  have hx : IsIntegral B x := isIntegral_of_line_root p h v x htop hroot
  refine ⟨w, fun i => ?_⟩
  change IsIntegral B (g i)
  rw [← coords i]
  exact isIntegral_algebraMap.add (hx.smul (v i))

end LinearNormalization

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurvePoleBound
section


/-!
# The uniform pole bound for residue tests

In §10.2 the function `w` is the ratio of a box monomial by the Jacobian.
A bounded bivariate eliminant for each such ratio and the coordinate
eliminants give the required pole bound in the actual completion of the
arithmetic branch. Multiplication by the finite-field basis coefficient
and by the differential of the deformation parameter preserves the bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open HahnSeries

/-- The derivative of a positive-order Laurent series is regular. -/
theorem derivative_regular {κ : Type*} [Field κ] (τ : LaurentSeries κ) (hτ : 0 < τ.order) :
    0 ≤ (LaurentSeries.derivative κ τ).order := by
  obtain h | h := eq_or_ne (LaurentSeries.derivative κ τ) 0
  · simp [h]
  · apply (le_order_iff_forall h).mpr
    intro i hi
    rw [Residue.laurentDerivative_coeff, coeff_eq_zero_of_lt_order (by omega : i + 1 < τ.order),
      mul_zero]

/-- If the function part of a residue test has order at least `-B`, the full
differential has the same lower bound after multiplying by the basis
coefficient and by `dt/ds`. -/
theorem order_bound_of_test_differential {E κ : Type*} [Field E] [Finite E] [Field κ]
    (φ : E →+* LaurentSeries κ) (b : E) (τ w : LaurentSeries κ) (hτ : 0 < τ.order)
    (B : ℕ) (hw : -(B : ℤ) ≤ w.order) :
    -(B : ℤ) ≤ (φ b * w * LaurentSeries.derivative κ τ).order := by
  by_cases hb : b = 0
  · simp [hb]
  by_cases hz : w = 0
  · simp [hz]
  by_cases hd : LaurentSeries.derivative κ τ = 0
  · simp [hd]
  have hφ := (map_ne_zero_iff _ φ.injective).mpr hb
  rw [order_mul (mul_ne_zero hφ hz) hd, order_mul hφ hz, order_finite_scalar φ b hb, zero_add]
  exact hw.trans (le_add_of_nonneg_right (derivative_regular τ hτ))

/-- A bounded bivariate relation for a test ratio and the coordinate
eliminants give the pole budget `D * C ^ h` on the completed branch. -/
theorem completed_eliminant_pole_bound {E L σ : Type*} [Field E] [Finite E] [Field L]
    [Algebra (Polynomial E) L] [Algebra (FractionRing (Polynomial E)) L]
    [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) L] [Fintype σ]
    (V : ValuationSubring L) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
    [CharP V p] [CharP (IsLocalRing.ResidueField V) p] [Finite (IsLocalRing.ResidueField V)]
    (s : V) (hs : Irreducible s) (ht : algebraMap (Polynomial E) L Polynomial.X ∈ V.nonunits)
    (x : σ → L) (R : σ → Polynomial (Polynomial E))
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (hne : ∀ i, R i ≠ 0) (hroot : ∀ i,
      Polynomial.aeval (x i) ((R i).map (algebraMap (Polynomial E) (FractionRing (Polynomial E)))) = 0)
    (C : ℕ) (hC : ∀ i, (R i).natDegree ≤ C)
    (Q : Polynomial (Polynomial E)) (hQ : Q ≠ 0) (D : ℕ)
    (hD : ∀ j ∈ Q.support, (Q.coeff j).natDegree ≤ D)
    (w : L) (hw : Q.eval₂ (algebraMap (Polynomial E) L) w = 0) :
    -((D * C ^ Fintype.card σ : ℕ) : ℤ) ≤
      (Residue.branchLaurentExpansion p s hs L w).order := by
  obtain ⟨fin, hdeg⟩ := finrank_le_of_bivariate_eliminants x R hgen hne hroot C hC
  let f := Residue.branchLaurentExpansion p s hs L
  let τ := f (algebraMap (Polynomial E) L Polynomial.X)
  let φ := (f.comp (algebraMap (Polynomial E) L)).comp Polynomial.C
  have ev : f.comp (algebraMap (Polynomial E) L) = Polynomial.eval₂RingHom φ τ :=
    Polynomial.ringHom_ext (fun a => (Polynomial.eval₂_C φ τ).symm) (Polynomial.eval₂_X φ τ).symm
  obtain ⟨hpos, hram⟩ := completed_order_le_degree V p s hs ht
  have hz : Q.eval₂ (Polynomial.eval₂RingHom φ τ) (f w) = 0 := by
    rw [← ev, ← Polynomial.hom_eval₂, hw, map_zero]
  have hp := order_bound_of_eliminant φ τ (f w) hpos Q hQ D hD hz
  apply le_trans _ hp
  have ht' : τ.order ≤ (C ^ Fintype.card σ : ℕ) := hram.trans (by exact_mod_cast hdeg)
  push_cast
  simpa only [neg_mul, Nat.cast_pow] using neg_le_neg (mul_le_mul_of_nonneg_left ht' (Int.natCast_nonneg D))

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.MacaulayReduction
section


/-!
# Prime-characteristic descent of the label equations

Section 8.2 applies prime reduction to the Macaulay matrix of all monomial
multiples of the integer equations. A characteristic-zero solution excludes the
row of one from its rational row space. The finite matrix argument supplies a
prime of controlled bit length with the same exclusion. Given the uniform
effective weak Nullstellensatz multiplier bound, the reduced equations then
have a common zero over the algebraic closure of that prime field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CertificateReduction

open MvPolynomial RadicalCertificate

variable {t : ℕ} {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Base change commutes with the entire bounded Macaulay matrix. -/
theorem macaulayMatrix_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (F : ι → MvPolynomial (Fin t) R) (H D : ℕ) :
    macaulayMatrix (fun i => map φ (F i)) H D = (macaulayMatrix F H D).map φ := by
  ext ⟨i, a⟩ j
  change (monomial a.val 1 * map φ (F i)).coeff j.val = φ ((monomial a.val 1 * F i).coeff j.val)
  rw [← coeff_map, map_mul, map_monomial, φ.map_one]

private theorem coefficientRow_one_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (D : ℕ) : (fun j : BoundedMonomial t D =>
      φ ((coefficientRow D (1 : MvPolynomial (Fin t) R)) j)) =
      coefficientRow D (1 : MvPolynomial (Fin t) S) := by
  funext j
  change φ ((1 : MvPolynomial (Fin t) R).coeff j.val) = _
  rw [← coeff_map, map_one]
  rfl

private theorem totalDegree_map_le {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : MvPolynomial (Fin t) R) : (map φ f).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (support_map_subset φ f)

/-- At the selected prime the constant polynomial one has no certificate with
multiplier degree at most `H`. This matrix statement needs no effective
Nullstellensatz hypothesis. -/
theorem exists_prime_one_notMem {K : Type*} [Field K] [CharZero K]
    (F : ι → MvPolynomial (Fin t) ℤ) (H d b : ℕ)
    (hdeg : ∀ i, (F i).totalDegree ≤ d) (hcoeff : ∀ i a, ((F i).coeff a).natAbs ≤ 2 ^ b)
    (x : Fin t → K) (hx : ∀ i, eval₂ (Int.castRingHom K) x (F i) = 0) :
    let a := Nat.clog 2 (H + d + 1) * t
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ (2 * (a + Nat.clog 2 (a + b + 2)) + 1) ∧
      coefficientRow (H + d) (1 : MvPolynomial (Fin t) (ZMod p)) ∉
        Submodule.span (ZMod p) (Set.range (macaulayMatrix
          (fun i => map (Int.castRingHom (ZMod p)) (F i)) H (H + d)).row) := by
  let D := H + d
  let a := Nat.clog 2 (D + 1) * t
  let M := macaulayMatrix F H D
  let v := coefficientRow D (1 : MvPolynomial (Fin t) ℤ)
  have hQ : (fun j => (v j : ℚ)) ∉ Submodule.span ℚ (Set.range (M.map (Int.castRingHom ℚ)).row) := by
    intro hmem
    change (fun j => Int.castRingHom ℚ ((coefficientRow D (1 : MvPolynomial (Fin t) ℤ)) j))
      ∈ Submodule.span ℚ (Set.range ((macaulayMatrix F H D).map (Int.castRingHom ℚ)).row) at hmem
    rw [coefficientRow_one_map, ← macaulayMatrix_map] at hmem
    have hx' (i : ι) : aeval x (map (Int.castRingHom ℚ) (F i)) = 0 := by
      rw [aeval_def, eval₂_map]
      exact (Subsingleton.elim ((algebraMap ℚ K).comp (Int.castRingHom ℚ)) (Int.castRingHom K)) ▸ hx i
    have hzero := aeval_eq_zero_of_row_mem (fun i => map (Int.castRingHom ℚ) (F i))
      (fun i => (totalDegree_map_le _ _).trans (hdeg i)) 1 (by simp) hmem x hx'
    simp at hzero
  have hcard : Fintype.card (BoundedMonomial t D) ≤ 2 ^ a := calc
    _ ≤ (D + 1) ^ t := card_boundedMonomial_le t D
    _ ≤ (2 ^ Nat.clog 2 (D + 1)) ^ t := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ = _ := (pow_mul _ _ _).symm
  obtain ⟨p, hp, hsize, hmem⟩ := exists_bounded_good_prime_of_notMem M v a b hcard
    (macaulayMatrix_natAbs_le F hcoeff) (fun j => (coefficientRow_one_natAbs_le j).trans Nat.one_le_two_pow) hQ
  refine ⟨p, hp, hsize, ?_⟩
  change (fun j => Int.castRingHom (ZMod p) ((coefficientRow D (1 : MvPolynomial (Fin t) ℤ)) j))
    ∉ Submodule.span (ZMod p) (Set.range ((macaulayMatrix F H D).map (Int.castRingHom (ZMod p))).row) at hmem
  rwa [coefficientRow_one_map, ← macaulayMatrix_map] at hmem

/-- A uniform weak certificate degree bound turns a failed Macaulay row test
over the base field into a common zero in the extension where the bound holds. -/
theorem commonZero_of_one_notMem {K E : Type*} [Field K] [Field E] [Algebra K E]
    (F : ι → MvPolynomial (Fin t) K) (H d : ℕ) (hdeg : ∀ i, (F i).totalDegree ≤ d)
    (hmem : coefficientRow (H + d) (1 : MvPolynomial (Fin t) K) ∉
      Submodule.span K (Set.range (macaulayMatrix F H (H + d)).row))
    (bound : WeakCertificateBound E ι t d H) : ∃ x : Fin t → E, ∀ i, aeval x (F i) = 0 := by
  by_contra hno
  let φ := algebraMap K E
  let G (i : ι) := map φ (F i)
  have hn : ¬ ∃ x : Fin t → E, ∀ i, eval x (G i) = 0 := by
    simpa only [G, eval_map, φ, aeval_def] using hno
  obtain ⟨A, hA, he⟩ := bound G (fun i => (totalDegree_map_le φ _).trans (hdeg i)) hn
  have hrow := coefficientRow_sum_mul_mem G A (H + d) hA
  rw [he, macaulayMatrix_map φ F, ← coefficientRow_one_map φ (H + d)] at hrow
  exact hmem (rowSpan_descent _ _ hrow)

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

/-- The characteristic-zero case of the choice-of-characteristic step in
Theorem 8.1, conditional on the stated effective weak Nullstellensatz bound. -/
theorem exists_prime_solution_of_weakCertificateBound {K : Type*} [Field K] [CharZero K]
    (F : ι → MvPolynomial (Fin t) ℤ) (H d b : ℕ)
    (hdeg : ∀ i, (F i).totalDegree ≤ d) (hcoeff : ∀ i a, ((F i).coeff a).natAbs ≤ 2 ^ b)
    (x : Fin t → K) (hx : ∀ i, eval₂ (Int.castRingHom K) x (F i) = 0)
    (bound : ∀ p : Nat.Primes, WeakCertificateBound (AlgebraicClosure (ZMod p.val)) ι t d H) :
    let a := Nat.clog 2 (H + d + 1) * t
    ∃ p : Nat.Primes, p.val ≤ 2 ^ (2 * (a + Nat.clog 2 (a + b + 2)) + 1) ∧
      ∃ y : Fin t → AlgebraicClosure (ZMod p.val), ∀ i,
        eval₂ (Int.castRingHom (AlgebraicClosure (ZMod p.val))) y (F i) = 0 := by
  obtain ⟨p, hp, hsize, hmem⟩ := exists_prime_one_notMem F H d b hdeg hcoeff x hx
  let p' : Nat.Primes := ⟨p, hp⟩
  let : Fact p.Prime := ⟨hp⟩
  let E := AlgebraicClosure (ZMod p)
  obtain ⟨y, hy⟩ := commonZero_of_one_notMem (fun i => map (Int.castRingHom (ZMod p)) (F i))
    H d (fun i => (totalDegree_map_le _ _).trans (hdeg i)) hmem (bound p')
  refine ⟨p', hsize, y, fun i => ?_⟩
  have hi := hy i
  rw [aeval_def, eval₂_map] at hi
  exact (Subsingleton.elim ((algebraMap (ZMod p) E).comp (Int.castRingHom (ZMod p))) (Int.castRingHom E)) ▸ hi

end CertificateReduction

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchBadLocus
section


/-! # An effective hypersurface avoiding the bad generic fibers in §9.2

The rational map ψ and a nonzero regular function δ on its graph satisfy a bounded
relation. Remove all powers of the distinguished variable corresponding to δ. Its
constant coefficient is a nonzero polynomial on the target and its pullback is an
explicit multiple of δ in the graph algebra. This applies both to the chart boundary
and to the cleared Jacobian numerator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {m d : ℕ}

private theorem eval_split (g : Fin m → L) (δ : L) (W : MvPolynomial (Fin (m+1)) K) :
    Polynomial.eval₂ (aeval g).toRingHom δ (finSuccEquiv K m W) = aeval (Fin.cons δ g) W := by
  have he : (Polynomial.eval₂RingHom (aeval g).toRingHom δ).comp (finSuccEquiv K m).toRingHom =
      (aeval (Fin.cons δ g)).toRingHom := by
    apply ringHom_ext
    · intro k
      simp [finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ]
  exact DFunLike.congr_fun he W

/-- From a relation in a nonzero graph function and a target map, extract a nonzero
equation cutting out the image of the zero locus of that function. The multiplier is a
polynomial in the graph function and target coordinates, so the identity specializes at
every graph point. -/
theorem bad_locus_of_relation (g : Fin m → L) (δ : L) (hδ : δ ≠ 0)
    (W : MvPolynomial (Fin (m+1)) K) (hW : W ≠ 0) (hz : aeval (Fin.cons δ g) W = 0) :
    ∃ f : MvPolynomial (Fin m) K, f ≠ 0 ∧ f.totalDegree ≤ W.totalDegree ∧
      ∃ q : MvPolynomial (Fin (m+1)) K, aeval g f = δ * aeval (Fin.cons δ g) q := by
  let split := finSuccEquiv K m
  let P := split W
  have hP : P ≠ 0 := (map_ne_zero_iff split split.injective).mpr hW
  obtain ⟨Q, he, hQ⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0
  simp only [map_zero, sub_zero] at he hQ
  have hf : Q.coeff 0 ≠ 0 := fun h => hQ (Polynomial.X_dvd_iff.mpr h)
  let ev := Polynomial.eval₂RingHom (aeval (R := K) g).toRingHom δ
  have hX : ev Polynomial.X = δ := Polynomial.eval₂_X _ _
  have hC (p) : ev (Polynomial.C p) = aeval g p := Polynomial.eval₂_C _ _
  have heval (V : MvPolynomial (Fin (m+1)) K) : ev (split V) = aeval (Fin.cons δ g) V :=
    eval_split g δ V
  have hzP : ev P = 0 := (heval W).trans hz
  have hzQ : ev Q = 0 := by
    rw [he, map_mul, map_pow, hX] at hzP
    exact (mul_eq_zero.mp hzP).resolve_left (pow_ne_zero _ hδ)
  have hdvd : split.symm Q ∣ W := by
    have hp : Q ∣ P := by rw [he]; exact dvd_mul_left Q _
    simpa [P] using map_dvd split.symm hp
  have hc : (split (split.symm Q)).coeff 0 ≠ 0 := by simpa using hf
  have hdeg := totalDegree_coeff_finSuccEquiv_add_le (split.symm Q) 0 hc
  change ((split (split.symm Q)).coeff 0).totalDegree + 0 ≤ _ at hdeg
  rw [split.apply_symm_apply, Nat.add_zero] at hdeg
  refine ⟨Q.coeff 0, hf, hdeg.trans (totalDegree_le_of_dvd_of_isDomain hdvd hW),
    split.symm (-Q.divX), ?_⟩
  have h := congrArg ev (Polynomial.X_mul_divX_add Q)
  rw [map_add, map_mul, hzQ, hX, hC] at h
  rw [← heval, split.apply_symm_apply, map_neg, mul_neg]
  exact eq_neg_of_add_eq_zero_right h

/-- A degree-bounded nonzero polynomial excludes all images of the exceptional set `δ = 0`
for an `m`-parameter rational map to `m` coordinates. -/
theorem rational_bad_locus [Infinite K] (x g : Fin m → L) (δ : L) (hδ : δ ≠ 0)
    (den : MvPolynomial (Fin m) K) (num : Fin (m+1) → MvPolynomial (Fin m) K)
    (hden : aeval x den ≠ 0) (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (hfrac : ∀ i, (Fin.cons δ g : Fin (m+1) → L) i * aeval x den = aeval x (num i)) :
    ∃ f : MvPolynomial (Fin m) K, f ≠ 0 ∧
      f.totalDegree ≤ perronSimplexBound (m+1) (d+1) ∧
      ∃ q : MvPolynomial (Fin (m+1)) K, aeval g f = δ * aeval (Fin.cons δ g) q := by
  obtain ⟨W, hW, hWd, hz⟩ := rational_perron_relation x (Fin.cons δ g) den num hden hd hn hfrac
  obtain ⟨f, hf, hfd, hq⟩ := bad_locus_of_relation g δ hδ W hW hz
  exact ⟨f, hf, hfd.trans hWd, hq⟩

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.LinearNormalization
section


/-!
# Noether normalization by linear combinations of specified generators

Over an infinite field, a dependent tuple admits a linear shear after
which one generator can be removed while preserving integrality. Repeating
this reduction gives an independent tuple in the linear span of the
original one. In a polynomial algebra the length of the tuple is its
number of variables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

open MvPolynomial

variable {K A : Type*} [Field K] [Infinite K] [CommRing A] [Nontrivial A] [Algebra K A]

/-- Linear normalization for a tuple whose generated subalgebra has an integral
extension to the whole ambient algebra. -/
theorem exists_of_integral_adjoin {n : ℕ} (g : Fin n → A)
    (hg : ∀ a : A, IsIntegral (Algebra.adjoin K (Set.range g)) a) :
    ∃ (s : ℕ) (Q : Fin s → A),
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      Function.Injective (aeval Q : MvPolynomial (Fin s) K →ₐ[K] A) ∧
      ∀ a : A, IsIntegral (Algebra.adjoin K (Set.range Q)) a := by
  induction n with
  | zero =>
    refine ⟨0, g, fun j => j.elim0, ?_, hg⟩
    intro p q he
    rw [eq_C_of_isEmpty p, eq_C_of_isEmpty q] at he ⊢
    exact congrArg C ((algebraMap K A).injective (by simpa only [aeval_C] using he))
  | succ n ih =>
    by_cases hi : Function.Injective (aeval g : MvPolynomial (Fin (n + 1)) K →ₐ[K] A)
    · exact ⟨n + 1, g, fun j => Submodule.subset_span ⟨j, rfl⟩, hi, hg⟩
    obtain ⟨v, hv⟩ := exists_integral_shear g hi
    let g' (j : Fin n) := g j.succ - v j • g 0
    obtain ⟨s, Q, hQ, hinj, hint⟩ := ih g' (fun a =>
      integral_over_new_generators (Algebra.adjoin K (Set.range g')) g hv a (hg a))
    refine ⟨s, Q, fun j => ?_, hinj, hint⟩
    have hle : Submodule.span K (Set.range g') ≤ Submodule.span K (Set.range g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.succ, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    exact hle (hQ j)

/-- An explicitly generated polynomial algebra in `m` variables has an integral
normalization by exactly `m` linear combinations of the given generators. -/
theorem exists_linear_normalization {m : ℕ} {I : Type*} [Fintype I]
    (g : I → MvPolynomial (Fin m) K) (hg : Algebra.adjoin K (Set.range g) = ⊤) :
    ∃ Q : Fin m → MvPolynomial (Fin m) K,
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      Function.Injective (aeval Q : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K) ∧
      ∀ p : MvPolynomial (Fin m) K, IsIntegral (aeval Q : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K).range p := by
  let g' := g ∘ (Fintype.equivFin I).symm
  have hr : Set.range g' = Set.range g := (Fintype.equivFin I).symm.surjective.range_comp g
  have hgi (p : MvPolynomial (Fin m) K) : IsIntegral (Algebra.adjoin K (Set.range g')) p := by
    let t : Algebra.adjoin K (Set.range g') := ⟨p, by rw [hr, hg]; trivial⟩
    exact isIntegral_algebraMap (x := t)
  obtain ⟨s, Q, hspan, hinj, hint⟩ := exists_of_integral_adjoin g' hgi
  let f : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin m) K := aeval Q
  have h : ∀ p : MvPolynomial (Fin m) K, IsIntegral f.range p := by
    have hrange : Algebra.adjoin K (Set.range Q) = f.range := Algebra.adjoin_range_eq_range_aeval K Q
    exact hrange ▸ hint
  have hsm := numVars_eq_of_integral_injective f hinj ((isIntegral_iff_range f).2 h)
  subst s
  exact ⟨Q, fun j => hr ▸ hspan j, hinj, h⟩

end LinearNormalization

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchSliceTable
section


/-! # Evaluating a weighted branch slice by a shared parse table

Each layer of the arithmetic grammar is materialized as a vector. Products in later
layers refer back to these values, so no parse tree or individual output coefficient
needs to be enumerated.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R : Type*} [CommRing R] {k h n : ℕ}

/-- Evaluate one degree layer from the previously stored layers. -/
noncomputable def tableRow (G : ParseGrammar R (Fin k) (Fin h) n) (z : Fin k → R)
    (d : Fin n) (previous : Vector (Vector R h) d.val) : Vector R h :=
  Vector.ofFn fun state =>
    if d.val = 0 then ∑ i, G.terminal state i * z i
    else ∑ idx : Fin d.val × Fin h × Fin h,
      G.binary d state idx.1 idx.2.1 idx.2.2 *
        previous[idx.1.val][idx.2.1.val] *
        (previous[d.val - 1 - idx.1.val]'(rightDegree_lt d idx.1))[idx.2.2.val]

/-- Materialize the first `m` degree layers in increasing order. -/
noncomputable def tableRows (G : ParseGrammar R (Fin k) (Fin h) n) (z : Fin k → R) :
    (m : ℕ) → m ≤ n → Vector (Vector R h) m
  | 0, _ => #v[]
  | m + 1, hm =>
    let previous := tableRows G z m (by omega)
    previous.push (tableRow G z ⟨m, hm⟩ previous)

/-- Every stored scalar is exactly the formal-polynomial evaluation of the indicated state. -/
theorem tableRows_correct (G : ParseGrammar R (Fin k) (Fin h) n) (z : Fin k → R)
    (m : ℕ) (hm : m ≤ n) (l : Fin m) (i : Fin h) :
    (tableRows G z m hm)[l.val][i.val] =
      eval z (G.eval ⟨l.val, l.isLt.trans_le hm⟩ i) := by
  induction m generalizing i with
  | zero => exact l.elim0
  | succ m ih =>
    by_cases hl : l.val < m
    · rw [tableRows, Vector.getElem_push_lt hl]
      exact ih (by omega) ⟨l.val, hl⟩ i
    · obtain ⟨l, hlt⟩ := l
      have hval : l = m := Nat.eq_of_lt_succ_of_not_lt hlt hl
      subst l
      simp only [tableRows, Vector.getElem_push_eq, tableRow, Vector.getElem_ofFn]
      split
      next hz =>
        rw [G.eval_terminal hz]
        simp
      next hz =>
        rw [G.eval_binary hz]
        simp only [Fintype.sum_prod_type, map_sum, map_mul, eval_C]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u _ ↦
          Finset.sum_congr rfl fun v _ ↦ ?_
        exact congrArg₂ (· * ·) (congrArg (G.binary ⟨m, hm⟩ i j u v * ·)
          (ih (by omega) j u)) (ih (by omega) ⟨m - 1 - j.val, by omega⟩ v)

/-- Computing the weighted output through stored layers agrees with the coefficient sum
of the universal table specialized to the supplied grammar entries. -/
theorem tableRows_weighted (G : ParseGrammar R (Fin k) (Fin h) n)
    (b : ℕ) (a : R) (d : Fin n) (i : Fin h) :
    (tableRows G (fun j ↦ a ^ (b ^ j.val)) n le_rfl)[d.val][i.val] =
      ∑ ν ∈ ((universalGrammar (Fin k) (Fin h) n).eval d i).support,
        G.specializeLabels (((universalGrammar (Fin k) (Fin h) n).eval d i).coeff ν) *
        a ^ digitExponent b ν := by
  rw [tableRows_correct, ← G.specialize_universalGrammar, ← eval₂_eq_eval_map, eval₂_eq']
  simp only [digitExponent_eq_sum, ← pow_mul, Finset.prod_pow_eq_pow_sum]

/-- Per-layer field operations: one multiplication and one addition per terminal, or two
multiplications and one addition per binary term. Each state is evaluated once. -/
def tableRowOps (k h d : ℕ) : ℕ :=
  h * (if d = 0 then 2 * k else 3 * (d * h * h))

/-- The number of field operations for the full stored table is polynomial in its dimensions. -/
theorem tableRows_ops_le (k h n : ℕ) :
    ∑ d : Fin n, tableRowOps k h d.val ≤ n * h * (2 * k + 3 * (n * h * h)) := by
  have per (d : Fin n) : tableRowOps k h d.val ≤ h * (2 * k + 3 * (n * h * h)) := by
    unfold tableRowOps
    gcongr
    split
    · omega
    · apply le_trans _ (Nat.le_add_left _ _)
      gcongr
      exact d.isLt.le
  simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun d _ ↦ per d)

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.DecisionTests
section


/-! # Prenex algebraic tests with unrestricted Boolean combinations

Each quantifier block binds one tuple over the entire coefficient field.
An atomic test evaluates a division-free circuit at a point and asks whether
the result is zero. Size counts its distinct inputs, including constants, and
its binary gates. Only the largest individual test size enters the bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open VPVNP
open scoped Classical

universe u
variable {K : Type u} [Field K] {I J : Type}

/-- List the inputs read directly by a reference, omitting internal gates. -/
def inputOf {s : ℕ} : Ref K I s → List (I ⊕ K)
  | .var i => [.inl i]
  | .const k => [.inr k]
  | .gate _ => []

/-- All input occurrences in the two operand slots of every binary gate. -/
def programInputs : {s : ℕ} → Program K I s → List (I ⊕ K)
  | _, .nil => []
  | _, .snoc p _ a b => programInputs p ++ inputOf a ++ inputOf b

/-- Binary gates plus distinct scalar and variable input nodes of an atomic test. -/
noncomputable def testSize {s : ℕ} (c : Circuit K I s) : ℕ :=
  s + (programInputs c.program ++ inputOf c.output).toFinset.card

omit [Field K] in
private theorem inputOf_subst {s : ℕ} (r : Ref K I s) (φ : Projection K I J) :
    inputOf (r.subst φ id) = (inputOf r).map (Sum.elim φ Sum.inr) := by
  cases r with
  | var i => cases hi : φ i <;> simp [Ref.subst, inputOf, hi]
  | const | gate => rfl

omit [Field K] in
private theorem programInputs_subst {s : ℕ} (p : Program K I s) (φ : Projection K I J) :
    programInputs (p.subst φ id) = (programInputs p).map (Sum.elim φ Sum.inr) := by
  induction p with
  | nil => rfl
  | snoc p op a b ih => simp [Program.subst, programInputs, ih, inputOf_subst]

omit [Field K] in
/-- Substituting variables or constants can only identify input nodes. -/
theorem testSize_subst_le {s : ℕ} (c : Circuit K I s) (φ : Projection K I J) :
    testSize (c.subst φ id) ≤ testSize c := by
  classical
  simp only [testSize, Circuit.subst, programInputs_subst, inputOf_subst, ← List.map_append,
    Nat.add_le_add_iff_left]
  have hmap (l : List (I ⊕ K)) :
      (l.map (Sum.elim φ Sum.inr)).toFinset = l.toFinset.image (Sum.elim φ Sum.inr) := by
    ext i
    simp
  rw [hmap]
  exact Finset.card_image_le

/-- Finite Boolean combinations of circuit zero tests. No bound is imposed on
the number of occurrences of atomic tests. -/
inductive BooleanTests (K : Type u) (I : Type) where
  | zero {s : ℕ} (c : Circuit K I s)
  | neg (a : BooleanTests K I)
  | conj (a b : BooleanTests K I)
  | disj (a b : BooleanTests K I)

/-- Truth of a Boolean combination at an assignment of its free coordinates. -/
def BooleanTests.Holds : BooleanTests K I → (I → K) → Prop
  | .zero c, x => c.eval id x = 0
  | .neg a, x => ¬ a.Holds x
  | .conj a b, x => a.Holds x ∧ b.Holds x
  | .disj a b, x => a.Holds x ∨ b.Holds x

/-- The largest individual circuit size. -/
noncomputable def BooleanTests.maxTest : BooleanTests K I → ℕ
  | .zero c => testSize c
  | .neg a => a.maxTest
  | .conj a b | .disj a b => max a.maxTest b.maxTest

/-- Substitution of the free variables inside the atomic test circuits. -/
def BooleanTests.pull (φ : Projection K I J) : BooleanTests K I → BooleanTests K J
  | .zero c => .zero (c.subst φ id)
  | .neg a => .neg (a.pull φ)
  | .conj a b => .conj (a.pull φ) (b.pull φ)
  | .disj a b => .disj (a.pull φ) (b.pull φ)

/-- The pulled-back Boolean combination describes the set-theoretic inverse image. -/
theorem BooleanTests.holds_pull (a : BooleanTests K I) (φ : Projection K I J) (x : J → K) :
    (a.pull φ).Holds x ↔ a.Holds (fun i => (φ i).elim x id) := by
  induction a with
  | zero c => simp only [pull, Holds, Circuit.eval_subst, Function.comp_id]
  | neg a ih => exact not_congr ih
  | conj a b ih ih' => exact and_congr ih ih'
  | disj a b ih ih' => exact or_congr ih ih'

omit [Field K] in
/-- A pullback cannot increase the maximum atomic cost. -/
theorem BooleanTests.maxTest_pull_le (a : BooleanTests K I) (φ : Projection K I J) :
    (a.pull φ).maxTest ≤ a.maxTest := by
  induction a with
  | zero c => exact testSize_subst_le c φ
  | neg a ih => exact ih
  | conj a b ih ih' | disj a b ih ih' => exact max_le_max ih ih'

/-- A prenex prefix followed by a finite Boolean combination of tests. -/
inductive Prenex (K : Type u) : Type → Type (max u 1) where
  | body {I : Type} (tests : BooleanTests K I) : Prenex K I
  | ex {I : Type} (a : ℕ) (next : Prenex K (I ⊕ Fin a)) : Prenex K I
  | all {I : Type} (a : ℕ) (next : Prenex K (I ⊕ Fin a)) : Prenex K I

/-- Semantics of a formula with tuple quantification over the full field. -/
def Prenex.Holds : {I : Type} → Prenex K I → (I → K) → Prop
  | _, .body a, x => a.Holds x
  | _, .ex a f, x => ∃ t : Fin a → K, f.Holds (Sum.elim x t)
  | _, .all a f, x => ∀ t : Fin a → K, f.Holds (Sum.elim x t)

/-- Number of tuple quantifiers in the prefix. -/
def Prenex.blocks : {I : Type} → Prenex K I → ℕ
  | _, .body _ => 0
  | _, .ex _ f | _, .all _ f => f.blocks + 1

/-- Total number of bound field variables. -/
def Prenex.boundVars : {I : Type} → Prenex K I → ℕ
  | _, .body _ => 0
  | _, .ex a f | _, .all a f => a + f.boundVars

/-- Maximum size of an individual atomic test in the Boolean matrix. -/
noncomputable def Prenex.maxTest : {I : Type} → Prenex K I → ℕ
  | _, .body a => a.maxTest
  | _, .ex _ f | _, .all _ f => f.maxTest

/-- Complement a formula by dualizing its quantifiers and negating the matrix. -/
def Prenex.dual : {I : Type} → Prenex K I → Prenex K I
  | _, .body a => .body (.neg a)
  | _, .ex a f => .all a f.dual
  | _, .all a f => .ex a f.dual

/-- Dualization complements the defined set. -/
theorem Prenex.holds_dual (f : Prenex K I) (x : I → K) : f.dual.Holds x ↔ ¬ f.Holds x := by
  induction f with
  | body a => rfl
  | ex a f ih => simp only [dual, Holds, ih, not_exists]
  | all a f ih => simp only [dual, Holds, ih, not_forall]

omit [Field K] in
/-- The three resources monitored in Section 15 are preserved by negation. -/
theorem Prenex.resources_dual (f : Prenex K I) :
    f.dual.blocks = f.blocks ∧ f.dual.boundVars = f.boundVars ∧ f.dual.maxTest = f.maxTest := by
  induction f with
  | body => exact ⟨rfl, rfl, rfl⟩
  | ex a f ih | all a f ih => simp [dual, blocks, boundVars, maxTest, ih.1, ih.2.1, ih.2.2]

/-- Pull back only the free coordinates, preserving each tuple of quantified variables. -/
def Prenex.pull : {I J : Type} → Prenex K I → Projection K I J → Prenex K J
  | _, _, .body a, φ => .body (a.pull φ)
  | _, _, .ex a f, φ => .ex a (f.pull φ.withWitness)
  | _, _, .all a f, φ => .all a (f.pull φ.withWitness)

omit [Field K] in
private theorem assignment_withWitness {a : ℕ} (φ : Projection K I J) (x : J → K) (t : Fin a → K) :
    (fun i => (φ.withWitness i).elim (Sum.elim x t) id) =
      Sum.elim (fun i => (φ i).elim x id) t := by
  funext i
  rcases i with i | j
  · cases h : φ i <;> simp [Projection.withWitness, h]
  · rfl

/-- Prenex formulas commute with arbitrary variable-or-scalar pullbacks. -/
theorem Prenex.holds_pull (f : Prenex K I) (φ : Projection K I J) (x : J → K) :
    (f.pull φ).Holds x ↔ f.Holds (fun i => (φ i).elim x id) := by
  induction f generalizing J with
  | body a => exact a.holds_pull φ x
  | ex a f ih => simp only [pull, Holds, ih, assignment_withWitness]
  | all a f ih => simp only [pull, Holds, ih, assignment_withWitness]

omit [Field K] in
/-- Pullback retains the prefix and its variable count and cannot increase atomic cost. -/
theorem Prenex.resources_pull (f : Prenex K I) (φ : Projection K I J) :
    (f.pull φ).blocks = f.blocks ∧ (f.pull φ).boundVars = f.boundVars ∧
      (f.pull φ).maxTest ≤ f.maxTest := by
  induction f generalizing J with
  | body a => exact ⟨rfl, rfl, a.maxTest_pull_le φ⟩
  | ex a f ih | all a f ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih φ.withWitness
    simp only [pull, blocks, boundVars, maxTest, h₁, h₂, h₃, and_self]

end Decision

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.SliceGeometryProjection
section


/-!
# Coordinate projections through a Macaulay matrix pencil

Adjoin the equation `X_i - c = 0` to a finite polynomial system, first with
an indeterminate in place of `c`. The resulting Macaulay matrix has entries
of degree at most one in the parameter. Under the uniform weak Nullstellensatz
bound, the coordinate image of the common zero set consists precisely of the
parameters where adjoining the coefficient row of one increases rank.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SliceGeometry

open MvPolynomial RadicalCertificate
open scoped Polynomial

variable {ι : Type*} {t : ℕ}

/-- Adjoin the equation fixing the selected coordinate to the parameter. -/
noncomputable def coordinateEquations {R : Type*} [CommRing R]
    (F : ι → MvPolynomial (Fin t) R) (i : Fin t) (c : R) :
    Option ι → MvPolynomial (Fin t) R :=
  Option.elim' (X i - C c) F

variable {E : Type*} [Field E]

/-- The Macaulay matrix over the univariate parameter ring. -/
noncomputable def coordinatePencil (F : ι → MvPolynomial (Fin t) E) (i : Fin t) (H D : ℕ) :
    Matrix (Option ι × BoundedMonomial t H) (BoundedMonomial t D) E[X] :=
  macaulayMatrix (coordinateEquations (fun j => map Polynomial.C (F j)) i Polynomial.X) H D

/-- Augment the matrix pencil by the constant coefficient row of one. -/
noncomputable def augmentedCoordinatePencil (F : ι → MvPolynomial (Fin t) E) (i : Fin t)
    (H D : ℕ) :
    Matrix (Option (Option ι × BoundedMonomial t H)) (BoundedMonomial t D) E[X] :=
  Option.elim' (fun j => Polynomial.C (coefficientRow D (1 : MvPolynomial (Fin t) E) j))
    (coordinatePencil F i H D)

/-- Specialization at `c` gives exactly the bounded coefficient matrix of the
original equations and the fiber equation `X_i - c`. -/
theorem coordinatePencil_eval (F : ι → MvPolynomial (Fin t) E) (i : Fin t)
    (H D : ℕ) (c : E) :
    (coordinatePencil F i H D).map (Polynomial.eval c) =
      macaulayMatrix (coordinateEquations F i c) H D := by
  let φ := Polynomial.evalRingHom c
  change (macaulayMatrix _ H D).map φ = _
  rw [← CertificateReduction.macaulayMatrix_map]
  congr 1
  funext j
  cases j with
  | none => simp [coordinateEquations, φ]
  | some j =>
    change map φ (map Polynomial.C (F j)) = F j
    rw [map_map, show φ.comp Polynomial.C = RingHom.id E from by ext; simp [φ], map_id]

/-- The indeterminate enters the coordinate fiber equation linearly. -/
theorem coordinatePencil_degree_le (F : ι → MvPolynomial (Fin t) E) (i : Fin t) (H D : ℕ)
    (r : Option ι × BoundedMonomial t H) (j : BoundedMonomial t D) :
    (coordinatePencil F i H D r j).natDegree ≤ 1 := by
  classical
  rw [coordinatePencil, macaulayMatrix_apply]
  split_ifs with h
  · rcases r with ⟨(_ | a), b⟩
    · change ((X i - C (Polynomial.X : E[X])).coeff _).natDegree ≤ 1
      rw [coeff_sub, coeff_X, coeff_C]
      apply (Polynomial.natDegree_sub_le ..).trans (max_le _ _)
      · split_ifs <;> simp
      · split_ifs <;> simp
    · change ((map Polynomial.C (F a)).coeff _).natDegree ≤ 1
      rw [coeff_map]
      simp
  · simp

theorem augmentedCoordinatePencil_degree_le (F : ι → MvPolynomial (Fin t) E) (i : Fin t)
    (H D : ℕ) (r : Option (Option ι × BoundedMonomial t H)) (j : BoundedMonomial t D) :
    (augmentedCoordinatePencil F i H D r j).natDegree ≤ 1 := by
  cases r with
  | none =>
    change (Polynomial.C _).natDegree ≤ 1
    simp
  | some r => exact coordinatePencil_degree_le F i H D r j

private theorem coordinateEquations_degree_le (F : ι → MvPolynomial (Fin t) E)
    {d : ℕ} (hF : ∀ a, (F a).totalDegree ≤ d) (hd : 1 ≤ d) (i : Fin t) (c : E)
    (a : Option ι) : (coordinateEquations F i c a).totalDegree ≤ d := by
  cases a with
  | some a => exact hF a
  | none =>
    apply (mem_restrictTotalDegree ..).mp
    apply Submodule.sub_mem
    · exact (mem_restrictTotalDegree ..).mpr (by simpa using hd)
    · exact (mem_restrictTotalDegree ..).mpr (by simp)

/-- The coordinate image is detected by failure of the bounded certificate
row test. The forward direction holds for any multiplier bound. -/
theorem coordinateImage_iff_row_notMem [Fintype ι] (F : ι → MvPolynomial (Fin t) E)
    (i : Fin t) (c : E) {H d : ℕ} (hF : ∀ a, (F a).totalDegree ≤ d) (hd : 1 ≤ d)
    (bound : WeakCertificateBound E (Option ι) t d H) :
    (∃ x : Fin t → E, (∀ a, eval x (F a) = 0) ∧ x i = c) ↔
      coefficientRow (H + d) (1 : MvPolynomial (Fin t) E) ∉ Submodule.span E
        (Set.range ((coordinatePencil F i H (H + d)).map (Polynomial.eval c)).row) := by
  rw [coordinatePencil_eval]
  let G := coordinateEquations F i c
  have hdeg := coordinateEquations_degree_le F hF hd i c
  constructor
  · rintro ⟨x, hx, hxi⟩ hmem
    have hz (a : Option ι) : aeval x (G a) = 0 := by
      cases a with
      | some a => simpa [G, coordinateEquations] using hx a
      | none => simp [G, coordinateEquations, hxi]
    have h := aeval_eq_zero_of_row_mem G hdeg 1 (by simp) hmem x hz
    simp at h
  · intro hmem
    obtain ⟨x, hx⟩ := CertificateReduction.commonZero_of_one_notMem G H d hdeg hmem bound
    exact ⟨x, fun a => by simpa [G, coordinateEquations] using hx (some a),
      by simpa [G, coordinateEquations, sub_eq_zero] using hx none⟩

/-- Appending the coefficient row of one turns the fiber test into a strict
inequality between the ranks of the two specialized matrix pencils. -/
theorem coordinateImage_iff_rank_lt [Fintype ι] (F : ι → MvPolynomial (Fin t) E)
    (i : Fin t) (c : E) {H d : ℕ} (hF : ∀ a, (F a).totalDegree ≤ d) (hd : 1 ≤ d)
    (bound : WeakCertificateBound E (Option ι) t d H) :
    (∃ x : Fin t → E, (∀ a, eval x (F a) = 0) ∧ x i = c) ↔
      ((coordinatePencil F i H (H + d)).map (Polynomial.eval c)).rank <
        ((augmentedCoordinatePencil F i H (H + d)).map (Polynomial.eval c)).rank := by
  let M := (coordinatePencil F i H (H + d)).map (Polynomial.eval c)
  let N := (augmentedCoordinatePencil F i H (H + d)).map (Polynomial.eval c)
  let v := coefficientRow (H + d) (1 : MvPolynomial (Fin t) E)
  have hrows : Set.range N.row = insert v (Set.range M.row) := by
    have hn : N.row none = v := by
      ext j
      exact Polynomial.eval_C
    ext w
    constructor
    · rintro ⟨(_ | r), rfl⟩
      · exact Or.inl hn
      · exact Or.inr ⟨r, rfl⟩
    · rintro (rfl | ⟨r, rfl⟩)
      · exact ⟨none, hn⟩
      · exact ⟨some r, rfl⟩
  rw [coordinateImage_iff_row_notMem F i c hF hd bound]
  change v ∉ Submodule.span E (Set.range M.row) ↔ M.rank < N.rank
  rw [M.rank_eq_finrank_span_row, N.rank_eq_finrank_span_row, hrows]
  constructor
  · intro hv
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) (fun he => hv ?_)
    rw [he]
    exact Submodule.subset_span (Set.mem_insert _ _)
  · intro hlt hv
    rw [Submodule.span_insert_eq_span hv] at hlt
    exact hlt.false

variable {K : Type*} [Field K] [Algebra K E]

/-- Present the partially pinned set using the original equations and one
potential linear equation per variable. An unused pin contributes zero. -/
noncomputable def pinnedEquations (F : ι → MvPolynomial (Fin t) K) (s : Finset (Fin t))
    (a : Fin t → K) : ι ⊕ Fin t → MvPolynomial (Fin t) K :=
  Sum.elim F fun j => if j ∈ s then X j - C (a j) else 0

/-- Extend the system of partial pins to the geometric field. -/
noncomputable def geometricPinnedEquations (F : ι → MvPolynomial (Fin t) K)
    (s : Finset (Fin t)) (a : Fin t → K) : ι ⊕ Fin t → MvPolynomial (Fin t) E :=
  fun j => map (algebraMap K E) (pinnedEquations F s a j)

theorem geometricPinnedEquations_degree_le (F : ι → MvPolynomial (Fin t) K)
    (s : Finset (Fin t)) (a : Fin t → K) {d : ℕ}
    (hF : ∀ j, (F j).totalDegree ≤ d) (hd : 1 ≤ d) (j : ι ⊕ Fin t) :
    (geometricPinnedEquations (E := E) F s a j).totalDegree ≤ d := by
  refine (Finset.sup_mono (support_map_subset (algebraMap K E) (pinnedEquations F s a j))).trans ?_
  change (pinnedEquations F s a j).totalDegree ≤ d
  cases j with
  | inl j => exact hF j
  | inr j =>
    by_cases hj : j ∈ s
    · simpa only [pinnedEquations, Sum.elim_inr, ite_eq_left hj, coordinateEquations, Option.elim'_none] using
        coordinateEquations_degree_le F hF hd j (a j) none
    · simp [pinnedEquations, hj]

/-- The fixed-size pinned equation list cuts out precisely the partially pinned
geometric point set. -/
theorem mem_pinnedPoints_iff (F : ι → MvPolynomial (Fin t) K)
    (s : Finset (Fin t)) (a : Fin t → K) (x : Fin t → E) :
    x ∈ pinnedPoints {y : Fin t → E | ∀ j, aeval y (F j) = 0} s a ↔
      ∀ j, eval x (geometricPinnedEquations F s a j) = 0 := by
  have he (j : ι ⊕ Fin t) :
      eval x (geometricPinnedEquations F s a j) = aeval x (pinnedEquations F s a j) := by
    rw [geometricPinnedEquations, eval_map, aeval_def]
  simp_rw [he]
  constructor
  · rintro ⟨hF, hs⟩ (j | j)
    · exact hF j
    · by_cases hj : j ∈ s
      · simp [pinnedEquations, hj, hs j hj]
      · simp [pinnedEquations, hj]
  · intro h
    refine ⟨fun j => h (.inl j), fun j hj => ?_⟩
    simpa [pinnedEquations, hj, sub_eq_zero] using h (.inr j)

/-- Rank criterion for each coordinate of each partial pin, with the same
certificate bound and index types at every stage of the slicing procedure. -/
theorem mem_pinnedCoordinateImage_iff_rank_lt [Fintype ι] (F : ι → MvPolynomial (Fin t) K)
    (s : Finset (Fin t)) (a : Fin t → K) (i : Fin t) (c : E) {H d : ℕ}
    (hF : ∀ j, (F j).totalDegree ≤ d) (hd : 1 ≤ d)
    (bound : WeakCertificateBound E (Option (ι ⊕ Fin t)) t d H) :
    let G := geometricPinnedEquations (E := E) F s a
    c ∈ coordinateImage (pinnedPoints {y : Fin t → E | ∀ j, aeval y (F j) = 0} s a) i ↔
      ((coordinatePencil G i H (H + d)).map (Polynomial.eval c)).rank <
        ((augmentedCoordinatePencil G i H (H + d)).map (Polynomial.eval c)).rank := by
  dsimp only
  rw [← coordinateImage_iff_rank_lt _ i c (geometricPinnedEquations_degree_le F s a hF hd) hd bound]
  change (∃ x, x ∈ pinnedPoints _ s a ∧ x i = c) ↔ _
  simp_rw [mem_pinnedPoints_iff]

end SliceGeometry

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchRationalSubstitution
section


/-! # Common denominators and graph specialization in §9.2

A degree-`e` polynomial in rational chart coordinates with common denominator `u`
has numerator of degree at most `e d` over `u^e`, when all coordinate numerators and
`u` have degree at most `d`. The resulting bad-locus equation specializes to the
whole graph chart, including points where `u` vanishes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {I σ K : Type*} [Field K]

/-- The numerator after substituting chart coordinates with one common denominator
and clearing to a prescribed total degree. -/
noncomputable def clearedSubstitution (den : MvPolynomial σ K) (num : I → MvPolynomial σ K)
    (e : ℕ) (p : MvPolynomial I K) : MvPolynomial σ K :=
  ∑ a ∈ p.support, C (p.coeff a) * (a.prod fun i j => num i ^ j) * den ^ (e-a.degree)

/-- Uniform total-degree bound for a cleared chart numerator. -/
theorem clearedSubstitution_degree (den : MvPolynomial σ K) (num : I → MvPolynomial σ K)
    {d e : ℕ} (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (p : MvPolynomial I K) (hp : p.totalDegree ≤ e) :
    (clearedSubstitution den num e p).totalDegree ≤ e*d := by
  classical
  apply totalDegree_finsetSum_le
  intro a ha
  apply (totalDegree_mul ..).trans
  have hnum : (a.prod fun i j => num i ^ j).totalDegree ≤ a.degree * d := calc
    _ ≤ ∑ i ∈ a.support, (num i ^ a i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ a.support, a i * d := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hn i))
    _ = a.degree * d := (Finset.sum_mul ..).symm
  have hden := (totalDegree_pow den (e-a.degree)).trans (Nat.mul_le_mul_left _ hd)
  have hm := (totalDegree_mul (C (p.coeff a)) _).trans (by simpa using hnum)
  have he : a.degree ≤ e := (le_totalDegree ha).trans hp
  exact (Nat.add_le_add hm hden).trans_eq (by rw [← Nat.add_mul, Nat.add_sub_of_le he])

/-- The cleared numerator evaluates to the original expression multiplied by the
specified denominator power. This identity needs no division. -/
theorem eval_clearedSubstitution {L : Type*} [CommRing L] [Algebra K L]
    (x : σ → L) (g : I → L) (den : MvPolynomial σ K) (num : I → MvPolynomial σ K)
    (hg : ∀ i, g i * aeval x den = aeval x (num i)) {e : ℕ}
    (p : MvPolynomial I K) (hp : p.totalDegree ≤ e) :
    aeval x (clearedSubstitution den num e p) = aeval g p * (aeval x den)^e := by
  classical
  conv_rhs => lhs; rw [p.as_sum, map_sum]
  simp only [clearedSubstitution, map_sum, map_mul, map_pow, aeval_C, aeval_monomial, Finsupp.prod,
    map_prod, ← hg, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  change _ * (_ * (aeval x den)^a.degree) * (aeval x den)^(e-a.degree) = _ * _ * (aeval x den)^e
  have he : a.degree ≤ e := (le_totalDegree ha).trans hp
  rw [mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le he, mul_assoc]

/-- If a chart function vanishes, the corresponding target value lies on one nonzero
hypersurface of bounded degree. This holds on every point of the graph, since the identity
obtained over its generic parameter field belongs to the graph's defining kernel. -/
theorem rational_chart_bad_locus {L : Type*} [Infinite K] [Field L] [Algebra K L] {m d e : ℕ}
    (x : Fin m → L) (g : I → L) (den : MvPolynomial (Fin m) K) (num : I → MvPolynomial (Fin m) K)
    (hden : aeval x den ≠ 0) (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (hg : ∀ i, g i * aeval x den = aeval x (num i))
    (δ : MvPolynomial I K) (ψ : Fin m → MvPolynomial I K) (hδ : aeval g δ ≠ 0)
    (hδd : δ.totalDegree ≤ e) (hψd : ∀ i, (ψ i).totalDegree ≤ e) :
    ∃ f : MvPolynomial (Fin m) K, f ≠ 0 ∧ f.totalDegree ≤ perronSimplexBound (m+1) (e*d+1) ∧
      ∃ q : MvPolynomial I K, aeval g (aeval ψ f - δ*q) = 0 := by
  let v : Fin (m+1) → MvPolynomial I K := Fin.cons δ ψ
  let N := fun i => clearedSubstitution den num e (v i)
  have hv (i) : (v i).totalDegree ≤ e := Fin.cases hδd hψd i
  have hn' (i) : (N i).totalDegree ≤ e*d := clearedSubstitution_degree den num hd hn _ (hv i)
  have hnD : (den^e).totalDegree ≤ e*d := (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hd)
  let p := fun i => aeval g (ψ i)
  have hfrac (i : Fin (m+1)) :
      (Fin.cons (aeval g δ) p : Fin (m+1) → L) i * aeval x (den^e) = aeval x (N i) := by
    rw [map_pow, eval_clearedSubstitution x g den num hg _ (hv i)]
    congr 1
    exact Fin.cases rfl (fun _ => rfl) i
  obtain ⟨f, hf, hfd, q, hq⟩ := rational_bad_locus x p (aeval g δ) hδ (den^e) N
    (by rw [map_pow]; exact pow_ne_zero _ hden) hnD hn' hfrac
  refine ⟨f, hf, hfd, aeval v q, ?_⟩
  rw [map_sub, map_mul, sub_eq_zero, ← AlgHom.comp_apply (aeval g) (aeval ψ),
    ← AlgHom.comp_apply (aeval g) (aeval v), comp_aeval, comp_aeval]
  have he : (fun i => aeval g (v i)) = Fin.cons (aeval g δ) p := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [he]
  exact hq

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchDegreeNormalization
section


/-! # Bounded monic relations inside polynomially parametrized algebras

For the coefficient specialization in §9.1 the number of output coordinates can be
exponential. The degree estimate must depend on the number of parameters. We normalize
the subalgebra generated by the given coordinates after adjoining an independent subset
of the parameter variables. Setting those independent variables to zero recovers a
relation using only the original coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial Algebra VPVNP.RadicalCertificate

variable {K I : Type*} [Field K] [Infinite K] [Fintype I] {m D : ℕ}

private theorem normalized_relation
    (S : Subalgebra K (MvPolynomial (Fin m) K)) [Algebra.IsAlgebraic S (MvPolynomial (Fin m) K)]
    (v : I → S) (hv : adjoin K (Set.range v) = ⊤)
    (hd : ∀ i, (v i).val.totalDegree ≤ D) (T : S) (hT : T.val.totalDegree ≤ D) :
    ∃ (Q : Fin m → S) (U : MvPolynomial (Fin (m+1)) K),
      (∀ j, Q j ∈ Submodule.span K (Set.range v)) ∧
      U.totalDegree ≤ perronSimplexBound m D ∧ (finSuccEquiv K m U).Monic ∧
      aeval (Fin.cons T Q) U = 0 := by
  classical
  let v' := v ∘ (Fintype.equivFin I).symm
  have hr : Set.range v' = Set.range v := (Fintype.equivFin I).symm.surjective.range_comp v
  have hi (a : S) : IsIntegral (adjoin K (Set.range v')) a := by
    let z : adjoin K (Set.range v') := ⟨a, by rw [hr, hv]; trivial⟩
    exact isIntegral_algebraMap (x := z)
  obtain ⟨r, Q, hspan, hQ, hInt⟩ := VPVNP.LinearNormalization.exists_of_integral_adjoin v' hi
  have : Algebra.IsIntegral (adjoin K (Set.range Q)) S := ⟨hInt⟩
  have hb : IsTranscendenceBasis K Q :=
    (algebraicIndependent_iff_injective_aeval.mpr hQ).isTranscendenceBasis_iff_isAlgebraic.mpr
      ⟨fun x => (hInt x).isAlgebraic⟩
  have hdim := (hb.algebraMap_comp (A := MvPolynomial (Fin m) K)).cardinalMk_eq
    (IsTranscendenceBasis.mvPolynomial (Fin m) K)
  have : r = m := by simpa using hdim
  subst r
  rw [hr] at hspan
  have hdeg (j) : (Q j).val.totalDegree ≤ D := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hspan j)
    rw [← ha]
    change (S.val (∑ i, a i • v i)).totalDegree ≤ D
    simp only [map_sum, map_smul]
    exact totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le ..).trans (hd i)
  let x : Fin (m+1) → S := Fin.cons T Q
  obtain ⟨W, hW, hWd, hWz⟩ := perron_relation (S.val ∘ x)
    (fun i => Fin.cases hT hdeg i)
  have hz : aeval x W = 0 := by
    apply Subtype.val_injective (p := (· ∈ S))
    change S.val ((aeval x) W) = 0
    rw [← AlgHom.comp_apply, comp_aeval]
    exact hWz
  have hiT : IsIntegral (aeval Q : MvPolynomial (Fin m) K →ₐ[K] S).range T := by
    rw [← adjoin_range_eq_range_aeval]
    exact hInt T
  obtain ⟨U, hmon, heq, _, hle⟩ := monic_relation_of_relation Q T hQ hiT W hW hz
  exact ⟨Q, U, hspan, hle.trans hWd, hmon, heq⟩

omit [Infinite K] in
private theorem map_relation {V A A' : Type*} [CommRing A] [CommRing A'] [Algebra K A]
    [Algebra K A'] (f : A →ₐ[K] A') (x : V → A) (q : MvPolynomial V K) (hq : aeval x q = 0) :
    aeval (f ∘ x) q = 0 := by
  change aeval (fun i => f (x i)) q = 0
  rw [← comp_aeval, AlgHom.comp_apply, hq, map_zero]

set_option maxHeartbeats 1000000 in
/-- An element of a polynomially parametrized algebra satisfies a monic relation in
linear combinations of its generators. The total degree is bounded in terms of parameter
count and generator degree, independently of the number of generators. -/
theorem monic_relation_in_span (g : I → MvPolynomial (Fin m) K)
    (T : MvPolynomial (Fin m) K) (hT : T ∈ adjoin K (Set.range g))
    (hTd : T.totalDegree ≤ D) (hd : ∀ i, (g i).totalDegree ≤ D) (hD : 1 ≤ D) :
    ∃ (Q : Fin m → MvPolynomial (Fin m) K) (U : MvPolynomial (Fin (m+1)) K),
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      U.totalDegree ≤ perronSimplexBound m D ∧ (finSuccEquiv K m U).Monic ∧
      aeval (Fin.cons T Q) U = 0 := by
  classical
  let A := MvPolynomial (Fin m) K
  let B := adjoin K (Set.range g)
  let allX : Set A := Set.range X
  have hxTop : adjoin B allX = ⊤ := by
    apply top_unique
    intro a _
    induction a using MvPolynomial.induction_on with
    | C k => exact (adjoin B allX).algebraMap_mem (algebraMap K B k)
    | add p q hp hq => exact (adjoin B allX).add_mem (hp trivial) (hq trivial)
    | mul_X p i hp => exact (adjoin B allX).mul_mem (hp trivial) (subset_adjoin ⟨i, rfl⟩)
  have : Algebra.IsAlgebraic (adjoin B allX) A := ⟨fun x => by
    let z : adjoin B allX := ⟨x, by rw [hxTop]; trivial⟩
    exact isAlgebraic_algebraMap (A := A) z⟩
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_subset (R := B) allX
  let j : s → A := Subtype.val
  let : Fintype s := ((Set.finite_range (X : Fin m → A)).subset hs).fintype
  let S' := adjoin B (Set.range j)
  let S := S'.restrictScalars K
  have : Algebra.IsAlgebraic S A := hb.isAlgebraic
  let lifted (i : I) : S := algebraMap B S' ⟨g i, subset_adjoin ⟨i, rfl⟩⟩
  let ind (a : s) : S := ⟨j a, subset_adjoin ⟨a, rfl⟩⟩
  let v : I ⊕ s → S := Sum.elim lifted ind
  have hr : Set.range (S.val ∘ v) = Set.range g ∪ Set.range j := by
    ext x
    constructor
    · rintro ⟨i | i, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
  have hv : adjoin K (Set.range v) = ⊤ := by
    apply Subalgebra.map_injective (f := S.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, ← Set.range_comp, hr, adjoin_union_eq_adjoin_adjoin, Algebra.map_top,
      Subalgebra.range_val]
  let t : S := algebraMap B S' ⟨T, hT⟩
  obtain ⟨Q, U, hQ, hUd, hmon, hz⟩ := normalized_relation S v hv
    (fun i => by
      cases i with
      | inl k => exact hd k
      | inr a =>
        obtain ⟨k, hk⟩ := hs a.property
        change (j a).totalDegree ≤ D
        rw [← show X k = j a from hk, totalDegree_X]
        exact hD) t hTd
  let retractB : S' →ₐ[B] B := (aeval (fun _ : s => (0 : B))).comp hb.1.repr
  let retract : S →ₐ[K] A := B.val.comp (retractB.restrictScalars K)
  have hfix (x : B) : retract (algebraMap B S' x) = (x : A) :=
    congrArg B.val (retractB.commutes x)
  have hkill (a : s) : retract (ind a) = 0 := by
    have ha : hb.1.repr (ind a) = X a := by
      apply hb.1
      exact (hb.1.aeval_repr (ind a)).trans (aeval_X (R := B) (Subtype.val : s → A) a).symm
    change B.val (aeval (fun _ : s => (0 : B)) (hb.1.repr (ind a))) = 0
    rw [ha, aeval_X, map_zero]
  refine ⟨retract ∘ Q, U, fun k => ?_, hUd, hmon, ?_⟩
  · obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hQ k)
    change retract (Q k) ∈ _
    rw [← ha, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    cases i with
    | inl k =>
      rw [show retract (v (.inl k)) = g k from hfix _]
      exact Submodule.subset_span ⟨k, rfl⟩
    | inr a => rw [show retract (v (.inr a)) = 0 from hkill a]; exact Submodule.zero_mem _
  · have he : retract ∘ Fin.cons t Q = Fin.cons T (retract ∘ Q) := by
      funext i
      exact Fin.cases (hfix _) (fun _ => rfl) i
    rw [← he]
    exact map_relation retract _ U hz

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.GeneratorNormalization
section


/-! # Linear normalization over a prescribed infinite field of constants

The generic fibers in Sections 15.1, 15.2 and 15.4 are defined over extension fields.
Their slicing equations must use coefficients in the original field. The nonvanishing
locus of an extension-field polynomial meets the base-field grid. This allows each shear
in the linear Noether normalization argument to use base-field coefficients.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Generator

open MvPolynomial VPVNP.LinearNormalization

/-- The affine grid over an infinite subfield detects polynomials over the extension field. -/
theorem exists_base_nonzero (K : Type*) [Field K] [Infinite K] {E ι : Type*} [Field E]
    [Algebra K E] {p : MvPolynomial ι E} (hp : p ≠ 0) :
    ∃ a : ι → K, eval (algebraMap K E ∘ a) p ≠ 0 := by
  by_contra! he
  apply hp
  apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap K E))
    (fun _ => Set.infinite_range_of_injective (algebraMap K E).injective)
  intro x hx
  choose a ha using fun i => hx i (Set.mem_univ i)
  have h : x = algebraMap K E ∘ a := by
    funext i
    exact (ha i).symm
  simp [h, he]

variable {K E A : Type*} [Field K] [Infinite K] [Field E] [Algebra K E]
  [CommRing A] [Nontrivial A] [Algebra E A] [Algebra K A] [IsScalarTower K E A]

private theorem base_shear {n : ℕ} (g : Fin (n+1) → A)
    (dep : ¬ Function.Injective (aeval g : MvPolynomial (Fin (n+1)) E →ₐ[E] A)) :
    ∃ v : Fin n → K, ∀ i : Fin (n+1),
      IsIntegral (Algebra.adjoin E (Set.range (fun j : Fin n => g j.succ - v j • g 0))) (g i) := by
  classical
  rw [injective_iff_map_eq_zero] at dep
  push Not at dep
  obtain ⟨p, hp, hne⟩ := dep
  obtain ⟨w, hw⟩ := exists_base_nonzero K (mul_ne_zero (X_ne_zero (R := E) (0 : Fin (n+1)))
    (topComponent_ne_zero hne))
  rw [map_mul, mul_ne_zero_iff, eval_X] at hw
  let v := algebraMap K E ∘ w
  let slopes (j : Fin n) := w j.succ * (w 0)⁻¹
  let sh (j : Fin n) := g j.succ - slopes j • g 0
  let B := Algebra.adjoin E (Set.range sh)
  let h : Fin (n+1) → B := Fin.cons 0 (fun j => ⟨sh j, Algebra.subset_adjoin ⟨j, rfl⟩⟩)
  let x := (v 0)⁻¹ • g 0
  have coords (i : Fin (n+1)) : algebraMap B A (h i) + v i • x = g i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0 : A) + v 0 • ((v 0)⁻¹ • g 0) = _
      simp [smul_smul, show v 0 ≠ 0 from hw.1]
    · change (g j.succ - slopes j • g 0) + v j.succ • ((v 0)⁻¹ • g 0) = _
      rw [smul_smul, ← algebraMap_smul E (slopes j) (g 0)]
      simp [v, slopes]
  have root : Polynomial.aeval x (line p h v) = 0 := by
    let f : Polynomial B →ₐ[E] A := (Polynomial.aeval x).restrictScalars E
    change f (aeval _ p) = 0
    rw [MvPolynomial.comp_aeval_apply]
    have hsub : (fun i => f (Polynomial.C (h i) + Polynomial.C (algebraMap E B (v i)) *
        Polynomial.X)) = g := by
      funext i
      simpa [f, Algebra.smul_def, ← IsScalarTower.algebraMap_apply E B A] using coords i
    change aeval _ p = 0
    rw [show (fun i => f ((Polynomial.C (h i) + Polynomial.C (algebraMap E B (v i)) *
      Polynomial.X))) = g from hsub]
    exact hp
  have hx := isIntegral_of_line_root p h v x hw.2 root
  refine ⟨slopes, fun i => ?_⟩
  change IsIntegral B (g i)
  rw [← coords i]
  exact isIntegral_algebraMap.add (hx.smul (v i))

/-- Normalize an integral tuple over `E` with linear forms from the subfield `K`.
The number of surviving forms is at most the input dimension. -/
theorem normalize_over_base {n : ℕ} (g : Fin n → A)
    (hg : ∀ a : A, IsIntegral (Algebra.adjoin E (Set.range g)) a) :
    ∃ r ≤ n, ∃ Q : Fin r → A,
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      Function.Injective (aeval Q : MvPolynomial (Fin r) E →ₐ[E] A) ∧
      ∀ a : A, IsIntegral (Algebra.adjoin E (Set.range Q)) a := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, g, fun j => j.elim0, ?_, hg⟩
    intro p q eq
    rw [eq_C_of_isEmpty p, eq_C_of_isEmpty q] at eq ⊢
    exact congrArg C ((algebraMap E A).injective (by simpa only [aeval_C] using eq))
  | succ n ih =>
    by_cases hi : Function.Injective (aeval g : MvPolynomial (Fin (n+1)) E →ₐ[E] A)
    · exact ⟨_, le_rfl, g, fun j => Submodule.subset_span ⟨j, rfl⟩, hi, hg⟩
    obtain ⟨v, hv⟩ := base_shear (K := K) g hi
    let g' (j : Fin n) := g j.succ - v j • g 0
    obtain ⟨r, hr, Q, hQ, hinj, hint⟩ := ih g' (fun a =>
      integral_over_new_generators (Algebra.adjoin E (Set.range g')) g hv a (hg a))
    have hs : Submodule.span K (Set.range g') ≤ Submodule.span K (Set.range g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.succ, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    exact ⟨r, hr.trans (Nat.le_succ _), Q, fun j => hs (hQ j), hinj, hint⟩

end Generator

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.EffectiveNullstellensatz
section


/-! # The effective weak Nullstellensatz bound for the evaluator

Section 8.2 uses the multiplier bound `(2D)^(4(n+2))` over algebraically
closed fields. We prove it using the graph of the equation values, a linear
Noether normalization, and a bounded Perron relation. Integral closedness
makes the minimal relation monic, and taking its top parameter coefficient
gives a bounded certificate. This also supplies the effective hypothesis
in the Macaulay row test of Appendix D.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

/-- Every inconsistent degree-`D` system in `n` variables has a certificate of the
explicit degree used in the paper. The equation count and the characteristic are arbitrary. -/
theorem effective_weakCertificateBound (E I : Type*) [Field E] [IsAlgClosed E] [Fintype I]
    {n D : ℕ} (hD : 3 ≤ D) :
    WeakCertificateBound E I n D ((2 * D) ^ (4 * (n + 2))) := by
  classical
  intro F hF hno
  obtain ⟨Q, hQ, hinj, hint⟩ := LinearNormalization.exists_linear_normalization
    (graphGenerator F) (graphGenerator_adjoin F hno)
  let T : MvPolynomial (Fin (n+1)) E := X 0
  let g : Fin ((n+1)+1) → MvPolynomial (Fin (n+1)) E := Fin.cons T Q
  have hd (j : Fin ((n+1)+1)) : (g j).totalDegree ≤ D+1 :=
    Fin.cases (by simp [g, T]) (fun i => graphGenerator_span_degree F hF (hQ i)) j
  obtain ⟨W, hW, hWdeg, hWzero⟩ := perron_relation g hd
  obtain ⟨U, hmonic, hzero, _, hdeg⟩ := monic_relation_of_relation Q T hinj (hint T) W hW hWzero
  obtain ⟨A, hA, hcert⟩ := graph_monic_certificate F hF Q hQ U (hdeg.trans hWdeg) hmonic hzero
  refine ⟨A, fun i => (hA i).trans ?_, hcert⟩
  apply le_trans _ (perronSimplexBound_le_paper_envelope hD)
  let B := perronSimplexBound (n + 1) (D + 1)
  change (D + 1) * B ≤ 2 * (D + 1) * (B + 1)^2
  exact Nat.mul_le_mul (by omega) (by nlinarith only [Nat.zero_le (B*B)])

/-- The actual effective bound in the evaluator's row-space test for radical membership.
The tested polynomial and the matrix may be defined over a smaller base field. -/
theorem row_test_effective {K E I : Type*} [Field K] [Field E] [Algebra K E] [IsAlgClosed E]
    [Fintype I] {n d R₀ P : ℕ} (hd : 3 ≤ d) (F : I → MvPolynomial (Fin n) K)
    (f : MvPolynomial (Fin n) K) (hF : ∀ i, (F i).totalDegree ≤ d) (hf : f.totalDegree ≤ R₀)
    (hP : (2 * max d (R₀+1)) ^ (4 * (n+3)) ≤ P) (hpos : P ≠ 0) :
    let H := (2 * max d (R₀+1)) ^ (4 * (n+3))
    (∀ x : Fin n → E, (∀ i, aeval x (F i) = 0) → aeval x f = 0) ↔
      coefficientRow (H + P * R₀ + d) (f ^ P) ∈ Submodule.span K
        (Set.range (macaulayMatrix F (H + P * R₀) (H + P * R₀ + d)).row) :=
  row_test_of_weakCertificateBound F f hP hpos hF hf
    (effective_weakCertificateBound E (Option I) (hd.trans (le_max_left ..)))

end RadicalCertificate

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.HittingSetHasseCircuit
section


/-! # Hasse coefficient extraction on circuits

Interpolation in one scalar variable bounds the circuit size of a Hasse
derivative without dividing by a factorial. This works in every characteristic
over the infinite ambient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace HittingSet

open MvPolynomial VPVNP
open scoped Classical

variable {K σ : Type*} [Field K]

/-- Summing finitely many circuit outputs costs at most one addition per summand. -/
theorem circuitSize_finsetSum_le {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial σ K)
    (T : ℕ) (h : ∀ i ∈ S, circuitSize (f i) ≤ T) :
    circuitSize (∑ i ∈ S, f i) ≤ S.card * (T+1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (circuitSize_C (σ := σ) (0 : K)).le
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    exact (circuitSize_binOp_le .add (f i) _).trans (by
      have h1 := h i (Finset.mem_insert_self ..)
      have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      omega)

/-- The designated free variable `none` is shifted by a field scalar. -/
noncomputable def shiftZ (a : K) (p : MvPolynomial (Option σ) K) : MvPolynomial (Option σ) K :=
  aeval (fun j => j.elim (X none + C a) (fun i => X (some i))) p

/-- A single additional shared gate implements the scalar shift in the distinguished variable. -/
theorem circuitSize_shiftZ (a : K) (p : MvPolynomial (Option σ) K) :
    circuitSize (shiftZ a p) ≤ 1 + circuitSize p := by
  let P : Program K (Option σ) 1 := Program.snoc .nil .add (.var none) (.const a)
  let r : Option σ → Ref K (Option σ) 1 := fun j => j.elim (.gate 0) (fun i => .var (some i))
  have hr : (fun j => (⟨P, r j⟩ : Circuit K (Option σ) 1).polynomial) =
      fun j => j.elim (X none + C a) (fun i => X (some i)) := by
    funext j
    cases j <;> rfl
  simpa only [shiftZ, hr] using circuitSize_aeval_shared P r p

private theorem eval_shiftZ (a z : K) (y : σ → K) (p : MvPolynomial (Option σ) K) :
    eval (fun j => j.elim z y) (shiftZ a p) = eval (fun j => j.elim (z+a) y) p := by
  rw [shiftZ, eval_substitute]
  congr 2
  funext j
  cases j <;> simp

/-- A Hasse derivative of a polynomial of individual degree below the number of nodes is
a fixed scalar linear combination of translates, including in positive characteristic. -/
theorem hasse_eq_sum_shiftZ [Infinite K] (S : Finset K) (k : ℕ)
    (B : Polynomial (MvPolynomial σ K)) (hdeg : B.natDegree < S.card) :
    (optionEquivLeft K σ).symm (B.hasseDeriv k) =
      ∑ a ∈ S, shiftZ a ((optionEquivLeft K σ).symm B) *
        C ((Lagrange.basis S id a).coeff k) := by
  classical
  apply MvPolynomial.funext
  intro x
  let y : σ → K := x ∘ some
  let z := x none
  have hx : x = fun j => j.elim z y := by funext j; cases j <;> rfl
  rw [hx, optionEquivLeft_elim_eval, AlgEquiv.apply_symm_apply, ← Polynomial.hasseDeriv_map,
    ← Polynomial.taylor_coeff]
  let T := Polynomial.taylor z (B.map (eval y))
  have hd : T.degree < S.card := by
    refine T.degree_le_natDegree.trans_lt ?_
    exact_mod_cast ((Polynomial.natDegree_taylor ..).trans_le (Polynomial.natDegree_map_le ..)).trans_lt hdeg
  have hI := Lagrange.eq_interpolate (v := id) (s := S) Function.injective_id.injOn hd
  change T.coeff k = _
  conv_lhs => rw [hI, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
  simp only [map_sum, map_mul, eval_C, Polynomial.coeff_C_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [eval_shiftZ, optionEquivLeft_elim_eval, AlgEquiv.apply_symm_apply]
  simp [T, Polynomial.taylor_apply, Polynomial.eval_comp, add_comm]

/-- With `D+1` scalar nodes and a size-`m` input, extraction costs at most
`(D+1)*(m+3)` binary gates, independently of the characteristic or derivative order. -/
theorem circuitSize_hasse_le [Infinite K] (D k : ℕ) (B : Polynomial (MvPolynomial σ K))
    (hD : B.natDegree ≤ D) :
    circuitSize ((optionEquivLeft K σ).symm (B.hasseDeriv k)) ≤
      (D+1) * (circuitSize ((optionEquivLeft K σ).symm B) + 3) := by
  classical
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq K (D+1)
  rw [hasse_eq_sum_shiftZ S k B (by omega)]
  let m := circuitSize ((optionEquivLeft K σ).symm B)
  refine (circuitSize_finsetSum_le S _ (m+2) ?_).trans_eq ?_
  · intro a _
    apply (circuitSize_binOp_le .mul ..).trans
    simp only [circuitSize_C, add_zero]
    have h := circuitSize_shiftZ a ((optionEquivLeft K σ).symm B)
    omega
  · rw [hS]

end HittingSet

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchSpecializationRelations
section


/-!
# The finite matrix of polynomial relations

In Lemma 9.1 the rows record the coefficients of bounded-degree monomials after
substitution by a polynomial map. A point in the image closure gives a row
expression for its monomial evaluations over the field of definition. Conversely
a row expression after reduction kills every bounded-degree relation, including
relations whose coefficients belong to an extension of the residue field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open MvPolynomial
open scoped Matrix

/-- Exponent vectors of monomials of total degree at most `D`. -/
def BoundedMonomial (σ : Type*) (D : ℕ) := {m : σ →₀ ℕ // m.degree ≤ D}

noncomputable instance {σ : Type*} [Finite σ] (D : ℕ) : Fintype (BoundedMonomial σ D) :=
  (Finsupp.finite_of_degree_le (σ := σ) D).fintype

/-- The substitution matrix of Lemma 9.1 with every monomial of degree at most `D`
as a column and every parameter monomial of degree at most `d * D` as a row. -/
noncomputable def relationMatrix {ι σ R : Type*} [CommSemiring R]
    (Y : ι → MvPolynomial σ R) (d D : ℕ) :
    Matrix (BoundedMonomial σ (d * D)) (BoundedMonomial ι D) R :=
  fun a b => (b.val.prod fun i e => Y i ^ e).coeff a.val

/-- Monomial evaluations at the proposed point of the image closure. -/
noncomputable def pointRow {ι R : Type*} [CommSemiring R] (c : ι → R) (D : ℕ) :
    BoundedMonomial ι D → R := fun b => b.val.prod fun i e => c i ^ e

/-- The polynomial image as a set of points in affine space. -/
def polynomialImage {ι σ K : Type*} [CommSemiring K] (Y : ι → MvPolynomial σ K) :
    Set (ι → K) := Set.range fun x : σ → K => fun i => eval x (Y i)

/-- Row expressions commute with reduction of coefficients and with field extension. -/
theorem map_rowExpression {m n R S : Type*} [Fintype m] [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {A : Matrix m n R} {w : m → R} {u : n → R}
    (hw : w ᵥ* A = u) : (f ∘ w) ᵥ* A.map f = f ∘ u := by
  funext j
  exact (f.map_vecMul A w j).symm.trans (congrArg f (congrFun hw j))

/-- Substitution followed by coefficient reduction gives the reduced matrix. -/
theorem relationMatrix_map {ι σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (Y : ι → MvPolynomial σ R) (d D : ℕ) :
    relationMatrix (fun i => map f (Y i)) d D = (relationMatrix Y d D).map f := by
  ext a b
  simp only [relationMatrix, Matrix.map_apply, Finsupp.prod]
  rw [← coeff_map, map_prod]
  simp only [map_pow]

/-- Reduction of the evaluation point gives the reduced row of monomial values. -/
theorem pointRow_map {ι R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (c : ι → R) (D : ℕ) :
    pointRow (f ∘ c) D = f ∘ pointRow c D := by
  funext b
  simp [pointRow, Finsupp.prod, map_prod]

/-- The annihilator of the kernel is the row space, written using explicit row weights. -/
theorem rowExpression_iff {m n K : Type*} [Fintype m] [Fintype n] [Field K]
    (A : Matrix m n K) (u : n → K) :
    (∃ w : m → K, w ᵥ* A = u) ↔ ∀ v : n → K, A *ᵥ v = 0 → u ⬝ᵥ v = 0 := by
  classical
  constructor
  · rintro ⟨w, rfl⟩ v hv
    rw [← Matrix.dotProduct_mulVec, hv, dotProduct_zero]
  · intro h
    let φ : (n → K) →ₗ[K] K := ∑ i, u i • LinearMap.proj i
    have hφ (v : n → K) : φ v = u ⬝ᵥ v := by
      simp [φ, dotProduct, LinearMap.sum_apply]
    have hm : φ ∈ LinearMap.range A.mulVecLin.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact fun v hv => (hφ v).trans (h v hv)
    obtain ⟨ψ, hψ⟩ := hm
    let w (i : m) := ψ (fun j => if i = j then 1 else 0)
    refine ⟨w, ?_⟩
    funext j
    have he := DFunLike.congr_fun hψ (Pi.single j 1)
    change ψ (A *ᵥ Pi.single j 1) = φ (Pi.single j 1) at he
    rw [Matrix.mulVec_single_one, hφ, dotProduct_single_one] at he
    rw [LinearMap.pi_apply_eq_sum_univ] at he
    simpa only [Matrix.vecMul, dotProduct, w, smul_eq_mul, Matrix.col_apply, mul_comm] using he

private noncomputable def equation {ι K : Type*} [Finite ι] [CommSemiring K] {D : ℕ}
    (v : BoundedMonomial ι D → K) : MvPolynomial ι K :=
  ∑ b, monomial b.val (v b)

private theorem equation_eval {ι K : Type*} [Finite ι] [CommSemiring K] {D : ℕ}
    (c : ι → K) (v : BoundedMonomial ι D → K) :
    eval c (equation v) = pointRow c D ⬝ᵥ v := by
  simp only [equation, map_sum, eval_monomial, pointRow, dotProduct, mul_comm]

private theorem equation_aeval {ι σ K : Type*} [Finite ι] [CommSemiring K] {D : ℕ}
    (Y : ι → MvPolynomial σ K) (v : BoundedMonomial ι D → K) :
    aeval Y (equation v) = ∑ b, v b • (b.val.prod fun i e => Y i ^ e) := by
  simp only [equation, map_sum, aeval_monomial, smul_eq_C_mul, algebraMap_eq]

private theorem equation_coeff {ι σ K : Type*} [Finite ι] [CommSemiring K] (d D : ℕ)
    (Y : ι → MvPolynomial σ K) (v : BoundedMonomial ι D → K) (a : BoundedMonomial σ (d * D)) :
    (aeval Y (equation v)).coeff a.val = (relationMatrix Y d D *ᵥ v) a := by
  simp only [equation_aeval, coeff_sum, coeff_smul, smul_eq_mul, relationMatrix, Matrix.mulVec,
    dotProduct, mul_comm]

private theorem equation_aeval_degree {ι σ K : Type*} [Finite ι] [CommSemiring K] {d D : ℕ}
    (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d) (v : BoundedMonomial ι D → K) :
    (aeval Y (equation v)).totalDegree ≤ d * D := by
  rw [equation_aeval]
  apply totalDegree_finsetSum_le
  intro b _
  apply (totalDegree_smul_le _ _).trans
  calc
    _ ≤ ∑ i ∈ b.val.support, (Y i ^ b.val i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ b.val.support, b.val i * d := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hY i))
    _ ≤ d * D := by
      rw [← Finset.sum_mul, Nat.mul_comm d D]
      exact Nat.mul_le_mul_right _ b.property

private theorem substitution_eq_zero_iff {ι σ K : Type*} [Finite ι] [CommSemiring K] {d D : ℕ}
    (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d) (v : BoundedMonomial ι D → K) :
    aeval Y (equation v) = 0 ↔ relationMatrix Y d D *ᵥ v = 0 := by
  constructor
  · intro he
    funext a
    rw [← equation_coeff, he]
    rfl
  · intro hm
    apply MvPolynomial.ext
    intro a
    by_cases h : a ∈ (aeval Y (equation v)).support
    · have ha := (le_totalDegree h).trans (equation_aeval_degree Y hY v)
      exact (equation_coeff d D Y v ⟨a, ha⟩).trans (congrFun hm ⟨a, ha⟩)
    · exact notMem_support_iff.mp h

private theorem equation_of_coeff {ι K : Type*} [Finite ι] [CommSemiring K] {D : ℕ}
    (q : MvPolynomial ι K) (hq : q.totalDegree ≤ D) :
    equation (fun b : BoundedMonomial ι D => q.coeff b.val) = q := by
  classical
  apply MvPolynomial.ext
  intro a
  rw [equation, coeff_sum]
  by_cases h : a.degree ≤ D
  · let b : BoundedMonomial ι D := ⟨a, h⟩
    have he (i : BoundedMonomial ι D) : i.val = a ↔ i = b :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [coeff_monomial, he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  · have he (i : BoundedMonomial ι D) : i.val ≠ a := fun hi => h (hi ▸ i.property)
    simp only [coeff_monomial, he, ite_false, Finset.sum_const_zero]
    exact (notMem_support_iff.mp (fun ha => h ((le_totalDegree ha).trans hq))).symm

private theorem eval_substitute {ι σ K : Type*} [CommSemiring K]
    (Y : ι → MvPolynomial σ K) (q : MvPolynomial ι K) (x : σ → K) :
    eval x (aeval Y q) = eval (fun i => eval x (Y i)) q := by
  change eval x (eval₂ C Y q) = _
  rw [eval_eval₂]
  have he : (eval x).comp C = RingHom.id K := by ext; simp
  rw [he, eval₂_id]

/-- Over an infinite field, equations on the image are exactly the kernel of
formal polynomial substitution. -/
theorem vanishes_on_polynomialImage_iff {ι σ K : Type*} [Field K] [Infinite K]
    (Y : ι → MvPolynomial σ K) (q : MvPolynomial ι K) :
    (∀ y ∈ polynomialImage Y, eval y q = 0) ↔ aeval Y q = 0 := by
  constructor
  · intro hv
    apply MvPolynomial.funext
    intro x
    rw [eval_substitute, hv _ ⟨x, rfl⟩, map_zero]
  · rintro hv _ ⟨x, rfl⟩
    rw [← eval_substitute, hv, map_zero]

/-- Relabeling the parameters of a polynomial map leaves its image fixed. -/
theorem polynomialImage_rename {ι σ τ K : Type*} [CommSemiring K]
    (e : σ ≃ τ) (Y : ι → MvPolynomial σ K) :
    polynomialImage (fun i => rename e (Y i)) = polynomialImage Y := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x ∘ e, funext fun i => (eval_rename e x (Y i)).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x ∘ e.symm, funext fun i => ?_⟩
    change eval (x ∘ e.symm) (rename e (Y i)) = eval x (Y i)
    rw [eval_rename, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

/-- An actual affine image-closure point satisfies the row criterion at every degree cutoff. -/
theorem rowExpression_of_mem_imageClosure {ι σ K : Type*} [Finite ι] [Finite σ] [Field K]
    {d : ℕ} (D : ℕ) (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (c : ι → K) (hc : c ∈ imageClosure (polynomialImage Y)) :
    ∃ w, w ᵥ* relationMatrix Y d D = pointRow c D := by
  apply (rowExpression_iff _ _).2
  intro v hv
  rw [← equation_eval]
  apply hc
  rintro _ ⟨x, rfl⟩
  rw [← eval_substitute, (substitution_eq_zero_iff Y hY v).2 hv, map_zero]

/-- Over an infinite field every bounded-degree equation vanishing on the polynomial
image vanishes at a point whose monomial values have a row expression. -/
theorem vanishes_of_rowExpression {ι σ K : Type*} [Finite ι] [Finite σ] [Field K] [Infinite K]
    {d D : ℕ} (Y : ι → MvPolynomial σ K) (c : ι → K)
    (hr : ∃ w, w ᵥ* relationMatrix Y d D = pointRow c D)
    (q : MvPolynomial ι K) (hq : q.totalDegree ≤ D)
    (hvan : ∀ y ∈ polynomialImage Y, eval y q = 0) : eval c q = 0 := by
  let v (b : BoundedMonomial ι D) := q.coeff b.val
  have he : equation v = q := equation_of_coeff q hq
  have hzero := (vanishes_on_polynomialImage_iff Y q).1 hvan
  rw [← he, equation_eval]
  apply (rowExpression_iff _ _).1 hr
  funext a
  rw [← equation_coeff, he, hzero]
  rfl

/-- The row expression can be chosen in the field of definition even when the
image-closure hypothesis is given over its algebraic closure or another field extension. -/
theorem rowExpression_of_mem_imageClosure_extension {ι σ K E : Type*}
    [Finite ι] [Finite σ] [Field K] [Field E] (f : K →+* E) {d : ℕ} (D : ℕ)
    (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d) (c : ι → K)
    (hc : f ∘ c ∈ imageClosure (polynomialImage (fun i => map f (Y i)))) :
    ∃ w, w ᵥ* relationMatrix Y d D = pointRow c D := by
  have hg (i : ι) : (map f (Y i)).totalDegree ≤ d :=
    (Finset.sup_mono (support_map_subset f (Y i))).trans (hY i)
  have he := rowExpression_of_mem_imageClosure D _ hg _ hc
  rw [relationMatrix_map, pointRow_map] at he
  apply (rowExpression_iff _ _).2
  intro v hv
  have hm : (relationMatrix Y d D).map f *ᵥ (f ∘ v) = 0 := by
    funext a
    rw [← f.map_mulVec, hv]
    exact f.map_zero
  apply f.injective
  rw [f.map_dotProduct, f.map_zero]
  exact (rowExpression_iff _ _).1 he _ hm

/-- A residue-field row expression implies vanishing of every bounded-degree
image equation over any infinite extension, including the algebraic closure. -/
theorem vanishes_of_rowExpression_extension {ι σ K E : Type*}
    [Finite ι] [Finite σ] [Field K] [Field E] [Infinite E] (f : K →+* E) {d D : ℕ}
    (Y : ι → MvPolynomial σ K) (c : ι → K)
    (hr : ∃ w, w ᵥ* relationMatrix Y d D = pointRow c D)
    (q : MvPolynomial ι E) (hq : q.totalDegree ≤ D)
    (hvan : ∀ y ∈ polynomialImage (fun i => map f (Y i)), eval y q = 0) :
    eval (f ∘ c) q = 0 := by
  obtain ⟨w, hw⟩ := hr
  apply vanishes_of_rowExpression (d := d) (D := D) _ _ _ q hq hvan
  rw [relationMatrix_map, pointRow_map]
  exact ⟨f ∘ w, map_rowExpression f hw⟩

end BranchSpecialization

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.DecisionRecipe
section


/-! # The affine recipes of Section 15

A recipe starts from affine space, takes products, chooses irreducible
components of cuts by equations, and takes closures of rational images.
Circuit systems share gates across their outputs. All geometric operations
are on affine points with the Zariski image closure.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open VPVNP MvPolynomial
open scoped Classical

universe u
variable {K : Type u} [Field K] {I J : Type}

/-- A family of polynomial outputs computed by one shared straight-line program. -/
structure System (K : Type u) (I O : Type) where
  /-- Number of binary gates. -/
  gates : ℕ
  /-- The program shared by every equation or map coordinate. -/
  program : Program K I gates
  /-- The reference read by each output. -/
  output : O → Ref K I gates

/-- Evaluate all outputs of a circuit system at a point. -/
def System.values {O : Type} (s : System K I O) (x : I → K) (j : O) : K :=
  (Circuit.mk s.program (s.output j)).eval id x

/-- Charge binary gates once, distinct inputs once, and each requested output. -/
noncomputable def System.size {O : Type} [Fintype O] (s : System K I O) : ℕ :=
  s.gates + ((programInputs s.program).toFinset ∪
    Finset.univ.biUnion (fun j => (inputOf (s.output j)).toFinset)).card + Fintype.card O

/-- A polynomial vanishes at every point of a set. -/
def VanishesOn (V : Set (I → K)) (p : MvPolynomial I K) : Prop := ∀ x ∈ V, eval x p = 0

/-- Affine irreducibility, using primality of the vanishing ideal. -/
def Irreducible (V : Set (I → K)) : Prop :=
  V.Nonempty ∧ ∀ p q : MvPolynomial I K, VanishesOn V (p * q) → VanishesOn V p ∨ VanishesOn V q

/-- The polynomial definition agrees with primality of the actual vanishing ideal. -/
theorem irreducible_iff_prime (V : Set (I → K)) :
    Irreducible V ↔ (vanishingIdeal K V).IsPrime := by
  constructor
  · rintro ⟨⟨x, hx⟩, hp⟩
    refine ⟨?_, fun {p q} => hp p q⟩
    intro h
    have h1 : (1 : MvPolynomial I K) ∈ vanishingIdeal K V := h ▸ Submodule.mem_top
    exact one_ne_zero (by simpa using h1 x hx : (1 : K) = 0)
  · intro h
    refine ⟨?_, fun _ _ => h.mem_or_mem⟩
    by_contra! he
    rw [he, vanishingIdeal_empty] at h
    exact h.ne_top rfl

/-- Components are maximal nonempty irreducible closed subsets of the given cut. -/
def IsComponent (C V : Set (I → K)) : Prop :=
  C ⊆ V ∧ imageClosure C = C ∧ Irreducible C ∧
    ∀ D, D ⊆ V → imageClosure D = D → Irreducible D → C ⊆ D → D ⊆ C

/-- A polynomial numerator and denominator for every output, sharing one circuit. -/
abbrev RationalSystem (K : Type u) (I J : Type) := System K I (J ⊕ J)

/-- Common regular domain of a rational map. -/
def rationalDomain (f : RationalSystem K I J) : Set (I → K) :=
  {x | ∀ j, f.values x (.inr j) ≠ 0}

/-- Affine output coordinates on the regular domain. -/
def rationalValue (f : RationalSystem K I J) (x : I → K) (j : J) : K :=
  f.values x (.inl j) / f.values x (.inr j)

/-- A recipe with its precise affine output set and charged construction-tree size.
Free choice of a component appears only at an equation-cut node. -/
inductive Recipe (K : Type u) [Field K] : (I : Type) → Set (I → K) → ℕ → Prop
  | affine (I : Type) [Fintype I] : Recipe K I Set.univ (1 + Fintype.card I)
  | product {I J : Type} [Fintype I] [Fintype J] {V : Set (I → K)} {W : Set (J → K)} {v w : ℕ}
      (left : Recipe K I V v) (right : Recipe K J W w) :
      Recipe K (I ⊕ J) {z | z ∘ Sum.inl ∈ V ∧ z ∘ Sum.inr ∈ W}
        (v + w + 1 + Fintype.card (I ⊕ J))
  | cut {I O : Type} [Fintype I] [Fintype O] {V C : Set (I → K)} {v : ℕ}
      (parent : Recipe K I V v) (eqns : System K I O)
      (component : IsComponent C (V ∩ {x | ∀ j, eqns.values x j = 0})) :
      Recipe K I C (v + 1 + Fintype.card I + eqns.size)
  | image {I J : Type} [Fintype J] {V : Set (I → K)} {v : ℕ}
      (parent : Recipe K I V v) (f : RationalSystem K I J)
      (regular : (V ∩ rationalDomain f).Nonempty) :
      Recipe K J (imageClosure (rationalValue f '' (V ∩ rationalDomain f)))
        (v + 1 + Fintype.card J + f.size)

/-- Each output coordinate of a polynomial map is a formal polynomial in the input coordinates. -/
def polynomialImage (f : J → MvPolynomial I K) : Set (J → K) :=
  Set.range (fun (x : I → K) j => eval x (f j))

/-- Polynomially parametrized sets over an infinite field have irreducible image closure. -/
theorem irreducible_polynomialImage [Infinite K] (f : J → MvPolynomial I K) :
    Irreducible (imageClosure (polynomialImage f)) := by
  have pull (p : MvPolynomial J K) (x : I → K) :
      eval x (eval₂Hom C f p) = eval (fun j => eval x (f j)) p := by
    change eval x (eval₂ C f p) = _
    rw [eval_eval₂, show (eval x).comp C = RingHom.id K by ext; simp, eval₂_id]
  refine ⟨⟨_, subset_imageClosure _ ⟨(fun _ : I => (0 : K)), rfl⟩⟩, ?_⟩
  intro p q hpq
  have hz : eval₂Hom C f (p * q) = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [pull, map_zero]
    exact hpq _ (subset_imageClosure _ ⟨x, rfl⟩)
  rw [map_mul, mul_eq_zero] at hz
  have lift (r : MvPolynomial J K) (hr : eval₂Hom C f r = 0) :
      VanishesOn (imageClosure (polynomialImage f)) r := by
    intro y hy
    apply hy
    rintro _ ⟨x, rfl⟩
    rw [← pull, hr, map_zero]
  exact hz.imp (lift p) (lift q)

/-- The product criterion forces an irreducible set into a single member of
any finite closed cover. No bound on the cardinality of the cover is needed. -/
theorem subset_member_of_finite_closed_cover {V : Set (I → K)} (hirr : Irreducible V)
    (cover : Finset (Set (I → K))) (hclosed : ∀ W ∈ cover, imageClosure W = W)
    (hcover : V ⊆ ⋃₀ (cover : Set (Set (I → K)))) :
    ∃ W ∈ cover, V ⊆ W := by
  classical
  by_contra! hn
  have sep (W : Set (I → K)) (hW : W ∈ cover) :
      ∃ p : MvPolynomial I K, VanishesOn W p ∧ ¬ VanishesOn V p := by
    obtain ⟨x, hx, hxW⟩ := Set.not_subset.mp (hn W hW)
    rw [← hclosed W hW] at hxW
    change ¬ ∀ q : MvPolynomial I K, VanishesOn W q → eval x q = 0 at hxW
    push Not at hxW
    obtain ⟨p, hp, hx'⟩ := hxW
    exact ⟨p, hp, fun h => hx' (h _ hx)⟩
  choose p hp hbad using sep
  let factors (w : cover) := p w.val w.property
  have allzero : VanishesOn V (∏ w : cover, factors w) := by
    intro x hx
    obtain ⟨W, hW, hxW⟩ := hcover hx
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨W, hW⟩ : cover)) (hp W hW x hxW)
  have prime := (irreducible_iff_prime V).mp hirr
  change (∏ w : cover, factors w) ∈ vanishingIdeal K V at allzero
  obtain ⟨w, _, hw⟩ := prime.prod_mem_iff.mp allzero
  exact hbad w.val w.property hw

end Decision

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurveBoxPole
section


/-! # Pole and bit bounds for the box tests of §10.2

Expand each ratio of a box monomial by the chart Jacobian at the actual DVR.
Its bounded eliminant controls the order even when a coordinate has a pole.
The finite-field basis scalar and the derivative of the regular deformation
parameter then give the same bound for the differential used in the pin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Residue ResidueBox ResiduePins Residue.JetRing Module

/-- Expansion of the evaluated chart Jacobian determinant agrees with evaluating
that same determinant in the completion. -/
theorem map_chartJacobian_det {E K L σ : Type*} [Field E] [Field K] [Field L]
    [Fintype σ] [DecidableEq σ] (φ : E →+* K) (ρ : K →+* L) (t : K) (x : σ → K)
    (g : σ → MvPolynomial (Option σ) E) :
    ρ (chartJacobian φ (fun i => i.elim t x) g).det =
      (chartJacobian (ρ.comp φ) (fun i => i.elim (ρ t) (ρ ∘ x)) g).det := by
  rw [ρ.map_det]
  congr 1
  ext i j
  change ρ (MvPolynomial.eval₂Hom φ _ _) = MvPolynomial.eval₂Hom _ _ _
  rw [MvPolynomial.map_eval₂Hom]
  congr 2
  funext k
  cases k <;> rfl

set_option maxHeartbeats 1000000 in
/-- The pole bound for every concrete differential `b x^α t^j dt/J`
in the finite residue-pin basis, including negative time powers. -/
theorem box_test_pole_bound {E L σ β : Type*} [Field E] [Finite E] [Field L]
    [Algebra E L] [Algebra (Polynomial E) L] [Algebra (FractionRing (Polynomial E)) L]
    [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) L] [Fintype σ] [DecidableEq σ]
    (V : ValuationSubring L) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
    [CharP V p] [CharP (IsLocalRing.ResidueField V) p] [Finite (IsLocalRing.ResidueField V)]
    [Algebra (ZMod p) E] (s : V) (hs : Irreducible s) (t : Lˣ)
    (ht : (t : L) = algebraMap (Polynomial E) L Polynomial.X) (h0 : (t : L) ∈ V.nonunits)
    (x : σ → L) (R : σ → Polynomial (Polynomial E))
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (hne : ∀ i, R i ≠ 0) (hroot : ∀ i,
      Polynomial.aeval (x i) ((R i).map (algebraMap (Polynomial E) (FractionRing (Polynomial E)))) = 0)
    (C : ℕ) (hC : ∀ i, (R i).natDegree ≤ C) (g : σ → MvPolynomial (Option σ) E)
    (H D : ℕ) (B : Basis β (ZMod p) E)
    (hQ : ∀ e : {a : Exponent σ // InBox H a}, ∃ Q : Polynomial (Polynomial E), Q ≠ 0 ∧
      (∀ j ∈ Q.support, (Q.coeff j).natDegree ≤ D) ∧
      Q.eval₂ (algebraMap (Polynomial E) L)
        ((t : L) ^ (e.val none) * (∏ i, x i ^ (e.val (some i)).toNat) /
          (chartJacobian (algebraMap E L) (fun i => i.elim (t : L) x) g).det) = 0) :
    let ρ := branchLaurentExpansion p s hs L
    let φ := ρ.comp (algebraMap E L)
    let τ := Units.map ρ.toMonoidHom t
    let J := (chartJacobian φ (fun i => i.elim (τ : LaurentSeries _) (ρ ∘ x)) g).det
    ∀ i : Index β σ H, -((D * C ^ Fintype.card σ : ℕ) : ℤ) ≤
      (evaluate φ (ρ ∘ x) τ (test B i) * (LaurentSeries.derivative (IsLocalRing.ResidueField V) (τ : LaurentSeries _) / J)).order := by
  let ρ := branchLaurentExpansion p s hs L
  let τ := Units.map ρ.toMonoidHom t
  let φ := ρ.comp (algebraMap E L)
  let J := (chartJacobian (algebraMap E L) (fun i => i.elim (t : L) x) g).det
  have fin := (finrank_le_of_bivariate_eliminants x R hgen hne hroot C hC).1
  have ht₀ := ht ▸ h0
  have hτ : 0 < (ρ (t : L)).order := by
    rw [ht]
    exact (completed_order_le_degree V p s hs ht₀).1
  dsimp only
  intro i
  obtain ⟨Q, hneQ, hD, hw⟩ := hQ i.2
  let w := (t : L) ^ (i.2.val none) * (∏ k, x k ^ (i.2.val (some k)).toNat) / J
  have hp := completed_eliminant_pole_bound V p s hs ht₀ x R hgen hne hroot C hC Q hneQ D hD w hw
  have h := order_bound_of_test_differential φ (B i.1) (ρ (t : L)) (ρ w) hτ _ hp
  rw [evaluate_test]
  change _ ≤ (φ (B i.1) * (↑(τ ^ i.2.val none) * ∏ k, ρ (x k) ^ (i.2.val (some k)).toNat) *
    (LaurentSeries.derivative (IsLocalRing.ResidueField V) (ρ (t : L)) / (chartJacobian φ _ g).det)).order
  have hJ : ρ J = (chartJacobian φ (fun j => j.elim (τ : LaurentSeries _) (ρ ∘ x)) g).det :=
    map_chartJacobian_det (algebraMap E L) ρ (t : L) x g
  rw [← hJ]
  have he : ρ w = (↑(τ ^ i.2.val none) * ∏ k, ρ (x k) ^ (i.2.val (some k)).toNat) / ρ J := by
    simp only [w, map_div₀, map_mul, map_zpow₀, map_prod, map_pow, Units.val_zpow_eq_zpow_val]
    rfl
  rw [he] at h
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, J] using h

/-- The first extraction power used by the residue matrices takes at most the
sum of the bit bounds for the field, the parameter degree and all coordinate degrees. -/
theorem pin_power_bit_bound {q k D C h a b c : ℕ} (hk : k ≤ 2 ^ a) (hD : D ≤ 2 ^ b)
    (hC : C ≤ 2 ^ c) (hq : q ≤ k * max (D * C ^ h) 1) :
    Nat.clog 2 q ≤ a + b + c * h := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.add_assoc, pow_add, pow_add, pow_mul]
  refine hq.trans (Nat.mul_le_mul hk (max_le ?_ ?_))
  · exact Nat.mul_le_mul hD (Nat.pow_le_pow_left hC _)
  · exact Nat.one_le_iff_ne_zero.mpr (by positivity)

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.SliceGeometry
section


/-!
# A nonempty finite geometric slice with short affine cuts

Section 8.2 needs a finite geometric slice whose cardinality and base-field
cardinality have polynomial bit length. The construction here uses the same
effective weak Nullstellensatz bound `H` needed for characteristic descent.
A one-parameter Macaulay matrix detects each coordinate image. Outside the
exceptional roots of two minors its rank comparison is constant. Coordinate
pins consequently suffice to produce a finite slice.

The resulting point bound is `(2 * (H + d + 1)^t)^t`. Section 8.2's
projective Bézout argument gives the sharper bound `d^(t+1)`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SliceGeometry

open MvPolynomial RadicalCertificate

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
variable {ι : Type*} [Fintype ι] {t : ℕ}

/-- A monotone upper bound on the exceptional scalar count, independent of
the pins already chosen. -/
def projectionBound (t H d : ℕ) := 2 * (H + d + 1) ^ t

/-- The resulting point-count bound has at most `(tL+1)t+1` binary digits if
`H+d+1 ≤ 2^L`. -/
theorem projectionBound_pow_le {H d L : ℕ} (hL : H + d + 1 ≤ 2 ^ L) :
    projectionBound t H d ^ t ≤ 2 ^ ((L * t + 1) * t) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  dsimp [projectionBound]
  rw [pow_succ, pow_mul, Nat.mul_comm _ 2]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL t)

/-- The ideal of the original system and the selected affine coordinate equations. -/
noncomputable def pinnedIdeal (F : ι → MvPolynomial (Fin t) K) (s : Finset (Fin t))
    (a : Fin t → K) : Ideal (MvPolynomial (Fin t) K) :=
  Ideal.span (Set.range (pinnedEquations F s a))

omit [Fintype K] [Fintype ι] in
theorem zeroLocus_pinnedIdeal (F : ι → MvPolynomial (Fin t) K) (s : Finset (Fin t))
    (a : Fin t → K) : zeroLocus E (pinnedIdeal F s a) =
      pinnedPoints {y : Fin t → E | ∀ j, aeval y (F j) = 0} s a := by
  ext x
  rw [pinnedIdeal, zeroLocus_span, mem_pinnedPoints_iff]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range, geometricPinnedEquations, eval_map, aeval_def]

/-- A coordinate pinning with at most `t` base-field coefficients gives a
nonempty finite geometric zero set of explicitly bounded cardinality. -/
theorem exists_finite_coordinate_slice (F : ι → MvPolynomial (Fin t) K) {H d : ℕ}
    (hF : ∀ i, (F i).totalDegree ≤ d) (hd : 1 ≤ d)
    (hK : projectionBound t H d < Fintype.card K)
    (hsol : ∃ x : Fin t → E, ∀ i, aeval x (F i) = 0)
    (bound : WeakCertificateBound E (Option (ι ⊕ Fin t)) t d H) :
    ∃ (s : Finset (Fin t)) (a : Fin t → K),
      let V := zeroLocus E (pinnedIdeal F s a)
      V.Nonempty ∧ V.Finite ∧ V.ncard ≤ projectionBound t H d ^ t := by
  let B := projectionBound t H d
  let W := {y : Fin t → E | ∀ j, aeval y (F j) = 0}
  have hbound : 2 * Fintype.card (BoundedMonomial t (H + d)) ≤ B :=
    Nat.mul_le_mul_left _ (card_boundedMonomial_le t (H + d))
  have hproj (s : Finset (Fin t)) (a : Fin t → K) (i : Fin t) :
      boundedOrCobounded (coordinateImage (pinnedPoints W s a) i) B := by
    let G := geometricPinnedEquations (E := E) F s a
    let M := coordinatePencil G i H (H + d)
    let N := augmentedCoordinatePencil G i H (H + d)
    have he : coordinateImage (pinnedPoints W s a) i =
        {c | (M.map (Polynomial.eval c)).rank < (N.map (Polynomial.eval c)).rank} :=
      Set.ext (fun c => mem_pinnedCoordinateImage_iff_rank_lt F s a i c hF hd bound)
    rw [he]
    have h := boundedOrCobounded_rank_lt M N (coordinatePencil_degree_le G i H (H + d))
      (augmentedCoordinatePencil_degree_le G i H (H + d))
    exact h.imp (fun ⟨hf, hc⟩ => ⟨hf, hc.trans hbound⟩) (fun ⟨hf, hc⟩ => ⟨hf, hc.trans hbound⟩)
  obtain ⟨s, a, hn, hf, hc⟩ := exists_finite_pinned_slice W hsol B
    (by dsimp [B, projectionBound]; positivity) hK hproj
  exact ⟨s, a, by simpa only [zeroLocus_pinnedIdeal] using And.intro hn (And.intro hf hc)⟩

end SliceGeometry

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ResidueEntryCircuitTable
section


/-! # Circuits for a weighted homogeneous parse table

The query in §9 evaluates the universal table on a fixed vector of field
scalars. Its production weights are the original parameter variables.
The circuit keeps every degree/state entry for subsequent layers, so
fan-out never duplicates a lower-degree computation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP Homogenize MvPolynomial
open scoped Classical

variable {K τ : Type*} [CommRing K] {k h n : ℕ}

private theorem append_triples {m : ℕ} {ι : Type*} (p : Program K τ m) (s : Finset ι)
    (a b c : ι → MvPolynomial τ K) (ha : ∀ i ∈ s, HasWire p (a i))
    (hb : ∀ i ∈ s, HasWire p (b i)) (hc : ∀ i ∈ s, HasWire p (c i)) :
    ∃ l ≤ m+3*s.card, ∃ r : Program K τ l, Preserves p r ∧
      HasWire r (∑ i ∈ s, a i*b i*c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨m, by simp, p, fun _ x => x, by simpa using hasWire_const p (0 : K)⟩
  | insert i s hi ih =>
    obtain ⟨l, hl, r, hr, hs⟩ := ih (fun j hj => ha j (by simp [hj]))
      (fun j hj => hb j (by simp [hj])) (fun j hj => hc j (by simp [hj]))
    obtain ⟨u, hu, hab⟩ := append_binary r .mul (hr _ (ha i (by simp))) (hr _ (hb i (by simp)))
    obtain ⟨v, hv, habc⟩ := append_binary u .mul hab (hu _ (hr _ (hc i (by simp))))
    obtain ⟨z, hz, hsum⟩ := append_binary v .add habc (hv _ (hu _ hs))
    refine ⟨l+1+1+1, ?_, z, fun f hf => hz f (hv f (hu f (hr f hf))), ?_⟩
    · rw [Finset.card_insert_of_notMem hi, Nat.mul_succ]
      omega
    · simpa [Finset.sum_insert hi, BinOp.apply] using hsum

/-- Scalar cost of building the shared table, uniformly in the grammar weights and
in the field elements substituted for the original polynomial's variables. -/
def tableGateBudget (k h n : ℕ) := n*h*(2*k+3*(n*h*h))

/-- A joint circuit produces every weighted state at every degree, starting with
already available terminals, production weights and variable substitutions. -/
theorem weightedTable_wires {m : ℕ} (p : Program K τ m)
    (G : ParseGrammar (MvPolynomial τ K) (Fin k) (Fin h) n) (z : Fin k → MvPolynomial τ K)
    (hter : ∀ s i, HasWire p (G.terminal s i))
    (hbin : ∀ d s j u v, HasWire p (G.binary d s j u v)) (hz : ∀ i, HasWire p (z i)) :
    ∃ l ≤ m+tableGateBudget k h n, ∃ r : Program K τ l, Preserves p r ∧
      ∀ d s, HasWire r (eval z (G.eval d s)) := by
  let B := 2*k+3*(n*h*h)
  let value := fun d s => eval z (G.eval d s)
  have layers (v : ℕ) (hv : v ≤ n) : ∃ l ≤ m+v*h*B, ∃ r : Program K τ l, Preserves p r ∧
      ∀ (d : Fin n), d.val < v → ∀ s, HasWire r (value d s) := by
    induction v with
    | zero => exact ⟨m, by simp, p, fun _ hf => hf, fun _ hlt => (Nat.not_lt_zero _ hlt).elim⟩
    | succ v ih =>
      obtain ⟨l,hl,r,hr,hprev⟩ := ih (by omega)
      let d : Fin n := ⟨v,hv⟩
      let states (j : ℕ) : MvPolynomial τ K := if hj : j < h then value d ⟨j,hj⟩ else 0
      have one {t : ℕ} (u : Program K τ t) (hu : Preserves r u) (i : Fin h) :
          ∃ l' ≤ t+B, ∃ u' : Program K τ l', Preserves u u' ∧ HasWire u' (value d i) := by
        by_cases hd : d.val = 0
        · obtain ⟨l',hh,u',hu',hs⟩ := append_sum_products u Finset.univ (G.terminal i) z
            (fun j _ => hu _ (hr _ (hter i j))) (fun j _ => hu _ (hr _ (hz j)))
          refine ⟨l', ?_, u', hu', ?_⟩
          · simp only [Finset.card_univ, Fintype.card_fin] at hh
            dsimp [B]
            omega
          · simpa only [value, G.eval_terminal hd, map_sum, map_mul, eval_C, eval_X] using hs
        · let I := Fin d.val × Fin h × Fin h
          obtain ⟨l',hh,u',hu',hs⟩ := append_triples u (Finset.univ : Finset I)
            (fun (j,a,b) => G.binary d i j a b)
            (fun (j,a,_) => value (ParseGrammar.leftDegree d j) a)
            (fun (j,_,b) => value (ParseGrammar.rightDegree d j) b)
            (fun (j,a,b) _ => hu _ (hr _ (hbin d i j a b)))
            (fun (j,a,_) _ => hu _ (hprev _ (ParseGrammar.leftDegree_lt d j) a))
            (fun (j,_,b) _ => hu _ (hprev _ (ParseGrammar.rightDegree_lt d j) b))
          refine ⟨l', ?_, u', hu', ?_⟩
          · simp only [I, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hh
            dsimp [B]
            have hle : d.val*(h*h) ≤ n*h*h := by rw [Nat.mul_assoc]; gcongr; exact d.isLt.le
            omega
          · simpa only [I, value, G.eval_binary hd, map_sum, map_mul, eval_C,
              Fintype.sum_prod_type] using hs
      obtain ⟨t, ht, u, hu, hs⟩ := extend_fin r h B states (by
        intro t u hu j hj
        simpa [states, hj] using one u hu ⟨j,hj⟩)
      refine ⟨t, ?_, u, fun f hf => hu f (hr f hf), ?_⟩
      · rw [Nat.succ_mul, Nat.add_mul]
        omega
      · intro d' hd' s
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd') with hx | hx
        · exact hu _ (hprev d' hx s)
        · have heq : d' = d := Fin.ext hx
          subst d'
          simpa [states, s.isLt] using hs s.val s.isLt
  obtain ⟨l,hl,r,hr,hs⟩ := layers n le_rfl
  exact ⟨l,hl,r,hr,fun d => hs d d.isLt⟩

/-- Weighted output of the universal grammar in the ring of the chart's parameter
polynomials. `label` permits any numbering of the terminal and binary parameters. -/
noncomputable def weightedTable {K τ : Type*} [CommRing K] (k h n : ℕ)
    (label : GrammarLabel (Fin k) (Fin h) n → τ) (z : Fin k → K) (d : Fin n) (s : Fin h) :
    MvPolynomial τ K :=
  let G : ParseGrammar (MvPolynomial τ K) (Fin k) (Fin h) n :=
    ⟨fun a i => X (label (.inl (a,i))), fun j a b u v => X (label (.inr ⟨j,a,b,u,v⟩))⟩
  eval (C ∘ z) (G.eval d s)

/-- Scalar input weights can be precomputed in the chart advice; an ordinary
straight-line circuit evaluates the whole table at polynomial gate cost. -/
theorem circuitSize_weightedTable (label : GrammarLabel (Fin k) (Fin h) n → τ)
    (z : Fin k → K) (d : Fin n) (s : Fin h) :
    circuitSize (weightedTable k h n label z d s) ≤ tableGateBudget k h n := by
  let p := (Program.nil : Program K τ 0)
  let G : ParseGrammar (MvPolynomial τ K) (Fin k) (Fin h) n :=
    ⟨fun a i => X (label (.inl (a,i))), fun j a b u v => X (label (.inr ⟨j,a,b,u,v⟩))⟩
  obtain ⟨l, hl, r, _, hs⟩ := weightedTable_wires p G (C ∘ z)
    (fun _ _ => hasWire_var p _) (fun _ _ _ _ _ => hasWire_var p _) (fun _ => hasWire_const p _)
  obtain ⟨v, hv⟩ := hs d s
  exact circuitSize_le_iff.mpr ⟨l, by simpa using hl, ⟨r,v⟩, hv⟩

/-- The same shared table is the weighted sum of the original integral coordinate
polynomials, after renumbering the parameter variables and changing scalars. -/
theorem weightedTable_eq_coordinateSum (label : GrammarLabel (Fin k) (Fin h) n → τ)
    (base : ℕ) (a : K) (d : Fin n) (s : Fin h) :
    let P := (universalGrammar (Fin k) (Fin h) n).eval d s
    weightedTable k h n label (fun i => a^(base^i.val)) d s =
      ∑ ν ∈ P.support, rename label (map (Int.castRingHom K) (P.coeff ν)) *
        C (a^(digitExponent base ν)) := by
  let G : ParseGrammar (MvPolynomial τ K) (Fin k) (Fin h) n :=
    ⟨fun i j => X (label (.inl (i,j))), fun j i b u v => X (label (.inr ⟨j,i,b,u,v⟩))⟩
  have hs : G.specializeLabels =
      (rename label).toRingHom.comp (map (Int.castRingHom K)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ParseGrammar.specializeLabels]
    · intro i
      rcases i with ⟨i,j⟩ | ⟨d,i,j,u,v⟩ <;> simp [ParseGrammar.specializeLabels,
        ParseGrammar.labelValue, G]
  have htable := tableRows_weighted G base (C a) d s
  rw [tableRows_correct] at htable
  simpa only [weightedTable, Function.comp_def, map_pow,
    hs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using htable

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchDegree
section


/-! # Effective separating equations for polynomial images

Lemma 9.1 uses a singly exponential degree cutoff independent of the number of output
coordinates. We obtain such a cutoff by polynomial graph normalization and Perron's
monomial count. The argument applies to parameter maps over every infinite field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

/-- A point distinguished from a polynomial image by any formal relation is distinguished
by a relation of singly exponential degree in the number of parameters. -/
theorem bounded_separating_relation {I K : Type*} [Field K] [Infinite K] [Fintype I]
    {h d : ℕ} (Y : I → MvPolynomial (Fin h) K) (c : I → K) (hd : ∀ i, (Y i).totalDegree ≤ d)
    (q : MvPolynomial I K) (hq : aeval Y q = 0) (hc : eval c q ≠ 0) :
    ∃ f : MvPolynomial I K, f.totalDegree ≤ 2 * perronSimplexBound (h+1) (d+1) ∧
      aeval Y f = 0 ∧ eval c f = 1 := by
  obtain ⟨Q, U, hQ, hU, hmon, hz⟩ := monic_relation_in_span (realizedDifferences Y c)
    (X 0) (parameter_mem_graph Y c q hq hc) (by simp) (realizedDifferences_degree Y hd c) (by omega)
  obtain ⟨f, hdeg, hf, hfc⟩ := extract_separator Y c Q U hQ hmon hz
  exact ⟨f, hdeg.trans (Nat.mul_le_mul_left 2 hU), hf, hfc⟩

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.DecisionDeformationIncidence
section


/-! # Generic finite fibers of an affine map in equal dimensions

For a domain of transcendence degree at most `d`, every coordinate satisfies
a nonzero polynomial over the formal ring in the `d` outputs. Keep one
nonzero coefficient from each such relation. A nonzero function on the domain
also divides the image of a nonzero polynomial in the outputs. Thus a single
choice of output values avoids that function's zero set and gives finite
fibers, even after field extension.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open MvPolynomial

variable {E A : Type*} [Field E] [CommRing A] [IsDomain A] [Algebra E A] {d : ℕ}

omit [IsDomain A] in
private theorem coordinate_relation (g : Fin d → A)
    (dimension : Algebra.trdeg E A ≤ d) (x : A) :
    ∃ p : Polynomial (MvPolynomial (Fin d) E), p ≠ 0 ∧ p.eval₂ (aeval g).toRingHom x = 0 := by
  let v : Fin (d+1) → A := Fin.cons (α := fun _ => A) x g
  have dep : ¬ AlgebraicIndependent E v := by
    intro ind
    have h := ind.lift_cardinalMk_le_trdeg.trans (Cardinal.lift_le.mpr dimension)
    simp at h
  rw [algebraicIndependent_iff] at dep
  push Not at dep
  obtain ⟨f, hf, hne⟩ := dep
  let e := finSuccEquiv E d
  let ev := (Polynomial.eval₂RingHom (aeval g).toRingHom x).comp e.toRingHom
  have hev : ev = (aeval v).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ev, e, finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [ev, e, v, finSuccEquiv_X_zero]
      · simp [ev, e, v, finSuccEquiv_X_succ]
  exact ⟨e f, fun h => hne (e.injective (h.trans (map_zero e).symm)),
    (RingHom.congr_fun hev f).trans hf⟩

/-- A nonzero test in the target coordinates whose nonvanishing makes every
geometric fiber finite on the recorded coordinates and disjoint from the zero
set of the given function. -/
theorem generic_finite_fiber_test (g : Fin d → A) (dimension : Algebra.trdeg E A ≤ d)
    {m : ℕ} (coords : Fin m → A) (avoid : A) (hn : avoid ≠ 0) :
    ∃ test : MvPolynomial (Fin d) E, test ≠ 0 ∧ ∀ (L : Type*) [Field L] [Algebra E L]
      (b : Fin d → L), aeval b test ≠ 0 →
      (Set.range fun h : {h : A →ₐ[E] L // ∀ i, h (g i) = b i} =>
        fun j => h.val (coords j)).Finite ∧
      ∀ h : A →ₐ[E] L, (∀ i, h (g i) = b i) → h avoid ≠ 0 := by
  classical
  let φ := aeval (R := E) g
  let := φ.toRingHom.toAlgebra
  have algebraic (x : A) : IsAlgebraic (MvPolynomial (Fin d) E) x := coordinate_relation g dimension x
  obtain ⟨f, hf, a, ha⟩ := (algebraic avoid).exists_ne_zero_dvd (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
  choose p hp hroot using fun j => algebraic (coords j)
  have coeff (j : Fin m) : ∃ k, (p j).coeff k ≠ 0 := by
    by_contra! hall
    exact hp j (AddMonoidAlgebra.ext (Finsupp.ext fun k => by simpa using hall k))
  choose k hk using coeff
  let test := f * ∏ j, (p j).coeff (k j)
  refine ⟨test, mul_ne_zero hf (Finset.prod_ne_zero_iff.mpr fun j _ => hk j), fun L _ _ b ht => ?_⟩
  let ev := aeval (R := E) b
  have good : ev f ≠ 0 ∧ ∀ j, ev ((p j).coeff (k j)) ≠ 0 := by
    simpa [test, Finset.prod_ne_zero_iff, ev] using ht
  have cmp (h : A →ₐ[E] L) (he : ∀ i, h (g i) = b i) : h.comp φ = ev := by
    ext i
    simpa [φ, ev] using he i
  have nz (j : Fin m) : (p j).map ev.toRingHom ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : Polynomial L => p.coeff (k j)) h
    exact good.2 j (by simpa using h0)
  constructor
  · apply (Set.Finite.pi' fun j => Polynomial.finite_setOfPred_isRoot (nz j)).subset
    rintro _ ⟨⟨h, he⟩, rfl⟩ j
    have root := congrArg h (hroot j)
    change h.toRingHom ((p j).eval₂ φ.toRingHom (coords j)) = h.toRingHom 0 at root
    rw [Polynomial.hom_eval₂, map_zero, show h.toRingHom.comp φ.toRingHom = ev.toRingHom from
      congrArg AlgHom.toRingHom (cmp h he)] at root
    exact (Polynomial.eval_map ..).trans root
  · intro h he hz
    apply good.1
    rw [← cmp h he]
    change h (φ f) = 0
    change φ f = avoid * a at ha
    rw [ha, map_mul, hz, zero_mul]

private theorem eval_along_line {L : Type*} [Field L] [Algebra E L] (u : Fin d → E)
    (t : L) (test : MvPolynomial (Fin (d+1)) E) :
    Polynomial.aeval t (aeval (Fin.cons (α := fun _ => Polynomial E) Polynomial.X
      (fun i => Polynomial.X * Polynomial.C (u i))) test) =
      aeval (Fin.cons (α := fun _ => L) t (fun i => t * algebraMap E L (u i))) test := by
  let slopes := Fin.cons (α := fun _ => Polynomial E) Polynomial.X
    (fun i => Polynomial.X * Polynomial.C (u i))
  let b := Fin.cons (α := fun _ => L) t (fun i => t * algebraMap E L (u i))
  have comp : (Polynomial.aeval (R := E) t).comp (aeval slopes) = aeval (R := E) b := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [slopes, b]
    · simpa [slopes, b] using mul_comm (algebraMap E L (u j)) t
  exact DFunLike.congr_fun comp test

/-- Choose a line of ground-field slopes through the origin avoiding the
test at its generic point, over every extension containing a transcendental
value of the line parameter. -/
theorem generic_line_avoids (K : Type*) [Field K] [Infinite K] [Algebra K E]
    {test : MvPolynomial (Fin (d+1)) E} (htest : test ≠ 0) :
    ∃ c : Fin d → K, ∀ (L : Type*) [Field L] [Algebra E L] (t : L),
      Transcendental E t →
      aeval (Fin.cons (α := fun _ => L) t (fun i => t * algebraMap E L (algebraMap K E (c i)))) test ≠ 0 := by
  obtain ⟨a, ha⟩ := Generator.exists_base_nonzero K (p := test * X 0) (mul_ne_zero htest (X_ne_zero _))
  have hn : eval (algebraMap K E ∘ a) test ≠ 0 ∧ algebraMap K E (a 0) ≠ 0 := by simpa using ha
  let c (i : Fin d) := a i.succ / a 0
  let slopes := Fin.cons (α := fun _ => Polynomial E) Polynomial.X
    (fun i => Polynomial.X * Polynomial.C (algebraMap K E (c i)))
  let P := aeval slopes test
  have p_ne : P ≠ 0 := by
    intro hz
    have he := eval_along_line (fun i => algebraMap K E (c i)) (algebraMap K E (a 0)) test
    change Polynomial.aeval (algebraMap K E (a 0)) P = _ at he
    rw [hz, map_zero] at he
    have b : Fin.cons (α := fun _ => E) (algebraMap K E (a 0))
        (fun i => algebraMap K E (a 0) * algebraMap E E (algebraMap K E (c i))) = algebraMap K E ∘ a := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · change algebraMap K E (a 0) * algebraMap K E (a j.succ / a 0) = algebraMap K E (a j.succ)
        rw [map_div₀, mul_div_cancel₀ _ hn.2]
    rw [b] at he
    exact hn.1 he.symm
  refine ⟨c, fun L _ _ t htrans => ?_⟩
  rw [← eval_along_line (fun i => algebraMap K E (c i)) t test]
  exact fun he => p_ne (transcendental_iff_injective.mp htrans (he.trans (map_zero _).symm))

end Decision

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchPoleEliminant
section


/-! # Bounded equations for the values on a generic finite fiber

Treat the parameter as an element of the algebraic closure of its rational function
field and the proposed target value as a second indeterminate. The effective weak
Nullstellensatz gives a single bounded Macaulay matrix. Its maximal minor supplies a
bivariate equation before specializing the parameter, including a bound for every
coefficient's degree in the parameter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate VPVNP.CertificateReduction

/-- Upper bound for the number of Macaulay columns at the effective certificate cutoff. -/
def eliminantWidth (h d : ℕ) : ℕ := ((2 * d) ^ (4 * (h + 2)) + d + 1) ^ h

private theorem row_notMem_iff_rank {L I J : Type*} [Field L] [Fintype I] [Fintype J]
    (M : Matrix I J L) (v : J → L) :
    v ∉ Submodule.span L (Set.range M.row) ↔
      M.rank < Matrix.rank (Option.elim' v M : Matrix (Option I) J L) := by
  let N : Matrix (Option I) J L := Option.elim' v M
  have he : Set.range N.row = insert v (Set.range M.row) := by
    ext a
    constructor
    · rintro ⟨(_ | i), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some i, rfl⟩
  change _ ↔ M.rank < N.rank
  rw [M.rank_eq_finrank_span_row, N.rank_eq_finrank_span_row, he]
  constructor
  · intro hv
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert ..)) fun eq ↦ hv ?_
    rw [eq]
    exact Submodule.subset_span (Set.mem_insert ..)
  · intro hr hv
    rw [Submodule.span_insert_eq_span hv] at hr
    exact hr.false

/-- Existence of a generic root at `w` is exactly a rank jump of the matrix augmented by
the coefficient vector of one. -/
private theorem fiber_iff_rank_jump {K L I : Type*} [Field K] [Field L] [IsAlgClosed L]
    [Fintype I] {h d : ℕ} (φ : Polynomial K →+* L)
    (G : I → MvPolynomial (Fin h) (Polynomial (Polynomial K))) (hd : 3 ≤ d)
    (hx : ∀ i, (G i).totalDegree ≤ d) (w : L) :
    let H := (2 * d) ^ (4 * (h + 2))
    let M := macaulayMatrix G H (H + d)
    let v := coefficientRow (H + d) (1 : MvPolynomial (Fin h) (Polynomial (Polynomial K)))
    let N : Matrix (Option (I × VPVNP.RadicalCertificate.BoundedMonomial h H)) (VPVNP.RadicalCertificate.BoundedMonomial h (H+d))
        (Polynomial (Polynomial K)) := Option.elim' v M
    (∃ x : Fin h → L, ∀ i, eval₂ (Polynomial.eval₂RingHom φ w) x (G i) = 0) ↔
      (M.map (Polynomial.eval₂RingHom φ w)).rank < (N.map (Polynomial.eval₂RingHom φ w)).rank := by
  dsimp only
  let H := (2 * d) ^ (4 * (h + 2))
  let ρ := Polynomial.eval₂RingHom φ w
  let F := fun i ↦ map ρ (G i)
  let M := macaulayMatrix F H (H+d)
  let v := coefficientRow (H+d) (1 : MvPolynomial (Fin h) L)
  let N : Matrix (Option (I × VPVNP.RadicalCertificate.BoundedMonomial h H)) (VPVNP.RadicalCertificate.BoundedMonomial h (H+d)) L := Option.elim' v M
  have hm := macaulayMatrix_map ρ G H (H+d)
  have hn : Matrix.map (Option.elim' (coefficientRow (H+d)
      (1 : MvPolynomial (Fin h) (Polynomial (Polynomial K)))) (macaulayMatrix G H (H+d))
      : Matrix _ _ _) ρ = N := by
    ext (i | i) j
    · change ρ ((1 : MvPolynomial (Fin h) _).coeff j.val) =
        (1 : MvPolynomial (Fin h) L).coeff j.val
      simp [MvPolynomial.coeff_one, apply_ite]
    · exact congrFun (congrFun hm.symm i) j
  rw [hn, ← hm]
  change _ ↔ M.rank < N.rank
  rw [← row_notMem_iff_rank M v]
  have hdeg (i : I) : (F i).totalDegree ≤ d := (Finset.sup_mono (support_map_subset ρ _)).trans (hx i)
  constructor
  · rintro ⟨x, hx⟩ hmem
    have hv (i : I) : aeval x (F i) = 0 := by
      simpa only [aeval_eq_eval, F, ← eval₂_eq_eval_map] using hx i
    have h := aeval_eq_zero_of_row_mem F hdeg 1 (by simp) hmem x hv
    simp at h
  · intro hmem
    obtain ⟨x, hx⟩ := commonZero_of_one_notMem (E := L) F H d hdeg hmem
      (effective_weakCertificateBound L _ hd)
    exact ⟨x, fun i ↦ by simpa only [aeval_eq_eval, F, ← eval₂_eq_eval_map] using hx i⟩

/-- A finite target-value image on the generic fiber has an eliminant over the original
coefficient field with singly exponential degree in both the target and the parameter.
The input equations may include the inverse of a denominator as an auxiliary variable. -/
theorem generic_fiber_eliminant {K L I : Type*} [Field K] [Field L] [IsAlgClosed L]
    [Fintype I] {h d e : ℕ} (φ : Polynomial K →+* L)
    (G : I → MvPolynomial (Fin h) (Polynomial (Polynomial K))) (hd : 3 ≤ d)
    (hx : ∀ i, (G i).totalDegree ≤ d) (hw : ∀ i μ, ((G i).coeff μ).natDegree ≤ 1)
    (ht : ∀ i μ j, (((G i).coeff μ).coeff j).natDegree ≤ e)
    (hfinite : {w : L | ∃ x : Fin h → L, ∀ i, eval₂ (Polynomial.eval₂RingHom φ w) x (G i) = 0}.Finite) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth h d ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth h d * e) ∧
      ∀ (w : L) (x : Fin h → L), (∀ i, eval₂ (Polynomial.eval₂RingHom φ w) x (G i) = 0) →
        Q.eval₂ φ w = 0 := by
  let H := (2 * d) ^ (4 * (h + 2))
  let M := macaulayMatrix G H (H+d)
  let v := coefficientRow (H+d) (1 : MvPolynomial (Fin h) (Polynomial (Polynomial K)))
  let N : Matrix (Option (I × VPVNP.RadicalCertificate.BoundedMonomial h H)) (VPVNP.RadicalCertificate.BoundedMonomial h (H+d))
      (Polynomial (Polynomial K)) := Option.elim' v M
  have hf : {a : L | (M.map (Polynomial.eval₂RingHom φ a)).rank <
      (N.map (Polynomial.eval₂RingHom φ a)).rank}.Finite :=
    hfinite.subset (fun _ h ↦ (fiber_iff_rank_jump φ G hd hx _).mpr h)
  have hm (i j) : (M i j).natDegree ≤ 1 := by
    rw [show M = macaulayMatrix G H (H+d) from rfl, macaulayMatrix_apply]
    split_ifs <;> simp [hw]
  have he (i j k) : ((M i j).coeff k).natDegree ≤ e := by
    rw [show M = macaulayMatrix G H (H+d) from rfl, macaulayMatrix_apply]
    split_ifs <;> simp [ht]
  obtain ⟨Q, hn, hQ, hQe, hz⟩ := rank_jump_eliminant φ M N hm he hf
  have hcols : Fintype.card (VPVNP.RadicalCertificate.BoundedMonomial h (H+d)) ≤ eliminantWidth h d :=
    card_boundedMonomial_le h (H+d)
  exact ⟨Q, hn, hQ.trans hcols, fun j ↦ (hQe j).trans (Nat.mul_le_mul_right _ hcols),
    fun w x h ↦ hz w ((fiber_iff_rank_jump φ G hd hx w).mp ⟨x, h⟩)⟩

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0129x2
section


-- SOURCE OAI.Computability.BorderVNP.BranchSpecializationHeight
section
/-!
# Size of the coefficient matrix in characteristic-zero specialization

For Lemma 9.1 the number of columns may be enormous. The number of parameter
monomials and the coefficient height of each substituted monomial control the
maximal minor, independently of the number of columns.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open MvPolynomial

variable {σ ι : Type*}

/-- Sum of the absolute values of all integer coefficients. -/
noncomputable def coefficientNorm (p : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ p.support, (p.coeff a).natAbs

/-- Compatibility with the integer coefficient sum in the universal parse table. -/
theorem intCast_coefficientNorm (p : MvPolynomial σ ℤ) :
    (coefficientNorm p : ℤ) = ∑ a ∈ p.support, |p.coeff a| := by
  simp [coefficientNorm]

private theorem partial_norm_le (s : Finset (σ →₀ ℕ)) (p : MvPolynomial σ ℤ) :
    ∑ a ∈ s, (p.coeff a).natAbs ≤ coefficientNorm p := by
  classical
  calc
    _ = ∑ a ∈ s ∩ p.support, (p.coeff a).natAbs := by
      symm
      apply Finset.sum_subset (Finset.inter_subset_left)
      intro a ha hn
      have h : a ∉ p.support := fun hs => hn (Finset.mem_inter.mpr ⟨ha, hs⟩)
      simp [notMem_support_iff.mp h]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.inter_subset_right)

/-- Each coefficient is bounded by the coefficient norm, including exponents
outside the support. -/
theorem natAbs_coeff_le_norm (p : MvPolynomial σ ℤ) (a : σ →₀ ℕ) :
    (p.coeff a).natAbs ≤ coefficientNorm p := by
  classical
  simpa only [Finset.sum_singleton] using partial_norm_le {a} p

private theorem norm_sum_le {α : Type*} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    coefficientNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coefficientNorm (f i) := by
  let t := (∑ i ∈ s, f i).support
  calc
    coefficientNorm (∑ i ∈ s, f i) = ∑ a ∈ t, (∑ i ∈ s, (f i).coeff a).natAbs := by
      simp only [coefficientNorm, t, coeff_sum]
    _ ≤ ∑ a ∈ t, ∑ i ∈ s, ((f i).coeff a).natAbs :=
      Finset.sum_le_sum fun _ _ => Int.natAbs_sum_le _ _
    _ = ∑ i ∈ s, ∑ a ∈ t, ((f i).coeff a).natAbs := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun _ _ => partial_norm_le _ _

private theorem norm_monomial (a : σ →₀ ℕ) (z : ℤ) :
    coefficientNorm (monomial a z) = z.natAbs := by
  classical
  by_cases h : z = 0 <;> simp [coefficientNorm, support_monomial, coeff_monomial, h]

/-- Submultiplicativity of the integral coefficient norm. Each pair of source
monomials contributes at most its product of absolute coefficients. -/
theorem coefficientNorm_mul_le (p q : MvPolynomial σ ℤ) :
    coefficientNorm (p * q) ≤ coefficientNorm p * coefficientNorm q := by
  classical
  have hex : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    simp only [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
    exact Finset.sum_comm
  rw [hex]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support,
        coefficientNorm (monomial (a + b) (p.coeff a * q.coeff b)) :=
      Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ = _ := by
      simp only [norm_monomial, Int.natAbs_mul]
      simp only [coefficientNorm, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

private theorem norm_one : coefficientNorm (1 : MvPolynomial σ ℤ) = 1 :=
  norm_monomial (0 : σ →₀ ℕ) 1

private theorem norm_pow_le (p : MvPolynomial σ ℤ) (e : ℕ) :
    coefficientNorm (p ^ e) ≤ coefficientNorm p ^ e := by
  induction e with
  | zero => simp [norm_one]
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (coefficientNorm_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem norm_prod_le {α : Type*} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    coefficientNorm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coefficientNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [norm_one]
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (coefficientNorm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

/-- An entry of the substitution matrix needs at most the degree bound times
the number of bits bounding the coefficient norm of a coordinate. -/
theorem relationMatrix_entry_bound (Y : ι → MvPolynomial σ ℤ) (d D b : ℕ)
    (hY : ∀ i, coefficientNorm (Y i) ≤ 2 ^ b)
    (a : BoundedMonomial σ (d * D)) (u : BoundedMonomial ι D) :
    ((relationMatrix Y d D) a u).natAbs ≤ 2 ^ (b * D) := by
  calc
    _ ≤ _ := natAbs_coeff_le_norm _ _
    _ ≤ _ := norm_prod_le u.val.support _
    _ ≤ ∏ i ∈ u.val.support, (2 ^ b) ^ u.val i :=
      Finset.prod_le_prod fun i _ =>
        (norm_pow_le _ _).trans (Nat.pow_le_pow_left (hY i) _)
    _ = 2 ^ (b * u.val.degree) := by
      rw [pow_mul, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left b u.property)

/-- Exact count by grouping exponent vectors by total degree and applying
stars and bars in each degree. -/
theorem card_boundedMonomial (σ : Type*) [Fintype σ] (D : ℕ) :
    Fintype.card (BoundedMonomial σ D) = (D + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  let deg (a : BoundedMonomial σ D) : Fin (D + 1) := ⟨a.val.degree, Nat.lt_succ_of_le a.property⟩
  have fiber (i : Fin (D + 1)) :
      Fintype.card {a : BoundedMonomial σ D // deg a = i} =
        (Fintype.card σ).multichoose i.val := by
    let eqv : {a : BoundedMonomial σ D // deg a = i} ≃
        ((Finset.univ : Finset σ).finsuppAntidiag i.val) :=
      { toFun := fun a => ⟨a.val.val, Finset.mem_finsuppAntidiag.mpr
          ⟨(Finsupp.degree_eq_sum _).symm.trans (congrArg Fin.val a.property), Finset.subset_univ _⟩⟩
        invFun := fun a => by
          have hd : a.val.degree = i.val :=
            (Finsupp.degree_eq_sum _).trans (Finset.mem_finsuppAntidiag.mp a.property).1
          exact ⟨⟨a.val, hd.le.trans (Nat.le_of_lt_succ i.isLt)⟩, Fin.ext hd⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]
      using Fintype.card_congr eqv
  calc
    _ = ∑ i, Fintype.card {a : BoundedMonomial σ D // deg a = i} := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv deg).symm
    _ = ∑ i : Fin (D + 1), (Fintype.card σ).multichoose i.val :=
      Finset.sum_congr rfl fun i _ => fiber i
    _ = _ := by rw [Fin.sum_univ_eq_sum_range ((Fintype.card σ).multichoose), Nat.sum_range_multichoose]

/-- The row index injects into the box of exponents in `0,…,D`. -/
theorem card_boundedMonomial_le (σ : Type*) [Fintype σ] (D : ℕ) :
    Fintype.card (BoundedMonomial σ D) ≤ (D + 1) ^ Fintype.card σ := by
  classical
  let f (a : BoundedMonomial σ D) (i : σ) : Fin (D + 1) :=
    ⟨a.val i, Nat.lt_succ_of_le ((Finsupp.le_degree i a.val).trans a.property)⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun hab i)
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- A single-exponential bound for the number of rows, with an explicit binary
exponent. The target coordinate count does not enter this estimate. -/
theorem relationMatrix_row_bound (σ : Type*) [Fintype σ] (d D : ℕ) :
    Fintype.card (BoundedMonomial σ (d * D)) ≤
      2 ^ (Nat.clog 2 (d * D + 1) * Fintype.card σ) := by
  rw [pow_mul]
  exact (card_boundedMonomial_le _ _).trans
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

end BranchSpecialization

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchSpecializationBoundedClosure
section
/-!
# Specializing bounded-degree equations at a prime of controlled size

Lemma 9.1 uses one prime for every relation over the algebraic closure of the
residue field. The bound below depends on the parameter dimension and the degree
and height bounds of the coordinate map. It also avoids any prescribed nonzero
integer whose prime divisors are forbidden by the tensor identities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open MvPolynomial
open scoped Matrix

/-- A bound on the binary exponent of the chosen prime. Here `h` is the number of
parameters, `d` bounds the coordinate degrees, `D` is the tested relation degree,
`b` bounds the binary logarithms of coefficient norms, and `e` bounds the
binary logarithm of the exclusion integer. -/
def primeExponent (h d D b e : ℕ) : ℕ :=
  let a := Nat.clog 2 (d * D + 1) * h
  2 * (a + Nat.clog 2 (a + b * D + e + 2)) + 1

/-- A characteristic-zero image-closure inclusion gives, at one prime avoiding the
exclusion, every relation up to the specified degree over every infinite field of that
characteristic. The target coordinate count does not enter the bound for the prime. -/
theorem exists_prime_preserving_bounded_equations {ι σ E : Type*}
    [Finite ι] [Fintype σ] [Field E] [CharZero E] (Y : ι → MvPolynomial σ ℤ) (c : ι → ℤ)
    (d D b e : ℕ) (z : ℤ) (hz : z ≠ 0) (hzbound : z.natAbs ≤ 2 ^ e)
    (hd : ∀ i, (Y i).totalDegree ≤ d) (hb : ∀ i, coefficientNorm (Y i) ≤ 2 ^ b)
    (hc : Int.castRingHom E ∘ c ∈ imageClosure (polynomialImage
      (fun i => map (Int.castRingHom E) (Y i)))) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ primeExponent (Fintype.card σ) d D b e ∧
      ¬ (p : ℤ) ∣ z ∧ ∀ (K : Type*) [Field K] [CharP K p] [Infinite K],
      ∀ q : MvPolynomial ι K, q.totalDegree ≤ D →
        (∀ y ∈ polynomialImage (fun i => map (Int.castRingHom K) (Y i)), eval y q = 0) →
        eval (Int.castRingHom K ∘ c) q = 0 := by
  let f : ℚ →+* E := Rat.castHom E
  have hf : f.comp (Int.castRingHom ℚ) = Int.castRingHom E := Subsingleton.elim _ _
  have hq (i : ι) : (map (Int.castRingHom ℚ) (Y i)).totalDegree ≤ d :=
    (Finset.sup_mono (support_map_subset _ _)).trans (hd i)
  have he : f ∘ (Int.castRingHom ℚ ∘ c) = Int.castRingHom E ∘ c := by
    funext i
    exact DFunLike.congr_fun hf (c i)
  have hrow := rowExpression_of_mem_imageClosure_extension f D
    (fun i => map (Int.castRingHom ℚ) (Y i)) hq (Int.castRingHom ℚ ∘ c)
    (by simpa only [he, map_map, hf] using hc)
  rw [relationMatrix_map, pointRow_map] at hrow
  have hspan : ((Int.castRingHom ℚ) ∘ pointRow c D) ∈ Submodule.span ℚ
      (Set.range ((relationMatrix Y d D).map (Int.castRingHom ℚ)).row) := by
    rw [← range_vecMulLinear]
    exact hrow
  obtain ⟨p, hp, hbound, hnot, hK⟩ :=
    Specialization.exists_bounded_rowSpan_prime (relationMatrix Y d D) (pointRow c D) z
      (Nat.clog 2 (d * D + 1) * Fintype.card σ) (b * D) e
      (relationMatrix_row_bound σ d D) (relationMatrix_entry_bound Y d D b hb) hz hzbound hspan
  refine ⟨p, hp, hbound, hnot, ?_⟩
  intro K _ _ _ q hdegree hvan
  have hr := hK K
  rw [← range_vecMulLinear] at hr
  apply vanishes_of_rowExpression (d := d) _ _ _ q hdegree hvan
  rw [relationMatrix_map, pointRow_map]
  exact hr

end BranchSpecialization

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchIncidenceCount
section
/-!
# Counting coefficients in a finite incidence algebra

To choose the weighted slices in §9.2, record one remainder exponent below
`r` for each of `h` roots. Each of these slots is a polynomial in the `h`
graph parameters. Monomials in the `h` roots and one graph coordinate form
a strictly larger vector space at the degree used below.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial BranchSpecialization

/-- Side radius of the box of source monomials in the dimension argument. -/
def radius (h r d : ℕ) := (max r 1 * ((h+1)*d+1))^h

/-- The extra source coordinate forces a strict dimension deficit even after
counting all `r^h` incidence slots. -/
theorem card_slots_lt (h r d : ℕ) :
    Fintype.card ((Fin h → Fin r) × BranchSpecialization.BoundedMonomial (Fin h) ((h+1)*radius h r d*d)) <
      Fintype.card (Fin (h+1) → Fin (radius h r d+1)) := by
  let k := radius h r d
  have hcard : Fintype.card (BranchSpecialization.BoundedMonomial (Fin h) ((h+1)*k*d)) ≤ ((h+1)*k*d+1)^h := by
    simpa using card_boundedMonomial_le (Fin h) ((h+1)*k*d)
  have hr : r ≤ max r 1 := le_max_left ..
  have hterm : (h+1)*k*d+1 ≤ ((h+1)*d+1)*(k+1) := by nlinarith
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  change r^h * Fintype.card (BranchSpecialization.BoundedMonomial (Fin h) ((h+1)*k*d)) < (k+1)^(h+1)
  calc
    _ ≤ (max r 1)^h * (((h+1)*d+1)*(k+1))^h :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hr _) (hcard.trans (Nat.pow_le_pow_left hterm _))
    _ = k * (k+1)^h := by rw [mul_pow, ← mul_assoc, ← mul_pow]; rfl
    _ < (k+1)^(h+1) := by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

/-- A linear dependence for a table of polynomials, simultaneously in all
remainder slots. The weights are scalars in the ground field. -/
theorem exists_slot_relation {K : Type*} [Field K] (h r d : ℕ)
    (table : (Fin (h+1) → Fin (radius h r d+1)) →
      (Fin h → Fin r) → MvPolynomial (Fin h) K)
    (hdeg : ∀ i j, (table i j).totalDegree ≤ (h+1)*radius h r d*d) :
    ∃ c : (Fin (h+1) → Fin (radius h r d+1)) → K, (∃ i, c i ≠ 0) ∧
      ∀ j, ∑ i, c i • table i j = 0 := by
  classical
  let b := (h+1)*radius h r d*d
  let vector (i) (j : (Fin h → Fin r) × BranchSpecialization.BoundedMonomial (Fin h) b) := (table i j.1).coeff j.2.val
  have hdep : ¬ LinearIndependent K vector := by
    intro hi
    exact (card_slots_lt h r d).not_ge (by simpa only [Module.finrank_pi] using hi.fintype_card_le_finrank)
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨c, ⟨i₀, hi₀⟩, ?_⟩
  intro j
  apply MvPolynomial.ext
  intro a
  by_cases ha : a.degree ≤ b
  · simpa [vector, coeff_sum, coeff_smul, Finset.sum_apply] using congrFun hc (j, ⟨a, ha⟩)
  · have hzero (i) : (table i j).coeff a = 0 := by
      by_contra hne
      exact ha ((le_totalDegree (mem_support_iff.mpr hne)).trans (hdeg i j))
    simp [hzero]

end Branch.Incidence

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.DecisionComponents
section


/-! # Finite component decomposition in affine recipe coordinates

Minimal primes describe the irreducible components of the zero set over
an algebraically closed field. Their finite number need not be charged in
the largest individual recipe size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision
open MvPolynomial

variable {K : Type*} [Field K] {I : Type}

/-- Every zero locus is already closed under the affine image closure. -/
theorem imageClosure_zeroLocus (J : Ideal (MvPolynomial I K)) :
    imageClosure (zeroLocus K J) = zeroLocus K J :=
  Set.Subset.antisymm (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus J)) (subset_imageClosure _)

/-- The zero set of a minimal prime is a maximal irreducible closed piece. -/
theorem component_of_minimalPrime [IsAlgClosed K] [Finite I] {J P : Ideal (MvPolynomial I K)}
    (h : P ∈ J.minimalPrimes) : IsComponent (zeroLocus K P) (zeroLocus K J) := by
  have : P.IsPrime := h.isPrime
  refine ⟨zeroLocus_anti_mono h.le, imageClosure_zeroLocus _, ?_, ?_⟩
  · rw [irreducible_iff_prime, IsPrime.vanishingIdeal_zeroLocus]
    exact h.isPrime
  · intro D hDJ _ hirr hPD
    have prime := (irreducible_iff_prime D).mp hirr
    have below := vanishingIdeal_anti_mono (k := K) hPD
    rw [IsPrime.vanishingIdeal_zeroLocus] at below
    apply le_zeroLocus_iff_le_vanishingIdeal.mpr
    exact h.2 ⟨prime, le_zeroLocus_iff_le_vanishingIdeal.mp hDJ⟩ below

/-- At every point of the zero set, choose a minimal prime beneath the prime
ideal of the point. The resulting pieces form a finite cover. -/
theorem zeroLocus_eq_union_components [IsAlgClosed K] [Finite I] (J : Ideal (MvPolynomial I K)) :
    ∃ c : Finset (Set (I → K)), zeroLocus K J = ⋃₀ (c : Set (Set (I → K))) ∧
      ∀ V ∈ c, IsComponent V (zeroLocus K J) := by
  classical
  let P := (J.finite_minimalPrimes_of_isNoetherianRing _).toFinset
  let c := P.image (zeroLocus K)
  have hcomp {V} (h : V ∈ c) : IsComponent V (zeroLocus K J) := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    exact component_of_minimalPrime (by simpa [P] using hp)
  refine ⟨c, Set.Subset.antisymm ?_ ?_, fun V h => hcomp h⟩
  · intro x hx
    let m := vanishingIdeal K ({x} : Set (I → K))
    have : m.IsPrime := inferInstanceAs (vanishingIdeal K ({x} : Set (I → K))).IsPrime
    have hJm : J ≤ m := fun p hp y hy => (Set.mem_singleton_iff.mp hy).symm ▸ hx p hp
    obtain ⟨p, hp, hm⟩ := Ideal.exists_minimalPrimes_le hJm
    exact ⟨zeroLocus K p, Finset.mem_image_of_mem _ (by simpa [P] using hp),
      fun r hr => hm hr _ (Set.mem_singleton x)⟩
  · rintro x ⟨V, hV, hx⟩
    exact (hcomp hV).1 hx

/-- Every affine closed set is a finite union of its irreducible components. -/
theorem closed_eq_union_components [IsAlgClosed K] [Finite I] {S : Set (I → K)}
    (h : imageClosure S = S) : ∃ c : Finset (Set (I → K)), S = ⋃₀ (c : Set (Set (I → K))) ∧
      ∀ V ∈ c, IsComponent V S := by
  rw [← h, imageClosure_eq_zeroLocus]
  exact zeroLocus_eq_union_components _

end Decision

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchGraph
section


/-!
# A finite parameter chart above each boundary value

Proposition 9.2 closes the graph of the coefficient map in projective parameter space
times affine output space. The valuative description yields its nonempty fiber over a
boundary value directly. Choose a largest homogeneous parameter in the valuation and
divide all homogeneous coordinates by it. The resulting chart entries and all outputs
lie in the same valuation ring. The residue point gives a proper ideal of the graph,
and the Nullstellensatz supplies a point of this fiber over the original closed field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- Homogeneous coordinates of the generic point of parameter space. -/
noncomputable def homogeneousParameters (σ K : Type*) [Field K] :
    Option σ → ParameterField σ K :=
  fun j => j.elim 1 (fun i => algebraMap _ _ (X i : MvPolynomial σ K))

/-- The chart of the graph is defined by all relations on the ratios of homogeneous
parameters and the generic coefficient outputs. One chart coordinate is identically one. -/
noncomputable def graphChartMap {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (k : Option σ) : MvPolynomial (Option σ ⊕ ι) K →+* ParameterField σ K :=
  eval₂Hom ((genericTable Y).comp C)
    (Sum.elim (fun j => homogeneousParameters σ K j / homogeneousParameters σ K k)
      (fun i => genericTable Y (X i)))

/-- A valuation chooses a standard projective chart in which all parameters are regular. -/
theorem exists_chart_in_valuation {σ L : Type*} [Finite σ] [Field L] (V : ValuationSubring L)
    (u : Option σ → L) (hu : u none = 1) :
    ∃ k, u k ≠ 0 ∧ ∀ j, u j / u k ∈ V := by
  classical
  let := Fintype.ofFinite σ
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_max_image (V.valuation ∘ u) Finset.univ_nonempty
  have h : 1 ≤ V.valuation (u k) := by simpa [hu] using hk none (Finset.mem_univ _)
  have hp : 0 < V.valuation (u k) := zero_lt_one.trans_le h
  refine ⟨k, fun hz => ?_, fun j => ?_⟩
  · simp [hz] at hp
  · rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ hp]
    exact hk j (Finset.mem_univ _)

/-- Above a boundary output there is a point on the closed graph in some standard
projective chart. The point solves every relation on that chart, has its chosen
chart coordinate equal to one, and has precisely the prescribed output coordinates. -/
theorem exists_graphChart_point {σ ι K : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite ι]
    (Y : ι → MvPolynomial σ K) (c : ι → K)
    (hc : c ∈ imageClosure (Set.range (fun a : σ → K => fun i => eval a (Y i)))) :
    ∃ (k : Option σ) (z : Option σ → K), homogeneousParameters σ K k ≠ 0 ∧ z k = 1 ∧
      Sum.elim z c ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) := by
  classical
  obtain ⟨V, hV, hm⟩ := (mem_imageClosure_iff_valuation Y c).mp hc
  let u := homogeneousParameters σ K
  obtain ⟨k, hk, hu⟩ := exists_chart_in_valuation V u rfl
  let f := genericTable Y
  let scalar : K →+* V := (f.comp C).codRestrict V.toSubring fun a => hV ⟨C a, rfl⟩
  let zy : Option σ ⊕ ι → V :=
    Sum.elim (fun j => ⟨u j / u k, hu j⟩) (fun i => ⟨f (X i), hV ⟨X i, rfl⟩⟩)
  let lift := eval₂Hom scalar zy
  have hh : V.subtype.comp lift = graphChartMap Y k := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, lift, graphChartMap, eval₂Hom_C]
      rfl
    · intro a
      simp only [RingHom.comp_apply, lift, graphChartMap, eval₂Hom_X']
      cases a <;> rfl
  let res := (IsLocalRing.residue V).comp lift
  obtain ⟨M, hM, hRM⟩ := (RingHom.ker res).exists_le_maximal (RingHom.ker_ne_top res)
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
  have hex (P : MvPolynomial (Option σ ⊕ ι) K) (hP : res P = 0) : aeval x P = 0 := by
    apply (mem_vanishingIdeal_singleton_iff x P).mp
    rw [← hx]
    exact hRM hP
  have kernel (P : MvPolynomial (Option σ ⊕ ι) K) (hP : graphChartMap Y k P = 0) :
      res P = 0 := by
    have hz : lift P = 0 := Subtype.ext (by change (V.subtype.comp lift) P = 0; rwa [hh])
    simp [res, hz]
  have hfirst : x (.inl k) = 1 := by
    have h := hex (X (.inl k) - 1) (kernel _ (by
      rw [map_sub, map_one]; unfold graphChartMap; rw [eval₂Hom_X'];
      exact sub_eq_zero.mpr (div_self hk)))
    simpa [sub_eq_zero] using h
  have hy (i : ι) : x (.inr i) = c i := by
    have h := hex (X (.inr i) - C (c i)) (by
      change IsLocalRing.residue V (lift _) = 0
      rw [IsLocalRing.residue_eq_zero_iff]
      apply V.coe_mem_nonunits_iff.mp
      change V.subtype.comp lift _ ∈ V.nonunits
      rw [hh]
      rw [map_sub]; unfold graphChartMap; rw [eval₂Hom_X', eval₂Hom_C]
      simpa only [eval_X, Sum.elim_inr, RingHom.comp_apply] using hm (X i))
    simpa [sub_eq_zero] using h
  refine ⟨k, x ∘ Sum.inl, hk, hfirst, ?_⟩
  have hxzc : Sum.elim (x ∘ Sum.inl) c = x := by
    funext j
    cases j with
    | inl i => rfl
    | inr i => exact (hy i).symm
  rw [hxzc]
  exact fun P hP => hex P (kernel P hP)

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchFiberPins
section


/-! # Small-field hyperplanes cutting a fiber over its algebraic closure

The equations of a fiber chart may have arbitrary geometric coefficients. Only the
additional hyperplane constants have to be in the small field of advice. A one-parameter
Macaulay pencil over the geometric field controls each partially pinned projection,
uniformly in the number of equations. We apply the effective weak Nullstellensatz in
that field before restricting the available constants.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate VPVNP.SliceGeometry

/-- Number of exceptional constants to avoid when pinning a single coordinate in dimension
`t`. The degree cutoff `d ≥ 3` can be a singly exponential bound. -/
def fiberPinBound (t d : ℕ) : ℕ :=
  projectionBound t ((2 * d) ^ (4 * (t + 2))) d

/-- Geometric equations of bounded degree can be cut to a nonempty finite set using
coordinate hyperplanes with constants in any sufficiently large subfield. -/
theorem finite_fiber_by_subfield_pins {K E I : Type*} [Field K] [Fintype K] [Field E]
    [IsAlgClosed E] [Algebra K E] [Fintype I] {t d : ℕ} (hd : 3 ≤ d)
    (F : I → MvPolynomial (Fin t) E) (hF : ∀ j, (F j).totalDegree ≤ d)
    (hsol : ∃ x : Fin t → E, ∀ j, eval x (F j) = 0) (hK : fiberPinBound t d < Fintype.card K) :
    ∃ (s : Finset (Fin t)) (a : Fin t → K),
      let V := pinnedPoints {y : Fin t → E | ∀ j, eval y (F j) = 0} s a
      V.Nonempty ∧ V.Finite ∧ V.ncard ≤ fiberPinBound t d ^ t := by
  let W := {y : Fin t → E | ∀ j, eval y (F j) = 0}
  let H := (2 * d) ^ (4 * (t + 2))
  have hbound : 2 * Fintype.card (VPVNP.RadicalCertificate.BoundedMonomial t (H + d)) ≤ fiberPinBound t d :=
    Nat.mul_le_mul_left _ (card_boundedMonomial_le t (H + d))
  apply exists_finite_pinned_slice W hsol _ (by unfold fiberPinBound projectionBound; positivity) hK
  intro s a i
  let A : Fin t → E := fun j ↦ algebraMap K E (a j)
  have hpin : pinnedPoints W s a =
      pinnedPoints {y : Fin t → E | ∀ j, aeval y (F j) = 0} s A := by
    ext x
    simp only [pinnedPoints, W, A, aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply]
  let G := geometricPinnedEquations (E := E) F s A
  let M := coordinatePencil G i H (H + d)
  let N := augmentedCoordinatePencil G i H (H + d)
  have he : coordinateImage (pinnedPoints W s a) i =
      {c | (M.map (Polynomial.eval c)).rank < (N.map (Polynomial.eval c)).rank} := by
    rw [hpin]
    exact Set.ext fun c ↦ mem_pinnedCoordinateImage_iff_rank_lt F s A i c hF (by omega)
      (effective_weakCertificateBound E _ hd)
  rw [he]
  exact (boundedOrCobounded_rank_lt M N (coordinatePencil_degree_le G i H (H + d))
    (augmentedCoordinatePencil_degree_le G i H (H + d))).imp
    (fun ⟨hf, hc⟩ ↦ ⟨hf, hc.trans hbound⟩) (fun ⟨hf, hc⟩ ↦ ⟨hf, hc.trans hbound⟩)

/-- Both the grid-side requirement and the finite-slice point count have polynomially
many bits when `d` has polynomially many bits. This bound does not involve the number
of coordinates of the original coefficient vector. -/
theorem fiberPinBound_pow_le {t d L : ℕ} (hd : d ≤ 2 ^ L) :
    fiberPinBound t d ^ t ≤ 2 ^ ((((L + 1) * (4 * (t + 2)) + 2) * t + 1) * t) := by
  apply projectionBound_pow_le
  let m := 4 * (t + 2)
  have hm : 1 ≤ m := by dsimp [m]; omega
  have h₂ : 2 * d ≤ 2 ^ (L + 1) := by simpa [pow_succ', Nat.mul_comm] using Nat.mul_le_mul_left 2 hd
  have hpow : (2 * d) ^ m ≤ 2 ^ ((L + 1) * m) := by
    rw [pow_mul 2 (L + 1) m]
    exact Nat.pow_le_pow_left h₂ _
  have hbase : d ≤ 2 ^ ((L + 1) * m) := hd.trans (Nat.pow_le_pow_right (by decide)
    (by nlinarith only [hm]))
  change (2 * d) ^ m + d + 1 ≤ 2 ^ ((L + 1) * m + 2)
  rw [pow_add]
  have hp := Nat.two_pow_pos ((L + 1) * m)
  omega

/-- Choose the subfield for all coordinate cuts inside the prescribed algebraic closure. -/
theorem exists_small_fiber_pins (E₀ E : Type*) [Field E₀] [Fintype E₀] [Field E]
    [IsAlgClosed E] [Algebra E₀ E] {I : Type*} [Fintype I] {t d : ℕ} (hd : 3 ≤ d)
    (F : I → MvPolynomial (Fin t) E) (hF : ∀ j, (F j).totalDegree ≤ d)
    (hsol : ∃ x : Fin t → E, ∀ j, eval x (F j) = 0) :
    ∃ K : IntermediateField E₀ E, Finite K ∧
      Nat.card K ≤ Fintype.card E₀ * max (fiberPinBound t d) 1 ∧
      ∃ (s : Finset (Fin t)) (a : Fin t → K),
        let V := pinnedPoints {y : Fin t → E | ∀ j, eval y (F j) = 0} s a
        V.Nonempty ∧ V.Finite ∧ V.ncard ≤ fiberPinBound t d ^ t := by
  obtain ⟨K, hfin, hcard, hupper⟩ := exists_gridExtension E₀ E (fiberPinBound t d)
  let := Fintype.ofFinite K
  exact ⟨K, hfin, hupper, finite_fiber_by_subfield_pins hd F hF hsol
    (by simpa only [Nat.card_eq_fintype_card] using hcard)⟩

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.DecisionDeformationMotion
section


/-! # Moving the isolated zero into a dense open

In the coordinate ring of the variety times the parameter line, test the map
`(t, G₁+tℓ₁, …, G_d+tℓ_d)` against a general line `(t,tc₁,…,tc_d)`.
The fiber over a transcendental parameter is finite on all affine coordinates
and avoids the specified hypersurface. The special fiber still contains the
chosen isolated point, through which a horizontal curve passes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open Polynomial
variable {K E A : Type*} [Field K] [Infinite K] [Field E] [Algebra K E]
  [CommRing A] [IsDomain A] [Algebra E A] [Algebra.FiniteType E A]

/-- Transcendence degree of an affine domain is the height of a closed
point. This identifies the algebraic dependence count in the incidence
argument with the number of equations in the local cut. -/
theorem trdeg_at_closed_point {d : ℕ} (m : Ideal A) [m.IsMaximal] (height : m.height = d) :
    Algebra.trdeg E A = d := by
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg E A
  obtain ⟨he, hdim⟩ := Branch.dimension_of_normalization m n g hinj hint
  have nd : n = d := by exact_mod_cast (hdim.symm.trans (he.symm.trans (congrArg _ height)))
  let R := MvPolynomial (Fin n) E
  let : Algebra R A := g.toRingHom.toAlgebra
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : IsScalarTower E R A := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : Algebra.IsIntegral R A := ⟨hint⟩
  have hb := (IsTranscendenceBasis.mvPolynomial (Fin n) E).algebraMap_comp (A := A)
  simpa [nd] using hb.lift_cardinalMk_eq_trdeg.symm

/-- The tuple of deformed equations, with constant perturbations chosen over
the ground field. -/
noncomputable def movingEquations {d : ℕ} (G ℓ : Fin d → A) (c : Fin d → K) :
    Fin d → Polynomial A :=
  fun i => perturbEquation (G i) (ℓ i - algebraMap E A (algebraMap K E (c i)))

/-- Values of the affine coordinates on the geometric fiber at `t`. -/
noncomputable def movingFiber {d n : ℕ} {L : Type*} [Field L] [Algebra E L] (t : L)
    (coords : Fin n → A) (Q : Fin d → Polynomial A) : Set (Fin n → L) :=
  Set.range fun h : {h : Polynomial A →ₐ[E] L // h X = t ∧ ∀ i, h (Q i) = 0} =>
    fun j => h.val (C (coords j))

/-- Ground-field perturbations give finite generic fibers entirely in the
chosen dense open and a horizontal irreducible curve through the chosen
special zero. The open is specified by any nonzero polynomial function
on the total space, so it may include a Jacobian condition. -/
theorem move_isolated_zero (K : Type*) [Field K] [Infinite K] [Algebra K E] {d n : ℕ}
    (m : Ideal A) [m.IsMaximal] (height : m.height = d) (G ℓ : Fin d → A)
    (isolated : m ∈ (Ideal.span (Set.range G)).minimalPrimes)
    (coords : Fin n → A) (avoid : Polynomial A) (hn : avoid ≠ 0) :
    ∃ c : Fin d → K, let Q := movingEquations (E := E) G ℓ c
      (∃ P ∈ (Ideal.span (Set.range Q)).minimalPrimes, P < m.comap constantCoeff ∧
        ringKrullDim (Polynomial A ⧸ P) = 1 ∧
        Function.Injective (Polynomial.aeval (R := E) (Ideal.Quotient.mk P X))) ∧
      ∀ (L : Type*) [Field L] [Algebra E L] (t : L), Transcendental E t →
        (movingFiber (E := E) t coords Q).Finite ∧
        ∀ h : Polynomial A →ₐ[E] L, h X = t → (∀ i, h (Q i) = 0) → h avoid ≠ 0 := by
  let outs := Fin.cons (α := fun _ => Polynomial A) X (fun i => perturbEquation (G i) (ℓ i))
  have dim : Algebra.trdeg E (Polynomial A) = ↑(d+1) := by
    rw [← trdeg_add_eq E A, trdeg_at_closed_point (E := E) m height, Polynomial.trdeg_of_isDomain,
      Nat.cast_succ]
  obtain ⟨test, htest, fiber⟩ := generic_finite_fiber_test (E := E) outs dim.le
    (fun j => C (coords j)) avoid hn
  obtain ⟨c, line⟩ := generic_line_avoids K htest
  let Q := movingEquations (E := E) G ℓ c
  refine ⟨c, deformation_curve (E := E) G (fun i => ℓ i - algebraMap E A (algebraMap K E (c i)))
    m height isolated, ?_⟩
  intro L _ _ t ht
  let b := Fin.cons (α := fun _ => L) t (fun i => t * algebraMap E L (algebraMap K E (c i)))
  obtain ⟨fin, good⟩ := fiber L b (line L t ht)
  have values (h : Polynomial A →ₐ[E] L) (hX : h X = t) (hQ : ∀ i, h (Q i) = 0) :
      ∀ i, h (outs i) = b i := by
    intro i
    refine Fin.cases hX (fun j => ?_) i
    have hs := hQ j
    change h (C (G j) + X * C (ℓ j - algebraMap E A (algebraMap K E (c j)))) = 0 at hs
    rw [map_add, map_mul, map_sub, map_sub, hX, mul_sub, ← add_sub_assoc, sub_eq_zero] at hs
    have hc : h (C (algebraMap E A (algebraMap K E (c j)))) = algebraMap E L (algebraMap K E (c j)) :=
      h.commutes _
    simpa only [outs, b, Fin.cons_succ, perturbEquation, map_add, map_mul, hX, hc] using hs
  refine ⟨fin.subset ?_, fun h hX hQ => good h (values h hX hQ)⟩
  rintro _ ⟨⟨h, hX, hQ⟩, rfl⟩
  exact ⟨⟨h, values h hX hQ⟩, rfl⟩

end Decision

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchIncidenceRelation
section


/-!
# Bounded relations on the incidence strata of the weighted slices

On the stratum where the slice polynomial has leading coefficient `G ≠ 0`,
the `h` slice scalars are roots of a fixed polynomial in one variable.
Reducing powers of each root independently and applying a monomial count to
the rational parametrization of the graph gives a bounded equation relating
the roots to any one graph coordinate. The equation remains valid at graph
points where the original chart denominator vanishes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {I K L : Type*} [Field K] [Field L] [Algebra K L] {h r d : ℕ}

private noncomputable def boxDegree {m k : ℕ} (u : Fin m → Fin (k+1)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (u i).val

private theorem boxDegree_injective {m k : ℕ} : Function.Injective (boxDegree (m := m) (k := k)) := by
  intro u v e
  exact funext fun i => Fin.ext (DFunLike.congr_fun e i)

/-- A graph coordinate on a root incidence stratum satisfies a nonzero
equation with the selected roots. The cutoff depends on the number of
parameters, the root degree and the chart degree. -/
theorem exists_root_relation (z : Fin h → L) (g : I → L)
    (den : MvPolynomial (Fin h) K) (num : I → MvPolynomial (Fin h) K)
    (hden : aeval z den ≠ 0) (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (hg : ∀ i, g i * aeval z den = aeval z (num i))
    (w G : MvPolynomial I K) (f : Fin (r+1) → MvPolynomial I K)
    (hw : w.totalDegree ≤ 1) (hG : G.totalDegree ≤ 1) (hf : ∀ i, (f i).totalDegree ≤ 1) :
    ∃ W : MvPolynomial (Fin (h+1)) K, W ≠ 0 ∧ W.totalDegree ≤ (h+1)*radius h (r+1) d ∧
      ∀ (v : I → K) (a : Fin h → K),
        (∀ p : MvPolynomial I K, aeval g p = 0 → eval v p = 0) → eval v G ≠ 0 →
        (∀ j, eval v G * (a j)^(r+1) + ∑ i, eval v (f i) * (a j)^i.val = 0) →
        eval (Fin.cons (eval v w) a) W = 0 := by
  classical
  let k := radius h (r+1) d
  let b := (h+1)*k
  let slot (u : Fin (h+1) → Fin (k+1)) (l : Fin h → Fin (r+1)) := monomialSlot w G f u l
  have hslot (u l) : (slot u l).totalDegree ≤ b := degree_monomialSlot w G f hw hG hf u l
  let table u l := clearedSubstitution den num b (slot u l)
  have htable u l : (table u l).totalDegree ≤ b*d := clearedSubstitution_degree den num hd hn _ (hslot u l)
  obtain ⟨c, ⟨u₀, hu₀⟩, hc⟩ := exists_slot_relation h (r+1) d table htable
  let W : MvPolynomial (Fin (h+1)) K := ∑ u, monomial (boxDegree u) (c u)
  have hW : W ≠ 0 := by
    intro hz
    have hc₀ := congrArg (fun p : MvPolynomial (Fin (h+1)) K => p.coeff (boxDegree u₀)) hz
    exact hu₀ (by simpa [W, coeff_sum, coeff_monomial, boxDegree_injective.eq_iff] using hc₀)
  have hWd : W.totalDegree ≤ b := by
    apply totalDegree_finsetSum_le
    intro u _
    apply (totalDegree_monomial_le ..).trans
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Nat.le_of_lt_succ (u i).isLt)
    simpa [boxDegree, b] using hle
  have hgraph (l : Fin h → Fin (r+1)) : aeval g (∑ u, c u • slot u l) = 0 := by
    have h := congrArg (aeval z) (hc l)
    have hmap (u) : aeval z (table u l) = aeval g (slot u l) * (aeval z den)^b :=
      eval_clearedSubstitution z g den num hg _ (hslot u l)
    have he : aeval z (∑ u, c u • table u l) =
        aeval g (∑ u, c u • slot u l) * (aeval z den)^b := by
      simp only [map_sum, map_smul, hmap, Finset.sum_mul, smul_mul_assoc]
    rw [he, map_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hden)
  refine ⟨W, hW, hWd, ?_⟩
  intro v a hv hunit hroots
  have hzero (l : Fin h → Fin (r+1)) : ∑ u, c u * eval v (slot u l) = 0 := by
    simpa [map_sum, smul_eq_C_mul] using hv _ (hgraph l)
  let point : Fin (h+1) → K := Fin.cons (eval v w) a
  have hWval : eval point W = ∑ u, c u * ∏ j, point j ^ (u j).val := by
    simp only [W, map_sum, eval_monomial]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finsupp.prod_fintype _ _ (fun j => pow_zero (point j))]
    rfl
  have hrow (u : Fin (h+1) → Fin (k+1)) :
      eval v G^(h*k) * (∏ j, point j^(u j).val) =
        ∑ l : Fin h → Fin (r+1), eval v (slot u l) * ∏ i, (a i)^(l i).val := by
    simp only [slot, map_monomialSlot]
    exact (sum_monomialSlot (eval v w) (eval v G) (eval v ∘ f) u a hroots).symm
  apply (mul_eq_zero.mp (show (eval v G)^(h*k) * eval point W = 0 from ?_)).resolve_left (pow_ne_zero _ hunit)
  rw [hWval, Finset.mul_sum]
  calc
    _ = ∑ u, c u * (eval v G^(h*k) * ∏ j, point j^(u j).val) := by
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ l : Fin h → Fin (r+1), (∑ u, c u * eval v (slot u l)) * ∏ i, (a i)^(l i).val := by
      simp only [hrow, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by simp only [hzero, zero_mul, Finset.sum_const_zero]

end Branch.Incidence

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchSpecializationClosure
section


/-!
# Characteristic-zero specialization of polynomial image closure

The separating-equation bound depends on the parameter dimension and coordinate
degree, independently of the target dimension. Thus Lemma 9.1 uses one prime for
the actual image-closure inclusion, with an explicit bit bound that can also
accommodate fixed arithmetic exclusions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open MvPolynomial VPVNP.RadicalCertificate

/-- Sufficient cutoff for testing the ideal of the polynomial image, obtained by
the quantitative monic relation and graph argument. -/
def separatingDegree (h d : ℕ) : ℕ := 2 * perronSimplexBound (h + 1) (d + 1)

/-- A bounded list of degrees suffices to detect membership in the whole image closure.
The target coordinate dimension can exceed the number of parameters by any amount. -/
theorem mem_imageClosure_of_bounded_equations {ι σ K : Type*} [Finite ι] [Fintype σ]
    [Field K] [Infinite K] (Y : ι → MvPolynomial σ K) (c : ι → K) {d : ℕ}
    (hd : ∀ i, (Y i).totalDegree ≤ d)
    (hb : ∀ q : MvPolynomial ι K, q.totalDegree ≤ separatingDegree (Fintype.card σ) d →
      (∀ y ∈ polynomialImage Y, eval y q = 0) → eval c q = 0) :
    c ∈ imageClosure (polynomialImage Y) := by
  classical
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin σ
  let Y' (i : ι) := rename e (Y i)
  have he : polynomialImage Y' = polynomialImage Y := polynomialImage_rename e Y
  have hd' (i : ι) : (Y' i).totalDegree ≤ d := (totalDegree_rename_le e _).trans (hd i)
  intro q hq
  by_contra hc
  have hq' : aeval Y' q = 0 := (vanishes_on_polynomialImage_iff _ _).1 (he.symm ▸ hq)
  obtain ⟨f, hdeg, hf, hfc⟩ := Branch.bounded_separating_relation Y' c hd' q hq' hc
  have hvan := (vanishes_on_polynomialImage_iff _ _).2 hf
  rw [he] at hvan
  exact one_ne_zero (hfc.symm.trans (hb f hdeg hvan))

/-- Lemma 9.1's image-closure transfer. From an integral point in the image closure
over any characteristic-zero field one obtains a single prime avoiding the prescribed
integer. The image-closure inclusion holds over every infinite field of that prime
characteristic, in particular over the algebraic closure of the residue field. -/
theorem exists_prime_preserving_imageClosure {ι σ E : Type*}
    [Finite ι] [Fintype σ] [Field E] [CharZero E] (Y : ι → MvPolynomial σ ℤ) (c : ι → ℤ)
    (d b e : ℕ) (z : ℤ) (hz : z ≠ 0) (hzbound : z.natAbs ≤ 2 ^ e)
    (hd : ∀ i, (Y i).totalDegree ≤ d) (hb : ∀ i, coefficientNorm (Y i) ≤ 2 ^ b)
    (hc : Int.castRingHom E ∘ c ∈ imageClosure (polynomialImage
      (fun i => map (Int.castRingHom E) (Y i)))) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ primeExponent (Fintype.card σ) d
      (separatingDegree (Fintype.card σ) d) b e ∧ ¬ (p : ℤ) ∣ z ∧
      ∀ (K : Type*) [Field K] [CharP K p] [Infinite K],
        Int.castRingHom K ∘ c ∈ imageClosure (polynomialImage
          (fun i => map (Int.castRingHom K) (Y i))) := by
  obtain ⟨p, hp, hsize, hnot, hvan⟩ :=
    exists_prime_preserving_bounded_equations Y c d (separatingDegree (Fintype.card σ) d)
      b e z hz hzbound hd hb hc
  refine ⟨p, hp, hsize, hnot, ?_⟩
  intro K _ _ _
  apply mem_imageClosure_of_bounded_equations (d := d) _ _ _ (hvan K)
  exact fun i => (Finset.sup_mono (support_map_subset _ _)).trans (hd i)

end BranchSpecialization

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0129x4
section


-- SOURCE OAI.Computability.BorderVNP.BranchIncidenceBits
section
/-! # Field size for simultaneous incidence exclusions

For all strata and graph coordinates together, the number of excluded
hypersurfaces is at most the product of the slice polynomial degree and
the ambient graph dimension. Multiplying by the bound for each relation
preserves a singly exponential grid bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open VPVNP

/-- A larger stratum degree only increases the allowed incidence box. -/
theorem radius_mono_stratum (h d : ℕ) {r B : ℕ} (hr : r ≤ B) :
    radius h r d ≤ radius h B d :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (max_le_max_right 1 hr)) h

/-- The bit length of the grid size bound is polynomial when the graph
dimension and stratum cutoff have polynomial bit length and the number
of independent parameters is polynomially bounded. -/
theorem polynomiallyBounded_clog_gridBound {h B coords d : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hB : PolynomiallyBounded fun n => Nat.clog 2 (B n))
    (hc : PolynomiallyBounded fun n => Nat.clog 2 (coords n))
    (hd : PolynomiallyBounded fun n => Nat.clog 2 (d n)) :
    PolynomiallyBounded fun n => Nat.clog 2
      (B n * coords n * ((h n+1)*radius (h n) (B n) (d n))) := by
  have hs := (hh.add (.const 1)).clog
  have hone := (PolynomiallyBounded.const 1).clog
  have hm : PolynomiallyBounded fun n => Nat.clog 2 (max (B n) 1) :=
    (PolynomiallyBounded.clog_add hB hone).of_le fun n =>
      Nat.clog_mono_right 2 (by omega)
  have hr := PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul hm
    (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog_mul hs hd) hone)) hh
  exact PolynomiallyBounded.clog_mul (PolynomiallyBounded.clog_mul hB hc)
    (PolynomiallyBounded.clog_mul hs hr)

end Branch.Incidence

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchMixtureSelection
section
/-!
# Choosing all weighted slices at once

For each possible highest nonzero coefficient of the weighted equations and each
graph coordinate, an incidence relation gives a nonzero equation in that coordinate
and the slice scalars. One nonzero coefficient of each such equation suffices: away
from its zeros every coordinate has only finitely many choices. This produces a finite
intersection with precisely as many slices as there are parameters.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {E K I S : Type*} [Field E] [Fintype E] [Field K] [Fintype I] [Fintype S] {h : ℕ}

/-- Choose a grid point at which all the relations retain a nonzero univariate
coefficient. The resulting coordinate-root conditions allow only finitely many
graph points in each stratum. -/
theorem finite_coordinate_strata (embed : E →+* K) (W : S → I → MvPolynomial (Fin (h+1)) K)
    (D : ℕ) (hne : ∀ r i, W r i ≠ 0) (hdeg : ∀ r i, (W r i).totalDegree ≤ D)
    (hsize : Fintype.card S * Fintype.card I * D < Fintype.card E) :
    ∃ a : Fin h → E, (⋃ r : S, {v : I → K |
      ∀ i, eval (Fin.cons (v i) (embed ∘ a)) (W r i) = 0}).Finite := by
  classical
  let U (j : S × I) := finSuccEquiv K h (W j.1 j.2)
  have hU (j) : U j ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv K h).injective).mpr (hne j.1 j.2)
  let c (j : S × I) := (U j).leadingCoeff
  have hc (j) : c j ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hU j)
  have hd (j) : (c j).totalDegree ≤ D := by
    have hj := totalDegree_coeff_finSuccEquiv_add_le (W j.1 j.2) (U j).natDegree (hc j)
    exact (Nat.le_add_right _ _).trans (hj.trans (hdeg ..))
  let en := (Fintype.equivFin (S × I)).symm
  have hs : (∑ j, (c (en j)).totalDegree) < Fintype.card E := by
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun j _ => hd (en j)))
    simpa [Fintype.card_prod] using hsize
  obtain ⟨a, ha⟩ := exists_constants_avoiding embed (fun j => c (en j)) (fun j => hc _) hs
  refine ⟨a, Set.finite_iUnion fun r => ?_⟩
  let Q (i : I) := Polynomial.map (eval (embed ∘ a)) (U (r,i))
  have hQ (i) : Q i ≠ 0 := by
    intro hz
    have he := congrArg (fun P : Polynomial K => P.coeff (U (r,i)).natDegree) hz
    apply ha (en.symm (r,i))
    rw [en.apply_symm_apply]
    change eval (embed ∘ a) ((U (r,i)).coeff (U (r,i)).natDegree) = 0
    simpa only [Q, Polynomial.coeff_map, Polynomial.coeff_zero] using he
  let roots (i : I) := {x : K | (Q i).IsRoot x}
  have (i : I) : Finite (roots i) := Set.finite_coe_iff.mpr <| Polynomial.finite_setOfPred_isRoot (hQ i)
  let V := {v : I → K | ∀ i, eval (Fin.cons (v i) (embed ∘ a)) (W r i) = 0}
  let f (v : V) (i : I) : roots i :=
    ⟨v.val i, by change (Q i).eval (v.val i) = 0; simpa only [eval_eq_eval_mv_eval'] using v.prop i⟩
  apply Set.finite_coe_iff.mp
  exact Finite.of_injective f (fun v w e => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i)))

omit [Fintype I] in
/-- At a point outside the base fiber, the weighted polynomial has a unique
positive top degree whenever the selected scalar tuple consists of roots.
Truncating there gives exactly the equations used by the incidence algebra. -/
theorem top_stratum_of_roots {B : ℕ} (F : Polynomial (MvPolynomial I K)) (v : I → K)
    (a : Fin h → K) (hh : 0 < h) (hF : F.natDegree ≤ B)
    (hv : F.map (eval v) ≠ 0) (hroot : ∀ j, (F.map (eval v)).eval (a j) = 0) :
    ∃ r : Fin B, eval v (F.coeff (r.val+1)) ≠ 0 ∧
      ∀ j, eval v (F.coeff (r.val+1)) * (a j)^(r.val+1) +
        ∑ i : Fin (r.val+1), eval v (F.coeff i.val) * (a j)^i.val = 0 := by
  let P := F.map (eval v)
  have hpos : P.natDegree ≠ 0 := by
    intro hz
    have h := hroot ⟨0, hh⟩
    change P.eval _ = 0 at h
    rw [Polynomial.eq_C_of_natDegree_eq_zero hz, Polynomial.eval_C] at h
    exact hv ((Polynomial.eq_C_of_natDegree_eq_zero hz).trans (by simp [h]))
  have hle : P.natDegree ≤ B := (Polynomial.natDegree_map_le ..).trans hF
  let r : Fin B := ⟨P.natDegree-1, by omega⟩
  have he : r.val+1 = P.natDegree := by dsimp [r]; omega
  refine ⟨r, ?_, fun j => ?_⟩
  · rw [he, ← Polynomial.coeff_map]
    exact Polynomial.leadingCoeff_ne_zero.mpr hv
  · have hz := hroot j
    change P.eval (a j) = 0 at hz
    rw [Polynomial.eval_eq_sum_range, ← he, Finset.sum_range_succ] at hz
    rw [← Fin.sum_univ_eq_sum_range] at hz
    simpa only [P, Polynomial.coeff_map, add_comm] using hz

end Branch.Incidence

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0129x6
section


-- SOURCE OAI.Computability.BorderVNP.BranchSpecializationBits
section
/-!
# Polynomial bit length of the specialization prime

The determinant may have exponentially many binary digits. Its avoiding
prime has polynomially many, even for the effective separating-degree bound
obtained from a Perron relation. The size parameter here is the manuscript's
`M` in §9.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open VPVNP PolynomiallyBounded

/-- Polynomial parameter dimension and polynomial logarithms of the degree
and height allowances suffice for the row-specialization prime. -/
theorem polynomiallyBounded_primeExponent {h d D b e : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hd : PolynomiallyBounded fun n => Nat.clog 2 (d n))
    (hD : PolynomiallyBounded fun n => Nat.clog 2 (D n))
    (hb : PolynomiallyBounded fun n => Nat.clog 2 (b n))
    (he : PolynomiallyBounded fun n => Nat.clog 2 (e n)) :
    PolynomiallyBounded fun n => primeExponent (h n) (d n) (D n) (b n) (e n) := by
  have ha := (clog_add (clog_mul hd hD) (.clog (.const 1))).mul hh
  exact ((PolynomiallyBounded.const 2).mul (ha.add
      (clog_add (clog_add (clog_add ha.clog (clog_mul hb hD)) he) (.clog (.const 2))))).add (.const 1)

/-- With the effective separating degree in `h+1` parameters, the resulting
prime exponent is still polynomially bounded. -/
theorem polynomiallyBounded_perron_primeExponent {h d b e : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hd : PolynomiallyBounded fun n => Nat.clog 2 (d n))
    (hb : PolynomiallyBounded fun n => Nat.clog 2 (b n))
    (he : PolynomiallyBounded fun n => Nat.clog 2 (e n)) :
    PolynomiallyBounded fun n => primeExponent (h n) (d n)
      (2 * RadicalCertificate.perronSimplexBound (h n + 1) (d n + 1)) (b n) (e n) := by
  apply polynomiallyBounded_primeExponent hh hd _ hb he
  exact PolynomiallyBounded.clog_mul (.clog (.const 2))
    (RadicalCertificate.polynomiallyBounded_clog_perronSimplexBound (hh.add (.const 1))
      (PolynomiallyBounded.clog_add hd (.clog (.const 1))))

end BranchSpecialization

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchCurveDVR
section
/-!
# The discrete place of a separably parametrized curve

A valuation of a finite separable extension of the rational function field
centered above zero on the parameter line is the localization at its center
of the integral closure of the line. This gives a discrete valuation ring
even when the original affine parameter coordinates have poles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

/-- A valuation subring centered at a nonzero prime of a Dedekind subring with
the same fraction field is the local ring at its center. -/
theorem valuation_eq_localization {L : Type*} [Field L] (B : Subring L)
    [IsDedekindDomain B] [IsFractionRing B L]
    (V : ValuationSubring L) (hBV : B ≤ V.toSubring)
    (hne : (IsLocalRing.maximalIdeal V).comap (Subring.inclusion hBV) ≠ ⊥) :
    (LocalSubring.ofPrime B ((IsLocalRing.maximalIdeal V).comap
      (Subring.inclusion hBV))).toSubring = V.toSubring := by
  let i := Subring.inclusion hBV
  let P := (IsLocalRing.maximalIdeal V).comap i
  let W := (LocalSubring.ofPrime B P).toSubring
  have : IsDiscreteValuationRing W :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hne W
  have : IsFractionRing W L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl W L
  have hu (a : P.primeCompl) : IsUnit (i a.val) := by
    by_contra h
    exact a.property h
  let f : W →+* V := IsLocalization.lift (S := W) hu
  have hf (x : B) : f (algebraMap B W x) = i x := IsLocalization.lift_eq hu x
  have incl : V.subtype.comp f = W.subtype := by
    apply IsLocalization.ringHom_ext P.primeCompl
    ext x
    change (f (algebraMap B W x) : L) = x.val
    rw [hf]
    rfl
  have : IsLocalHom f := by
    constructor
    intro w hw
    obtain ⟨x, y, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl w
    apply (IsLocalization.AtPrime.isUnit_mk'_iff W P x y).mpr
    have hmul : f (IsLocalization.mk' W x y) * i y.val = i x := by
      rw [← hf, ← hf, ← map_mul, IsLocalization.mk'_spec]
    change ¬ ¬ IsUnit (i x)
    exact not_not.mpr (hmul ▸ hw.mul (hu y))
  have surj := (bijective_rangeRestrict_comp_of_valuationRing f V.subtype incl).surjective
  change W = V.toSubring
  apply le_antisymm
  · intro x hx
    have e : (f ⟨x, hx⟩ : L) = x := RingHom.congr_fun incl ⟨x, hx⟩
    rw [← e]
    exact (f ⟨x, hx⟩).property
  · intro x hx
    obtain ⟨y, hy⟩ := surj (V.subtype.rangeRestrict ⟨x, hx⟩)
    have e : y.val = x := (RingHom.congr_fun incl y).symm.trans (congrArg Subtype.val hy)
    exact e ▸ y.property

/-- The normalization of the parameter line in the curve function field,
as an actual subring of that field. -/
noncomputable abbrev lineNormalization (K L : Type*) [Field K] [Field L] [Algebra (Polynomial K) L] :
    Subring L := (integralClosure (Polynomial K) L).toSubring

/-- A place above zero is the local ring at a nonzero prime of the normalization
of the parameter line. -/
theorem exists_normalized_center {K L : Type*} [Field K] [Field L]
    [Algebra (Polynomial K) L] [Algebra (FractionRing (Polynomial K)) L]
    [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
    [FiniteDimensional (FractionRing (Polynomial K)) L]
    [Algebra.IsSeparable (FractionRing (Polynomial K)) L]
    (V : ValuationSubring L) (hregular : ∀ a : Polynomial K, algebraMap _ L a ∈ V)
    (hzero : algebraMap (Polynomial K) L Polynomial.X ∈ V.nonunits) :
    ∃ (P : Ideal (lineNormalization K L)) (_ : P.IsPrime), P ≠ ⊥ ∧
      (LocalSubring.ofPrime (lineNormalization K L) P).toSubring = V.toSubring := by
  let B := (integralClosure (Polynomial K) L).toSubring
  have : IsDedekindDomain B := inferInstanceAs (IsDedekindDomain (integralClosure (Polynomial K) L))
  have : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension
    (Polynomial K) (FractionRing (Polynomial K)) L (integralClosure (Polynomial K) L)
  have : IsIntegrallyClosedIn V.toSubring L := inferInstanceAs (IsIntegrallyClosedIn V L)
  have hBV : B ≤ V.toSubring := Subring.integralClosure_le_iff.mpr hregular
  let P := (IsLocalRing.maximalIdeal V).comap (Subring.inclusion hBV)
  let t : B := ⟨algebraMap (Polynomial K) L Polynomial.X, isIntegral_algebraMap⟩
  have hne : P ≠ ⊥ := by
    have hm : t ∈ P := V.coe_mem_nonunits_iff.mp hzero
    have h : t ≠ 0 := by
      apply mt (congrArg Subtype.val)
      change algebraMap (Polynomial K) L Polynomial.X ≠ 0
      rw [IsScalarTower.algebraMap_apply (Polynomial K) (FractionRing (Polynomial K)) L]
      let j := algebraMap (FractionRing (Polynomial K)) L
      let k := algebraMap (Polynomial K) (FractionRing (Polynomial K))
      intro hz
      exact Polynomial.X_ne_zero ((IsFractionRing.injective _ _ : Function.Injective k)
        ((j.injective (hz.trans (map_zero j).symm)).trans (map_zero k).symm))
    exact fun e => h (show t ∈ (⊥ : Ideal B) from e ▸ hm)
  exact ⟨P, inferInstance, hne, valuation_eq_localization B V hBV hne⟩

/-- Above `t = 0` a valuation ring of a finite separable one-variable function
field is discrete. The regularity of any outputs in the ring is preserved. -/
theorem discrete_place_over_parameter {K L : Type*} [Field K] [Field L]
    [Algebra (Polynomial K) L] [Algebra (FractionRing (Polynomial K)) L]
    [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
    [FiniteDimensional (FractionRing (Polynomial K)) L]
    [Algebra.IsSeparable (FractionRing (Polynomial K)) L]
    (V : ValuationSubring L) (hregular : ∀ a : Polynomial K, algebraMap _ L a ∈ V)
    (hzero : algebraMap (Polynomial K) L Polynomial.X ∈ V.nonunits) :
    IsDiscreteValuationRing V := by
  obtain ⟨P, _, hne, eq⟩ := exists_normalized_center V hregular hzero
  change IsDiscreteValuationRing V.toSubring
  rw [← eq]
  have : IsDedekindDomain (lineNormalization K L) :=
    inferInstanceAs (IsDedekindDomain (integralClosure (Polynomial K) L))
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ hne _

end Branch

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCone
section


/-!
# Clearing a common denominator in a rational image

Adjoining one homogeneous coordinate turns a rational chart parametrization into a
polynomial parametrization of its affine cone. The equations used below involve only
one extra parameter, independently of the number of outputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- Homogenize an equation to its total degree in a new coordinate. -/
noncomputable def coneEquation {ι K : Type*} [Field K] (p : MvPolynomial ι K) :
    MvPolynomial (Option ι) K :=
  ∑ m ∈ p.support, X none ^ (p.totalDegree - m.sum (fun _ e => e)) *
    rename some (monomial m (p.coeff m))

/-- Homogenization recovers the equation on the affine chart over any extension field. -/
theorem eval_coneEquation {ι K L : Type*} [Field K] [Field L] (f : K →+* L)
    (p : MvPolynomial ι K) (a : L) (b : ι → L) (ha : a ≠ 0) :
    eval₂ f (fun j : Option ι => j.elim a b) (coneEquation p) =
      a ^ p.totalDegree * eval₂ f (fun i => b i / a) p := by
  classical
  conv_rhs => rhs; rw [p.as_sum]
  simp only [coneEquation, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, eval₂_rename,
    eval₂_monomial, Function.comp_apply, Option.elim, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finsupp.prod, Finsupp.sum, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have hm' := le_totalDegree hm
  change ∑ i ∈ m.support, m i ≤ p.totalDegree at hm'
  rw [← Nat.sub_add_cancel hm', pow_add]
  field_simp
  rw [Nat.add_sub_cancel]
  ring

/-- Scaling every homogeneous coordinate scales the value by the power of the
total degree, including at scale zero. -/
theorem eval_coneEquation_scale {ι K L : Type*} [Field K] [CommRing L] (f : K →+* L)
    (p : MvPolynomial ι K) (t : L) (x : Option ι → L) :
    eval₂ f (fun j => t * x j) (coneEquation p) =
      t ^ p.totalDegree * eval₂ f x (coneEquation p) := by
  classical
  simp only [coneEquation, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, eval₂_rename,
    eval₂_monomial, Function.comp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hm' := le_totalDegree hm
  change ∑ i ∈ m.support, m i ≤ p.totalDegree at hm'
  have e := congrArg (t ^ ·) (Nat.sub_add_cancel hm')
  rw [pow_add] at e
  rw [← e]
  ring

/-- Substituting polynomials of degree at most one cannot increase total degree. -/
theorem totalDegree_affine_substitution {ι κ K : Type*} [Field K]
    (p : MvPolynomial ι K) (u : ι → MvPolynomial κ K) (hu : ∀ i, (u i).totalDegree ≤ 1) :
    (aeval u p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => arg 1; rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd ..).trans ?_
  refine (Finset.sum_le_sum (fun i (_ : i ∈ m.support) => (totalDegree_pow ..).trans
    ((Nat.mul_le_mul_left (m i) (hu i)).trans_eq (Nat.mul_one _)))).trans ?_
  exact le_totalDegree hm

/-- A polynomial map from the affine cone with parameters `(s,x)`, sending these
parameters to `(s b(x), s a₁(x), …)`. -/
noncomputable def coneTable {ι K : Type*} [Field K] {h : ℕ} (b : MvPolynomial (Fin h) K)
    (a : ι → MvPolynomial (Fin h) K) : Option ι → MvPolynomial (Fin (h+1)) K :=
  fun i => X 0 * rename Fin.succ (i.elim b a)

/-- The cone chart has only one more parameter and its coordinate degrees rise by at most one. -/
theorem coneTable_degree {ι K : Type*} [Field K] {h d : ℕ} (b : MvPolynomial (Fin h) K)
    (a : ι → MvPolynomial (Fin h) K) (hb : b.totalDegree ≤ d) (ha : ∀ i, (a i).totalDegree ≤ d)
    (i : Option ι) : (coneTable b a i).totalDegree ≤ d + 1 := by
  have hi : (i.elim b a).totalDegree ≤ d := by cases i <;> simp [*, Option.elim]
  exact (totalDegree_mul ..).trans (by
    rw [totalDegree_X]; have := (totalDegree_rename_le Fin.succ _).trans hi; omega)

/-- Substitution into the cone table followed by evaluation at `(s,x)` evaluates the
homogeneous output variables at their indicated values. -/
theorem eval_coneTable {ι K L : Type*} [Field K] [Field L] {h : ℕ} (f : K →+* L)
    (b : MvPolynomial (Fin h) K) (a : ι → MvPolynomial (Fin h) K)
    (p : MvPolynomial (Option ι) K) (s : L) (x : Fin h → L) :
    eval₂ f (Fin.cons s x) (aeval (coneTable b a) p) =
      eval₂ f (fun j => s * eval₂ f x (j.elim b a)) p := by
  have hom : (eval₂Hom f (Fin.cons s x)).comp (aeval (coneTable b a)).toRingHom =
      eval₂Hom f (fun j => s * eval₂ f x (j.elim b a)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [RingHom.comp_apply]
    · intro j
      simp [RingHom.comp_apply, coneTable, eval₂_rename]
  exact RingHom.congr_fun hom p

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurveGraphDimension
section


/-!
# The dimension of the projective parameter charts

The closed graph chart has the same rational function field as the original
parameter space. Dividing each homogeneous ratio by the zeroth ratio recovers
the original independent variables. Noether normalization then determines the
dimension of the graph chart and the height at each point of its deformation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- The graph chart parametrization over its scalar field. -/
noncomputable def graphChartAlgHom {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (k : Option σ) : MvPolynomial (Option σ ⊕ ι) K →ₐ[K] ParameterField σ K :=
  aeval (Sum.elim (fun j => homogeneousParameters σ K j / homogeneousParameters σ K k)
    (fun i => genericTable Y (X i)))

/-- The coordinate algebra map agrees with the chart equations used for the graph fiber. -/
theorem graphChartAlgHom_toRingHom {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (k : Option σ) : (graphChartAlgHom Y k).toRingHom = graphChartMap Y k := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change aeval _ (C a) = eval₂Hom _ _ (C a)
    rw [aeval_C, eval₂Hom_C, RingHom.comp_apply]
    change algebraMap K (ParameterField σ K) a = algebraMap _ _ (eval₂Hom C Y (C a))
    rw [eval₂Hom_C, IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (ParameterField σ K)]
    rfl
  · intro i
    change aeval _ (X i) = eval₂Hom _ _ (X i)
    rw [aeval_X, eval₂Hom_X']

/-- The rational function field of the graph chart is the full parameter field. -/
theorem chart_fraction_field {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (k : Option σ) (hk : homogeneousParameters σ K k ≠ 0) :
    IsFractionRing (graphChartAlgHom Y k).range (ParameterField σ K) := by
  let S := (graphChartAlgHom Y k).range
  let T := IntermediateField.adjoin K (S : Set (ParameterField σ K))
  let u := homogeneousParameters σ K
  have hratio (j : Option σ) : u j / u k ∈ T :=
    IntermediateField.subset_adjoin K _ ⟨X (.inl j), aeval_X _ _⟩
  have hX (i : σ) : algebraMap (MvPolynomial σ K) (ParameterField σ K) (X i) ∈ T := by
    have h := T.div_mem (hratio (some i)) (hratio none)
    change u (some i) / u k / (1 / u k) ∈ T at h
    rw [div_div_div_cancel_right₀ hk, div_one] at h
    exact h
  have hpoly (p : MvPolynomial σ K) : algebraMap _ (ParameterField σ K) p ∈ T := by
    induction p using MvPolynomial.induction_on with
    | C a => exact T.algebraMap_mem a
    | add p q hp hq => simpa only [map_add] using T.add_mem hp hq
    | mul_X p i hp => simpa only [map_mul] using T.mul_mem hp (hX i)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨p, q, _, he⟩ := IsFractionRing.div_surjective (MvPolynomial σ K) z
  have h : z ∈ T := he ▸ T.div_mem (hpoly p) (hpoly q)
  obtain ⟨x, hx, y, hy, eq⟩ := IntermediateField.mem_adjoin_iff_div.mp h
  rw [Algebra.adjoin_eq] at hx hy
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, eq⟩

/-- Each graph chart on a nonzero homogeneous parameter has dimension exactly
the number of independent parameters, regardless of the output dimension. -/
theorem chart_dimension {σ ι K : Type*} [Field K] [Finite σ] [Finite ι]
    (Y : ι → MvPolynomial σ K) (k : Option σ) (hk : homogeneousParameters σ K k ≠ 0) :
    ringKrullDim (graphChartAlgHom Y k).range = Nat.card σ := by
  classical
  let S := (graphChartAlgHom Y k).range
  have : Algebra.FiniteType K S := .of_surjective (graphChartAlgHom Y k).rangeRestrict
    (graphChartAlgHom Y k).rangeRestrict_surjective
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K S
  let R := MvPolynomial (Fin n) K
  let : Algebra R S := g.toRingHom.toAlgebra
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Algebra.IsIntegral R S := ⟨hint⟩
  have : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  let L := ParameterField σ K
  have : IsFractionRing S L := chart_fraction_field Y k hk
  have : Algebra.IsAlgebraic S L := IsLocalization.isAlgebraic L (nonZeroDivisors S)
  have : Algebra.IsAlgebraic (MvPolynomial σ K) L :=
    IsLocalization.isAlgebraic L (nonZeroDivisors (MvPolynomial σ K))
  let := Fintype.ofFinite σ
  have hA : IsTranscendenceBasis K (algebraMap R S ∘ X) :=
    (IsTranscendenceBasis.mvPolynomial (Fin n) K).algebraMap_comp
  have hB : IsTranscendenceBasis K (algebraMap S L ∘ algebraMap R S ∘ X) := hA.algebraMap_comp
  have hC : IsTranscendenceBasis K (algebraMap (MvPolynomial σ K) L ∘ X) :=
    (IsTranscendenceBasis.mvPolynomial σ K).algebraMap_comp
  have hcard := hB.lift_cardinalMk_eq hC
  have he : n = Nat.card σ := by simpa using hcard
  obtain ⟨m, hm, _⟩ := (⊥ : Ideal S).exists_le_maximal bot_ne_top
  exact (dimension_of_normalization m n g hinj hint).2.trans (congrArg _ he)

/-- The dimension requirement in the local height argument for (9.1) holds at
every closed point of the graph chart times the parameter line. -/
theorem chart_deformation_height {σ ι K : Type*} [Field K] [Finite σ] [Finite ι]
    (Y : ι → MvPolynomial σ K) (k : Option σ) (hk : homogeneousParameters σ K k ≠ 0)
    (m : Ideal (Polynomial (graphChartAlgHom Y k).range)) [m.IsMaximal] :
    Ideal.height (R := Polynomial (graphChartAlgHom Y k).range) m = (Nat.card σ : ℕ∞) + 1 := by
  have : Algebra.FiniteType K (graphChartAlgHom Y k).range :=
    .of_surjective (graphChartAlgHom Y k).rangeRestrict (graphChartAlgHom Y k).rangeRestrict_surjective
  have : IsNoetherianRing (graphChartAlgHom Y k).range := Algebra.FiniteType.isNoetherianRing K _
  have : Algebra.FiniteType K (Polynomial (graphChartAlgHom Y k).range) :=
    Algebra.FiniteType.trans (S := (graphChartAlgHom Y k).range) inferInstance inferInstance
  have h := affineDomain_point_height (K := K) (A := Polynomial (graphChartAlgHom Y k).range) m
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, chart_dimension Y k hk] at h
  exact_mod_cast h

/-- Coordinate ring of a prime component of an affine scheme. -/
abbrev ComponentRing {A : Type*} [CommRing A] (P : Ideal A) := A ⧸ P

/-- The deformed slices have a horizontal affine curve through the retained
isolated point on the actual graph chart. -/
theorem exists_chart_curve {σ ι K : Type*} [Field K] [Finite σ] [Finite ι]
    (Y : ι → MvPolynomial σ K) (k : Option σ) (hk : homogeneousParameters σ K k ≠ 0)
    (eqns : Finset (Polynomial (graphChartAlgHom Y k).range)) (count : eqns.card ≤ Nat.card σ)
    (m : Ideal (Polynomial (graphChartAlgHom Y k).range)) [m.IsMaximal]
    (isolated : m ∈ (Ideal.span (eqns : Set _) ⊔ Ideal.span {Polynomial.X}).minimalPrimes) :
    ∃ (P : Ideal (Polynomial (graphChartAlgHom Y k).range)),
      P ∈ (Ideal.span (eqns : Set _)).minimalPrimes ∧ P < m ∧
      ringKrullDim (ComponentRing (A := Polynomial (graphChartAlgHom Y k).range) P) = 1 ∧
      Function.Injective (Polynomial.aeval (R := K) (Ideal.Quotient.mk (R := Polynomial (graphChartAlgHom Y k).range) P Polynomial.X)) := by
  have : Algebra.FiniteType K (graphChartAlgHom Y k).range := .of_surjective
    (graphChartAlgHom Y k).rangeRestrict (graphChartAlgHom Y k).rangeRestrict_surjective
  have : Algebra.FiniteType K (Polynomial (graphChartAlgHom Y k).range) :=
    Algebra.FiniteType.trans (S := (graphChartAlgHom Y k).range) inferInstance inferInstance
  apply exists_affine_curve (K := K) (A := Polynomial (graphChartAlgHom Y k).range)
    eqns Polynomial.X m isolated
  rw [chart_deformation_height Y k hk]
  exact_mod_cast (Nat.lt_succ_of_le count)

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.DecisionDeformationFractionField
section


/-! # The function field of the deformation curve

A dominant parameter on a one-dimensional affine domain gives a finite extension
of the rational function field. The two explicit homomorphisms below evaluate
polynomials and rational functions at that same parameter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open scoped nonZeroDivisors

variable (E : Type*) {A : Type*} [Field E] [CommRing A] [IsDomain A] [Algebra E A]

/-- Evaluate a parameter polynomial in the coordinate ring and include its value
in the curve's fraction field. -/
noncomputable def parameterPolynomialMap (t : A) : Polynomial E →+* FractionRing A :=
  (algebraMap A (FractionRing A)).comp (Polynomial.aeval (R := E) t).toRingHom

/-- The rational-function embedding induced by a dominant parameter. -/
noncomputable def parameterFractionMap (t : A) (ht : Function.Injective (Polynomial.aeval (R := E) t)) :
    FractionRing (Polynomial E) →+* FractionRing A :=
  IsFractionRing.lift (g := parameterPolynomialMap E t) ((IsFractionRing.injective A _).comp ht)

/-- The rational-function embedding extends polynomial evaluation. -/
theorem parameterFractionMap_polynomial (t : A) (ht : Function.Injective (Polynomial.aeval (R := E) t))
    (p : Polynomial E) :
    parameterFractionMap E t ht (algebraMap _ (FractionRing (Polynomial E)) p) =
      parameterPolynomialMap E t p :=
  IsFractionRing.lift_algebraMap _ _

private theorem fraction_trdeg_one [Algebra.FiniteType E A] (hd : ringKrullDim A = 1) :
    Algebra.trdeg E (FractionRing A) = 1 := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (α := A)
  have hh : (m.height : WithBot ℕ∞) = 1 :=
    (Branch.affineDomain_point_height (K := E) m).trans hd
  have h1 := trdeg_at_closed_point (E := E) (d := 1) m (by exact_mod_cast hh)
  have : Algebra.IsAlgebraic A (FractionRing A) := IsLocalization.isAlgebraic _ A⁰
  rw [← trdeg_add_eq E A, trdeg_eq_zero (R := A), add_zero, h1, Nat.cast_one]

/-- A compatible embedding of the rational parameter field has finite degree
in the function field of an affine integral curve. -/
theorem affineCurveFraction_finite [Algebra.FiniteType E A] (hd : ringKrullDim A = 1)
    [Algebra (FractionRing (Polynomial E)) (FractionRing A)]
    [IsScalarTower E (FractionRing (Polynomial E)) (FractionRing A)] :
    FiniteDimensional (FractionRing (Polynomial E)) (FractionRing A) := by
  let K := FractionRing (Polynomial E)
  let L := FractionRing A
  have : Algebra.IsAlgebraic (Polynomial E) K := IsLocalization.isAlgebraic _ (Polynomial E)⁰
  have hK : Algebra.trdeg E K = 1 := by
    rw [← trdeg_add_eq E (Polynomial E), trdeg_eq_zero (R := Polynomial E), add_zero, Polynomial.trdeg_of_isDomain]
  have hL : Algebra.trdeg E L = 1 := fraction_trdeg_one E hd
  have h := lift_trdeg_add_eq E K L
  rw [hK, hL, Cardinal.lift_one, Cardinal.lift_one] at h
  have : Algebra.IsAlgebraic K L := trdeg_eq_zero_iff.mp (by
    by_contra hne
    have hpos := Cardinal.lift_le.mpr (Cardinal.one_le_iff_ne_zero.mpr hne)
    rw [Cardinal.lift_one] at hpos
    have hbad := (add_le_add_right hpos 1).trans h.le
    norm_num at hbad)
  have : Algebra.EssFiniteType A L := Algebra.EssFiniteType.of_isLocalization _ A⁰
  have : Algebra.EssFiniteType E L := Algebra.EssFiniteType.comp E A L
  have : Algebra.EssFiniteType K L := Algebra.EssFiniteType.of_comp E K L
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

/-- The maps evaluating the parameter determine the two scalar towers needed for
places of the function field, and make the function field a finite extension. -/
theorem affineCurveParameter [Algebra.FiniteType E A] (t : A)
    (ht : Function.Injective (Polynomial.aeval (R := E) t)) (hd : ringKrullDim A = 1) :
    letI := (parameterPolynomialMap E t).toAlgebra
    letI := (parameterFractionMap E t ht).toAlgebra
    IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) (FractionRing A) ∧
      IsScalarTower E (FractionRing (Polynomial E)) (FractionRing A) ∧
      FiniteDimensional (FractionRing (Polynomial E)) (FractionRing A) := by
  let := (parameterPolynomialMap E t).toAlgebra
  let := (parameterFractionMap E t ht).toAlgebra
  have hpoly : IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) (FractionRing A) :=
    .of_algebraMap_eq (fun p => (parameterFractionMap_polynomial E t ht p).symm)
  have : IsScalarTower E (Polynomial E) (FractionRing A) := .of_algebraMap_eq (fun x => by
    change algebraMap E (FractionRing A) x = algebraMap A (FractionRing A)
      (Polynomial.aeval t (Polynomial.C x))
    rw [Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply])
  have hE : IsScalarTower E (FractionRing (Polynomial E)) (FractionRing A) :=
    IsScalarTower.to₁₃₄ E (Polynomial E) _ _
  exact ⟨hpoly, hE, affineCurveFraction_finite E hd⟩

end Decision

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurveArithmeticPlace
section


/-!
# Restriction of the geometric place to the finite coefficient field

The function field generated by the coordinates over the rational parameter
field of the advice is finite separable by the same Jacobian. The restricted
valuation remains centered above zero, is discrete, and has finite residue
field. These are the field hypotheses for the Laurent expansion in §10.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

/-- The residue field of a centered place of a finite separable function field
over a finite constant field is finite. -/
theorem finite_residue_over_parameter {K L : Type*} [Field K] [Finite K] [Field L]
    [Algebra (Polynomial K) L] [Algebra (FractionRing (Polynomial K)) L]
    [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
    [FiniteDimensional (FractionRing (Polynomial K)) L]
    [Algebra.IsSeparable (FractionRing (Polynomial K)) L]
    (V : ValuationSubring L) (hregular : ∀ a : Polynomial K, algebraMap _ L a ∈ V)
    (hzero : algebraMap (Polynomial K) L Polynomial.X ∈ V.nonunits) :
    Finite (IsLocalRing.ResidueField V) := by
  let B := lineNormalization K L
  obtain ⟨P, hP, hne, heq⟩ := exists_normalized_center V hregular hzero
  have : IsDedekindDomain B := inferInstanceAs (IsDedekindDomain (integralClosure (Polynomial K) L))
  have : P.IsMaximal := hP.isMaximal hne
  let : Field (B ⧸ P) := Ideal.Quotient.field P
  let : Algebra (Polynomial K) B := inferInstanceAs (Algebra (Polynomial K)
    (integralClosure (Polynomial K) L))
  let j : Polynomial K →+* B := algebraMap _ (integralClosure (Polynomial K) L)
  have hj : j.Finite := by
    have : IsNoetherian (Polynomial K) (integralClosure (Polynomial K) L) :=
      IsIntegralClosure.isNoetherian (Polynomial K) (FractionRing (Polynomial K)) L _
    exact RingHom.finite_algebraMap.mpr (inferInstanceAs (Module.Finite (Polynomial K)
      (integralClosure (Polynomial K) L)))
  let f := (Ideal.Quotient.mk P).comp (j.comp Polynomial.C)
  have hf : f.FiniteType := (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).comp
    (hj.finiteType.comp (RingHom.finiteType_algebraMap.mpr (inferInstanceAs
      (Algebra.FiniteType K (Polynomial K)))))
  let : Algebra K (B ⧸ P) := f.toAlgebra
  have : Module.Finite K (B ⧸ P) := RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr hf
  have : Finite (B ⧸ P) := Module.finite_of_finite K
  let e : Localization.AtPrime P ≃+* V := (LocalSubring.ofPrimeEquiv B P).toRingEquiv.trans
    (RingEquiv.subringCongr heq)
  let r := IsLocalRing.ResidueField.mapEquiv e
  have : Finite (IsLocalRing.ResidueField (Localization.AtPrime P)) := inferInstanceAs (Finite P.ResidueField)
  exact Finite.of_surjective r r.surjective

/-- Restricting the geometric place along a field embedding preserves vanishing
in the residue field as well as regularity. -/
theorem vanishes_at_comap {L Ω : Type*} [Field L] [Field Ω] (V : ValuationSubring Ω)
    (f : L →+* Ω) (z : L) : z ∈ (V.comap f).nonunits ↔ f z ∈ V.nonunits := by
  rw [(V.comap f).mem_nonunits_iff_or, V.mem_nonunits_iff_or, map_eq_zero,
    ValuationSubring.mem_comap, map_inv₀]

/-- On the arithmetic function field generated by the root coordinates the
restricted geometric place supplies precisely a discrete ring with finite
residue field and the same output residues. -/
theorem arithmetic_place_of_nonsingular_root {E L Ω ι : Type*} [Field E] [Finite E]
    [Field L] [Field Ω] [Algebra (Polynomial E) L] [Algebra (FractionRing (Polynomial E)) L]
    [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) L] [Fintype ι] [DecidableEq ι]
    (g : ι → MvPolynomial ι (FractionRing (Polynomial E))) (x : ι → L)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (hroot : ∀ i, MvPolynomial.aeval x (g i) = 0)
    (hjac : (Matrix.of fun i j => MvPolynomial.aeval x (MvPolynomial.pderiv j (g i))).det ≠ 0)
    (V : ValuationSubring Ω) (f : L →+* Ω)
    (hreg : ∀ a : Polynomial E, f (algebraMap _ L a) ∈ V)
    (h0 : f (algebraMap (Polynomial E) L Polynomial.X) ∈ V.nonunits) :
    IsDiscreteValuationRing (V.comap f) ∧ Finite (IsLocalRing.ResidueField (V.comap f)) := by
  obtain ⟨_, _⟩ := finite_separable_of_nonsingular_system g x hgen hroot hjac
  have ht := (vanishes_at_comap V f _).mpr h0
  exact ⟨discrete_place_over_parameter (V.comap f) hreg ht,
    finite_residue_over_parameter (V.comap f) hreg ht⟩

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurveModel
section


/-!
# Function field and place of a branch of the deformation

The branch records the nonsingular point on the generic fiber and a common
discrete place for every coordinate of the prescribed output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

universe u

namespace Branch

open MvPolynomial

variable {K : Type u} [Field K] {I : Type*} {h : ℕ}

/-- A finite separable branch with its generic parameters and its discrete
valuation above the prescribed special-fiber point. -/
structure GeometricBranch (Y : I → MvPolynomial (Fin h) K) (c : I → K)
    (g : Fin h → MvPolynomial (Fin h) (FractionRing (Polynomial K))) where
  /-- Function field of the component through the retained point. -/
  L : Type u
  [fieldL : Field L]
  [algebraK : Algebra K L]
  [algebraT : Algebra (FractionRing (Polynomial K)) L]
  [tower : IsScalarTower K (FractionRing (Polynomial K)) L]
  /-- Values of the affine parameters at the generic point. -/
  x : Fin h → L
  /-- The field is generated by these parameters and the base parameter. -/
  generates : IntermediateField.adjoin (FractionRing (Polynomial K)) (Set.range x) = ⊤
  /-- The component dominates the line with finite function field degree. -/
  finiteDegree : FiniteDimensional (FractionRing (Polynomial K)) L
  /-- Separability of this function field extension. -/
  separable : Algebra.IsSeparable (FractionRing (Polynomial K)) L
  /-- The deformed affine equations at the generic point. -/
  root : ∀ i, aeval x (g i) = 0
  /-- The Jacobian is invertible at that point. -/
  jacobian : (Matrix.of fun i j => aeval x (pderiv j (g i))).det ≠ 0
  /-- Place above the retained point of the special fiber. -/
  place : ValuationSubring L
  /-- The place is discrete. -/
  discrete : IsDiscreteValuationRing place
  /-- The parameter polynomials are regular at the place. -/
  regular : ∀ p : Polynomial K, algebraMap (FractionRing (Polynomial K)) L
    (algebraMap _ _ p) ∈ place
  /-- The distinguished parameter vanishes at the place. -/
  parameter_zero : algebraMap (FractionRing (Polynomial K)) L
    (algebraMap (Polynomial K) _ Polynomial.X) ∈ place.nonunits
  /-- Every prescribed output is regular and has the retained value. -/
  outputs : ∀ i, aeval x (Y i) ∈ place ∧ aeval x (Y i) - algebraMap K L (c i) ∈ place.nonunits

attribute [instance] GeometricBranch.fieldL GeometricBranch.algebraK GeometricBranch.algebraT
  GeometricBranch.tower

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurveRealization
section


/-!
# The place of the deformation through the chosen output

For a point on the special fiber of the affine curve and a square system
in its generic parameters, nonsingularity and generation of the function
field give a single discrete valuation ring. Every regular coordinate
specializes there to its prescribed value. No regularity of the individual
parameter functions is imposed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- The function field of the component has a discrete place above the chosen
point of the zero fiber, with simultaneous specialization of all coordinate
functions. This combines the Jacobian separability argument and normalization
over the parameter line. -/
theorem place_at_special_point {K A L ι : Type*} [Field K] [CommRing A]
    [Field L] [Algebra K A] [Algebra A L] [IsFractionRing A L]
    [Algebra (Polynomial K) A] [Algebra (Polynomial K) L] [IsScalarTower (Polynomial K) A L]
    [Algebra (FractionRing (Polynomial K)) L]
    [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
    [Fintype ι] [DecidableEq ι] (point : A →ₐ[K] K)
    (hzero : point (algebraMap (Polynomial K) A Polynomial.X) = 0)
    (g : ι → MvPolynomial ι (FractionRing (Polynomial K))) (x : ι → L)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial K)) (Set.range x) = ⊤)
    (hroot : ∀ i, aeval x (g i) = 0)
    (hjac : (Matrix.of fun i j => aeval x (pderiv j (g i))).det ≠ 0) :
    ∃ (V : ValuationSubring L) (regular : ∀ a : A, algebraMap A L a ∈ V),
      IsDiscreteValuationRing V ∧ algebraMap (Polynomial K) L Polynomial.X ∈ V.nonunits ∧
      ∀ a : A, IsLocalRing.residue V ⟨algebraMap A L a, regular a⟩ =
        IsLocalRing.residue V ⟨algebraMap A L (algebraMap K A (point a)), regular _⟩ := by
  obtain ⟨hfin, hsep⟩ := finite_separable_of_nonsingular_system g x hgen hroot hjac
  let inc := algebraMap A L
  have hker : RingHom.ker inc ≤ RingHom.ker point.toRingHom :=
    fun a ha => by
      have eq : a = 0 := IsFractionRing.injective A L (ha.trans (map_zero inc).symm)
      simp [eq]
  obtain ⟨V, hreg, hspec⟩ := valuationRing_of_kernel_le inc point.toRingHom hker
  have regular (a : A) : inc a ∈ V := hreg ⟨a, rfl⟩
  have h0 : algebraMap (Polynomial K) L Polynomial.X ∈ V.nonunits := by
    rw [IsScalarTower.algebraMap_apply (Polynomial K) A L]
    exact hspec _ hzero
  refine ⟨V, regular, discrete_place_over_parameter V (fun p => ?_) h0, h0, fun a => ?_⟩
  · rw [IsScalarTower.algebraMap_apply (Polynomial K) A L]
    exact regular _
  · rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    apply V.coe_mem_nonunits_iff.mp
    change inc a - inc (algebraMap K A (point a)) ∈ V.nonunits
    rw [← map_sub]
    apply hspec
    simp

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchRationalDegree
section


/-!
# Separating equations for rational charts

Polynomial cone normalization reduces effective separation for rational parametrizations
with a common denominator to effective separation for a polynomial map. The degree
bound depends on the parameter dimension and degrees, independently of the number of
output coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {K ι : Type*} [Field K] [Infinite K] [Fintype ι] {h : ℕ}

omit [Infinite K] in
private theorem eval_generic (b : MvPolynomial (Fin h) K) :
    eval₂ (algebraMap K (ParameterField (Fin h) K))
      (fun j => algebraMap _ _ (X j : MvPolynomial (Fin h) K)) b = algebraMap _ _ b := by
  let inc := algebraMap (MvPolynomial (Fin h) K) (ParameterField (Fin h) K)
  change eval₂Hom _ (fun j => inc (X j)) b = inc b
  exact RingHom.congr_fun (MvPolynomial.ringHom_ext
    (fun r => by simp [inc, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin h) K) (ParameterField (Fin h) K)])
    (fun j => by simp)) b

omit [Fintype ι] in
private theorem cone_zero_of_relation (b : MvPolynomial (Fin h) K)
    (a : ι → MvPolynomial (Fin h) K) (hb : b ≠ 0) (p : MvPolynomial ι K)
    (hp : aeval (fun i => algebraMap _ (ParameterField (Fin h) K) (a i) /
      algebraMap _ _ b) p = 0) :
    aeval (coneTable b a) (coneEquation p) = 0 := by
  let L := ParameterField (Fin h) K
  let inc := algebraMap (MvPolynomial (Fin h) K) L
  have hi : Function.Injective inc := IsFractionRing.injective _ _
  have hscalar : inc.comp C = algebraMap K L := by
    ext k; exact (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin h) K) L k).symm
  have hden : inc b ≠ 0 := (map_ne_zero_iff inc hi).mpr hb
  have hbase : aeval (fun j : Option ι => j.elim b a) (coneEquation p) = 0 := by
    apply hi
    rw [map_zero, MvPolynomial.map_aeval]
    change eval₂Hom (inc.comp C) (fun i => inc (i.elim b a)) (coneEquation p) = 0
    have hc (j : Option ι) : inc (j.elim b a) = j.elim (inc b) (inc ∘ a) := by cases j <;> rfl
    simp_rw [hc]
    rw [hscalar, coe_eval₂Hom, eval_coneEquation _ _ _ _ hden]
    change inc b ^ p.totalDegree * aeval (fun i => inc (a i) / inc b) p = 0
    rw [hp, mul_zero]
  apply MvPolynomial.funext
  intro y
  let s := y 0
  let x := fun j : Fin h => y j.succ
  have hy : y = Fin.cons s x := (Fin.cons_self_tail y).symm
  change eval₂ (RingHom.id K) y _ = _
  rw [hy, eval_coneTable]
  have hsc := eval_coneEquation_scale (RingHom.id K) p s
    (fun j : Option ι => eval₂ (RingHom.id K) x (j.elim b a))
  rw [hsc]
  have hx := congrArg (eval x) hbase
  rw [map_zero, MvPolynomial.map_aeval] at hx
  have hid : (eval x).comp (algebraMap K (MvPolynomial (Fin h) K)) = RingHom.id K := by
    ext k; simp
  rw [hid] at hx
  change eval₂ (RingHom.id K) (fun i => eval₂ (RingHom.id K) x (i.elim b a)) (coneEquation p) = 0 at hx
  rw [hx, mul_zero, map_zero]

/-- Effective separation of a rational image from a point, over an arbitrary infinite
field. The input relation may have arbitrary degree. -/
theorem bounded_rational_separator (b : MvPolynomial (Fin h) K)
    (a : ι → MvPolynomial (Fin h) K) (c : ι → K) {d : ℕ} (hb : b ≠ 0)
    (hbd : b.totalDegree ≤ d) (had : ∀ i, (a i).totalDegree ≤ d)
    (p : MvPolynomial ι K)
    (hp : aeval (fun i => algebraMap _ (ParameterField (Fin h) K) (a i) /
      algebraMap _ _ b) p = 0) (hc : eval c p ≠ 0) :
    ∃ Q : MvPolynomial ι K, Q.totalDegree ≤ 2 * perronSimplexBound (h+2) (d+2) ∧
      aeval (fun i => algebraMap _ (ParameterField (Fin h) K) (a i) / algebraMap _ _ b) Q = 0 ∧
      eval c Q = 1 := by
  classical
  let L := ParameterField (Fin h) K
  let inc := algebraMap (MvPolynomial (Fin h) K) L
  have hden : inc b ≠ 0 := (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr hb
  have he : eval (fun j : Option ι => j.elim 1 c) (coneEquation p) ≠ 0 := by
    change eval₂ (RingHom.id K) _ _ ≠ 0
    rw [eval_coneEquation _ _ _ _ one_ne_zero]
    simpa using hc
  obtain ⟨U, hU, hu, hpoint⟩ := bounded_separating_relation (coneTable b a)
    (fun j : Option ι => j.elim 1 c) (coneTable_degree b a hbd had) (coneEquation p)
    (cone_zero_of_relation b a hb p hp) he
  let u : Option ι → MvPolynomial ι K := fun j => j.elim 1 X
  refine ⟨aeval u U, (totalDegree_affine_substitution U u (fun j => by cases j <;> simp [u])).trans hU, ?_, ?_⟩
  · let rr (i : ι) := inc (a i) / inc b
    let x := fun j : Fin h => inc (X j)
    have hz := congrArg (eval₂Hom (algebraMap K L) (Fin.cons (inc b)⁻¹ x)) hu
    change eval₂ (algebraMap K L) _ (aeval (coneTable b a) U) = _ at hz
    rw [eval_coneTable, map_zero] at hz
    simp_rw [show ∀ f : MvPolynomial (Fin h) K, eval₂ (algebraMap K L) x f = inc f from eval_generic] at hz
    change aeval rr (aeval u U) = 0
    rw [← AlgHom.comp_apply, comp_aeval]
    change eval₂ (algebraMap K L) _ U = 0
    convert hz using 2
    funext j
    cases j with
    | none => simpa only [Option.elim, u, map_one] using (inv_mul_cancel₀ hden).symm
    | some i => simp [u, rr, div_eq_mul_inv, mul_comm]
  · rw [MvPolynomial.map_aeval]
    have e : (eval c).comp (algebraMap K (MvPolynomial ι K)) = RingHom.id K := by ext k; simp
    rw [e]
    have hs : (fun i => eval c (u i)) = fun j : Option ι => j.elim 1 c := by
      funext j; cases j <;> simp [u]
    rw [hs]
    exact hpoint

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurveGraphCoordinates
section


set_option synthInstance.maxHeartbeats 160000

/-!
# Recovering finite parameters from a point on the graph chart

The zeroth homogeneous chart ratio is nonzero on the finite-parameter
locus. Dividing the other ratios by it recovers parameters whose polynomial
outputs are the chart outputs. The identities hold under arbitrary field
specialization, including the generic point of a component of (9.1).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {σ ι K L : Type*} [Field K] [Field L] [Algebra K L]
variable (Y : ι → MvPolynomial σ K) (k : Option σ)

/-- The chart coordinate algebra inside the generic parameter field. -/
noncomputable abbrev ChartRing : Subalgebra K (ParameterField σ K) := (graphChartAlgHom Y k).range

/-- The `j`th homogeneous ratio viewed as an element of the coordinate algebra. -/
noncomputable def chartRatio (j : Option σ) : ChartRing Y k :=
  (graphChartAlgHom Y k).rangeRestrict (X (.inl j))

/-- One output coefficient viewed as an element of the coordinate algebra. -/
noncomputable def chartOutput (i : ι) : ChartRing Y k :=
  (graphChartAlgHom Y k).rangeRestrict (X (.inr i))

private theorem ratio_val (j : Option σ) :
    (chartRatio Y k j).val = homogeneousParameters σ K j / homogeneousParameters σ K k :=
  aeval_X _ _

private theorem output_val (i : ι) :
    (chartOutput Y k i).val = algebraMap _ (ParameterField σ K) (Y i) := by
  calc
    (chartOutput Y k i).val = genericTable Y (X i) := aeval_X _ _
    _ = _ := congrArg (algebraMap _ _) (eval₂Hom_X' C Y i)

/-- The affine parameters on the chart overlap, with values in any extension field. -/
noncomputable def chartParameters (φ : ChartRing Y k →ₐ[K] L) (i : σ) : L :=
  φ (chartRatio Y k (some i)) / φ (chartRatio Y k none)

private theorem clear_chart_denominator (φ : ChartRing Y k →ₐ[K] L)
    (hd : φ (chartRatio Y k none) ≠ 0) (p : MvPolynomial σ K) :
    ∃ (n : ℕ) (r : ChartRing Y k),
      r.val = algebraMap _ _ p * (chartRatio Y k none).val ^ n ∧
      φ r = aeval (chartParameters Y k φ) p * φ (chartRatio Y k none) ^ n := by
  let d := chartRatio Y k none
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, algebraMap K (ChartRing Y k) a, ?_, ?_⟩
    · simp only [pow_zero, mul_one]
      rfl
    · rw [aeval_C, AlgHom.commutes, pow_zero, mul_one]
  | add p q hp hq =>
    obtain ⟨n, r, hr, er⟩ := hp
    obtain ⟨m, s, hs, es⟩ := hq
    refine ⟨n+m, r * d^m + s * d^n, ?_, ?_⟩
    · simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, hr, hs, map_add,
        pow_add, d]
      ring
    · simp only [map_add, map_mul, map_pow, er, es, pow_add, d]
      ring
  | mul_X p i hp =>
    obtain ⟨n, r, hr, er⟩ := hp
    refine ⟨n+1, r * chartRatio Y k (some i), ?_, ?_⟩
    · simp only [Subalgebra.coe_mul, hr, ratio_val, homogeneousParameters, Option.elim, map_mul,
        pow_succ, div_eq_mul_inv]
      ring
    · simp only [map_mul, er, aeval_X, chartParameters, pow_succ, div_eq_mul_inv]
      rw [show φ (chartRatio Y k none) ^ n * φ (chartRatio Y k none) =
        φ (chartRatio Y k none) * φ (chartRatio Y k none) ^ n by ring]
      field_simp

/-- Specialization on the finite-parameter chart preserves every output
coefficient of the original polynomial table. -/
theorem chartOutput_specializes (φ : ChartRing Y k →ₐ[K] L)
    (hd : φ (chartRatio Y k none) ≠ 0) (i : ι) :
    φ (chartOutput Y k i) = aeval (chartParameters Y k φ) (Y i) := by
  obtain ⟨n, r, hr, er⟩ := clear_chart_denominator Y k φ hd (Y i)
  have h : r = chartOutput Y k i * chartRatio Y k none ^ n := by
    apply Subtype.ext
    rw [hr, Subalgebra.coe_mul, Subalgebra.coe_pow, output_val]
  rw [h, map_mul, map_pow] at er
  exact mul_right_cancel₀ (pow_ne_zero _ hd) er

/-- Every specialized chart coordinate is in the field generated by the
recovered affine parameters. -/
theorem chart_image_in_field (hk : homogeneousParameters σ K k ≠ 0)
    (φ : ChartRing Y k →ₐ[K] L) (hd : φ (chartRatio Y k none) ≠ 0)
    (T : IntermediateField K L) (hx : ∀ i, chartParameters Y k φ i ∈ T) :
    ∀ r : ChartRing Y k, φ r ∈ T := by
  have key : chartRatio Y k k = 1 := Subtype.ext ((ratio_val Y k k).trans (div_self hk))
  have hden : φ (chartRatio Y k none) ∈ T := by
    cases k with
    | none => rw [key, map_one]; exact T.one_mem
    | some l =>
      have h := T.inv_mem (hx l)
      simpa [chartParameters, key] using h
  have ratio (j : Option σ) : φ (chartRatio Y k j) ∈ T := by
    cases j with
    | none => exact hden
    | some i =>
      have h := T.mul_mem (hx i) hden
      simpa [chartParameters, div_mul_cancel₀ _ hd] using h
  have values (p : MvPolynomial σ K) : aeval (chartParameters Y k φ) p ∈ T := by
    induction p using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact T.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact T.add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact T.mul_mem hp (hx i)
  intro r
  obtain ⟨p, rfl⟩ := (graphChartAlgHom Y k).rangeRestrict_surjective r
  induction p using MvPolynomial.induction_on with
  | C a =>
    change φ ((graphChartAlgHom Y k).rangeRestrict (algebraMap K _ a)) ∈ T
    rw [AlgHom.commutes, AlgHom.commutes]
    exact T.algebraMap_mem a
  | add p q hp hq => rw [map_add, map_add]; exact T.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    apply T.mul_mem hp
    cases i with
    | inl j => exact ratio j
    | inr j =>
      change φ (chartOutput Y k j) ∈ T
      rw [chartOutput_specializes Y k φ hd]
      exact values (Y j)

/-- On a component of the deformed graph, the recovered parameters generate
the whole function field over the parameter field. The quotient map `π`
represents the component and its variable `X` represents the deformation
parameter. -/
theorem chart_generates_component {A E : Type*} [CommRing A] [Field E]
    [Algebra K E] [Algebra K A] [Algebra E L] [IsScalarTower K E L]
    [Algebra A L] [IsFractionRing A L] (hk : homogeneousParameters σ K k ≠ 0)
    (π : Polynomial (ChartRing Y k) →ₐ[K] A) (hπ : Function.Surjective π)
    (φ : ChartRing Y k →ₐ[K] L) (hφ : ∀ r, φ r = algebraMap A L (π (Polynomial.C r)))
    (hd : φ (chartRatio Y k none) ≠ 0)
    (ht : ∃ t : E, algebraMap A L (π Polynomial.X) = algebraMap E L t) :
    IntermediateField.adjoin E (Set.range (chartParameters Y k φ)) = ⊤ := by
  let T := IntermediateField.adjoin E (Set.range (chartParameters Y k φ))
  have hR := chart_image_in_field Y k hk φ hd (T.restrictScalars K)
    (fun i => IntermediateField.subset_adjoin E _ ⟨i, rfl⟩)
  obtain ⟨t, ht⟩ := ht
  have hA (a : A) : algebraMap A L a ∈ T := by
    obtain ⟨p, rfl⟩ := hπ a
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add]; exact T.add_mem hp hq
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, ← hφ, ht]
      exact T.mul_mem (hR r) (pow_mem (T.algebraMap_mem t) n)
  apply top_unique
  intro a _
  obtain ⟨p, q, _, e⟩ := IsFractionRing.div_surjective A a
  exact e ▸ T.div_mem (hA p) (hA q)

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchGraphBadLocus
section


/-! # Exceptional hypersurfaces for the projective graph chart

Use the manuscript's chart of the graph itself as the source. The defining polynomial
identity remains valid on all points of its closed graph, including the parameter
boundary. The input to the final avoidance step is an explicit bound for the exceptional
function and the chosen map on that graph.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {I K : Type*} [Field K] {m d e : ℕ}

/-- Coordinate values in the generic field of a standard projective chart. -/
noncomputable def graphValues (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m)) :
    Option (Fin m) ⊕ I → ParameterField (Fin m) K :=
  Sum.elim (fun j => homogeneousParameters (Fin m) K j / homogeneousParameters (Fin m) K k)
    (fun i => genericTable Y (X i))

/-- Generic affine input coordinates of the polynomial table. -/
noncomputable def affineParameter (m : ℕ) (K : Type*) [Field K] (j : Fin m) :
    ParameterField (Fin m) K := algebraMap _ _ (X j : MvPolynomial (Fin m) K)

/-- Evaluation at the generic parameters is the fraction-field inclusion. -/
theorem eval_affineParameter (p : MvPolynomial (Fin m) K) :
    aeval (affineParameter m K) p = algebraMap _ (ParameterField (Fin m) K) p := by
  let inc := IsScalarTower.toAlgHom K (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have h : aeval (affineParameter m K) = inc := by ext j; simp [inc, affineParameter]
  exact AlgHom.congr_fun h p

/-- In a graph chart all ratios and outputs have one denominator of degree at most one
and numerators of degree at most one more than the table degree. -/
theorem graphValues_rational (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) :
    ∃ (den : MvPolynomial (Fin m) K) (num : Option (Fin m) ⊕ I → MvPolynomial (Fin m) K),
      aeval (affineParameter m K) den ≠ 0 ∧ den.totalDegree ≤ 1 ∧
      (∀ j, (num j).totalDegree ≤ d+1) ∧ ∀ j,
      graphValues Y k j * aeval (affineParameter m K) den = aeval (affineParameter m K) (num j) := by
  let u : Option (Fin m) → MvPolynomial (Fin m) K := fun j => j.elim 1 X
  let inc := algebraMap (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have hu (j) : inc (u j) = homogeneousParameters (Fin m) K j := by
    cases j <;> simp [inc, u, homogeneousParameters]
  have hn (j) : inc (u j) ≠ 0 := by
    apply (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr
    cases j <;> simp [u]
  have hd (j) : (u j).totalDegree ≤ 1 := by cases j <;> simp [u]
  refine ⟨u k, Sum.elim u (fun i => Y i * u k), by rw [eval_affineParameter]; exact hn k, hd k, ?_, ?_⟩
  · rintro (j | i)
    · exact (hd j).trans (by omega)
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (hY i) (hd k))
  · rintro (j | i)
    · simp only [eval_affineParameter, Sum.elim_inl, graphValues]
      change _ / _ * inc (u k) = inc (u j)
      rw [← hu, ← hu, div_mul_cancel₀ _ (hn k)]
    · simp only [eval_affineParameter, Sum.elim_inr, graphValues, genericTable, RingHom.comp_apply,
        eval₂Hom_X', map_mul]

/-- An explicit bounded target equation avoids the image of the zero locus of `δ`
on the entire graph chart. It suffices to check `δ` at the generic chart parameters. -/
theorem graphChart_bad_locus [Infinite K] (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) (δ : MvPolynomial (Option (Fin m) ⊕ I) K)
    (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (hδ : graphChartMap Y k δ ≠ 0)
    (hδd : δ.totalDegree ≤ e) (hψd : ∀ j, (ψ j).totalDegree ≤ e) :
    ∃ f : MvPolynomial (Fin m) K, f ≠ 0 ∧ f.totalDegree ≤ perronSimplexBound (m+1) (e*(d+1)+1) ∧
      ∃ q : MvPolynomial (Option (Fin m) ⊕ I) K, graphChartMap Y k (aeval ψ f - δ*q) = 0 := by
  have eq (p : MvPolynomial (Option (Fin m) ⊕ I) K) :
      aeval (graphValues Y k) p = graphChartMap Y k p := by rw [← graphChartAlgHom_toRingHom]; rfl
  obtain ⟨den, num, hd, hdd, hn, hg⟩ := graphValues_rational Y k hY
  obtain ⟨f, hf, hfd, q, he⟩ := rational_chart_bad_locus (affineParameter m K) (graphValues Y k)
    den num hd (hdd.trans (by omega)) hn hg δ ψ (eq δ ▸ hδ) hδd hψd
  exact ⟨f, hf, hfd, q, (eq _) ▸ he⟩

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurveComponentField
section


/-!
# The rational parameter field on a prime component

For the quotient domain `A` of the deformation component, evaluate the
parameter polynomial at the image of `t`, then pass to `Frac(A)`. Dominance
makes this map injective and gives the embedding of `K(t)` into the same
fraction field. The towers below let the graph, point and valuation-ring maps
all act on this one field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Decision

/-- The scalar towers on the component and its fraction field, including the
identity of the deformation parameter in the component ring. -/
theorem component_scalar_towers (K : Type*) {A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] (a : A) (ha : Function.Injective (Polynomial.aeval (R := K) a)) :
    letI := (Polynomial.aeval (R := K) a).toRingHom.toAlgebra
    letI := (parameterFractionMap K a ha).toAlgebra
    IsScalarTower (Polynomial K) A (FractionRing A) ∧
      IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) (FractionRing A) ∧
      IsScalarTower K (FractionRing (Polynomial K)) (FractionRing A) ∧
      IsScalarTower K (Polynomial K) A ∧ a = algebraMap (Polynomial K) A Polynomial.X := by
  let := (Polynomial.aeval (R := K) a).toRingHom.toAlgebra
  let := (parameterFractionMap K a ha).toAlgebra
  have hA : IsScalarTower (Polynomial K) A (FractionRing A) := inferInstance
  have hT : IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) (FractionRing A) :=
    .of_algebraMap_eq fun p => (parameterFractionMap_polynomial K a ha p).symm
  have hKA : IsScalarTower K (Polynomial K) A := .of_algebraMap_eq fun z => (Polynomial.aeval_C a z).symm
  have : IsScalarTower K (Polynomial K) (FractionRing A) :=
    IsScalarTower.to₁₂₄ K (Polynomial K) A (FractionRing A)
  exact ⟨hA, hT, IsScalarTower.to₁₃₄ K (Polynomial K) _ _, hKA, (Polynomial.aeval_X a).symm⟩

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurveArithmeticDescent
section


/-!
# The arithmetic field of the branch

Section 10 takes the field generated by the parameter coordinates over the
finite advice field and the transcendental deformation parameter. A generically
nonsingular system over that advice field makes the smaller field finite
separable. Restricting the geometric valuation realizes the same coefficient
values there, with discrete value group and finite residue field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- The coordinates and their equations descend to their generated intermediate
field, keeping the full Jacobian determinant. -/
theorem root_on_generated_field {F Ω σ : Type*} [Field F] [Field Ω] [Algebra F Ω]
    [Fintype σ] [DecidableEq σ] (g : σ → MvPolynomial σ F) (x : σ → Ω)
    (hz : ∀ i, aeval x (g i) = 0)
    (hJ : (Matrix.of fun i j => aeval x (pderiv j (g i))).det ≠ 0) :
    let S := IntermediateField.adjoin F (Set.range x)
    ∃ xs : σ → S, S.val ∘ xs = x ∧ IntermediateField.adjoin F (Set.range xs) = ⊤ ∧
      (∀ i, aeval xs (g i) = 0) ∧
      (Matrix.of fun i j => aeval xs (pderiv j (g i))).det ≠ 0 := by
  let S := IntermediateField.adjoin F (Set.range x)
  let xs : σ → S := fun i => ⟨x i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  have ev (p : MvPolynomial σ F) : S.val (aeval xs p) = aeval x p := comp_aeval_apply _ _ _
  refine ⟨xs, rfl, ?_, fun i => S.val.injective ((ev (g i)).trans ((hz i).trans (map_zero S.val).symm)), ?_⟩
  · apply IntermediateField.map_injective S.val
    rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  · intro h
    apply hJ
    let J := Matrix.of fun i j => aeval xs (pderiv j (g i))
    have he : J.map S.val = Matrix.of fun i j => aeval x (pderiv j (g i)) := by
      ext i j
      exact ev _
    rw [← he]
    exact (S.val.map_det J).symm.trans ((congrArg S.val h).trans (map_zero S.val))

/-- The actual restricted arithmetic valuation in §10.1. The `E(t)`-coordinates
are generated by `x`; each polynomial table output over the advice field
retains its prescribed regular residue. -/
theorem restricted_branch_over_finite_field {E Ω σ ι : Type*} [Field E] [Finite E] [Field Ω]
    [Algebra (FractionRing (Polynomial E)) Ω] [Fintype σ] [DecidableEq σ]
    (g : σ → MvPolynomial σ (FractionRing (Polynomial E))) (x : σ → Ω)
    (hroot : ∀ i, aeval x (g i) = 0)
    (hjac : (Matrix.of fun i j => aeval x (pderiv j (g i))).det ≠ 0)
    (V : ValuationSubring Ω)
    (hreg : ∀ a : Polynomial E, algebraMap (FractionRing (Polynomial E)) Ω
      (algebraMap _ _ a) ∈ V)
    (h0 : algebraMap (FractionRing (Polynomial E)) Ω
      (algebraMap (Polynomial E) _ Polynomial.X) ∈ V.nonunits)
    (Y : ι → MvPolynomial σ (FractionRing (Polynomial E))) (c : ι → FractionRing (Polynomial E))
    (hc : ∀ i, aeval x (Y i) ∈ V ∧ aeval x (Y i) - algebraMap _ Ω (c i) ∈ V.nonunits) :
    let F := FractionRing (Polynomial E)
    let S := IntermediateField.adjoin F (Set.range x)
    let W := V.comap S.val.toRingHom
    ∃ xs : σ → S, S.val ∘ xs = x ∧ IntermediateField.adjoin F (Set.range xs) = ⊤ ∧
      FiniteDimensional F S ∧ Algebra.IsSeparable F S ∧ IsDiscreteValuationRing W ∧
      Finite (IsLocalRing.ResidueField W) ∧ ∀ i, aeval xs (Y i) ∈ W ∧
        aeval xs (Y i) - algebraMap F S (c i) ∈ W.nonunits := by
  let F := FractionRing (Polynomial E)
  let S := IntermediateField.adjoin F (Set.range x)
  let W := V.comap S.val.toRingHom
  let : Algebra (Polynomial E) S :=
    ((algebraMap F S).comp (algebraMap (Polynomial E) F)).toAlgebra
  have : IsScalarTower (Polynomial E) F S := .of_algebraMap_eq fun _ => rfl
  obtain ⟨xs, hxs, hgen, hrootS, hJS⟩ := root_on_generated_field g x hroot hjac
  obtain ⟨hfin, hsep⟩ := finite_separable_of_nonsingular_system g xs hgen hrootS hJS
  obtain ⟨hdvr, hκ⟩ := arithmetic_place_of_nonsingular_root g xs hgen hrootS hJS
    V S.val.toRingHom hreg h0
  refine ⟨xs, hxs, hgen, hfin, hsep, hdvr, hκ, fun i => ?_⟩
  have ev : S.val (aeval xs (Y i)) = aeval x (Y i) := by
    rw [comp_aeval_apply]
    exact congrArg (fun w => aeval w (Y i)) hxs
  constructor
  · exact ValuationSubring.mem_comap.mpr (ev ▸ (hc i).1)
  · apply (vanishes_at_comap V S.val.toRingHom _).mpr
    change S.val (aeval xs (Y i) - algebraMap F S (c i)) ∈ V.nonunits
    rw [map_sub, ev, AlgHom.commutes]
    exact (hc i).2

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchGraphFiber
section


/-!
# A finite cut of the graph fiber with short coefficients

The rational graph chart has a common denominator of degree one. Effective separation
therefore defines its fiber above the prescribed coefficients by equations of bounded
degree in the homogeneous parameter coordinates alone. Noetherianity lets us use a finite
subset of these equations without increasing their degree. Short coordinate pins in a
finite subfield then give a finite, nonempty fiber by the one-parameter Macaulay test.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate VPVNP.SliceGeometry

variable {h : ℕ} {ι K : Type*} [Field K] [IsAlgClosed K] [Fintype ι]

/-- An effective degree cutoff for all graph fiber equations. -/
def graphFiberDegree (h d : ℕ) : ℕ := max 3 (2 * perronSimplexBound (h + 2) (d + 3))

/-- The fiber in standard chart `k`, listing the homogeneous parameters in finite order. -/
def graphFiber (Y : ι → MvPolynomial (Fin h) K) (c : ι → K) (k : Option (Fin h)) :
    Set (Fin (h+1) → K) :=
  {z | Sum.elim (z ∘ (_root_.finSuccEquiv h).symm) c ∈ zeroLocus K (RingHom.ker (graphChartMap Y k))}

private theorem bounded_chart_equations (Y : ι → MvPolynomial (Fin h) K) (d : ℕ)
    (hY : ∀ i, (Y i).totalDegree ≤ d) (k : Option (Fin h))
    (hk : homogeneousParameters (Fin h) K k ≠ 0) (w : Option (Fin h) ⊕ ι → K)
    (hw : w ∉ zeroLocus K (RingHom.ker (graphChartMap Y k))) :
    ∃ p : MvPolynomial (Option (Fin h) ⊕ ι) K, p.totalDegree ≤ graphFiberDegree h d ∧
      graphChartMap Y k p = 0 ∧ eval w p = 1 := by
  let inc := algebraMap (MvPolynomial (Fin h) K) (ParameterField (Fin h) K)
  let u : Option (Fin h) → MvPolynomial (Fin h) K := fun i => i.elim 1 X
  have ui (j : Option (Fin h)) : inc (u j) = homogeneousParameters (Fin h) K j := by
    cases j <;> simp [u, homogeneousParameters, inc]
  let b := u k
  let a : Option (Fin h) ⊕ ι → MvPolynomial (Fin h) K := Sum.elim u (fun i => Y i * b)
  have hden : inc b ≠ 0 := (ui k) ▸ hk
  have hb : b ≠ 0 := fun e => hden (by rw [e, map_zero])
  have hud (j : Option (Fin h)) : (u j).totalDegree ≤ 1 := by cases j <;> simp [u]
  have had (j) : (a j).totalDegree ≤ d+1 := by
    cases j with
    | inl j => exact (hud j).trans (by omega)
    | inr i => exact (totalDegree_mul ..).trans (Nat.add_le_add (hY i) (hud k))
  have eq (p : MvPolynomial (Option (Fin h) ⊕ ι) K) :
      aeval (fun j => inc (a j) / inc b) p = graphChartMap Y k p := by
    rw [← graphChartAlgHom_toRingHom]
    change aeval _ p = aeval _ p
    congr 2
    funext j
    cases j with
    | inl j => exact congrArg₂ (· / ·) (ui j) (ui k)
    | inr i =>
      change inc (Y i * b) / inc b = inc (eval₂Hom C Y (X i))
      rw [map_mul, mul_div_cancel_right₀ _ hden, eval₂Hom_X']
  rw [mem_zeroLocus_iff] at hw
  push Not at hw
  obtain ⟨q, hq, hqw⟩ := hw
  obtain ⟨p, hp, hz, he⟩ := bounded_rational_separator b a w hb ((hud k).trans (by omega)) had q
    (by rw [eq]; exact hq) (by simpa using hqw)
  exact ⟨p, hp.trans (le_max_right ..), (eq p) ▸ hz, he⟩

/-- The geometric fiber has bounded-degree defining equations in the chart coordinates
only. The number of outputs affects neither the degree cutoff nor the number of
variables in the returned polynomials. -/
theorem graphFiber_equations (Y : ι → MvPolynomial (Fin h) K) (c : ι → K) (d : ℕ)
    (hY : ∀ i, (Y i).totalDegree ≤ d) (k : Option (Fin h))
    (hk : homogeneousParameters (Fin h) K k ≠ 0) :
    ∃ S : Finset (MvPolynomial (Fin (h+1)) K),
      (∀ q ∈ S, q.totalDegree ≤ graphFiberDegree h d) ∧
      graphFiber Y c k = {z | ∀ q ∈ S, eval z q = 0} := by
  classical
  let g : Option (Fin h) ⊕ ι → MvPolynomial (Fin (h+1)) K :=
    Sum.elim (fun j => X ((_root_.finSuccEquiv h).symm j)) (fun i => C (c i))
  let P := {p : MvPolynomial (Option (Fin h) ⊕ ι) K |
    p.totalDegree ≤ graphFiberDegree h d ∧ graphChartMap Y k p = 0}
  let U := aeval g '' P
  have evalg (z : Fin (h+1) → K) (p : MvPolynomial (Option (Fin h) ⊕ ι) K) :
      eval z (aeval g p) = eval (Sum.elim (z ∘ (_root_.finSuccEquiv h).symm) c) p := by
    rw [map_aeval]
    have idc : (eval z).comp (algebraMap K (MvPolynomial (Fin (h+1)) K)) = RingHom.id K := by
      ext x; simp
    rw [idc]
    change eval₂Hom (RingHom.id K) _ p = eval₂Hom (RingHom.id K) _ p
    congr 2
    funext j; cases j <;> simp [g]
  have hu : graphFiber Y c k = zeroLocus K (Ideal.span U) := by
    ext z
    rw [zeroLocus_span]
    change (_ ∈ zeroLocus K _) ↔ ∀ q ∈ U, aeval z q = 0
    constructor
    · intro hz q hq
      obtain ⟨p, hp, rfl⟩ := hq
      simpa only [aeval_eq_eval, evalg] using hz p hp.2
    · intro hall
      by_contra hz
      obtain ⟨p, hp, he, h1⟩ := bounded_chart_equations Y d hY k hk _ hz
      have := hall (aeval g p) ⟨p, ⟨hp, he⟩, rfl⟩
      rw [aeval_eq_eval, evalg, h1] at this
      exact one_ne_zero this
  obtain ⟨S, hsub, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset U).mp
    (IsNoetherian.noetherian (Ideal.span U))
  refine ⟨S, fun q hq => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hsub hq
    exact (totalDegree_affine_substitution p g (fun i => by cases i <;> simp [g])).trans hp.1
  · rw [hu, show Ideal.span U = Ideal.span (↑S : Set _) from hs, zeroLocus_span]
    simp [aeval_eq_eval]

/-- A genuine image-closure point has a finite nonempty chart fiber after coordinate
pinning. All added hyperplane constants belong to a finite extension of the displayed
size, even when the output vector has exponentially many coordinates. -/
theorem exists_short_pinned_graphFiber (E₀ : Type*) [Field E₀] [Fintype E₀] [Algebra E₀ K]
    (Y : ι → MvPolynomial (Fin h) K) (c : ι → K) (d : ℕ) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (hc : c ∈ imageClosure (Set.range (fun a : Fin h → K => fun i => eval a (Y i)))) :
    ∃ (k : Option (Fin h)) (E : IntermediateField E₀ K),
      homogeneousParameters (Fin h) K k ≠ 0 ∧ Finite E ∧
      Nat.card E ≤ Fintype.card E₀ * max (fiberPinBound (h+1) (graphFiberDegree h d)) 1 ∧
      ∃ (s : Finset (Fin (h+1))) (a : Fin (h+1) → E),
        let V := pinnedPoints (graphFiber Y c k) s a
        V.Nonempty ∧ V.Finite ∧ V.ncard ≤ fiberPinBound (h+1) (graphFiberDegree h d) ^ (h+1) := by
  classical
  obtain ⟨k, z, hk, _, hz⟩ := exists_graphChart_point Y c hc
  obtain ⟨S, hS, he⟩ := graphFiber_equations Y c d hY k hk
  have hmem : z ∘ (_root_.finSuccEquiv h) ∈ graphFiber Y c k := by
    change Sum.elim ((z ∘ (_root_.finSuccEquiv h)) ∘ (_root_.finSuccEquiv h).symm) c ∈ zeroLocus K (RingHom.ker (graphChartMap Y k))
    simpa [Function.comp_assoc] using hz
  have hv : graphFiber Y c k = {x | ∀ q : S, eval x q.val = 0} := by simp [he]
  rw [hv] at hmem
  obtain ⟨E, hf, hbound, hcut⟩ := exists_small_fiber_pins E₀ K (d := graphFiberDegree h d)
    (le_max_left ..) (fun q : S => q.val) (fun q => hS _ q.property) ⟨_, hmem⟩
  exact ⟨k, E, hk, hf, hbound, hv ▸ hcut⟩

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurveGraphPlace
section


/-!
# The residue point on the sliced graph

A point of the graph fiber defines a character on the chart's coordinate
ring, even at a parameter at infinity. It gives a point over zero on every
component through it. A generic finite-parameter solution of a nonsingular
square system on this component then realizes the simultaneous residues of
the prescribed outputs in one discrete valuation ring.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {σ ι K : Type*} [Field K]
variable (Y : ι → MvPolynomial σ K) (k : Option σ)

/-- A point of the graph zero locus gives a character of the actual chart algebra. -/
theorem graph_point_character (z : Option σ → K) (c : ι → K)
    (h : Sum.elim z c ∈ zeroLocus K (RingHom.ker (graphChartMap Y k))) :
    ∃ point : ChartRing Y k →ₐ[K] K,
      (∀ j, point (chartRatio Y k j) = z j) ∧ (∀ i, point (chartOutput Y k i) = c i) := by
  let f := graphChartAlgHom Y k
  let e := Ideal.quotientKerEquivRange f
  let a := aeval (R := K) (Sum.elim z c)
  have vanishes : ∀ p ∈ RingHom.ker f, a p = 0 := by
    intro p hp
    apply h p
    rwa [← graphChartAlgHom_toRingHom]
  let v := (Ideal.Quotient.liftₐ (RingHom.ker f) a vanishes).comp e.symm.toAlgHom
  have ev (p : MvPolynomial (Option σ ⊕ ι) K) : v (f.rangeRestrict p) = a p := by
    have eq : e (Ideal.Quotient.mk _ p) = f.rangeRestrict p := rfl
    rw [← eq]
    change (Ideal.Quotient.liftₐ _ a vanishes) (e.symm (e _)) = _
    rw [AlgEquiv.symm_apply_apply]
    rfl
  exact ⟨v, fun j => (ev (X (.inl j))).trans (aeval_X _ _),
    fun i => (ev (X (.inr i))).trans (aeval_X _ _)⟩

/-- A component through the retained special-fiber point has the induced
character, with its parameter specializing to zero. -/
theorem special_point_on_component {S : Type*} [CommRing S] [Algebra K S]
    (v : S →ₐ[K] K) (P : Ideal (Polynomial S))
    (hP : P ≤ RingHom.ker (Polynomial.aevalTower v 0)) :
    ∃ point : ComponentRing (A := Polynomial S) P →ₐ[K] K,
      point (Ideal.Quotient.mk P Polynomial.X) = 0 ∧
        ∀ r : S, point (Ideal.Quotient.mk P (Polynomial.C r)) = v r := by
  let p := Polynomial.aevalTower v 0
  refine ⟨Ideal.Quotient.liftₐ P p (fun _ h => hP h), ?_, fun r => ?_⟩
  · exact Polynomial.aevalTower_X v 0
  · exact Polynomial.aevalTower_C v 0 r

/-- The generic parameters of a component of the deformed graph realize the
boundary values of the original output table. This conclusion allows arbitrary
poles in the individual parameters. -/
theorem chart_place_realizes_outputs {A L : Type*} [CommRing A]
    [Field L] [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
    [IsFractionRing A L] [Algebra (Polynomial K) A] [Algebra (Polynomial K) L]
    [IsScalarTower (Polynomial K) A L] [Algebra (FractionRing (Polynomial K)) L]
    [IsScalarTower K (FractionRing (Polynomial K)) L]
    [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
    [Fintype σ] [DecidableEq σ] (hk : homogeneousParameters σ K k ≠ 0)
    (π : Polynomial (ChartRing Y k) →ₐ[K] A) (hπ : Function.Surjective π)
    (ht : π Polynomial.X = algebraMap (Polynomial K) A Polynomial.X)
    (φ : ChartRing Y k →ₐ[K] L) (hφ : ∀ r, φ r = algebraMap A L (π (Polynomial.C r)))
    (hd : φ (chartRatio Y k none) ≠ 0) (point : A →ₐ[K] K) (c : ι → K)
    (h0 : point (π Polynomial.X) = 0)
    (houtput : ∀ i, point (π (Polynomial.C (chartOutput Y k i))) = c i)
    (g : σ → MvPolynomial σ (FractionRing (Polynomial K)))
    (hroot : ∀ i, aeval (chartParameters Y k φ) (g i) = 0)
    (hjac : (Matrix.of fun i j => aeval (chartParameters Y k φ) (pderiv j (g i))).det ≠ 0) :
    ∃ (V : ValuationSubring L), IsDiscreteValuationRing V ∧
      (∀ p : Polynomial K, algebraMap (Polynomial K) L p ∈ V) ∧
      algebraMap (Polynomial K) L Polynomial.X ∈ V.nonunits ∧
      ∀ i, aeval (chartParameters Y k φ) (Y i) ∈ V ∧
        aeval (chartParameters Y k φ) (Y i) - algebraMap K L (c i) ∈ V.nonunits := by
  have hgen := chart_generates_component Y k hk π hπ φ hφ hd
    (E := FractionRing (Polynomial K))
    ⟨algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X, by
      rw [ht, ← IsScalarTower.algebraMap_apply (Polynomial K) A L,
        ← IsScalarTower.algebraMap_apply (Polynomial K) (FractionRing (Polynomial K)) L]⟩
  obtain ⟨V, reg, hdis, hz, hres⟩ := place_at_special_point point (ht ▸ h0)
    g _ hgen hroot hjac
  have hregular (p : Polynomial K) : algebraMap (Polynomial K) L p ∈ V := by
    rw [IsScalarTower.algebraMap_apply (Polynomial K) A L]
    exact reg _
  refine ⟨V, hdis, hregular, hz, fun i => ?_⟩
  let a := π (Polynomial.C (chartOutput Y k i))
  have ey : aeval (chartParameters Y k φ) (Y i) = algebraMap A L a :=
    (chartOutput_specializes Y k φ hd i).symm.trans (hφ _)
  rw [ey]
  refine ⟨reg a, ?_⟩
  rw [← houtput i, IsScalarTower.algebraMap_apply K A L]
  have e := hres a
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff] at e
  exact V.coe_mem_nonunits_iff.mpr e

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchChartIndependent
section


/-! # The independent variables of a projective graph chart

The parameter ratios on the chart indexed by `k` contain one redundant coordinate,
equal to one. Replace the `k`th affine coordinate by the zeroth ratio, giving exactly
`h` independent coordinates. Their generic substitution preserves every nonzero
polynomial, which lets the Jacobian equation be used on the actual graph.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {m : ℕ} {K I : Type*} [Field K]

/-- Order the nonconstant coordinates on the chart where homogeneous coordinate `k` is one. -/
def chartIndex (k : Option (Fin m)) (j : Fin m) : Option (Fin m) :=
  if k = some j then none else some j

/-- Evaluation of any rational relation at a point off its common denominator. -/
theorem specialize_rational_relation (den : MvPolynomial (Fin m) K)
    (num : I → MvPolynomial (Fin m) K) (hd : den ≠ 0) (p : MvPolynomial I K)
    (hp : aeval (fun i => algebraMap _ (ParameterField (Fin m) K) (num i) /
      algebraMap _ _ den) p = 0) (z : Fin m → K) (hz : eval z den ≠ 0) :
    eval (fun i => eval z (num i) / eval z den) p = 0 := by
  let inc := algebraMap (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  let n := p.totalDegree
  let F := clearedSubstitution den num n p
  have hinc := IsFractionRing.injective (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have hden : inc den ≠ 0 := (map_ne_zero_iff inc hinc).mpr hd
  have hF : F = 0 := by
    apply hinc
    change inc F = inc 0
    rw [map_zero, ← eval_affineParameter]
    rw [eval_clearedSubstitution (affineParameter m K) (fun i => inc (num i) / inc den) den num
      (fun i => by rw [eval_affineParameter, eval_affineParameter]; exact div_mul_cancel₀ _ hden) p le_rfl,
      hp, zero_mul]
  have he := eval_clearedSubstitution z (fun i => eval z (num i) / eval z den) den num
    (fun i => div_mul_cancel₀ _ hz) p le_rfl
  change eval z F = eval _ p * (eval z den)^n at he
  rw [hF, map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ hz)

/-- The affine chart coordinates preserve formal polynomial nonvanishing under
the generic parameter substitution. -/
theorem generic_chart_nonzero [Infinite K] (k : Option (Fin m))
    (p : MvPolynomial (Fin m) K) (hp : p ≠ 0) :
    aeval (fun j => homogeneousParameters (Fin m) K (chartIndex k j) /
      homogeneousParameters (Fin m) K k) p ≠ 0 := by
  cases k with
  | none =>
    simp only [chartIndex, reduceCtorEq, ite_false, homogeneousParameters, Option.elim_some,
      Option.elim_none, div_one]
    change aeval (affineParameter m K) p ≠ 0
    rw [eval_affineParameter]
    exact (map_ne_zero_iff (algebraMap _ (ParameterField (Fin m) K)) (IsFractionRing.injective _ _)).mpr hp
  | some k =>
    have hpoint : ∃ z : Fin m → K, eval z (p * X k) ≠ 0 := by
      by_contra! h
      exact mul_ne_zero hp (X_ne_zero k) (MvPolynomial.funext fun z => by simpa using h z)
    obtain ⟨z, hz⟩ := hpoint
    rw [map_mul, eval_X, mul_ne_zero_iff] at hz
    let num (j : Fin m) : MvPolynomial (Fin m) K := if k = j then 1 else X j
    let inc := algebraMap (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
    have hnum (j) : inc (num j) = homogeneousParameters (Fin m) K (chartIndex (some k) j) := by
      by_cases hj : k = j <;> simp [inc, num, chartIndex, homogeneousParameters, hj]
    intro he
    have he' : aeval (fun j => inc (num j) / inc (X k)) p = 0 := by
      simp_rw [hnum]
      exact he
    have hden : eval (chart k z) (X k) ≠ 0 := by simp [chart, hz.2]
    have h := specialize_rational_relation (X k) num (X_ne_zero k) p he' (chart k z) hden
    have eq (j) : eval (chart k z) (num j) / eval (chart k z) (X k) = chart k (chart k z) j := by
      by_cases hj : k = j
      · subst j
        simp [num, chart]
      · simp [num, chart, hj, Ne.symm hj]
    simp_rw [eq] at h
    rw [chart_involutive k z hz.2] at h
    exact hz.1 h

/-- A nonzero exceptional polynomial in the independent chart coordinates is
nonzero in the coordinate algebra of the whole projective graph. -/
theorem graphChart_rename_ne_zero [Infinite K] (Y : I → MvPolynomial (Fin m) K)
    (k : Option (Fin m)) (p : MvPolynomial (Fin m) K) (hp : p ≠ 0) :
    graphChartMap Y k (rename (Sum.inl ∘ chartIndex k) p) ≠ 0 := by
  rw [← graphChartAlgHom_toRingHom]
  change aeval (graphValues Y k) (rename (Sum.inl ∘ chartIndex k) p) ≠ 0
  rw [aeval_rename]
  exact generic_chart_nonzero k p hp

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchWeightedGraph
section


/-!
# Weighted graph equations and their base locus

On the graph chart the slice polynomial has one coefficient for each output residual
and each short coordinate pin. Its zero polynomial therefore cuts out exactly the
retained finite fiber. This remains true in positive characteristic, because the
digit exponents are distinct.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I J K : Type*} [Field K] [Fintype J]

/-- A polynomial in the slice scalar with graph equations as its coefficients. -/
noncomputable def weightedGraph (e : J → ℕ) (f : J → MvPolynomial I K) :
    Polynomial (MvPolynomial I K) := ∑ j, Polynomial.monomial (e j) (f j)

/-- Evaluating the graph point gives the weighted sum of all equations at that point. -/
theorem eval_weightedGraph (e : J → ℕ) (f : J → MvPolynomial I K) (v : I → K) (a : K) :
    ((weightedGraph e f).map (eval v)).eval a = ∑ j, eval v (f j) * a^(e j) := by
  simp [weightedGraph, Polynomial.map_sum, Polynomial.eval_finsetSum]

/-- Each original equation is recovered from its designated coefficient. -/
theorem weightedGraph_coeff (e : J → ℕ) (he : Function.Injective e) (f : J → MvPolynomial I K)
    (j : J) : (weightedGraph e f).coeff (e j) = f j := by
  classical
  simp [weightedGraph, Finsupp.single_apply, he.eq_iff]

/-- The weighted polynomial is zero precisely on the common zero locus of the residuals. -/
theorem map_weightedGraph_eq_zero_iff (e : J → ℕ) (he : Function.Injective e)
    (f : J → MvPolynomial I K) (v : I → K) :
    (weightedGraph e f).map (eval v) = 0 ↔ ∀ j, eval v (f j) = 0 := by
  constructor
  · intro hz j
    have h := congrArg (fun p : Polynomial K => p.coeff (e j)) hz
    simpa only [Polynomial.coeff_map, weightedGraph_coeff e he, Polynomial.coeff_zero] using h
  · intro h
    simp [weightedGraph, Polynomial.map_sum, h]

/-- Uniform degree bounds for the univariate weighting and each of its graph coefficients. -/
theorem weightedGraph_bounds (e : J → ℕ) (he : Function.Injective e) (B : ℕ) (hB : ∀ j, e j ≤ B)
    (f : J → MvPolynomial I K) (hf : ∀ j, (f j).totalDegree ≤ 1) :
    (weightedGraph e f).natDegree ≤ B ∧ ∀ i, ((weightedGraph e f).coeff i).totalDegree ≤ 1 := by
  classical
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ =>
    (Polynomial.natDegree_monomial_le _).trans (hB j)), fun i => ?_⟩
  by_cases h : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    rw [weightedGraph_coeff e he]
    exact hf _
  · have hn (j) : e j ≠ i := fun h' => h ⟨j,h'⟩
    simp [weightedGraph, Polynomial.coeff_monomial, hn]

variable {ι : Type*} {h : ℕ} [Fintype ι]

/-- The graph equations enforce both the output coefficients and the selected coordinate pins. -/
noncomputable def fiberResiduals (c : ι → K) (s : Finset (Fin (h+1))) (a : Fin (h+1) → K) :
    ι ⊕ s → MvPolynomial (Option (Fin h) ⊕ ι) K :=
  Sum.elim (fun j => X (.inr j) - C (c j))
    (fun i => X (.inl ((_root_.finSuccEquiv h) i.val)) - C (a i.val))

omit [Fintype ι] in
/-- The full graph base locus of these residuals is a finite set whenever the pinned
fiber in the parameter chart is finite. -/
theorem finite_residual_base {E : Type*} [Field E] [Algebra E K]
    (Y : ι → MvPolynomial (Fin h) K) (c : ι → K) (k : Option (Fin h))
    (s : Finset (Fin (h+1))) (a : Fin (h+1) → E)
    (hpin : (VPVNP.SliceGeometry.pinnedPoints (graphFiber Y c k) s a).Finite) :
    {w ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) |
      ∀ j, eval w (fiberResiduals c s (algebraMap E K ∘ a) j) = 0}.Finite := by
  let expand (z : Fin (h+1) → K) := Sum.elim (z ∘ (_root_.finSuccEquiv h).symm) c
  apply (hpin.image expand).subset
  intro w hw
  let z := fun i : Fin (h+1) => w (.inl ((_root_.finSuccEquiv h) i))
  have he : expand z = w := by
    funext j
    cases j with
    | inl i => simp [expand, z]
    | inr i =>
      change c i = w (.inr i)
      exact (sub_eq_zero.mp (by simpa [fiberResiduals] using hw.2 (.inl i))).symm
  refine ⟨z, ⟨?_, ?_⟩, he⟩
  · change expand z ∈ zeroLocus K (RingHom.ker (graphChartMap Y k))
    rw [he]; exact hw.1
  · intro i hi
    exact sub_eq_zero.mp (by simpa [z, fiberResiduals] using hw.2 (.inr ⟨i,hi⟩))

omit [Fintype ι] in
/-- All fiber residuals are affine-linear, so no output degree is incurred in the
incidence algebra before composing with the parametrization. -/
theorem fiberResiduals_degree (c : ι → K) (s : Finset (Fin (h+1))) (a : Fin (h+1) → K)
    (j : ι ⊕ s) : (fiberResiduals c s a j).totalDegree ≤ 1 := by
  cases j with
  | inl j => exact (totalDegree_sub_C_le ..).trans (totalDegree_X _).le
  | inr i => exact (totalDegree_sub_C_le ..).trans (totalDegree_X _).le

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurveIsolated
section


/-!
# Isolation of a retained point of the weighted special fiber

A finite common zero locus of the chart equations and the special-fiber
cuts implies that every prime of the corresponding fiber is a closed
point. This remains true for any polynomial deformation with the same
constant terms.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- For a deformation of finitely many cuts in an affine presentation, a
character at a retained point is minimal over the special-fiber ideal. -/
theorem isolated_point_of_finite_fiber {K R σ ι : Type*}
    [Field K] [IsAlgClosed K] [Finite σ] [CommRing R] [Algebra K R]
    (ρ : MvPolynomial σ K →+* R) (surj : Function.Surjective ρ)
    (D : ι → MvPolynomial σ K) (δ : ι → Polynomial R)
    (constant : ∀ i, (δ i).eval 0 = ρ (D i))
    (finite : {x ∈ zeroLocus K (RingHom.ker ρ) | ∀ i, eval x (D i) = 0}.Finite)
    (χ : R →ₐ[K] K) (retained : ∀ i, χ (ρ (D i)) = 0) :
    RingHom.ker (Polynomial.aevalTower χ 0) ∈
      (Ideal.span (Set.range δ) ⊔ Ideal.span {Polynomial.X}).minimalPrimes := by
  let m := RingHom.ker (Polynomial.aevalTower χ 0)
  let e := Polynomial.evalRingHom (0 : R)
  have esurj : Function.Surjective e := fun r => ⟨Polynomial.C r, Polynomial.eval_C⟩
  have hcomp : (Polynomial.aevalTower χ 0).toRingHom = χ.toRingHom.comp e := by
    apply Polynomial.ringHom_ext
    · intro r
      change (Polynomial.aevalTower χ 0) (Polynomial.C r) = χ ((Polynomial.C r).eval 0)
      rw [Polynomial.aevalTower_C, Polynomial.eval_C]
    · change (Polynomial.aevalTower χ 0) Polynomial.X = χ (Polynomial.X.eval 0)
      rw [Polynomial.aevalTower_X, Polynomial.eval_X, map_zero]
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective (Polynomial.aevalTower χ 0)
    fun r => ⟨algebraMap K _ r, (Polynomial.aevalTower χ 0).commutes r⟩
  refine ⟨⟨hm.isPrime, sup_le (Ideal.span_le.mpr (Set.range_subset_iff.mpr ?_))
    ((Ideal.span_le.mpr ∘ Set.singleton_subset_iff.mpr) (Polynomial.aevalTower_X χ 0))⟩, ?_⟩
  · intro i
    change (Polynomial.aevalTower χ 0).toRingHom (δ i) = 0
    rw [hcomp]
    change χ ((δ i).eval 0) = 0
    rw [constant, retained]
  · intro Q hQ hQm
    let :=  hQ.1
    have kerle : RingHom.ker e ≤ Q := by
      simpa [e, Polynomial.ker_evalRingHom] using (le_sup_right.trans hQ.2)
    let J := Q.map e
    have : J.IsPrime := Ideal.map_isPrime_of_surjective esurj kerle
    have hd (i : ι) : D i ∈ J.comap ρ := by
      have inc : Ideal.span (Set.range δ) ≤ Q := le_sup_left.trans hQ.2
      have mem : δ i ∈ Q := inc (Ideal.subset_span (Set.mem_range_self i))
      change ρ (D i) ∈ Q.map e
      rw [← constant]
      exact Ideal.mem_map_of_mem e mem
    have : (J.comap ρ).IsMaximal := prime_isMaximal_of_finite_locus (J.comap ρ)
      (finite.subset (fun x hx => ⟨fun p hp => hx p
        (show ρ p ∈ J from (RingHom.mem_ker.mp hp) ▸ J.zero_mem),
        fun i => hx (D i) (hd i)⟩))
    have hJ : ((J.comap ρ).map ρ).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le surj
      (fun _ hx => show _ ∈ J from (RingHom.mem_ker.mp hx) ▸ J.zero_mem)
    have : J.IsMaximal := by simpa only [Ideal.map_comap_of_surjective ρ surj] using hJ
    have hQmax := Ideal.comap_isMaximal_of_surjective e esurj (K := J)
    rw [show J.comap e = Q from (Ideal.comap_map_of_surjective e esurj Q).trans
      (sup_eq_left.mpr kerle)] at hQmax
    exact (hQmax.eq_of_le hm.ne_top hQm).ge

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchAffineJacobian
section


/-! # The Jacobian in the original affine parameters

The cleared deformation equations are expressed in the original affine coordinates.
At a root their Jacobian differs by a nonzero row factor from the quotient-rule matrix
of the displacement map. Its leading term in the deformation parameter is the chart
change. At a single coordinate point this chart change is diagonal with entries `±1`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

variable {K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra T L] {m : ℕ}

/-- Original-affine-coordinate denominator for chart `k`. -/
noncomputable def affineChartDen (k : Option (Fin m)) : MvPolynomial (Fin m) K := k.elim 1 X

/-- Original-affine-coordinate numerator of the `j`th independent chart variable. -/
noncomputable def affineChartNum (k : Option (Fin m)) (j : Fin m) : MvPolynomial (Fin m) K :=
  (chartIndex k j).elim 1 X

/-- The chart numerator and denominator degrees in the affine parameters. -/
theorem affineChart_degrees (k : Option (Fin m)) :
    (affineChartDen (K := K) k).totalDegree ≤ 1 ∧
      ∀ j, (affineChartNum (K := K) k j).totalDegree ≤ 1 := by
  constructor
  · cases k <;> simp [affineChartDen]
  · intro j
    rcases h : chartIndex k j with _ | i <;> simp [affineChartNum, h]

omit [Algebra K T] in
private theorem generic_two_matrix (inc : K →+* T) (lift : Polynomial K →+* T)
    (hi : Function.Injective lift) (hc : ∀ k, lift (Polynomial.C k) = inc k)
    (A B : Matrix (Fin m) (Fin m) K) (hB : B.det ≠ 0) :
    (inc.mapMatrix A + (lift Polynomial.X) • inc.mapMatrix B).det ≠ 0 := by
  let t := lift Polynomial.X
  have hfactor : inc.mapMatrix A + t • inc.mapMatrix B =
      (Matrix.scalar (Fin m) t + inc.mapMatrix (A*B⁻¹)) * inc.mapMatrix B := by
    rw [add_mul, ← map_mul, B.nonsing_inv_mul_cancel_right _ (isUnit_iff_ne_zero.mpr hB), add_comm]
    congr 1
    rw [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]
  rw [hfactor, Matrix.det_mul, ← RingHom.map_det]
  exact mul_ne_zero (determinant_generic_scalar inc lift hi hc _) ((map_ne_zero_iff inc inc.injective).mpr hB)

private theorem chart_jacobian_at_axis (k : Option (Fin m)) :
    let z : Fin m → K := fun i => if k = some i then 1 else 0
    (eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) (affineChartNum k)) =
      Matrix.diagonal (fun i => if k = some i then (-1 : K) else 1) := by
  intro z
  ext i j
  cases k with
  | none =>
    by_cases h : i = j <;> simp [jacobianNumerator, affineChartDen, affineChartNum, chartIndex,
      Matrix.scalar, Matrix.diagonal, Pi.single_apply, h]
  | some k =>
    by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hij : i = j <;>
      simp_all [jacobianNumerator, affineChartDen, affineChartNum, chartIndex,
        Matrix.scalar, Matrix.diagonal, Pi.single_apply, z, eq_comm]

/-- Determinant numerator for `Aᵢ(x) / den(x) + t zᵢ(x)`, written in the original
affine variables. -/
noncomputable def affineDisplacementJacobian (k : Option (Fin m)) (t : T)
    (A : Fin m → MvPolynomial (Fin m) T) : MvPolynomial (Fin m) T :=
  (jacobianNumerator 0 (affineChartDen k) (fun i => A i + C t * affineChartNum k i)).det

private theorem affine_displacement_pencil (k : Option (Fin m)) (t : T) (z : Fin m → K)
    (A : Fin m → MvPolynomial (Fin m) K) :
    let inc := algebraMap K T
    (eval (inc ∘ z)).mapMatrix (jacobianNumerator 0 (affineChartDen k)
      (fun i => map inc (A i) + C t * affineChartNum k i)) =
      inc.mapMatrix ((eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) A)) +
      t • inc.mapMatrix ((eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) (affineChartNum k))) := by
  intro inc
  have hd : map inc (affineChartDen (K := K) k) = affineChartDen (K := T) k := by
    cases k <;> simp [affineChartDen]
  have hn (i) : map inc (affineChartNum (K := K) k i) = affineChartNum (K := T) k i := by
    cases he : chartIndex k i <;> simp [affineChartNum, he]
  ext i j
  simp only [jacobianNumerator, map_zero, zero_mul, Matrix.scalar, zero_add,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, map_sub, map_mul, map_add, pderiv_C_mul, eval_C]
  rw [← hd, ← hn, pderiv_map, pderiv_map, pderiv_map]
  simp only [← map_eval]
  ring

/-- The actual affine-coordinate displacement determinant is a nonzero polynomial over
the rational deformation field, in every characteristic. -/
theorem affineDisplacementJacobian_generic [Algebra (Polynomial K) T] [IsScalarTower K (Polynomial K) T]
    [IsFractionRing (Polynomial K) T] (k : Option (Fin m)) (A : Fin m → MvPolynomial (Fin m) K) :
    affineDisplacementJacobian k (algebraMap (Polynomial K) T Polynomial.X)
      (fun i => map (algebraMap K T) (A i)) ≠ 0 := by
  let z : Fin m → K := fun i => if k = some i then 1 else 0
  let inc := algebraMap K T
  let lift := algebraMap (Polynomial K) T
  have hB : ((eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) (affineChartNum k))).det ≠ 0 := by
    rw [chart_jacobian_at_axis (K := K) k, Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    split <;> simp
  have hn := generic_two_matrix inc lift (IsFractionRing.injective _ _)
    (fun a => (IsScalarTower.algebraMap_apply K (Polynomial K) T a).symm)
    ((eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) A)) _ hB
  intro hz
  have h := congrArg (eval (inc ∘ z)) hz
  change eval (inc ∘ z) (jacobianNumerator 0 (affineChartDen k)
    (fun i => map inc (A i) + C (lift Polynomial.X) * affineChartNum k i)).det = _ at h
  rw [RingHom.map_det, affine_displacement_pencil, map_zero] at h
  exact hn h

/-- A degree bound on the affine displacement determinant, independent of the target. -/
theorem affineDisplacementJacobian_degree (k : Option (Fin m)) (t : T)
    (A : Fin m → MvPolynomial (Fin m) T) {d : ℕ} (hd : 1 ≤ d) (hA : ∀ i, (A i).totalDegree ≤ d) :
    (affineDisplacementJacobian k t A).totalDegree ≤ m*(2*d) := by
  obtain ⟨hb, hn⟩ := affineChart_degrees (K := T) k
  have h (i) : (A i + C t * affineChartNum k i).totalDegree ≤ d := by
    apply (totalDegree_add ..).trans (max_le (hA i) _)
    exact (totalDegree_mul ..).trans (by simpa using (hn i).trans hd)
  simpa [affineDisplacementJacobian] using jacobianNumerator_det_degree 0 _ _ (hb.trans hd) h

/-- The original affine row after clearing the common chart denominator. -/
noncomputable def affineRow (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T)
    (v : Fin m → T) (i : Fin m) : MvPolynomial (Fin m) T :=
  A i + C t * affineChartNum k i - C (t*v i) * affineChartDen k

/-- Nonvanishing of the target-independent numerator at a root gives a nonsingular
Jacobian for the actual cleared affine equations. -/
theorem nonsingular_affineRow (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T)
    (v : Fin m → T) (x : Fin m → L) (hroot : ∀ i, aeval x (affineRow k t A v i) = 0)
    (hn : aeval x (affineDisplacementJacobian k t A) ≠ 0) :
    (Matrix.of fun i j => aeval x (pderiv j (affineRow k t A v i))).det ≠ 0 := by
  let P := fun i => A i + C t * affineChartNum k i
  let den := affineChartDen (K := T) k
  have hr (i) : aeval x (P i) = algebraMap T L (t*v i) * aeval x den := by
    have h := hroot i
    change aeval x (P i - C _ * den) = 0 at h
    simpa only [map_sub, map_mul, aeval_C, sub_eq_zero] using h
  have he : (aeval x).mapMatrix (jacobianNumerator 0 den P) =
      (aeval x den) • (Matrix.of fun i j => aeval x (pderiv j (affineRow k t A v i))) := by
    ext i j
    change _ = _ * aeval x (pderiv j (P i - C (t*v i) * den))
    rw [(pderiv j).map_sub, pderiv_C_mul]
    simp only [jacobianNumerator, map_zero, zero_mul, Matrix.scalar, zero_add, AlgHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply, map_sub, map_mul, aeval_C, hr]
    ring
  change aeval x (jacobianNumerator 0 den P).det ≠ 0 at hn
  rw [(aeval x).map_det, he, Matrix.det_smul] at hn
  exact (mul_ne_zero_iff.mp hn).2

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchRelationsBaseChange
section


/-! # Base change of graph relations

The deformation component initially gives a point satisfying the graph equations
over the constant field. Effective avoidance is performed over the field of rational
functions in the deformation parameter. The two tests agree on that component:
expand an extension-field equation in an independent finite set of coefficient
scalars and test each coefficient polynomial on the rationally parametrized graph.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {K T L I : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra T L]
  [Algebra K L] [IsScalarTower K T L] {m : ℕ}

set_option maxHeartbeats 800000 in
/-- A polynomial over an extension is a finite combination of polynomials over its base
with linearly independent coefficient multipliers. -/
theorem decompose_extension_polynomial (p : MvPolynomial I T) :
    ∃ (n : ℕ) (b : Fin n → T) (P : Fin n → MvPolynomial I K),
      LinearIndependent K b ∧ p = ∑ i, C (b i) * map (algebraMap K T) (P i) := by
  classical
  let c (a : p.support) := p.coeff a.val
  let S := Submodule.span K (Set.range c)
  have : Module.Finite K S := Module.Finite.span_of_finite K (Set.finite_range c)
  let B := Module.finBasis K S
  let v (a : p.support) : S := ⟨c a, Submodule.subset_span ⟨a, rfl⟩⟩
  let r (a : p.support) (i : Fin (Module.finrank K S)) := B.repr (v a) i
  let b (i : Fin (Module.finrank K S)) := S.subtype (B i)
  let P (i : Fin (Module.finrank K S)) := ∑ a : p.support, monomial a.val (r a i)
  have hb : LinearIndependent K b := B.linearIndependent.map' S.subtype (Submodule.ker_subtype _)
  have hcoeff (a : p.support) : ∑ i, b i * algebraMap K T (r a i) = c a := by
    have h := congrArg S.subtype (B.sum_repr (v a))
    have hv : S.subtype (v a) = c a := rfl
    rw [hv] at h
    calc
      _ = ∑ i, r a i • b i := Finset.sum_congr rfl fun i _ => by
        rw [Algebra.smul_def, mul_comm]
      _ = c a := by simpa only [r, b, map_sum, map_smul] using h
  refine ⟨_, b, P, hb, ?_⟩
  simp only [P, map_sum, Finset.mul_sum, map_monomial, C_mul_monomial]
  rw [Finset.sum_comm]
  simp_rw [← map_sum, hcoeff]
  exact p.as_sum.trans (Finset.sum_coe_sort _ _).symm

/-- Equations over the extension field holding on all base points also hold at
any extension-valued point satisfying the base-field vanishing ideal. -/
theorem extend_ground_relations (S : Set (I → K)) (z : I → L)
    (hz : ∀ q : MvPolynomial I K, (∀ x ∈ S, eval x q = 0) → aeval z q = 0)
    (p : MvPolynomial I T) (hp : ∀ x ∈ S, eval (algebraMap K T ∘ x) p = 0) : aeval z p = 0 := by
  obtain ⟨n, b, P, hb, rfl⟩ := decompose_extension_polynomial (K := K) p
  have he (x) (hx : x ∈ S) : ∀ i, eval x (P i) = 0 := by
    apply Fintype.linearIndependent_iff.mp hb
    have h := hp x hx
    simpa only [map_sum, map_mul, eval_C, ← map_eval, Algebra.smul_def, mul_comm] using h
  have map_eval' (q : MvPolynomial I K) : aeval z (map (algebraMap K T) q) = aeval z q := by
    rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq K T L]
    rfl
  simp only [map_sum, map_mul, map_eval', hz _ (fun x hx => he x hx _), mul_zero, Finset.sum_const_zero]

/-- Formal vanishing on the generic rational chart is equivalent to vanishing at
all base-field affine parameters off the common denominator. -/
theorem generic_rational_relation_iff [Infinite K] (den : MvPolynomial (Fin m) K)
    (num : I → MvPolynomial (Fin m) K) (hd : den ≠ 0) (p : MvPolynomial I K) :
    aeval (fun i => algebraMap _ (ParameterField (Fin m) K) (num i) / algebraMap _ _ den) p = 0 ↔
      ∀ z : Fin m → K, eval z den ≠ 0 → eval (fun i => eval z (num i) / eval z den) p = 0 := by
  refine ⟨specialize_rational_relation den num hd p, fun h => ?_⟩
  let F := clearedSubstitution den num p.totalDegree p
  have hF : F * den = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul, map_zero]
    by_cases he : eval z den = 0
    · rw [he, mul_zero]
    · have hs := eval_clearedSubstitution z (fun i => eval z (num i) / eval z den) den num
          (fun i => div_mul_cancel₀ _ he) p le_rfl
      change eval z F = eval _ p * _ at hs
      rw [hs, h z he, zero_mul, zero_mul]
  have hzero := (mul_eq_zero.mp hF).resolve_right hd
  let inc := algebraMap (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have hd' : inc den ≠ 0 := (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr hd
  have h := eval_clearedSubstitution (affineParameter m K) (fun i => inc (num i) / inc den) den num
    (fun i => by rw [eval_affineParameter, eval_affineParameter]; exact div_mul_cancel₀ _ hd') p le_rfl
  change aeval _ F = _ at h
  rw [hzero, map_zero, eval_affineParameter] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero _ hd')

/-- An extension-field equation for a rational chart vanishes on a point satisfying
every base-field equation of the same chart. -/
theorem rational_kernel_baseChange [Infinite K] (den : MvPolynomial (Fin m) K)
    (num : I → MvPolynomial (Fin m) K) (hd : den ≠ 0) (z : I → L)
    (hz : ∀ q : MvPolynomial I K, aeval (fun i => algebraMap _ (ParameterField (Fin m) K) (num i) /
      algebraMap _ _ den) q = 0 → aeval z q = 0) (p : MvPolynomial I T)
    (hp : aeval (fun i => algebraMap _ (ParameterField (Fin m) T) (map (algebraMap K T) (num i)) /
      algebraMap _ _ (map (algebraMap K T) den)) p = 0) : aeval z p = 0 := by
  let S := {y : I → K | ∃ x : Fin m → K, eval x den ≠ 0 ∧ y = fun i => eval x (num i) / eval x den}
  apply extend_ground_relations S z
  · intro q hq
    apply hz q
    apply (generic_rational_relation_iff den num hd q).mpr
    intro x hx
    exact hq _ ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    let inc := algebraMap K T
    have hn := (map_ne_zero_iff (map inc) (map_injective _ inc.injective)).mpr hd
    have hx' : eval (inc ∘ x) (map inc den) ≠ 0 := by
      rw [← map_eval]
      exact (map_ne_zero_iff inc inc.injective).mpr hx
    have h := specialize_rational_relation (map inc den) (fun i => map inc (num i)) hn p hp (inc ∘ x) hx'
    have e : (fun i => eval (inc ∘ x) (map inc (num i)) / eval (inc ∘ x) (map inc den)) =
        inc ∘ (fun i => eval x (num i) / eval x den) := by
      funext i
      rw [← map_eval, ← map_eval, ← map_div₀]
      rfl
    rw [e] at h
    exact h

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchTarget
section


/-! # Choosing the constant displacement in Proposition 9.2

A single target over a finite extension avoids both the parameter boundary and the
zero of the deformed Jacobian. The construction works over the rational function
field in `t`, but the coordinates of the displacement are constants. The displayed
bound controls the cardinality of their finite advice field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {K T I : Type*} [Field K] [Field T] [Algebra K T] {m d D : ℕ}

/-- Total degree of the target equation used to choose the finite grid. -/
def displacementDegree (h tableDegree rowDegree : ℕ) : ℕ :=
  perronSimplexBound (h+1) ((h*(2*rowDegree)+1)*(tableDegree+1)+1)

/-- The product of the boundary coordinate and the cleared Jacobian determinant
on the specified chart. -/
noncomputable def chartException (k : Option (Fin m)) (t : T)
    (den : MvPolynomial (Fin m) T) (num : Fin m → MvPolynomial (Fin m) T) :
    MvPolynomial (Option (Fin m) ⊕ I) T :=
  X (.inl none) * rename (Sum.inl ∘ chartIndex k) (jacobianNumerator t den num).det

/-- One polynomial identity excludes the boundary and singular locus on all generic
fibers over targets where its left side is nonzero. -/
theorem graph_deformation_exception [Infinite K] [Infinite T] [Algebra (Polynomial K) T]
    [IsScalarTower K (Polynomial K) T] [IsFractionRing (Polynomial K) T]
    (Y : I → MvPolynomial (Fin m) T) (k : Option (Fin m)) (hd : ∀ i, (Y i).totalDegree ≤ d)
    (den : MvPolynomial (Fin m) K) (num : Fin m → MvPolynomial (Fin m) K) (hne : den ≠ 0)
    (hden : den.totalDegree ≤ D) (hnum : ∀ j, (num j).totalDegree ≤ D)
    (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T) (hψ : ∀ i, (ψ i).totalDegree ≤ 1) :
    let t := algebraMap (Polynomial K) T Polynomial.X
    let exc : MvPolynomial (Option (Fin m) ⊕ I) T :=
      chartException k t (map (algebraMap K T) den) (fun i => map (algebraMap K T) (num i))
    ∃ f : MvPolynomial (Fin m) T, f ≠ 0 ∧ f.totalDegree ≤ displacementDegree m d D ∧
      ∃ q, graphChartMap Y k (aeval ψ f - exc*q) = 0 := by
  let inc := algebraMap K T
  let t := algebraMap (Polynomial K) T Polynomial.X
  let J := (jacobianNumerator t (map inc den) (fun i => map inc (num i))).det
  have hJ : J ≠ 0 := generic_jacobianNumerator_ne_zero den num hne
  have hN : graphChartMap Y k (X (.inl none)) ≠ 0 := by
    change eval₂Hom _ _ (X _) ≠ 0
    rw [eval₂Hom_X']
    change 1 / homogeneousParameters (Fin m) T k ≠ 0
    cases k with
    | none => simp [homogeneousParameters]
    | some i =>
      apply div_ne_zero one_ne_zero
      exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero i)
  let exc : MvPolynomial (Option (Fin m) ⊕ I) T := X (.inl none) * rename (Sum.inl ∘ chartIndex k) J
  have he : graphChartMap Y k exc ≠ 0 := by
    change graphChartMap Y k (_ * _) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hN (graphChart_rename_ne_zero Y k J hJ)
  have hm (p : MvPolynomial (Fin m) K) : (map inc p).totalDegree = p.totalDegree := by
    simp only [totalDegree, support_map_of_injective p inc.injective]
  have hJD : J.totalDegree ≤ m*(2*D) := by
    simpa using jacobianNumerator_det_degree t (map inc den) (fun i => map inc (num i))
      ((hm den) ▸ hden) (fun i => (hm (num i)) ▸ hnum i)
  have hED : exc.totalDegree ≤ m*(2*D)+1 := by
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X, Nat.add_comm]
    exact Nat.add_le_add_right ((totalDegree_rename_le ..).trans hJD) _
  exact graphChart_bad_locus Y k hd exc ψ he hED (fun i => (hψ i).trans (by omega))

/-- Choose a finite extension and a single constant target for the generic deformation.
Its field cardinality is at most the ground cardinality times the target degree bound. -/
theorem exists_good_displacement (E₀ : Type*) [Field E₀] [Fintype E₀] [Algebra E₀ K]
    [IsAlgClosed K] [Infinite T] [Algebra (Polynomial K) T] [IsScalarTower K (Polynomial K) T]
    [IsFractionRing (Polynomial K) T] (Y : I → MvPolynomial (Fin m) T) (k : Option (Fin m))
    (hd : ∀ i, (Y i).totalDegree ≤ d) (den : MvPolynomial (Fin m) K)
    (num : Fin m → MvPolynomial (Fin m) K) (hne : den ≠ 0) (hden : den.totalDegree ≤ D)
    (hnum : ∀ j, (num j).totalDegree ≤ D) (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T)
    (hψ : ∀ i, (ψ i).totalDegree ≤ 1) :
    let t := algebraMap (Polynomial K) T Polynomial.X
    let exc : MvPolynomial (Option (Fin m) ⊕ I) T :=
      chartException k t (map (algebraMap K T) den) (fun i => map (algebraMap K T) (num i))
    ∃ E : IntermediateField E₀ K, Finite E ∧
      Nat.card E ≤ Fintype.card E₀ * max (displacementDegree m d D) 1 ∧
      ∃ (v : Fin m → E) (f : MvPolynomial (Fin m) T),
        eval (fun i => algebraMap K T (v i : K)) f ≠ 0 ∧
        ∃ q, graphChartMap Y k (aeval ψ f - exc*q) = 0 := by
  classical
  obtain ⟨f, hf, hfd, q, hq⟩ := graph_deformation_exception Y k hd den num hne hden hnum ψ hψ
  obtain ⟨E, hE, hlo, hhi⟩ := exists_gridExtension E₀ K (displacementDegree m d D)
  let := Fintype.ofFinite E
  let inc := (algebraMap K T).comp E.subtype
  obtain ⟨v, hv⟩ := exists_constants_avoiding inc (fun _ : Fin 1 => f) (fun _ => hf)
    (by simpa [← Nat.card_eq_fintype_card] using hfd.trans_lt hlo)
  exact ⟨E, hE, hhi, v, f, hv 0, q, hq⟩

/-- At a graph point above a good target both the boundary coordinate and the chart
Jacobian numerator are nonzero. This applies to points over arbitrary extensions. -/
theorem good_displacement_regular {L : Type*} [Field L] [Algebra T L]
    (Y : I → MvPolynomial (Fin m) T) (k : Option (Fin m)) (t : T)
    (den : MvPolynomial (Fin m) T) (num : Fin m → MvPolynomial (Fin m) T)
    (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T)
    (f : MvPolynomial (Fin m) T) (q : MvPolynomial (Option (Fin m) ⊕ I) T)
    (he : graphChartMap Y k (aeval ψ f - chartException k t den num * q) = 0)
    (z : Option (Fin m) ⊕ I → L) (hz : RingHom.ker (graphChartMap Y k) ≤ RingHom.ker (aeval z).toRingHom)
    (hf : aeval (fun i => aeval z (ψ i)) f ≠ 0) :
    z (.inl none) ≠ 0 ∧ aeval (z ∘ Sum.inl ∘ chartIndex k) (jacobianNumerator t den num).det ≠ 0 := by
  have h : aeval z (aeval ψ f - chartException k t den num * q) = 0 := hz he
  rw [map_sub, map_mul, sub_eq_zero, ← AlgHom.comp_apply (aeval z) (aeval ψ), comp_aeval] at h
  rw [h, mul_ne_zero_iff] at hf
  simpa only [chartException, map_mul, aeval_X, aeval_rename, mul_ne_zero_iff, Function.comp_assoc]
    using hf.1

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.GeneratorSliceComponents
section


/-! # Separating a component before an affine slice

A polynomial can vanish on all the other components while remaining nonzero
somewhere on the chosen component. On its principal open, a finite slice of
that component isolates points of the full sliced variety.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Generator

open MvPolynomial Decision Set

variable {E : Type*} [Field E] {I : Type}

/-- The affine Zariski topology in which the component separator is a principal open. -/
noncomputable local instance pointTopologyComponents : TopologicalSpace (I → E) := affineTopology I E

private theorem equation_off_closed {B : Set (I → E)} {x : I → E}
    (hB : IsClosed B) (hx : x ∉ B) :
    ∃ p : MvPolynomial I E, eval x p ≠ 0 ∧ VanishesOn B p := by
  rw [← hB.closure_eq, affine_closure] at hx
  change ¬ ∀ p : MvPolynomial I E, VanishesOn B p → eval x p = 0 at hx
  push Not at hx
  obtain ⟨p, hp, hx⟩ := hx
  exact ⟨p, hx, hp⟩

/-- A single polynomial selects the chosen irreducible component on a
nonempty principal open, regardless of the number of other components. -/
theorem component_separator [IsAlgClosed E] [Finite I] {A V : Set (I → E)}
    (closed : imageClosure V = V) (component : IsComponent A V) :
    ∃ f : MvPolynomial I E, (∃ x ∈ A, eval x f ≠ 0) ∧
      ∀ y ∈ V, eval y f ≠ 0 → y ∈ A := by
  classical
  obtain ⟨parts, cover, hp⟩ := closed_eq_union_components closed
  let others := parts.erase A
  let B := ⋃₀ (others : Set (Set (I → E)))
  have hclosed (W) (hW : W ∈ others) : imageClosure W = W :=
    (hp W (Finset.mem_of_mem_erase hW)).2.1
  have hc : IsClosed B := others.finite_toSet.isClosed_sUnion fun W hW =>
    closure_eq_iff_isClosed.mp ((affine_closure W).trans (hclosed W hW))
  have h : ¬ A ⊆ B := by
    intro hsub
    obtain ⟨W, hW, hAW⟩ := subset_member_of_finite_closed_cover component.2.2.1 others hclosed hsub
    have hcomp := hp W (Finset.mem_of_mem_erase hW)
    have hWA := component.2.2.2 W hcomp.1 hcomp.2.1 hcomp.2.2.1 hAW
    exact (Finset.mem_erase.mp hW).1 (Subset.antisymm hWA hAW)
  obtain ⟨x, hx, hxB⟩ := not_subset.mp h
  obtain ⟨f, hxf, hf⟩ := equation_off_closed hc hxB
  refine ⟨f, ⟨x, hx, hxf⟩, fun y hy hn => ?_⟩
  rw [cover] at hy
  obtain ⟨W, hW, hyW⟩ := hy
  by_contra hny
  have hWA : W ≠ A := fun e => hny (e ▸ hyW)
  exact hn (hf y ⟨W, Finset.mem_erase.mpr ⟨hWA, hW⟩, hyW⟩)

/-- Every rational point is Zariski closed in the affine topology. -/
theorem affine_singleton_closed (x : I → E) : IsClosed ({x} : Set (I → E)) := by
  rw [← closure_subset_iff_isClosed, affine_closure]
  intro y hy
  apply mem_singleton_iff.mpr
  funext i
  have h := hy (X i - MvPolynomial.C (x i)) (by simp)
  simpa [sub_eq_zero] using h

/-- If a component has finite intersection with a slice, each point of that
intersection lying off the other components is isolated by a principal open
in the full slice. The slice can be specified by any set of equations. -/
theorem isolate_slice_point {A V T : Set (I → E)} {x : I → E} {f : MvPolynomial I E}
    (sep : ∀ y ∈ V, eval y f ≠ 0 → y ∈ A)
    (finiteSlice : (A ∩ T).Finite) (hf : eval x f ≠ 0) :
    ∃ g : MvPolynomial I E, eval x g ≠ 0 ∧
      ∀ y ∈ V ∩ T, eval y g ≠ 0 → y = x := by
  classical
  let B := (A ∩ T) \ {x}
  have hb : B.Finite := finiteSlice.subset sdiff_subset
  have hc : IsClosed B := by
    let : T1Space (I → E) := ⟨affine_singleton_closed⟩
    exact hb.isClosed
  obtain ⟨p, hpx, hp⟩ := equation_off_closed hc (show x ∉ B by simp [B])
  refine ⟨f * p, by simpa using mul_ne_zero hf hpx, fun y hy hn => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hn
  by_contra hne
  exact hn.2 (hp y ⟨⟨sep y hy.1 hn.1, hy.2⟩, hne⟩)

/-- A principal open isolating a point in a set makes that point a
maximal irreducible closed subset of the set. -/
theorem singleton_component_of_isolating_polynomial {V : Set (I → E)}
    {x : I → E} {g : MvPolynomial I E} (hx : x ∈ V) (hg : eval x g ≠ 0)
    (isolates : ∀ y ∈ V, eval y g ≠ 0 → y = x) : IsComponent {x} V := by
  have closed := (affine_closure ({x} : Set (I → E))).symm.trans (affine_singleton_closed x).closure_eq
  refine ⟨singleton_subset_iff.mpr hx, closed, (irreducible_iff_prime _).mpr inferInstance, ?_⟩
  intro D hDV _ hirr hxD y hy
  rw [← closed]
  intro p hp
  have prod : VanishesOn D (g * p) := by
    intro z hz
    rw [map_mul]
    by_cases h : eval z g = 0
    · rw [h, zero_mul]
    · rw [isolates z (hDV hz) h, hp x rfl, mul_zero]
  have hnp : ¬ VanishesOn D g := fun h => hg (h x (singleton_subset_iff.mp hxD))
  exact ((hirr.2 g p prod).resolve_left hnp) y hy

/-- An isolated affine point of a zero locus gives a minimal prime above the
actual defining ideal, including when the equations generate a nonradical ideal. -/
theorem point_minimalPrime_of_isolating_polynomial [IsAlgClosed E] [Finite I]
    {J : Ideal (MvPolynomial I E)} {x : I → E} {g : MvPolynomial I E}
    (hx : x ∈ zeroLocus E J) (hg : eval x g ≠ 0)
    (isolates : ∀ y ∈ zeroLocus E J, eval y g ≠ 0 → y = x) :
    vanishingIdeal E {x} ∈ J.minimalPrimes := by
  refine ⟨⟨inferInstance, le_zeroLocus_iff_le_vanishingIdeal.mp (singleton_subset_iff.mpr hx)⟩, ?_⟩
  intro Q hQ hQx
  have : Q.IsPrime := hQ.1
  have hxQ : x ∈ zeroLocus E Q := singleton_subset_iff.mp (le_zeroLocus_iff_le_vanishingIdeal.mpr hQx)
  intro p hp
  have prod : g * p ∈ vanishingIdeal E (zeroLocus E Q) := by
    intro y hy
    rw [aeval_eq_eval, map_mul]
    by_cases h : eval y g = 0
    · rw [h, zero_mul]
    · rw [isolates y (zeroLocus_anti_mono hQ.2 hy) h, show eval x p = 0 from hp x rfl, mul_zero]
  rw [IsPrime.vanishingIdeal_zeroLocus] at prod
  exact (Ideal.IsPrime.mem_or_mem inferInstance prod).resolve_left fun h => hg (hxQ g h)

end Generator

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchMixture
section


/-!
# Finite intersection by a short tuple of weighted slices

For the actual graph chart, a bounded tuple of affine residuals is encoded in one
univariate polynomial. After adjoining its roots to the generic parameter algebra,
each graph coordinate obeys a bounded relation with the roots. A common finite
constant grid keeps one coefficient of every relation nonzero. Thus the entire
intersection is finite, including all retained points of the original graph fiber.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial Incidence

variable {I K : Type*} [Field K] [IsAlgClosed K] [Fintype I] {h : ℕ}

/-- Side length sufficient for the simultaneous incidence coefficient exclusions. -/
def mixtureBound (h B n d : ℕ) : ℕ := B * n * ((h+1) * radius h B d)

omit [IsAlgClosed K] in
/-- Over a sufficiently large finite grid, the weighted equations admit exactly `h`
scalar specializations with a finite intersection on the graph. -/
theorem finite_weighted_graph_slice {E : Type*} [Field E] [Fintype E] (embed : E →+* K)
    (Y : I → MvPolynomial (Fin h) K) (k : Option (Fin h)) {d B : ℕ}
    (hY : ∀ i, (Y i).totalDegree ≤ d) (hh : 0 < h)
    (F : Polynomial (MvPolynomial (Option (Fin h) ⊕ I) K)) (hF : F.natDegree ≤ B)
    (hFc : ∀ j, (F.coeff j).totalDegree ≤ 1)
    (base : {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) | F.map (eval v) = 0}.Finite)
    (hsize : mixtureBound h B (Fintype.card (Option (Fin h) ⊕ I)) (d+1) < Fintype.card E) :
    ∃ a : Fin h → E, {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) |
      ∀ j, (F.map (eval v)).eval (embed (a j)) = 0}.Finite := by
  classical
  obtain ⟨den, num, hden, hd, hn, hg⟩ := graphValues_rational Y k hY
  let rrel (r : Fin B) (i : Option (Fin h) ⊕ I) :=
    exists_root_relation (affineParameter h K) (graphValues Y k) den num hden
      (hd.trans (by omega : 1 ≤ d+1)) hn hg (X i) (F.coeff (r.val+1))
      (fun j : Fin (r.val+1) => F.coeff j.val) (by simp) (hFc _) (fun _ => hFc _)
  choose W hw hdeg hspec using rrel
  have hD (r : Fin B) (i : Option (Fin h) ⊕ I) :
      (W r i).totalDegree ≤ (h+1)*radius h B (d+1) := by
    apply (hdeg r i).trans
    unfold radius
    gcongr
    exact r.isLt
  obtain ⟨a, ha⟩ := finite_coordinate_strata embed W _ hw hD (by simpa [mixtureBound] using hsize)
  refine ⟨a, (base.union ha).subset ?_⟩
  intro v hv
  by_cases he : F.map (eval v) = 0
  · exact Or.inl ⟨hv.1, he⟩
  obtain ⟨r, hr, hroots⟩ := top_stratum_of_roots F v (embed ∘ a) hh hF he hv.2
  apply Or.inr
  apply Set.mem_iUnion.mpr
  refine ⟨r, fun i => ?_⟩
  have hgraph (p : MvPolynomial (Option (Fin h) ⊕ I) K) (hp : aeval (graphValues Y k) p = 0) :
      eval v p = 0 := by
    rw [← aeval_eq_eval]
    apply hv.1 p
    rw [← graphChartAlgHom_toRingHom]
    exact hp
  simpa only [eval_X] using hspec r i v (embed ∘ a) hgraph hr hroots

/-- Choose the entire tuple in an extension of singly exponential cardinality.
Every retained point survives all the cuts. -/
theorem exists_short_weighted_slice (E₀ : Type*) [Field E₀] [Fintype E₀] [Algebra E₀ K]
    (Y : I → MvPolynomial (Fin h) K) (k : Option (Fin h)) {d B : ℕ}
    (hY : ∀ i, (Y i).totalDegree ≤ d) (hh : 0 < h)
    (F : Polynomial (MvPolynomial (Option (Fin h) ⊕ I) K)) (hF : F.natDegree ≤ B)
    (hFc : ∀ j, (F.coeff j).totalDegree ≤ 1)
    (base : {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) | F.map (eval v) = 0}.Finite) :
    ∃ (E : IntermediateField E₀ K), Finite E ∧ Nat.card E ≤ Fintype.card E₀ *
        max (mixtureBound h B (Fintype.card (Option (Fin h) ⊕ I)) (d+1)) 1 ∧
      ∃ a : Fin h → E,
        let cut := {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) |
          ∀ j, (F.map (eval v)).eval (a j : K) = 0}
        cut.Finite ∧ {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) | F.map (eval v) = 0} ⊆ cut := by
  obtain ⟨E, hf, hlo, hhi⟩ := exists_gridExtension E₀ K (mixtureBound h B _ (d+1))
  let := Fintype.ofFinite E
  obtain ⟨a, ha⟩ := finite_weighted_graph_slice E.subtype Y k hY hh F hF hFc base
    (by simpa only [Nat.card_eq_fintype_card] using hlo)
  exact ⟨E, hf, hhi, a, ha, fun _ hv => ⟨hv.1, by simp [hv.2]⟩⟩

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchTargetBaseChange
section


/-! # Applying generic-target avoidance to the deformation component

A point of the graph over the original constants satisfies the extended graph relations
over the parameter field. This lets the single chosen constant target enforce chart
regularity and Jacobian nonsingularity on the actual generic deformation fiber.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra K L]
  [Algebra T L] [IsScalarTower K T L] {m : ℕ}

private noncomputable def paramHomogeneous (j : Option (Fin m)) : MvPolynomial (Fin m) K :=
  j.elim 1 X

private noncomputable def graphNums (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m)) :
    Option (Fin m) ⊕ I → MvPolynomial (Fin m) K :=
  Sum.elim paramHomogeneous (fun i => Y i * paramHomogeneous k)

private theorem generic_graph_eq (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (p : MvPolynomial (Option (Fin m) ⊕ I) K) :
    graphChartMap Y k p = aeval (fun i => algebraMap _ (ParameterField (Fin m) K) (graphNums Y k i) /
      algebraMap _ _ (paramHomogeneous (K := K) k)) p := by
  let inc := algebraMap (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have eq (j : Option (Fin m)) : inc (paramHomogeneous j) = homogeneousParameters (Fin m) K j := by
    cases j <;> simp [paramHomogeneous, homogeneousParameters, inc]
  have hn : inc (paramHomogeneous k) ≠ 0 := by
    apply (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr
    cases k <;> simp [paramHomogeneous]
  rw [← graphChartAlgHom_toRingHom]
  change aeval (graphValues Y k) p = _
  congr 2
  funext j
  cases j with
  | inl j => exact (congrArg₂ (· / ·) (eq j) (eq k)).symm
  | inr i =>
    change inc (eval₂Hom C Y (X i)) = inc (Y i * paramHomogeneous k) / inc (paramHomogeneous k)
    rw [eval₂Hom_X', map_mul, mul_div_cancel_right₀ _ hn]

/-- A point over any common extension satisfying the base graph equations satisfies
the graph equations after extension of constants. -/
theorem graphChart_kernel_baseChange [Infinite K] (Y : I → MvPolynomial (Fin m) K)
    (k : Option (Fin m)) (z : Option (Fin m) ⊕ I → L)
    (hz : RingHom.ker (graphChartMap Y k) ≤ RingHom.ker (aeval (R := K) z).toRingHom) :
    RingHom.ker (graphChartMap (fun i => map (algebraMap K T) (Y i)) k) ≤
      RingHom.ker (aeval (R := T) z).toRingHom := by
  intro p hp
  let inc := algebraMap K T
  have hd (j : Option (Fin m)) : map inc (paramHomogeneous j) = paramHomogeneous j := by
    cases j <;> simp [paramHomogeneous]
  have hn (j) : graphNums (fun i => map inc (Y i)) k j = map inc (graphNums Y k j) := by
    cases j <;> simp [graphNums, hd]
  refine rational_kernel_baseChange (paramHomogeneous k) (graphNums Y k)
    (by cases k <;> simp [paramHomogeneous]) z ?_ p ?_
  · intro q hq
    apply hz
    change graphChartMap Y k q = 0
    rwa [generic_graph_eq]
  · change graphChartMap (fun i => map inc (Y i)) k p = 0 at hp
    rw [generic_graph_eq] at hp
    simp_rw [hn] at hp
    rw [hd]
    exact hp

/-- Good target values force both chart regularity and generic Jacobian nonsingularity
on points of the original constant-field graph. -/
theorem good_displacement_on_base_graph [Infinite K] (Y : I → MvPolynomial (Fin m) K)
    (k : Option (Fin m)) (t : T) (den : MvPolynomial (Fin m) T)
    (num : Fin m → MvPolynomial (Fin m) T) (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T)
    (f : MvPolynomial (Fin m) T) (q : MvPolynomial (Option (Fin m) ⊕ I) T)
    (he : graphChartMap (fun i => map (algebraMap K T) (Y i)) k
      (aeval ψ f - chartException k t den num * q) = 0)
    (z : Option (Fin m) ⊕ I → L)
    (hz : RingHom.ker (graphChartMap Y k) ≤ RingHom.ker (aeval (R := K) z).toRingHom)
    (v : Fin m → T) (hv : eval v f ≠ 0) (hψ : ∀ i, aeval z (ψ i) = algebraMap T L (v i)) :
    z (.inl none) ≠ 0 ∧ aeval (z ∘ Sum.inl ∘ chartIndex k) (jacobianNumerator t den num).det ≠ 0 := by
  apply good_displacement_regular _ k t den num ψ f q he z (graphChart_kernel_baseChange Y k z hz)
  rw [funext hψ]
  have eq (p : MvPolynomial (Fin m) T) :
      aeval (fun i => algebraMap T L (v i)) p = algebraMap T L (eval v p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  rw [eq]
  exact (map_ne_zero_iff _ (algebraMap T L).injective).mpr hv

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchNonsingularFiber
section


/-! # Finiteness of the nonsingular locus of a square fiber

The finite-difference matrix gives an explicit polynomial isolating each
simple zero. Its determinant specializes to the Jacobian there. Thus each
simple zero contributes a different minimal prime, even if the cleared
equations have positive-dimensional components elsewhere.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

private theorem finite_difference {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (p : MvPolynomial ι F) (x : ι → F) :
    ∃ D : ι → MvPolynomial ι F, (∀ y, eval y p - eval x p =
        ∑ j, eval y (D j) * (y j - x j)) ∧ ∀ j, eval x (D j) = eval x (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨D, hD, hd⟩ := hp
    obtain ⟨B, hB, hb⟩ := hq
    refine ⟨D+B, fun y => ?_, fun j => by simp [hd, hb]⟩
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← hD, ← hB]
    abel
  | mul_X p i hp =>
    obtain ⟨D, hD, hd⟩ := hp
    refine ⟨fun j => D j * X i + if j = i then C (eval x p) else 0, fun y => ?_, fun j => ?_⟩
    · have hterm (j : ι) :
          eval y (D j * X i + if j = i then C (eval x p) else 0) * (y j - x j) =
          (eval y (D j) * (y j - x j)) * y i +
            (if j = i then eval x p * (y j - x j) else 0) := by
        by_cases hj : j = i <;> simp [hj] <;> ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hD]
      simp
      ring
    · by_cases hj : j = i
      · subst j
        simp [hd, add_comm, mul_comm]
      · simp [hj, hd, mul_comm]

/-- The finite-difference determinant gives a principal open containing exactly the
selected nonsingular root of a square system. -/
theorem nonsingular_root_isolated {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (g : ι → MvPolynomial ι F) (x : ι → F) (hx : ∀ i, eval x (g i) = 0)
    (hJ : (Matrix.of fun i j => eval x (pderiv j (g i))).det ≠ 0) :
    ∃ P : MvPolynomial ι F, eval x P ≠ 0 ∧
      ∀ y : ι → F, (∀ i, eval y (g i) = 0) → eval y P ≠ 0 → y = x := by
  choose D hD hd using fun i => finite_difference (g i) x
  let M := Matrix.of D
  refine ⟨M.det, ?_, fun y hy hP => ?_⟩
  · rwa [(eval x).map_det, show (eval x).mapMatrix M =
        Matrix.of (fun i j => eval x (pderiv j (g i))) by ext i j; exact hd i j]
  rw [(eval y).map_det] at hP
  have hv : (M.map (eval y)) *ᵥ (y - x) = 0 := by
    funext i
    change (∑ j, eval y (D i j) * (y j - x j)) = 0
    rw [← hD i y, hy, hx, sub_zero]
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hP hv)

/-- Over an algebraically closed field the simple zeros of a square system form a finite
set, regardless of the dimension of the locus where the Jacobian vanishes. -/
theorem finite_nonsingular_roots {F : Type*} [Field F] [IsAlgClosed F] {h : ℕ}
    (g : Fin h → MvPolynomial (Fin h) F) :
    {x : Fin h → F | (∀ i, eval x (g i) = 0) ∧
      (Matrix.of fun i j => eval x (pderiv j (g i))).det ≠ 0}.Finite := by
  classical
  let J := Ideal.span (Set.range g)
  have hzero (x : Fin h → F) : x ∈ zeroLocus F J ↔ ∀ i, eval x (g i) = 0 := by
    simp [J, zeroLocus_span, aeval_eq_eval]
  apply Set.Finite.of_injOn (f := fun x : Fin h → F => vanishingIdeal F {x})
    (t := J.minimalPrimes) ?_ ?_ (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J)
  · intro x hx
    obtain ⟨P, hp, hi⟩ := nonsingular_root_isolated g x hx.1 hx.2
    exact Generator.point_minimalPrime_of_isolating_polynomial ((hzero _).2 hx.1) hp
      (fun y hy => hi y ((hzero _).1 hy))
  · intro x _ y _ hxy
    funext j
    have hx : X j - C (x j) ∈ vanishingIdeal F {x} := by
      rw [mem_vanishingIdeal_singleton_iff]; simp
    have hy : X j - C (x j) ∈ vanishingIdeal F {y} := by
      change vanishingIdeal F {x} = vanishingIdeal F {y} at hxy
      rwa [← hxy]
    simpa [mem_vanishingIdeal_singleton_iff, sub_eq_zero, eq_comm] using hy

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchFiniteCuts
section


/-!
# The retained point and the short weighted slices of Proposition 9.2

The same finite grid supplies the hyperplane constants and all weighted-slice scalars.
The field of definition of the original coefficients is preserved. The point on the
graph and the bounded equations used to prove the existence of the cuts need not be
encoded in the advice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.SliceGeometry

variable {E₀ K I : Type*} [Field E₀] [Fintype E₀] [Field K] [IsAlgClosed K] [Algebra E₀ K]
  [Fintype I] {h : ℕ}

/-- Each output has its assigned digit exponent. The extra coordinate equations use the
successive larger powers, as in the second sum of the manuscript's `Dₐ`. -/
noncomputable def residualExponent (e : I → ℕ) (B : ℕ) (s : Finset (Fin (h+1))) : I ⊕ s → ℕ :=
  Sum.elim e (fun j => B + ((Fintype.equivFin s) j).val + 1)

omit [Fintype I] in
private theorem exponent_inj (e : I → ℕ) (B : ℕ) (he : Function.Injective e) (hB : ∀ j, e j < B)
    (s : Finset (Fin (h+1))) : Function.Injective (residualExponent e B s) := by
  intro x y eq
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (he eq)
    | inr j => change e i = B + _ + 1 at eq; have := hB i; omega
  | inr i =>
    cases y with
    | inl j => change B + _ + 1 = e j at eq; have := hB j; omega
    | inr j =>
      apply congrArg Sum.inr
      apply (Fintype.equivFin s).injective
      apply Fin.ext
      change B + _ + 1 = B + _ + 1 at eq
      omega

/-- The actual slice on graph coordinates, with scalar `a` and coordinate pins `p`. -/
noncomputable def graphSliceRow {E : Type*} [Field E] (c : I → E) (s : Finset (Fin (h+1)))
    (p : Fin (h+1) → E) (e : I → ℕ) (B : ℕ) (a : E) : MvPolynomial (Option (Fin h) ⊕ I) E :=
  ∑ j, fiberResiduals c s p j * C (a ^ residualExponent e B s j)

/-- Every actual weighted row is affine in the graph coordinates. -/
theorem graphSliceRow_degree {E : Type*} [Field E] (c : I → E) (s : Finset (Fin (h+1)))
    (p : Fin (h+1) → E) (e : I → ℕ) (B : ℕ) (a : E) :
    (graphSliceRow c s p e B a).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  simpa only [totalDegree_C, add_zero] using
    (totalDegree_mul (fiberResiduals c s p j) (C (a ^ residualExponent e B s j))).trans
      (Nat.add_le_add_right (fiberResiduals_degree c s p j) _)

omit [IsAlgClosed K] in
private theorem eval_row_map {E : Type*} [Field E] (i : E →+* K) (c : I → E)
    (s : Finset (Fin (h+1))) (p : Fin (h+1) → E) (e : I → ℕ) (B : ℕ) (a : E)
    (z : Option (Fin h) ⊕ I → K) :
    eval z (map i (graphSliceRow c s p e B a)) =
      ((weightedGraph (residualExponent e B s) (fiberResiduals (i ∘ c) s (i ∘ p))).map (eval z)).eval (i a) := by
  rw [eval_weightedGraph]
  simp only [graphSliceRow, map_sum, map_mul, map_C, eval_C, map_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases j <;> simp [fiberResiduals]

/-- Cardinality budget for the single field used for the hyperplanes and weighted rows. -/
def sliceGridBound (h d B n : ℕ) : ℕ :=
  max (fiberPinBound (h+1) (graphFiberDegree h d))
    (mixtureBound h (B+h+1) ((h+1)+n) (d+1))

/-- One finite extension, at most `h+1` coordinate pins and exactly `h` weighted rows
give a finite nonempty special fiber containing a point with the required outputs. -/
theorem exists_finite_slices (Y : I → MvPolynomial (Fin h) K) (c : I → E₀) (e : I → ℕ)
    (d B : ℕ) (hh : 0 < h) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (he : Function.Injective e) (hB : ∀ i, e i < B)
    (hc : (algebraMap E₀ K) ∘ c ∈ imageClosure (Set.range (fun x : Fin h → K => fun i => eval x (Y i)))) :
    ∃ (k : Option (Fin h)) (E : IntermediateField E₀ K), Finite E ∧
      Nat.card E ≤ Fintype.card E₀ * max (sliceGridBound h d B (Fintype.card I)) 1 ∧
      homogeneousParameters (Fin h) K k ≠ 0 ∧
      ∃ (s : Finset (Fin (h+1))) (p : Fin (h+1) → E) (a : Fin h → E),
        let D := fun i => map E.subtype (graphSliceRow ((algebraMap E₀ E) ∘ c) s p e B (a i))
        let cut := {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) | ∀ i, eval v (D i) = 0}
        cut.Finite ∧ ∃ z, Sum.elim z ((algebraMap E₀ K) ∘ c) ∈ cut := by
  classical
  let ck := (algebraMap E₀ K) ∘ c
  obtain ⟨k, z, hk, _, hz⟩ := exists_graphChart_point Y ck hc
  obtain ⟨S, hS, hs⟩ := graphFiber_equations Y ck d hY k hk
  have hm : z ∘ (_root_.finSuccEquiv h) ∈ graphFiber Y ck k := by
    change Sum.elim ((z ∘ (_root_.finSuccEquiv h)) ∘ (_root_.finSuccEquiv h).symm) ck ∈ zeroLocus K _
    simpa [Function.comp_assoc] using hz
  have hv : graphFiber Y ck k = {x | ∀ q : S, eval x q.val = 0} := by simp [hs]
  obtain ⟨E, hE, hlo, hhi⟩ := exists_gridExtension E₀ K (sliceGridBound h d B (Fintype.card I))
  let := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card] at hlo
  have hgrid : fiberPinBound (h+1) (graphFiberDegree h d) < Fintype.card E := (le_max_left ..).trans_lt hlo
  rw [hv] at hm
  obtain ⟨s,p,hp0,hp,_⟩ := finite_fiber_by_subfield_pins (K := E) (le_max_left ..)
    (fun q : S => q.val) (fun q => hS _ q.property) ⟨_,hm⟩ hgrid
  rw [← hv] at hp0 hp
  let idx := residualExponent e B s
  let residual := fiberResiduals ck s (E.subtype ∘ p)
  let F := weightedGraph idx residual
  have hidx : Function.Injective idx := exponent_inj e B he hB s
  have hbound (j) : idx j ≤ B+h+1 := by
    cases j with
    | inl i => exact (hB i).le.trans (by omega)
    | inr i =>
      have hj := ((Fintype.equivFin s) i).isLt
      have hcard := s.card_le_univ
      simp only [Fintype.card_coe, Fintype.card_fin] at *
      change B + _ + 1 ≤ B+h+1; omega
  obtain ⟨hFd,hFc⟩ := weightedGraph_bounds idx hidx _ hbound residual (fun j => fiberResiduals_degree ck s _ j)
  have hbase : {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) | F.map (eval v) = 0}.Finite := by
    simp only [F, map_weightedGraph_eq_zero_iff idx hidx]
    exact finite_residual_base Y ck k s p hp
  have hsize : mixtureBound h (B+h+1) (Fintype.card (Option (Fin h) ⊕ I)) (d+1) < Fintype.card E :=
    by simpa [Fintype.card_sum] using
      lt_of_le_of_lt (le_max_right _ _ : mixtureBound h (B+h+1) ((h+1)+Fintype.card I) (d+1) ≤
        sliceGridBound h d B (Fintype.card I)) hlo
  obtain ⟨a,ha⟩ := finite_weighted_graph_slice E.subtype Y k hY hh F hFd hFc hbase hsize
  have evalRow (w : Option (Fin h) ⊕ I → K) (j : Fin h) :
      eval w (map E.subtype (graphSliceRow ((algebraMap E₀ E) ∘ c) s p e B (a j))) =
        (F.map (eval w)).eval (E.subtype (a j)) :=
    eval_row_map (E := E) E.subtype _ s p e B (a j) w
  refine ⟨k,E,hE,hhi,hk,s,p,a,?_,?_⟩
  · apply ha.subset
    intro w hw
    exact ⟨hw.1, fun j => (evalRow w j).symm.trans (hw.2 j)⟩
  · obtain ⟨z',hz'⟩ := hp0
    let w := Sum.elim (z' ∘ (_root_.finSuccEquiv h).symm) ck
    have hzero : ∀ j, eval w (residual j) = 0 := by
      intro j
      cases j with
      | inl i => simp [residual, w, fiberResiduals]
      | inr i =>
        simp only [residual, w, fiberResiduals, Sum.elim_inr, eval_sub, eval_X, eval_C,
          Sum.elim_inl, Function.comp_apply, Equiv.symm_apply_apply, sub_eq_zero]
        exact hz'.2 i.val i.property
    refine ⟨_,hz'.1,fun j => ?_⟩
    have h0 := (map_weightedGraph_eq_zero_iff idx hidx residual w).mpr hzero
    exact (evalRow w j).trans (by simp only [F, h0, Polynomial.eval_zero])

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchAffineTarget
section


/-! # A good constant target for the cleared affine equations

Clear the affine displacement determinant in graph coordinates using
`xⱼ = z_(some j) / z_none`. Multiplying by `z_none` excludes the parameter boundary as
well. A single short constant target therefore gives the nonsingular Jacobian of the
actual affine rows on each generic deformation component through a retained point.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {I K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra K L]
  [Algebra T L] [IsScalarTower K T L] {m d D : ℕ}

/-- Polynomial on the graph obtained by clearing the affine determinant to degree `s`
and multiplying by the boundary coordinate. -/
noncomputable def affineChartException (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T)
    (s : ℕ) : MvPolynomial (Option (Fin m) ⊕ I) T :=
  X (.inl none) * clearedSubstitution (X (.inl none)) (fun i => X (.inl (some i))) s
    (affineDisplacementJacobian k t A)

/-- On any finite-parameter point of the graph the affine determinant is recovered
from the exceptional polynomial by a nonzero power of the boundary coordinate. -/
theorem aeval_affineChartException (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T)
    (s : ℕ) (hD : (affineDisplacementJacobian k t A).totalDegree ≤ s)
    (z : Option (Fin m) ⊕ I → L) (x : Fin m → L) (hx : ∀ i, x i * z (.inl none) = z (.inl (some i))) :
    aeval z (affineChartException k t A s) =
      z (.inl none) * (aeval x (affineDisplacementJacobian k t A) * z (.inl none)^s) := by
  rw [affineChartException, map_mul, aeval_X, eval_clearedSubstitution z x _ _
    (fun i => by simpa only [aeval_X] using hx i) _ hD, aeval_X]

private theorem graph_affine_exception (Y : I → MvPolynomial (Fin m) T) (k : Option (Fin m))
    (t : T) (A : Fin m → MvPolynomial (Fin m) T) (s : ℕ)
    (hD : (affineDisplacementJacobian k t A).totalDegree ≤ s) (hne : affineDisplacementJacobian k t A ≠ 0) :
    graphChartMap Y k (affineChartException k t A s) ≠ 0 := by
  let z := graphValues Y k
  let x := affineParameter m T
  let u := homogeneousParameters (Fin m) T
  have hu : u k ≠ 0 := by
    cases k with
    | none => exact one_ne_zero
    | some i => exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero i)
  have hfront : z (.inl none) ≠ 0 := div_ne_zero one_ne_zero hu
  have hx (i) : x i * z (.inl none) = z (.inl (some i)) := by
    change x i * (1 / u k) = x i / u k
    rw [one_div, div_eq_mul_inv]
  rw [← graphChartAlgHom_toRingHom]
  change aeval z _ ≠ 0
  rw [aeval_affineChartException _ _ _ _ hD z x hx]
  change _ * (aeval (affineParameter m T) _ * _) ≠ 0
  rw [eval_affineParameter]
  exact mul_ne_zero hfront (mul_ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hne) (pow_ne_zero _ hfront))

/-- A single bounded finite constant extension and target avoiding the boundary and
the singular locus of the original affine rows. The underlying row polynomial family
is obtained by clearing degree-one slices on the chart. -/
theorem exists_good_affine_target (E₀ : Type*) [Field E₀] [Fintype E₀] [Algebra E₀ K] [IsAlgClosed K]
    [Infinite T] [Algebra (Polynomial K) T] [IsScalarTower K (Polynomial K) T]
    [IsFractionRing (Polynomial K) T] (Y : I → MvPolynomial (Fin m) T) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) (A : Fin m → MvPolynomial (Fin m) K)
    (hD : 1 ≤ D) (hA : ∀ i, (A i).totalDegree ≤ D)
    (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T) (hψ : ∀ i, (ψ i).totalDegree ≤ 1) :
    let t := algebraMap (Polynomial K) T Polynomial.X
    let exc : MvPolynomial (Option (Fin m) ⊕ I) T :=
      affineChartException k t (fun i => map (algebraMap K T) (A i)) (m*(2*D))
    ∃ E : IntermediateField E₀ K, Finite E ∧ Nat.card E ≤ Fintype.card E₀ * max (displacementDegree m d D) 1 ∧
      ∃ (v : Fin m → E) (f : MvPolynomial (Fin m) T), eval (fun i => algebraMap K T (v i : K)) f ≠ 0 ∧
        ∃ q, graphChartMap Y k (aeval ψ f - exc*q) = 0 := by
  classical
  let t := algebraMap (Polynomial K) T Polynomial.X
  let A' (i) := map (algebraMap K T) (A i)
  let s := m*(2*D)
  let exc : MvPolynomial (Option (Fin m) ⊕ I) T := affineChartException k t A' s
  have hD' : (affineDisplacementJacobian k t A').totalDegree ≤ s :=
    affineDisplacementJacobian_degree k t A' hD (fun i => by
      simpa only [A', totalDegree, support_map_of_injective _ (algebraMap K T).injective] using hA i)
  have hn : graphChartMap Y k exc ≠ 0 :=
    graph_affine_exception Y k t A' s hD' (affineDisplacementJacobian_generic k A)
  have hdeg : exc.totalDegree ≤ s+1 := by
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X, Nat.add_comm]
    apply Nat.add_le_add_right
    simpa only [Nat.mul_one] using clearedSubstitution_degree (K := T) (σ := Option (Fin m) ⊕ I) (X (.inl none)) (fun i => X (.inl (some i)))
      (d := 1) (e := s) (by simp) (fun _ => by simp) (affineDisplacementJacobian k t A') hD'
  obtain ⟨f, hf, hfd, q, hq⟩ := graphChart_bad_locus Y k hY exc ψ hn hdeg
    (fun i => (hψ i).trans (by omega))
  obtain ⟨E, hE, hlo, hhi⟩ := exists_gridExtension E₀ K (displacementDegree m d D)
  let := Fintype.ofFinite E
  let inc := (algebraMap K T).comp E.subtype
  have hfdeg : f.totalDegree ≤ displacementDegree m d D := hfd
  obtain ⟨v, hv⟩ := exists_constants_avoiding inc (fun _ : Fin 1 => f) (fun _ => hf)
    (by simpa [← Nat.card_eq_fintype_card] using hfdeg.trans_lt hlo)
  exact ⟨E, hE, hhi, v, f, hv 0, q, hq⟩

/-- At a root on the good constant fiber the square system in the original affine
parameters has nonzero Jacobian. The chart point only needs the original field equations. -/
theorem good_affine_target_nonsingular [Infinite K] (Y : I → MvPolynomial (Fin m) K)
    (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T) (s : ℕ)
    (hD : (affineDisplacementJacobian k t A).totalDegree ≤ s)
    (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T)
    (f : MvPolynomial (Fin m) T) (q : MvPolynomial (Option (Fin m) ⊕ I) T)
    (he : graphChartMap (fun i => map (algebraMap K T) (Y i)) k
      (aeval ψ f - affineChartException k t A s * q) = 0)
    (z : Option (Fin m) ⊕ I → L)
    (hz : RingHom.ker (graphChartMap Y k) ≤ RingHom.ker (aeval (R := K) z).toRingHom)
    (v : Fin m → T) (hv : eval v f ≠ 0) (hψ : ∀ i, aeval z (ψ i) = algebraMap T L (v i)) :
    z (.inl none) ≠ 0 ∧
      let x := fun i => z (.inl (some i)) / z (.inl none)
      (∀ i, aeval x (affineRow k t A v i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv j (affineRow k t A v i))).det ≠ 0 := by
  have he' : aeval z (aeval ψ f - affineChartException k t A s * q) = 0 :=
    graphChart_kernel_baseChange Y k z hz he
  rw [map_sub, sub_eq_zero, map_mul, ← AlgHom.comp_apply (aeval z) (aeval ψ), comp_aeval, funext hψ] at he'
  have hf : aeval (fun i => algebraMap T L (v i)) f ≠ 0 := by
    change eval₂ (algebraMap T L) ((algebraMap T L) ∘ v) f ≠ 0
    rw [← eval_map, ← map_eval]
    exact (map_ne_zero_iff _ (algebraMap T L).injective).mpr hv
  rw [he', mul_ne_zero_iff] at hf
  have hn := hf.1
  rw [affineChartException, map_mul, aeval_X, mul_ne_zero_iff] at hn
  let x (i) := z (.inl (some i)) / z (.inl none)
  have hx (i) : x i * z (.inl none) = z (.inl (some i)) := div_mul_cancel₀ _ hn.1
  have h := hf.1
  rw [aeval_affineChartException k t A s hD z x hx, mul_ne_zero_iff, mul_ne_zero_iff] at h
  exact ⟨hn.1, fun hroot => nonsingular_affineRow k t A v x hroot h.2.1⟩

end Branch

end BorderVNP
end Computability
end OAI
end
