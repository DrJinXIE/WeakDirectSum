module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Data.Finset.Fin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Hom.PowersetCard
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Tactic.Ring
public import Lemmata.FockCircuits.Core
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Tactic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Tactic.GCongr
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finsupp.Weight
public import OAI.Fused.B0012
public import OAI.Compact.P002
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.LinearAlgebra.Dimension.Finite
public import OAI.Compact.P005
public import OAI.Fused.B0021
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.RingTheory.AdjoinRoot
public import OAI.Compact.P004
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.MvPolynomial.Eval
public import OAI.Compact.P007
public import Mathlib.Data.List.Perm.Basic
public import OAI.Fused.B0076x4
public import Mathlib.Data.List.FinRange
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import OAI.Compact.P013
public import OAI.Fused.B0104
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

-- CLEAN MODULE OAI.Compact.P010
section


-- ORIGINAL MODULE OAI.Fused.B0013x0
section


-- SOURCE OAI.Computability.VPVNP.ShiftedPairing
section
/-!
# The integral pairing for shifted crossing

Appendix B of *VP and VNP differ over every field* gives the coefficient of the
full fermionic contraction as a signed binomial determinant. In each sector of
fixed particle number, Cauchy–Binet expresses this determinant as a Gram matrix
of Pascal minors. A nonzero minor can only lower the energy of the intermediate
index. This proves that the pairing on the entire energy cutoff is unimodular.

Its integral inverse acts on the first operator index in both crossing terms.
The two factorization index sets can have different sizes, and each gives a
flattening rank bound after specialization to an arbitrary field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

section

open Set

variable {R I J K : Type*} [CommRing R] [LinearOrder I] [LinearOrder J] [LinearOrder K]

/-- Matrix of the size-`m` minors, with each index set in increasing order. -/
noncomputable def compound (m : ℕ) (A : Matrix I J R) :
    Matrix (powersetCard I m) (powersetCard J m) R :=
  fun s t ↦ (A.submatrix (powersetCard.ofFinEmbEquiv.symm s)
    (powersetCard.ofFinEmbEquiv.symm t)).det

/-- Transposition exchanges the two index sets of every minor. -/
theorem compound_transpose (m : ℕ) (A : Matrix I J R) :
    compound m A.transpose = (compound m A).transpose := by
  ext s t
  exact Matrix.det_transpose _

variable [Fintype I] [Fintype J] [Fintype K]

private theorem compound_eq_toMatrix (m : ℕ) (A : Matrix I J R) :
    compound m A = LinearMap.toMatrix ((Pi.basisFun R J).exteriorPower m)
      ((Pi.basisFun R I).exteriorPower m) (exteriorPower.map m A.mulVecLin) := by
  ext s t
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti]
  rw [← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext i j
  simp [Module.Basis.coord_apply, Pi.basisFun_apply]

/-- Cauchy–Binet over an arbitrary commutative ring. -/
theorem compound_mul (m : ℕ) (A : Matrix I J R) (B : Matrix J K R) :
    compound m (A * B) = compound m A * compound m B := by
  rw [compound_eq_toMatrix, compound_eq_toMatrix, compound_eq_toMatrix, Matrix.mulVecLin_mul,
    exteriorPower.map_comp, LinearMap.toMatrix_comp _ ((Pi.basisFun R J).exteriorPower m)]

end

/-- If an integer Pascal minor is nonzero, each selected column index is at
most the corresponding selected row index. -/
theorem pascalMinor_support {m n : ℕ} (r c : Fin m → Fin n)
    (hr : StrictMono r) (hc : StrictMono c)
    (hdet : Matrix.det (Matrix.of fun i j => ((r i).val.choose (c j).val : ℤ)) ≠ 0) :
    ∀ k, c k ≤ r k := by
  classical
  intro k
  by_contra! hbad
  apply hdet
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  simp only [Matrix.of_apply]
  suffices ∃ i, σ i ≤ k ∧ k ≤ i by
    obtain ⟨i, hrow, hcol⟩ := this
    have hlt : r (σ i) < c i :=
      (hr.monotone hrow).trans_lt (hbad.trans_le (hc.monotone hcol))
    have hzero : ((r (σ i)).val.choose (c i).val : ℤ) = 0 := by
      simp [Nat.choose_eq_zero_of_lt hlt]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, smul_zero]
  by_contra! hall
  have maps : Set.MapsTo σ.symm (Finset.Iic k : Finset (Fin m)) (Finset.Iio k) := by
    intro j hj
    apply Finset.mem_Iio.mpr
    apply hall (σ.symm j)
    simpa using (Finset.mem_Iic.mp hj)
  have hcard := Finset.card_le_card_of_injOn σ.symm maps σ.symm.injective.injOn
  simp at hcard

/-- Every principal minor of the integer Pascal matrix has determinant one. -/
theorem pascalMinor_diagonal {m n : ℕ} (r : Fin m → Fin n) (hr : StrictMono r) :
    Matrix.det (Matrix.of fun i j => ((r i).val.choose (r j).val : ℤ)) = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    have hij' : (r i).val < (r j).val := hr (show i < j from hij)
    simp [Nat.choose_eq_zero_of_lt hij']

open scoped BigOperators Matrix
open Set.powersetCard

/-- The matrix of binomial coefficients before taking exterior powers. -/
def pascalMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (i.val.choose j.val : ℤ)

/-- The Gram matrix of Pascal's triangle gives the contraction kernel. -/
theorem pascalGram (n : ℕ) (i j : Fin n) :
    (pascalMatrix n * (pascalMatrix n)ᵀ) i j = ((i.val + j.val).choose i.val : ℤ) := by
  change ∑ k : Fin n, (i.val.choose k.val : ℤ) * (j.val.choose k.val : ℤ) = _
  norm_cast
  rw [Fin.sum_univ_eq_sum_range (fun k => i.val.choose k * j.val.choose k), add_comm i.val j.val,
    Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ k ∈ Finset.range (i.val + 1), i.val.choose k * j.val.choose k := by
      refine (Finset.sum_subset (Finset.range_mono i.isLt) ?_).symm
      intro k _ hk
      rw [Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hk), zero_mul]
    _ = _ := Finset.sum_congr rfl fun k hk => by
      rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hk), mul_comm]

/-- A sector of Fock states with fixed occupation number and bounded doubled energy. -/
def doubledSectorEnergy {n m : ℕ} (I : Set.powersetCard (Fin n) m) : ℕ :=
  ∑ k : Fin m, (2 * (ofFinEmbEquiv.symm I k).val + 1)

/-- Doubling removes all half-integral mode energies in a fixed occupation sector. -/
theorem doubledSectorEnergy_eq {n m : ℕ} (I : Set.powersetCard (Fin n) m) :
    doubledSectorEnergy I = 2 * ∑ k : Fin m, (ofFinEmbEquiv.symm I k).val + m := by
  simp [doubledSectorEnergy, Finset.sum_add_distrib, Finset.mul_sum]

/-- For a pair of equally large, nonempty blocks the pole degree `L = h + h' - 1`
is an integer. The numerator in its doubled-energy formula is exactly even. -/
theorem sectorPoleDegree_eq {n m : ℕ} (I J : Set.powersetCard (Fin n) (m + 1)) :
    2 * ((doubledSectorEnergy I + doubledSectorEnergy J) / 2 - 1) + 2 =
      doubledSectorEnergy I + doubledSectorEnergy J := by
  rw [doubledSectorEnergy_eq, doubledSectorEnergy_eq]
  omega

/-- The states with exactly `m` occupied modes among the first `n` and doubled energy at most
`bound`. -/
abbrev EnergySector (n m bound : ℕ) :=
  {I : Set.powersetCard (Fin n) m // doubledSectorEnergy I ≤ bound}

private theorem sectorEnergy_le {n m : ℕ} {I J : Set.powersetCard (Fin n) m}
    (h : ∀ k, ofFinEmbEquiv.symm J k ≤ ofFinEmbEquiv.symm I k) :
    doubledSectorEnergy J ≤ doubledSectorEnergy I :=
  Finset.sum_le_sum fun k _ => by
    have hh : (ofFinEmbEquiv.symm J k).val ≤ (ofFinEmbEquiv.symm I k).val := h k
    omega

private theorem sectorEnergy_lt {n m : ℕ} {I J : Set.powersetCard (Fin n) m}
    (hne : J ≠ I) (h : ∀ k, ofFinEmbEquiv.symm J k ≤ ofFinEmbEquiv.symm I k) :
    doubledSectorEnergy J < doubledSectorEnergy I := by
  obtain ⟨k, hk⟩ : ∃ k, ofFinEmbEquiv.symm J k < ofFinEmbEquiv.symm I k := by
    by_contra! hall
    apply hne
    apply ofFinEmbEquiv.symm.injective
    ext k
    exact le_antisymm (h k) (hall k)
  apply Finset.sum_lt_sum
  · intro k _
    have hh : (ofFinEmbEquiv.symm J k).val ≤ (ofFinEmbEquiv.symm I k).val := h k
    omega
  · refine ⟨k, Finset.mem_univ _, ?_⟩
    change (ofFinEmbEquiv.symm J k).val < (ofFinEmbEquiv.symm I k).val at hk
    omega

/-- Pascal minors on the energy downset of a fixed occupation number. -/
noncomputable def sectorPascal (n m bound : ℕ) :
    Matrix (EnergySector n m bound) (EnergySector n m bound) ℤ :=
  (compound m (pascalMatrix n)).submatrix Subtype.val Subtype.val

private theorem pascalSupport {n m : ℕ} {I J : Set.powersetCard (Fin n) m}
    (h : compound m (pascalMatrix n) I J ≠ 0) :
    ∀ k, ofFinEmbEquiv.symm J k ≤ ofFinEmbEquiv.symm I k :=
  pascalMinor_support _ _ (ofFinEmbEquiv.symm I).strictMono (ofFinEmbEquiv.symm J).strictMono h

/-- No intermediate index outside the energy cutoff contributes to Cauchy–Binet. -/
theorem sectorPascal_gram (n m bound : ℕ) :
    (compound m (pascalMatrix n * (pascalMatrix n)ᵀ)).submatrix
        (fun I : EnergySector n m bound => I.val) Subtype.val =
      sectorPascal n m bound * (sectorPascal n m bound)ᵀ := by
  classical
  rw [compound_mul, compound_transpose]
  ext I J
  simp only [sectorPascal, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  let good := fun K : Set.powersetCard (Fin n) m => doubledSectorEnergy K ≤ bound
  rw [← Fintype.sum_subtype_add_sum_subtype good]
  suffices ∑ K : {K // ¬good K},
      compound m (pascalMatrix n) I.val K.val * compound m (pascalMatrix n) J.val K.val = 0 by
    rw [this, add_zero]
  apply Finset.sum_eq_zero
  intro K _
  have hzero : compound m (pascalMatrix n) I.val K.val = 0 := by
    by_contra hn
    exact K.property ((sectorEnergy_le (pascalSupport hn)).trans I.property)
  rw [hzero, zero_mul]

/-- The restricted matrix of Pascal minors has determinant one, including ties in energy. -/
theorem sectorPascal_det (n m bound : ℕ) : (sectorPascal n m bound).det = 1 := by
  classical
  let grade : EnergySector n m bound → ℕᵒᵈ := fun I => doubledSectorEnergy I.val
  have htri : (sectorPascal n m bound).BlockTriangular grade := by
    intro I J hlt
    by_contra hn
    exact (not_lt_of_ge (sectorEnergy_le (pascalSupport hn))) hlt
  have hblocks (k : ℕᵒᵈ) : (sectorPascal n m bound).toSquareBlock grade k = 1 := by
    ext I J
    rw [Matrix.one_apply]
    split_ifs with hIJ
    · subst J
      exact pascalMinor_diagonal _ (ofFinEmbEquiv.symm I.val.val).strictMono
    · by_contra hn
      have hne : J.val.val ≠ I.val.val :=
        fun heq => hIJ (Subtype.ext (Subtype.ext heq.symm))
      have hlt := sectorEnergy_lt hne (pascalSupport hn)
      have heq : doubledSectorEnergy I.val.val = doubledSectorEnergy J.val.val :=
        I.property.trans J.property.symm
      omega
  simp [htri.det, hblocks]

/-- The sign of a full matching in the order of the fermionic fields of Appendix B. -/
def crossingRowSign {n m : ℕ} (I : Set.powersetCard (Fin n) m) : ℤ :=
  (-1) ^ (m.choose 2 + ∑ k : Fin m, (ofFinEmbEquiv.symm I k).val)

/-- The signed determinant of the full-contraction coefficients in equation (B.1),
restricted to an energy sector. -/
noncomputable def sectorPairing (n m bound : ℕ) :
    Matrix (EnergySector n m bound) (EnergySector n m bound) ℤ :=
  fun I J => crossingRowSign I.val *
    (compound m (fun i j : Fin n => ((i.val + j.val).choose i.val : ℤ))) I.val J.val

/-- Equation (B.1)'s integral pairing in each fixed-cardinality sector is unimodular. -/
theorem sectorPairing_isUnit (n m bound : ℕ) : IsUnit (sectorPairing n m bound) := by
  classical
  have hgram : (fun i j : Fin n => ((i.val + j.val).choose i.val : ℤ)) =
      pascalMatrix n * (pascalMatrix n)ᵀ := by
    ext i j
    exact (pascalGram n i j).symm
  have hfactor : sectorPairing n m bound =
      Matrix.diagonal (fun I : EnergySector n m bound => crossingRowSign I.val) *
        (sectorPascal n m bound * (sectorPascal n m bound)ᵀ) := by
    rw [← sectorPascal_gram]
    ext I J
    rw [Matrix.diagonal_mul]
    simp only [sectorPairing, hgram, Matrix.submatrix_apply]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [hfactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, sectorPascal_det,
    Matrix.det_diagonal, one_mul, mul_one]
  exact IsUnit.prod_univ_iff.mpr fun I => isUnit_one.neg.pow _

/-- The pairing on all nonempty states uses the positive particle-number sectors as blocks. -/
noncomputable def crossingPairing (n bound : ℕ) :
    Matrix (Σ m : Fin n, EnergySector n (m.val + 1) bound)
      (Σ m : Fin n, EnergySector n (m.val + 1) bound) ℤ :=
  Matrix.blockDiagonal' fun m => sectorPairing n (m.val + 1) bound

/-- The simultaneous pairing on every nonempty state under the energy cutoff has
an integral inverse. -/
theorem crossingPairing_isUnit (n bound : ℕ) : IsUnit (crossingPairing n bound) :=
  (Pi.isUnit_iff.mpr fun m : Fin n => sectorPairing_isUnit n (m.val + 1) bound).map
    (Matrix.blockDiagonal'RingHom (fun m : Fin n => EnergySector n (m.val + 1) bound) ℤ)

/-- Enumerating the modes in increasing order preserves the total doubled energy. -/
theorem doubledSectorEnergy_eq_sum {n m : ℕ} (I : Set.powersetCard (Fin n) m) :
    doubledSectorEnergy I = ∑ i ∈ I.val, (2 * i.val + 1) := by
  have hc : I.val.card = m := I.prop
  calc
    doubledSectorEnergy I =
        ∑ i ∈ Finset.univ.map (I.val.orderEmbOfFin hc).toEmbedding, (2 * i.val + 1) := by
      rw [Finset.sum_map]
      rfl
    _ = _ := by rw [Finset.map_orderEmbOfFin_univ I.val hc]

/-- A nonvacuum fermionic state in the energy ball of doubled radius `B`. -/
abbrev BoundedState (B : ℕ) :=
  {S : Finset ℕ // S.Nonempty ∧ ∑ i ∈ S, (2 * i + 1) ≤ B}

def sectorState {B : ℕ} (s : Σ m : Fin B, EnergySector B (m.val + 1) B) :
    BoundedState B := by
  rcases s with ⟨m, I, hI⟩
  refine ⟨I.val.map Fin.valEmbedding, Finset.card_pos.mp ?_, ?_⟩
  · rw [Finset.card_map, I.prop]
    omega
  · rw [Finset.sum_map]
    exact (doubledSectorEnergy_eq_sum I ▸ hI)

theorem sectorState_injective (B : ℕ) : Function.Injective (@sectorState B) := by
  rintro ⟨m, I, hI⟩ ⟨k, J, hJ⟩ h
  have hval : I.val = J.val := Finset.map_injective Fin.valEmbedding (congrArg Subtype.val h)
  have hmk : m = k := Fin.ext (by simpa [I.prop, J.prop] using congrArg Finset.card hval)
  subst k
  have hIJ : I = J := Subtype.ext hval
  subst J
  rfl

theorem sectorState_surjective (B : ℕ) : Function.Surjective (@sectorState B) := by
  rintro ⟨S, hS, hEnergy⟩
  have hmode (i : ℕ) (hi : i ∈ S) : i < B := by
    have hle := Finset.single_le_sum (f := fun j => 2 * j + 1) (fun _ _ => Nat.zero_le _) hi
    omega
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  have hcard : S.card ≤ B := by
    simpa using (Finset.card_le_univ (S.attachFin hmode))
  let m : Fin B := ⟨S.card - 1, by omega⟩
  let I : Set.powersetCard (Fin B) (m.val + 1) := ⟨S.attachFin hmode, by
    change (S.attachFin hmode).card = S.card - 1 + 1
    rw [Finset.card_attachFin]
    omega⟩
  have hI : doubledSectorEnergy I ≤ B := by
    rw [doubledSectorEnergy_eq_sum]
    change ∑ i ∈ S.attachFin hmode, (2 * i.val + 1) ≤ B
    have h := Finset.sum_map (S.attachFin hmode) Fin.valEmbedding (fun i : ℕ => 2 * i + 1)
    rw [Finset.map_valEmbedding_attachFin] at h
    exact h ▸ hEnergy
  exact ⟨⟨m, I, hI⟩, Subtype.ext (Finset.map_valEmbedding_attachFin hmode)⟩

/-- Decompose the energy-bounded nonvacuum states into blocks by occupation number. -/
noncomputable def boundedStateEquivSectors (B : ℕ) :
    BoundedState B ≃ (Σ m : Fin B, EnergySector B (m.val + 1) B) :=
  (Equiv.ofBijective sectorState ⟨sectorState_injective B, sectorState_surjective B⟩).symm

@[simp]
theorem boundedStateEquivSectors_symm_val {B : ℕ}
    (s : Σ m : Fin B, EnergySector B (m.val + 1) B) :
    ((boundedStateEquivSectors B).symm s).val = s.2.val.val.map Fin.valEmbedding := by
  cases s with | mk m I => cases I; rfl

theorem boundedStateEquivSectors_modes {B : ℕ} (S : BoundedState B) :
    ((boundedStateEquivSectors B S).2.val.val.map Fin.valEmbedding) = S.val := by
  rw [← boundedStateEquivSectors_symm_val, Equiv.symm_apply_apply]

theorem boundedStateEquivSectors_card {B : ℕ} (S : BoundedState B) :
    (boundedStateEquivSectors B S).1.val + 1 = S.val.card := by
  rw [← boundedStateEquivSectors_modes S, Finset.card_map]
  exact (boundedStateEquivSectors B S).2.val.prop.symm

noncomputable instance (B : ℕ) : Fintype (BoundedState B) :=
  Fintype.ofEquiv _ (boundedStateEquivSectors B).symm

/-- The full integral pairing on the nonempty finite subsets of natural modes of
doubled energy at most `B`. -/
noncomputable def boundedStatePairing (B : ℕ) : Matrix (BoundedState B) (BoundedState B) ℤ :=
  Matrix.reindexRingEquiv ℤ (boundedStateEquivSectors B).symm (crossingPairing B B)

/-- An integral inverse exists for every energy cutoff in the infinite-mode indexing. -/
theorem boundedStatePairing_isUnit (B : ℕ) : IsUnit (boundedStatePairing B) :=
  (crossingPairing_isUnit B B).map (Matrix.reindexRingEquiv ℤ (boundedStateEquivSectors B).symm)

private theorem sectorNaturalModes {B m : ℕ} (I : EnergySector B m B) {S : Finset ℕ}
    (hS : I.val.val.map Fin.valEmbedding = S) (hc : S.card = m) :
    (fun k : Fin m => (ofFinEmbEquiv.symm I.val k).val) = S.orderEmbOfFin hc := by
  refine Finset.orderEmbOfFin_unique hc (fun k => ?_) ?_
  · rw [← hS]
    apply Finset.mem_map.mpr
    refine ⟨ofFinEmbEquiv.symm I.val k, ?_, rfl⟩
    exact (mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mp ⟨k, rfl⟩
  · exact fun a b hab => (ofFinEmbEquiv.symm I.val).strictMono hab

/-- On states with different occupation numbers the full-contraction pairing vanishes. -/
theorem boundedStatePairing_eq_zero_of_card_ne {B : ℕ} (S T : BoundedState B)
    (h : S.val.card ≠ T.val.card) : boundedStatePairing B S T = 0 := by
  have hne : (boundedStateEquivSectors B S).1 ≠ (boundedStateEquivSectors B T).1 := by
    intro heq
    exact h (by rw [← boundedStateEquivSectors_card S, ← boundedStateEquivSectors_card T, heq])
  change crossingPairing B B (boundedStateEquivSectors B S) (boundedStateEquivSectors B T) = 0
  exact Matrix.blockDiagonal'_apply_ne _ _ _ hne

/-- In the natural-mode indexing, the integral pairing is the signed determinant
of the binomial contraction kernel, in increasing order on both lists. -/
theorem boundedStatePairing_eq_det {B m : ℕ} (S T : BoundedState B)
    (hS : S.val.card = m) (hT : T.val.card = m) :
    boundedStatePairing B S T =
      (-1 : ℤ) ^ (m.choose 2 + ∑ i : Fin m, S.val.orderEmbOfFin hS i) *
        Matrix.det (Matrix.of fun i j : Fin m =>
          ((S.val.orderEmbOfFin hS i + T.val.orderEmbOfFin hT j).choose
            (S.val.orderEmbOfFin hS i) : ℤ)) := by
  have hSM := boundedStateEquivSectors_modes S
  have hTM := boundedStateEquivSectors_modes T
  have hSC := (boundedStateEquivSectors_card S).trans hS
  have hTC := (boundedStateEquivSectors_card T).trans hT
  change crossingPairing B B (boundedStateEquivSectors B S) (boundedStateEquivSectors B T) = _
  generalize (boundedStateEquivSectors B S) = u at *
  generalize (boundedStateEquivSectors B T) = v at *
  obtain ⟨a, I⟩ := u
  obtain ⟨b, J⟩ := v
  have hab : a = b := Fin.ext (by simpa using hSC.trans hTC.symm)
  subst b
  change a.val + 1 = m at hSC
  cases hSC
  have hr := sectorNaturalModes I hSM hS
  have hc := sectorNaturalModes J hTM hT
  rw [crossingPairing, Matrix.blockDiagonal'_apply_eq]
  change (-1 : ℤ) ^ ((a.val + 1).choose 2 + ∑ i : Fin (a.val + 1),
      (ofFinEmbEquiv.symm I.val i).val) *
        Matrix.det (Matrix.of fun i j : Fin (a.val + 1) =>
          (((ofFinEmbEquiv.symm I.val i).val + (ofFinEmbEquiv.symm J.val j).val).choose
            (ofFinEmbEquiv.symm I.val i).val : ℤ)) = _
  simp_rw [← hr, ← hc]

private theorem mixFactors {I K : Type*} [Fintype I] [Fintype K]
    (w : I → ℤ) (f : K → I → ℤ) (g : K → ℤ) :
    ∑ k, (∑ i, w i * f k i) * g k = ∑ i, w i * ∑ k, f k i * g k := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Apply the inverse of the integral pairing on the first index in both crossing
families. This preserves the original two index sets of factors. -/
theorem normalizeCrossing {X Y K L : Type*}
    [Fintype X] [DecidableEq X] [DecidableEq Y] [Fintype K] [Fintype L]
    (a b : K → X → Y → ℤ) (c d : L → X → Y → ℤ)
    (G : Matrix X X ℤ) (hG : IsUnit G)
    (h : ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α
      = G i j * (if α = β then 1 else 0)) :
    ∃ (a' : K → X → Y → ℤ) (c' : L → X → Y → ℤ),
      ∀ i j α β, ∑ k, a' k i α * b k j β + ∑ l, c' l i β * d l j α
        = (if i = j then 1 else 0) * (if α = β then 1 else 0) := by
  obtain ⟨u, rfl⟩ := hG
  let H : Matrix X X ℤ := ↑u⁻¹
  refine ⟨fun k i α => ∑ t, H i t * a k t α, fun l i β => ∑ t, H i t * c l t β, ?_⟩
  intro i j α β
  rw [mixFactors (H i) (fun k t => a k t α) (fun k => b k j β),
      mixFactors (H i) (fun l t => c l t β) (fun l => d l j α)]
  simp_rw [← Finset.sum_add_distrib, ← mul_add, h, ← mul_assoc, ← Finset.sum_mul]
  have hHG : H * (u : Matrix X X ℤ) = 1 := Units.inv_mul u
  exact congrArg (fun v : ℤ => v * (if α = β then 1 else 0))
    (by simpa only [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hHG i) j)

/-- Integral coefficients of a tensor flattened on one crossing cut. -/
def crossingMatrix {X Y K : Type*} [Fintype K] (a b : K → X → Y → ℤ) :
    Matrix (X × Y) (X × Y) ℤ :=
  Matrix.of fun i j => ∑ k, a k i.1 i.2 * b k j.1 j.2

/-- Reducing the chosen integral flattening to any field preserves its bound
by the number of intermediate coordinates, including in characteristic two. -/
theorem crossingMatrix_rank_cast {X Y K : Type*} [Fintype X] [Fintype Y] [Fintype K]
    (a b : K → X → Y → ℤ) (F : Type*) [Field F] :
    ((crossingMatrix a b).map (Int.castRingHom F)).rank ≤ Fintype.card K := by
  let A : Matrix (X × Y) K F := Matrix.of fun i k => (a k i.1 i.2 : F)
  let B : Matrix K (X × Y) F := Matrix.of fun k j => (b k j.1 j.2 : F)
  have h : (crossingMatrix a b).map (Int.castRingHom F) = A * B := by
    ext i j
    simp [crossingMatrix, A, B, Matrix.mul_apply]
  exact h ▸ (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

/-- Both flattenings and their two different bounds specialize simultaneously.
The swapped second coordinates display the opposite cut of the second summand. -/
theorem crossingRanks_overField {X Y K L : Type*} [Fintype X] [Fintype Y]
    [Fintype K] [Fintype L] [DecidableEq X] [DecidableEq Y]
    (a b : K → X → Y → ℤ) (c d : L → X → Y → ℤ)
    (h : ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α
      = (if i = j then 1 else 0) * (if α = β then 1 else 0)) (F : Type*) [Field F] :
    let P := (crossingMatrix a b).map (Int.castRingHom F)
    let Q := (crossingMatrix c d).map (Int.castRingHom F)
    (∀ i j α β, P (i, α) (j, β) + Q (i, β) (j, α) =
      (if i = j then 1 else 0) * (if α = β then 1 else 0)) ∧
      P.rank ≤ Fintype.card K ∧ Q.rank ≤ Fintype.card L := by
  refine ⟨?_, crossingMatrix_rank_cast a b F, crossingMatrix_rank_cast c d F⟩
  intro i j α β
  simpa only [crossingMatrix, Matrix.map_apply, Matrix.of_apply, map_add, map_mul,
    apply_ite (Int.castRingHom F), map_one, map_zero] using
    congrArg (Int.castRingHom F) (h i j α β)

end Crossing

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RankMinors
section
/-!
# Support of maximal minors

Appendix D.2 of *VP and VNP differ over every field* uses the fact that the
nonzero minors of order equal to the rank have independently chosen row and
column bases. All minors of larger order vanish.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RankQuery

open Set
open Set.powersetCard
open VPVNP.Crossing

variable {K : Type*} [Field K] {n m q : ℕ}

private theorem det_submatrix_ne_zero_iff (M : Matrix (Fin n) (Fin m) K)
    (hq : M.rank = q) (rows : Fin q → Fin n) (cols : Fin q → Fin m) :
    (M.submatrix rows cols).det ≠ 0 ↔
      LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols) := by
  let restrict := LinearMap.funLeft K K cols
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
      LinearIndependent.of_comp (LinearMap.funLeft K K rows)
        (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
  · rintro ⟨hrows, hcols⟩
    -- The selected rows span the whole row space before restriction to the columns.
    have hspan : Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (range_comp_subset_range ..)
      · rw [← M.rank_eq_finrank_span_row, hq]
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
    -- Restricting both equal spaces to the selected columns preserves equality.
    have hrank : (M.submatrix rows cols).rank = (M.submatrix id cols).rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      have hs := congrArg (Submodule.map restrict) hspan
      rw [Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] at hs
      exact congrArg (fun S : Submodule K (Fin q → K) => Module.finrank K S) hs
    have hfull : (M.submatrix rows cols).rank = Fintype.card (Fin q) := by
      rw [hrank, Matrix.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
    have h : LinearIndependent K (M.submatrix rows cols).row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp h)).ne_zero

/-- At the rank of the matrix, the nonzero minors are precisely the pairs of
independent row and column selections. -/
theorem compound_ne_zero_iff (M : Matrix (Fin n) (Fin m) K) (hq : M.rank = q)
    (I : powersetCard (Fin n) q) (J : powersetCard (Fin m) q) :
    compound q M I J ≠ 0 ↔
      LinearIndependent K (fun i : I.val => M.row i.val) ∧
      LinearIndependent K (fun j : J.val => M.col j.val) := by
  rw [compound, det_submatrix_ne_zero_iff M hq]
  apply and_congr
  · exact linearIndependent_equiv (R := K) (f := fun i : I.val => M.row i.val)
      (orderIsoOfFin I).toEquiv
  · exact linearIndependent_equiv (R := K) (f := fun j : J.val => M.col j.val)
      (orderIsoOfFin J).toEquiv

/-- Every minor of order strictly greater than the matrix rank vanishes. -/
theorem compound_eq_zero_of_rank_lt (M : Matrix (Fin n) (Fin m) K) (hq : M.rank < q)
    (I : powersetCard (Fin n) q) (J : powersetCard (Fin m) q) : compound q M I J = 0 := by
  by_contra h
  let rows := ofFinEmbEquiv.symm I
  let cols := ofFinEmbEquiv.symm J
  have hrank : (M.submatrix rows cols).rank = Fintype.card (Fin q) :=
    (Matrix.linearIndependent_rows_of_det_ne_zero
    (show (M.submatrix rows cols).det ≠ 0 from h)).rank_matrix
  have hle := M.rank_submatrix_le rows cols
  rw [hrank, Fintype.card_fin] at hle
  exact hq.not_ge hle

end RankQuery

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ShiftedFactorization
section
/-!
# The two energy cutoffs in the shifted crossing

Appendix B of *VP and VNP differ over every field* extracts `[z^(-s-1) w^s]`
from a product of two normally ordered fermionic fields times `(z-w)^L`.
On the exterior basis of occupation states in the first `N` modes, the two orders
of the product give different finite matrix factorizations over the integers.
All energy variables are doubled to keep track of the half-integral mode energies.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

variable {N : ℕ}

/-- An exterior basis state specified by the occupied modes among the first `N` modes. -/
abbrev Occupation (N : ℕ) := Finset (Fin N)

/-- Twice the energy of an occupation state, obtained by summing `2 * r + 1` over its occupied
modes. -/
def doubledEnergy (input : Occupation N) : ℤ := ∑ r ∈ input, (2 * (r.val : ℤ) + 1)

/-- One creation or annihilation term in a divided derivative of a fermionic field on the first
`N` modes. -/
structure FieldTerm (N : ℕ) where
  /-- The mode whose occupation is changed by this field term. -/
  mode : Fin N
  /-- Selects creation when true and annihilation when false. -/
  create : Bool
  /-- The order of the divided derivative applied to this field term. -/
  derivative : ℕ

namespace FieldTerm

/-- Laurent exponent after the divided derivative. -/
def exponent (f : FieldTerm N) : ℤ :=
  (if f.create then (f.mode.val : ℤ) else -f.mode.val - 1) - f.derivative

/-- The doubled source weight `2 * derivative + 1` contributed by this field term. -/
def weight (f : FieldTerm N) : ℤ := 2 * (f.derivative : ℤ) + 1

/-- The integer coefficient of the divided derivative on the chosen mode, including the sign
from differentiating an annihilation term. -/
def derivativeCoefficient (f : FieldTerm N) : ℤ :=
  if f.create then f.mode.val.choose f.derivative else
    (-1) ^ f.derivative * ((f.mode.val + f.derivative).choose f.derivative : ℤ)

/-- The signed exterior creation or deletion, with the divided derivative coefficient. -/
def matrix (f : FieldTerm N) : Matrix (Occupation N) (Occupation N) ℤ := fun out input =>
  let scalar := f.derivativeCoefficient *
    (-1 : ℤ)^((input.filter (· < f.mode)).card)
  if f.create then
    if f.mode ∉ input ∧ out = insert f.mode input then scalar else 0
  else
    if f.mode ∈ input ∧ out = input.erase f.mode then scalar else 0

end FieldTerm

private def Shifted (A : Matrix (Occupation N) (Occupation N) ℤ) (t : ℤ) : Prop :=
  ∀ out input, A out input ≠ 0 → doubledEnergy out = doubledEnergy input + t

private theorem shifted_term (f : FieldTerm N) : Shifted f.matrix (2*f.exponent+f.weight) := by
  intro out input hn
  cases hc : f.create with
  | false =>
    have h : f.mode ∈ input ∧ out = input.erase f.mode := by
      by_contra h
      exact hn (by simp [FieldTerm.matrix, hc, h])
    obtain ⟨hm, rfl⟩ := h
    have he := Finset.sum_erase_add input (fun r : Fin N => 2 * (r.val : ℤ) + 1) hm
    simp [doubledEnergy, FieldTerm.exponent, FieldTerm.weight, hc]
    omega
  | true =>
    have h : f.mode ∉ input ∧ out = insert f.mode input := by
      by_contra h
      exact hn (by simp [FieldTerm.matrix, hc, h])
    obtain ⟨hm, rfl⟩ := h
    simp [doubledEnergy, FieldTerm.exponent, FieldTerm.weight, hc, Finset.sum_insert hm]
    omega

private theorem shifted_mul {A B : Matrix (Occupation N) (Occupation N) ℤ} {r s : ℤ}
    (ha : Shifted A r) (hb : Shifted B s) : Shifted (A * B) (r+s) := by
  intro out input hn
  by_contra he
  apply hn
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hak : A out k = 0
  · simp [hak]
  by_cases hbk : B k input = 0
  · simp [hbk]
  exact False.elim <| he (by have := ha _ _ hak; have := hb _ _ hbk; omega)

private theorem shifted_word (l : List (FieldTerm N)) :
    Shifted (l.map FieldTerm.matrix).prod ((l.map (fun f => 2*f.exponent+f.weight)).sum) := by
  induction l with
  | nil =>
    intro out input hn
    by_cases h : out = input
    · simp [h]
    · exact False.elim (hn (by simp [h]))
  | cons f l ih => simpa using shifted_mul (shifted_term f) ih

/-- Move creations left and deletions right, preserving the order within each group. -/
def normalOrder (l : List (FieldTerm N)) : List (FieldTerm N) :=
  l.filter FieldTerm.create ++ l.filter (fun f => !f.create)

private theorem normalOrder_sum (l : List (FieldTerm N)) (a : FieldTerm N → ℤ) :
    ((normalOrder l).map a).sum = (l.map a).sum := by
  simp only [normalOrder, List.map_append, List.sum_append]
  induction l with
  | nil => simp
  | cons f l ih =>
    cases h : f.create <;> simp [h, add_assoc, add_left_comm, ih]

private theorem sum_delta (l : List (FieldTerm N)) :
    (l.map (fun f => 2*f.exponent+f.weight)).sum =
      2 * (l.map FieldTerm.exponent).sum + (l.map FieldTerm.weight).sum := by
  induction l with
  | nil => simp
  | cons f l ih => simp [ih]; omega

/-- The permutation and derivative weights affect the values of entries, while
every supported entry changes energy by the exponent plus the source weight. -/
theorem normal_word_homogeneous (l : List (FieldTerm N)) (scalar : ℤ)
    (out input : Occupation N)
    (hn : scalar * ((normalOrder l).map FieldTerm.matrix).prod out input ≠ 0) :
    doubledEnergy out = doubledEnergy input +
      2 * (l.map FieldTerm.exponent).sum + (l.map FieldTerm.weight).sum := by
  have hm : ((normalOrder l).map FieldTerm.matrix).prod out input ≠ 0 := by
    intro hz
    simp [hz] at hn
  have hs := shifted_word (normalOrder l) out input hm
  rw [normalOrder_sum, sum_delta] at hs
  omega

/-- A coefficient of a sum of normally ordered words with the same source
weight is homogeneous on the exterior basis. -/
theorem normal_coefficient_homogeneous {A : Type*} [Fintype A]
    (words : A → List (FieldTerm N)) (scalar : A → ℤ) (b h : ℤ)
    (hw : ∀ k, ((words k).map FieldTerm.weight).sum = h)
    (out input : Occupation N)
    (hn : (∑ k : A, if ((words k).map FieldTerm.exponent).sum = b then
      scalar k * ((normalOrder (words k)).map FieldTerm.matrix).prod out input else 0) ≠ 0) :
    doubledEnergy out = doubledEnergy input + 2*b + h := by
  by_contra he
  apply hn
  apply Finset.sum_eq_zero
  intro k _
  split
  next hb =>
    by_contra hk
    exact he (by simpa [hb, hw] using normal_word_homogeneous (words k) (scalar k) out input hk)
  next => rfl

/-- Exponent of the normal-ordering sign: each deletion crosses the creations to
its right. -/
def normalInversions : List (FieldTerm N) → ℕ
  | [] => 0
  | f :: l => (if f.create then 0 else (l.filter FieldTerm.create).length) + normalInversions l

def fieldWord {m : ℕ} (D : Fin m → ℕ) (k : Fin m → Bool × Fin N) :
    List (FieldTerm N) :=
  List.ofFn fun a => ⟨(k a).2, (k a).1, D a⟩

/-- Coefficient of the normally ordered product of the divided derivatives of
orders `D 0, …, D (m-1)`, truncating the modes to `Fin N`. -/
def normalBlock {m : ℕ} (D : Fin m → ℕ) (b : ℤ) :
    Matrix (Occupation N) (Occupation N) ℤ := fun out input =>
  ∑ k : Fin m → Bool × Fin N, let l := fieldWord D k
    if (l.map FieldTerm.exponent).sum = b then
      (-1 : ℤ)^(normalInversions l) * ((normalOrder l).map FieldTerm.matrix).prod out input
    else 0

/-- The coefficient `[z^b] Y_D` changes doubled energy by precisely
`2b + ∑ᵢ(2Dᵢ+1)` whenever its matrix entry is nonzero. -/
theorem normalBlock_homogeneous {m : ℕ} (D : Fin m → ℕ) (b : ℤ)
    (out input : Occupation N) (hn : normalBlock D b out input ≠ 0) :
    doubledEnergy out = doubledEnergy input + 2*b + ∑ j, (2*(D j : ℤ)+1) := by
  apply normal_coefficient_homogeneous (fieldWord D) (fun k => (-1 : ℤ)^normalInversions (fieldWord D k))
    b (∑ j, (2*(D j : ℤ)+1)) _ out input hn
  intro k
  simp [fieldWord, List.map_ofFn, List.sum_ofFn, FieldTerm.weight, Function.comp_def]

variable {S I J : Type*} [Fintype S] (energy : S → ℤ)

/-- A coefficient of exponent `b` for a block of doubled energy `h` changes doubled
energy by `2*b+h`. -/
def ModeHomogeneous (h : ℤ) (Y : ℤ → Matrix S S ℤ) : Prop :=
  ∀ b out input, Y b out input ≠ 0 → energy out = energy input + 2 * b + h

/-- The states whose specified energy is at most `E`. -/
abbrev Cutoff (E : ℤ) := {p : S // energy p ≤ E}

/-- The coefficient of `z^(L-a) w^a` in `(z-w)^L`. -/
def multiplier (L a : ℕ) : ℤ := (-1) ^ a * L.choose a

/-- The power `-s - 1 - L + a` required from the first field after choosing `z^(L-a) * w^a` in
the multiplier. -/
def firstExponent (L : ℕ) (s : ℤ) (a : Fin (L+1)) : ℤ := -s - 1 - L + a.val

/-- The power `s - a` required from the second field after choosing the term of degree `a` in
`w` in the multiplier. -/
def secondExponent (s : ℤ) {L : ℕ} (a : Fin (L+1)) : ℤ := s - a.val

/-- Expanding the polynomial multiplier into individual signed binomial weights. -/
theorem multiplier_expansion (z w : ℤ) (L : ℕ) :
    (z - w)^L = ∑ a : Fin (L+1), multiplier L a.val * z^(L-a.val) * w^a.val := by
  rw [sub_eq_add_neg, add_comm, add_pow, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro a _
  simp only [multiplier, neg_eq_neg_one_mul w, mul_pow]
  ring

/-- Number of coordinates in either finite factorization. -/
theorem coordinateCount (L : ℕ) (B : ℤ) :
    Fintype.card (Fin (L+1) × Cutoff energy B) = (L+1) * Fintype.card (Cutoff energy B) := by
  simp

private theorem sum_restrict {B : ℤ} (f : S → ℤ)
    (hf : ∀ x, B < energy x → f x = 0) :
    ∑ x : S, f x = ∑ x : Cutoff energy B, f x.val := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun x : S => energy x ≤ B)
    (by simp) f]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x _ hx
  apply hf
  simpa using hx

/-- Two factorizations of the signed coefficient, with an integral factor on each side
of the two respective cuts. The finite coordinate types include the binomial index
and the intermediate occupation state. -/
def HasShiftedFactorizations (H E s : ℤ) (m L : ℕ)
    (X : I → ℤ → Matrix S S ℤ) (Y : J → ℤ → Matrix S S ℤ) : Prop :=
    ∃ (p : Fin (L+1) × Cutoff energy (E+H+2*s) → I → Cutoff energy E → ℤ)
      (q : Fin (L+1) × Cutoff energy (E+H+2*s) → J → Cutoff energy E → ℤ)
      (r : Fin (L+1) × Cutoff energy (E+H-2*s) → I → Cutoff energy E → ℤ)
      (t : Fin (L+1) × Cutoff energy (E+H-2*s) → J → Cutoff energy E → ℤ),
    ∀ (i : I) (j : J) (out input : Cutoff energy E),
      (∑ a : Fin (L+1), multiplier L a.val *
        ((X i (firstExponent L s a) * Y j (secondExponent s a)) out.val input.val -
          (-1 : ℤ)^(m*m) *
            (Y j (secondExponent s a) * X i (firstExponent L s a)) out.val input.val)) =
        (∑ v, p v i out * q v j input) + ∑ v, r v i input * t v j out

/-- For `[z^(-s-1) w^s]`, the first product has the intermediate bound
`E+H+2*s` in doubled energy, and the reversed product has `E+H-2*s`.
The two product-coordinate types display both exact integer factorizations. -/
theorem shiftedBlockFactorization (h h' H E s : ℤ) (m L : ℕ)
    (hL : 2 * (L : ℤ) = h + h' - 2) (hh : h ≤ H) (hh' : h' ≤ H)
    (X : I → ℤ → Matrix S S ℤ) (Y : J → ℤ → Matrix S S ℤ)
    (hX : ∀ i, ModeHomogeneous energy h (X i))
    (hY : ∀ j, ModeHomogeneous energy h' (Y j)) :
    HasShiftedFactorizations energy H E s m L X Y := by
  classical
  refine ⟨fun v i out => multiplier L v.1.val * X i (firstExponent L s v.1) out.val v.2.val,
    fun v j input => Y j (secondExponent s v.1) v.2.val input.val,
    fun v i input => -(multiplier L v.1.val * (-1 : ℤ)^(m*m)) *
      X i (firstExponent L s v.1) v.2.val input.val,
    fun v j out => Y j (secondExponent s v.1) out.val v.2.val, ?_⟩
  intro i j out input
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hf {x : S} (hx : E+H+2*s < energy x) :
      Y j (secondExponent s a) x input.val = 0 := by
    by_contra hn
    have := hY j _ _ _ hn
    have := input.property
    simp only [secondExponent] at *
    omega
  have hr {x : S} (hx : E+H-2*s < energy x) :
      X i (firstExponent L s a) x input.val = 0 := by
    by_contra hn
    have := hX i _ _ _ hn
    have := input.property
    have := a.isLt
    simp only [firstExponent] at *
    omega
  rw [Matrix.mul_apply, Matrix.mul_apply, mul_sub,
    ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  rw [sum_restrict energy _ (fun x hx => by rw [hf hx]; ring),
    sum_restrict energy _ (fun x hx => by rw [hr hx]; ring),
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

/-- Apply the two distinct finite cut factorizations directly to the signed coefficient
of the concrete normally ordered field products. The two lists of derivative orders
have the same length and their doubled source energies are constant in this block. -/
theorem normalBlock_factorization (N m L : ℕ) (h h' H E s : ℤ)
    (D : I → Fin m → ℕ) (D' : J → Fin m → ℕ)
    (hD : ∀ i, (∑ a, (2*(D i a : ℤ)+1)) = h)
    (hD' : ∀ j, (∑ a, (2*(D' j a : ℤ)+1)) = h')
    (hL : 2 * (L : ℤ) = h + h' - 2) (hh : h ≤ H) (hh' : h' ≤ H) :
    HasShiftedFactorizations (doubledEnergy (N := N)) H E s m L
      (fun i => normalBlock (D i)) (fun j => normalBlock (D' j)) := by
  apply shiftedBlockFactorization _ h h' _ _ _ _ _ hL hh hh'
  · intro i b out input hn
    simpa only [hD i] using normalBlock_homogeneous (D i) b out input hn
  · intro j b out input hn
    simpa only [hD' j] using normalBlock_homogeneous (D' j) b out input hn

/-- Integer rank factorizations give the same bound after passage to any field. -/
theorem factorization_rank {R X Y K : Type*} [Field R] [Fintype K] [Fintype Y]
    (p : K → X → ℤ) (q : K → Y → ℤ) :
    Matrix.rank (fun (x : X) (y : Y) => (↑(∑ k : K, p k x * q k y) : R)) ≤
      Fintype.card K := by
  let A : Matrix X K R := fun x k => p k x
  let B : Matrix K Y R := fun k y => q k y
  have eqm : (fun (x : X) (y : Y) => (↑(∑ k : K, p k x * q k y) : R) : Matrix X Y R) =
      A * B := by
    ext x y
    change (↑(∑ k : K, p k x * q k y) : R) = ∑ k : K, A x k * B k y
    simp [A, B]
  rw [eqm]
  exact (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

end Crossing

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ShiftedReadout
section
/-! Coefficient extraction for opposite-order products of energy-graded matrices.
The grades can be doubled fermionic energies, which are integers for all states. -/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators
open LaurentPolynomial

variable {R ι : Type*} [CommRing R]

/-- Retain the entries of an operator that change the energy by exactly `q`. -/
def energyMode (energy : ι → ℤ) (A : Matrix ι ι R) (q : ℤ) : Matrix ι ι R :=
  fun i j => if energy i - energy j = q then A i j else 0

/-- Record the energy change of an operator entry as a Laurent monomial. -/
noncomputable def energyField (energy : ι → ℤ) (h : ℤ) (A : Matrix ι ι R) :
    Matrix ι ι (LaurentPolynomial R) :=
  fun i j => C (A i j) * T (energy i - energy j - h)

private lemma monomial_coeff_product (c a b : R) (u v t : ℤ) :
    (C c * T u * ((C a * T v) * C b)).coeff t =
      if u + v = t then c * (a * b) else 0 := by
  have h : C c * T u * ((C a * T v) * C b) = C (c * (a * b)) * T (u + v) := by
    rw [map_mul, map_mul, T_add]
    ring
  rw [h, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma binomial_laurent (d : ℕ) :
    (T (R := R) 2 - 1) ^ d =
      ∑ a : Fin (d + 1), C ((-1 : R) ^ (a : ℕ) * d.choose a) *
        T ((d - (a : ℕ) : ℕ) * (2 : ℤ)) := by
  classical
  rw [show T (R := R) 2 - 1 = -1 + T 2 by ring, add_pow]
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro a _
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, T_pow]
  ring

variable [Fintype ι]

/-- Read an arbitrary coefficient of the forward product, including its binomial multiplier. -/
theorem forward_coeff_any_energy (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy h A * B.map C) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy A q * energyMode energy B (energy i - energy j - q)) i j) := by
  classical
  rw [binomial_laurent, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Matrix.map_apply, energyField]
  apply Finset.sum_congr rfl
  intro k _
  rw [monomial_coeff_product]
  dsimp only [energyMode]
  split_ifs <;> first | (exfalso; omega) | ring

/-- Coefficient between states of the same energy. -/
theorem forward_coeff (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) (hij : energy i = energy j) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy h A * B.map C) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy A q * energyMode energy B (-q)) i j) := by
  simpa only [hij, sub_self, zero_sub] using forward_coeff_any_energy energy h t A B d i j

/-- Read the same Laurent coefficient with the two operators in reverse order. -/
theorem reverse_coeff_any_energy (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) :
    ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy h A) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy B (energy i - energy j - q) * energyMode energy A q) i j) := by
  classical
  rw [binomial_laurent, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Matrix.map_apply, energyField]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (C (B i k)) (C (A k j) * T _), monomial_coeff_product]
  dsimp only [energyMode]
  split_ifs <;> first | (exfalso; omega) | ring

/-- Coefficient between states of the same energy. -/
theorem reverse_coeff (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) (hij : energy i = energy j) :
    ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy h A) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy B (-q) * energyMode energy A q) i j) := by
  simpa only [hij, sub_self, zero_sub] using reverse_coeff_any_energy energy h t A B d i j


/-- The product of two modes vanishes outside its total energy shift. -/
theorem modes_off_energy (energy : ι → ℤ) (A B : Matrix ι ι R)
    (r s : ℤ) (i j : ι) (hij : energy i - energy j ≠ r+s) :
    (energyMode energy A r * energyMode energy B s) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  dsimp only [energyMode]
  split_ifs <;> first | (exfalso; omega) | simp

/-- Opposite energy changes give zero on matrix entries of different energies. -/
theorem opposite_modes_off_energy (energy : ι → ℤ) (A B : Matrix ι ι R)
    (q : ℤ) (i j : ι) (hij : energy i ≠ energy j) :
    (energyMode energy A q * energyMode energy B (-q)) i j = 0 :=
  modes_off_energy energy A B q (-q) i j (by omega)

/-- Bivariate coefficient readout between states whose energy difference agrees
with the total degree of the selected monomial. The two exponents of the fields
are `p-d+a` and `q-a` before multiplication by the binomial. -/
theorem bivariate_supercommutator_readout (energy : ι → ℤ) (A B : Matrix ι ι R)
    (hA hB p q : ℤ) (ε : R) (d : ℕ) (hd : 2 * (d : ℤ) + 2 = hA + hB)
    (i j : ι) (hij : energy i - energy j = 2*(p+q+1)) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy hA A * B.map C) i j).coeff (2*p) -
      ε * ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy hA A) i j).coeff (2*p) =
      ∑ a : Fin (d+1), (-1 : R)^(a : ℕ) * d.choose a *
        (let r := 2*(p-d+(a:ℕ))+hA
         let s := 2*(q-(a:ℕ))+hB
         (energyMode energy A r * energyMode energy B s) i j -
           ε * (energyMode energy B s * energyMode energy A r) i j) := by
  rw [forward_coeff_any_energy, reverse_coeff_any_energy, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have ha := a.isLt
  have hr : 2*p+hA - (d-(a:ℕ):ℕ)*(2:ℤ) = 2*(p-d+(a:ℕ))+hA := by omega
  have hs : energy i - energy j - (2*(p-d+(a:ℕ))+hA) = 2*(q-(a:ℕ))+hB := by omega
  dsimp only
  rw [hr, hs]
  ring

/-- With doubled energies and the paper's coefficient index `s`, the first order
raises the intermediate energy by `2 * s+hB-2*a` and the second order lowers it
by the same amount. Here `ε` is the sign in the supercommutator. -/
theorem shifted_supercommutator_readout (energy : ι → ℤ) (A B : Matrix ι ι R)
    (hA hB s : ℤ) (ε : R) (d : ℕ) (hd : 2 * (d : ℤ) + 2 = hA + hB)
    (i j : ι) (hij : energy i = energy j) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy hA A * B.map C) i j).coeff (-2 * s - 2) -
      ε * ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy hA A) i j).coeff (-2 * s - 2) =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := 2 * s + hB - 2 * (a : ℕ)
         (energyMode energy A (-q) * energyMode energy B q) i j -
           ε * (energyMode energy B q * energyMode energy A (-q)) i j) := by
  rw [forward_coeff energy hA _ A B d i j hij, reverse_coeff energy hA _ A B d i j hij,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have ha := a.isLt
  have hq : -2 * s - 2 + hA - (d - (a : ℕ) : ℕ) * (2 : ℤ) =
      -(2 * s + hB - 2 * (a : ℕ)) := by omega
  simp only [hq, neg_neg]
  ring

end Crossing

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0070x0
section


-- SOURCE OAI.Computability.VPVNP.StateCount
section
/-!
# State counts for the shifted crossing

Appendix B of *VP and VNP differ over every field* bounds the sizes of two
integral factorizations using different energy cutoffs. Energies here are
doubled, so a signed integer shift changes the cutoff by twice that integer.

We use the fermionic partition asymptotic from Khoruzhii's development, count
the finite-mode states, and evaluate the two dimension sequences and both
factorization bounds for the same shift.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Filter
open scoped Topology BigOperators
open Lemmata.FockCircuits (partitionSlice partitionDimension mem_partitionSlice fermionIntegral
  fermionIntegral_pos partitionDimension_zero partition_cumulative_log_tendsto cumulativeWeight)

/-- Number of fermionic states of doubled energy at most `H`. Each occupied
mode `i` contributes `2*i+1`. -/
def cutoffCount (H : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (H+1), partitionDimension k

/-- Base-two growth constant for a cutoff measured in doubled energy. -/
noncomputable def stateExponent : ℝ :=
  2 * Real.sqrt (fermionIntegral / 2) / Real.log 2

theorem stateExponent_pos : 0 < stateExponent :=
  div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (half_pos fermionIntegral_pos)))
    (Real.log_pos (by norm_num))

theorem cutoffCount_pos (H : ℕ) : 0 < cutoffCount H := by
  have h := Finset.single_le_sum (s := Finset.range (H+1)) (f := partitionDimension)
    (fun _ _ => Nat.zero_le _) (a := 0) (Finset.mem_range.mpr (Nat.zero_lt_succ H))
  exact (Nat.zero_lt_one.trans_le (by simpa only [partitionDimension_zero, cutoffCount] using h))

/-- The partition-function asymptotic in the logarithmic base and energy units
of the two shifted flattening bounds. -/
theorem cutoffCount_limit :
    Tendsto (fun k : ℕ => Real.logb 2 (cutoffCount k) / Real.sqrt k)
      atTop (𝓝 stateExponent) := by
  have h := partition_cumulative_log_tendsto.div_const (Real.log 2)
  apply h.congr fun k => ?_
  simp only [cumulativeWeight, Real.logb, cutoffCount, Nat.cast_sum]
  ring

private def partitionCutoff (k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (k+1)).biUnion partitionSlice

private theorem mem_partitionCutoff {k : ℕ} {s : Finset ℕ} :
    s ∈ partitionCutoff k ↔ Lemmata.FockCircuits.doubledEnergy s ≤ k := by
  simp only [partitionCutoff, Finset.mem_biUnion, Finset.mem_range, mem_partitionSlice]
  constructor
  · rintro ⟨e, he, rfl⟩
    omega
  · intro hs
    exact ⟨_, by omega, rfl⟩

private theorem card_partitionCutoff (k : ℕ) :
    (partitionCutoff k).card = cutoffCount k := by
  apply Finset.card_biUnion
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro s hsa hsb
  exact hab ((mem_partitionSlice.mp hsa).symm.trans (mem_partitionSlice.mp hsb))

theorem doubledEnergy_map_val {N : ℕ} (s : Occupation N) :
    (Lemmata.FockCircuits.doubledEnergy (s.map Fin.valEmbedding) : ℤ) = doubledEnergy s := by
  simp [Lemmata.FockCircuits.doubledEnergy, doubledEnergy, Fin.valEmbedding]

private def forgetModeBound (N k : ℕ) :
    {s : Occupation N // doubledEnergy s ≤ (k : ℤ)} ↪ partitionCutoff k where
  toFun s := ⟨s.val.map Fin.valEmbedding, mem_partitionCutoff.mpr (by
    exact_mod_cast ((doubledEnergy_map_val s.val).le.trans s.property))⟩
  inj' := fun _ _ h => Subtype.ext <| Finset.map_injective Fin.valEmbedding (congrArg Subtype.val h)

/-- The dimension bound for finite occupation states of doubled energy at most `k`. -/
theorem occupationCount_le (N k : ℕ) :
    Fintype.card {s : Occupation N // doubledEnergy s ≤ (k : ℤ)} ≤
      cutoffCount k := by
  rw [← card_partitionCutoff, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective _ (forgetModeBound N k).injective

/-- Once modes below `k` are included, the entire partition cutoff occurs. -/
theorem occupationCount_eq (N k : ℕ) (hk : k ≤ N) :
    Fintype.card {s : Occupation N // doubledEnergy s ≤ (k : ℤ)} =
      cutoffCount k := by
  rw [← card_partitionCutoff, ← Fintype.card_coe]
  apply Fintype.card_of_bijective (f := forgetModeBound N k)
  refine ⟨(forgetModeBound N k).injective, ?_⟩
  intro s
  have hs := mem_partitionCutoff.mp s.property
  have hb (i : ℕ) (hi : i ∈ s.val) : i < N := by
    have hi' := Finset.single_le_sum (f := fun j : ℕ => 2*j+1) (fun j _ => Nat.zero_le _) hi
    change 2*i+1 ≤ Lemmata.FockCircuits.doubledEnergy s.val at hi'
    omega
  refine ⟨⟨s.val.attachFin hb, ?_⟩, ?_⟩
  · rw [← doubledEnergy_map_val, Finset.map_valEmbedding_attachFin]
    exact_mod_cast hs
  · exact Subtype.ext (Finset.map_valEmbedding_attachFin hb)

/-- A negative doubled-energy cutoff contains no states, including the vacuum. -/
theorem occupationCount_of_neg (N : ℕ) {B : ℤ} (hB : B < 0) :
    Fintype.card {s : Occupation N // doubledEnergy s ≤ B} = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun s => ?_⟩
  have h := s.property
  rw [← doubledEnergy_map_val] at h
  omega

/-- A signed integer cut at quadratic scale. In particular the displacement may be negative. -/
noncomputable def roundedQuadratic (a : ℝ) (n : ℕ) : ℤ :=
  ⌊(n : ℝ) ^ 2 * a⌋

theorem tendsto_roundedQuadratic (a : ℝ) :
    Tendsto (fun n : ℕ ↦ (roundedQuadratic a n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hlower : Tendsto (fun n : ℕ ↦ a - 1 / (n : ℝ) ^ 2) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) ^ 2 := by positivity
    change a - 1 / (n : ℝ) ^ 2 ≤ (⌊(n : ℝ) ^ 2 * a⌋ : ℝ) / (n : ℝ) ^ 2
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith only [Int.lt_floor_add_one ((n : ℝ) ^ 2 * a)]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) ^ 2 := by positivity
    exact (div_le_iff₀ hn').2 (mul_comm a ((n : ℝ) ^ 2) ▸ Int.floor_le _)

/-- A nonnegative integer energy, obtained from the signed cut by truncation at zero. -/
noncomputable def quadraticEnergy (a : ℝ) (n : ℕ) : ℕ :=
  (roundedQuadratic a n).toNat

private theorem tendsto_quadraticScale_toNat {g : ℕ → ℤ} {a : ℝ} (ha : 0 < a)
    (hg : Tendsto (fun n : ℕ ↦ (g n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ ((g n).toNat : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) := by
  apply hg.congr'
  filter_upwards [hg.eventually_const_lt ha] with n hn
  have hnonneg : (0 : ℝ) ≤ g n := by
    by_contra! hneg
    exact hn.not_ge (div_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg _))
  have hcast := Int.toNat_of_nonneg (show 0 ≤ g n by exact_mod_cast hnonneg)
  have heq : ((g n).toNat : ℝ) = g n := by exact_mod_cast hcast
  exact congrArg (fun x : ℝ ↦ x / (n : ℝ) ^ 2) heq.symm

theorem tendsto_quadraticEnergy {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (quadraticEnergy a n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) :=
  tendsto_quadraticScale_toNat ha (tendsto_roundedQuadratic a)

/-- Both shifted energies use the same integer displacement. -/
noncomputable def shiftedEnergy (v w δ : ℝ) (positive : Bool) (n : ℕ) : ℕ :=
  let base : ℤ := quadraticEnergy v n + (quadraticEnergy w n : ℤ)
  let displacement := 2 * roundedQuadratic δ n
  (if positive then base + displacement else base - displacement).toNat

theorem tendsto_shiftedEnergy {v w δ : ℝ} (hv : 0 < v) (hw : 0 < w) (positive : Bool)
    (h : 0 < (if positive then v + w + 2 * δ else v + w - 2 * δ)) :
    Tendsto (fun n : ℕ ↦ (shiftedEnergy v w δ positive n : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (if positive then v + w + 2 * δ else v + w - 2 * δ)) := by
  have hbase := (tendsto_quadraticEnergy hv).add (tendsto_quadraticEnergy hw)
  have hdisp := (tendsto_roundedQuadratic δ).const_mul 2
  unfold shiftedEnergy
  apply tendsto_quadraticScale_toNat h
  cases positive
  · simpa only [Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_add, Int.cast_natCast,
      Int.cast_mul, Int.cast_ofNat, sub_div, add_div, mul_div_assoc] using hbase.sub hdisp
  · simpa only [↓reduceIte, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
      add_div, mul_div_assoc] using hbase.add hdisp

/-- The logarithmic state-count asymptotic along an integral cutoff growing as
`v * n²`. The growth constant is expressed in base two. -/
theorem count_quadratic_limit (D H : ℕ → ℕ) {c v : ℝ} (hv : 0 < v)
    (hD : Tendsto (fun k : ℕ => Real.logb 2 (D k) / Real.sqrt k) atTop (𝓝 c))
    (hH : Tendsto (fun n : ℕ => (H n : ℝ) / (n : ℝ)^2) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => Real.logb 2 (D (H n)) / n) atTop (𝓝 (c * Real.sqrt v)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn2 : Tendsto (fun n : ℕ => (n : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hn
  have hHreal := hH.pos_mul_atTop hv hn2
  have hHtop : Tendsto H atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply hHreal.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp [hn']
  have hs : Tendsto (fun n : ℕ => Real.sqrt (H n) / n) atTop (𝓝 (Real.sqrt v)) := by
    refine hH.sqrt.congr fun n => ?_
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  refine ((hD.comp hHtop).mul hs).congr' ?_
  filter_upwards [hHtop.eventually_gt_atTop 0] with n hn
  have hp : Real.sqrt (H n) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  change Real.logb 2 (D (H n)) / Real.sqrt (H n) * (Real.sqrt (H n) / n) =
    Real.logb 2 (D (H n)) / n
  field_simp [hp]

/-- A fixed power of the quadratic energy cutoff has subexponential size. -/
theorem logb_polynomial_overhead (h : ℕ → ℕ) (v : ℝ) (d : ℕ)
    (hh : Tendsto (fun n : ℕ ↦ (h n : ℝ) / (n : ℝ)^2) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (((h n + 1)^d : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have upper : Tendsto (fun n : ℕ ↦ ((d : ℝ) * 3) * (Real.logb 2 n / n)) atTop (𝓝 0) := by
    simpa using hlog.const_mul ((d : ℝ) * 3)
  apply squeeze_zero' _ _ upper
  · filter_upwards with n
    apply div_nonneg _ (Nat.cast_nonneg n)
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  · filter_upwards [hh.eventually (gt_mem_nhds (show v < v + 1 by linarith)),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (v+2),
      eventually_ge_atTop (1 : ℕ)] with n hn hv hn1
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hnpos : 0 < (n : ℝ) := by linarith
    have hh' : (h n : ℝ) < (v + 1) * (n : ℝ)^2 :=
      (div_lt_iff₀ (sq_pos_of_pos hnpos)).mp hn
    have bound : (h n : ℝ) + 1 ≤ (n : ℝ)^3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg (n : ℝ)),
        sq_nonneg ((n : ℝ)-1)]
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.logb_pow]
    calc
      _ ≤ (d : ℝ) * Real.logb 2 ((n : ℝ)^3) / n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.logb_le_logb_of_le (by norm_num) (by positivity) bound) (by positivity))
          (by positivity)
      _ = _ := by rw [Real.logb_pow]; push_cast; ring

/-- Removing the empty state preserves any positive exponential growth rate. -/
theorem logb_pred_rate (D : ℕ → ℕ) (t : ℝ) (ht : 0 < t)
    (hD : Tendsto (fun n : ℕ ↦ Real.logb 2 (D n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ Real.logb 2 ((D n - 1 : ℕ) : ℝ) / n) atTop (𝓝 t) := by
  have hlarge : ∀ᶠ n in atTop, 2 ≤ D n := by
    filter_upwards [hD.eventually (lt_mem_nhds ht)] with n hn
    by_contra! h
    have heq : D n = 0 ∨ D n = 1 := by omega
    rcases heq with h0 | h1 <;> simp_all
  have hlower : Tendsto (fun n : ℕ ↦ Real.logb 2 (D n : ℝ) / n - 1 / n) atTop (𝓝 t) := by
    simpa using hD.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hD
  · filter_upwards [hlarge] with n hn
    have h1 : 0 < ((D n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < D n - 1 by omega)
    have h2 : (D n : ℝ) ≤ ((D n - 1 : ℕ) : ℝ) * 2 := by
      exact_mod_cast (show D n ≤ (D n - 1) * 2 by omega)
    have H := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by exact_mod_cast (show 0 < D n by omega)) h2
    rw [Real.logb_mul h1.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)] at H
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · filter_upwards [hlarge] with n hn
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Real.logb_le_logb_of_le (by norm_num)
      (by exact_mod_cast (show 0 < D n - 1 by omega)) (by exact_mod_cast Nat.sub_le (D n) 1)

/-- Doubled-energy cutoff of a wire with prescribed base-two logarithmic rate. -/
noncomputable def crossingEnergy (t : ℝ) (n : ℕ) : ℕ :=
  quadraticEnergy ((t / stateExponent)^2) n

/-- The integer shift shared by the two crossing factorizations. -/
noncomputable def crossingShift (δ : ℝ) (n : ℕ) : ℤ :=
  roundedQuadratic (δ / (2 * stateExponent^2)) n

/-- The number of available factor coordinates on one of the two cuts, including
the polynomial cost of summing over cardinalities, energies, and monomials. -/
noncomputable def crossingFactorBound (t u δ : ℝ) (positive : Bool) (n : ℕ) : ℕ :=
  let H := crossingEnergy t n
  let E := crossingEnergy u n
  let s := crossingShift δ n
  let B : ℤ := if positive then H + (E : ℤ) + 2*s else H + (E : ℤ) - 2*s
  (H+1)^4 * cutoffCount B.toNat

theorem crossingEnergy_count_limit (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => Real.logb 2 (cutoffCount (crossingEnergy t n)) / n)
      atTop (𝓝 t) := by
  have hp := div_pos ht stateExponent_pos
  have h := count_quadratic_limit cutoffCount (crossingEnergy t) (sq_pos_of_pos hp)
    cutoffCount_limit (tendsto_quadraticEnergy (sq_pos_of_pos hp))
  rwa [Real.sqrt_sq hp.le, mul_div_cancel₀ _ stateExponent_pos.ne'] at h

/-- The exponential rates in Theorem 3.1, using one integral displacement for both
bounds. The first dimension omits the empty state and the second includes it. -/
theorem shiftedCrossing_rates (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hlo : -(t^2+u^2) < δ) (hhi : δ < t^2+u^2) :
    Tendsto (fun n : ℕ => Real.logb 2 ((cutoffCount (crossingEnergy t n) - 1 : ℕ) : ℝ) / n)
      atTop (𝓝 t) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (cutoffCount (crossingEnergy u n)) / n)
      atTop (𝓝 u) ∧
    ∀ positive : Bool,
      Tendsto (fun n : ℕ => Real.logb 2 (crossingFactorBound t u δ positive n) / n) atTop
        (𝓝 (Real.sqrt (if positive then t^2+u^2+δ else t^2+u^2-δ))) := by
  refine ⟨logb_pred_rate _ t ht (crossingEnergy_count_limit t ht),
    crossingEnergy_count_limit u hu, ?_⟩
  intro positive
  let v := (t / stateExponent)^2
  let w := (u / stateExponent)^2
  let d := δ / (2 * stateExponent^2)
  let T := if positive then t^2+u^2+δ else t^2+u^2-δ
  have hc := stateExponent_pos
  have hv : 0 < v := sq_pos_of_pos (div_pos ht hc)
  have hw : 0 < w := sq_pos_of_pos (div_pos hu hc)
  have hT : 0 < T := by cases positive <;> dsimp [T] <;> linarith
  have hscale : (if positive then v + w + 2*d else v + w - 2*d) = T / stateExponent^2 := by
    cases positive <;> dsimp [v, w, d, T] <;> field_simp
  have hpos : 0 < (if positive then v + w + 2*d else v + w - 2*d) :=
    hscale ▸ div_pos hT (sq_pos_of_pos hc)
  have hcount := count_quadratic_limit cutoffCount (shiftedEnergy v w d positive)
    hpos cutoffCount_limit (tendsto_shiftedEnergy hv hw positive hpos)
  rw [hscale, Real.sqrt_div hT.le, Real.sqrt_sq hc.le, mul_div_cancel₀ _ hc.ne'] at hcount
  have hpoly := logb_polynomial_overhead (crossingEnergy t) v 4 (tendsto_quadraticEnergy hv)
  have htotal := hpoly.add hcount
  rw [zero_add] at htotal
  apply htotal.congr fun n => ?_
  change Real.logb 2 (((crossingEnergy t n + 1)^4 : ℕ) : ℝ) / n +
    Real.logb 2 (cutoffCount (shiftedEnergy v w d positive n)) / n =
    Real.logb 2 ((((crossingEnergy t n + 1)^4 : ℕ) *
      cutoffCount (shiftedEnergy v w d positive n) : ℕ) : ℝ) / n
  have hn : 0 < (cutoffCount (shiftedEnergy v w d positive n) : ℝ) := by
    exact_mod_cast cutoffCount_pos _
  rw [Nat.cast_mul, Real.logb_mul (by positivity) hn.ne', add_div]

end Crossing

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.CrossingCard
section
/-!
# Dimensions of the two wires in the shifted crossing

The operator indices in Appendix B range over nonvacuum occupation states.
The sigma type used for the integral pairing separates these states by their
positive particle number. Counting that type removes exactly the vacuum.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

private abbrev OccupationsBelow (H : ℕ) :=
  {s : Occupation H // doubledEnergy s ≤ (H : ℤ)}

private def emptyOccupation (H : ℕ) : OccupationsBelow H :=
  ⟨∅, by simp [doubledEnergy]⟩

private def nonvacuumEquiv (H : ℕ) :
    {s : OccupationsBelow H // s ≠ emptyOccupation H} ≃ BoundedState H where
  toFun s := ⟨s.val.val.map Fin.valEmbedding, by
    have hn : s.val.val ≠ ∅ := fun hz => s.prop (Subtype.ext hz)
    exact (Finset.nonempty_iff_ne_empty.mpr hn).map, by
    change Lemmata.FockCircuits.doubledEnergy _ ≤ H
    exact_mod_cast (doubledEnergy_map_val s.val.val).le.trans s.val.prop⟩
  invFun s := by
    have hbound (i : ℕ) (hi : i ∈ s.val) : i < H := by
      have := Finset.single_le_sum (f := fun j : ℕ => 2*j+1) (fun _ _ => Nat.zero_le _) hi
      have := s.prop.2
      omega
    refine ⟨⟨s.val.attachFin hbound, ?_⟩, ?_⟩
    · rw [← doubledEnergy_map_val, Finset.map_valEmbedding_attachFin]
      exact_mod_cast s.prop.2
    · intro he
      have hc := congrArg (fun p : OccupationsBelow H => p.val.card) he
      simp [emptyOccupation] at hc
      exact s.prop.1.ne_empty hc
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    apply Finset.map_injective Fin.valEmbedding
    exact Finset.map_valEmbedding_attachFin _
  right_inv s := Subtype.ext (Finset.map_valEmbedding_attachFin _)

/-- The positive particle-number sectors together index exactly the cutoff count
minus the unique empty occupation state. This includes the zero-energy cutoff. -/
theorem crossingState_card (H : ℕ) :
    Fintype.card (Σ m : Fin H, EnergySector H (m.val + 1) H) = cutoffCount H - 1 := by
  classical
  have h := Fintype.card_congr ((Equiv.optionCongr
    ((boundedStateEquivSectors H).symm.trans (nonvacuumEquiv H).symm)).trans
    (Equiv.optionSubtypeNe (emptyOccupation H)))
  rw [Fintype.card_option, occupationCount_eq H H le_rfl] at h
  omega

open Lemmata.FockCircuits.FiniteIdentity (Index)

private abbrev indexEnergy {N : ℕ} (p : Index N) : ℤ :=
  Lemmata.FockCircuits.doubledEnergy p.val

private theorem modeCutoff_card (N : ℕ) (B : ℤ) :
    Fintype.card (Cutoff (indexEnergy (N := N)) B) =
      Fintype.card (Cutoff (doubledEnergy (N := N)) B) := by
  symm
  let toIndex (s : Cutoff (doubledEnergy (N := N)) B) : Cutoff (indexEnergy (N := N)) B :=
    ⟨⟨s.1.map Fin.valEmbedding, Finset.mem_powerset.mpr (by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_range.mpr j.isLt)⟩, (doubledEnergy_map_val s.1).le.trans s.2⟩
  apply Fintype.card_of_bijective (f := toIndex)
  constructor
  · intro s t h
    exact Subtype.ext <| Finset.map_injective Fin.valEmbedding <| congrArg (fun p => p.val.val) h
  · intro p
    have h (i : ℕ) (hi : i ∈ p.val.val) : i < N :=
      Finset.mem_range.mp (Finset.mem_powerset.mp p.val.property hi)
    refine ⟨⟨p.val.val.attachFin h, ?_⟩, Subtype.ext <| Subtype.ext ?_⟩
    · rw [← doubledEnergy_map_val, Finset.map_valEmbedding_attachFin]
      exact p.property
    · exact Finset.map_valEmbedding_attachFin h

/-- Upper bound for the number of finite-mode matrix indices below an integer cutoff. -/
theorem modeCutoff_card_le (N : ℕ) (B : ℤ) :
    Fintype.card (Cutoff (fun p : Index N => (Lemmata.FockCircuits.doubledEnergy p.1 : ℤ)) B) ≤
      cutoffCount B.toNat := by
  rw [modeCutoff_card]
  by_cases h : 0 ≤ B
  · simpa only [Int.toNat_of_nonneg h] using occupationCount_le N B.toNat
  · rw [occupationCount_of_neg N (lt_of_not_ge h)]
    exact Nat.zero_le _

/-- A finite-mode matrix with at least `E` modes realizes every state at energy at most `E`. -/
theorem modeCutoff_card_eq (N E : ℕ) (h : E ≤ N) :
    Fintype.card (Cutoff (fun p : Index N => (Lemmata.FockCircuits.doubledEnergy p.1 : ℤ)) E) =
      cutoffCount E :=
  (modeCutoff_card N E).trans (occupationCount_eq N E h)

end Crossing

end VPVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P003
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurveLaurentOrder
section


/-!
# Laurent orders of the bounded eliminant

At a discrete branch with uniformizing variable `s`, the deformation
parameter has order `e > 0`. A nonzero coefficient polynomial in `t` has
order exactly `e` times its trailing degree. Thus a root of a nonzero
bivariate relation with bounded `t`-degree cannot have an arbitrarily
large pole: otherwise the top power of the root is the unique summand of
least order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open HahnSeries

/-- A summand of strictly least order survives a finite sum of Laurent series. -/
theorem order_sum_of_unique_min {κ I : Type*} [Field κ]
    (s : Finset I) (f : I → LaurentSeries κ) (i : I) (hi : i ∈ s) (hn : f i ≠ 0)
    (hmin : ∀ j ∈ s, j ≠ i → (f i).order < (f j).order) :
    ∑ j ∈ s, f j ≠ 0 ∧ (∑ j ∈ s, f j).order = (f i).order := by
  classical
  have hc : (∑ j ∈ s, f j).coeff (f i).order = (f i).coeff (f i).order := by
    rw [coeff_sum]
    exact Finset.sum_eq_single i (fun j hj hji => coeff_eq_zero_of_lt_order (hmin j hj hji))
      (fun h => (h hi).elim)
  have hne := hc.trans_ne (coeff_order_eq_zero.not.mpr hn)
  have h := ne_zero_of_coeff_ne_zero hne
  refine ⟨h, le_antisymm (order_le_of_coeff_ne_zero hne) ((le_order_iff_forall h).mpr ?_)⟩
  intro k hk
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun j hj => coeff_eq_zero_of_lt_order ?_
  obtain rfl | ne := eq_or_ne j i
  · exact hk
  · exact hk.trans (hmin _ hj ne)

/-- Under any field embedding into Laurent series every nonzero element of a
finite constant field has order zero. -/
theorem order_finite_scalar {E κ : Type*} [Field E] [Finite E] [Field κ]
    (φ : E →+* LaurentSeries κ) (a : E) (ha : a ≠ 0) : (φ a).order = 0 := by
  classical
  let := Fintype.ofFinite E
  have eq := FiniteField.pow_card_sub_one_eq_one a ha
  have hn : 0 < Fintype.card E - 1 := by
    have h := Fintype.one_lt_card (α := E)
    omega
  have he := congrArg (fun y : E => (φ y).order) eq
  simp only [map_pow, order_pow, nsmul_eq_mul, map_one, order_one] at he
  exact (mul_eq_zero.mp he).resolve_left (Int.natCast_ne_zero.mpr hn.ne')

/-- The exact order of a nonzero polynomial in the positive-order deformation
parameter. -/
theorem order_eval₂_at_positive_parameter {E κ : Type*} [Field E] [Finite E] [Field κ]
    (φ : E →+* LaurentSeries κ) (τ : LaurentSeries κ) (hτ : 0 < τ.order)
    (p : Polynomial E) (hp : p ≠ 0) :
    p.eval₂ φ τ ≠ 0 ∧ (p.eval₂ φ τ).order = (p.natTrailingDegree : ℤ) * τ.order := by
  have ht : τ ≠ 0 := fun hz => by simp [hz] at hτ
  let f := fun j => φ (p.coeff j) * τ ^ j
  have ho (j) (hj : j ∈ p.support) : (f j).order = (j : ℤ) * τ.order := by
    have hj' := Polynomial.mem_support_iff.mp hj
    simp [f, order_mul ((map_ne_zero_iff _ φ.injective).mpr hj') (pow_ne_zero _ ht),
      order_finite_scalar φ _ hj', order_pow]
  let m := p.natTrailingDegree
  have hm : m ∈ p.support := Polynomial.natTrailingDegree_mem_support_of_ne_zero hp
  have hfm : f m ≠ 0 := mul_ne_zero ((map_ne_zero_iff _ φ.injective).mpr
    (Polynomial.mem_support_iff.mp hm)) (pow_ne_zero _ ht)
  have h := order_sum_of_unique_min p.support f m hm hfm (fun j hj hjm => by
    rw [ho _ hm, ho _ hj]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast
      (lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_mem_supp _ hj) hjm.symm)) hτ)
  rw [Polynomial.eval₂_eq_sum]
  change (∑ j ∈ p.support, f j) ≠ 0 ∧ (∑ j ∈ p.support, f j).order = _
  exact ⟨h.1, h.2.trans (ho _ hm)⟩

/-- The pole of a root of a nonzero bivariate eliminant is bounded by the
parameter ramification index times the maximum coefficient degree in `t`. -/
theorem order_bound_of_eliminant {E κ : Type*} [Field E] [Finite E] [Field κ]
    (φ : E →+* LaurentSeries κ) (τ w : LaurentSeries κ) (hτ : 0 < τ.order)
    (Q : Polynomial (Polynomial E)) (hQ : Q ≠ 0) (D : ℕ)
    (hD : ∀ j ∈ Q.support, (Q.coeff j).natDegree ≤ D)
    (hroot : Q.eval₂ (Polynomial.eval₂RingHom φ τ) w = 0) :
    -(D : ℤ) * τ.order ≤ w.order := by
  by_contra! hw
  have hneg : w.order < 0 := lt_of_lt_of_le hw
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Int.natCast_nonneg D)) hτ.le)
  have hne : w ≠ 0 := fun hz => by simp [hz] at hneg
  let f := fun j => (Q.coeff j).eval₂ φ τ * w ^ j
  let m := Q.natDegree
  have hm : m ∈ Q.support := Polynomial.natDegree_mem_support_of_ne_zero hQ
  have he j (hj : j ∈ Q.support) := order_eval₂_at_positive_parameter φ τ hτ (Q.coeff j)
    (Polynomial.mem_support_iff.mp hj)
  have ho j (hj : j ∈ Q.support) : (f j).order =
      ((Q.coeff j).natTrailingDegree : ℤ) * τ.order + j * w.order := by
    rw [show f j = (Q.coeff j).eval₂ φ τ * w ^ j from rfl,
      order_mul (he j hj).1 (pow_ne_zero j hne), (he j hj).2, order_pow, nsmul_eq_mul]
  have hmin j (hj : j ∈ Q.support) (hjm : j ≠ m) : (f m).order < (f j).order := by
    rw [ho _ hm, ho _ hj]
    have hjm' : (j : ℤ) + 1 ≤ m := by exact_mod_cast
      (lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp _ hj) hjm)
    have hd : ((Q.coeff m).natTrailingDegree : ℤ) ≤ D := by
      exact_mod_cast ((Q.coeff m).natTrailingDegree_le_natDegree.trans (hD m hm))
    have h1 := mul_le_mul_of_nonneg_right hd hτ.le
    have h2 := mul_le_mul_of_nonpos_right hjm' hneg.le
    have h3 : 0 ≤ ((Q.coeff j).natTrailingDegree : ℤ) * τ.order := by positivity
    linarith
  apply (order_sum_of_unique_min Q.support f m hm
    (mul_ne_zero (he m hm).1 (pow_ne_zero _ hne)) hmin).1
  rw [Polynomial.eval₂_eq_sum] at hroot
  exact hroot

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchJacobian
section


/-!
# The separable deformation in Proposition 9.2

The slice equations are deformed by adding `t (zᵢ - vᵢ)`. Over the function field of the
parameter chart this adds a scalar matrix to the Jacobian, so its determinant is monic
in the independent variable `t`, including in positive characteristic. On the chart
where the denominator is nonzero, clearing it preserves nonsingularity at a common zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Matrix of the parameter partial derivatives of a square system evaluated at a point. -/
noncomputable def jacobianAt (f : ι → MvPolynomial ι K) (z : ι → K) : Matrix ι ι K :=
  Matrix.of fun i j => eval z (pderiv j (f i))

/-- The deformed polynomial equations in (9.1) at parameter value `t`. -/
noncomputable def deformed (f : ι → MvPolynomial ι K) (v : ι → K) (t : K) :
    ι → MvPolynomial ι K :=
  fun i => f i + C t * (X i - C (v i))

/-- The deformation adds `tI` to the Jacobian of the undeformed slices. -/
theorem jacobianAt_deformed (f : ι → MvPolynomial ι K) (v z : ι → K) (t : K) :
    jacobianAt (deformed f v t) z = Matrix.scalar ι t + jacobianAt f z := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [jacobianAt, deformed, Matrix.scalar, add_comm]
  · simp [jacobianAt, deformed, Matrix.scalar, hij]

/-- The determinant of the Jacobian pencil `tI + A` is a monic polynomial of degree
the number of parameters. This applies directly with `K` the function field and `A`
the matrix of the rational-chart derivatives. -/
theorem determinant_pencil (A : Matrix ι ι K) :
    ∃ p : Polynomial K, p.Monic ∧ p.natDegree = Fintype.card ι ∧
      ∀ t, p.eval t = (Matrix.scalar ι t + A).det := by
  refine ⟨(-A).charpoly, Matrix.charpoly_monic _, Matrix.charpoly_natDegree_eq_dim _, ?_⟩
  intro t
  rw [Matrix.eval_charpoly, sub_neg_eq_add]

/-- In the generic deformation the polynomial determinant itself is nonzero.
No separability hypothesis on the original slices is required. -/
theorem determinant_generic_ne_zero (A : Matrix ι ι K) :
    (Matrix.scalar ι (Polynomial.X : Polynomial K) +
      (Polynomial.C : K →+* Polynomial K).mapMatrix A).det ≠ 0 := by
  convert (-A).charpoly_monic.ne_zero using 1
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.map_neg Polynomial.C (map_neg Polynomial.C) A]

omit [Fintype ι] [DecidableEq ι] in
/-- Multiplication by a common chart denominator scales each Jacobian row by its
value at a common zero. -/
theorem jacobianAt_cleared (f : ι → MvPolynomial ι K) (den : MvPolynomial ι K)
    (z : ι → K) (hz : ∀ i, eval z (f i) = 0) :
    jacobianAt (fun i => den * f i) z = eval z den • jacobianAt f z := by
  ext i j
  simp [jacobianAt, hz]

/-- At a common zero in the chart, clearing the denominator preserves invertibility
of the Jacobian in both directions. -/
theorem determinant_cleared_ne_zero_iff (f : ι → MvPolynomial ι K) (den : MvPolynomial ι K)
    (z : ι → K) (hz : ∀ i, eval z (f i) = 0) (hd : eval z den ≠ 0) :
    (jacobianAt (fun i => den * f i) z).det ≠ 0 ↔ (jacobianAt f z).det ≠ 0 := by
  rw [jacobianAt_cleared f den z hz, Matrix.det_smul, mul_ne_zero_iff]
  simp [hd]

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0034x0
section


-- SOURCE OAI.Computability.BorderVNP.CrossingRate
section
/-!
# Rate of the orthogonal-wire construction

Section 4 takes `m = ⌊c₁ log₂ n⌋` bits per wire and
`D = ⌊c₀ √m⌋` directions.  These estimates include both floor errors and
compare the resulting threshold (4.2) with the conclusion of the stretch lemma.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter

/-- Width of a single antipodal wire at input length `n`. -/
noncomputable def width (c₁ : ℝ) (n : ℕ) : ℕ := ⌊c₁ * Real.logb 2 n⌋₊

/-- Number of orthogonal directions at the given wire width. -/
noncomputable def directions (c₀ : ℝ) (m : ℕ) : ℕ := ⌊c₀ * Real.sqrt m⌋₊

private theorem times_sqrt_sqrt {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    x * Real.sqrt (a * Real.sqrt x) = Real.sqrt a * x ^ (5 / 4 : ℝ) := by
  rw [Real.sqrt_mul ha, Real.sqrt_eq_rpow (Real.sqrt x), Real.sqrt_eq_rpow x, ← Real.rpow_mul hx]
  rw [show (5 / 4 : ℝ) = 1 + (1 / 2) * (1 / 2) by norm_num]
  rcases eq_or_lt_of_le hx with rfl | h
  · norm_num
  · rw [Real.rpow_add h, Real.rpow_one]
    ring

private theorem nat_floor_ge_half {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h := Nat.lt_floor_add_one x
  linarith

/-- Both floors cost at most a factor of two eventually. The implied constants
in `m √D = Θ((log₂ n)^(5/4))` depend only on the two numerical parameters. -/
theorem width_sqrt_directions {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) :
    ∀ᶠ n : ℕ in atTop,
      Real.sqrt (c₀ / 2) * (c₁ / 2) ^ (5 / 4 : ℝ) * (Real.logb 2 n) ^ (5 / 4 : ℝ) ≤
        width c₁ n * Real.sqrt (directions c₀ (width c₁ n)) ∧
      width c₁ n * Real.sqrt (directions c₀ (width c₁ n)) ≤
        Real.sqrt c₀ * c₁ ^ (5 / 4 : ℝ) * (Real.logb 2 n) ^ (5 / 4 : ℝ) := by
  have hl : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hwidth := hl.const_mul_atTop h₁
  filter_upwards [hwidth.eventually_ge_atTop (max 2 (2 * (2 / c₀) ^ 2)),
    hl.eventually_ge_atTop 0] with n hn hx
  let x := Real.logb 2 n
  let m : ℝ := width c₁ n
  have hm : c₁ * x / 2 ≤ m := nat_floor_ge_half ((le_max_left ..).trans hn)
  have hm' : m ≤ c₁ * x := Nat.floor_le (mul_nonneg h₁.le hx)
  have hbig : (2 / c₀) ^ 2 ≤ m := by
    have h := (le_max_right ..).trans hn
    linarith
  have hD : 2 ≤ c₀ * Real.sqrt m := by
    have h := Real.sqrt_le_sqrt hbig
    rw [Real.sqrt_sq (by positivity : 0 ≤ 2 / c₀)] at h
    simpa [mul_comm] using (div_le_iff₀ h₀).mp h
  have hDlo : c₀ / 2 * Real.sqrt m ≤ (directions c₀ (width c₁ n) : ℝ) := by
    simpa [directions, m, div_mul_eq_mul_div] using nat_floor_ge_half hD
  have hDhi : (directions c₀ (width c₁ n) : ℝ) ≤ c₀ * Real.sqrt m :=
    Nat.floor_le (mul_nonneg h₀.le (Real.sqrt_nonneg _))
  have hmlo : (c₁ / 2) * x ≤ m := by linarith
  have hmnn : 0 ≤ m := Nat.cast_nonneg _
  constructor
  · calc
      _ = Real.sqrt (c₀ / 2) * ((c₁ / 2) * x) ^ (5 / 4 : ℝ) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ c₁ / 2) hx]; ring
      _ ≤ Real.sqrt (c₀ / 2) * m ^ (5 / 4 : ℝ) := by gcongr
      _ = m * Real.sqrt ((c₀ / 2) * Real.sqrt m) := (times_sqrt_sqrt (by positivity) hmnn).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDlo) hmnn
  · calc
      _ ≤ m * Real.sqrt (c₀ * Real.sqrt m) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDhi) hmnn
      _ = Real.sqrt c₀ * m ^ (5 / 4 : ℝ) := times_sqrt_sqrt h₀.le hmnn
      _ ≤ Real.sqrt c₀ * (c₁ * x) ^ (5 / 4 : ℝ) := by gcongr
      _ = _ := by rw [Real.mul_rpow h₁.le hx]; ring

/-- A positive stretched-exponential exponent eventually dominates every
fixed multiple of the exponent in (4.2), even when the stretch depends on
the characteristic or the selected identity. -/
theorem log_rate_lt_power {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, a * (Real.logb 2 n) ^ (5 / 4 : ℝ) < (n : ℝ) ^ ε := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := (max a 0 + 1) / (Real.log 2) ^ (5 / 4 : ℝ)
  have hC : 0 < C := div_pos (by positivity) (Real.rpow_pos_of_pos h₂ _)
  have hO := ((isLittleO_log_rpow_rpow_atTop (5 / 4 : ℝ) hε).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show 0 < 1 / (2 * C) by positivity)
  filter_upwards [hO, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hlog := Real.log_nonneg h1
  change ‖Real.log n ^ (5 / 4 : ℝ)‖ ≤ (1 / (2 * C)) * ‖(n : ℝ) ^ ε‖ at hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hn
  have h := mul_le_mul_of_nonneg_left hn hC.le
  have hh : C * (1 / (2 * C)) = 1 / 2 := by field_simp
  rw [← mul_assoc, hh] at h
  have hnpos := Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) ε
  calc
    _ ≤ (max a 0 + 1) * (Real.logb 2 n) ^ (5 / 4 : ℝ) := by
      exact mul_le_mul_of_nonneg_right ((le_max_left a 0).trans (le_add_of_nonneg_right zero_le_one))
        (Real.rpow_nonneg (Real.logb_nonneg (by norm_num) h1) _)
    _ = C * Real.log n ^ (5 / 4 : ℝ) := by
      rw [Real.logb, Real.div_rpow hlog h₂.le]; dsimp [C]; ring
    _ < _ := by linarith

/-- A single exceptional large length that yields a stretch estimate rules
out infinitely many exceptional lengths. This is the quantifier step on page 14. -/
theorem eventually_large_of_stretch {s : ℕ → ℝ} {a : ℝ}
    (stretch : (∃ᶠ n : ℕ in atTop, s n < 2 ^ (a * (Real.logb 2 n) ^ (5 / 4 : ℝ))) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ s n) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (a * (Real.logb 2 n) ^ (5 / 4 : ℝ)) ≤ s n := by
  by_contra h
  have hbad : ∃ᶠ n : ℕ in atTop, s n < 2 ^ (a * (Real.logb 2 n) ^ (5 / 4 : ℝ)) := by
    simpa only [Filter.Frequently, not_lt] using h
  obtain ⟨ε, hε, hstretch⟩ := stretch hbad
  apply h
  filter_upwards [hstretch, log_rate_lt_power hε a] with n hs hn
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hn.le).trans hs

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingSplitRate
section
/-!
# Size of a balanced cut after homogeneous projection

The first homogeneous extraction in §4.3 uses at most `2 (n+1)² s` gates. Selecting
the set-multilinear coefficients gives cut width at most `ℓ(ℓq+2(n+1)²s+1)`. The
polynomial overhead is absorbed in the difference between the exponents in (4.2) and
(4.3). Reserving one input position for each of the `ℓq` one-hot bits ensures that
both `ℓ` and `q` are at most `n` when they are positive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter

/-- Explicit number of labels sufficient for one rank wire after taking degree `n`
and projecting to a form with `ℓ` parties and `q` alternatives per party. -/
def splitWidth (n ℓ q s : ℕ) : ℕ := ℓ * (ℓ * q + 2 * (n+1)^2 * s + 1)

private theorem splitWidth_le {n ℓ q s : ℕ} {B : ℝ} (hn : 4 ≤ n) (hℓ : ℓ ≤ n) (hq : q ≤ n)
    (hs : s ≤ B) (hB : 1 ≤ B) : (splitWidth n ℓ q s : ℝ) ≤ (n : ℝ)^5 * B := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ' : (ℓ : ℝ) ≤ n := by exact_mod_cast hℓ
  have hq' : (q : ℝ) ≤ n := by exact_mod_cast hq
  have hsq : ((n : ℝ)+1)^2 ≤ ((n : ℝ)*2)^2 := by gcongr; linarith
  have hsmall : 1 ≤ (n : ℝ)^2 * B := one_le_mul_of_one_le_of_one_le (by nlinarith) hB
  have hwidth : (ℓ : ℝ) * q ≤ (n : ℝ)^2 * B :=
    (mul_le_mul hℓ' hq' (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
      (by rw [← sq]; exact le_mul_of_one_le_right (sq_nonneg _) hB)
  have hcomponent : 2 * ((n : ℝ)+1)^2 * s ≤ 8 * (n : ℝ)^2 * B := by
    calc
      _ ≤ 2 * ((n : ℝ)*2)^2 * B := by gcongr
      _ = _ := by ring
  rw [splitWidth]
  push_cast
  calc
    _ ≤ (n : ℝ) * (10 * ((n : ℝ)^2 * B)) := by
      apply mul_le_mul hℓ' _ (by positivity) (Nat.cast_nonneg _)
      linarith
    _ ≤ (n : ℝ) * ((n : ℝ)^2 * ((n : ℝ)^2 * B)) := by
      gcongr
      nlinarith
    _ = _ := by ring

private theorem log_overhead {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) :
    ∀ᶠ n : ℕ in atTop, 500 * Real.logb 2 n ≤
      width c₁ n * Real.sqrt (directions c₀ (width c₁ n)) := by
  let A := Real.sqrt (c₀ / 2) * (c₁ / 2) ^ (5 / 4 : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hl : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hpow := (tendsto_rpow_atTop (show (0 : ℝ) < 1/4 by norm_num)).comp hl
  filter_upwards [width_sqrt_directions h₀ h₁, hl.eventually_gt_atTop 0,
    hpow.eventually_ge_atTop (500 / A)] with n hw hlpos hp
  let x := Real.logb 2 n
  have hfactor : 500 ≤ A * x ^ (1/4 : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hA).mp hp
  calc
    500 * x ≤ (A * x ^ (1/4 : ℝ)) * x := mul_le_mul_of_nonneg_right hfactor hlpos.le
    _ = A * x ^ (5/4 : ℝ) := by
      rw [show (5/4 : ℝ) = 1/4 + 1 by norm_num, Real.rpow_add hlpos, Real.rpow_one, mul_assoc]
    _ ≤ _ := hw.1

/-- With `c₂ = 1/100` in (4.2), the common rank width is bounded by
`2 ^ (0.02 m √D)` for all sufficiently large lengths, simultaneously for every side. -/
theorem eventually_splitWidth_le {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) :
    ∀ᶠ n : ℕ in atTop, ∀ ℓ q s : ℕ, ℓ ≤ n → q ≤ n →
      let W := (width c₁ n : ℝ) * Real.sqrt (directions c₀ (width c₁ n))
      (s : ℝ) ≤ (2 : ℝ) ^ (W/100) → (splitWidth n ℓ q s : ℝ) ≤ (2 : ℝ) ^ (W/50) := by
  filter_upwards [log_overhead h₀ h₁, eventually_ge_atTop (4 : ℕ)] with n hlog hn
  intro ℓ q s hℓ hq W hs
  have hB : (1 : ℝ) ≤ 2 ^ (W/100) := Real.one_le_rpow (by norm_num) (by dsimp [W]; positivity)
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx : (n : ℝ)^5 = (2 : ℝ)^(5 * Real.logb 2 n) := by
    rw [mul_comm (5 : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hpos]
    norm_num
  calc
    _ ≤ (n : ℝ)^5 * 2 ^ (W/100) := splitWidth_le hn hℓ hq hs hB
    _ ≤ (2 : ℝ)^(W/100) * 2 ^ (W/100) := by
      rw [hx]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      dsimp [W]
      linarith only [hlog]
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFactorBudget
section
/-! # Polynomial resource bounds for the signed crossing queries

The finite mode checker is compiled with polynomial gate and witness bounds in
the cutoff and homogeneous-slice weight. Its wrapper translates the exposed
one-hot labels to occupation masks. A single polynomial in the wire alphabet
bounds every stage of the iterated crossing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

/-- The label and padding logic around a local mode checker preserves a uniform polynomial
bound on both the number of private choices and the number of Boolean gates. -/
theorem factorChecker_budget {q H E W gates guesses size : ℕ} (hw : W ≤ 2*H)
    (hg : gates ≤ (E+H+W+2)^100) (hu : guesses ≤ (E+H+W+2)^100)
    (hs : size ≤ gates + (W+3*(E+H)+guesses)*(2*q+1) + 2*(2*W+3)) :
    guesses ≤ (q+H+E+2)^210 ∧ size ≤ (q+H+E+2)^210 := by
  let N := q+H+E+2
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hbase : E+H+W+2 ≤ N^2 := by dsimp [N]; ring_nf; omega
  have h100 := Nat.pow_le_pow_left hbase 100
  rw [← pow_mul] at h100
  have a : gates ≤ N^200 := hg.trans h100
  have b : guesses ≤ N^200 := hu.trans h100
  have c : N ≤ N^200 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0<N by omega) (show 1≤200 by decide)
  have lead : W+3*(E+H)+guesses ≤ 6*N^200 := by dsimp [N] at c ⊢; dsimp [N] at b; omega
  have mul : 2*q+1 ≤ 2*N := by dsimp [N]; omega
  have tail : 2*(2*W+3) ≤ 8*N := by dsimp [N]; omega
  have top : N^200 ≤ N^201 := Nat.pow_le_pow_right (by omega) (by decide)
  have absorb : 21 ≤ N^9 := (show 21 ≤ 2^9 by decide).trans (Nat.pow_le_pow_left hN 9)
  refine ⟨b.trans (Nat.pow_le_pow_right (by omega) (by decide : 200 ≤ 210)), ?_⟩
  change size ≤ N^210
  calc
    _ ≤ gates + (W+3*(E+H)+guesses)*(2*q+1) + 2*(2*W+3) := hs
    _ ≤ N^200 + (6*N^200)*(2*N) + 8*N := by gcongr
    _ ≤ 21*N^201 := by
      have hN' := c.trans top
      have prod : (6*N^200)*(2*N) = 12*N^201 := by
        rw [pow_succ N 200]
        change (6*N^200)*(2*N) = (6*2)*(N^200*N)
        exact mul_mul_mul_comm 6 (N^200) 2 N
      rw [prod]
      omega
    _ ≤ N^9 * N^201 := Nat.mul_le_mul_right _ absorb
    _ = N^210 := (pow_add N 9 201).symm

/-- At any of the `D ≤ m` crossing stages, `q + H + E + 2` is at most `(q+2)^2`.
Consequently a bound from the local checker applies with the same polynomial in `q`
to every stage, every orientation, and both sides. -/
theorem factorChecker_stage_budget {q H E D m s : ℕ}
    (hD : D ≤ m) (hm : m ≤ q) (hH : 2*H ≤ q) (hE : E ≤ D*H)
    (h : s ≤ (q+H+E+2)^210) : s ≤ (q+2)^420 := by
  have hE' : E ≤ q^2 := by
    rw [pow_two]
    exact hE.trans (Nat.mul_le_mul (hD.trans hm) (by omega))
  have hb : q+H+E+2 ≤ (q+2)^2 := by ring_nf; omega
  calc
    _ ≤ (q+H+E+2)^210 := h
    _ ≤ ((q+2)^2)^210 := Nat.pow_le_pow_left hb 210
    _ = (q+2)^(2*210) := (pow_mul (q+2) 2 210).symm
    _ = (q+2)^420 := congrArg (fun t : ℕ => (q+2)^t) (by decide : 2*210=420)

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DecisionDeformationCuts
section
/-! # Cutting out an isolated point with one equation per dimension

In the coordinate ring of an affine variety over an extension of an infinite
field, the linear combinations may be chosen over the smaller field. At each
cut we avoid all positive-dimensional components through the given point.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open scoped BigOperators

variable {K R O : Type*} [Field K] [Infinite K] [CommRing R] [Algebra K R]
  [IsNoetherianRing R] [Fintype O]

/-- Evaluate a ground-field linear combination of the equations in the coordinate ring. -/
def cutCombination (H : O → R) (a : O → K) : R := ∑ j, a j • H j

private theorem combination_avoids (H : O → R) {J m : Ideal R}
    (isolated : m ∈ (Ideal.span (Set.range H)).minimalPrimes) :
    ∃ a : O → K, ∀ P ∈ J.minimalPrimes, P < m → cutCombination H a ∉ P := by
  classical
  let bad := {P : Ideal R | P ∈ J.minimalPrimes ∧ P < m}
  have : Finite bad := ((Ideal.finite_minimalPrimes_of_isNoetherianRing R J).subset
    fun _ h => h.1 : bad.Finite).to_subtype
  let forbidden (P : bad) : Submodule K (O → K) :=
    { carrier := {a | cutCombination H a ∈ P.val}
      zero_mem' := by simp [cutCombination]
      add_mem' := by
        intro a b ha hb
        change cutCombination H (a + b) ∈ P.val
        simpa [cutCombination, add_smul, Finset.sum_add_distrib] using P.val.add_mem ha hb
      smul_mem' := by
        intro c a ha
        change cutCombination H (c • a) ∈ P.val
        rw [show cutCombination H (c • a) = c • cutCombination H a by
          simp [cutCombination, Finset.smul_sum, mul_smul]]
        exact P.val.smul_of_tower_mem c ha }
  have proper (P : bad) : forbidden P ≠ ⊤ := by
    intro e
    have le : Ideal.span (Set.range H) ≤ P.val := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      let δ : O → K := Pi.single (M := fun _ : O => K) j (1 : K)
      have hδ : δ ∈ forbidden P := e ▸ Submodule.mem_top
      change cutCombination H δ ∈ P.val at hδ
      simpa [cutCombination, δ, Pi.single_apply, ite_smul] using hδ
    exact P.property.2.not_ge (isolated.2 ⟨P.property.1.isPrime, le⟩ P.property.2.le)
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top forbidden proper
  exact ⟨a, fun P hP hlt => ha ⟨P, hP, hlt⟩⟩

private theorem cut_height_induction (H : O → R) {m : Ideal R}
    (isolated : m ∈ (Ideal.span (Set.range H)).minimalPrimes) (k : ℕ) :
    ∃ a : Fin k → O → K, let J := Ideal.span (Set.range (fun i => cutCombination H (a i)))
      J ≤ m ∧ ∀ P ∈ J.minimalPrimes, P < m → (k : ℕ∞) ≤ P.height := by
  classical
  induction k with
  | zero =>
    exact ⟨Fin.elim0, Ideal.span_le.mpr (by rintro _ ⟨i, _⟩; exact Fin.elim0 i),
      fun _ _ _ => zero_le⟩
  | succ k ih =>
    obtain ⟨a, hJ, hheight⟩ := ih
    let J := Ideal.span (Set.range (fun i => cutCombination H (a i)))
    obtain ⟨c, hc⟩ := combination_avoids (K := K) (J := J) H isolated
    let a' : Fin (k+1) → O → K := Fin.cons (α := fun _ => O → K) c a
    let J' := Ideal.span (Set.range (fun i => cutCombination H (a' i)))
    have hJJ : J ≤ J' := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨i.succ, by simp [a']⟩
    have hcJ : cutCombination H c ∈ J' := Ideal.subset_span ⟨0, by simp [a']⟩
    refine ⟨a', ?_, ?_⟩
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact m.sum_mem fun j _ => m.smul_of_tower_mem _ (isolated.le (Ideal.subset_span ⟨j, rfl⟩))
    · intro P hP hPm
      have : P.IsPrime := hP.isPrime
      obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le (hJJ.trans hP.le)
      have : Q.IsPrime := hQ.isPrime
      have hQm := hQP.trans_lt hPm
      have hlt : Q < P := lt_of_le_of_ne hQP fun e => hc Q hQ hQm (e ▸ hP.le hcJ)
      simpa only [Nat.cast_succ] using (add_le_add_left (hheight Q hQ hQm) 1).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

/-- A point isolated by a system remains isolated by precisely `d` linear
combinations of that system when its maximal ideal has height `d`. The
coefficients are in the ground field even if the equations are over an extension. -/
theorem isolate_by_linear_combinations (H : O → R) (m : Ideal R) {d : ℕ}
    (height : m.height = d) (isolated : m ∈ (Ideal.span (Set.range H)).minimalPrimes) :
    ∃ a : Fin d → O → K,
      m ∈ (Ideal.span (Set.range (fun i => cutCombination H (a i)))).minimalPrimes := by
  obtain ⟨a, hle, hheight⟩ := cut_height_induction (K := K) H isolated d
  have : m.IsPrime := isolated.isPrime
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_minimalPrimes_le hle
  have : P.IsPrime := hP.isPrime
  have he : P = m := by
    by_contra hne
    have hlt := lt_of_le_of_ne hPm hne
    have low := hheight P hP hlt
    have high := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have contra : (d : ℕ∞) + 1 ≤ d := (add_le_add_left low 1).trans (height ▸ high)
    exact (by exact_mod_cast Nat.not_succ_le_self d : ¬ (d : ℕ∞) + 1 ≤ d) contra
  exact ⟨a, he ▸ hP⟩

end Decision

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchJacobianDegree
section


/-! # Clearing the Jacobian determinant on a rational chart

On the finite-parameter locus of Proposition 9.2 write every slice as `numᵢ / den`.
Clearing the derivative matrix gives a polynomial exceptional equation of degree
at most `2 h d` when the numerators and denominator have degree at most `d`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

variable {K L ι σ : Type*} [Field K] [Field L] [Algebra K L]

/-- Partial differentiation does not increase total degree in any characteristic. -/
theorem pderiv_degree (i : σ) (p : MvPolynomial σ K) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le ..).trans ((Finsupp.degree_mono ?_).trans (le_totalDegree ha))
  exact tsub_le_self

variable [Fintype ι] [DecidableEq ι]

/-- Polynomial numerator of the deformed derivative matrix before taking its determinant. -/
noncomputable def jacobianNumerator (t : K) (den : MvPolynomial ι K)
    (num : ι → MvPolynomial ι K) : Matrix ι ι (MvPolynomial ι K) :=
  Matrix.scalar ι (C t * den^2) + Matrix.of fun i j => den * pderiv j (num i) - num i * pderiv j den

/-- The quotient-rule derivative matrix evaluated at the chart coordinates. -/
noncomputable def rationalJacobianAt (z : ι → L) (den : MvPolynomial ι K)
    (num : ι → MvPolynomial ι K) : Matrix ι ι L :=
  Matrix.of fun i j => (aeval z den * aeval z (pderiv j (num i)) -
      aeval z (num i) * aeval z (pderiv j den)) / (aeval z den)^2

omit [Fintype ι] in
private theorem coordinate_derivative (z : ι → L) (D : Derivation K L L) (j : ι)
    (hD : ∀ i, D (z i) = if i = j then 1 else 0) (p : MvPolynomial ι K) :
    D (aeval z p) = aeval z (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C k => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    by_cases hi : i = j
    · subst i
      simp [D.leibniz, hp, hD, smul_eq_mul, mul_comm, add_comm]
    · simp [pderiv_X_of_ne hi, D.leibniz, hp, hD, hi, smul_eq_mul, mul_comm]

omit [Fintype ι] in
/-- The displayed quotient-rule matrix gives the actual coordinate derivations, for
every extension carrying these derivations, including in positive characteristic. -/
theorem derivation_rationalJacobianAt (z : ι → L) (D : Derivation K L L) (j : ι)
    (hD : ∀ i, D (z i) = if i = j then 1 else 0) (den : MvPolynomial ι K)
    (num : ι → MvPolynomial ι K) (i : ι) :
    D (aeval z (num i) / aeval z den) = rationalJacobianAt z den num i j := by
  rw [D.leibniz_div]
  simp only [smul_eq_mul, coordinate_derivative z D j hD, rationalJacobianAt,
    Matrix.of_apply, div_eq_mul_inv, inv_pow]
  ring

/-- Polynomial total degree of the cleared exceptional determinant in the chart variables. -/
theorem jacobianNumerator_det_degree (t : K) (den : MvPolynomial ι K) (num : ι → MvPolynomial ι K)
    {d : ℕ} (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d) :
    (jacobianNumerator t den num).det.totalDegree ≤ Fintype.card ι * (2*d) := by
  have hdd (j) : (pderiv j den).totalDegree ≤ d := (pderiv_degree j _).trans hd
  have hnd (i j) : (pderiv j (num i)).totalDegree ≤ d := (pderiv_degree j _).trans (hn i)
  have hentry (i j : ι) : (jacobianNumerator t den num i j).totalDegree ≤ 2*d := by
    apply (totalDegree_add ..).trans
    apply max_le
    · by_cases h : i = j
      · subst j
        simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
        apply (totalDegree_mul ..).trans
        rw [totalDegree_C, zero_add]
        exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hd)
      · simp [Matrix.scalar, h]
    · apply (totalDegree_sub ..).trans
      rw [two_mul]
      exact max_le ((totalDegree_mul ..).trans (Nat.add_le_add hd (hnd i j)))
        ((totalDegree_mul ..).trans (Nat.add_le_add (hn i) (hdd j)))
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro π _
  apply (totalDegree_smul_le ..).trans
  refine (totalDegree_finsetProd ..).trans ?_
  exact (Finset.sum_le_sum (fun i _ => hentry (π i) i)).trans_eq (by simp)

/-- Evaluation of the cleared determinant agrees with the deformed rational Jacobian
up to the stated nonzero denominator power on the finite-parameter locus. -/
theorem aeval_jacobianNumerator_det (z : ι → L) (t : K) (den : MvPolynomial ι K)
    (num : ι → MvPolynomial ι K) (hd : aeval z den ≠ 0) :
    aeval z (jacobianNumerator t den num).det =
      (aeval z den ^ 2) ^ Fintype.card ι *
        (Matrix.scalar ι (algebraMap K L t) + rationalJacobianAt z den num).det := by
  rw [(aeval z).map_det, ← Matrix.det_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp [jacobianNumerator, rationalJacobianAt, Matrix.scalar, mul_add, mul_comm]
    rw [mul_comm ((aeval z den)^2), div_mul_cancel₀ _ (pow_ne_zero _ hd)]
  · simp [jacobianNumerator, rationalJacobianAt, Matrix.scalar, hij, mul_comm]
    rw [mul_comm ((aeval z den)^2), div_mul_cancel₀ _ (pow_ne_zero _ hd)]

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CoverDeckTower
section


/-!
# Deck residues in the product cover

This specializes the finite-group histogram and deterministic-choice
calculation to the actual quaternion congruence quotients. In the stable
range, one product-tile residue has exactly `7^(3*q)` children.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The deck group is finite by its faithful four-coordinate representation. -/
noncomputable instance deckFintype (l : ℕ) : Fintype (Deck l) := by
  let e := QuaternionAlgebra.equivProd (2 : ZMod (7^l)) 0 3
  let f (x : Deck l) := e (deckAddress l x).val
  have hi : Function.Injective f :=
    e.injective.comp (Units.val_injective.comp (deckAddress_injective l))
  let := Finite.of_injective f hi
  exact Fintype.ofFinite _

/-- Equality of product residue labels is decidable. -/
noncomputable instance deckDecidableEq (l : ℕ) : DecidableEq (Deck l) := Classical.decEq _

theorem gamma_antitone_deck_aux {d l : ℕ} (h : d ≤ l) : gamma l ≤ gamma d := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => exact (gamma_next l).trans ih

/-- Reduction of a tile address to a shallower congruence cover. -/
def deckReduction {d l : ℕ} (h : d ≤ l) : Deck l →* Deck d :=
  QuotientGroup.map _ _ (MonoidHom.id _) (fun _ hx => gamma_antitone_deck_aux h hx)

/-- Every shallower tile has a lift to the deeper cover. -/
theorem deckReduction_surjective {d l : ℕ} (h : d ≤ l) :
    Function.Surjective (deckReduction h) :=
  QuotientGroup.map_surjective_of_surjective _ _ _ QuotientGroup.mk_surjective _

/-- Simultaneous reduction in all surface factors of the product host. -/
def productReduction (q : ℕ) {d l : ℕ} (h : d ≤ l) :
    (Fin q → Deck l) →* (Fin q → Deck d) :=
  MonoidHom.piMap (fun _ => deckReduction h)

/-- All product-tile residues lift independently in every factor. -/
theorem productReduction_surjective (q : ℕ) {d l : ℕ} (h : d ≤ l) :
    Function.Surjective (productReduction q h) :=
  Function.Surjective.piMap (fun _ => deckReduction_surjective h)

/-- The manuscript's conditional deck-translation identity for its actual
product cover, including its kernel-order denominator. -/
theorem deck_residue_correlation (q : ℕ) {d l : ℕ} (h : d ≤ l)
    (a b : (Fin q → Deck l) → ℚ) (c : Fin q → Deck d) :
    let π := productReduction q h
    CoverDeck.residueMean π (fun t => ∑ x, a (t*x)*b x) c =
      (∑ v, CoverDeck.histogram π a (c*v)*CoverDeck.histogram π b v) /
        (CoverDeck.fiber π 1).card :=
  CoverDeck.residueMean_correlation _ (productReduction_surjective q h) a b c

private theorem reduction_comp (q : ℕ) {e d l : ℕ} (he : e ≤ d) (hd : d ≤ l) :
    (productReduction q he) ∘ (productReduction q hd) = productReduction q (he.trans hd) := by
  funext x i
  change deckReduction he (deckReduction hd (x i)) = deckReduction (he.trans hd) (x i)
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) (x i)
  rw [← ha]
  rfl

/-- The deterministic digit decision on p. 21 for the product tower: choosing
the first minimizing child in a supplied address ordering keeps the parent's
conditional expectation bound. -/
theorem choose_product_digit {B : Type*} [Fintype B] (q d l : ℕ) (hd : d+1 ≤ l)
    (prior candidate : B → (Fin q → Deck l) → ℚ) (mean : B → ℚ)
    (c : Fin q → Deck d) (children : List (Fin q → Deck (d+1)))
    (hchildren : ∀ v, v ∈ children ↔ productReduction q (Nat.le_succ d) v = c) :
    let π := productReduction q hd
    ∃ v, CoverDeck.chooseResidue (CoverDeck.conditionalScore π prior candidate mean) children =
        some v ∧ productReduction q (Nat.le_succ d) v = c ∧
      CoverDeck.residueMean π (CoverDeck.increment prior candidate mean) v ≤
        CoverDeck.residueMean (productReduction q ((Nat.le_succ d).trans hd))
          (CoverDeck.increment prior candidate mean) c := by
  have h := CoverDeck.chooseResidue_le_parent (productReduction q hd)
    (productReduction_surjective q hd) (productReduction q (Nat.le_succ d))
    (productReduction_surjective q (Nat.le_succ d)) prior candidate mean c children hchildren
  rwa [reduction_comp] at h

/-- From depth two onwards, every product residue has exactly the fixed
number of children stated in Lemma 5.3. -/
theorem product_children_card (q d : ℕ) (c : Fin q → Deck (d+2)) :
    (CoverDeck.fiber (productReduction q (show d+2 ≤ d+3 by omega)) c).card = 7^(3*q) := by
  let π := productReduction q (show d+2 ≤ d+3 by omega)
  have hs := productReduction_surjective q (show d+2 ≤ d+3 by omega)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := π) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  change Finset.univ.card = ∑ v, (CoverDeck.fiber π v).card at hsum
  simp_rw [CoverDeck.fiber_card_eq_kernel π hs] at hsum
  simp only [Finset.card_univ,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Fintype.card_fun,
    Fintype.card_fin,← Nat.card_eq_fintype_card (α := Deck _),deck_card] at hsum
  have hg : tileCount (d+3) = (7^3)*tileCount (d+2) := by
    rw [tileCount_eq (d+1),tileCount_eq d,pow_succ]; ring
  rw [hg,mul_pow,← pow_mul] at hsum
  rw [CoverDeck.fiber_card_eq_kernel π hs c]
  have hp : 0 < tileCount (d+2)^q := by
    rw [tileCount_eq]; exact pow_pos (Nat.mul_pos (by positivity) tileCount_two_bounds.1) _
  exact Nat.mul_right_cancel hp ((mul_comm _ _).trans hsum.symm)

end Cover

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CoverHeckeDenominators
section


/-!
# Denominators and congruence levels in the quaternion frame motions

The rational element of §5.2 and its inverse have denominator seven. Products
add denominator exponents, and conjugation can use the denominator twice.
Consequently the images of level `l+2a` under such conjugation land in level `l`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix BorderVNP.Hecke
open scoped Matrix

/-- Multiplying a motion and its inverse by `7^a` gives integral quaternions. -/
def Clears (g : SL) (a : ℕ) : Prop :=
  (∃ x : Order, (7:ℝ)^a • (g : Mat) = split x) ∧
    (∃ y : Order, (7:ℝ)^a • ((g⁻¹ : SL) : Mat) = split y)

/-- Inversion preserves the same denominator exponent. -/
theorem Clears.inv {g : SL} {a : ℕ} (h : Clears g a) : Clears g⁻¹ a :=
  ⟨h.2, by simpa using h.1⟩

/-- Multiplying motions adds the two denominator exponents. -/
theorem Clears.mul {g h : SL} {a b : ℕ} (hg : Clears g a) (hh : Clears h b) :
    Clears (g*h) (a+b) := by
  rcases hg with ⟨⟨s,hs⟩,⟨s',hs'⟩⟩
  rcases hh with ⟨⟨t,ht⟩,⟨t',ht'⟩⟩
  refine ⟨⟨s*t, ?_⟩, ⟨t'*s', ?_⟩⟩
  · change (7:ℝ)^(a+b) • ((g : Mat)*(h : Mat)) = _
    rw [map_mul,← hs,← ht,pow_add,smul_mul_assoc,mul_smul_comm,smul_smul]
  · rw [_root_.mul_inv_rev]
    change (7:ℝ)^(a+b) • (((h⁻¹:SL):Mat)*((g⁻¹:SL):Mat)) = _
    rw [map_mul,← ht',← hs',pow_add,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm ((7:ℝ)^a)]

/-- The lattice elements and their inverses are integral. -/
theorem clears_lattice (d : ℕ) {g : SL} (hg : g ∈ (gammaSL d).range) : Clears g 0 := by
  obtain ⟨u, rfl⟩ := hg
  refine ⟨⟨u.val.val, by simp; rfl⟩, ⟨u⁻¹.val.val, ?_⟩⟩
  rw [pow_zero,one_smul,← map_inv]
  rfl

/-- The denominator of the elliptic quaternion and its conjugate is at most seven. -/
theorem clears_elliptic : Clears elliptic 1 := by
  refine ⟨⟨_, by simpa using elliptic_numerator⟩, ⟨⟨-5,0,0,-2⟩, ?_⟩⟩
  rw [pow_one]
  change (7:ℝ) • (((rotation _)⁻¹ : SL) : Mat) = _
  rw [← rotation_neg]
  have h := elliptic_numerator
  ext i j
  have he := congrArg (fun M : Mat => M i j) h
  fin_cases i <;> fin_cases j <;> simp [elliptic,rotation,split, neg_div] at he ⊢ <;> linarith

/-- The level represented in the frame group. -/
noncomputable abbrev lattice (d : ℕ) : Subgroup SL := (gammaSL d).range

private theorem split_depth (d : ℕ) (b : Order) :
    split (atDepth d b) = 1 + (7:ℝ)^d • split b := by
  simp only [atDepth,map_add,map_one,map_zsmul]
  ext i j
  simp [← Int.cast_smul_eq_zsmul ℝ]

/-- Two occurrences of the denominator suffice for conjugation of every element of
the deeper congruence subgroup. -/
theorem conjugate_lattice {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    {u : SL} (hu : u ∈ lattice (d+2*a)) : g*u*g⁻¹ ∈ lattice d := by
  obtain ⟨v,rfl⟩ := hu
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := hg
  obtain ⟨_, b, hb⟩ := v.property
  let x := atDepth d (s*b*t)
  have hm : split x = ((g * gammaSL (d+2*a) v * g⁻¹ : SL) : Mat) := by
    change split (atDepth d (s*b*t)) = (g : Mat) * split v.val.val * ((g⁻¹ : SL) : Mat)
    rw [hb,split_depth,split_depth,map_mul,map_mul,← hs,← ht]
    have h1 : (g : Mat) * ((g⁻¹ : SL) : Mat) = 1 := congrArg (fun a : SL => (a : Mat)) (mul_inv_cancel g)
    simp only [mul_add, add_mul, mul_one, h1, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    rw [pow_add, two_mul, pow_add]
  have hn : norm x = 1 := by
    have hd := det_split x
    rw [hm,(g * gammaSL (d+2*a) v * g⁻¹).property] at hd
    exact_mod_cast hd.symm
  exact ⟨⟨normUnit x hn,hn,s*b*t,rfl⟩,Subtype.ext hm⟩

/-- A chosen Hecke step uses just one denominator seven. -/
theorem clears_step (i : Cosets (intersection (lattice 1) elliptic)) :
    Clears (step (lattice 1) elliptic i) 1 := by
  exact clears_elliptic.mul (clears_lattice 1 i.out.property)

/-- A motion sampled from the j-fold operator uses denominator at most `7^j`. -/
theorem clears_motion (j : ℕ) (w : Fin j → Cosets (intersection (lattice 1) elliptic)) :
    Clears (motion (step (lattice 1) elliptic) j w) j := by
  induction j with
  | zero => exact clears_lattice 1 (Subgroup.one_mem _)
  | succ j ih => exact (ih _).mul (clears_step _)

/-- The subgroup indexing the Hecke branches has finite index for a motion with denominator seven. -/
theorem finite_intersection_of_clears {g : SL} (hg : Clears g 1) :
    Finite (Cosets (intersection (lattice 1) g)) := by
  let e : gamma 1 ≃* lattice 1 := MonoidHom.ofInjective (gammaSL_injective 1)
  let S := (gamma 3).subgroupOf (gamma 1)
  have hs : S.FiniteIndex := by
    constructor
    change tileCount 3 ≠ 0
    rw [tileCount_eq 1]
    exact mul_ne_zero (by norm_num) tileCount_two_bounds.1.ne'
  have hm : (S.map e.toMonoidHom).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective S e.surjective
  have hle : S.map e.toMonoidHom ≤ intersection (lattice 1) g := by
    rintro _ ⟨a, ha, rfl⟩
    change g * gammaSL 1 a * g⁻¹ ∈ lattice 1
    apply conjugate_lattice hg 1
    exact ⟨⟨a.val,ha⟩, rfl⟩
  let : (intersection (lattice 1) g).FiniteIndex := Subgroup.finiteIndex_of_le hle
  exact Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel _).symm

/-- Both correspondence indices for the specific quaternion are finite. -/
theorem finite_elliptic_indices :
    Finite (Cosets (intersection (lattice 1) elliptic)) ∧
      Finite (Cosets (intersection (lattice 1) elliptic⁻¹)) :=
  ⟨finite_intersection_of_clears clears_elliptic, finite_intersection_of_clears clears_elliptic.inv⟩

/-- Any larger common denominator exponent also clears the motion. -/
theorem Clears.mono {g : SL} {a b : ℕ} (h : Clears g a) (hle : a ≤ b) : Clears g b := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hle
  have hc {M : Mat} {s : Order} (hs : (7:ℝ)^a • M = split s) :
      ∃ x : Order, (7:ℝ)^(a+c) • M = split x := by
    refine ⟨(7:ℤ)^c • s, ?_⟩
    rw [map_zsmul, ← hs, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, pow_add]
    push_cast
    rw [mul_comm]
  exact ⟨h.1.elim fun _ hs => hc hs, h.2.elim fun _ hs => hc hs⟩

/-- Mapping a lattice and motion through a homomorphism preserves finiteness of
the set of Hecke branches, including when the map has a central kernel. -/
theorem finite_map_branches {G P : Type*} [Group G] [Group P] (Γ : Subgroup G) (z : G)
    (p : G →* P) [Finite (Cosets (intersection Γ z))] :
    Finite (Cosets (intersection (Γ.map p) (p z))) := by
  let S := intersection Γ z
  have hq : Finite (Γ ⧸ S) := Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel S)
  have hs : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hm : (S.map (p.subgroupMap Γ)).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective S (p.subgroupMap_surjective Γ)
  have hle : S.map (p.subgroupMap Γ) ≤ intersection (Γ.map p) (p z) := by
    rintro _ ⟨a, ha, rfl⟩
    change p z * p a.val * (p z)⁻¹ ∈ Γ.map p
    exact ⟨z*a.val*z⁻¹,ha,by simp⟩
  let : (intersection (Γ.map p) (p z)).FiniteIndex := Subgroup.finiteIndex_of_le hle
  exact Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel _).symm

/-- Projection from the double cover to the actual projective frame group. -/
abbrev project : SL →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ :=
  QuotientGroup.mk' (Subgroup.center SL)

/-- The integral lattice and its projective image are countable. -/
theorem countable_projective_lattice (d : ℕ) : Countable ((lattice d).map project) := by
  let : Countable Order := (QuaternionAlgebra.equivProd (2:ℤ) 0 3).injective.countable
  let : Countable Orderˣ := Units.val_injective.countable
  let : Countable (lattice d) := (gammaSL d).rangeRestrict_surjective.countable
  exact (project.subgroupMap_surjective _).countable

/-- Finite degree of both projective frame correspondences for the quaternion. -/
theorem finite_projective_indices :
    Finite (Cosets (intersection ((lattice 1).map project) (project elliptic))) ∧
    Finite (Cosets (intersection ((lattice 1).map project) (project elliptic)⁻¹)) := by
  have h₁ := finite_elliptic_indices.1
  have h₂ := finite_elliptic_indices.2
  exact ⟨finite_map_branches _ _ project, by
    rw [← map_inv]
    exact finite_map_branches _ _ project⟩

/-- Every sample in the projective frame correspondence lifts to a rational motion
with both denominators bounded by the common averaging length exponent. -/
theorem lift_projective_sample (n : ℕ)
    (s : Samples (Cosets (intersection ((lattice 1).map project) (project elliptic))) n) :
    ∃ g : SL, Clears g n ∧ project g =
      motion (step ((lattice 1).map project) (project elliptic)) s.1.val s.2 := by
  let I := Cosets (intersection ((lattice 1).map project) (project elliptic))
  have letters (i : I) : ∃ g : SL, Clears g 1 ∧
      project g = step ((lattice 1).map project) (project elliptic) i := by
    obtain ⟨v,hv,e⟩ := i.out.property
    exact ⟨elliptic*v,clears_elliptic.mul (clears_lattice 1 hv),by rw [map_mul,e]; rfl⟩
  have words (j : ℕ) (w : Fin j → I) : ∃ g : SL, Clears g j ∧ project g =
      motion (step ((lattice 1).map project) (project elliptic)) j w := by
    induction j with
    | zero => exact ⟨1, clears_lattice 1 (Subgroup.one_mem _), map_one project⟩
    | succ j ih =>
      obtain ⟨g,hg,eg⟩ := ih (Fin.tail w)
      obtain ⟨v,hv,ev⟩ := letters (w 0)
      exact ⟨g*v,hg.mul hv,by rw [map_mul,eg,ev]; rfl⟩
  obtain ⟨g,h,e⟩ := words s.1.val s.2
  exact ⟨g,h.mono (Nat.le_of_lt_succ s.1.isLt),e⟩

end Cover.Frame

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CoverProductSamples
section


/-!
# Exact finite rational expansion of independently sampled frame motions

One sample chooses a word length and the letters of the word. A product sample chooses
one such word per factor. Distinct samples that reach the same point contribute separately,
as they do in the Cesàro law.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Set Finset
open scoped ENNReal Classical

variable {G I : Type*} [Group G] (Γ : Subgroup G) (z : G)
    [Fintype (Cosets (intersection Γ z))] [Fintype I]

/-- Words for a simultaneous motion, one independent word for each factor. -/
abbrev ProductSample (I : Type*) (n : ℕ) := I → Samples (Cosets (intersection Γ z)) n

/-- Exact rational probability of a tuple of motion words. -/
noncomputable def productWeight (n : ℕ) (w : ProductSample Γ z I n) : ℚ :=
  ∏ i, weight _ n (w i)

/-- Every tuple of words in the product support has positive probability. -/
theorem productWeight_pos (n : ℕ) (w : ProductSample Γ z I n) : 0 < productWeight Γ z n w := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  exact Finset.prod_pos fun i _ => weight_pos n (w i)

/-- The rational probabilities of all independent word tuples add to one. -/
theorem sum_productWeight (n : ℕ) : ∑ w : ProductSample Γ z I n, productWeight Γ z n w = 1 := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  simp [productWeight, ← Fintype.prod_sum, sum_weight]

/-- Images of the starting frames under the actual tuple of words. -/
noncomputable def productPoint (n : ℕ) (x : I → G) (w : ProductSample Γ z I n) : I → Cosets Γ :=
  fun i => coset Γ (motion (step Γ z) (w i).1 (w i).2 * x i)

variable [MeasurableSpace (Cosets Γ)]

/-- The actual independent product of Cesàro word laws is the finite sum of the rationally
weighted Dirac masses of simultaneous motions. -/
theorem productLaw_eq_samples (n : ℕ) (x : I → G) :
    (productLaw Γ z n x).toMeasure =
      ∑ w : ProductSample Γ z I n, ENNReal.ofReal (productWeight Γ z n w : ℝ) •
        Measure.dirac (productPoint Γ z n x w) := by
  classical
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  change Measure.pi (fun i => (wordLaw Γ z n (x i)).toMeasure) = _
  apply Measure.pi_eq
  intro S hS
  have hbox := MeasurableSet.univ_pi hS
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hbox]
  simp only [wordLaw, ProbabilityMeasure.coe_mk, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ (hS _), Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  have hweight : ENNReal.ofReal (productWeight Γ z n w : ℝ) =
      ∏ i, ENNReal.ofReal (weight _ n (w i) : ℝ) := by
    simp only [productWeight, Rat.cast_prod]
    exact ENNReal.ofReal_prod_of_nonneg fun _ _ => Rat.cast_nonneg.mpr (weight_pos ..).le
  by_cases h : ∀ i, productPoint Γ z n x w i ∈ S i
  · rw [Set.indicator_of_mem (Set.mem_univ_pi.mpr h), Pi.one_apply, mul_one, hweight]
    apply Finset.prod_congr rfl
    intro i _
    simp only [productPoint] at h
    rw [Set.indicator_of_mem (h i), Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem (fun hs => h (Set.mem_univ_pi.mp hs)), mul_zero]
    push Not at h
    obtain ⟨i,hi⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [productPoint] at hi
    rw [Set.indicator_of_notMem hi, mul_zero]

/-- Probability of any measurable event is its finite rational weighted indicator sum.
The statement includes tests pulled back from position, direction, or crossing bins. -/
theorem productLaw_real (n : ℕ) (x : I → G) (B : Set (I → Cosets Γ)) (hB : MeasurableSet B) :
    (productLaw Γ z n x).toMeasure.real B =
      ∑ w : ProductSample Γ z I n, (productWeight Γ z n w : ℝ) *
        B.indicator 1 (productPoint Γ z n x w) := by
  rw [Measure.real, productLaw_eq_samples]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro w _
    by_cases h : productPoint Γ z n x w ∈ B <;>
      simp [h, Rat.cast_nonneg.mpr (productWeight_pos Γ z n w).le]
  · intro w _
    by_cases h : productPoint Γ z n x w ∈ B <;> simp [h]

end Hecke

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0084x4
section


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzFrames
section
/-!
# Compact quaternion frame quotients

Every frame orbit has a bounded representative, and only finitely many integral
quaternion matrices lie in any fixed compact matrix set. In particular, deeply
enough in the congruence tower a compact set contains only the identity among
the subgroup matrices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set

/-- The level group, as a subgroup of the real determinant-one matrices. -/
noncomputable abbrev frameGroup (l : ℕ) := (gammaSL l).range

/-- Compactness of the frame quotient, with the congruence group acting on the left. -/
instance compactFrameQuotient (l : ℕ) : CompactSpace (BorderVNP.Hecke.Cosets (frameGroup l)) := by
  obtain ⟨K,hK,hmeet⟩ := exists_compact_representatives l
  let q := BorderVNP.Hecke.coset (frameGroup l)
  have himg : q '' K = univ := by
    apply eq_univ_iff_forall.mpr
    intro z
    induction z using Quotient.inductionOn with
    | _ g =>
      obtain ⟨u,hu⟩ := hmeet g
      refine ⟨gammaSL l u * g,hu,Quotient.sound ?_⟩
      apply QuotientGroup.rightRel_apply.mpr
      simp
  exact ⟨himg ▸ hK.image (show Continuous q from continuous_quot_mk)⟩

/-- Linear reconstruction of the four quaternion coordinates from a real matrix. -/
noncomputable def extract (A : Mat) : Fin 4 → ℝ :=
  ![(A 0 0 + A 1 1)/2, (A 0 0 - A 1 1)/(2*Real.sqrt 2),
    (A 0 1 / 3 + A 1 0)/2, (A 0 1 / 3 - A 1 0)/(2*Real.sqrt 2)]

private theorem extract_continuous : Continuous extract := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [extract] <;> fun_prop

private theorem extract_split (x : Order) :
    extract (split x) = fun i => (↑(QuaternionAlgebra.equivTuple 2 0 3 x i) : ℝ) := by
  funext i
  have ht : Real.sqrt 2 ≠ 0 := by positivity
  fin_cases i <;> simp [split,extract,QuaternionAlgebra.equivTuple_apply] <;>
    field_simp <;> ring

/-- Only finitely many integral quaternions are represented in a compact set of matrices. -/
theorem split_preimage_compact_finite {K : Set Mat} (hK : IsCompact K) :
    (split ⁻¹' K).Finite := by
  let c (a : Fin 4 → ℤ) := fun i => (a i : ℝ)
  have hce : Topology.IsClosedEmbedding c :=
    Topology.IsClosedEmbedding.piMap (fun _ : Fin 4 => Int.isClosedEmbedding_coe_real)
  have hc := (hce.isCompact_preimage (hK.image extract_continuous)).finite_of_discrete
  apply (hc.preimage (QuaternionAlgebra.equivTuple 2 0 3).injective.injOn).subset
  intro x hx
  exact ⟨split x,hx,extract_split x⟩

/-- Each compact matrix region eventually avoids every nonidentity member of a level group. -/
theorem eventually_identity_on_compact {K : Set Mat} (hK : IsCompact K) :
    ∃ l, ∀ d ≥ l, ∀ u : gamma d, split u.val.val ∈ K → u.val = 1 := by
  classical
  let E := {u : Orderˣ | split u.val ∈ K ∧ u ≠ 1}
  have hf : E.Finite := (split_preimage_compact_finite hK).preimage Units.val_injective.injOn
    |>.subset (fun _ hx => hx.1)
  have h (u : E) : ∃ d, u.val ∉ gamma (d+1) := by
    by_contra! hn
    exact u.property.2 (eq_one_of_mem_all hn)
  choose d hd using h
  let := hf.fintype
  let l := (Finset.univ.image d).sup id + 1
  refine ⟨l,?_⟩
  intro n hn u hu
  by_contra hne
  let v : E := ⟨u.val,hu,hne⟩
  have hi : d v ≤ (Finset.univ.image d).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem d (Finset.mem_univ v))
  exact hd v (gamma_antitone (show d v + 1 ≤ n by dsimp [l] at hn; omega) u.2)

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzTile
section
/-!
# Measurable fundamental tiles for the frame action

A compact window meets every orbit, and the window contains only finitely many
representatives of a given orbit. Taking the lexicographically least matrix in
each such finite set produces a bounded Borel tile with exact boundary choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set MeasureTheory
open scoped MatrixGroups

/-- The Borel σ-algebra on the real frame group. -/
local instance frameMeasurableSpace : MeasurableSpace SL(2,ℝ) := borel _
/-- The frame-group measurable structure is its topological Borel structure. -/
local instance frameBorelSpace : BorelSpace SL(2,ℝ) := ⟨rfl⟩

/-- Countability of the integral quaternion group follows from its four integer coordinates. -/
instance countableGamma (l : ℕ) : Countable (gamma l) := by
  apply Function.Injective.countable (f := fun u : gamma l => QuaternionAlgebra.equivTuple 2 0 3 u.val.val)
  exact (QuaternionAlgebra.equivTuple 2 0 3).injective.comp
    (Units.val_injective.comp Subtype.val_injective)

private def rankMatrix (g : SL(2,ℝ)) : ℝ ×ₗ ℝ ×ₗ ℝ ×ₗ ℝ :=
  toLex (g 0 0,toLex (g 0 1,toLex (g 1 0,g 1 1)))

private theorem rankMatrix_inj : Function.Injective rankMatrix := by
  intro g h he
  apply Subtype.ext
  have e : (g 0 0,(g 0 1,(g 1 0,g 1 1))) = (h 0 0,(h 0 1,(h 1 0,h 1 1))) := he
  simp only [Prod.mk.injEq] at e
  ext i j; fin_cases i <;> fin_cases j
  exacts [e.1,e.2.1,e.2.2.1,e.2.2.2]

private theorem rank_le_measurable (a : SL(2,ℝ)) :
    MeasurableSet {g : SL(2,ℝ) | rankMatrix g ≤ rankMatrix (a*g)} := by
  have hlt (i j : Fin 2) : MeasurableSet {g : SL(2,ℝ) | g i j < (a*g) i j} :=
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have heq (i j : Fin 2) : MeasurableSet {g : SL(2,ℝ) | g i j = (a*g) i j} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have hle : MeasurableSet {g : SL(2,ℝ) | g 1 1 ≤ (a*g) 1 1} :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  simp only [rankMatrix,Prod.Lex.toLex_le_toLex]
  exact (hlt 0 0).union ((heq 0 0).inter ((hlt 0 1).union ((heq 0 1).inter
    ((hlt 1 0).union ((heq 1 0).inter hle)))))

private theorem finite_window (l : ℕ) {K : Set SL(2,ℝ)} (hK : IsCompact K) (g : SL(2,ℝ)) :
    {u : gamma l | gammaSL l u * g ∈ K}.Finite := by
  let L := (fun a : SL(2,ℝ) => (a*g⁻¹).val) '' K
  have hL : IsCompact L := hK.image (by fun_prop)
  let v (u : gamma l) := u.val.val
  have hi : Function.Injective v := Units.val_injective.comp Subtype.val_injective
  apply ((split_preimage_compact_finite hL).preimage hi.injOn).subset
  intro u hu
  refine ⟨gammaSL l u*g,hu,?_⟩
  change (gammaSL l u*g*g⁻¹).val = (gammaSL l u).val
  rw [mul_inv_cancel_right]

/-- A bounded Borel fundamental set for the actual right cosets of each quaternion level group. -/
theorem exists_measurable_frame_tile (l : ℕ) :
    ∃ K D : Set SL(2,ℝ), IsCompact K ∧ D ⊆ K ∧ MeasurableSet D ∧
      BorderVNP.Hecke.ExactTile (frameGroup l) D := by
  classical
  obtain ⟨K,hK,hmeet⟩ := exists_compact_representatives l
  let D := {g : SL(2,ℝ) | g ∈ K ∧ ∀ u : gamma l,
    gammaSL l u*g ∈ K → rankMatrix g ≤ rankMatrix (gammaSL l u*g)}
  refine ⟨K,D,hK,fun _ h => h.1,?_,?_⟩
  · change MeasurableSet (K ∩ {g : SL(2,ℝ) | ∀ u : gamma l, _})
    apply hK.isClosed.measurableSet.inter
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro u
    change MeasurableSet {g : SL(2,ℝ) | g ∈ (fun z => gammaSL l u*z) ⁻¹' K →
      rankMatrix g ≤ rankMatrix (gammaSL l u*g)}
    rw [show {g : SL(2,ℝ) | g ∈ (fun z => gammaSL l u*z) ⁻¹' K →
      rankMatrix g ≤ rankMatrix (gammaSL l u*g)} =
      ((fun z => gammaSL l u*z) ⁻¹' K)ᶜ ∪ {g | rankMatrix g ≤ rankMatrix (gammaSL l u*g)} by
        ext; simp [imp_iff_not_or]]
    exact ((hK.isClosed.preimage (by fun_prop)).measurableSet.compl).union (rank_le_measurable _)
  · intro g
    let s := (finite_window l hK g).toFinset
    obtain ⟨j,hj⟩ := hmeet g
    have hs : s.Nonempty := ⟨j,(finite_window l hK g).mem_toFinset.mpr hj⟩
    obtain ⟨u,hu,hmin⟩ := s.exists_min_image (fun u => rankMatrix (gammaSL l u*g)) hs
    have hD : gammaSL l u*g ∈ D := by
      refine ⟨(finite_window l hK g).mem_toFinset.mp hu,?_⟩
      intro v hv
      have hmem : v*u ∈ s := (finite_window l hK g).mem_toFinset.mpr
        (by change gammaSL l (v*u)*g ∈ K; simpa only [map_mul,mul_assoc] using hv)
      simpa only [map_mul,mul_assoc] using hmin _ hmem
    refine ⟨⟨gammaSL l u,u,rfl⟩,hD,?_⟩
    rintro ⟨a,v,rfl⟩ hv
    change gammaSL l v*g ∈ D at hv
    have huv := hD.2 (v*u⁻¹)
    have hvu := hv.2 (u*v⁻¹)
    simp only [map_mul,map_inv,mul_assoc,inv_mul_cancel_left] at huv hvu
    exact Subtype.ext (mul_right_cancel (rankMatrix_inj (le_antisymm (hvu hD.1) (huv hv.1))))

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzPlane
section
/-!
# Proper and cocompact congruence actions on the hyperbolic plane

The geometric tile host in §5.1 uses the curvature-minus-one upper half-plane.
The integral matrix representation acts properly, cocompactly and freely at
every positive level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane
open scoped MatrixGroups Pointwise

/-- The integral units at a level taking some point of `A` into `B`. -/
def movers (l : ℕ) (A B : Set ℍ) : Set (gamma l) :=
  {u | ((gammaSL l u) • A ∩ B).Nonempty}

/-- Properness of the real special-linear action and discreteness of the quaternion order give
finitely many possible translates intersecting any two fixed compact regions. -/
theorem finite_movers (l : ℕ) {A B : Set ℍ} (hA : IsCompact A) (hB : IsCompact B) :
    (movers l A B).Finite := by
  let S := {g : SL(2,ℝ) | (g • A ∩ B).Nonempty}
  have hc : IsCompact S := ProperSMul.isCompact_setOfPred_inter_nonempty hA hB
  let v (u : gamma l) := u.val.val
  have hi : Function.Injective v := Units.val_injective.comp Subtype.val_injective
  apply ((split_preimage_compact_finite (hc.image continuous_subtype_val)).preimage hi.injOn).subset
  intro u hu
  exact ⟨gammaSL l u,hu,rfl⟩

/-- Freeness of the action of each positive congruence level. -/
theorem eq_one_of_fix {l : ℕ} (u : gamma (l+1)) (z : ℍ) (hf : gammaSL (l+1) u • z = z) :
    u = 1 := by
  classical
  have hpow (k : ℕ) : gammaSL (l+1) (u^k) • z = z := by
    induction k with
    | zero => simp
    | succ k h => rw [pow_succ,map_mul,mul_smul,hf,h]
  have hfins := finite_movers (l+1) (isCompact_singleton (x := z)) (isCompact_singleton (x := z))
  let := hfins.fintype
  let f (k : ℕ) : movers (l+1) {z} {z} :=
    ⟨u^k, z, ⟨z,rfl,hpow k⟩,rfl⟩
  have hfin : IsOfFinOrder u := by
    by_contra hn
    apply not_injective_infinite_finite f
    intro i j hij
    exact (injective_pow_iff_not_isOfFinOrder.mpr hn) (congrArg Subtype.val hij)
  obtain ⟨k,hk,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  apply Subtype.ext
  exact eq_one_of_finite_order (gamma_le_one l u.2)
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,congrArg Subtype.val he⟩)

/-- In particular no central sign is collapsed on passing to the projective special linear group. -/
theorem gammaPSL_injective (l : ℕ) :
    Function.Injective ((QuotientGroup.mk' (Subgroup.center SL(2,ℝ))).comp (gammaSL (l+1))) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro u hu
  have hc : gammaSL (l+1) u ∈ Subgroup.center SL(2,ℝ) := (QuotientGroup.eq_one_iff _).mp hu
  obtain ⟨a,ha,he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  have hg : (gammaSL (l+1) u)^2 = 1 := by
    apply Subtype.ext
    change ((gammaSL (l+1) u).val)^2 = (1 : Mat)
    rw [← he,← map_pow]
    have h2 : a^2 = 1 := by simpa using ha
    rw [h2,map_one]
  have hpow : u^2 = 1 := gammaSL_injective _ (by rw [map_pow,hg,map_one])
  exact Subtype.ext (eq_one_of_finite_order (gamma_le_one l u.2)
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,congrArg Subtype.val hpow⟩))

/-- Every point lies within one uniform radius of some translate of the base site. -/
theorem orbit_covers_balls (l : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ z : ℍ,
    ∃ u : gamma l, dist z (gammaSL l u • I) ≤ R := by
  obtain ⟨K,hK,hmeet⟩ := exists_compact_representatives l
  have hi : IsCompact ((fun g : SL(2,ℝ) => g • I) '' K) := hK.image (by fun_prop)
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall I).mp hi.isBounded
  refine ⟨max r 0,le_max_right _ _,?_⟩
  intro z
  obtain ⟨u,hu⟩ := hmeet z.toSL2R
  have hm := hr ⟨gammaSL l u * z.toSL2R,hu,rfl⟩
  change dist ((gammaSL l u * z.toSL2R) • I) I ≤ r at hm
  rw [mul_smul,toSL2R_smul_I] at hm
  refine ⟨u⁻¹,?_⟩
  rw [← dist_smul (gammaSL l u) z, map_inv,smul_inv_smul]
  exact hm.trans (le_max_left _ _)

/-- A compact set of plane points has only finitely many orbit-site addresses. -/
theorem finite_sites (l : ℕ) {K : Set ℍ} (hK : IsCompact K) :
    {u : gamma l | gammaSL l u • I ∈ K}.Finite :=
  (finite_movers l (isCompact_singleton (x := I)) hK).subset
    (fun u hu => ⟨gammaSL l u • I,⟨I,rfl,rfl⟩,hu⟩)

/-- The closed Dirichlet tile about the base site. Boundary ties are included. -/
def dirichlet (l : ℕ) : Set ℍ := {z | ∀ u : gamma l, dist z I ≤ dist z (gammaSL l u • I)}

/-- The closed tile is contained in a uniform ball. -/
theorem dirichlet_bounded (l : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ dirichlet l ⊆ Metric.closedBall I R := by
  obtain ⟨R,hR,hc⟩ := orbit_covers_balls l
  refine ⟨R,hR,?_⟩
  intro z hz
  obtain ⟨u,hu⟩ := hc z
  exact (hz u).trans hu

/-- Compactness of each closed Dirichlet tile in the hyperbolic metric. -/
theorem dirichlet_compact (l : ℕ) : IsCompact (dirichlet l) := by
  obtain ⟨R,_,h⟩ := dirichlet_bounded l
  apply (ProperSpace.isCompact_closedBall I R).of_isClosed_subset _ h
  rw [show dirichlet l = ⋂ u : gamma l, {z : ℍ | dist z I ≤ dist z (gammaSL l u • I)} by
    ext z; simp [dirichlet]]
  exact isClosed_iInter (fun _ => isClosed_le (by fun_prop) (by fun_prop))

/-- Every orbit meets the compact tile, by minimizing over finitely many possible nearest sites. -/
theorem exists_mem_dirichlet (l : ℕ) (z : ℍ) : ∃ u : gamma l, gammaSL l u • z ∈ dirichlet l := by
  classical
  let K := Metric.closedBall z (dist z I)
  have hfin := finite_sites l (ProperSpace.isCompact_closedBall z (dist z I))
  let s := hfin.toFinset
  have hone : (1 : gamma l) ∈ s := by
    apply hfin.mem_toFinset.mpr
    simp [Metric.mem_closedBall,dist_comm]
  obtain ⟨u,hu,hmin⟩ := s.exists_min_image (fun v => dist z (gammaSL l v • I)) ⟨1,hone⟩
  have best (v : gamma l) : dist z (gammaSL l u • I) ≤ dist z (gammaSL l v • I) := by
    by_cases hv : v ∈ s
    · exact hmin v hv
    · have hv' : ¬ dist z (gammaSL l v • I) ≤ dist z I := by
        intro he
        apply hv
        exact hfin.mem_toFinset.mpr (by simpa [Metric.mem_closedBall,dist_comm] using he)
      have he := hmin 1 hone
      simp only [map_one,one_smul] at he
      exact he.trans (le_of_not_ge hv')
  refine ⟨u⁻¹,?_⟩
  intro v
  rw [← dist_smul (gammaSL l u) (gammaSL l u⁻¹ • z),map_inv,smul_inv_smul]
  rw [← dist_smul (gammaSL l u) ((gammaSL l u)⁻¹ • z),smul_inv_smul,← mul_smul,← map_mul]
  exact best (u*v)

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverFrameQuotientTopology
section
/-! # Topology and Borel structure of the quaternion frame quotient -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix Set Hecke MeasureTheory TopologicalSpace

/-- The real frame group has the topology induced by its closed matrix embedding. -/
instance : LocallyCompactSpace SL := by
  let : LocallyCompactSpace Mat := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  exact SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

/-- The real frame group is second countable. -/
instance : SecondCountableTopology SL := by
  let : SecondCountableTopology Mat := inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  exact SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology

/-- The closed matrix embedding supplies a Polish topology. -/
instance : PolishSpace SL := by
  let : PolishSpace Mat := inferInstanceAs (PolishSpace (Fin 2 → Fin 2 → ℝ))
  exact SpecialLinearGroup.isClosedEmbedding_val.polishSpace

/-- Frame events are measured in the Borel sigma-algebra. -/
noncomputable instance : MeasurableSpace SL := borel SL

instance : BorelSpace SL := ⟨rfl⟩

/-- Each congruence lattice is countable. -/
instance frameGroup_countable (l : ℕ) : Countable (frameGroup l) := by
  let : Countable Order := (QuaternionAlgebra.equivTuple 2 0 3).injective.countable
  let : Countable Orderˣ := Units.val_injective.countable
  apply Function.Surjective.countable (f := (gammaSL l).rangeRestrict)
  rintro ⟨a, u, rfl⟩
  exact ⟨u, rfl⟩

/-- The frame lattice has finite intersection with every compact subset of the frame group. -/
theorem finite_inter_compact (l : ℕ) {K : Set SL} (hK : IsCompact K) :
    ((frameGroup l : Set SL) ∩ K).Finite := by
  let F : Set Mat := Subtype.val '' K
  have hF : IsCompact F := hK.image SpecialLinearGroup.isClosedEmbedding_val.continuous
  apply (((split_preimage_compact_finite hF).image split).preimage Subtype.val_injective.injOn).subset
  rintro A ⟨⟨u,rfl⟩, hu⟩
  exact ⟨u.val.val, ⟨gammaSL l u, hu, rfl⟩, rfl⟩

/-- The represented level group is closed in the real frame group. -/
theorem frameGroup_closed (l : ℕ) : IsClosed (frameGroup l : Set SL) :=
  (CompactlyGeneratedSpace.isClosed_iff_of_t2 _).mpr fun _ hK => (finite_inter_compact l hK).isClosed

/-- Two frame cosets are separated because the difference map detects the closed subgroup. -/
instance frameQuotient_t2 (l : ℕ) : T2Space (Cosets (frameGroup l)) := by
  apply (t2Space_iff_of_isOpenQuotientMap (coset_openQuotient (frameGroup l))).mpr
  have he : {v : SL × SL | coset (frameGroup l) v.1 = coset (frameGroup l) v.2} =
      (fun v : SL × SL => v.2 * v.1⁻¹) ⁻¹' (frameGroup l : Set SL) := by
    ext v
    exact Quotient.eq.trans QuotientGroup.rightRel_apply
  rw [he]
  exact (frameGroup_closed l).preimage (continuous_snd.mul continuous_fst.inv)

/-- The orbit quotient is second countable, since the frame projection is open. -/
instance frameQuotient_secondCountable (l : ℕ) : SecondCountableTopology (Cosets (frameGroup l)) :=
  Topology.IsOpenQuotientMap.secondCountableTopology (coset_openQuotient (frameGroup l))

/-- The compact Hausdorff frame quotient is metrizable. -/
theorem frameQuotient_metrizable (l : ℕ) : MetrizableSpace (Cosets (frameGroup l)) := inferInstance

/-- The quotient measurable structure is exactly the Borel sigma-algebra. -/
theorem frameQuotient_borel (l : ℕ) : BorelSpace (Cosets (frameGroup l)) := inferInstance

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverFrameNormalizedHaar
section
/-! # Normalized Haar measure with full support on the quaternion frame quotient -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Matrix Set Hecke
open scoped ENNReal Pointwise

/-- The normalized measure of a tile induces a probability measure on frame cosets. -/
theorem tileHaar_probability (l : ℕ) (μ : Measure SL) {D : Set SL} (hmass : μ D = 1) :
    IsProbabilityMeasure (tileHaar (frameGroup l) μ D) := by
  constructor
  have hq : Measurable (coset (frameGroup l)) :=
    measurable_quotient_mk' (s := QuotientGroup.rightRel (frameGroup l))
  simp [tileHaar, Measure.map_apply hq, hmass]

private theorem preimage_invariant (l : ℕ) (U : Set (Cosets (frameGroup l)))
    (a : frameGroup l) : a • (coset (frameGroup l) ⁻¹' U) = coset (frameGroup l) ⁻¹' U := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change coset (frameGroup l) ((a : SL)⁻¹ * x) ∈ U ↔ coset (frameGroup l) x ∈ U
  have e : coset (frameGroup l) ((a : SL)⁻¹ * x) = coset (frameGroup l) x := by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    simp
  rw [e]

/-- Every nonempty open set of frames has positive measure, for any Borel exact tile and
any nonzero Haar normalization on the ambient group. -/
theorem tileHaar_openPos (l : ℕ) (μ : Measure SL) [μ.IsHaarMeasure] {D : Set SL}
    (hD : MeasurableSet D) (hd : ExactTile (frameGroup l) D) :
    (tileHaar (frameGroup l) μ D).IsOpenPosMeasure := by
  constructor
  intro U hU hne hz
  let A := coset (frameGroup l) ⁻¹' U
  have hA : IsOpen A := hU.preimage (coset_openQuotient _).continuous
  have hn : A.Nonempty := hne.preimage (coset_openQuotient _).surjective
  apply hA.measure_ne_zero μ hn
  have hfund : IsFundamentalDomain (frameGroup l) D μ := .mk' hD.nullMeasurableSet hd
  apply hfund.measure_zero_of_invariant A (preimage_invariant l U)
  have hq : Measurable (coset (frameGroup l)) :=
    measurable_quotient_mk' (s := QuotientGroup.rightRel (frameGroup l))
  change (μ.restrict D).map (coset (frameGroup l)) U = 0 at hz
  rw [Measure.map_apply hq hU.measurableSet] at hz
  change (μ.restrict D) A = 0 at hz
  rwa [Measure.restrict_apply hA.measurableSet] at hz

/-- A normalized Haar measure and exact Borel tile for every level of the compact frame
quotient. In particular all measure hypotheses of the finite Hecke correspondence and its
uniform convergence theorem are available at the base level. -/
theorem exists_normalized_frameHaar (l : ℕ) :
    ∃ (μ : Measure SL) (D : Set SL), μ.IsHaarMeasure ∧ MeasurableSet D ∧
      ExactTile (frameGroup l) D ∧ μ D = 1 ∧ IsProbabilityMeasure (tileHaar (frameGroup l) μ D) ∧
      (tileHaar (frameGroup l) μ D).IsOpenPosMeasure := by
  obtain ⟨K,D,hK,hDK,hD,hd⟩ := exists_measurable_frame_tile l
  let μ : Measure SL := Measure.haar
  have hfund : IsFundamentalDomain (frameGroup l) D μ := .mk' hD.nullMeasurableSet hd
  have hp : μ D ≠ 0 := hfund.measure_ne_zero (NeZero.ne μ)
  have hf : μ D ≠ ∞ := ((measure_mono hDK).trans_lt (hK.measure_lt_top (μ := μ))).ne
  let ν := (μ D)⁻¹ • μ
  have hν : ν.IsHaarMeasure := Measure.IsHaarMeasure.smul μ
    (ENNReal.inv_ne_zero.mpr hf) (ENNReal.inv_ne_top.mpr hp)
  have hm : ν D = 1 := by
    simpa only [ν, _root_.smul_apply, smul_eq_mul] using ENNReal.inv_mul_cancel hp hf
  exact ⟨ν, D, hν, hD, hd, hm, tileHaar_probability l ν hm, tileHaar_openPos l ν hD hd⟩

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverFrameCoordinates
section
/-! # Position and fiber coordinates for real special-linear frames

The standard section of the action at `I` has positive diagonal. The remaining matrix
fixes `I` and is precisely a unit complex rotation. This circle is the double cover of the
physical unit tangent circle; a fiber parameter `w` rotates a tangent vector by `w²`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix UpperHalfPlane

/-- Standard orthogonal matrices fixing `I` in the upper half plane. -/
noncomputable def spin (w : Circle) : SL :=
  ⟨!![(w : ℂ).re, (w : ℂ).im; -(w : ℂ).im, (w : ℂ).re], by
    simpa [Matrix.det_fin_two, Complex.normSq_apply] using w.normSq_coe⟩

/-- Multiplication on the rotation circle agrees with multiplication of its frame matrices. -/
theorem spin_mul (a b : Circle) : spin (a*b) = spin a * spin b := by
  apply Subtype.ext
  change (spin (a*b) : Mat) = (spin a : Mat) * (spin b : Mat)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

/-- A point in the rotation fiber fixes `I`. -/
theorem spin_fixes_I (w : Circle) : spin w • I = I := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, div_eq_iff (mod_cast denom_ne_zero (spin w) I)]
  simp [spin]
  ring_nf
  simp

/-- The stabilizer equation over the complex numbers determines both diagonal and
both off-diagonal entries of the matrix. -/
theorem stabilizer_entries (g : SL) (h : g • I = I) :
    g 1 1 = g 0 0 ∧ g 1 0 = -g 0 1 := by
  have he := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply, div_eq_iff (mod_cast denom_ne_zero g I)] at he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [Complex.mul_re, Complex.mul_im] at hr hi
  constructor <;> linarith

/-- Recover the unit complex number from a matrix in the stabilizer. -/
noncomputable def spinOf (g : SL) (hg : g • I = I) : Circle :=
  ⟨⟨g 0 0, g 0 1⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    have h := g.property
    rw [Matrix.det_fin_two] at h
    obtain ⟨hd,hc⟩ := stabilizer_entries g hg
    change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at h
    rw [hd,hc] at h
    have hs : Complex.normSq (⟨g 0 0, g 0 1⟩ : ℂ) = 1 := by simpa [Complex.normSq_apply] using h
    rw [Complex.normSq_eq_norm_sq] at hs
    nlinarith [norm_nonneg (⟨g 0 0, g 0 1⟩ : ℂ)]⟩

/-- Extracting the circle coordinate and forming its matrix recovers the stabilizer element. -/
theorem spin_spinOf (g : SL) (hg : g • I = I) : spin (spinOf g hg) = g := by
  obtain ⟨hd,hc⟩ := stabilizer_entries g hg
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin, spinOf, hc, hd]

/-- Removing the section from a frame leaves an element of the rotation stabilizer. -/
theorem section_residual_fixes (g : SL) : ((g • I).toSL2R⁻¹ * g) • I = I := by
  rw [mul_smul, inv_smul_eq_iff, toSL2R_smul_I]

/-- Fiber parameter of a real frame, relative to the canonical positive-diagonal section. -/
noncomputable def spinCoordinate (g : SL) : Circle :=
  spinOf ((g • I).toSL2R⁻¹ * g) (section_residual_fixes g)

/-- Reconstruction of a frame from its position and fiber parameter. -/
theorem section_mul_spinCoordinate (g : SL) : (g • I).toSL2R * spin (spinCoordinate g) = g := by
  rw [spinCoordinate, spin_spinOf, mul_inv_cancel_left]

/-- Recovering the fiber parameter is continuous. -/
theorem continuous_spinCoordinate : Continuous spinCoordinate := by
  have h : Continuous fun g : SL => (g • I).toSL2R⁻¹ * g :=
    (continuous_toSL2R.comp (continuous_id.smul continuous_const)).inv.mul continuous_id
  apply Continuous.subtype_mk
  have hm : Continuous fun g : SL => (⟨g 0 0, g 0 1⟩ : ℂ) := by
    have he (g : SL) : (⟨g 0 0, g 0 1⟩ : ℂ) = ↑(g 0 0) + ↑(g 0 1) * Complex.I := by
      apply Complex.ext <;> simp
    simp_rw [he]
    fun_prop
  exact hm.comp h

/-- Continuity of the frame matrix of a unit complex rotation. -/
theorem continuous_spin : Continuous spin := by
  apply Continuous.subtype_mk
  change Continuous fun z : Circle => !![(z : ℂ).re,(z : ℂ).im;-(z : ℂ).im,(z : ℂ).re]
  fun_prop

/-- The real frame group splits as position and a circular fiber. -/
noncomputable def frameCoordinates : SL ≃ₜ ℍ × Circle where
  toFun g := (g • I, spinCoordinate g)
  invFun p := p.1.toSL2R * spin p.2
  left_inv := section_mul_spinCoordinate
  right_inv p := by
    have h : (p.1.toSL2R * spin p.2) • I = p.1 := by rw [mul_smul, spin_fixes_I, toSL2R_smul_I]
    apply Prod.ext h
    apply Circle.coe_injective
    change (spinCoordinate (p.1.toSL2R * spin p.2) : ℂ) = _
    change (⟨(((_ • I).toSL2R)⁻¹ * (p.1.toSL2R * spin p.2)) 0 0,
      (((_ • I).toSL2R)⁻¹ * (p.1.toSL2R * spin p.2)) 0 1⟩ : ℂ) = _
    rw [h, inv_mul_cancel_left]
    rfl
  continuous_toFun := (continuous_id.smul continuous_const).prodMk continuous_spinCoordinate
  continuous_invFun := (continuous_toSL2R.comp continuous_fst).mul (continuous_spin.comp continuous_snd)

/-- Left translation in frame coordinates changes the base point by the Möbius action
and rotates its circle fiber by a factor depending only on the old base point. -/
theorem translate_frameCoordinates (g : SL) (p : ℍ × Circle) :
    frameCoordinates (g * frameCoordinates.symm p) =
      (g • p.1, spinCoordinate (g * p.1.toSL2R) * p.2) := by
  apply frameCoordinates.symm.injective
  rw [Homeomorph.symm_apply_apply]
  change g * (p.1.toSL2R * spin p.2) = (g • p.1).toSL2R * spin (_ * _)
  rw [spin_mul, ← mul_assoc, ← mul_assoc]
  have h := section_mul_spinCoordinate (g*p.1.toSL2R)
  rw [mul_smul, toSL2R_smul_I] at h
  rw [h]

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzInjectivity
section
/-!
# Uniform local injectivity of the congruence covers

The base group brings any center into one compact Dirichlet tile. Normality of
each deeper level preserves the subgroup under this conjugation. Properness of
the action bounds the conjugates moving points of the tile a fixed distance,
and the nested congruence groups eventually exclude all those except the identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Matrix UpperHalfPlane
open scoped Pointwise MatrixGroups

/-- For any fixed displacement bound, all sufficiently deep levels exclude nonidentity
translations of that size uniformly over the centers in the hyperbolic plane. -/
theorem eventually_no_short_move (r : ℝ) :
    ∃ l, ∀ d ≥ l, ∀ (u : gamma d) (z : ℍ), dist (gammaSL d u • z) z ≤ r → u = 1 := by
  obtain ⟨R,_,hR⟩ := dirichlet_bounded 1
  let B := Metric.closedBall I (r+R)
  let S := {g : SL(2,ℝ) | (g • dirichlet 1 ∩ B).Nonempty}
  have hS : IsCompact S := ProperSMul.isCompact_setOfPred_inter_nonempty (dirichlet_compact 1)
    (ProperSpace.isCompact_closedBall I (r+R))
  obtain ⟨l,hl⟩ := eventually_identity_on_compact (hS.image continuous_subtype_val)
  refine ⟨l,?_⟩
  intro d hd u z hu
  obtain ⟨v,hv⟩ := exists_mem_dirichlet 1 z
  let w : gamma d := ⟨v.val * u.val * v.val⁻¹, (gammaNormal d).conj_mem _ u.2 _⟩
  have hw : gammaSL d w * gammaSL 1 v = gammaSL 1 v * gammaSL d u := by
    apply Subtype.ext
    change split (↑(v.val*u.val*v.val⁻¹) : Order) * split v.val.val = split v.val.val * split u.val.val
    rw [← map_mul,← map_mul]
    apply congrArg split
    change (((v.val*u.val)*v.val⁻¹)*v.val : Orderˣ).val = (v.val*u.val).val
    rw [mul_assoc (v.val*u.val),inv_mul_cancel,mul_one]
  have hm : gammaSL d w ∈ S := by
    let y := gammaSL 1 v • z
    refine ⟨gammaSL d w • y,⟨y,hv,rfl⟩,?_⟩
    change dist (gammaSL d w • y) I ≤ r+R
    have he : gammaSL d w • y = gammaSL 1 v • (gammaSL d u • z) := by
      change gammaSL d w • (gammaSL 1 v • z) = _
      rw [← mul_smul,hw,mul_smul]
    have he' : dist (gammaSL d w • y) y ≤ r := by
      rw [he]
      exact (dist_smul (gammaSL 1 v) (gammaSL d u • z) z) ▸ hu
    exact (dist_triangle _ y I).trans (add_le_add he' (hR hv))
  have he := hl d hd w ⟨gammaSL d w,hm,rfl⟩
  change v.val * u.val * v.val⁻¹ = 1 at he
  exact Subtype.ext (by simpa [mul_assoc] using congrArg (fun a : Orderˣ => v.val⁻¹*a*v.val) he)

/-- In sufficiently deep quotients no translated copy of an endpoint shortens a distance
inside a ball of a prescribed radius. This is the distance-preservation part of lifting balls. -/
theorem eventually_ball_distances (r : ℝ) :
    ∃ l, ∀ d ≥ l, ∀ (o x y : ℍ), x ∈ Metric.closedBall o r → y ∈ Metric.closedBall o r →
      ∀ u : gamma d, dist x y ≤ dist x (gammaSL d u • y) := by
  obtain ⟨l,hl⟩ := eventually_no_short_move (4*r)
  refine ⟨l,?_⟩
  intro d hd o x y hx hy u
  by_contra! h
  have he : dist x y ≤ r+r := (dist_triangle x o y).trans
    (add_le_add hx (by simpa [dist_comm] using hy))
  have hm : dist (gammaSL d u • y) y ≤ 4*r := by
    have hh := dist_triangle (gammaSL d u • y) x y
    rw [dist_comm (gammaSL d u • y) x] at hh
    linarith
  have h1 := hl d hd u y hm
  simp [h1] at h

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzPolygon
section
/-!
# Geodesic sides of the compact Dirichlet tile

On a bounded neighborhood of the closed tile, only finitely many translates of
the base site can contribute a bisector. The hyperbolic bisectors in upper
half-plane coordinates are vertical lines or circles with center on the real axis.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set UpperHalfPlane

/-- The boundary of the tile lies on finitely many bisectors to distinct translated sites. -/
theorem dirichlet_frontier_bisectors (l : ℕ) :
    ∃ s : Finset (gamma (l+1)), (∀ u ∈ s, u ≠ 1) ∧
      ∀ z ∈ frontier (dirichlet (l+1)), ∃ u ∈ s, dist z I = dist z (gammaSL (l+1) u • I) := by
  classical
  obtain ⟨r,_,hr⟩ := dirichlet_bounded (l+1)
  let b := r + 1
  let K := Metric.closedBall I (2*b)
  have hf := finite_sites (l+1) (ProperSpace.isCompact_closedBall I (2*b))
  let s := hf.toFinset.erase 1
  have hs (u : gamma (l+1)) : u ∈ s ↔ u ≠ 1 ∧ dist (gammaSL (l+1) u • I) I ≤ 2*b := by
    rw [Finset.mem_erase,hf.mem_toFinset]; rfl
  refine ⟨s,fun u hu => (hs u).mp hu |>.1,?_⟩
  intro z hz
  have hzD : z ∈ dirichlet (l+1) := by
    have h := frontier_subset_closure hz
    rwa [(dirichlet_compact _).isClosed.closure_eq] at h
  by_contra! no
  let U : Set ℍ := Metric.ball I b ∩ ⋂ u ∈ s, {v : ℍ | dist v I < dist v (gammaSL (l+1) u • I)}
  have hopen : IsOpen U := Metric.isOpen_ball.inter (s.finite_toSet.isOpen_biInter
    (fun _ _ => isOpen_lt (by fun_prop) (by fun_prop)))
  have hmem : z ∈ U := by
    refine ⟨(hr hzD).trans_lt (lt_add_one r),?_⟩
    exact mem_iInter₂.mpr fun u hu => lt_of_le_of_ne (hzD u) (no u hu)
  have hsub : U ⊆ dirichlet (l+1) := by
    intro v hv u
    by_cases hu : u ∈ s
    · exact (mem_iInter₂.mp hv.2 u hu).le
    by_cases he : u = 1
    · simp [he]
    have hd : 2*b < dist (gammaSL (l+1) u • I) I :=
      lt_of_not_ge (fun h => hu ((hs _).2 ⟨he,h⟩))
    have ht := dist_triangle I v (gammaSL (l+1) u • I)
    have hball : dist v I < b := hv.1
    rw [dist_comm I v,dist_comm I (gammaSL (l+1) u • I)] at ht
    linarith
  exact hz.2 (interior_maximal hsub hopen hmem)

private theorem bisector_equation {w z : ℍ} (h : dist z I = dist z w) :
    w.im*(z.re^2+z.im^2+1) = (z.re-w.re)^2 + z.im^2 + w.im^2 := by
  have e := congrArg Real.cosh h
  rw [cosh_dist',cosh_dist',I_re,I_im,sub_zero,one_pow,mul_one] at e
  field_simp [z.im_ne_zero,w.im_ne_zero] at e
  linarith only [e]

/-- Distinct-site bisectors are geodesic lines in the upper half-plane model. -/
theorem bisector_line_or_circle {w : ℍ} (hw : w ≠ I) :
    (∃ a : ℝ, ∀ z : ℍ, dist z I = dist z w → z.re = a) ∨
    (∃ a R : ℝ, 0 < R ∧ ∀ z : ℍ, dist z I = dist z w →
      (z.re-a)^2 + z.im^2 = R^2) := by
  by_cases hy : w.im = 1
  · left
    have hx : w.re ≠ 0 := by
      intro h
      apply hw
      exact UpperHalfPlane.ext (Complex.ext (h.trans I_re.symm) (hy.trans I_im.symm))
    refine ⟨w.re/2,fun z h => ?_⟩
    have e := bisector_equation h
    rw [hy] at e
    have prod : w.re * (z.re - w.re/2) = 0 := by linarith only [e]
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left hx)
  · right
    let t := w.im - 1
    let k := w.re/t
    have ht : t ≠ 0 := sub_ne_zero.mpr hy
    have hp : 0 < w.im*(1+k^2) := mul_pos w.im_pos (by positivity)
    refine ⟨-k,Real.sqrt (w.im*(1+k^2)),Real.sqrt_pos.mpr hp,?_⟩
    intro z h
    rw [Real.sq_sqrt hp.le]
    have e := bisector_equation h
    dsimp [k]
    field_simp [ht]
    dsimp [t]
    linear_combination (w.im-1) * e

end Cover

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0084x0
section


-- SOURCE OAI.Computability.BorderVNP.ParseFanoutBounds
section
/-! # Degree and volume of the equality-chain network

Each argument of a factor contributes one junction and one leaf wire. The
description covers variables with zero uses and counts both ends of a cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.Layout

open scoped Classical

variable {X W T : Type} [Fintype X] [Fintype W] [Fintype T]

/-- Enumerate occurrences of each variable from a factor's explicit argument list. -/
noncomputable def ofArguments (arity : T → ℕ) (arg : (t : T) → Fin (arity t) → X ⊕ W) :
    Layout X W T where
  arity := arity
  fanout u := Fintype.card {j : Σ t, Fin (arity t) // arg j.1 j.2 = u}
  slots := (Equiv.sigmaCongrRight (fun u => (Fintype.equivFin
    {j : Σ t, Fin (arity t) // arg j.1 j.2 = u}).symm)).trans
      (Equiv.sigmaFiberEquiv (fun j : Σ t, Fin (arity t) => arg j.1 j.2))

omit [Fintype X] [Fintype W] in
/-- Each slot in the enumeration refers to the originally supplied variable. -/
theorem ofArguments_wire (arity : T → ℕ) (arg : (t : T) → Fin (arity t) → X ⊕ W)
    (t : T) (i : Fin (arity t)) : ((ofArguments arity arg).slots.symm ⟨t,i⟩).1 = arg t i := rfl

variable (L : Layout X W T)

/-- An external pin or one of the two ends of an internal edge. -/
abbrev Endpoint := X ⊕ (L.Edge × Bool)

/-- Vertex incident to an endpoint; `true` denotes the destination. -/
noncomputable def incident : L.Endpoint → L.Site
  | .inl x => .inr (.inl (.inl x))
  | .inr (e,b) => if b then L.network.dst e else L.network.src e

/-- The candidate endpoints of a site, including the first and last link of each chain. -/
noncomputable def sitePorts : L.Site → Finset L.Endpoint
  | .inl t => Finset.univ.image (fun i : Fin (L.arity t) => .inr (.inr (L.slots.symm ⟨t,i⟩), true))
  | .inr (.inl (.inl x)) => {.inl x, .inr (.inl ⟨.inl x, 0⟩, false)}
  | .inr (.inl (.inr w)) => {.inr (.inl ⟨.inr w, 0⟩, false)}
  | .inr (.inr (.inl ⟨u,i⟩)) => {
      .inr (.inl ⟨u,i.castSucc⟩,true), .inr (.inl ⟨u,i.succ⟩,false), .inr (.inr ⟨u,i⟩,false)}
  | .inr (.inr (.inr u)) => {.inr (.inl ⟨u,Fin.last (L.fanout u)⟩,true)}

private theorem mem_sitePorts (e : L.Endpoint) : e ∈ L.sitePorts (L.incident e) := by
  rcases e with x | ⟨e,b⟩
  · simp [incident, sitePorts]
  rcases e with ⟨u,i⟩ | j
  · cases b
    · induction i using Fin.cases with
      | zero => cases u <;> simp [incident, sitePorts]
      | succ i => simp [incident, sitePorts]
    · induction i using Fin.lastCases with
      | last => simp [incident, sitePorts]
      | cast i => simp [incident, sitePorts]
  · cases b
    · obtain ⟨u,i⟩ := j
      simp [incident, sitePorts]
    · change Sum.inr (Sum.inr j, true) ∈ L.sitePorts (.inl (L.slots j).1)
      apply Finset.mem_image.mpr
      exact ⟨(L.slots j).2, Finset.mem_univ _, by rw [Sigma.eta, L.slots.symm_apply_apply]⟩

/-- Every vertex has degree at most three when every original factor has at most three slots. -/
theorem degree_le_three (harity : ∀ t, L.arity t ≤ 3) (v : L.Site) :
    (Finset.univ.filter (fun e : L.Endpoint => L.incident e = v)).card ≤ 3 := by
  classical
  apply (Finset.card_le_card (t := L.sitePorts v) _).trans
  · rcases v with t | (u | (j | u))
    · exact (Finset.card_image_le.trans (by simpa using harity t))
    · cases u with
      | inl x => exact Finset.card_insert_le .. |>.trans (by simp)
      | inr w => simp [sitePorts]
    · rcases j with ⟨u,i⟩
      apply (Finset.card_insert_le ..).trans
      apply Nat.succ_le_succ
      exact (Finset.card_insert_le ..).trans (by simp)
    · simp [sitePorts]
  · intro e he
    exact (Finset.mem_filter.mp he).2 ▸ L.mem_sitePorts e

/-- The number of vertices plus all internal wires and external ports grows linearly in the
numbers of factors, variables and argument occurrences. -/
theorem volume_eq :
    Fintype.card L.Site + Fintype.card L.Edge + Fintype.card X =
      Fintype.card T + 3 * Fintype.card L.Use + 3 * Fintype.card (X ⊕ W) + Fintype.card X := by
  simp only [Site, Edge, Use, Spine, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  omega

/-- The number of uses is the sum of the original factor arities. -/
theorem uses_eq : Fintype.card L.Use = ∑ t, L.arity t := by
  simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr L.slots

end ParseBatch.Layout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueLaurentDerivative
section
/-! # The branch derivative in the Taylor jet

The Laurent derivative of each q-th power vanishes. The finite Frobenius
expansion then identifies the jet of the branch derivative with the formal
derivative of the jet in its nilpotent variable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries
open scoped LaurentSeries

variable {K : Type*} [Field K] (p u : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- The derivative with respect to the Laurent parameter has coefficient
(k+1) a_{k+1} at k, also for negative k. -/
theorem laurentDerivative_coeff (D : LaurentSeries K) (k : ℤ) :
    (LaurentSeries.derivative K D).coeff k = ((k + 1 : ℤ) : K) * D.coeff (k + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

private theorem parameterTerm_coeff (r : ℕ) (V : LaurentSeries K) (k : ℤ) :
    (parameter K ^ r * V).coeff k = V.coeff (k - r) := by
  rw [parameter, single_pow, coeff_single_mul]
  simp

omit [PerfectRing K p] in
/-- The derivative differentiates the power of s and kills every q-th power. -/
theorem laurentDerivative_term (hu : 0 < u) (r : ℕ) (U : LaurentSeries K) :
    LaurentSeries.derivative K (parameter K ^ r * U ^ p ^ u) =
      r • (parameter K ^ (r - 1) * U ^ p ^ u) := by
  ext k
  rw [laurentDerivative_coeff, parameterTerm_coeff, coeff_smul, nsmul_eq_mul, parameterTerm_coeff]
  by_cases h : ((p ^ u : ℕ) : ℤ) ∣ k + 1 - r
  · obtain ⟨j, hj⟩ := h
    have hz : ((k + 1 : ℤ) : K) = (r : K) := by
      have hcast := congrArg (fun x : ℤ => (x : K)) hj
      push_cast at hcast ⊢
      rw [CharP.cast_eq_zero K p, zero_pow hu.ne', zero_mul] at hcast
      exact sub_eq_zero.mp hcast
    rw [hz]
    by_cases hr : r = 0
    · simp [hr]
    · rw [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one, show k + 1 - r = k - (r - 1) by ring]
  · rw [coeff_pow_frobenius_of_not_dvd p u _ _ h, mul_zero]
    by_cases hr : r = 0
    · simp [hr]
    · rw [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one, show k - (r - 1) = k + 1 - r by ring,
        coeff_pow_frobenius_of_not_dvd p u _ _ h, mul_zero]

variable {R : Type*} [CommRing R] [ExpChar R p]

/-- Differentiating the polynomial representative before substitution agrees with
substituting in the Laurent derivative, for any nilpotent perturbation of order q. -/
theorem eval_jetPolynomial_derivative (hu : 0 < u) (f : LaurentSeries K →+* R)
    (δ : R) (hδ : δ ^ p ^ u = 0) (D : LaurentSeries K) :
    (jetPolynomial p u D).derivative.eval₂ f δ =
      taylorJet p u f δ hδ (LaurentSeries.derivative K D) := by
  rw [jetPolynomial, Polynomial.derivative_sum, Polynomial.eval₂_finsetSum]
  conv_rhs => rw [← sum_sections p u D]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_add_C_pow, laurentDerivative_term p u hu,
    map_nsmul, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
  rw [Polynomial.eval₂_C]
  change f (_ ^ p ^ u) * (f r * (δ + f (parameter K)) ^ (r - 1)) =
    r • jetHom p u f (f (parameter K) + δ) _ (parameter K ^ (r - 1) * _ ^ p ^ u)
  rw [jetHom_term, nsmul_eq_mul, map_natCast, add_comm]
  ring

/-- The value of a Taylor jet at zero is the given Laurent series. -/
theorem taylorJet_zero (f : LaurentSeries K →+* R) (D : LaurentSeries K) :
    taylorJet p u f 0 (zero_pow (expChar_pow_pos K p u).ne') D = f D := by
  change ∑ r ∈ Finset.range _, (f (parameter K) + 0) ^ r * f (sectionSeries p u r D ^ p ^ u) = _
  simpa only [map_sum, map_mul, map_pow, add_zero] using congrArg f (sum_sections p u D)

/-- The coefficient of degree one in the jet gives the Laurent derivative. -/
theorem jetPolynomial_coeff_one (hu : 0 < u) (D : LaurentSeries K) :
    (jetPolynomial p u D).coeff 1 = LaurentSeries.derivative K D := by
  have : ExpChar (LaurentSeries K) p :=
    expChar_of_injective_ringHom (f := HahnSeries.C) HahnSeries.C_injective p
  have h := eval_jetPolynomial_derivative p u hu (RingHom.id (LaurentSeries K)) 0
    (zero_pow (expChar_pow_pos K p u).ne') D
  rw [taylorJet_zero] at h
  simpa [← Polynomial.eval₂_at_apply, Polynomial.coeff_derivative] using h

end Residue

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0060x3
section


-- SOURCE OAI.Computability.BorderVNP.BranchCurveBoxRatio
section
/-!
# Polynomial presentation of a box differential

For a signed time exponent `j`, put `t^max(j,0)` in the numerator and
`t^max(-j,0)` in the denominator. The other denominator factor is the
polynomial Jacobian of the given equations. Its total degree and the bound
on all box exponents bound both polynomial degrees before elimination.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial ResidueBox Residue.JetRing

variable {E σ : Type*} [Field E] [Fintype σ] [DecidableEq σ]

/-- The polynomial Jacobian in all the coordinates, with partial derivatives
only in the `some` coordinates. -/
noncomputable def boxJacobian (g : σ → MvPolynomial (Option σ) E) : MvPolynomial (Option σ) E :=
  (Matrix.of fun i j => pderiv (some j) (g i)).det

/-- Numerator obtained by clearing the negative time exponent. -/
noncomputable def boxNumerator (e : Exponent σ) : MvPolynomial (Option σ) E :=
  X none ^ (e none).toNat * ∏ i, X (some i) ^ (e (some i)).toNat

/-- Denominator obtained by clearing the negative time exponent. -/
noncomputable def boxDenominator (g : σ → MvPolynomial (Option σ) E) (e : Exponent σ) :
    MvPolynomial (Option σ) E := X none ^ (-e none).toNat * boxJacobian g

/-- The polynomial determinant specializes to the Jacobian evaluated on the chart. -/
theorem eval_boxJacobian {L : Type*} [Field L] (φ : E →+* L) (z : Option σ → L)
    (g : σ → MvPolynomial (Option σ) E) : eval₂Hom φ z (boxJacobian g) = (chartJacobian φ z g).det := by
  rw [boxJacobian, RingHom.map_det]
  rfl

/-- The Jacobian determinant's total degree is bounded by the sum of the equation degrees. -/
theorem boxJacobian_degree (g : σ → MvPolynomial (Option σ) E) :
    (boxJacobian g).totalDegree ≤ ∑ i, (g i).totalDegree := by
  rw [boxJacobian, Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro π _
  apply (totalDegree_smul_le ..).trans
  apply (totalDegree_finsetProd ..).trans
  calc
    _ ≤ ∑ i, (g (π i)).totalDegree := Finset.sum_le_sum fun i _ => pderiv_degree _ _
    _ = _ := Equiv.sum_comp π (fun i => (g i).totalDegree)

omit [DecidableEq σ] in
/-- The cleared numerator has at most `H` degrees in each coordinate including time. -/
theorem boxNumerator_degree {H : ℕ} (e : Exponent σ) (he : InBox H e) :
    (boxNumerator (E := E) e).totalDegree ≤ H + Fintype.card σ * H := by
  apply (totalDegree_mul ..).trans (Nat.add_le_add ?_ ?_)
  · rw [totalDegree_X_pow]
    exact Int.toNat_le.mpr he.1.2
  · apply (totalDegree_finsetProd ..).trans
    calc
      _ ≤ ∑ _ : σ, H := Finset.sum_le_sum fun i _ =>
        (totalDegree_X_pow (some i) ((e (some i)).toNat)).le.trans (Int.toNat_le.mpr (he.2 i).2)
      _ = _ := by simp

/-- The time factor adds at most the radius to the Jacobian degree. -/
theorem boxDenominator_degree {H : ℕ} (g : σ → MvPolynomial (Option σ) E) (e : Exponent σ)
    (he : InBox H e) : (boxDenominator g e).totalDegree ≤ H + ∑ i, (g i).totalDegree := by
  apply (totalDegree_mul ..).trans (Nat.add_le_add ?_ (boxJacobian_degree g))
  rw [totalDegree_X_pow]
  exact Int.toNat_le.mpr (neg_le.mp he.1.1)

/-- The cleared quotient has exactly the box monomial divided by the Jacobian as its value. -/
theorem eval_boxRatio {L : Type*} [Field L] (φ : E →+* L) (t : L) (x : σ → L)
    (g : σ → MvPolynomial (Option σ) E) (e : Exponent σ) :
    let v := eval₂Hom φ (fun o => o.elim t x)
    v (boxNumerator e) / v (boxDenominator g e) =
      t ^ (e none) * (∏ i, x i ^ (e (some i)).toNat) / (chartJacobian φ (fun o => o.elim t x) g).det := by
  dsimp only
  simp only [boxNumerator, boxDenominator, map_mul, map_pow, map_prod, eval₂Hom_X',
    Option.elim_none, Option.elim_some, eval_boxJacobian]
  cases e none with
  | ofNat j => simp
  | negSucc j => simp [div_eq_mul_inv]; ac_rfl

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueChartMap
section
/-! # Polynomial and mixed Laurent evaluation in a shifted chart

Chart equations are ordinary polynomials in all coordinates. Test expressions
may also use negative powers of the time parameter. These embeddings and
substitutions identify the same evaluations in both representations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open ResidueBox MvPolynomial
open scoped Classical

variable {σ E B : Type*} [CommRing E] [CommRing B]

def polynomialMixedIndex : ((Option σ) →₀ ℕ) →+ ((σ → ℕ) × ℤ) where
  toFun m := (fun i => m (some i), m none)
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

/-- Embed chart polynomials in the algebra with signed exponents at time. -/
noncomputable def polynomialMixed : MvPolynomial (Option σ) E →+* Mixed σ E :=
  AddMonoidAlgebra.mapDomainRingHom E polynomialMixedIndex

/-- Embedding again in the full Laurent algebra agrees with the direct polynomial embedding. -/
theorem mixedToLaurent_polynomialMixed (g : MvPolynomial (Option σ) E) :
    mixedToLaurent (polynomialMixed g) = toLaurent g := by
  have h : mixedIndex.comp (polynomialMixedIndex (σ := σ)) = polynomialExponents (Option σ) := by
    ext m i
    cases i <;> rfl
  change (AddMonoidAlgebra.mapDomainRingHom E mixedIndex).comp
    (AddMonoidAlgebra.mapDomainRingHom E polynomialMixedIndex) g = _
  rw [← AddMonoidAlgebra.mapDomainRingHom_comp, h]
  rfl

variable [Fintype σ]

/-- Evaluation of embedded chart equations at their parameter and unit time values. -/
theorem mixedEval_polynomialMixed (φ : E →+* B) (x : σ → B) (t : Bˣ)
    (g : MvPolynomial (Option σ) E) :
    mixedEval φ x t (polynomialMixed g) = eval₂Hom φ (fun i => i.elim (t : B) x) g := by
  have h : (mixedEval φ x t).comp polynomialMixed = eval₂Hom φ (fun i => i.elim (t : B) x) := by
    apply ringHom_ext
    · intro c
      change mixedEval φ x t (AddMonoidAlgebra.mapDomain polynomialMixedIndex (.single 0 c)) = _
      rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
      simp [polynomialMixedIndex]
    · intro j
      change mixedEval φ x t (AddMonoidAlgebra.mapDomain polynomialMixedIndex
        (.single (Finsupp.single j 1) 1)) = _
      rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
      cases j with
      | none => simp [polynomialMixedIndex]
      | some j =>
        simp only [polynomialMixedIndex, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_one, one_mul,
          Finsupp.single_apply, eval₂Hom_X', Option.elim_some]
        simp [apply_ite]
  exact DFunLike.congr_fun h g

/-- Shift ordinary chart coordinates by nilpotent variables while keeping signed time powers
in the coefficient ring, via the unit C(t). -/
noncomputable def shiftMixed (φ : E →+* B) (x : σ → B) (t : Bˣ) :
    Mixed σ E →+* MvPolynomial σ B :=
  mixedEval (C.comp φ) (fun i => C (x i) + X i) (Units.map C.toMonoidHom t)

/-- Its image in the truncated ring is the mixed evaluation at the nilpotent coordinates. -/
theorem mk_shiftMixed (d : ℕ) (φ : E →+* B) (x : σ → B) (t : Bˣ) (f : Mixed σ E) :
    JetRing.mk d (shiftMixed φ x t f) =
      mixedEval ((algebraMap B (JetRing.Carrier σ B d)).comp φ)
        (fun i => algebraMap B _ (x i) + JetRing.coord d i)
        (Units.map (algebraMap B _).toMonoidHom t) f := by
  rw [shiftMixed, mixedEval_map]
  congr 2

/-- The constant term of a shifted Laurent test is its branch evaluation. -/
theorem shiftMixed_constant (φ : E →+* B) (x : σ → B) (t : Bˣ) (f : Mixed σ E) :
    constantCoeff (shiftMixed φ x t f) = mixedEval φ x t f := by
  rw [shiftMixed, mixedEval_map]
  congr 2
  · ext c
    simp
  · funext i
    simp
  · apply Units.ext
    simp

/-- On the chart equations the mixed shift is the polynomial shift used for the Jacobian. -/
theorem shiftMixed_polynomialMixed (φ : E →+* B) (x : σ → B) (t : Bˣ)
    (g : MvPolynomial (Option σ) E) :
    shiftMixed φ x t (polynomialMixed g) = JetRing.shiftChart φ (fun i => i.elim (t : B) x) g := by
  rw [shiftMixed, mixedEval_polynomialMixed]
  unfold JetRing.shiftChart
  congr 2
  funext i
  cases i <;> rfl

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueUniformizer
section
/-! # The uniformizer expansion of a complete branch

Evaluating a power series modulo each power of the maximal ideal only reads
a finite truncation. The compatible evaluations assemble in the complete
ring. Successively subtracting the lift of each residue and dividing by the
uniformizer proves that every element has such an expansion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open scoped PowerSeries

variable {R k : Type*} [CommRing R] [CommRing k]
  (I : Ideal R) (σ : k →+* R) (s : R)

theorem eval_congr (hs : s ∈ I) {n : ℕ} {a b : Polynomial k}
    (h : ∀ i < n, a.coeff i = b.coeff i) :
    Ideal.Quotient.mk (I ^ n) (a.eval₂ σ s) = Ideal.Quotient.mk (I ^ n) (b.eval₂ σ s) := by
  obtain ⟨c, hc⟩ : (Polynomial.X : Polynomial k) ^ n ∣ a - b :=
    Polynomial.X_pow_dvd_iff.mpr fun i hi => by rw [Polynomial.coeff_sub, h i hi, sub_self]
  apply Ideal.Quotient.eq.mpr
  rw [← Polynomial.eval₂_sub, hc, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  exact (I ^ n).mul_mem_right _ (Ideal.pow_mem_pow hs n)

noncomputable def residueTrunc (hs : s ∈ I) (n : ℕ) : k⟦X⟧ →+* R ⧸ I ^ n where
  toFun f := Ideal.Quotient.mk (I ^ n) ((PowerSeries.trunc n f).eval₂ σ s)
  map_zero' := by simp
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk _), ← Polynomial.eval₂_one σ s]
    apply eval_congr I σ s hs
    intro i hi
    simp [PowerSeries.coeff_trunc, hi, PowerSeries.coeff_one, Polynomial.coeff_one]
  map_add' f g := by simp
  map_mul' f g := by
    rw [← map_mul, ← Polynomial.eval₂_mul]
    apply eval_congr I σ s hs
    intro i hi
    rw [PowerSeries.coeff_trunc, ite_eq_left hi]
    simpa only [← Polynomial.coe_mul, Polynomial.coeff_coe] using
      PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g hi

theorem compatibleTrunc (hs : s ∈ I) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow I hmn).comp (residueTrunc I σ s hs n) =
      residueTrunc I σ s hs m := by
  ext f
  change Ideal.Quotient.mk (I ^ m) ((PowerSeries.trunc n f).eval₂ σ s) = _
  apply eval_congr I σ s hs
  intro i hi
  simp [PowerSeries.coeff_trunc, hi, hi.trans_le hmn]

/-- Evaluate a series by evaluating its compatible truncations in the adically complete ring. -/
noncomputable def uniformizerEval [IsAdicComplete I R] (hs : s ∈ I) : k⟦X⟧ →+* R :=
  IsAdicComplete.liftRingHom I (residueTrunc I σ s hs) (compatibleTrunc I σ s hs)

/-- Reduction modulo a power of the uniformizer reads the corresponding finite polynomial. -/
theorem uniformizerEval_mod [IsAdicComplete I R] (hs : s ∈ I) (n : ℕ) (f : k⟦X⟧) :
    Ideal.Quotient.mk (I ^ n) (uniformizerEval I σ s hs f) =
      Ideal.Quotient.mk (I ^ n) ((f.trunc n).eval₂ σ s) :=
  IsAdicComplete.mk_liftRingHom I _ _ n f

/-- Uniformizer evaluation extends ordinary evaluation of polynomials. -/
theorem uniformizerEval_polynomial [IsAdicComplete I R] (hs : s ∈ I) (f : Polynomial k) :
    uniformizerEval I σ s hs (f : k⟦X⟧) = f.eval₂ σ s := by
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  have h : Ideal.Quotient.mk (I ^ n) (uniformizerEval I σ s hs (f : k⟦X⟧)) =
      Ideal.Quotient.mk (I ^ n) (f.eval₂ σ s) := by
    rw [uniformizerEval_mod]
    apply eval_congr I σ s hs
    intro i hi
    simp [PowerSeries.coeff_trunc, hi]
  simpa using! h

/-- The series variable evaluates to the prescribed uniformizer. -/
theorem uniformizerEval_X [IsAdicComplete I R] (hs : s ∈ I) :
    uniformizerEval I σ s hs PowerSeries.X = s := by
  simpa using uniformizerEval_polynomial I σ s hs (Polynomial.X : Polynomial k)

section CoefficientField

variable (rep : (R ⧸ I) →+* R) (hrep : ∀ a, Ideal.Quotient.mk I (rep a) = a)

include hrep

private theorem existsTail (hsI : I = Ideal.span {s}) (x : R) :
    ∃ y, x = rep (Ideal.Quotient.mk I x) + s * y := by
  have hx : x - rep (Ideal.Quotient.mk I x) ∈ I := Ideal.Quotient.eq.mp (hrep _).symm
  have hd : s ∣ x - rep (Ideal.Quotient.mk I x) :=
    Ideal.mem_span_singleton.mp (Eq.mp (congrArg (fun J : Ideal R => _ ∈ J) hsI) hx)
  obtain ⟨y, hy⟩ := hd
  exact ⟨y, by rw [← hy]; abel⟩

private noncomputable def tail (hsI : I = Ideal.span {s}) (x : R) : R :=
  (existsTail I s rep hrep hsI x).choose

private theorem tail_step (hsI : I = Ideal.span {s}) (x : R) :
    x = rep (Ideal.Quotient.mk I x) + s * tail I s rep hrep hsI x :=
  (existsTail I s rep hrep hsI x).choose_spec

/-- Reading a residue and dividing the remainder by the uniformizer yields every coefficient. -/
theorem uniformizerEval_surjective [IsAdicComplete I R] (hs : s ∈ I)
    (hsI : I = Ideal.span {s}) : Function.Surjective (uniformizerEval I rep s hs) := by
  intro x
  let peel := tail I s rep hrep hsI
  let f : (R ⧸ I)⟦X⟧ := PowerSeries.mk fun i => Ideal.Quotient.mk I (peel^[i] x)
  have expand (n : ℕ) : x = (f.trunc n).eval₂ rep s + s ^ n * peel^[n] x := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        x = (f.trunc n).eval₂ rep s + s ^ n * peel^[n] x := ih
        _ = (f.trunc n).eval₂ rep s + s ^ n *
              (rep (Ideal.Quotient.mk I (peel^[n] x)) + s * peel (peel^[n] x)) :=
          congrArg (fun z => (f.trunc n).eval₂ rep s + s ^ n * z) (tail_step I s rep hrep hsI _)
        _ = _ := by simp [PowerSeries.trunc_succ, f, Function.iterate_succ_apply', pow_succ]; ring
  refine ⟨f, (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n => ?_⟩
  have h : Ideal.Quotient.mk (I ^ n) (uniformizerEval I rep s hs f) = Ideal.Quotient.mk (I ^ n) x := by
    rw [uniformizerEval_mod]
    apply Ideal.Quotient.eq.mpr
    have hx : (f.trunc n).eval₂ rep s - x = -(s ^ n * peel^[n] x) := by
      linear_combination -(expand n)
    rw [hx]
    exact (I ^ n).neg_mem ((I ^ n).mul_mem_right _ (Ideal.pow_mem_pow hs n))
  simpa using! h

/-- In a domain with nonzero uniformizer, the first nonzero coefficient survives evaluation. -/
theorem uniformizerEval_injective [IsAdicComplete I R] [IsDomain R] (hs : s ∈ I)
    (hs0 : s ≠ 0) : Function.Injective (uniformizerEval I rep s hs) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  by_contra h
  have hx := congrArg (uniformizerEval I rep s hs) (PowerSeries.X_pow_order_mul_divXPowOrder (f := f))
  rw [map_mul, map_pow, uniformizerEval_X, hf] at hx
  have hz := (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ hs0)
  have h0 := uniformizerEval_mod I rep s hs 1 (PowerSeries.divXPowOrder f)
  simp only [hz, map_zero, PowerSeries.trunc_one_left, Polynomial.eval₂_C] at h0
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp h0.symm
  rw [pow_one] at hm
  have hr := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  rw [hrep] at hr
  apply h
  apply PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hr

/-- A complete equal-characteristic ring with principal maximal ideal has the
power series presentation used for the completed branch. -/
noncomputable def uniformizerSeriesEquiv [IsAdicComplete I R] [IsDomain R] (hs : s ∈ I)
    (hs0 : s ≠ 0) (hsI : I = Ideal.span {s}) : (R ⧸ I)⟦X⟧ ≃+* R :=
  RingEquiv.ofBijective (uniformizerEval I rep s hs)
    ⟨uniformizerEval_injective I s rep hrep hs hs0, uniformizerEval_surjective I s rep hrep hs hsI⟩

end CoefficientField

section Branch

open IsLocalRing

variable [IsDomain R] [IsDiscreteValuationRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
  [CharP (ResidueField R) p] [Fintype (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]

/-- A choice of uniformizer identifies the complete valuation ring of the
branch with power series over its residue field. -/
noncomputable def completedBranchSeries (π : R) (hπ : Irreducible π) :
    (ResidueField R)⟦X⟧ ≃+* R := by
  letI : CharP (R ⧸ maximalIdeal R) p := inferInstanceAs (CharP (ResidueField R) p)
  letI : PerfectRing (R ⧸ maximalIdeal R) p := inferInstanceAs (PerfectRing (ResidueField R) p)
  exact uniformizerSeriesEquiv (maximalIdeal R) π (coefficientSection (maximalIdeal R) p)
    (reduction_coefficientSection (maximalIdeal R) p) hπ.not_isUnit hπ.ne_zero hπ.maximalIdeal_eq

/-- The fraction field of the completed branch is the Laurent series field κ((s)). -/
noncomputable def completedBranchLaurent (L : Type*) [Field L] [Algebra R L] [IsFractionRing R L]
    (π : R) (hπ : Irreducible π) : LaurentSeries (ResidueField R) ≃+* L :=
  IsFractionRing.ringEquivOfRingEquiv (completedBranchSeries p π hπ)

/-- The Laurent variable corresponds to the selected uniformizer. -/
theorem completedBranchLaurent_uniformizer (L : Type*) [Field L] [Algebra R L] [IsFractionRing R L]
    (π : R) (hπ : Irreducible π) :
    completedBranchLaurent p L π hπ (algebraMap _ _ (PowerSeries.X : (ResidueField R)⟦X⟧)) =
      algebraMap R L π := by
  change IsFractionRing.ringEquivOfRingEquiv _ _ = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  apply congrArg (algebraMap R L)
  exact uniformizerEval_X (maximalIdeal R) _ _ _

end Branch

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueCompletion
section
/-! # Laurent expansion of functions on a discrete branch

Given the discrete valuation ring of a branch, pass to its actual adic completion.
The residue field is preserved by completion. Its coefficient section and the
uniformizer expansion identify the completed ring with power series. This yields
an embedding of the original function field in Laurent series over the original
residue field, taking every regular function to a series with the given residue.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open scoped PowerSeries
open IsLocalRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- Completion in powers of the maximal ideal of the branch. -/
abbrev BranchCompletion (O : Type*) [CommRing O] [IsLocalRing O] :=
  AdicCompletion (maximalIdeal O) O

/-- Embedding the branch valuation ring in its completion is injective. -/
theorem toBranchCompletion_injective : Function.Injective (algebraMap O (BranchCompletion O)) := by
  have := IsHausdorff.of_isDomain (maximalIdeal O) (maximalIdeal.isMaximal O).ne_top
  exact AdicCompletion.of_injective _ _

private theorem trunc_residue {R k : Type*} [CommRing R] [CommRing k] (I : Ideal R)
    [IsAdicComplete I R] (rep : k →+* R) (s : R) (hs : s ∈ I) (f : k⟦X⟧) :
    Ideal.Quotient.mk I (uniformizerEval I rep s hs f) =
      Ideal.Quotient.mk I (rep (PowerSeries.coeff 0 f)) := by
  have h := uniformizerEval_mod I rep s hs 1 f
  simp only [PowerSeries.trunc_one_left, Polynomial.eval₂_C] at h
  have hm := Ideal.Quotient.eq.mp h
  rw [pow_one] at hm
  exact Ideal.Quotient.eq.mpr hm

variable (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p]
  [Finite (ResidueField O)] (π : O) (hπ : Irreducible π)

include p hπ

/-- Completion preserves the residue field and sends the series variable to the uniformizer. -/
theorem exists_completionSeries :
    ∃ e : (ResidueField O)⟦X⟧ ≃+* BranchCompletion O,
      e PowerSeries.X = algebraMap O _ π ∧
      ∀ f, residue (BranchCompletion O) (e f) =
        ResidueField.map (algebraMap O _) (PowerSeries.coeff 0 f) := by
  let A := BranchCompletion O
  let I := maximalIdeal A
  let emb := algebraMap O A
  let r : ResidueField O ≃+* ResidueField A :=
    RingEquiv.ofBijective (ResidueField.map emb) (AdicCompletion.residueField_map_bijective O)
  let : CharP A p := charP_of_injective_ringHom (f := emb) toBranchCompletion_injective p
  let : CharP (ResidueField A) p := charP_of_injective_ringHom r.injective p
  let : Finite (ResidueField A) := Finite.of_surjective r r.surjective
  let : CharP (A ⧸ I) p := inferInstanceAs (CharP (ResidueField A) p)
  let : PerfectRing (A ⧸ I) p := inferInstanceAs (PerfectRing (ResidueField A) p)
  let rep := coefficientSection I p
  have hr := reduction_coefficientSection I p
  have gen : I = Ideal.span {emb π} := by
    calc
      I = (maximalIdeal O).map emb := AdicCompletion.maximalIdeal_eq_map
      _ = (Ideal.span {π}).map emb := congrArg (Ideal.map emb) hπ.maximalIdeal_eq
      _ = _ := by rw [Ideal.map_span, Set.image_singleton]
  have hs : emb π ∈ I := gen ▸ Ideal.mem_span_singleton_self _
  let F := uniformizerEval I rep (emb π) hs
  have inj : Function.Injective F := by
    let := Ideal.Quotient.field I
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra h
    have he := congrArg F (PowerSeries.X_pow_order_mul_divXPowOrder (f := f))
    have hX : F PowerSeries.X = emb π := uniformizerEval_X _ _ _ _
    rw [map_mul, map_pow, hX, hf] at he
    have hzero := ((PowerSeries.isUnit_divided_by_X_pow_order h).map F).mul_left_eq_zero.mp he
    rw [← map_pow, ← map_zero emb] at hzero
    exact pow_ne_zero _ hπ.ne_zero (toBranchCompletion_injective hzero)
  let e := RingEquiv.ofBijective F ⟨inj, uniformizerEval_surjective I _ rep hr hs gen⟩
  let ρ := RingEquiv.ofBijective (PowerSeries.map r.toRingHom)
    ⟨PowerSeries.map_injective _ r.injective, PowerSeries.map_surjective _ r.surjective⟩
  refine ⟨ρ.trans e, ?_, ?_⟩
  · change F (PowerSeries.map r.toRingHom PowerSeries.X) = emb π
    rw [PowerSeries.map_X]
    exact uniformizerEval_X _ _ _ _
  · intro f
    change Ideal.Quotient.mk I (F (PowerSeries.map r.toRingHom f)) = r (PowerSeries.coeff 0 f)
    exact (trunc_residue I rep _ hs _).trans (hr _)

/-- Power-series presentation of the actual completion of the valuation ring. -/
noncomputable def completionSeries : (ResidueField O)⟦X⟧ ≃+* BranchCompletion O :=
  (exists_completionSeries p π hπ).choose

/-- Taylor expansion of a regular element, obtained from its image in the completion. -/
noncomputable def branchExpansion : O →+* (ResidueField O)⟦X⟧ :=
  (completionSeries p π hπ).symm.toRingHom.comp (algebraMap O _)

/-- No regular function disappears in its expansion. -/
theorem branchExpansion_injective : Function.Injective (branchExpansion p π hπ) :=
  (completionSeries p π hπ).symm.injective.comp toBranchCompletion_injective

/-- The constant term of a regular function's expansion is its residue. -/
theorem coeff_zero_branchExpansion (x : O) :
    PowerSeries.coeff 0 (branchExpansion p π hπ x) = residue O x := by
  apply (ResidueField.map (algebraMap O (BranchCompletion O))).injective
  rw [← (exists_completionSeries p π hπ).choose_spec.2, ResidueField.map_residue]
  change residue _ ((completionSeries p π hπ) ((completionSeries p π hπ).symm _)) = _
  rw [RingEquiv.apply_symm_apply]

/-- The chosen uniformizer expands as the series variable. -/
theorem branchExpansion_uniformizer : branchExpansion p π hπ π = PowerSeries.X :=
  (completionSeries p π hπ).injective <|
    ((completionSeries p π hπ).apply_symm_apply _).trans (exists_completionSeries p π hπ).choose_spec.1.symm

/-- Laurent expansion of an arbitrary rational function on the branch. -/
noncomputable def branchLaurentExpansion (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] :
    K →+* LaurentSeries (ResidueField O) := IsFractionRing.map (branchExpansion_injective p π hπ)

/-- On the valuation ring the Laurent expansion agrees with its power-series expansion. -/
theorem branchLaurentExpansion_regular (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
    (x : O) : branchLaurentExpansion p π hπ K (algebraMap O K x) =
      algebraMap _ _ (branchExpansion p π hπ x) :=
  IsLocalization.map_eq (M := nonZeroDivisors O) (T := nonZeroDivisors (ResidueField O)⟦X⟧)
    (g := branchExpansion p π hπ)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (branchExpansion_injective p π hπ)) x

/-- The original function-field uniformizer expands as the monomial `s`. -/
theorem branchLaurentExpansion_uniformizer (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] :
    branchLaurentExpansion p π hπ K (algebraMap O K π) = HahnSeries.single (1 : ℤ) 1 := by
  rw [branchLaurentExpansion_regular, branchExpansion_uniformizer]
  exact HahnSeries.ofPowerSeries_X

/-- A nonzero function vanishing at the point has strictly positive order
in the Laurent expansion at the chosen uniformizer. -/
theorem branchLaurentExpansion_pos (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
    (r : O) (hr : r ≠ 0) (hz : residue O r = 0) :
    0 < (branchLaurentExpansion p π hπ K (algebraMap O K r)).order := by
  let f := branchExpansion p π hπ r
  have hzero : PowerSeries.coeff 0 f = 0 := (coeff_zero_branchExpansion p π hπ r).trans hz
  have hf : f ≠ 0 := (map_ne_zero_iff _ (branchExpansion_injective p π hπ)).mpr hr
  rw [branchLaurentExpansion_regular]
  change 0 < (HahnSeries.ofPowerSeries ℤ _ f).order
  let y := HahnSeries.ofPowerSeries ℤ _ f
  have hy : y ≠ 0 := (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr hf
  by_contra! hn
  have hcoeff : y.coeff y.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hy
  rcases lt_or_eq_of_le hn with hlt | heq
  · exact hcoeff ((PowerSeries.coeff_coe f y.order).trans (ite_eq_left hlt))
  · rw [heq] at hcoeff
    exact hcoeff ((LaurentSeries.coeff_coe_powerSeries f 0).trans hzero)

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchCurveRamification
section
/-!
# Ramification bounded by the degree of the arithmetic function field

In the actual Laurent expansion at the discrete place, the order of every
nonzero element of the parameter field is a multiple of the order of `t`.
The first `ord(t)` powers of a uniformizer therefore have distinct orders
modulo this integer, and are linearly independent over the parameter field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open HahnSeries
open scoped LaurentSeries

/-- Orders of nonzero rational functions in the parameter are multiples of
its positive Laurent order. -/
theorem parameter_order_dvd_rational_order {E κ : Type*} [Field E] [Finite E] [Field κ]
    (φ : E →+* LaurentSeries κ) (τ : LaurentSeries κ) (ht : 0 < τ.order)
    (f : FractionRing (Polynomial E) →+* LaurentSeries κ)
    (hf : ∀ p : Polynomial E, f (algebraMap _ _ p) = p.eval₂ φ τ)
    (a : FractionRing (Polynomial E)) (ha : a ≠ 0) : τ.order ∣ (f a).order := by
  obtain ⟨p, q, hq, he⟩ := IsFractionRing.div_surjective (Polynomial E) a
  have hp : p ≠ 0 := fun hz => ha (by simpa [hz] using he.symm)
  have hq' := mem_nonZeroDivisors_iff_ne_zero.mp hq
  have hp' := order_eval₂_at_positive_parameter φ τ ht p hp
  have hq'' := order_eval₂_at_positive_parameter φ τ ht q hq'
  have hmul : f a * q.eval₂ φ τ = p.eval₂ φ τ := by
    rw [← he, map_div₀, hf, hf, div_mul_cancel₀ _ hq''.1]
  have eo := congrArg HahnSeries.order hmul
  rw [order_mul ((map_ne_zero_iff _ f.injective).mpr ha) hq''.1, hp'.2, hq''.2] at eo
  exact ⟨(p.natTrailingDegree : ℤ) - q.natTrailingDegree, by linarith⟩

/-- A uniformizer has the first `e` powers linearly independent if all
nonzero base field elements have order divisible by `e`. -/
theorem ramification_le_finrank {F L κ : Type*} [Field F] [Field L] [Algebra F L] [Field κ]
    [FiniteDimensional F L] (f : L →+* LaurentSeries κ) (e : ℕ)
    (base_order : ∀ a : F, a ≠ 0 → (e : ℤ) ∣ (f (algebraMap F L a)).order)
    (s : L) (hs : (f s).order = 1) : e ≤ Module.finrank F L := by
  classical
  have hfs : f s ≠ 0 := fun hz => by simp [hz] at hs
  have hli : LinearIndependent F (fun i : Fin e => s ^ (i : ℕ)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a he i
    by_contra hi
    let S := Finset.univ.filter (fun j => a j ≠ 0)
    let term := fun j : Fin e => f (a j • s ^ (j : ℕ))
    have ha j (hj : j ∈ S) : a j ≠ 0 := (Finset.mem_filter.mp hj).2
    have nz j (hj : j ∈ S) : term j ≠ 0 := by
      simp only [term, Algebra.smul_def, map_mul, map_pow]
      exact mul_ne_zero ((map_ne_zero_iff _ f.injective).mpr ((map_ne_zero_iff _ (algebraMap F L).injective).mpr (ha j hj)))
        (pow_ne_zero _ hfs)
    have ho j (hj : j ∈ S) : (term j).order % e = (j.val : ℤ) := by
      have hn : f (algebraMap F L (a j)) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr
        ((map_ne_zero_iff _ (algebraMap F L).injective).mpr (ha j hj))
      simp only [term, Algebra.smul_def, map_mul, map_pow, order_mul hn (pow_ne_zero _ hfs),
        order_pow, hs, mul_one]
      rw [Int.add_emod, Int.emod_eq_zero_of_dvd (base_order _ (ha _ hj)), zero_add, Int.emod_emod]
      change (j.val : ℤ) % (e : ℤ) = _
      exact Int.emod_eq_of_lt (Int.natCast_nonneg j.val) (by exact_mod_cast j.isLt)
    obtain ⟨j, hj, hmin⟩ := S.exists_min_image (fun j => (term j).order)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have strict k (hk : k ∈ S) (hkj : k ≠ j) : (term j).order < (term k).order := by
      apply lt_of_le_of_ne (hmin k hk)
      intro eq
      have hv : (j.val : ℤ) = k.val := (ho j hj).symm.trans
        ((congrArg (fun n : ℤ => n % e) eq).trans (ho k hk))
      exact hkj (Fin.ext (by exact_mod_cast hv.symm))
    apply (order_sum_of_unique_min S term j hj (nz _ hj) strict).1
    calc
      ∑ j ∈ S, term j = ∑ j, term j := Finset.sum_subset (Finset.filter_subset _ _) (fun k _ h => by
        have hk : a k = 0 := by simpa [S] using h
        simp [term, hk])
      _ = 0 := (map_sum f _ _).symm.trans ((congrArg f he).trans (map_zero f))
  simpa using hli.fintype_card_le_finrank

/-- The Laurent expansion of the actual DVR uniformizer has order one. -/
theorem normalized_uniformizer_order {O L : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field L] [Algebra O L] [IsFractionRing O L]
    (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (IsLocalRing.ResidueField O) p]
    [Finite (IsLocalRing.ResidueField O)] (s : O) (hs : Irreducible s) :
    (Residue.branchLaurentExpansion p s hs L (algebraMap O L s)).order = 1 := by
  rw [Residue.branchLaurentExpansion_regular, Residue.branchExpansion_uniformizer]
  exact (congrArg HahnSeries.order PowerSeries.coe_X).trans (order_single one_ne_zero)

/-- A nonzero regular function vanishing at the residue point has positive
order in the actual completed uniformizer expansion. -/
theorem positive_order_at_zero {O L : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field L] [Algebra O L] [IsFractionRing O L]
    (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (IsLocalRing.ResidueField O) p]
    [Finite (IsLocalRing.ResidueField O)] (s : O) (hs : Irreducible s)
    (a : O) (ha : a ≠ 0) (hzero : IsLocalRing.residue O a = 0) :
    0 < (Residue.branchLaurentExpansion p s hs L (algebraMap O L a)).order := by
  let w := Residue.branchExpansion p s hs a
  have hw : w ≠ 0 := (map_ne_zero_iff _ (Residue.branchExpansion_injective p s hs)).mpr ha
  have hn : HahnSeries.ofPowerSeries ℤ (IsLocalRing.ResidueField O) w ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr hw
  rw [Residue.branchLaurentExpansion_regular]
  change 0 < (HahnSeries.ofPowerSeries ℤ (IsLocalRing.ResidueField O) w).order
  by_contra! h
  apply (coeff_order_eq_zero.not.mpr hn)
  rw [PowerSeries.coeff_coe]
  split_ifs with hl
  · rfl
  · have h0 : (HahnSeries.ofPowerSeries ℤ (IsLocalRing.ResidueField O) w).order = 0 :=
      le_antisymm h (le_of_not_gt hl)
    simp only [h0, Int.natAbs_zero]
    exact (Residue.coeff_zero_branchExpansion p s hs a).trans hzero

/-- The Laurent order of the parameter in the actual completion is positive
and bounded by the degree of the arithmetic function field over `E(t)`. -/
theorem completed_order_le_degree {E L : Type*} [Field E] [Finite E] [Field L]
    [Algebra (Polynomial E) L] [Algebra (FractionRing (Polynomial E)) L]
    [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) L]
    [FiniteDimensional (FractionRing (Polynomial E)) L]
    (V : ValuationSubring L) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
    [CharP V p] [CharP (IsLocalRing.ResidueField V) p] [Finite (IsLocalRing.ResidueField V)]
    (s : V) (hs : Irreducible s)
    (ht : algebraMap (Polynomial E) L Polynomial.X ∈ V.nonunits) :
    let τ := Residue.branchLaurentExpansion p s hs L (algebraMap (Polynomial E) L Polynomial.X)
    0 < τ.order ∧ τ.order ≤ Module.finrank (FractionRing (Polynomial E)) L := by
  let F := FractionRing (Polynomial E)
  let t := algebraMap (Polynomial E) L Polynomial.X
  let f := Residue.branchLaurentExpansion p s hs L
  let τ := f t
  let v : V := ⟨t, V.nonunits_subset ht⟩
  have hv : v ≠ 0 := by
    intro h
    have eq : t = 0 := congrArg Subtype.val h
    change algebraMap (Polynomial E) L Polynomial.X = 0 at eq
    rw [IsScalarTower.algebraMap_apply (Polynomial E) F L] at eq
    exact Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial E) F
      (((algebraMap F L).injective (eq.trans (map_zero _).symm)).trans (map_zero _).symm))
  have hτ : 0 < τ.order := positive_order_at_zero p s hs v hv
    ((IsLocalRing.residue_eq_zero_iff v).mpr (V.coe_mem_nonunits_iff.mp ht))
  let φ := (f.comp (algebraMap (Polynomial E) L)).comp Polynomial.C
  have ev : f.comp (algebraMap (Polynomial E) L) = Polynomial.eval₂RingHom φ τ :=
    Polynomial.ringHom_ext (fun a => (Polynomial.eval₂_C φ τ).symm) (Polynomial.eval₂_X φ τ).symm
  have hf (q : Polynomial E) : (f.comp (algebraMap F L)) (algebraMap _ _ q) = q.eval₂ φ τ := by
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply (Polynomial E) F L]
    exact RingHom.congr_fun ev q
  have hbase (a : F) (ha : a ≠ 0) : (τ.order.toNat : ℤ) ∣ (f (algebraMap F L a)).order := by
    rw [Int.toNat_of_nonneg hτ.le]
    exact parameter_order_dvd_rational_order φ τ hτ _ hf a ha
  have hdeg := ramification_le_finrank f τ.order.toNat hbase (algebraMap V L s)
    (normalized_uniformizer_order p s hs)
  refine ⟨hτ, ?_⟩
  change τ.order ≤ (Module.finrank F L : ℤ)
  rw [← Int.toNat_of_nonneg hτ.le]
  exact_mod_cast hdeg

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckEnergy
section
/-! # The true score increment controls the next pack's contribution to (6.2)

The candidate selector and the deck refinement together give an increment no
larger than the full one-pack expectation. Averaging the cross term cancels it
against the actual pack mean, even though all cable bits of the pack move
together. The squared norm of the mean is then subtracted from the raw budget.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckEnergy

open CoverDeck PackedDeckCandidate Finset

variable {B G J : Type*} [Fintype B] [Fintype G] [Group G] [Fintype J]

/-- Squared norm on the tile and relative-bin arrays, in exact rational arithmetic. -/
def energy (f : B → G → ℚ) : ℚ := ∑ b, ∑ g, (f b g)^2

/-- Squared norm of the current centered counts in the physical bank. -/
def bankEnergy (A : B → G → ℕ) (base : B → ℚ) := energy (fun b g => (A b g : ℚ) - base b)

/-- One pack's raw second-moment budget, using only the finite candidates. Deck translation
preserves each candidate's raw squared norm. -/
def rawBudget (prob : J → ℚ) (C : J → B → G → ℕ) : ℚ :=
  ∑ j, prob j * energy (fun b g => (C j b g : ℚ))

private def sampleWeight (prob : J → ℚ) (s : J × G) : ℚ := prob s.1 / Fintype.card G

private theorem mass (prob : J → ℚ) (hp : ∑ j, prob j = 1) : ∑ s : J × G, sampleWeight prob s = 1 := by
  have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simpa [sampleWeight, Fintype.sum_prod_type, nsmul_eq_mul, mul_div_cancel₀ _ hn, hn] using hp

omit [Fintype B] in
private theorem firstMoment (prob : J → ℚ) (C : J → B → G → ℕ) (b : B) (x : G) :
    (∑ s : J × G, sampleWeight prob s * C s.1 b (s.2*x)) = PackedDeckMean.mean prob C b 1 := by
  rw [PackedDeckMean.mean_eq prob C b 1, ← PackedDeckMean.mean_eq prob C b x]
  simp only [sampleWeight, Fintype.sum_prod_type, ← Finset.mul_sum, div_eq_mul_inv, PackedDeckMean.mean]
  apply sum_congr rfl
  intro j _
  ring

private theorem scalarVariance {S : Type*} [Fintype S] (p f : S → ℚ) (μ z : ℚ)
    (hp : ∑ s, p s = 1) (hf : ∑ s, p s*f s = μ) :
    (∑ s, p s*((f s-μ)^2 + 2*z*(f s-μ))) = (∑ s, p s*(f s)^2) - μ^2 := by
  have ht (s : S) : p s*((f s-μ)^2+2*z*(f s-μ)) =
      p s*(f s)^2 + (p s*f s)*(2*z-2*μ) + p s*(μ^2-2*z*μ) := by ring
  simp only [ht, sum_add_distrib, ← sum_mul, hf, hp, one_mul]
  ring

private theorem translate_energy (C : B → G → ℕ) (h : G) :
    energy (fun b g => (C b (h*g) : ℚ)) = energy (fun b g => (C b g : ℚ)) := by
  unfold energy
  apply sum_congr rfl
  intro b _
  exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => (C b g : ℚ)^2)

/-- The expected rational increment is the raw budget minus exactly the squared pack mean.
In particular, prior centered counts make no contribution to this expectation. -/
theorem average_increment (prob : J → ℚ) (hp : ∑ j, prob j = 1) (A : B → G → ℕ)
    (C : J → B → G → ℕ) (base : B → ℚ) :
    let μ := fun b => PackedDeckMean.mean prob C b 1
    (∑ j, prob j * uniformScore A (C j) base μ) = rawBudget prob C - energy (fun (b : B) (_ : G) => μ b) := by
  intro μ
  let p := sampleWeight (G := G) prob
  let f (s : J × G) (b : B) (x : G) : ℚ := C s.1 b (s.2*x)
  let z (b : B) (x : G) : ℚ := (A b x : ℚ) - base b
  have average (g : J × G → ℚ) :
      (∑ j, prob j*((∑ h, g (j,h)) / Fintype.card G)) = ∑ s, p s*g s := by
    simp only [Fintype.sum_prod_type, p, sampleWeight, ← mul_sum, div_eq_mul_inv]
    apply sum_congr rfl
    intro j _
    ring
  let inc (s : J × G) := increment z (fun b g => (C s.1 b g : ℚ)) μ s.2
  change (∑ j, prob j*((∑ h, inc (j,h)) / Fintype.card G)) = _
  rw [average inc]
  change (∑ s, p s * ∑ b, ∑ x, ((f s b x-μ b)^2+2*z b x*(f s b x-μ b))) = _
  have cent (b : B) (x : G) := scalarVariance p (fun s => f s b x) (μ b) (z b x)
    (mass prob hp) (firstMoment prob C b x)
  calc
    _ = ∑ b, ∑ x, ∑ s, p s*((f s b x-μ b)^2 + 2*z b x*(f s b x-μ b)) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ b, ∑ x, ((∑ s, p s*(f s b x)^2) - μ b^2) := by simp only [cent]
    _ = (∑ s, p s*energy (f s)) - energy (fun (b : B) (_ : G) => μ b) := by
      simp only [energy, sum_sub_distrib, mul_sum]
      congr 1
      rw [sum_comm (f := fun s : J × G => fun b : B => ∑ x : G, p s * f s b x ^ 2)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp only [f, translate_energy, Fintype.sum_prod_type, p, sampleWeight, sum_const, card_univ,
        nsmul_eq_mul, rawBudget]
      have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      congr 1
      apply sum_congr rfl
      intro j _
      field_simp

/-- Applying a selected candidate and translation to the physical count bank changes its squared
deviation by the exact score increment. -/
theorem bank_step (A C : B → G → ℕ) (base μ : B → ℚ) (h : G) :
    bankEnergy (fun b x => A b x + C b (h*x)) (fun b => base b+μ b) =
      bankEnergy A base + increment (fun b g => (A b g : ℚ)-base b) (fun b g => (C b g : ℚ)) μ h := by
  simp only [bankEnergy, energy, increment, Nat.cast_add, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  exact sum_congr rfl fun _ _ => by ring

/-- The actual motion chosen by the finite-list and digit circuits spends at most this pack's
raw energy budget. The hypothesis is their verified one-pack score comparison. -/
theorem bank_step_le (prob : J → ℚ) (hp : ∑ j, prob j = 1) (A : B → G → ℕ)
    (C : J → B → G → ℕ) (base : B → ℚ) (j : J) (h : G)
    (picked : increment (fun b g => (A b g : ℚ)-base b) (fun b g => (C j b g : ℚ))
        (fun b => PackedDeckMean.mean prob C b 1) h ≤
      ∑ u, prob u * uniformScore A (C u) base (fun b => PackedDeckMean.mean prob C b 1)) :
    bankEnergy (fun b x => A b x+C j b (h*x)) (fun b => base b+PackedDeckMean.mean prob C b 1) ≤
      bankEnergy A base + rawBudget prob C := by
  rw [bank_step]
  apply add_le_add_right
  exact picked.trans ((average_increment prob hp A C base).le.trans (sub_le_self _
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)))

end PackedDeckEnergy

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckEnergyRun
section
/-! # Telescoping the chosen motions over the actual sequence of count banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckEnergy

open CoverDeck PackedDeckCandidate Epoch Finset

variable {B G J : Type*} [Fintype B] [Fintype G] [Group G] [Fintype J] {K : ℕ}

/-- Successive updated banks contain the chosen translated raw counts and exact accumulated
means. The final squared deviation is bounded by the sum of the one-pack raw budgets. -/
theorem run_energy (prob : Fin K → J → ℚ) (hp : ∀ i, ∑ j, prob i j = 1)
    (C : Fin K → J → B → G → ℕ) (bank : ℕ → B → G → ℕ) (base : ℕ → B → ℚ)
    (choice : Fin K → J) (deck : Fin K → G)
    (start : ∀ b g, (bank 0 b g : ℚ) = base 0 b)
    (update : ∀ (i : Fin K) b g, bank (i.val+1) b g = bank i.val b g + C i (choice i) b (deck i*g))
    (means : ∀ (i : Fin K) b, base (i.val+1) b = base i.val b + PackedDeckMean.mean (prob i) (C i) b 1)
    (picked : ∀ (i : Fin K), increment (fun b g => (bank i.val b g : ℚ)-base i.val b)
        (fun b g => (C i (choice i) b g : ℚ)) (fun b => PackedDeckMean.mean (prob i) (C i) b 1) (deck i) ≤
      ∑ j, prob i j * uniformScore (bank i.val) (C i j) (base i.val)
        (fun b => PackedDeckMean.mean (prob i) (C i) b 1)) :
    bankEnergy (bank K) (base K) ≤ ∑ i, rawBudget (prob i) (C i) := by
  let budget (j : ℕ) := if h : j < K then rawBudget (prob ⟨j,h⟩) (C ⟨j,h⟩) else 0
  have cumulative (t : ℕ) (ht : t ≤ K) : bankEnergy (bank t) (base t) ≤ ∑ j ∈ range t, budget j := by
    induction t with
    | zero => simp [bankEnergy, energy, start]
    | succ t ih =>
      let i : Fin K := ⟨t,ht⟩
      have hb : bank (t+1) = fun b g => bank t b g + C i (choice i) b (deck i*g) :=
        funext fun b => funext (update i b)
      have hμ : base (t+1) = fun b => base t b + PackedDeckMean.mean (prob i) (C i) b 1 :=
        funext (means i)
      rw [hb,hμ,sum_range_succ]
      have hc : budget t = rawBudget (prob i) (C i) := by simp [budget, i, show t < K from ht]
      rw [hc]
      exact (bank_step_le (prob i) (hp i) (bank t) (C i) (base t) (choice i) (deck i) (picked i)).trans
        (add_le_add (ih (Nat.le_of_lt ht)) le_rfl)
  have full : (∑ i : Fin K, rawBudget (prob i) (C i)) = ∑ j ∈ range K, budget j := by
    rw [← Fin.sum_univ_eq_sum_range budget]
    exact sum_congr rfl fun i _ => by simp [budget, i.isLt]
  rw [full]
  exact cumulative K le_rfl

omit [Group G] in
/-- A one-pack uniform bound on translated raw energies controls its full probability-weighted
budget. Multiplying by the tile count is exactly the normalization of §6. -/
theorem rawBudget_le {tiles radius : ℝ} (prob : J → ℚ)
    (hpos : ∀ j, 0 ≤ prob j) (hp : ∑ j, prob j = 1) (C : J → B → G → ℕ)
    (bound : ∀ j, tiles * ((energy (fun b g => (C j b g : ℚ)) : ℚ) : ℝ) ≤ radius^2) :
    tiles * (rawBudget prob C : ℝ) ≤ radius^2 := by
  have mass : ∑ j, ((prob j : ℚ) : ℝ) = 1 := by exact_mod_cast hp
  simp only [rawBudget, Rat.cast_sum, Rat.cast_mul, mul_sum]
  calc
    _ = ∑ j, (prob j : ℝ) * (tiles * (energy (fun b g => (C j b g : ℚ)) : ℝ)) :=
      sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ j, (prob j : ℝ) * radius^2 := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bound j) (by exact_mod_cast hpos j)
    _ = _ := by rw [← sum_mul, mass, one_mul]

omit [Group G] in
/-- Equation (6.2) for the chosen final bank, rather than merely for some outcome of independent
pack sampling. The bank and mean are divided by the number of original packs. -/
theorem normalized_bound (hK : 0 < K) {tiles radius : ℝ} (ht : 0 ≤ tiles) (hr : 0 ≤ radius)
    (A : B → G → ℕ) (base : B → ℚ) (cost : Fin K → ℚ)
    (hbank : bankEnergy A base ≤ ∑ i, cost i) (hcost : ∀ i, tiles * (cost i : ℝ) ≤ radius^2) :
    Real.sqrt tiles * Real.sqrt (binEnergy (fun z : G × B =>
      (A z.2 z.1 : ℝ)/K - (base z.2 : ℝ)/K)) ≤ radius / Real.sqrt K := by
  let k : ℝ := K
  let E : ℝ := bankEnergy A base
  have hk : 0 < k := by dsimp [k]; exact_mod_cast hK
  have hE : 0 ≤ E := by
    change 0 ≤ ((∑ b, ∑ g, ((A b g : ℚ)-base b)^2 : ℚ) : ℝ)
    exact_mod_cast (sum_nonneg (s := univ) fun (b : B) _ => sum_nonneg (s := univ) fun (g : G) _ => sq_nonneg ((A b g : ℚ)-base b))
  have hcast : E ≤ ∑ i, (cost i : ℝ) := by dsimp [E]; exact_mod_cast hbank
  have hnorm : tiles * E ≤ k * radius^2 := calc
    _ ≤ tiles * ∑ i, (cost i : ℝ) := mul_le_mul_of_nonneg_left hcast ht
    _ = ∑ i, tiles*(cost i : ℝ) := mul_sum ..
    _ ≤ ∑ _ : Fin K, radius^2 := sum_le_sum fun i _ => hcost i
    _ = _ := by simp [k]
  have hscale : binEnergy (fun z : G × B => (A z.2 z.1 : ℝ)/k - (base z.2 : ℝ)/k) = E/k^2 := by
    simp only [binEnergy, Fintype.sum_prod_type, ← sub_div, div_pow, ← sum_div, E, bankEnergy, energy, Rat.cast_sum,
      Rat.cast_pow, Rat.cast_sub, Rat.cast_natCast]
    rw [sum_comm]
  change Real.sqrt tiles * Real.sqrt (binEnergy (fun z : G × B => (A z.2 z.1 : ℝ)/k - (base z.2 : ℝ)/k)) ≤ radius / Real.sqrt k
  rw [hscale, Real.sqrt_div hE, Real.sqrt_sq hk.le, ← mul_div_assoc, ← Real.sqrt_mul ht,
    div_le_div_iff₀ hk (Real.sqrt_pos.2 hk)]
  have hroot := Real.sqrt_le_sqrt hnorm
  rw [Real.sqrt_mul hk.le, Real.sqrt_sq hr] at hroot
  calc
    _ ≤ (Real.sqrt k * radius)*Real.sqrt k := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_comm (Real.sqrt k) radius, mul_assoc, Real.mul_self_sqrt hk.le]

/-- The complete (6.2) estimate for the actual sequentially updated count bank on the
product deck group. The raw one-pack bound is the geometric concentration bound applied
to the fixed candidate before its final translation. -/
theorem run_concentrated (hK : 0 < K) {radius : ℝ} (hr : 0 ≤ radius)
    (prob : Fin K → J → ℚ) (hn : ∀ i j, 0 ≤ prob i j) (hp : ∀ i, ∑ j, prob i j = 1)
    (C : Fin K → J → B → G → ℕ) (bank : ℕ → B → G → ℕ) (base : ℕ → B → ℚ)
    (choice : Fin K → J) (deck : Fin K → G)
    (start : ∀ b g, (bank 0 b g : ℚ) = base 0 b)
    (update : ∀ (i : Fin K) b g, bank (i.val+1) b g = bank i.val b g + C i (choice i) b (deck i*g))
    (means : ∀ (i : Fin K) b, base (i.val+1) b = base i.val b + PackedDeckMean.mean (prob i) (C i) b 1)
    (picked : ∀ (i : Fin K), increment (fun b g => (bank i.val b g : ℚ)-base i.val b)
        (fun b g => (C i (choice i) b g : ℚ)) (fun b => PackedDeckMean.mean (prob i) (C i) b 1) (deck i) ≤
      ∑ j, prob i j * uniformScore (bank i.val) (C i j) (base i.val)
        (fun b => PackedDeckMean.mean (prob i) (C i) b 1))
    (bound : ∀ i j, (Fintype.card G : ℝ) * ((energy (fun b g => (C i j b g : ℚ)) : ℚ) : ℝ) ≤ radius^2) :
    Real.sqrt (Fintype.card G) * Real.sqrt (binEnergy (fun z : G × B =>
      (bank K z.2 z.1 : ℝ)/K - (base K z.2 : ℝ)/K)) ≤ radius / Real.sqrt K :=
  normalized_bound hK (Nat.cast_nonneg _) hr (bank K) (base K) _
    (run_energy prob hp C bank base choice deck start update means picked)
    (fun i => rawBudget_le (prob i) (hn i) (hp i) (C i) (bound i))

end PackedDeckEnergy

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckEnergyArrays
section
/-! # Recovering the normalized bin arrays and motion means in equation (6.2) -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckEnergy

open CoverDeck PackedDeckCandidate Epoch Finset

variable {B G J : Type*} [Fintype B] [Fintype G] [Group G] [Fintype J] {K : ℕ}

/-- Physical moved counts on the tile-by-bin grid for one candidate and deck posttranslation. -/
def moved (C : Fin K → J → B → G → ℕ) (i : Fin K) (s : J × G) (a : G × B) : ℝ :=
  C i s.1 a.2 (s.2*a.1)

/-- Candidate probability times the uniform probability of its deck translation. -/
noncomputable def motionWeight (prob : Fin K → J → ℚ) (i : Fin K) (s : J × G) : ℝ :=
  (prob i s.1 : ℝ) / Fintype.card G

omit [Fintype B] in

/-- The rational accumulator mean is exactly the real motionMean of the placed pack. -/
theorem mean_cast (prob : Fin K → J → ℚ) (C : Fin K → J → B → G → ℕ) (i : Fin K) (a : G × B) :
    ((PackedDeckMean.mean (prob i) (C i) a.2 1 : ℚ) : ℝ) =
      motionMean (motionWeight prob) (moved C) i a := by
  rw [PackedDeckMean.mean_eq _ _ _ 1, ← PackedDeckMean.mean_eq _ _ _ a.1]
  simp only [PackedDeckMean.mean, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
    motionMean, motionWeight, moved, Fintype.sum_prod_type, ← mul_sum]
  apply sum_congr rfl
  intro j _
  ring

omit [Group G] in

/-- The unshifted count matrix in the geometric single-pack bound has the same energy as
the cast of its exact rational energy. -/
theorem energy_cast_counts (f : B → G → ℕ) :
    ((energy (fun b g => (f b g : ℚ)) : ℚ) : ℝ) =
      binEnergy (fun a : G × B => (f a.2 a.1 : ℝ)) := by
  simp only [energy, binEnergy, Rat.cast_sum, Rat.cast_pow, Rat.cast_natCast, Fintype.sum_prod_type]
  rw [sum_comm]

omit [Fintype B] in

/-- For every coordinate, the final centered bank is the sum of the chosen counts minus
the sum of the true independent-motion means. -/
theorem centered_final (prob : Fin K → J → ℚ) (C : Fin K → J → B → G → ℕ)
    (bank : ℕ → B → G → ℕ) (base : ℕ → B → ℚ) (choice : Fin K → J) (deck : Fin K → G)
    (start : ∀ b g, (bank 0 b g : ℚ) = base 0 b)
    (update : ∀ (i : Fin K) b g, bank (i.val+1) b g = bank i.val b g + C i (choice i) b (deck i*g))
    (means : ∀ (i : Fin K) b, base (i.val+1) b = base i.val b + PackedDeckMean.mean (prob i) (C i) b 1)
    (a : G × B) :
    (bank K a.2 a.1 : ℝ) - (base K a.2 : ℝ) =
      (∑ i, moved C i (choice i,deck i) a) - ∑ i, motionMean (motionWeight prob) (moved C) i a := by
  let diff (i : Fin K) := moved C i (choice i,deck i) a - motionMean (motionWeight prob) (moved C) i a
  let term (j : ℕ) := if h : j < K then diff ⟨j,h⟩ else 0
  have hb (t : ℕ) (ht : t ≤ K) : (bank t a.2 a.1 : ℝ) - (base t a.2 : ℝ) = ∑ j ∈ range t, term j := by
    induction t with
    | zero =>
      have he : (bank 0 a.2 a.1 : ℝ) = (base 0 a.2 : ℝ) := by exact_mod_cast start a.2 a.1
      simp [he]
    | succ t ih =>
      let i : Fin K := ⟨t,ht⟩
      have ha := update i a.2 a.1
      have hμ := means i a.2
      change bank (t+1) a.2 a.1 = bank t a.2 a.1 + C i (choice i) a.2 (deck i*a.1) at ha
      change base (t+1) a.2 = base t a.2 + PackedDeckMean.mean (prob i) (C i) a.2 1 at hμ
      rw [ha,hμ,Nat.cast_add,Rat.cast_add,mean_cast _ _ i a, sum_range_succ, ← ih (by omega)]
      have hs : term t = diff i := by simp [term, i, show t < K from ht]
      rw [hs]
      dsimp only [diff,moved]
      ring
  rw [hb K le_rfl, ← Fin.sum_univ_eq_sum_range term, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp [term,diff,i.isLt]

/-- The left side of (6.2) in the independent-motion convention is precisely the normalized
final-bank energy controlled by the actual greedy run. -/
theorem normalized_array (prob : Fin K → J → ℚ) (C : Fin K → J → B → G → ℕ)
    (bank : ℕ → B → G → ℕ) (base : ℕ → B → ℚ) (choice : Fin K → J) (deck : Fin K → G)
    (start : ∀ b g, (bank 0 b g : ℚ) = base 0 b)
    (update : ∀ (i : Fin K) b g, bank (i.val+1) b g = bank i.val b g + C i (choice i) b (deck i*g))
    (means : ∀ (i : Fin K) b, base (i.val+1) b = base i.val b + PackedDeckMean.mean (prob i) (C i) b 1) :
    binEnergy (fun a : G × B => (bank K a.2 a.1 : ℝ)/K - (base K a.2 : ℝ)/K) =
      binEnergy (fun a => (∑ i, moved C i (choice i,deck i) a)/K -
        (∑ i, motionMean (motionWeight prob) (moved C) i a)/K) := by
  apply congrArg binEnergy
  funext a
  rw [← sub_div, ← sub_div, centered_final prob C bank base choice deck start update means a]

end PackedDeckEnergy

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochStep
section
/-!
# Quantitative estimates for one combining step

These are the two estimates in (6.3). Their inputs separate the profile's
geometric saving, the finite-motion mean estimate, and the deviations bounded
in (6.2). In particular the error from integer pooling is divided by the
number of packs. The concentration estimate allows new incidences to be
duplicated among boundedly many neighboring tiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {T B J : Type*} [Fintype T] [Fintype B] [Fintype J] [Nonempty J]

/-- The length estimate in (6.3), retaining the precise pooling cost and the
weighted variation constant for the actual bin arrays. -/
theorem normalized_length_saving (A : J → Equiv.Perm (T × B)) (length : T × B → ℝ)
    {h : ℝ} (hlen : ∀ b, 0 ≤ length b ∧ length b ≤ h) (hh : 0 ≤ h)
    (hpres : ∀ j b, length (A j b) = length b)
    (counts : T × B → ℕ) (mean : T × B → ℝ) {K ν W out err : ℝ} (hK : 0 < K) (hν : 0 ≤ ν)
    {m : ℕ} (hm : 0 < m)
    (hmean : W / 2 ≤ matchedLength A length mean)
    (hdev : Real.sqrt (Fintype.card T) *
        Real.sqrt (binEnergy (fun b => counts b / K - mean b)) ≤ err)
    (hsave : out / K ≤ W - ν * ((∑ b, length b * pooledBits m (fun j => counts (A j b))) / K)) :
    out / K ≤ (1 - ν / 2) * W +
        ν * (Fintype.card J * (h * (Real.sqrt (Fintype.card B) * err))) +
        ν * ((∑ b, length b * (Fintype.card J * m : ℕ)) / K) := by
  let s : T × B → ℝ := fun b => counts b / K
  let error := fun b => s b - mean b
  let pooled := ∑ b, length b * pooledBits m (fun j => counts (A j b))
  let loss := ∑ b, length b * (Fintype.card J * m : ℕ)
  have herr : (∑ b, |error b|) ≤ Real.sqrt (Fintype.card B) * err :=
    (tile_l1_le error).trans (mul_le_mul_of_nonneg_left hdev (Real.sqrt_nonneg _))
  have htotal : (∑ b, length b * |error b|) ≤ h * (Real.sqrt (Fintype.card B) * err) := by
    calc
      _ ≤ ∑ b, h * |error b| := sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_right (hlen b).2 (abs_nonneg _)
      _ = h * ∑ b, |error b| := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left herr hh
  have hlip := matchedLength_lipschitz A length s mean (fun b => (hlen b).1) hpres
  have hdiff := (abs_le.mp hlip).1
  have hweight := mul_le_mul_of_nonneg_left htotal
    (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
  have hmatch : W / 2 - Fintype.card J * (h * (Real.sqrt (Fintype.card B) * err)) ≤
      matchedLength A length s := by
    change _ ≤ Fintype.card J * ∑ b, length b * |s b - mean b| at hlip
    dsimp [error] at hweight
    linarith
  have hpool := pooledLength_loss_le A length counts hm (fun b => (hlen b).1)
  change matchedLength A length (fun b => counts b) - pooled ≤ loss at hpool
  have hscaled := div_le_div_of_nonneg_right hpool hK.le
  rw [sub_div, ← matchedLength_div A length (fun b => (counts b : ℝ)) hK.le] at hscaled
  have hcombined : W / 2 - Fintype.card J * (h * (Real.sqrt (Fintype.card B) * err)) -
      loss / K ≤ pooled / K := by
    change matchedLength A length s - pooled / K ≤ loss / K at hscaled
    linarith
  have hweighted := mul_le_mul_of_nonneg_left hcombined hν
  change out / K ≤ W - ν * (pooled / K) at hsave
  change out / K ≤ (1 - ν / 2) * W + _ + ν * (loss / K)
  linarith

private theorem sqrt_binEnergy_triangle {α : Type*} [Fintype α] (x y : α → ℝ) :
    Real.sqrt (binEnergy (fun a => x a + y a)) ≤
      Real.sqrt (binEnergy x) + Real.sqrt (binEnergy y) := by
  have hx : 0 ≤ binEnergy x := sum_nonneg fun a _ => sq_nonneg (x a)
  have hy : 0 ≤ binEnergy y := sum_nonneg fun a _ => sq_nonneg (y a)
  have hid : binEnergy (fun a => x a + y a) = binEnergy x + binEnergy y + 2 * ∑ a, x a * y a := by
    simp only [binEnergy, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    ring
  have hxy := Real.sum_mul_le_sqrt_mul_sqrt univ x y
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [hid]
  change _ ≤ Real.sqrt (binEnergy x) * Real.sqrt (binEnergy y) at hxy
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]

/-- The concentration estimate in (6.3) for profile replacements with
bounded neighboring source and output tiles. -/
theorem normalized_concentration [DecidableEq (T × B)]
    (near : T → Finset (T × B)) (s g : T × B → ℝ) (new : T → ℝ)
    (fanIn fanOut : ℕ) {W err : ℝ} (hnew : ∀ t, 0 ≤ new t)
    (hload : ∀ t, new t ≤ ∑ b ∈ near t, s b)
    (hIn : ∀ t, (near t).card ≤ fanIn)
    (hOut : ∀ b, (univ.filter fun t => b ∈ near t).card ≤ fanOut)
    (hmean : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy g) ≤ W)
    (hdev : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy (fun b => s b - g b)) ≤ err) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy new) ≤
      Real.sqrt ((fanIn : ℝ) * fanOut) * (W + err) := by
  have hloc := sum_sq_locality near s new fanIn fanOut hnew hload hIn hOut
  change binEnergy new ≤ _ * binEnergy s at hloc
  have hs := Real.sqrt_le_sqrt hloc
  rw [Real.sqrt_mul (by positivity)] at hs
  have htri := sqrt_binEnergy_triangle g (fun b => s b - g b)
  simp only [add_sub_cancel] at htri
  calc
    _ ≤ Real.sqrt (Fintype.card T) * (Real.sqrt ((fanIn : ℝ) * fanOut) * Real.sqrt (binEnergy s)) :=
      mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ((fanIn : ℝ) * fanOut) * (Real.sqrt (Fintype.card T) *
        (Real.sqrt (binEnergy g) + Real.sqrt (binEnergy (fun b => s b - g b)))) := by
      rw [mul_left_comm]
      gcongr
    _ ≤ _ := by rw [mul_add]; exact mul_le_mul_of_nonneg_left (add_le_add hmean hdev) (Real.sqrt_nonneg _)

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochIdeal
section
/-!
# Ideal direction counts from independent Haar frames

Uniformly permute the speeds, then sample an independent Haar angle in every
surface factor. A sign change is a rotation by half a turn and preserves Haar
measure, and reordering an independent product of identical angular laws
preserves its law. Hence every signed coordinate permutation preserves the
ideal direction law, even if some speeds vanish.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Classical

noncomputable section

/-- Haar probability for the component angle. -/
noncomputable def angularHaar : Measure Circle :=
  Measure.haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts Circle)

instance : IsProbabilityMeasure angularHaar :=
  ⟨Measure.haarMeasure_self (K₀ := ⟨⟨univ, isCompact_univ⟩, by simp⟩)⟩

instance : Measure.IsMulLeftInvariant angularHaar := by unfold angularHaar; infer_instance

variable {I : Type*} [Fintype I]

noncomputable def angles (I : Type*) [Fintype I] := Measure.pi (fun _ : I => angularHaar)

def rotateAngles (e : Equiv.Perm I) (s : I → Bool) (a : I → Circle) (i : I) : Circle :=
  (if s i then -1 else 1) * a (e i)

theorem preserving_rotateAngles (e : Equiv.Perm I) (s : I → Bool) :
    MeasurePreserving (rotateAngles e s) (angles I) (angles I) := by
  have hperm : MeasurePreserving (fun (a : I → Circle) i => a (e i)) (angles I) (angles I) := by
    convert measurePreserving_piCongrLeft (α := fun _ : I => Circle)
      (fun _ : I => angularHaar) e.symm using 1
    · funext a i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    all_goals rfl
  have hrot : MeasurePreserving (fun (a : I → Circle) i => (if s i then -1 else 1) * a i)
      (angles I) (angles I) :=
    measurePreserving_pi (fun _ : I => angularHaar) (fun _ : I => angularHaar)
      (fun i => measurePreserving_mul_left angularHaar (if s i then -1 else 1))
  exact hrot.comp hperm

/-- Tangent vector in a chosen permutation of the speeds and component angles. -/
def fromAngles (speed : I → ℝ) (f : Equiv.Perm I) (a : I → Circle) :
    PiLp 2 fun _ : I => ℂ := WithLp.toLp 2 fun i => speed (f i) • (a i : ℂ)

omit [Fintype I] in
theorem measurable_fromAngles (speed : I → ℝ) (f : Equiv.Perm I) :
    Measurable (fromAngles speed f) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i => by
    exact (measurable_const_smul (speed (f i))).comp
      (Circle.measurable_coe.comp (measurable_pi_apply (X := fun _ : I => Circle) i)))

omit [Fintype I] in
theorem factorPerm_fromAngles (speed : I → ℝ) (e f : Equiv.Perm I) (s : I → Bool)
    (a : I → Circle) :
    factorPerm e s (fromAngles speed f a) =
      fromAngles speed (e.trans f) (rotateAngles e s a) := by
  ext1 i
  cases hs : s i
  · change (if s i then -_ else _) = speed (f (e i)) • ((rotateAngles e s a i : Circle) : ℂ)
    simp [rotateAngles, hs, fromAngles]
  · change (if s i then -_ else _) = speed (f (e i)) • ((rotateAngles e s a i : Circle) : ℂ)
    simp [rotateAngles, hs, fromAngles]

/-- The mixture over all speed orderings of independent Haar component angles. -/
noncomputable def idealDirectionLaw (speed : I → ℝ) : Measure (PiLp 2 fun _ : I => ℂ) :=
  (Fintype.card (Equiv.Perm I) : ℝ≥0∞)⁻¹ •
    ∑ f : Equiv.Perm I, (angles I).map (fromAngles speed f)

instance (speed : I → ℝ) : IsProbabilityMeasure (idealDirectionLaw speed) := by
  classical
  constructor
  have hun (f : Equiv.Perm I) : ((angles I).map (fromAngles speed f)) univ = 1 := by
    rw [Measure.map_apply (measurable_fromAngles _ _) MeasurableSet.univ, preimage_univ]
    dsimp [angles]; simp
  simp [idealDirectionLaw, hun]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp)

/-- The signed factor group preserves the manuscript's actual ideal law. -/
instance (speed : I → ℝ) : SMulInvariantMeasure (signedFactorGroup I) _
    (idealDirectionLaw speed) := by
  classical
  constructor
  intro g S hS
  obtain ⟨e, sign, hg⟩ := g.property
  change idealDirectionLaw speed (g.val ⁻¹' S) = _
  rw [hg]
  have hp := (factorPerm_isometry e sign).continuous.measurable
  have hterm (f : Equiv.Perm I) :
      ((angles I).map (fromAngles speed f)) ((factorPerm e sign) ⁻¹' S) =
        ((angles I).map (fromAngles speed (e.trans f))) S := by
    rw [Measure.map_apply (measurable_fromAngles _ _) (hS.preimage hp),
      Measure.map_apply (measurable_fromAngles _ _) hS]
    have he : (fromAngles speed f) ⁻¹' ((factorPerm e sign) ⁻¹' S) =
        (rotateAngles e sign) ⁻¹' (fromAngles speed (e.trans f) ⁻¹' S) := by
      ext a
      change (factorPerm e sign (fromAngles speed f a) ∈ S) ↔ _
      rw [factorPerm_fromAngles]
      rfl
    rw [he]
    exact (preserving_rotateAngles e sign).measure_preimage (hS.preimage (measurable_fromAngles _ _)).nullMeasurableSet
  simp only [idealDirectionLaw, _root_.smul_apply, _root_.sum_apply, smul_eq_mul,
    hterm]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight e) (fun f => (angles I).map (fromAngles speed f) S)

/-- The mean ideal bin counts are invariant for each of the crossing
permutations, for the actual Haar-angle mixture. -/
theorem ideal_bin_invariant (speed : I → ℝ)
    (bins : DirectionBins (signedFactorGroup I) (PiLp 2 fun _ : I => ℂ))
    (g : signedFactorGroup I) (b : bins.Address) :
    idealDirectionLaw speed (bins.code ⁻¹' {bins.perm g b}) =
      idealDirectionLaw speed (bins.code ⁻¹' {b}) :=
  bins.ideal_mass _ g b

end

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochPlacement
section
/-!
# Placing a profiled crossing at the representative center

Scale the Euclidean gadget by half the segment length, embed its axes by
the signed factor directions and move the resulting product configuration
to the chosen center. Its ordinary and selector wires retain at least
the Euclidean saving after paying for a separate hook at each port.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

universe u

variable {I : Type*} [Fintype I] {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

/-- Moving the standard point to the chosen center by a translation and
positive scaling in each upper half-plane. -/
noncomputable def shiftTo (center x : HyperbolicHost I) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => (center i).re +ᵥ
    ((⟨(center i).im, (center i).im_pos⟩ : {a : ℝ // 0 < a}) • (x i))

/-- Center shifts preserve the product metric exactly. -/
theorem shiftTo_isometry (center : HyperbolicHost I) : Isometry (shiftTo center) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [PiLp.dist_eq_sum (p := 2) (by norm_num), PiLp.dist_eq_sum (p := 2) (by norm_num)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show dist (shiftTo center x i) (shiftTo center y i) = dist (x i) (y i) from
    ((UpperHalfPlane.isometry_real_vadd (center i).re).comp
      (UpperHalfPlane.isometry_pos_mul ⟨(center i).im, (center i).im_pos⟩)).dist_eq _ _]

omit [Fintype I] in
/-- The origin of the translated tangent chart is the actual representative center. -/
theorem shiftTo_chart_zero (center : HyperbolicHost I) :
    shiftTo center (productChart 0) = center := by
  ext1 i
  apply UpperHalfPlane.ext_re_im
  · change ((center i).re +ᵥ ((⟨(center i).im, (center i).im_pos⟩ : {a : ℝ // 0 < a}) •
      tangentChart 0)).re = _
    simp [tangentChart, timeCoord, UpperHalfPlane.vadd_re, UpperHalfPlane.pos_real_re]
  · change ((center i).re +ᵥ ((⟨(center i).im, (center i).im_pos⟩ : {a : ℝ // 0 < a}) •
      tangentChart 0)).im = _
    simp [tangentChart, timeCoord, UpperHalfPlane.vadd_im, UpperHalfPlane.pos_real_im]

/-- The Euclidean gadget axes embed as the orthonormal signed factor permutations
of the representative tangent direction. -/
noncomputable def crossingAxes (u : Direction D ℂ) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] Direction D ℂ := by
  let basis := EuclideanSpace.basisFun (Fin D) ℝ
  let f := basis.toBasis.constr ℝ (fun j => signedFlip j u)
  apply f.isometryOfOrthonormal (v := basis.toBasis) basis.orthonormal
  have h : f ∘ basis.toBasis = fun j => signedFlip j u :=
    funext fun j => basis.toBasis.constr_basis ℝ _ j
  rw [h]
  exact signedFlip_orthonormal u hu

/-- The image of a positive axis terminal is its prescribed direction. Negative
terminals follow by linearity of the embedding. -/
theorem crossingAxes_axis (u : Direction D ℂ) (hu : ‖u‖ = 1) (j : Fin D) :
    crossingAxes u hu (EuclideanSpace.single j 1) = signedFlip j u := by
  change (EuclideanSpace.basisFun (Fin D) ℝ).toBasis.constr ℝ (fun j => signedFlip j u)
      (EuclideanSpace.single j 1) = _
  rw [← EuclideanSpace.basisFun_apply]
  exact (EuclideanSpace.basisFun (Fin D) ℝ).toBasis.constr_basis ℝ _ j

/-- Actual weighted wire cost after placing all sites of one profile in the host. -/
noncomputable def placedCost {H : Type*} [PseudoMetricSpace H] (N : Crossing.Network D P bits)
    (place : N.Site → H) :
    ℝ := ∑ e : N.Edge, (N.width e : ℝ) * dist (place (N.src e)) (place (N.dst e))

/-- Actual hook cost, including a separate hook of the whole port width for
each displaced external terminal. -/
noncomputable def hookCost {H : Type*} [PseudoMetricSpace H] (N : Crossing.Network D P bits)
    (place : N.Site → H) (actual : P → H) : ℝ :=
  ∑ p, (bits p : ℝ) * dist (actual p) (place (N.attach p))

/-- A strict profile saving in the Euclidean unit ball survives uniform
rescaling, embedding into any product tangent plane, translation to any
representative center, and terminal displacements. This single radius works
for every number of copies and every term histogram of the identity. -/
theorem place_profile_saving {ν : ℝ} (hν : 0 < ν) :
    ∃ h > 0, ∀ s ∈ Set.Icc (0 : ℝ) h, ∀ {D : ℕ} {P : Type u} [Fintype P] {bits : P → ℕ}
      (N : Crossing.Network D P bits)
      (axes : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] PiLp 2 (fun _ : I => ℂ))
      (center : HyperbolicHost I) (actual : P → HyperbolicHost I),
      let total := ∑ p, (bits p : ℝ)
      let place := fun v => shiftTo center (productChart (s • axes (N.position v)))
      let canonical := fun p => shiftTo center (productLine (axes (N.position (N.attach p))) s)
      N.cost ≤ (1 - ν) * total →
      (∀ p, dist (actual p) (canonical p) ≤ (ν / 4) * s) →
      placedCost N place + hookCost N place actual ≤ (1 - ν / 2) * s * total := by
  obtain ⟨h, hh, hhook⟩ := uniform_product_hooks (I := I) (show 0 < ν / 4 by positivity)
  refine ⟨h, hh, ?_⟩
  intro s hs D P inst bits N axes center actual total place canonical hc ha
  have hwire : placedCost N place ≤ s * N.cost := by
    unfold placedCost Crossing.Network.cost
    rw [mul_sum]
    apply sum_le_sum
    intro e _
    dsimp only [place]
    rw [(shiftTo_isometry center).dist_eq, mul_left_comm s]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (productChart_dist_le _ _).trans_eq
    rw [dist_smul₀, axes.isometry.dist_eq, Real.norm_eq_abs, abs_of_nonneg hs.1]
  have hport : hookCost N place actual ≤ (ν / 2 * s) * total := by
    dsimp only [hookCost, total]
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    rw [mul_comm (ν / 2 * s)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hx := hhook s hs (axes (N.position (N.attach p)))
      (by simpa using N.in_ball (N.attach p))
    have hcan : dist (canonical p) (place (N.attach p)) ≤ ν / 4 * s := by
      dsimp only [canonical, place]
      rw [(shiftTo_isometry center).dist_eq, dist_comm]
      exact hx
    linarith only [dist_triangle (actual p) (canonical p) (place (N.attach p)), ha p, hcan]
  have hscaled := mul_le_mul_of_nonneg_left hc hs.1
  linarith only [hwire, hport, hscaled]

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BitVolume
section
/-!
# Degree and volume of bit networks

A bit wire has one binary index. A loop supplies two local ports at its
site, and an open wire supplies one local port at its attachment site.
The volume counts vertices and wires, including the external wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

/-- Volume of a network with one bit on every cable and every external port. -/
def bitVolume (N : Network D P bits) : ℕ :=
  Fintype.card N.Site + Fintype.card N.Edge + Fintype.card P

open scoped Classical in
/-- Degree counts incidences, even if the two ends of a cable have the same site. -/
noncomputable def bitDegree (N : Network D P bits) (v : N.Site) : ℕ :=
  (Finset.univ.filter (fun e : P ⊕ N.Edge × Bool =>
    Sum.elim N.attach (fun eb => if eb.2 then N.dst eb.1 else N.src eb.1) e = v)).card

/-- Each index carries a single bit, and no site has more than three ports. -/
def Trivalent (N : Network D P (fun _ => 1)) : Prop :=
  (∀ e, N.width e = 1) ∧ ∀ v, N.bitDegree v ≤ 3

end Crossing.Network

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CoverHeckeCoverDegree
section


/-!
# Degree of the maps between congruence levels

A fixed denominator motion loses twice its denominator exponent in depth.
Conjugation in the opposite direction also has this loss, so the image
contains a still deeper principal congruence subgroup. Its index is bounded
independently of the starting depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open BorderVNP.Hecke

private theorem gamma_add_le (d k : ℕ) : gamma (d+k) ≤ gamma d := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (gamma_next _).trans ih

private theorem gamma_index (d k : ℕ) :
    (gamma (d+2+k)).relIndex (gamma (d+2)) = (7^3)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show d+2+(k+1) = d+2+k+1 by omega]
    rw [← Subgroup.relIndex_mul_relIndex _ (gamma (d+2+k)) _ (gamma_next _) (gamma_add_le _ _)]
    have h := layer_relIndex (d+k)
    have h₁ : d+k+3 = d+2+k+1 := by omega
    have h₂ : d+k+2 = d+2+k := by omega
    rw [h₁,h₂] at h
    rw [h,ih,pow_succ' (7^3) k]

/-- Exact relative index of the represented congruence subgroups in the stable range. -/
theorem lattice_index (d k : ℕ) :
    (lattice (d+2+k)).relIndex (lattice (d+2)) = (7^3)^k := by
  let e := MonoidHom.ofInjective (gammaSL_injective (d+2))
  let S := (gamma (d+2+k)).subgroupOf (gamma (d+2))
  have hm : S.map e.toMonoidHom = (lattice (d+2+k)).subgroupOf (lattice (d+2)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y.val,hy⟩,rfl⟩
    · rintro ⟨y, hy⟩
      let t : gamma (d+2) := ⟨y.val, gamma_add_le _ _ y.property⟩
      exact ⟨t,y.property,Subtype.ext hy⟩
  change ((lattice (d+2+k)).subgroupOf (lattice (d+2))).index = _
  rw [← hm]
  exact (Subgroup.index_map_of_bijective (f := e.toMonoidHom) e.bijective S).trans (gamma_index d k)

/-- The image of the lattice for a motion whose input cover is at depth `l+2a`. -/
noncomputable def movedLattice (g : SL) (d : ℕ) : Subgroup SL :=
  (lattice d).map (MulAut.conj g).toMonoidHom

/-- The moved lattice is sandwiched between two principal levels separated by `4a`. -/
theorem movedLattice_bounds {g : SL} {a : ℕ} (hg : Clears g a) (l : ℕ) :
    lattice (l+4*a) ≤ movedLattice g (l+2*a) ∧ movedLattice g (l+2*a) ≤ lattice l := by
  constructor
  · intro x hx
    have hx' : x ∈ lattice (l+2*a+2*a) := by rwa [show l+2*a+2*a = l+4*a by omega]
    refine ⟨g⁻¹*x*g, ?_, ?_⟩
    · simpa using conjugate_lattice hg.inv (l+2*a) hx'
    · change g*(g⁻¹*x*g)*g⁻¹ = x
      simp [mul_assoc]
  · rintro _ ⟨x,hx,rfl⟩
    exact conjugate_lattice hg l hx

/-- The covering index is positive and bounded by a function of the denominator alone. -/
theorem movedLattice_index_bounds {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    0 < (movedLattice g (d+2+2*a)).relIndex (lattice (d+2)) ∧
    (movedLattice g (d+2+2*a)).relIndex (lattice (d+2)) ≤ (7^3)^(4*a) := by
  have hdiv := Subgroup.relIndex_dvd_of_le_left (lattice (d+2)) (movedLattice_bounds hg (d+2)).1
  rw [lattice_index] at hdiv
  have hpos : 0 < (7^3 : ℕ)^(4*a) := by positivity
  exact ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hpos.ne' hdiv), Nat.le_of_dvd hpos hdiv⟩

/-- The normalized frame at the deeper level is sent to the shallower one by left
multiplication by the motion. The conjugation estimate proves well-definedness. -/
noncomputable def descend {g : SL} {a : ℕ} (hg : Clears g a) (l : ℕ) :
    Cosets (lattice (l+2*a)) → Cosets (lattice l) :=
  Quotient.map (g * ·) fun x y h => QuotientGroup.rightRel_apply.mpr (by
    have hi := conjugate_lattice hg l (QuotientGroup.rightRel_apply.mp h)
    simpa [mul_assoc] using hi)

/-- Every frame on the shallower cover has a preimage on the deeper cover. -/
theorem descend_surjective {g : SL} {a : ℕ} (hg : Clears g a) (l : ℕ) :
    Function.Surjective (descend hg l) := by
  rintro ⟨x⟩
  exact ⟨coset _ (g⁻¹*x), by change coset _ (g*(g⁻¹*x)) = coset _ x; rw [mul_inv_cancel_left]⟩

private theorem map_relIndex_dvd {G Q : Type*} [Group G] [Group Q] (p : G →* Q)
    {A B : Subgroup G} (hAB : A ≤ B) :
    (A.map p).relIndex (B.map p) ∣ A.relIndex B := by
  have he : (A.map p).subgroupOf (B.map p) = (A.subgroupOf B).map (p.subgroupMap B) := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      exact ⟨⟨y,hAB hy⟩,hy,Subtype.ext h⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.val,hy,rfl⟩
  rw [Subgroup.relIndex, he]
  exact Subgroup.index_map_dvd _ (p.subgroupMap_surjective B)

/-- In the projective frame group the covering index is also positive and bounded
independently of the base depth. -/
theorem projective_index_bounds {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    let D := ((movedLattice g (d+2+2*a)).map project).relIndex ((lattice (d+2)).map project)
    0 < D ∧ D ≤ (7^3)^(4*a) := by
  have hdiv := map_relIndex_dvd project (movedLattice_bounds hg (d+2)).2
  have hb := movedLattice_index_bounds hg d
  exact ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hb.1.ne' hdiv),
    (Nat.le_of_dvd hb.1 hdiv).trans hb.2⟩

/-- Left multiplication gives the frame map between the actual projective covers. -/
noncomputable def projectiveDescend {g : SL} {a : ℕ} (hg : Clears g a) (l : ℕ) :
    Cosets ((lattice (l+2*a)).map project) → Cosets ((lattice l).map project) :=
  Quotient.map (project g * ·) fun x y h => QuotientGroup.rightRel_apply.mpr (by
    obtain ⟨v,hv,e⟩ := QuotientGroup.rightRel_apply.mp h
    refine ⟨g*v*g⁻¹,conjugate_lattice hg l hv,?_⟩
    simp [map_mul,e,mul_assoc])

end Cover.Frame

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ResidueBranchJet
section


/-!
# Truncated jets in a branch parameter

The top coefficient of the quotient by `U^p` reads the one-variable Cartier
operator. Replacing `U` by the increment of another Laurent parameter and
multiplying by its differential changes this functional by its Frobenius
Jacobian. This applies to ramified parameters whenever their derivative is
nonzero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.BranchJet

open Polynomial
open scoped LaurentSeries

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- The univariate truncated jet algebra at the branch. -/
abbrev Ring (K : Type*) [Field K] (p : ℕ) := AdjoinRoot ((X : (LaurentSeries K)[X]) ^ p)

noncomputable abbrev modulus := (X : (LaurentSeries K)[X]) ^ p

/-- The nilpotent increment of the branch uniformizer. -/
noncomputable def increment : Ring K p := AdjoinRoot.root (modulus p)

omit [Fact p.Prime] [CharP K p] [PerfectRing K p] in
/-- The defining power of the increment vanishes. -/
theorem increment_pow : (increment (K := K) p) ^ p = 0 := by
  rw [increment, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_eq_zero]

omit [CharP K p] [PerfectRing K p] in
private theorem of_injective : Function.Injective (AdjoinRoot.of (modulus (K := K) p)) :=
  AdjoinRoot.of.injective_of_monic_of_degree_pos (monic_X_pow _) (by
    rw [degree_X_pow]; exact_mod_cast (Fact.out : p.Prime).pos)

/-- The Laurent completion has the characteristic of its coefficient field. -/
scoped instance laurentChar : CharP (LaurentSeries K) p :=
  charP_of_injective_ringHom HahnSeries.C_injective p

/-- Truncation of the positive-order jet preserves the characteristic. -/
scoped instance jetChar : CharP (Ring K p) p :=
  charP_of_injective_ringHom (of_injective p) p

/-- Taylor substitution at the nilpotent increment of the uniformizer. -/
noncomputable def jet : LaurentSeries K →+* Ring K p :=
  taylorJet p 1 (AdjoinRoot.of (modulus p)) (increment p) (by simpa using increment_pow (K := K) p)

omit [Fact p.Prime] [CharP K p] [PerfectRing K p] in
/-- Coefficient of degree `p−1` on the quotient. -/
noncomputable def top : Ring K p →ₗ[LaurentSeries K] LaurentSeries K :=
  (Polynomial.lcoeff _ (p-1)).comp (AdjoinRoot.modByMonicHom (monic_X_pow _))

omit [CharP K p] [PerfectRing K p] in
/-- Multiples of the truncating monomial have zero top coefficient. -/
theorem top_mk (f : (LaurentSeries K)[X]) :
    top p (AdjoinRoot.mk (modulus p) f) = f.coeff (p-1) := by
  change (f %ₘ (X ^ p)).coeff (p-1) = _
  rw [modByMonic_eq_sub_mul_div, coeff_sub, coeff_X_pow_mul', ite_eq_right, sub_zero]
  have := (Fact.out : p.Prime).pos
  omega

/-- The jet equals the class of its Taylor polynomial representative. -/
theorem jet_eq_mk (D : LaurentSeries K) :
    jet p D = AdjoinRoot.mk (modulus p) (jetPolynomial p 1 D) := by
  rw [jet, ← eval_jetPolynomial, ← AdjoinRoot.aeval_eq, aeval_def]
  rfl

/-- Taking the top coefficient of a branch Taylor jet is Frobenius of Cartier. -/
theorem top_jet (D : LaurentSeries K) : top p (jet p D) = cartier p 1 D ^ p := by
  rw [jet_eq_mk, top_mk]
  simpa using jetPolynomial_top_coeff p 1 D

/-- Taylor substitution fixes Frobenius powers of Laurent functions. -/
theorem jet_pow (D : LaurentSeries K) :
    jet p (D ^ p) = algebraMap (LaurentSeries K) (Ring K p) (D ^ p) := by
  unfold jet taylorJet
  simpa using jetHom_term p 1 (AdjoinRoot.of (modulus (K := K) p))
    ((AdjoinRoot.of (modulus p)) (parameter K) + increment p)
    (by rw [pow_one, add_pow_char, increment_pow, add_zero, map_pow]) 0 D

/-- Taylor substitution fixes every element from a perfect coefficient field. -/
theorem jet_comp_of_perfect {E : Type*} [Field E] [ExpChar E p] [PerfectRing E p]
    (φ : E →+* LaurentSeries K) :
    (jet p).comp φ = (algebraMap _ (Ring K p)).comp φ := by
  ext c
  obtain ⟨b, hb⟩ := surjective_frobenius E p c
  change b ^ p = c at hb
  rw [← hb]
  simp only [RingHom.comp_apply, map_pow]
  exact (map_pow (jet p) (φ b) p).symm.trans ((jet_pow p (φ b)).trans (map_pow _ _ _))

/-- The Frobenius power of the Jacobian can leave the branch jet before taking
the top coefficient. This is the scalar manipulation in the chart formula. -/
theorem jacobian_weight (J A t' : LaurentSeries K) (hJ : J ≠ 0) :
    (t'^p)⁻¹ * top p (jet p (J^(p-1)) * jet p A * jet p t') =
      ((J / t') * cartier p 1 (A * (t'/J)))^p := by
  have hpow : J ^ p = J ^ (p-1) * J := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  have h : J ^ (p-1) * A * t' = J ^ p * (A * (t'/J)) := by
    rw [hpow]
    field_simp
  rw [← map_mul, ← map_mul, h, map_mul, jet_pow, ← Algebra.smul_def, map_smul,
    smul_eq_mul, top_jet, mul_pow, div_pow, div_eq_mul_inv]
  ring

/-- The increment of any Laurent function is killed by the same Frobenius power. -/
theorem jet_sub_pow (D : LaurentSeries K) :
    (jet p D - algebraMap _ (Ring K p) D)^p = 0 := by
  rw [sub_pow_char, ← map_pow, ← map_pow, jet_pow, sub_self]

/-- A change of parameter on the differential jet scales the top coefficient by
the Frobenius of the new parameter's derivative. -/
theorem top_increment_derivative (t : LaurentSeries K) (r : ℕ) :
    top p ((jet p t - algebraMap _ (Ring K p) t)^r *
      jet p (LaurentSeries.derivative K t)) =
    if r = p - 1 then (LaurentSeries.derivative K t)^p else 0 := by
  let T := jetPolynomial p 1 t - C t
  have hzero : T.coeff 0 = 0 := by
    have h := eval_jetPolynomial p 1 (RingHom.id (LaurentSeries K)) 0
      (by simp [zero_pow (Fact.out : p.Prime).ne_zero]) t
    rw [taylorJet_zero] at h
    change (jetPolynomial p 1 t - C t).coeff 0 = 0
    rw [coeff_sub, coeff_C_zero, sub_eq_zero, coeff_zero_eq_eval_zero]
    exact h
  have hone : T.coeff 1 = LaurentSeries.derivative K t := by
    change (jetPolynomial p 1 t - C t).coeff 1 = _
    rw [coeff_sub, coeff_C, ite_eq_right (by decide), sub_zero, jetPolynomial_coeff_one p 1 (by decide)]
  have hj : jet p t - algebraMap _ (Ring K p) t = AdjoinRoot.mk (modulus p) T := by
    dsimp only [T]
    rw [jet_eq_mk, map_sub, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  have hder : jet p (LaurentSeries.derivative K t) = AdjoinRoot.mk (modulus p) T.derivative := by
    rw [jet, ← eval_jetPolynomial_derivative p 1 (by decide), ← AdjoinRoot.aeval_eq, aeval_def]
    simp [T, AdjoinRoot.algebraMap_eq, increment]
  rw [hj, hder, ← map_pow, ← map_mul, top_mk]
  have h := top_jet_change p ((X : (LaurentSeries K)[X]) ^ r) T hzero
  simpa [hone, coeff_X_pow, ite_mul, eq_comm] using h

end Residue.BranchJet

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0061x2
section


-- SOURCE OAI.Computability.BorderVNP.PrivatePlacementSupplied
section
/-! # The supplied prefix in the actual packed network's cell-bank addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Crossing CellAddresses Function

open scoped Classical

variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- All supplied words of all cells, including each oriented crossing incidence and
each actual attached external port. -/
abbrev SuppliedWord := (c : Fin C) × Supplied N cell c

noncomputable def rowBounded (c : Fin C) : Supplied N cell c ↪ Fin ((m+m)+n) :=
  (((endRow N cell c edgeID).trans finSumFinEquiv.toEmbedding).sumMap
    ((Embedding.subtype _).trans portID)).trans finSumFinEquiv.toEmbedding

/-- Number supplied words first by their cell and then by the native sparse cable and
port row inside that cell. -/
noncomputable def suppliedID : SuppliedWord N cell ↪ Fin (C*((m+m)+n)) where
  toFun x := finProdFinEquiv (x.1,rowBounded N cell edgeID portID x.1 x.2)
  inj' := by
    rintro ⟨c,a⟩ ⟨c',b⟩ eq
    have parts := finProdFinEquiv.injective eq
    obtain rfl : c = c' := congrArg Prod.fst parts
    exact congrArg (Sigma.mk c) ((rowBounded N cell edgeID portID c).injective (congrArg Prod.snd parts))

/-- Width of a supplied network word, on its actual owning cell. -/
def supplyWidth (x : SuppliedWord N cell) := suppliedWidth N cell x.1 x.2

/-- In the original network's physical supplied bank, the cell-keyed total is the
sum of its true crossing and argument widths. -/
theorem dataSlabs_size (c : Fin C) :
    DataSlabs.size (fun x : SuppliedWord N cell => x.1) (supplyWidth N cell) c = suppliedSize N cell c := by
  rw [DataSlabs.size, Fintype.sum_sigma]
  rw [Finset.sum_eq_single c]
  · simp only [supplyWidth,suppliedSize,ite_true]
    apply Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
    exact fun _ _ => rfl
  · intro c' _ ne; simp [ne]
  · simp

/-- The within-cell prefix in the global supplied-word table agrees exactly with the
cell-local ordinal used by the native packet-scatter and private-cell compiler. -/
theorem dataSlabs_base (c : Fin C) (a : Supplied N cell c) :
    DataSlabs.base (fun x : SuppliedWord N cell => x.1)
      ((suppliedID N cell edgeID portID).trans Fin.valEmbedding) (supplyWidth N cell) ⟨c,a⟩ =
      CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) a := by
  rw [DataSlabs.base, CellSlabs.start, Fintype.sum_sigma]
  rw [Finset.sum_eq_single c]
  · apply Finset.sum_congr rfl
    intro b _
    have ib : (rowBounded N cell edgeID portID c b).val = suppliedRow N cell c edgeID portID b := rfl
    have ia : (rowBounded N cell edgeID portID c a).val = suppliedRow N cell c edgeID portID a := rfl
    change (if (finProdFinEquiv (c,rowBounded N cell edgeID portID c b)).val <
      (finProdFinEquiv (c,rowBounded N cell edgeID portID c a)).val then
      (if c = c then suppliedWidth N cell c b else 0) else 0) = _
    simp only [finProdFinEquiv_apply_val, ib, ia, Nat.add_lt_add_iff_right,ite_true]
  · intro c' _ ne
    apply Finset.sum_eq_zero; intro b _
    change (if _ then (if c' = c then _ else 0) else 0) = 0
    simp [ne]
  · simp

/-- The attached external port is an actual supplied word. Distinct port indices
remain distinct even when their sites are packed into the same cell. -/
def suppliedPort : P ↪ SuppliedWord N cell where
  toFun p := ⟨cell (N.attach p),.inr ⟨p,rfl⟩⟩
  inj' := by
    intro p q h
    let port? : SuppliedWord N cell → Option P := fun x => x.2.elim (fun _ => none) (fun a => some a.val)
    exact Option.some.inj (congrArg port? h)

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingJunctionCost
section
/-!
# Cost of a realized crossing network

The layout sum of Section 4.4 agrees with the edge-by-edge cost of the
network that implements its two cut factors and the opposite side tensor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p : ℕ}

private noncomputable def edgeCost {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (e : N.Edge) : ℝ :=
  N.width e * dist (N.position (N.src e)) (N.position (N.dst e))

private theorem antipode_costs (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) (i : Fin D) :
    (∑ sign : Bool, edgeCost (junctionNetwork m R negative I moveLeft z hz) (.inl (i,sign))) =
      m * (dist (-crossingTerminal negative i) 0 +
        if i ∈ (if moveLeft then I else Iᶜ).toLeft then dist (crossingTerminal negative i) z
        else dist (crossingTerminal negative i) 0) := by
  rw [Fintype.sum_bool]
  by_cases hi : Sum.inl i ∈ I <;> cases hn : negative i <;> cases moveLeft <;>
    simp [edgeCost, junctionNetwork, antipodalPosition, crossingTerminal, hi, hn] <;> ring

private theorem bridge_cost (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) (j : Fin p) :
    edgeCost (junctionNetwork m R negative I moveLeft z hz) (.inr (.inl j)) =
      if j ∈ (if moveLeft then I else Iᶜ).toRight then m * dist z 0 else 0 := by
  by_cases hj : Sum.inr j ∈ I <;> cases moveLeft <;>
    simp [edgeCost, junctionNetwork, hj, dist_comm]

private theorem split_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (f g : ι → ℝ) :
    (∑ i, if i ∈ S then f i else g i) = (∑ i ∈ S, f i) + ∑ i ∈ Sᶜ, g i := by
  rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sdiff_eq_filter]
  rfl

/-- The three-junction network charges exactly the physical layout cost, including
all rank bits, for either direction of displacement. -/
theorem junctionNetwork_cost (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) :
    (junctionNetwork m R negative I moveLeft z hz).cost =
      layoutCost negative (if moveLeft then I else Iᶜ) z m (Nat.clog 2 R) := by
  let N := junctionNetwork m R negative I moveLeft z hz
  let S := if moveLeft then I else Iᶜ
  let f (e : (Fin D × Bool) ⊕ (Fin p ⊕ Unit)) := edgeCost N e
  change (∑ e, f e) = layoutCost negative S z _ _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_unique (f := fun a : Unit ↦ f (.inr (.inr a)))]
  simp_rw [show ∀ i, (∑ sign : Bool, f (.inl (i,sign))) = _ from
    antipode_costs m R negative I moveLeft z hz]
  simp_rw [show ∀ j, f (.inr (.inl j)) = _ from bridge_cost m R negative I moveLeft z hz]
  have hr : f (.inr (.inr ())) = Nat.clog 2 R * dist z 0 := by
    cases moveLeft <;> simp [f, edgeCost, N, junctionNetwork, dist_comm]
  rw [hr, ← Finset.mul_sum, Finset.sum_add_distrib, split_sum, Finset.sum_ite_mem, Finset.univ_inter]
  unfold layoutCost
  simp only [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  dsimp only [S]
  ring

/-- A balanced cut yields a concrete network with the prescribed antipodal ports
and cost at most `2Dm − 0.002m`. The original cut stays fixed and only its moved
factor changes. -/
theorem exists_junctionNetwork_saving (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    {m R : ℕ} (hD : 441 ≤ D) (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlo : D + p ≤ 3 * I.card) (hhi : 3 * I.card ≤ 2 * (D + p))
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (R : ℝ) ≤ (2 : ℝ) ^ (1 / 50 * m * Real.sqrt D)) :
    ∃ (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1),
      (junctionNetwork m R negative I moveLeft z hz).cost ≤ 2 * D * m - m/500 := by
  obtain ⟨S, hs, z, hz, hcost⟩ := balanced_layout_saving negative I hD hp hlo hhi hlarge hrank
  rcases hs with rfl | rfl
  · exact ⟨true, z, hz, (junctionNetwork_cost m R negative S true z hz).le.trans hcost⟩
  · exact ⟨false, z, hz, (junctionNetwork_cost m R negative I false z hz).le.trans hcost⟩

end Crossing

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0084x2
section


-- SOURCE OAI.Computability.BorderVNP.ResidueCoordinateJets
section
/-!
# Coordinates on the two successive jet algebras

The parameter directions are truncated over the univariate branch jet.
Translating the parameter directions by their branch increments and changing
the last coordinate from the uniformizer to `t` gives the normalized
coefficient functional of the ambient chart.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.CoordinateJets

open BranchJet JetRing
open scoped BigOperators

noncomputable section

variable {κ σ : Type*} [Field κ] [Fintype σ] (p : ℕ) [Fact p.Prime]
  [CharP κ p] [PerfectRing κ p]

/-- The parameter jet algebra over the jet in the branch uniformizer. -/
abbrev Combined (σ κ : Type*) [Field κ] (p : ℕ) :=
  JetRing.Carrier σ (BranchJet.Ring κ p) (p-1)

/-- The parameter and time increments under the Taylor substitution. -/
def delta (x : σ → LaurentSeries κ) (t : LaurentSeries κ) : Option σ → Combined σ κ p
  | none => algebraMap (BranchJet.Ring κ p) _ (jet p t - algebraMap _ _ t)
  | some i => algebraMap (BranchJet.Ring κ p) _ (jet p (x i) - algebraMap _ _ (x i)) +
      coord (p-1) i

/-- The normalized top coefficient in the two successive jet rings. -/
def chartTop (t : LaurentSeries κ) : Combined σ κ p →ₗ[LaurentSeries κ] LaurentSeries κ :=
  ((LaurentSeries.derivative κ t)^p)⁻¹ •
    ((BranchJet.top p).comp <| (LinearMap.mulRight _ (jet p (LaurentSeries.derivative κ t))).comp <|
      (JetRing.top (ι := σ) (B := BranchJet.Ring κ p) (p-1)).restrictScalars (LaurentSeries κ))

/-- The chart top functional is one on the top monomial and zero on the other
reduced monomials, including when the time function is ramified. -/
theorem chartTop_monomial (x : σ → LaurentSeries κ) (t : LaurentSeries κ)
    (ht : LaurentSeries.derivative κ t ≠ 0) (b : Option σ → ℕ) (hb : ∀ i, b i ≤ p-1) :
    chartTop p t (∏ i, delta p x t i ^ b i) = if b = (fun _ => p-1) then 1 else 0 := by
  classical
  let z (i : σ) := jet p (x i) - algebraMap _ (BranchJet.Ring κ p) (x i)
  have htX := jet_top_translate (p-1) (JetRing.top (ι := σ) (B := BranchJet.Ring κ p) (p-1))
    z (coord (p-1)) (fun b _ => top_monomial (p-1) b) (fun i => b (some i)) (fun i => hb _)
  rw [Fintype.prod_option]
  change ((LaurentSeries.derivative κ t)^p)⁻¹ *
    BranchJet.top p (JetRing.top (p-1)
      ((algebraMap (BranchJet.Ring κ p) _ (jet p t - algebraMap _ _ t)) ^ b none *
        ∏ i, (algebraMap (BranchJet.Ring κ p) _ (z i) + coord (p-1) i)^b (some i)) *
        jet p (LaurentSeries.derivative κ t)) = _
  rw [← map_pow (algebraMap (BranchJet.Ring κ p) (Combined σ κ p)), ← Algebra.smul_def,
    map_smul, smul_eq_mul, htX]
  split_ifs with hx ha
  · rw [mul_one, top_increment_derivative, ite_eq_left (congrFun ha none), inv_mul_cancel₀
      (pow_ne_zero _ ht)]
  · have hn : b none ≠ p - 1 := by
      intro hn
      exact ha (funext fun i => by cases i with
        | none => exact hn
        | some j => exact congrFun hx j)
    rw [mul_one, top_increment_derivative, ite_eq_right hn, mul_zero]
  · rename_i ha
    exact False.elim (hx (by rw [ha]))
  · simp

omit [Fintype σ] in
/-- Every translated increment is nilpotent of the truncation order. -/
theorem delta_pow [ExpChar (Combined σ κ p) p] (x : σ → LaurentSeries κ) (t : LaurentSeries κ)
    (i : Option σ) : delta p x t i ^ p = 0 := by
  cases i with
  | none => rw [delta, ← map_pow, jet_sub_pow, map_zero]
  | some i =>
    rw [delta, add_pow_expChar, ← map_pow, jet_sub_pow, map_zero, zero_add]
    have := coord_pow (B := BranchJet.Ring κ p) (p-1) i
    rwa [Nat.sub_add_cancel (Fact.out : p.Prime).pos] at this

end
end Residue.CoordinateJets

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResiduePinsPolynomial
section
/-! # Residue pins for an ordinary input polynomial

This is the coefficient indexing of (10.1): a monomial of the input polynomial has
zero exponent of the Laurent parameter. Its matrix is weighted by the coefficient
of that monomial. The degree bound on the complete polynomial supplies all coordinate
bounds needed by the finite test space.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

variable {σ ι β E κ : Type*} [Field E] [Field κ] [Fintype σ] [Fintype ι] [Fintype β]

/-- The exponents of an ordinary polynomial in the mixed chart. -/
def polynomialIndex : (σ →₀ ℕ) →+ ((σ → ℕ) × ℤ) where
  toFun d := (d, 0)
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

/-- Embed a polynomial in the chart with no dependence on the invertible parameter. -/
noncomputable def polynomialChart : MvPolynomial σ E →+* Mixed σ E :=
  AddMonoidAlgebra.mapDomainRingHom E polynomialIndex

/-- Evaluating an ordinary polynomial in the chart agrees with formal polynomial evaluation. -/
theorem polynomialChart_eval {A : Type*} [CommRing A] (φ : E →+* A) (x : σ → A)
    (t : Aˣ) : (mixedEval φ x t).comp polynomialChart = MvPolynomial.eval₂Hom φ x := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [MvPolynomial.eval₂Hom_C]
    change mixedEval φ x t (AddMonoidAlgebra.mapDomain polynomialIndex (.single 0 c)) = φ c
    rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
    simp
  · intro i
    rw [MvPolynomial.eval₂Hom_X']
    change mixedEval φ x t (AddMonoidAlgebra.mapDomain polynomialIndex
      (.single (Finsupp.single i 1) 1)) = x i
    rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
    simp only [polynomialIndex, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_one, one_mul,
      zpow_zero, Units.val_one]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Finsupp.single_eq_of_ne hj]
    · simp

/-- The eigenvector identity for every degree-bounded ordinary polynomial regular at the
branch with value in the prime field. The matrix indices on the left are its own monomials. -/
theorem polynomial_eigenvector (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E]
    [Algebra (ZMod p) κ] [CharP κ p] [PerfectRing κ p]
    (φ : E →+* LaurentSeries κ) (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
    (η₀ : LaurentSeries κ) (B : Basis β (ZMod p) E) (L u : ℕ) (hq : 2 ≤ p ^ u)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E)
    (hCartier : CartierCompatibility p φ x t η₀ u g root)
    (A : MvPolynomial σ E) (hL : A.totalDegree ≤ L) (z : ZMod p)
    (hregular : 0 ≤ (MvPolynomial.eval₂ φ x A).order)
    (hvalue : (MvPolynomial.eval₂ φ x A).coeff 0 = algebraMap (ZMod p) κ z)
    (hpole : ∀ i : Index β σ (radius L (∑ j, (g j).totalDegree)),
      -((p ^ u : ℕ) : ℤ) ≤ (evaluate φ x t (test B i) * η₀).order) :
    let H := radius L (∑ j, (g j).totalDegree)
    let Ω := pin B H (testFunctional p φ x t η₀)
    (∑ μ ∈ A.support,
      weights B H (p ^ u) (by omega) g root (mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω =
        z • Ω := by
  let H := radius L (∑ j, (g j).totalDegree)
  let F := mixedToLaurent (polynomialChart A)
  let I := mixedIndex.comp (polynomialIndex (σ := σ))
  have hcoeff : F.coeff = A.coeff.mapDomain I := by
    change (A.coeff.mapDomain polynomialIndex).mapDomain mixedIndex = _
    exact Finsupp.mapDomain_comp.symm
  have hb (d : Exponent σ) (hd : d ∈ F.coeff.support) :
      d none = 0 ∧ ∀ i, 0 ≤ d (some i) ∧ d (some i) ≤ L := by
    rw [hcoeff] at hd
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hd)
    refine ⟨rfl, fun i => ⟨Int.natCast_nonneg _, ?_⟩⟩
    change (μ i : ℤ) ≤ (L : ℤ)
    exact_mod_cast (MvPolynomial.le_degreeOf_of_mem_support i hμ).trans
      ((A.degreeOf_le_totalDegree i).trans hL)
  have heval : evaluate φ x t F = MvPolynomial.eval₂ φ x A := by
    rw [show F = mixedToLaurent (polynomialChart A) from rfl, evaluate_embed]
    exact RingHom.congr_fun (polynomialChart_eval φ x t) A
  have he := eigenvector p φ x t η₀ B L u hq g root hCartier F z hb
    (heval ▸ hregular) (heval ▸ hvalue) hpole
  let W := weights B H (p ^ u) (by omega) g root
  have hs : F.coeff.sum (fun d c => W d c) = A.coeff.sum (fun μ a => W (I μ) a) := by
    rw [hcoeff]
    exact Finsupp.sum_mapDomain_index_addMonoidHom (fun d => (W d).toAddMonoidHom)
  change F.coeff.sum (fun d c => W d c) *ᵥ _ = _ at he
  rw [hs] at he
  exact he

end ResiduePins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResiduePinsFinite
section
/-! # One bounded extraction power for all residue matrices

The pin vector is determined by the tests alone. The extraction power used by every matrix
can be selected once from the pole bound and the finite coefficient field. Being a power of
the field cardinality makes its inverse Frobenius the identity on every coefficient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

/-- The exact number of rows (and of columns) in (10.1). -/
theorem pin_dimension {σ β E k : Type*} [Fintype σ] [Fintype β] [Field E] [Field k]
    [Algebra k E] (B : Basis β k E) (H : ℕ) :
    Fintype.card (Index β σ H) =
      Module.finrank k E * (H + 1) ^ Fintype.card σ * (2 * H + 1) := by
  change Fintype.card (β × {e : Exponent σ // InBox H e}) = _
  rw [Fintype.card_prod, box_card, Module.finrank_eq_card_basis B]
  ac_rfl

/-- The first positive power of the ground-field cardinality above a pole budget.
The integer exponent is expressed as a power of the characteristic to use Cartier. -/
theorem exists_pin_power (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] [Fintype E]
    [CharP E p] [PerfectRing E p] (D : ℕ) :
    ∃ u > 0, D < p ^ u ∧ p ^ u ≤ Fintype.card E * max D 1 ∧
      (iterateFrobeniusEquiv E p u).symm.toRingHom = RingHom.id E := by
  obtain ⟨e, _, he⟩ := FiniteField.card E p
  let m := Nat.log (Fintype.card E) D + 1
  have hpow : p ^ ((e : ℕ) * m) = Fintype.card E ^ m := by rw [he, pow_mul]
  refine ⟨(e : ℕ) * m, Nat.mul_pos e.pos (Nat.succ_pos _), ?_, ?_, ?_⟩
  · rw [hpow]
    exact Nat.lt_pow_succ_log_self Fintype.one_lt_card D
  · rw [hpow, show m = Nat.log (Fintype.card E) D + 1 from rfl, pow_succ']
    apply Nat.mul_le_mul_left
    rcases D with _ | n
    · simp
    · exact (Nat.pow_log_le_self _ n.succ_ne_zero).trans (le_max_left ..)
  · ext a
    apply (iterateFrobeniusEquiv E p ((e : ℕ) * m)).injective
    change (iterateFrobeniusEquiv E p ((e : ℕ) * m))
      ((iterateFrobeniusEquiv E p ((e : ℕ) * m)).symm a) = a ^ p ^ ((e : ℕ) * m)
    rw [RingEquiv.apply_symm_apply, hpow, FiniteField.pow_card_pow]

/-- The finite residue-pin construction of Lemma 10.1 from the coordinate Cartier formula,
one trace-one test, and a common bound on the test poles. The fixed pin and power serve every
regular polynomial of the prescribed degree, and the matrices use the identity coefficient map. -/
theorem residue_pins_of_branch {σ ι β E κ : Type*} [Fintype σ] [Fintype ι] [Fintype β]
    [Field E] [Fintype E] [Field κ]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [CharP E p] [PerfectRing E p]
    [Algebra (ZMod p) κ] [CharP κ p] [PerfectRing κ p]
    (φ : E →+* LaurentSeries κ) (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
    (η₀ : LaurentSeries κ) (B : Basis β (ZMod p) E) (L D : ℕ)
    (g : ι → MvPolynomial (Option σ) E)
    (hCartier : ∀ u > 0, CartierCompatibility p φ x t η₀ u g
      (iterateFrobeniusEquiv E p u).symm.toRingHom)
    (htrace : ∃ f : Mixed σ E, tracedRes p (mixedEval φ x t f * η₀) = 1)
    (hpole : ∀ i : Index β σ (radius L (∑ j, (g j).totalDegree)),
      -(D : ℤ) ≤ (evaluate φ x t (test B i) * η₀).order) :
    let H := radius L (∑ j, (g j).totalDegree)
    let Ω := pin B H (testFunctional p φ x t η₀)
    ∃ u > 0, D < p ^ u ∧ p ^ u ≤ Fintype.card E * max D 1 ∧ (∀ a : E, a ^ (p^u) = a) ∧ (∃ i, Ω i ≠ 0) ∧
      ∀ (A : MvPolynomial σ E), A.totalDegree ≤ L → ∀ z : ZMod p,
        0 ≤ (MvPolynomial.eval₂ φ x A).order →
        (MvPolynomial.eval₂ φ x A).coeff 0 = algebraMap (ZMod p) κ z →
        (∑ μ ∈ A.support, weights B H (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) g
          (RingHom.id E) (mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω = z • Ω := by
  obtain ⟨u, hu, hD, hbound, hroot⟩ := exists_pin_power p E D
  obtain ⟨f, hf⟩ := htrace
  have hpin := nonzero_of_trace_one p φ x t η₀ B L g _ hCartier f hf
  have hfix (a : E) : a ^ (p^u) = a := by
    have h := (iterateFrobeniusEquiv E p u).apply_symm_apply a
    have hs : (iterateFrobeniusEquiv E p u).symm a = a := RingHom.congr_fun hroot a
    rw [hs] at h
    exact h
  refine ⟨u, hu, hD, hbound, hfix, hpin, ?_⟩
  intro A hL z hr hz
  apply polynomial_eigenvector p φ x t η₀ B L u _ g (RingHom.id E) _ A hL z hr hz
  · exact fun i => le_trans (by exact_mod_cast (neg_le_neg (by exact_mod_cast hD.le : (D : ℤ) ≤ p ^ u))) (hpole i)
  · exact (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow hu.ne' p)
  · exact hroot ▸ hCartier u hu

end ResiduePins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueOutputSpecialization
section
/-!
# Specializing entire contractions at the branch

Equation (11.1) substitutes one regular output for each coefficient query.
Any polynomial in those outputs has nonnegative order and its constant
coefficient is the value of that same polynomial on the boundary. The
parameter coordinates used to produce the outputs may have arbitrary poles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries MvPolynomial
open scoped PowerSeries

variable {κ k σ ι : Type*} [Field κ] [CommRing k]

/-- A regular Laurent series is the image of the power series formed from its
nonnegative coefficients. -/
theorem of_nonnegative_coeffs {D : LaurentSeries κ} (h : 0 ≤ D.order) :
    ofPowerSeries ℤ κ (PowerSeries.mk fun i => D.coeff i) = D := by
  ext i
  change ((PowerSeries.mk fun n : ℕ => D.coeff n : PowerSeries κ) : LaurentSeries κ).coeff i = _
  rw [PowerSeries.coeff_coe]
  by_cases hi : i < 0
  · rw [ite_eq_left hi, coeff_eq_zero_of_lt_order (hi.trans_le h)]
  · rw [ite_eq_right hi, PowerSeries.coeff_mk]
    congr 1
    omega

/-- Laurent series coming from power series have nonnegative order, including zero. -/
theorem ofPowerSeries_nonnegative (f : PowerSeries κ) : 0 ≤ (ofPowerSeries ℤ κ f).order := by
  by_cases hf : ofPowerSeries ℤ κ f = 0
  · simp [hf]
  · apply (le_order_iff_forall hf).mpr
    intro i hi
    exact (PowerSeries.coeff_coe f i).trans (ite_eq_left hi)

/-- Simultaneous specialization for any formal polynomial in the regular table
outputs, including every pin-indexed contraction in Section 11. -/
theorem output_specializes (ψ : k →+* κ) (Y : ι → LaurentSeries κ) (c : ι → k)
    (hy : ∀ i, 0 ≤ (Y i).order) (hc : ∀ i, (Y i).coeff 0 = ψ (c i))
    (P : MvPolynomial ι k) :
    let A := eval₂Hom (HahnSeries.C.comp ψ) Y P
    0 ≤ A.order ∧ A.coeff 0 = ψ (eval c P) := by
  let v (i : ι) : PowerSeries κ := PowerSeries.mk fun n => (Y i).coeff n
  let F := eval₂Hom (PowerSeries.C.comp ψ) v P
  have hF : ofPowerSeries ℤ κ F = eval₂Hom (HahnSeries.C.comp ψ) Y P := by
    dsimp only [F]
    rw [map_eval₂Hom]
    congr 2
    · exact RingHom.ext fun a => ofPowerSeries_C (Γ := ℤ) (ψ a)
    · exact funext fun i => of_nonnegative_coeffs (hy i)
  rw [← hF]
  refine ⟨ofPowerSeries_nonnegative F, ?_⟩
  rw [show ((ofPowerSeries ℤ κ) F).coeff 0 = PowerSeries.constantCoeff F from
    (ofPowerSeries_apply_coeff F 0).trans (PowerSeries.coeff_zero_eq_constantCoeff_apply F)]
  dsimp only [F]
  rw [map_eval₂Hom]
  have hmap : (PowerSeries.constantCoeff : PowerSeries κ →+* κ).comp (PowerSeries.C.comp ψ) = ψ := by
    ext a
    simp
  have hval : (fun i => PowerSeries.constantCoeff (v i)) = ψ ∘ c := by
    funext i
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact hc i
  rw [hmap, hval]
  exact (map_eval₂Hom (RingHom.id k) c ψ P).symm

/-- Specialization after formal substitution over an extension of the prime field.
This form takes the parameter polynomial whose degree enters the pin bound. -/
theorem substituted_output_specializes {E : Type*} [CommRing E] (p : ℕ)
    (ψ : ZMod p →+* κ) (φ : E →+* LaurentSeries κ) (base : ZMod p →+* E)
    (x : σ → LaurentSeries κ) (Y : ι → MvPolynomial σ E) (c : ι → ZMod p)
    (hy : ∀ i, 0 ≤ (eval₂Hom φ x (Y i)).order)
    (hc : ∀ i, (eval₂Hom φ x (Y i)).coeff 0 = ψ (c i)) (P : MvPolynomial ι (ZMod p)) :
    let A := eval₂Hom (MvPolynomial.C.comp base) Y P
    0 ≤ (eval₂Hom φ x A).order ∧ (eval₂Hom φ x A).coeff 0 = ψ (eval c P) := by
  have hb : (eval₂Hom φ x).comp (MvPolynomial.C.comp base) = HahnSeries.C.comp ψ :=
    RingHom.ext_zmod _ _
  have h := map_eval₂Hom (MvPolynomial.C.comp base) Y (eval₂Hom φ x) P
  rw [hb] at h
  dsimp only
  rw [h]
  exact output_specializes ψ _ c hy hc P

end Residue

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamRecords
section


/-!
# Shared-memory records in the team simulation

In §7.2 of *An explicit VNP family requires superpolynomial border circuit size over every
field*, every probe claims the previous word, including a probe which overwrites it. A read
copies that word to the output field. The actual Batcher sort groups records by address and
then time. Its neighboring-record check recovers precisely the unique chronological record
list of the supplied reads and writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamRecords

open VPVNP

/-- The occupied four-word slot from §7.2. -/
structure Record (Word : Type*) where
  /-- Memory address of the probe. -/
  address : ℕ
  /-- Global tick, zero for initialization. -/
  tick : ℕ
  /-- Guessed previous word. -/
  before : Word
  /-- Word left by the instruction. -/
  after : Word
  deriving DecidableEq

variable {Word : Type*}

/-- Chronological order. Time-zero initialization records are enumerated by address. -/
def Chronological (rs : List (Record Word)) : Prop :=
  rs.Pairwise fun r s => r.tick < s.tick ∨ r.tick = s.tick ∧ r.address < s.address

/-- Sorted active slots, with strict time order inside each address. -/
def AddressSorted (rs : List (Record Word)) : Prop :=
  rs.Pairwise fun r s => r.address < s.address ∨ r.address = s.address ∧ r.tick < s.tick

def previousWord [Zero Word] (p : Option (Record Word)) (a : ℕ) : Word :=
  match p with
  | none => 0
  | some r => if r.address = a then r.after else 0

/-- Test the previous field against the preceding resulting word, or zero at a new address. -/
def NeighborCheck [Zero Word] (prev : Option (Record Word)) : List (Record Word) → Prop
  | [] => True
  | r :: rs => r.before = previousWord prev r.address ∧ NeighborCheck (some r) rs

/-- Chronological execution of the occupied slots from memory `m`. -/
def MemoryCheck (m : ℕ → Word) : List (Record Word) → Prop
  | [] => True
  | r :: rs => r.before = m r.address ∧ MemoryCheck (Function.update m r.address r.after) rs

/-- Read half of a physical probe, checking the claimed previous word. -/
def inputRecord (r : Record Word) : RAMMemory.Record Word :=
  ⟨.read, r.address, r.before, r.tick, 2 * r.address⟩

/-- Write half of the same probe. Its ordinal immediately follows the read half. -/
def outputRecord (r : Record Word) : RAMMemory.Record Word :=
  ⟨.write, r.address, r.after, r.tick, 2 * r.address + 1⟩

/-- Two ordinary memory records implementing one four-word before/after probe. -/
def pair (r : Record Word) : List (RAMMemory.Record Word) :=
  [inputRecord r, outputRecord r]

/-- Checking all expanded read/write pairs from a memory is equivalent to checking the probes. -/
theorem memoryCheck_pair (rs : List (Record Word)) (m : ℕ → Word) :
    RAMMemory.ReadsCorrect m (rs.flatMap pair) ↔ MemoryCheck m rs := by
  induction rs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    have hread : RAMMemory.afterRecord m (inputRecord r) = m := rfl
    have hwrite : RAMMemory.afterRecord m (outputRecord r) = Function.update m r.address r.after := rfl
    simp only [List.flatMap_cons, pair, List.cons_append, List.nil_append, RAMMemory.ReadsCorrect,
      hread, hwrite, ih, MemoryCheck]
    simp [inputRecord, outputRecord]

private theorem neighborCheck_pair [Zero Word] (rs : List (Record Word)) (p : Option (Record Word)) :
    RAMMemory.PredecessorCheck (p.map outputRecord) (rs.flatMap pair) ↔ NeighborCheck p rs := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    have h : RAMMemory.PredecessorCheck (some (outputRecord r)) (rs.flatMap pair) ↔
        NeighborCheck (some r) rs := ih (some r)
    simp only [List.flatMap_cons, pair, List.cons_append, List.nil_append,
      RAMMemory.PredecessorCheck, h, NeighborCheck]
    cases p <;> simp [inputRecord, outputRecord, RAMMemory.previousValue, previousWord]
    tauto

/-- Read/write expansion preserves strict chronological ordering, including initializations. -/
theorem pair_chronological {rs : List (Record Word)} (h : Chronological rs) :
    RAMMemory.Chronological (rs.flatMap pair) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    obtain ⟨hr, ht⟩ := List.pairwise_cons.mp h
    apply List.pairwise_append.mpr
    refine ⟨?_, ih ht, ?_⟩
    · simp [pair, inputRecord, outputRecord, RAMMemory.Record.timestamp, Prod.Lex.toLex_lt_toLex]
    · intro a ha b hb
      obtain ⟨s, hs, hb⟩ := List.mem_flatMap.mp hb
      have hrs := hr s hs
      simp [pair] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [inputRecord, outputRecord, RAMMemory.Record.timestamp, Prod.Lex.toLex_lt_toLex] <;>
        omega

private theorem pair_addressSorted {rs : List (Record Word)} (h : AddressSorted rs) :
    RAMMemory.AddressSorted (rs.flatMap pair) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    obtain ⟨hr, ht⟩ := List.pairwise_cons.mp h
    apply List.pairwise_append.mpr
    refine ⟨?_, ih ht, ?_⟩
    · simp [pair, inputRecord, outputRecord, RAMMemory.Record.timestamp, Prod.Lex.toLex_lt_toLex]
    · intro a ha b hb
      obtain ⟨s, hs, hb⟩ := List.mem_flatMap.mp hb
      have hrs := hr s hs
      simp [pair] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [inputRecord, outputRecord, RAMMemory.Record.timestamp, Prod.Lex.toLex_lt_toLex] <;>
        omega

/-- For the paper's four-word records the address-local tests recover every previous word,
including the word overwritten by a write. -/
theorem neighborCheck_iff_memoryCheck [Zero Word] {chron sorted : List (Record Word)}
    (hp : chron.Perm sorted) (ht : Chronological chron) (ha : AddressSorted sorted) :
    NeighborCheck none sorted ↔ MemoryCheck (fun _ => 0) chron := by
  exact (neighborCheck_pair sorted none).symm.trans
    ((RAMMemory.predecessorCheck_iff_readsCorrect (hp.flatMap fun _ _ => .refl _)
      (pair_chronological ht) (pair_addressSorted ha)).trans (memoryCheck_pair ..))

/-- A fixed path specifies each address and the word to be written, if any. -/
structure Access (Word : Type*) where
  /-- Address read or written. -/
  address : ℕ
  /-- Logical time of this probe. -/
  tick : ℕ
  /-- A present value overwrites the word; an absent value denotes a read. -/
  write : Option Word

/-- Fill a record using a local guess for the previous word. -/
def Access.record (e : Access Word) (v : Word) : Record Word :=
  ⟨e.address, e.tick, v, e.write.getD v⟩

/-- Local instruction checks fix the address, tick and action, leaving the old word to be checked. -/
def Matches (es : List (Access Word)) (rs : List (Record Word)) : Prop :=
  List.Forall₂ (fun (e : Access Word) (r : Record Word) => r = e.record r.before) es rs

/-- The records obtained by executing a fixed path from memory `m`. -/
def transcript (m : ℕ → Word) : List (Access Word) → List (Record Word)
  | [] => []
  | e :: es =>
    let r := e.record (m e.address)
    r :: transcript (Function.update m r.address r.after) es

/-- Every chronological execution supplies all the locally prescribed fields. -/
theorem matches_transcript (m : ℕ → Word) (es : List (Access Word)) :
    Matches es (transcript m es) := by
  induction es generalizing m with
  | nil => exact .nil
  | cons e es ih => exact .cons rfl (ih _)

/-- Given the locally prescribed memory actions, a passing chronological transcript is unique. -/
theorem memoryCheck_iff_transcript {es : List (Access Word)} {rs : List (Record Word)}
    (h : Matches es rs) (m : ℕ → Word) : MemoryCheck m rs ↔ rs = transcript m es := by
  induction h generalizing m with
  | nil => simp [MemoryCheck, transcript]
  | @cons e r es rs he _ ih =>
    change r = e.record r.before at he
    constructor
    · rintro ⟨hbefore, hrest⟩
      have hr : r = e.record (m e.address) := by
        have haddr : r.address = e.address := congrArg Record.address he
        exact he.trans (congrArg e.record (hbefore.trans (congrArg m haddr)))
      rw [transcript, ← hr, ih _ |>.mp hrest]
    · intro eqs
      have hr := (List.cons.inj eqs).1
      refine ⟨?_, (ih _).mpr ?_⟩
      · rw [hr]; rfl
      · simpa only [hr] using (List.cons.inj eqs).2

/-- A padding slot compares above occupied slots, with deterministic payload tie-breaking. -/
structure Slot (Word : Type*) where
  /-- The four-word record, or the unique empty slot. -/
  record : Option (Record Word)

/-- Primary address-time key, then previous and resulting words, with padding last. -/
def Slot.code (s : Slot Word) : WithTop (Lex (Lex (ℕ × ℕ) × Lex (Word × Word))) :=
  match s.record with
  | none => ⊤
  | some r => ↑(toLex (toLex (r.address, r.tick), toLex (r.before, r.after)))

theorem slot_injective : Function.Injective (@Slot.code Word) := by
  rintro ⟨a⟩ ⟨b⟩ h
  cases a with
  | none => cases b <;> simp_all [Slot.code]
  | some r =>
    cases b with
    | none => simp [Slot.code] at h
    | some s =>
      cases r; cases s; simp_all [Slot.code]

instance [LinearOrder Word] : LinearOrder (Slot Word) := LinearOrder.lift' Slot.code slot_injective

/-- The occupied records on the output wires of the actual ascending Batcher network. -/
def sortedRecords [LinearOrder Word] (b : ℕ) (xs : RAMSort.Wires b (Slot Word)) :
    List (Record Word) :=
  (List.ofFn (RAMSort.sort b true xs)).filterMap Slot.record

private theorem perm_sortedRecords [LinearOrder Word] (b : ℕ) (xs : RAMSort.Wires b (Slot Word)) :
    ((List.ofFn xs).filterMap Slot.record).Perm (sortedRecords b xs) :=
  (RAMSort.sort_perm b true xs).symm.filterMap _

private theorem addressSorted_sortedRecords [LinearOrder Word] {chron : List (Record Word)}
    {b : ℕ} {xs : RAMSort.Wires b (Slot Word)}
    (hp : chron.Perm ((List.ofFn xs).filterMap Slot.record)) (ht : Chronological chron) :
    AddressSorted (sortedRecords b xs) := by
  have hs : (List.ofFn (RAMSort.sort b true xs)).Pairwise (· ≤ ·) := by
    exact List.pairwise_ofFn.mpr fun _ _ h => RAMSort.sort_monotone _ _ h.le
  have hweak : (sortedRecords b xs).Pairwise fun r s =>
      r.address < s.address ∨ r.address = s.address ∧ r.tick ≤ s.tick := by
    apply hs.filterMap Slot.record
    rintro ⟨x⟩ ⟨y⟩ h r hxr s hys
    change x = some r at hxr
    change y = some s at hys
    subst x; subst y
    change Slot.code ⟨some r⟩ ≤ Slot.code ⟨some s⟩ at h
    simp only [Slot.code, WithTop.coe_le_coe,
      Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex] at h
    rcases h with ha | ⟨ha, _⟩
    · omega
    · have he := congrArg ofLex ha
      exact Or.inr ⟨congrArg Prod.fst he, (congrArg Prod.snd he).le⟩
  let key (r : Record Word) := (r.address, r.tick)
  have hn : (chron.map key).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_map.mpr
    exact ht.imp fun hr he => by
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      simp only [key] at h₁ h₂
      omega
  have hn' := ((hp.trans (perm_sortedRecords b xs)).map key).nodup_iff.mp hn
  have hne := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hn')
  exact (hweak.and hne).imp fun ⟨hw, hd⟩ => hw.imp_right fun ⟨ha, ht'⟩ =>
    ⟨ha, lt_of_le_of_ne ht' fun he => hd (Prod.ext ha he)⟩

/-- The valid order of probes in a path. Distinct initialization addresses may share tick zero. -/
def Timed (es : List (Access Word)) : Prop :=
  (es.map fun e => toLex (e.tick, e.address)).Pairwise (· < ·)

/-- The timestamps and addresses on a matching record trace inherit the instruction order. -/
theorem chronological_of_matches {es : List (Access Word)} {rs : List (Record Word)}
    (he : Matches es rs) (ht : Timed es) : Chronological rs := by
  have keys : (rs.map fun r => toLex (r.tick, r.address)) = es.map fun e => toLex (e.tick, e.address) := by
    clear ht
    induction he with
    | nil => rfl
    | cons h _ ih =>
      simp only [List.map_cons, ih, List.cons.injEq, and_true]
      rw [h]
      rfl
  change (es.map fun e => toLex (e.tick, e.address)).Pairwise (· < ·) at ht
  rw [← keys] at ht
  exact (List.pairwise_map.mp ht).imp fun h => Prod.Lex.toLex_lt_toLex.mp h

/-- Running the actual Batcher network and testing its neighbors accepts precisely the unique
transcript of the specified path, even when the physical inputs are arbitrarily interleaved
among processors and padded with empty records. -/
theorem sortedCheck_iff_transcript [LinearOrder Word] [Zero Word] {es : List (Access Word)}
    {rs : List (Record Word)} {b : ℕ} {xs : RAMSort.Wires b (Slot Word)}
    (he : Matches es rs) (ht : Timed es)
    (hp : rs.Perm ((List.ofFn xs).filterMap Slot.record)) :
    NeighborCheck none (sortedRecords b xs) ↔ rs = transcript (fun _ => 0) es :=
  let hchron := chronological_of_matches he ht
  (neighborCheck_iff_memoryCheck (hp.trans (perm_sortedRecords b xs)) hchron
    (addressSorted_sortedRecords hp hchron)).trans (memoryCheck_iff_transcript he _)

private theorem exists_padded_input {rs : List (Record Word)} {b : ℕ} (hfit : rs.length ≤ 2 ^ b) :
    ∃ xs : RAMSort.Wires b (Slot Word), (List.ofFn xs).filterMap Slot.record = rs := by
  let padded := rs.map (fun r => Slot.mk (some r)) ++ List.replicate (2 ^ b - rs.length) ⟨none⟩
  have hlen : padded.length = 2 ^ b := by simp [padded, Nat.add_sub_cancel' hfit]
  let xs : RAMSort.Wires b (Slot Word) := fun i => padded[i.val]'(by rw [hlen]; exact i.isLt)
  have hraw : List.ofFn xs = padded := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hi'
      simp [xs]
  refine ⟨xs, ?_⟩
  rw [hraw]
  simp [padded, List.filterMap_map]

/-- For every timed path that fits in the padded array there is exactly one chronological
list of previous and resulting words with a successful sort and local neighbor checks. -/
theorem existsUnique_sorted_transcript [LinearOrder Word] [Zero Word] (es : List (Access Word))
    {b : ℕ} (ht : Timed es) (hfit : es.length ≤ 2 ^ b) :
    ∃! rs, Matches es rs ∧ ∃ xs : RAMSort.Wires b (Slot Word),
      rs.Perm ((List.ofFn xs).filterMap Slot.record) ∧ NeighborCheck none (sortedRecords b xs) := by
  let rs := transcript (fun _ => 0) es
  have hm : Matches es rs := matches_transcript ..
  obtain ⟨xs, hxs⟩ := exists_padded_input (hm.length_eq ▸ hfit)
  refine ⟨rs, ⟨hm, xs, hxs ▸ .refl _, ?_⟩, ?_⟩
  · exact (sortedCheck_iff_transcript hm ht (hxs ▸ .refl _)).mpr rfl
  · rintro candidate ⟨hlocal, ys, hperm, hcheck⟩
    exact (sortedCheck_iff_transcript hlocal ht hperm).mp hcheck

/-- Each prescribed input word occupies its own address, with timestamp zero. -/
def initialization (S : ℕ) (header : ℕ → Word) : List (Access Word) :=
  (List.range S).map fun a => ⟨a, 0, some (header a)⟩

/-- Time-zero initialization can precede any correctly ordered trace beginning at tick one. -/
theorem timed_initialization {S : ℕ} {header : ℕ → Word} {es : List (Access Word)}
    (ht : Timed es) (hpos : ∀ e ∈ es, 0 < e.tick) : Timed (initialization S header ++ es) := by
  simp only [Timed, List.map_append, List.pairwise_append, initialization, List.map_map]
  refine ⟨?_, ht, ?_⟩
  · apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp fun h => by simpa [Prod.Lex.toLex_lt_toLex] using h
  · intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hpos e he))

/-- Initialization claims zero even on writes and installs precisely the prescribed header.
All subsequent records start from that memory. -/
theorem transcript_initialization [Zero Word] (S : ℕ) (header : ℕ → Word) (es : List (Access Word)) :
    transcript (fun _ => 0) (initialization S header ++ es) =
      (List.range S).map (fun a => ⟨a, 0, 0, header a⟩) ++
        transcript (RAMMemory.initialMemory S header) es := by
  induction S generalizing es with
  | zero =>
    have hm : RAMMemory.initialMemory 0 header = fun _ => 0 := by
      funext a
      simp [RAMMemory.initialMemory]
    simp [initialization, hm]
  | succ S ih =>
    have hinit : initialization (S + 1) header =
        initialization S header ++ [⟨S, 0, some (header S)⟩] := by
      simp [initialization, List.range_succ]
    have hm : Function.update (RAMMemory.initialMemory S header) S (header S) =
        RAMMemory.initialMemory (S + 1) header := by
      funext a
      by_cases ha : a = S
      · subst a; simp [RAMMemory.initialMemory]
      · have hlt : a < S + 1 ↔ a < S := by omega
        simp [Function.update_of_ne ha, RAMMemory.initialMemory, hlt]
    rw [hinit, List.append_assoc, ih, List.range_succ]
    simp [transcript, Access.record, RAMMemory.initialMemory, hm]

/-- A local subroutine reads `q` consecutive words on its first `q` ticks.
The remaining tick of its `q+1` charge emits no memory record. -/
def readBurst (a t : ℕ) : ℕ → List (Access Word)
  | 0 => []
  | q + 1 => ⟨a, t, none⟩ :: readBurst (a + 1) (t + 1) q

/-- Consecutive subroutine reads preserve memory, including the words visible to following
instructions. The returned record at offset `i` contains exactly the word at `a+i`. -/
theorem transcript_readBurst (m : ℕ → Word) (a t q : ℕ) (es : List (Access Word)) :
    transcript m (readBurst a t q ++ es) =
      (List.ofFn fun i : Fin q => ⟨a + i.val, t + i.val, m (a + i.val), m (a + i.val)⟩) ++
        transcript m es := by
  induction q generalizing a t with
  | zero => simp [readBurst]
  | succ q ih =>
    rw [List.ofFn_succ]
    simp [readBurst, transcript, Access.record, Function.update_eq_self, ih,
      Nat.add_assoc, Nat.add_comm 1]

end TeamRecords

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0102x1
section


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionEnergy
section
/-!
# The least energy budget of a fresh wire

Section 4.2 chooses the first positive `H` with `Q(H) > 2H · 2^m`.
Taking logarithms at this budget and at its predecessor gives the exact
leading constant even though the least budget need not be a smooth function.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter VPVNP.Crossing
open scoped Topology

/-- The manuscript's count uses half-integral energies. -/
abbrev stateCountAt (H : ℕ) : ℕ := cutoffCount (2*H)

/-- Growth constant in the manuscript's original, undoubled energy units. -/
noncomputable def countExponent : ℝ := stateExponent * Real.sqrt 2

/-- Equation (4.1), in base two and the original energy units. -/
theorem stateCountAt_limit :
    Tendsto (fun H : ℕ => Real.logb 2 (stateCountAt H) / Real.sqrt H)
      atTop (𝓝 countExponent) := by
  have hh : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 2*n) tendsto_id
  apply ((cutoffCount_limit.comp hh).mul_const (Real.sqrt 2)).congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  unfold stateCountAt
  field_simp

/-- The constant in the state-count asymptotic is strictly positive. -/
theorem countExponent_pos : 0 < countExponent := mul_pos stateExponent_pos (by positivity)

private theorem logb_over_sqrt :
    Tendsto (fun n : ℕ => Real.logb 2 n / Real.sqrt n) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).div_const (Real.log 2)
  rw [zero_div] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Real.logb, Real.sqrt_eq_rpow]
  ring

private noncomputable def netBits (H : ℕ) : ℝ :=
  Real.logb 2 (stateCountAt H) - Real.logb 2 (2*(H:ℝ))

private theorem netBits_rate :
    Tendsto (fun H : ℕ => netBits H / Real.sqrt H) atTop (𝓝 countExponent) := by
  have hinv : Tendsto (fun n : ℕ => (1:ℝ) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have lim := stateCountAt_limit.sub (hinv.add logb_over_sqrt)
  simp only [zero_add, sub_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with H hH
  have hpos : (H:ℝ) ≠ 0 := by positivity
  simp only [netBits, Real.logb_mul (by norm_num : (2:ℝ) ≠ 0) hpos, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),
    sub_div, add_div]

private theorem log_cost (H m : ℕ) (hH : 0 < H) :
    Real.logb 2 ((2*H*2^m : ℕ) : ℝ) = Real.logb 2 (2*(H:ℝ)) + m := by
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat,
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private theorem budget_iff (H m : ℕ) (hH : 0 < H) :
    2*H*2^m < stateCountAt H ↔ (m:ℝ) < netBits H := by
  rw [netBits, lt_sub_iff_add_lt, add_comm, ← log_cost H m hH]
  have h₁ : (0:ℝ) < ((2*H*2^m:ℕ):ℝ) := by positivity
  have h₂ : (0:ℝ) < (stateCountAt H:ℝ) := by exact_mod_cast cutoffCount_pos _
  constructor
  · intro h
    exact Real.logb_lt_logb (by norm_num) h₁ (by exact_mod_cast h)
  · intro h
    by_contra! h'
    exact h.not_ge (Real.logb_le_logb_of_le (by norm_num) h₂ (by exact_mod_cast h'))

theorem exists_budget (m : ℕ) :
    ∃ H : ℕ, 0 < H ∧ 2*H*2^m < stateCountAt H := by
  have lim := netBits_rate.pos_mul_atTop countExponent_pos
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨H,hH,h⟩ := ((eventually_gt_atTop (0:ℕ)).and (lim.eventually_gt_atTop (m:ℝ))).exists
  have hs : Real.sqrt (H:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hH)).ne'
  exact ⟨H,hH,(budget_iff H m hH).2 (by simpa only [div_mul_cancel₀ _ hs, Function.comp_apply] using h)⟩

/-- Least positive energy cutoff allowing a fresh `m`-bit wire to cross. -/
noncomputable def leastEnergy (m : ℕ) : ℕ := Nat.find (exists_budget m)

/-- The selected cutoff admits the integral crossing at every incoming energy. -/
theorem leastEnergy_spec (m : ℕ) :
    0 < leastEnergy m ∧ 2 * leastEnergy m * 2^m < stateCountAt (leastEnergy m) :=
  Nat.find_spec (exists_budget m)

private theorem count_mono : Monotone stateCountAt := by
  intro i j hij
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.range_mono
    omega
  · intros
    positivity

/-- The least budget diverges with the number of bits in the wire. -/
theorem leastEnergy_atTop : Tendsto leastEnergy atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (stateCountAt b)] with m hm
  by_contra! h
  obtain ⟨hp, hc⟩ := leastEnergy_spec m
  have h1 := count_mono h.le
  have h2 := Nat.lt_two_pow_self (n := m)
  have h3 : 2^m ≤ 2 * leastEnergy m * 2^m := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Adjacent budgets sandwich the wire bits between two copies of the same
state-count asymptotic. Equivalently `H ∼ (m / c)^2`. -/
theorem leastEnergy_sqrt_rate :
    Tendsto (fun m : ℕ => Real.sqrt (leastEnergy m) / m) atTop (𝓝 countExponent⁻¹) := by
  have predTop := (tendsto_sub_atTop_nat 1).comp leastEnergy_atTop
  have hre : Tendsto (fun m : ℕ => (1:ℝ) / (leastEnergy m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_iff (R := ℝ)).mpr leastEnergy_atTop)
  have hratio : Tendsto (fun m : ℕ =>
      Real.sqrt ((leastEnergy m - 1 : ℕ):ℝ) / Real.sqrt (leastEnergy m)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub hre
    simp only [sub_zero] at h
    have hs := h.sqrt
    rw [Real.sqrt_one] at hs
    apply hs.congr fun n => ?_
    have hn := (leastEnergy_spec n).1
    rw [← Real.sqrt_div (Nat.cast_nonneg _), Nat.cast_sub hn, Nat.cast_one]
    congr 1
    have hn' : (leastEnergy n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hu := netBits_rate.comp leastEnergy_atTop
  have hl := (netBits_rate.comp predTop).mul hratio
  rw [mul_one] at hl
  have sandwich : Tendsto (fun m : ℕ => m / Real.sqrt (leastEnergy m)) atTop (𝓝 countExponent) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    · filter_upwards [leastEnergy_atTop.eventually_ge_atTop 2] with m hm
      have hn : 0 < leastEnergy m - 1 := by omega
      have no := Nat.find_min (exists_budget m) (show leastEnergy m - 1 < leastEnergy m by omega)
      have hle : netBits (leastEnergy m - 1) ≤ m :=
        le_of_not_gt (fun h => no ⟨hn, (budget_iff _ _ hn).2 h⟩)
      simp only [Function.comp_apply]
      have hden := (Real.sqrt_pos.mpr (show (0:ℝ) < ((leastEnergy m - 1:ℕ):ℝ) by exact_mod_cast hn)).ne'
      rw [div_mul_div_cancel₀ hden]
      exact div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)
    · filter_upwards with m
      obtain ⟨hp,hc⟩ := leastEnergy_spec m
      exact div_le_div_of_nonneg_right ((budget_iff _ _ hp).1 hc).le (Real.sqrt_nonneg _)
  simpa only [inv_div] using sandwich.inv₀ countExponent_pos.ne'

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionRate
section
/-!
# The width of the fused cut

The ceiling in the number of base-`2^m` ports accounts for the entire cut,
including the sequence of mode labels and the occupation state at energy
`D H`. The proof bounds the mode overhead while allowing the number of
directions to grow with the wire width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter
open scoped Topology

/-- Number of base-`2^m` ports used for the padded cut index on PDF page 12. -/
noncomputable def bridgePorts (m d : ℕ) : ℕ :=
  ⌈((d : ℝ) * Real.logb 2 (2 * (leastEnergy m : ℝ)) +
    Real.logb 2 (stateCountAt (d * leastEnergy m))) / m⌉₊

private theorem mode_overhead :
    Tendsto (fun m : ℕ => Real.logb 2 (2 * (leastEnergy m:ℝ)) / Real.sqrt m) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => (leastEnergy m:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_iff (R := ℝ)).mpr leastEnergy_atTop
  have hp := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp ht
  have hpl := hp.div_const (Real.log 2)
  rw [zero_div] at hpl
  have hroot (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (Real.sqrt x) = x^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
    norm_num
  have hu : Tendsto (fun m : ℕ => 1 / Real.sqrt (Real.sqrt (leastEnergy m))) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp ht))
  have hv := leastEnergy_sqrt_rate.sqrt
  have hz := (hu.add hpl).mul hv
  simp only [zero_add, zero_mul] at hz
  apply hz.congr fun m => ?_
  have hH : (0:ℝ) < leastEnergy m := by exact_mod_cast (leastEnergy_spec m).1
  have hhs : Real.sqrt (Real.sqrt (leastEnergy m:ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hH)).ne'
  simp only [Function.comp_apply, Real.sqrt_div (Real.sqrt_nonneg _),
    Real.logb, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hH.ne']
  rw [← hroot _ hH.le]
  field_simp

/-- The encoded cut has asymptotically one square root of the direction
count in ports. This also allows any diverging number of directions
eventually bounded by the bit width. -/
theorem bridgePorts_limit {D : ℕ → ℕ} (hD : Tendsto D atTop atTop)
    (hsub : ∀ᶠ m : ℕ in atTop, D m ≤ m) :
    Tendsto (fun m : ℕ => (bridgePorts m (D m) : ℝ) / Real.sqrt (D m)) atTop (𝓝 1) := by
  have hprod := hD.atTop_mul_atTop leastEnergy_atTop
  have hcount := (stateCountAt_limit.comp hprod).mul leastEnergy_sqrt_rate
  rw [mul_inv_cancel₀ countExponent_pos.ne'] at hcount
  have hstate : Tendsto (fun m : ℕ =>
      Real.logb 2 (stateCountAt (D m * leastEnergy m)) / m / Real.sqrt (D m)) atTop (𝓝 1) := by
    apply hcount.congr'
    filter_upwards [hD.eventually_gt_atTop 0] with m hd
    have hH : (0:ℝ) < leastEnergy m := by exact_mod_cast (leastEnergy_spec m).1
    have hs := (Real.sqrt_pos.mpr hH).ne'
    simp only [Function.comp_apply, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    field_simp
  have hmode : Tendsto (fun m : ℕ =>
      D m * Real.logb 2 (2 * (leastEnergy m:ℝ)) / m / Real.sqrt (D m)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ mode_overhead
    · filter_upwards with m
      have h1 : 1 ≤ 2 * (leastEnergy m : ℝ) := by exact_mod_cast
        (show 1 ≤ 2 * leastEnergy m by have := (leastEnergy_spec m).1; omega)
      positivity [Real.logb_nonneg (by norm_num : (1:ℝ) < 2) h1]
    · filter_upwards [hsub, hD.eventually_gt_atTop 0] with m hm hd
      have hd' : 0 < (D m : ℝ) := by exact_mod_cast hd
      have hm' : 0 < (m:ℝ) := by exact_mod_cast (hd.trans_le hm)
      have hle := Real.sqrt_le_sqrt (show (D m:ℝ) ≤ m by exact_mod_cast hm)
      have h1 : 1 ≤ 2 * (leastEnergy m : ℝ) := by exact_mod_cast
        (show 1 ≤ 2 * leastEnergy m by have := (leastEnergy_spec m).1; omega)
      have hl := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) h1
      have hs := Real.sqrt_pos.mpr hd'
      have hmpos := Real.sqrt_pos.mpr hm'
      rw [div_le_div_iff₀ hs hmpos, div_mul_eq_mul_div, div_le_iff₀ hm']
      have h := mul_le_mul_of_nonneg_right hle (mul_nonneg (mul_nonneg hs.le hmpos.le) hl)
      nlinarith only [h,
        Real.sq_sqrt hd'.le, Real.sq_sqrt hm'.le,
        congrArg (fun x => x * Real.logb 2 (2*(leastEnergy m:ℝ)) * Real.sqrt m)
          (Real.sq_sqrt hd'.le),
        congrArg (fun x => x * Real.logb 2 (2*(leastEnergy m:ℝ)) * Real.sqrt (D m))
          (Real.sq_sqrt hm'.le)]
  let raw (m : ℕ) := (D m * Real.logb 2 (2 * (leastEnergy m:ℝ)) +
    Real.logb 2 (stateCountAt (D m * leastEnergy m))) / m
  have hraw : Tendsto (fun m => raw m / Real.sqrt (D m)) atTop (𝓝 1) := by
    simpa only [raw, add_div, zero_add] using hmode.add hstate
  have hinv : Tendsto (fun m : ℕ => 1 / Real.sqrt (D m)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_iff (R := ℝ)).mpr hD))
  have hupper := hraw.add hinv
  rw [add_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hraw hupper
  · filter_upwards with m
    exact div_le_div_of_nonneg_right (Nat.le_ceil (raw m)) (Real.sqrt_nonneg _)
  · filter_upwards [hraw.eventually_const_lt (by norm_num : (0:ℝ) < 1)] with m hm
    change _ ≤ raw m / _ + 1 / _
    rw [← add_div]
    have hp : 0 ≤ raw m := by
      by_contra! h
      exact hm.not_ge (div_nonpos_of_nonpos_of_nonneg h.le (Real.sqrt_nonneg _))
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hp).le (Real.sqrt_nonneg _)

/-- The fused cut at `D = ⌊c₀ √m⌋` meets the numerical hypothesis used to
move a junction in §4.4. -/
theorem bridgePorts_eventual {c₀ : ℝ} (hc : 0 < c₀) :
    ∀ᶠ m : ℕ in atTop, (bridgePorts m (directions c₀ m):ℝ) ≤
      21/20 * Real.sqrt (directions c₀ m) := by
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (directions c₀) atTop atTop := tendsto_nat_floor_atTop.comp (hs.const_mul_atTop hc)
  have hm : ∀ᶠ m : ℕ in atTop, directions c₀ m ≤ m := by
    filter_upwards [hs.eventually_ge_atTop c₀] with m h
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      (directions c₀ m:ℝ) ≤ c₀ * Real.sqrt m := Nat.floor_le (mul_nonneg hc.le (Real.sqrt_nonneg _))
      _ ≤ _ := by simpa only [Function.comp_apply, Real.mul_self_sqrt (Nat.cast_nonneg m)] using
        mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (m:ℝ))
  filter_upwards [(bridgePorts_limit hd hm).eventually_lt_const (by norm_num : (1:ℝ) < 21/20),
    hd.eventually_gt_atTop 0] with m h hpos
  exact ((div_lt_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hpos))).mp h).le

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingInputFit
section
/-!
# Fitting signed crossing programs into the universal clocked input

The query interpreter accepts a literal program prefix, fixed padding and payload at
every length above its resource estimate. A polynomial bound in the alphabet
cardinality `q=2^m` therefore permits one positive constant `c₁` in `m=⌊c₁ log₂ n⌋`,
uniformly over the choice of side and its coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter

/-- The bit width grows without bound along the selected input lengths. -/
theorem tendsto_width {c : ℝ} (hc : 0 < c) : Tendsto (width c) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp (((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop hc)

/-- The full table of initial wire labels can be stored using only polynomially
many entries in the fresh wire alphabet. Final occupation states use the rank circuit
instead, since their energy is the much larger `D H`. -/
theorem eventually_initial_table_le :
    ∀ᶠ m : ℕ in atTop, stateCountAt (leastEnergy m) ≤ (2^m)^2 ∧ 2 * leastEnergy m ≤ 2^m := by
  have hlim := (stateCountAt_limit.comp leastEnergy_atTop).mul leastEnergy_sqrt_rate
  rw [mul_inv_cancel₀ countExponent_pos.ne'] at hlim
  filter_upwards [hlim.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
    eventually_gt_atTop (0 : ℕ)] with m h hm
  have hs : Real.sqrt (leastEnergy m) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast (leastEnergy_spec m).1)).ne'
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have he : Real.logb 2 (stateCountAt (leastEnergy m)) / m < 2 := by
    simpa only [Function.comp_apply, div_mul_div_cancel₀ hs] using h
  have hq : (0 : ℝ) < stateCountAt (leastEnergy m) := by exact_mod_cast VPVNP.Crossing.cutoffCount_pos _
  have hl := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hq).mp
    ((div_lt_iff₀ hm').mp he).le
  have hb : stateCountAt (leastEnergy m) ≤ (2^m)^2 := by
    rw [mul_comm (2 : ℝ), ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Real.rpow_natCast,
      pow_mul] at hl
    exact_mod_cast hl
  refine ⟨hb, ?_⟩
  have hc := (leastEnergy_spec m).2.trans_le hb
  rw [pow_two] at hc
  exact le_of_lt (Nat.lt_of_mul_lt_mul_right hc)

/-- An eventual exponential bound on input bits as a function of the width can be
paid at the single source length `n`, with a constant fixed before `n`. -/
theorem fits_source_length {bits : ℕ → ℕ} {a : ℕ}
    (hbits : ∀ᶠ m : ℕ in atTop, bits m ≤ 2^(a*m)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, bits (width c n) ≤ n := by
  let c : ℝ := 1 / (a+1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by dsimp [c]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) a]
  refine ⟨c, hc, hc1, ?_⟩
  filter_upwards [(tendsto_width hc).eventually hbits, eventually_ge_atTop (1 : ℕ)] with n h hn
  apply h.trans
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let x := Real.logb 2 n
  have hx : 0 ≤ x := Real.logb_nonneg (by norm_num) hn'
  have hm : (width c n : ℝ) ≤ c*x := Nat.floor_le (mul_nonneg hc.le hx)
  have ha : (a : ℝ) * c ≤ 1 := by
    dsimp [c]
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hcap : (a : ℝ) * width c n ≤ x := by
    calc
      _ ≤ a * (c*x) := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg a)
      _ ≤ 1*x := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ha hx
      _ = _ := one_mul _
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hcap
  change (2 : ℝ)^((a : ℝ) * width c n) ≤ 2^(Real.logb 2 n) at hpow
  rw [Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le hn'),
    ← Nat.cast_mul, Real.rpow_natCast] at hpow
  exact_mod_cast hpow

/-- A polynomial bound on the prefix and free bits in `q` gives the uniform choice of
`c₁` required on PDF page 12. This applies to any uniform upper bound for the side programs. -/
theorem fits_source_length_of_polynomial {f bits : ℕ → ℕ}
    (hf : VPVNP.PolynomiallyBounded f) (hbits : ∀ᶠ m : ℕ in atTop, bits m ≤ f (2^m)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, bits (width c n) ≤ n := by
  obtain ⟨A,d,N,h⟩ := hf
  apply fits_source_length (a := d+1)
  filter_upwards [hbits, eventually_ge_atTop (max A N)] with m hm hmax
  have hpower : m ≤ 2^m := (Nat.lt_two_pow_self).le
  have hA : A ≤ 2^m := ((le_max_left ..).trans hmax).trans hpower
  have hN : N ≤ 2^m := ((le_max_right ..).trans hmax).trans hpower
  calc
    _ ≤ A * (2^m)^d := hm.trans (h _ hN)
    _ ≤ 2^m * (2^m)^d := Nat.mul_le_mul_right _ hA
    _ = _ := by rw [← pow_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm d m, pow_add, Nat.mul_comm]

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingBalancedLayouts
section
/-!
# The finite collection of layouts for the border identity

An index specifies an orientation of the antipodal pairs and a balanced
group cut. The geometry is chosen once for each index and is independent
of the table entries at the approximating points.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p : ℕ}

/-- Group cuts for which both sides contain between one third and two thirds of the groups. -/
def balancedCuts (D p : ℕ) : Finset (Finset (Fin D ⊕ Fin p)) :=
  Finset.univ.filter fun I ↦ D + p ≤ 3 * I.card ∧ 3 * I.card ≤ 2 * (D + p)

/-- Number of layouts after choosing the crossing orientations and balanced cut. -/
abbrev LayoutIndex (D p : ℕ) := (Fin D → Bool) × ↥(balancedCuts D p)

/-- There are at most `2^(D+ℓ)` networks in the sum, where `ℓ=D+p`. -/
theorem card_layoutIndex_le (D p : ℕ) : Fintype.card (LayoutIndex D p) ≤ 2 ^ (D + (D + p)) := by
  have h : (balancedCuts D p).card ≤ 2 ^ (D + p) := by
    simpa [Fintype.card_sum] using (balancedCuts D p).card_le_univ
  simp only [LayoutIndex, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_coe, pow_add 2 D (D + p)]
  exact Nat.mul_le_mul_left _ h

/-- When there are at least two groups a cut of half their number is balanced. -/
theorem card_layoutIndex_pos (h : 2 ≤ D + p) : 0 < Fintype.card (LayoutIndex D p) := by
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin D ⊕ Fin p))) (n := (D + p)/2)
    (by simp [Fintype.card_sum]; omega)
  have hs : S ∈ balancedCuts D p := by simp [balancedCuts, hS]; omega
  exact Fintype.card_pos_iff.mpr ⟨(fun _ ↦ false, ⟨S, hs⟩)⟩

/-- Geometry data for each network of a fixed fused crossing. -/
structure BalancedPlacements (D p : ℕ) where
  /-- Which of the two cut factors is displaced. -/
  moved : LayoutIndex D p → Bool
  /-- Junction positions in the same Euclidean coordinate system as the external ports. -/
  point : LayoutIndex D p → EuclideanSpace ℝ (Fin D)
  in_ball : ∀ i, ‖point i‖ ≤ 1

/-- Assemble the previously chosen network at an index. -/
noncomputable def BalancedPlacements.net (g : BalancedPlacements D p) (m R : ℕ)
    (i : LayoutIndex D p) : Network D (Fin D × Bool) (fun _ ↦ m) :=
  junctionNetwork m R i.1 i.2.val (g.moved i) (g.point i) (g.in_ball i)

/-- Geometry exists simultaneously for all terms, using the same width bound. -/
theorem exists_balancedPlacements {m R : ℕ} (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D) (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (R : ℝ) ≤ (2 : ℝ) ^ (1/50 * m * Real.sqrt D)) :
    ∃ g : BalancedPlacements D p, ∀ i, (g.net m R i).cost ≤ 2 * D * m - m/500 := by
  have h (i : LayoutIndex D p) := exists_junctionNetwork_saving i.1 i.2.val hD hp
    (Finset.mem_filter.mp i.2.property).2.1 (Finset.mem_filter.mp i.2.property).2.2 hlarge hrank
  choose moved z hz hc using h
  exact ⟨⟨moved, z, hz⟩, hc⟩

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverHeckeCoverArea
section
/-!
# Exact covering degree by normalized Haar area

Counting the tiles in a fundamental domain gives the relative index.
Translating such a domain gives a domain for the conjugated subgroup,
with exactly the same Haar volume. The central quotient preserves the
index because every positive-level lattice injects into the projective group.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Hecke MeasureTheory Set Finset
open scoped ENNReal Pointwise

private theorem index_eq_card_cosets {G : Type*} [Group G] (S : Subgroup G)
    [Fintype (Cosets S)] : S.index = Fintype.card (Cosets S) :=
  (Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm).trans
    Nat.card_eq_fintype_card

private theorem area_expanded {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (Γ : Subgroup G) (S : Subgroup Γ) [Fintype (Cosets S)] (μ : Measure G)
    [μ.IsMulLeftInvariant] {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D) (hμ : μ D = 1) :
    μ (expandedTile Γ S D) = S.index := by
  rw [expandedTile, measure_iUnion (disjoint_expandedTile Γ S hd)
    (fun i : Cosets S => hD.const_smul (i.out : G)), tsum_fintype]
  simp [measure_smul, hμ, index_eq_card_cosets]

private theorem equal_index_by_area {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (Γ : Subgroup G) [Countable Γ] (S T : Subgroup Γ) [Fintype (Cosets S)] [Fintype (Cosets T)]
    (z : G) (e : S ≃* T) (he : ∀ b : S, (((e b : T) : Γ) : G) = z * ((b : Γ) : G) * z⁻¹)
    (μ : Measure G) [μ.IsMulLeftInvariant] {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (hμ : μ D = 1) : S.index = T.index := by
  let E := expandedTile Γ S D
  have hzt : IsFundamentalDomain T (z • E) μ := by
    apply IsFundamentalDomain.mk' ((measurableSet_expandedTile Γ S hD).const_smul z).nullMeasurableSet
    intro x
    obtain ⟨b,hb,hu⟩ := exact_expandedTile Γ S hd (z⁻¹*x)
    have heq (a : S) : e a • x ∈ z • E ↔ ((a : Γ) : G) * (z⁻¹*x) ∈ E := by
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      change z⁻¹ * ((((e a : T) : Γ) : G)*x) ∈ E ↔ _
      rw [he]; simp [mul_assoc]
    refine ⟨e b,(heq b).mpr hb,?_⟩
    intro t ht
    obtain ⟨t,rfl⟩ := e.surjective t
    exact congrArg e (hu t ((heq t).mp ht))
  have h := hzt.measure_eq (fundamental_expandedTile Γ T hD hd μ)
  rw [measure_smul,area_expanded Γ S μ hD hd hμ,area_expanded Γ T μ hD hd hμ] at h
  exact_mod_cast h

/-- The degree of the moved lattice is the exact tile-count ratio, hence equals
`(7³)^(2a)` at every stable depth. -/
theorem movedLattice_index_eq {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    (movedLattice g (d+2+2*a)).relIndex (lattice (d+2)) = (7^3)^(2*a) := by
  let l := d+2
  let Γ := lattice l
  let A := lattice (l+2*a)
  let B := movedLattice g (l+2*a)
  have ha : A ≤ Γ := by
    rintro _ ⟨v,rfl⟩
    have hn : gamma (l+2*a) ≤ gamma l := by
      have h (k : ℕ) : gamma (l+k) ≤ gamma l := by
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact (gamma_next _).trans ih
      exact h _
    exact ⟨⟨v.val, hn v.property⟩, rfl⟩
  have hb : B ≤ Γ := (movedLattice_bounds hg l).2
  let S := A.subgroupOf Γ
  let T := B.subgroupOf Γ
  have hfin (L : Subgroup Γ) (hL : L.index ≠ 0) : Fintype (Cosets L) := by
    have : Finite (Γ ⧸ L) := Nat.finite_of_card_ne_zero hL
    exact Fintype.ofFinite (Γ ⧸ L) |>.ofEquiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel L).symm
  let : Fintype (Cosets S) := hfin S (by change A.relIndex Γ ≠ 0; rw [lattice_index]; positivity)
  let : Fintype (Cosets T) := hfin T (movedLattice_index_bounds hg d).1.ne'
  let e : S ≃* T := ((Subgroup.subgroupOfEquivOfLe ha).trans ((MulAut.conj g).subgroupMap A)).trans
    (Subgroup.subgroupOfEquivOfLe hb).symm
  obtain ⟨μ,D,hμ,hD,hd,hm,_⟩ := exists_normalized_frameHaar l
  have he := equal_index_by_area Γ S T g e (fun _ => rfl) μ hD hd hm
  exact he.symm.trans (lattice_index d (2*a))

/-- Passing to the projective frame group keeps the exact degree of the covering. -/
theorem projective_index_eq {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    ((movedLattice g (d+2+2*a)).map project).relIndex ((lattice (d+2)).map project) =
      (7^3)^(2*a) := by
  let B := lattice (d+2)
  let A := movedLattice g (d+2+2*a)
  have hAB : A ≤ B := (movedLattice_bounds hg (d+2)).2
  have he : (A.map project).subgroupOf (B.map project) =
      (A.subgroupOf B).map (project.subgroupMap B) := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      exact ⟨⟨y,hAB hy⟩,hy,Subtype.ext h⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.val,hy,rfl⟩
  have hi : Function.Injective (project.subgroupMap B) := by
    rintro ⟨_,u,rfl⟩ ⟨_,v,rfl⟩ e
    apply Subtype.ext
    exact congrArg (gammaSL (d+2)) ((gammaPSL_injective (d+1)) (congrArg Subtype.val e))
  change ((A.map project).subgroupOf (B.map project)).index = _
  rw [he]
  exact (Subgroup.index_map_of_bijective ⟨hi,project.subgroupMap_surjective B⟩ _).trans
    (movedLattice_index_eq hg d)

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverProductSamplesDeck
section
/-!
# Rational pack samples with uniform permutation and post-translation of deck labels

A pack chooses its speed permutation, one motion word per surface factor, and one deck
translation per factor. The pre-translation deck address can depend on the permutation and
on every word. Uniform post-translation still makes the resulting address uniform
conditionally on these choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Finset Set MeasureTheory BorderVNP.Cover
open scoped Classical

variable {G I : Type*} [Group G] (Γ : Subgroup G) (z : G)
    [Fintype (Cosets (intersection Γ z))] [Fintype I]

/-- A finite sample for the whole pack, with the speed permutation and all deck translations. -/
abbrev PackSample (I : Type*) (d n : ℕ) := Equiv.Perm I × ProductSample Γ z I n × (I → Deck d)

/-- Exact weight of one pack sample. Deck labels are independent and uniform on the product. -/
noncomputable def packWeight {d n : ℕ} (s : PackSample Γ z I d n) : ℚ :=
  ((Fintype.card (Equiv.Perm I) : ℚ) * Fintype.card (I → Deck d))⁻¹ * productWeight Γ z n s.2.1

/-- Every sample has strictly positive rational weight. -/
theorem packWeight_pos {d n : ℕ} (s : PackSample Γ z I d n) : 0 < packWeight Γ z s := by
  unfold packWeight
  exact mul_pos (by positivity) (productWeight_pos Γ z n _)

/-- The pack probabilities, including the permutation and deck choices, sum to one in ℚ. -/
theorem sum_packWeight (d n : ℕ) : ∑ s : PackSample Γ z I d n, packWeight Γ z s = 1 := by
  have hd : (Fintype.card (I → Deck d) : ℚ) ≠ 0 := by positivity
  have hp : (Fintype.card (Equiv.Perm I) : ℚ) ≠ 0 := by positivity
  simp only [packWeight, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, ← Finset.mul_sum, sum_productWeight, mul_one]
  field_simp

/-- A left post-translation, coordinate by coordinate, of any pre-existing deck address. -/
def shiftedAddress {d : ℕ} (h a : I → Deck d) : I → Deck d := h * a

/-- Conditional on all frame motions, summing over deck labels erases dependence on the old
address. It is the finite right-multiplication permutation of the product deck group. -/
theorem sum_shiftedAddress {d : ℕ} {R : Type*} [AddCommMonoid R] (a : I → Deck d)
    (test : (I → Deck d) → R) : ∑ h, test (shiftedAddress h a) = ∑ h, test h :=
  Equiv.sum_comp (Equiv.mulRight a) test

variable [MeasurableSpace (Cosets Γ)]

/-- The exact event mean of the actual finite pack samples. The expected value is the uniform
average of the true frame event probabilities over permutations and destination addresses.
The address before translation may depend arbitrarily on the selected words. -/
theorem pack_event_mean {d n : ℕ} (x : Equiv.Perm I → I → G)
    (a : Equiv.Perm I → ProductSample Γ z I n → I → Deck d)
    (B : Equiv.Perm I → (I → Deck d) → Set (I → Cosets Γ)) (hB : ∀ π h, MeasurableSet (B π h)) :
    (∑ s : PackSample Γ z I d n, (packWeight Γ z s : ℝ) *
      (B s.1 (shiftedAddress s.2.2 (a s.1 s.2.1))).indicator 1 (productPoint Γ z n (x s.1) s.2.1)) =
    ((Fintype.card (Equiv.Perm I) : ℝ) * Fintype.card (I → Deck d))⁻¹ *
      ∑ π, ∑ h, (productLaw Γ z n (x π)).toMeasure.real (B π h) := by
  simp only [packWeight, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Fintype.sum_prod_type,
    mul_assoc, ← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  have hr (w : ProductSample Γ z I n) :
      (∑ h, (B π (shiftedAddress h (a π w))).indicator (1 : (I → Cosets Γ) → ℝ)
        (productPoint Γ z n (x π) w)) =
      ∑ h, (B π h).indicator 1 (productPoint Γ z n (x π) w) :=
    sum_shiftedAddress (a π w) (fun h => (B π h).indicator 1 (productPoint Γ z n (x π) w))
  simp_rw [hr]
  simp_rw [productLaw_real Γ z n (x π) _ (hB π _)]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- For an individual destination address the expected indicator count is the corresponding
frame bin probability, averaged over permutations and divided by the number of product tiles. -/
theorem pack_single_address_mean {d n : ℕ} (x : Equiv.Perm I → I → G)
    (a : Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (h₀ : I → Deck d)
    (B : Equiv.Perm I → Set (I → Cosets Γ)) (hB : ∀ π, MeasurableSet (B π)) :
    (∑ s : PackSample Γ z I d n, (packWeight Γ z s : ℝ) *
      (if shiftedAddress s.2.2 (a s.1 s.2.1) = h₀ then
        (B s.1).indicator 1 (productPoint Γ z n (x s.1) s.2.1) else 0)) =
    ((Fintype.card (Equiv.Perm I) : ℝ) * Fintype.card (I → Deck d))⁻¹ *
      ∑ π, (productLaw Γ z n (x π)).toMeasure.real (B π) := by
  let E (π : Equiv.Perm I) (h : I → Deck d) := if h = h₀ then B π else ∅
  have he π h : MeasurableSet (E π h) := by by_cases hh : h = h₀ <;> simp [E,hh,hB]
  have hb π h y : (E π h).indicator (1 : (I → Cosets Γ) → ℝ) y =
      if h = h₀ then (B π).indicator 1 y else 0 := by by_cases hh : h = h₀ <;> simp [E,hh]
  have hsum π : (∑ h, (productLaw Γ z n (x π)).toMeasure.real (E π h)) =
      (productLaw Γ z n (x π)).toMeasure.real (B π) := by
    rw [Finset.sum_eq_single h₀]
    · simp [E]
    · intro h _ hn; simp [E,hn]
    · simp
  simpa only [hb, hsum] using pack_event_mean Γ z x a E he

end Hecke

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverProductSamplesCount
section
/-!
# Counts of the actual wires in one moved pack

All wires in a given pack use one common permutation, one tuple of motion words and one
tuple of deck post-translations. Linearity of expectation identifies the exact rational
mean of these integer counts with a sum of frame bin probabilities, without requiring
independence between wires of the pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Set Finset BorderVNP.Cover
open scoped Classical

variable {G I W : Type*} [Group G] (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    [Fintype I] [MeasurableSpace (Cosets Γ)] {d n : ℕ}

/-- Count wires of a pack arriving in the given tile and the indicated frame event. -/
noncomputable def packBinCount (wire : Finset W) (x : W → Equiv.Perm I → I → G)
    (a : W → Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (tile : I → Deck d)
    (B : W → Equiv.Perm I → Set (I → Cosets Γ)) (s : PackSample Γ z I d n) : ℕ :=
  (wire.filter fun e => shiftedAddress s.2.2 (a e s.1 s.2.1) = tile ∧
    productPoint Γ z n (x e s.1) s.2.1 ∈ B e s.1).card

omit [Fintype (Cosets (intersection Γ z))] [MeasurableSpace (Cosets Γ)] in
/-- The actual count of distinct wire records (also when their positions coincide) is
bounded by the total number of wire records in the pack. -/
theorem packBinCount_le (wire : Finset W) (x : W → Equiv.Perm I → I → G)
    (a : W → Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (tile : I → Deck d)
    (B : W → Equiv.Perm I → Set (I → Cosets Γ)) (s : PackSample Γ z I d n) :
    packBinCount Γ z wire x a tile B s ≤ wire.card := Finset.card_filter_le ..

/-- Exact expectation of an integer count in a shared pack motion, expressed as the
permutation-averaged sum of individual frame event probabilities divided by the tile count. -/
theorem packBinCount_mean (wire : Finset W) (x : W → Equiv.Perm I → I → G)
    (a : W → Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (tile : I → Deck d)
    (B : W → Equiv.Perm I → Set (I → Cosets Γ)) (hB : ∀ e π, MeasurableSet (B e π)) :
    (↑(∑ s : PackSample Γ z I d n, packWeight Γ z s * (packBinCount Γ z wire x a tile B s : ℚ)) : ℝ) =
      ((Fintype.card (Equiv.Perm I) : ℝ) * Fintype.card (I → Deck d))⁻¹ *
        ∑ e ∈ wire, ∑ π, (productLaw Γ z n (x e π)).toMeasure.real (B e π) := by
  push_cast
  simp only [packBinCount, Finset.natCast_card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have h := pack_single_address_mean Γ z (x e) (a e) tile (B e) (hB e)
  convert h using 1
  · apply Finset.sum_congr rfl
    intro s _
    by_cases ha : shiftedAddress s.2.2 (a e s.1 s.2.1) = tile <;>
      by_cases he : productPoint Γ z n (x e s.1) s.2.1 ∈ B e s.1 <;> simp [ha,he]
  · simp only [Finset.mul_sum]

omit [MeasurableSpace (Cosets Γ)] in
/-- Sampling independently across packs with these rational weights instantiates the
variance bound on the actual natural-valued bin tables. Within each pack one sample is
used for every wire. -/
theorem exists_concentrated_packSamples {P J : Type*} [Fintype P] [Nonempty P] [Fintype J]
    (counts : P → PackSample Γ z I d n → J → ℕ) {tiles radius : ℝ}
    (ht : 0 ≤ tiles) (hr : 0 ≤ radius)
    (hbound : ∀ i s, tiles * Epoch.binEnergy (fun b => (counts i s b : ℝ)) ≤ radius^2) :
    ∃ ω : P → PackSample Γ z I d n, Real.sqrt tiles *
      Real.sqrt (Epoch.binEnergy (fun b => (∑ i, (counts i (ω i) b : ℝ)) / Fintype.card P -
        (∑ i, ∑ s, (packWeight Γ z s : ℝ) * counts i s b) / Fintype.card P)) ≤
      radius / Real.sqrt (Fintype.card P) := by
  apply Epoch.exists_concentrated_motions (fun _ s => (packWeight Γ z s : ℝ))
    (fun _ s => Rat.cast_nonneg.mpr (packWeight_pos Γ z s).le) _
    (fun i s b => (counts i s b : ℝ)) ht hr hbound
  intro _
  exact_mod_cast sum_packWeight (I := I) Γ z d n

end Hecke

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCoverScale
section
/-!
# Choosing the initial product cover in §7.1

The depth used in a placed pack is one below the congruence level. From
congruence level two onwards, the volume of the product host grows by a fixed
integer factor at each step. Choosing the largest level below the target
volume leaves arbitrarily many levels after all epochs, uniformly in team size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CoverScale

open Cover Filter TeamScales
open scoped Classical

variable (I : Type*) [Fintype I]

/-- Ratio of consecutive product-cover volumes in the stable range. -/
def factor : ℕ := (7 ^ 3) ^ Fintype.card I

/-- Product tile count at the depth used by a placed pack. -/
noncomputable def sites (depth : ℕ) : ℕ := Fintype.card (I → Deck (depth + 1))

/-- Exact volume at offset `k` from the first stable depth. -/
theorem sites_stable (k : ℕ) : sites I (k + 1) = factor I ^ k * sites I 1 := by
  simp only [sites, Fintype.card_fun, ← Nat.card_eq_fintype_card (α := Deck _), deck_card]
  rw [tileCount_eq k, mul_pow, factor, ← pow_mul (7 ^ 3) k,
    ← pow_mul (7 ^ 3) (Fintype.card I), Nat.mul_comm k (Fintype.card I)]

/-- Every additional stable level contributes exactly one growth factor. -/
theorem sites_add {h : ℕ} (hh : 1 ≤ h) (loss : ℕ) :
    sites I (h + loss) = factor I ^ loss * sites I h := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hh
  calc
    _ = factor I ^ (k + loss) * sites I 1 := by
      rw [show h + loss = (k + loss) + 1 by omega, sites_stable]
    _ = factor I ^ loss * (factor I ^ k * sites I 1) := by rw [pow_add]; ring
    _ = _ := by rw [← sites_stable, show k + 1 = h by omega]

/-- With a nonempty factor set, product-cover volume strictly increases. -/
theorem one_lt_factor [Nonempty I] : 1 < factor I :=
  one_lt_pow₀ (by decide : 1 < (7 ^ 3 : ℕ)) Fintype.card_pos.ne'

/-- Largest stable depth whose tile count is at most the target, provided
the target reaches the first stable level. -/
noncomputable def initialDepth (r n : ℕ) : ℕ :=
  Nat.log (factor I) ⌊(r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / sites I 1⌋₊ + 1

private theorem sites_pos (h : ℕ) : 0 < sites I h := Fintype.card_pos

/-- The rounded cover count lies between the target and the target divided
by one tower step. -/
theorem initial_sites [Nonempty I] {r n : ℕ}
    (h : (sites I 1 : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ)) :
    (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I (initialDepth I r n) ∧
    (sites I (initialDepth I r n) : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
  let x := (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / sites I 1
  have hb : 0 < (sites I 1 : ℝ) := by exact_mod_cast sites_pos I 1
  have hx : 1 ≤ x := (le_div_iff₀ hb).mpr (by simpa using h)
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  let k := Nat.log (factor I) ⌊x⌋₊
  have hlo : (factor I : ℝ) ^ k ≤ x := by
    have hz := Nat.pow_log_le_self (factor I) (by omega : ⌊x⌋₊ ≠ 0)
    exact (show (factor I : ℝ) ^ k ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hz).trans
      (Nat.floor_le (zero_le_one.trans hx))
  have hhi : x < (factor I : ℝ) ^ (k + 1) := by
    have hz := Nat.lt_pow_succ_log_self (one_lt_factor I) ⌊x⌋₊
    simpa using (Nat.floor_lt (zero_le_one.trans hx)).mp hz
  change _ < (sites I (k + 1) : ℝ) ∧ (sites I (k + 1) : ℝ) ≤ _
  rw [sites_stable, Nat.cast_mul, Nat.cast_pow]
  refine ⟨(div_lt_iff₀ (by exact_mod_cast (zero_lt_one.trans (one_lt_factor I)))).mpr ?_,
    (le_div_iff₀ hb).mp hlo⟩
  have hhi' := (div_lt_iff₀ hb).mp hhi
  simpa only [pow_succ, mul_right_comm] using hhi'

/-- For any prescribed terminal depth, all sufficiently large processor
lengths admit the same depth formula for every positive team size. The last
inequality controls the final volume after the full epoch loss. -/
theorem eventually_depths [Nonempty I] (loss m : ℕ) {τ α : ℝ} (hτ : 0 ≤ τ)
    (he : τ * Real.logb 2 ((factor I : ℝ) ^ loss) ≤ α / 10)
    (hα : α / 10 < 9 / 10) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := initialDepth I r n
      let terminal := start - loss * epochs τ n
      m + 1 ≤ terminal ∧ terminal + loss * epochs τ n = start ∧
      (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I start ∧
      (sites I start : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) ∧
      (r : ℝ) * (n : ℝ) ^ (9 / 10 - α / 10 : ℝ) / factor I < sites I terminal := by
  have hbase : 1 ≤ (factor I : ℝ) := by exact_mod_cast (one_lt_factor I).le
  have hb : 0 < (sites I 1 : ℝ) := by exact_mod_cast sites_pos I 1
  have hg := eventually_rpow_gap hα ((factor I : ℝ) ^ m * sites I 1)
  filter_upwards [hg, eventually_ge_atTop 1] with n hn hn1
  intro r hr start terminal
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn1)
  let L := loss * epochs τ n
  have hL : (factor I : ℝ) ^ L ≤ (n : ℝ) ^ (α / 10) := by
    rw [show L = loss * epochs τ n by rfl, pow_mul]
    exact epoch_growth_le (one_le_pow₀ hbase) hn1 hτ he
  have htarget : (factor I : ℝ) ^ (m + L) * sites I 1 ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
    calc
      _ = ((factor I : ℝ) ^ m * sites I 1) * (factor I : ℝ) ^ L := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ (n : ℝ) ^ (9 / 10 : ℝ) := hn
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hnpos.le _) hr1
  have hoff : m + L ≤ Nat.log (factor I) ⌊(r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / sites I 1⌋₊ := by
    apply Nat.le_log_of_pow_le (one_lt_factor I)
    apply Nat.le_floor
    simpa only [Nat.cast_pow] using (le_div_iff₀ hb).mpr htarget
  have hstart : m + L + 1 ≤ start := Nat.succ_le_succ hoff
  have ht : m + 1 ≤ terminal := by dsimp only [terminal]; change m + 1 ≤ start - L; omega
  have hsum : terminal + L = start := by dsimp only [terminal]; change start - L + L = start; omega
  have hbottom := (le_mul_of_one_le_left hb.le (one_le_pow₀ hbase (n := m + L))).trans htarget
  obtain ⟨hlo, hhi⟩ := initial_sites I hbottom
  refine ⟨ht, hsum, hlo, hhi, ?_⟩
  have heq : (sites I start : ℝ) = (factor I : ℝ) ^ L * sites I terminal := by
    rw [← hsum, sites_add I (show 1 ≤ terminal by omega), Nat.cast_mul, Nat.cast_pow]
  have hfactor : 0 < (factor I : ℝ) := zero_lt_one.trans_le hbase
  change (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I start at hlo
  rw [heq] at hlo
  apply (div_lt_iff₀ hfactor).mpr
  apply lt_of_mul_lt_mul_right (a := (n : ℝ) ^ (α / 10)) _ (Real.rpow_nonneg hnpos.le _)
  calc
    _ = (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hnpos, sub_add_cancel]
    _ < ((factor I : ℝ) ^ L * sites I terminal) * factor I := (div_lt_iff₀ hfactor).mp hlo
    _ ≤ ((n : ℝ) ^ (α / 10) * sites I terminal) * factor I := by gcongr
    _ = _ := by ring

end Packing.CoverScale

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSorting
section
/-!
# Routing the team record sort

In Lemma 7.1 the number of processors need not be a power of two. The next power of two
supplies the block addresses for the XOR sorting schedule. Each extra block belongs to one
of the initial processors. Physical send checks at these owners determine all messages and
recover the sorted array of four-word records, with the empty slots last.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSorting

open VPVNP RAMSort

/-- Power-of-two padding requires strictly fewer than twice the original number of blocks. -/
theorem padding_lt_twice {r : ℕ} (hr : 0 < r) : 2 ^ Nat.clog 2 r < 2 * r := by
  by_cases he : r = 1
  · simp [he]
  · have hpred := Nat.pow_pred_clog_lt_self 2 (show 1 < r by omega)
    rw [Nat.pred_eq_sub_one] at hpred
    have hpos := Nat.clog_pos (b := 2) (by decide) (show 1 < r by omega)
    have h : Nat.clog 2 r = (Nat.clog 2 r - 1) + 1 := by omega
    calc
      _ = 2 ^ ((Nat.clog 2 r - 1) + 1) := congrArg (2 ^ ·) h
      _ = 2 ^ (Nat.clog 2 r - 1) * 2 := Nat.pow_succ ..
      _ < 2 * r := by omega

/-- Processor that owns a block. Padding block `r+j` is handled by processor `j`. -/
def owner {r : ℕ} (hr : 0 < r) (v : Fin (2 ^ Nat.clog 2 r)) : Fin r :=
  if hv : v.val < r then ⟨v.val, hv⟩
  else ⟨v.val - r, by have := v.isLt; have := padding_lt_twice hr; omega⟩

/-- The physical blocks that a given processor must replay. -/
abbrev Owned {r : ℕ} (hr : 0 < r) (j : Fin r) :=
  {v : Fin (2 ^ Nat.clog 2 r) // owner hr v = j}

/-- At most one ordinary and one padding block reside at any processor. -/
theorem owned_card_le {r : ℕ} (hr : 0 < r) (j : Fin r) : Fintype.card (Owned hr j) ≤ 2 := by
  let extra (v : Owned hr j) : Bool := decide (r ≤ v.val.val)
  have hinj : Function.Injective extra := by
    intro a b hab
    have ha := congrArg Fin.val a.property
    have hb := congrArg Fin.val b.property
    apply Subtype.ext
    apply Fin.ext
    have hs : r ≤ a.val.val ↔ r ≤ b.val.val := by simpa only [extra, decide_eq_decide] using hab
    by_cases ha' : a.val.val < r
    · have hb' : b.val.val < r := by omega
      simpa only [owner, dite_eq_left ha', dite_eq_left hb'] using ha.trans hb.symm
    · have hb' : ¬ b.val.val < r := by omega
      simp only [owner, dite_eq_right ha', dite_eq_right hb'] at ha hb
      omega
  simpa using Fintype.card_le_of_injective extra hinj

/-- Processor-local send checks for the sort, including each extra block at its owner.
The partner and the layer number are determined by the XOR schedule. -/
def ChecksAt {r : ℕ} (hr : 0 < r) {h : ℕ} {α : Type*} [LinearOrder α]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h α)
    (x : ℕ → α) (j : Fin r) : Prop :=
  ∀ v : Owned hr j, checks v.val _ (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) α sends)
    (block h v.val.val x)

private theorem allChecks_iff {r h : ℕ} (hr : 0 < r) {α : Type*} [LinearOrder α]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h α)
    (x : ℕ → α) :
    (∀ j, ChecksAt hr sends x j) ↔
      ∀ v, checks v _ (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) α sends) (block h v.val x) :=
  ⟨fun hc v => hc (owner hr v) ⟨v, rfl⟩, fun hc _ v => hc v.val⟩

/-- For any positive team size and any input, a unique assignment of sorting link messages
passes every physical processor's checks. -/
theorem existsUnique_sends {r : ℕ} (hr : 0 < r) (h : ℕ) {α : Type*} [LinearOrder α]
    (x : ℕ → α) :
    ∃! sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h α,
      ∀ j, ChecksAt hr sends x j := by
  exact existsUnique_congr (fun s => (allChecks_iff hr s x).symm) |>.mp
    (existsUnique_physicalFields h (Nat.clog 2 r) x)

/-- The concatenated local replay outputs are exactly the ascending network's output. -/
theorem flatten_replay {r h : ℕ} (hr : 0 < r) {α : Type*} [LinearOrder α]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h α)
    (x : ℕ → α) (hc : ∀ j, ChecksAt hr sends x j) :
    (List.ofFn fun v : Fin (2 ^ Nat.clog 2 r) => List.ofFn
      (replay v _ (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) α sends) (block h v.val x))).flatten =
      List.ofFn (sort (h + Nat.clog 2 r) true (block (h + Nat.clog 2 r) 0 x)) := by
  simp_rw [replay_phases _ x ((allChecks_iff hr sends x).mp hc)]
  rw [flatten_ofFn_blocks, block_runPhases]
  rfl

/-- Testing the neighboring occupied records produced by the local replays recovers precisely
the chronological memory transcript, even for team sizes between successive powers of two. -/
theorem replayCheck_iff_transcript {r h : ℕ} (hr : 0 < r)
    {Word : Type*} [LinearOrder Word] [Zero Word]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h (TeamRecords.Slot Word))
    (x : ℕ → TeamRecords.Slot Word) (hc : ∀ j, ChecksAt hr sends x j)
    {es : List (TeamRecords.Access Word)} {rs : List (TeamRecords.Record Word)}
    (he : TeamRecords.Matches es rs) (ht : TeamRecords.Timed es)
    (hp : rs.Perm ((List.ofFn (block (h + Nat.clog 2 r) 0 x)).filterMap TeamRecords.Slot.record)) :
    TeamRecords.NeighborCheck none
      ((List.ofFn fun v : Fin (2 ^ Nat.clog 2 r) => List.ofFn (replay v _
        (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) _ sends) (block h v.val x))).flatten.filterMap
        TeamRecords.Slot.record) ↔ rs = TeamRecords.transcript (fun _ => 0) es := by
  rw [flatten_replay hr sends x hc]
  exact TeamRecords.sortedCheck_iff_transcript he ht hp

/-- A reserved bit position at a processor, indexed by its local block and its position
in the two successor fields or the send/receive pair of a cross-block layer. The sort
uses five words per padded record (one tag word and four data words). -/
abbrev BitPort {r : ℕ} (hr : 0 < r) (j : Fin r) (e w : ℕ) :=
  Owned hr j × Fin (RAMLayout.width (Nat.clog 2 r) (2 ^ e) w)

/-- Each processor reserves at most twice the per-block routing width, including the
record slots at list boundaries. There are `4 * 2^e` record positions per block. -/
theorem bitPort_card_le {r : ℕ} (hr : 0 < r) (j : Fin r) (e w : ℕ) :
    Fintype.card (BitPort hr j e w) ≤
      112 * 2 ^ e * w * ((4 * 2 ^ e * 2 ^ Nat.clog 2 r).log2) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin]
  have h := Nat.mul_le_mul (owned_card_le hr j) (RAMLayout.width_le (Nat.clog 2 r) e w)
  exact h.trans_eq (by ring)

private theorem siteBits_le {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    Nat.clog 2 r + 1 ≤ TeamScales.logWidth r n := by
  have hdouble : Nat.clog 2 (2 * r) = Nat.clog 2 r + 1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega), show (2 * r + 2 - 1) / 2 = r by omega]
  rw [← hdouble]
  have he : TeamScales.logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold TeamScales.logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  rw [he]
  exact Nat.clog_mono_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hn))

/-- For `H` RAM ticks per processor the padded sort fits in this many incident bit positions,
uniformly in the positive team size. The two initial padding operations are both included. -/
theorem bitPort_card_le_logWidth {r n H : ℕ} (hr : 0 < r) (hn : 0 < n) (hH : 0 < H)
    (j : Fin r) (w : ℕ) :
    Fintype.card (BitPort hr j (Nat.clog 2 H) w) ≤
      192 * H * w * TeamScales.logWidth r n ^ 2 := by
  let L := TeamScales.logWidth r n
  have hd : Nat.clog 2 r + 1 ≤ L := siteBits_le hr hn
  have hl : 1 ≤ L^2 := Nat.one_le_pow _ _ (by omega)
  have hc : (Nat.clog 2 r + 1).choose 2 ≤ L^2 := by
    rw [Nat.choose_two_right, pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hd (by omega))
  have hs : 16 * w ≤ 16 * H * w * L^2 :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 16 hH)).trans
      (Nat.le_mul_of_pos_right _ hl)
  have hb := Nat.mul_le_mul
    (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 40 (padding_lt_twice hH).le)) hc
  rw [Fintype.card_prod, Fintype.card_fin, RAMLayout.width_eq]
  calc
    _ ≤ 2 * (16 * H * w * L^2 + 40 * (2*H) * w * L^2) :=
      Nat.mul_le_mul (owned_card_le hr j) (Nat.add_le_add hs hb)
    _ = _ := by dsimp [L]; ring

/-- The actual bit positions for sorter exchanges and list boundaries occupy `o(n)` bits,
uniformly for every team of at most `2^(n^ω)` processors. The exponent `D` specifies the
word length, and one choice of `ω` works for every requested constant factor `c`. -/
theorem eventually_bitPorts (D : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ c : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (r : ℕ) (hr : 0 < r), (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ω) → ∀ j : Fin r,
      c * Fintype.card (BitPort hr j (Nat.clog 2 (TeamScales.block ξ n))
        (TeamScales.logWidth r n ^ D)) ≤ n := by
  obtain ⟨ω, hω, hsmall⟩ := TeamScales.eventually_sorting_links (D + 2) hξ
  refine ⟨ω, hω, fun c => ?_⟩
  filter_upwards [hsmall (c * 192), Filter.eventually_ge_atTop 1] with n hbudget hn
  intro r hr hmax j
  have hH : 0 < TeamScales.block ξ n := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using
      Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n : ℝ)) (show 0 ≤ 1 - ξ / 3 by linarith)
  refine (Nat.mul_le_mul_left c (bitPort_card_le_logWidth hr hn hH j _)).trans ?_
  simpa only [pow_add, Nat.mul_assoc] using hbudget r hr hmax

section BoundaryChecks

open TeamRecords

variable {Word : Type*} [Zero Word]

/-- Predecessor scan on physical slots. A padding slot clears the predecessor. -/
def scanSlots (previous : Option (Record Word)) : List (Slot Word) → Prop
  | [] => True
  | ⟨none⟩ :: rest => scanSlots none rest
  | ⟨some r⟩ :: rest => NeighborCheck previous [r] ∧ scanSlots (some r) rest

private theorem scan_append (xs ys : List (Slot Word)) (previous : Option (Record Word)) :
    scanSlots previous (xs ++ ys) ↔
      scanSlots previous xs ∧ scanSlots ((xs.getLast?.map Slot.record).getD previous) ys := by
  induction xs generalizing previous with
  | nil => simp [scanSlots]
  | cons s ss ih =>
    rcases s with ⟨_ | r⟩ <;> rw [List.cons_append, scanSlots, scanSlots, ih] <;>
      simp [List.getLast?_cons, and_assoc]

private theorem scan_sorted [LinearOrder Word] (xs : List (Slot Word))
    (hs : xs.Pairwise (· ≤ ·)) (previous : Option (Record Word)) :
    scanSlots previous xs ↔ NeighborCheck previous (xs.filterMap Slot.record) := by
  induction xs generalizing previous with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hs
    rcases s with ⟨_ | r⟩
    · have hempty : ss.filterMap Slot.record = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro r hr
        obtain ⟨⟨t⟩, ht, hrec⟩ := List.mem_filterMap.mp hr
        change t = some r at hrec
        subst t
        have bad := hh ⟨some r⟩ ht
        change Slot.code ⟨none⟩ ≤ Slot.code ⟨some r⟩ at bad
        exact (WithTop.coe_lt_top (toLex (toLex (r.address, r.tick), toLex (r.before, r.after)))).not_ge bad
      rw [scanSlots, ih ht, List.filterMap_cons_none (by rfl), hempty]
      rfl
    · simp [scanSlots, NeighborCheck, ih ht]

/-- One shared predecessor record on each boundary between successive sorted blocks. -/
abbrev Boundary (S : ℕ) (Word : Type*) := Fin (S - 1) → Option (Record Word)

omit [Zero Word] in
def receive {S : ℕ} (initial : Option (Record Word)) (sent : Boundary S Word) :
    Fin S → Option (Record Word)
  | ⟨0, _⟩ => initial
  | ⟨k + 1, _⟩ => sent ⟨k, by omega⟩

omit [Zero Word] in
def endSlot {B : ℕ} (hB : 0 < B) (row : Fin B → Slot Word) : Option (Record Word) :=
  (row ⟨B - 1, by omega⟩).record

omit [Zero Word] in
private def boundaryMessages {S B : ℕ} (hB : 0 < B)
    (rows : Fin S → Fin B → Slot Word) : Boundary S Word :=
  fun i => endSlot hB (rows ⟨i.val, by have := i.isLt; omega⟩)

/-- Each local validator checks the physical final slot sent to its successor, and scans
its own slots using the incoming predecessor. At the first block the predecessor is empty. -/
def BoundaryAt {S B : ℕ} (hB : 0 < B) (sent : Boundary S Word)
    (v : Fin S) (row : Fin B → Slot Word) : Prop :=
  scanSlots (receive none sent v) (List.ofFn row) ∧
    ∀ hv : v.val + 1 < S, sent ⟨v.val, by omega⟩ = endSlot hB row

private theorem scanRows {S B : ℕ} (hB : 0 < B) (rows : Fin S → Fin B → Slot Word)
    (previous : Option (Record Word)) :
    scanSlots previous (List.ofFn fun v => List.ofFn (rows v)).flatten ↔
      ∀ v, scanSlots (receive previous (boundaryMessages hB rows) v) (List.ofFn (rows v)) := by
  induction S generalizing previous with
  | zero => simp [scanSlots]
  | succ S ih =>
    let tail := fun v : Fin S => rows v.succ
    have hl : ((List.ofFn (rows 0)).getLast?.map Slot.record).getD previous =
        endSlot hB (rows 0) := by
      have hne : List.ofFn (rows 0) ≠ [] := mt List.ofFn_eq_nil_iff.mp hB.ne'
      rw [List.getLast?_eq_some_getLast hne, List.getLast_ofFn]
      rfl
    rw [List.ofFn_succ, List.flatten_cons, scan_append, hl, ih tail, Fin.forall_fin_succ]
    refine and_congr Iff.rfl (forall_congr' fun v => ?_)
    rcases v with ⟨k, hk⟩
    cases k <;> rfl

private theorem boundaryAt_iff {S B : ℕ} (hB : 0 < B) (rows : Fin S → Fin B → Slot Word)
    (sent : Boundary S Word) :
    (∀ v, BoundaryAt hB sent v (rows v)) ↔
      sent = boundaryMessages hB rows ∧ scanSlots none (List.ofFn fun v => List.ofFn (rows v)).flatten := by
  constructor
  · intro hc
    have he : sent = boundaryMessages hB rows := by
      funext i
      have hi := i.isLt
      exact (hc ⟨i.val, by omega⟩).2 (show i.val + 1 < S by omega)
    subst sent
    exact ⟨rfl, (scanRows hB rows none).mpr fun v => (hc v).1⟩
  · rintro ⟨rfl, hc⟩ v
    exact ⟨(scanRows hB rows none).mp hc v, fun _ => rfl⟩

/-- All locally accepted boundary assignments on the same blocks agree, since each
interior outgoing field is checked against its sender's final physical slot. -/
theorem boundary_ext {S B : ℕ} (hB : 0 < B) (rows : Fin S → Fin B → Slot Word)
    {sent other : Boundary S Word} (hs : ∀ v, BoundaryAt hB sent v (rows v))
    (ho : ∀ v, BoundaryAt hB other v (rows v)) : sent = other :=
  ((boundaryAt_iff hB rows sent).mp hs).1.trans ((boundaryAt_iff hB rows other).mp ho).1.symm

/-- A single boundary-record assignment passes all local checks exactly when the
claimed chronological records agree with actual RAM execution. This also covers the
singleton team whose sole block has no outgoing predecessor field. -/
theorem existsUnique_boundary_iff_transcript {r h : ℕ} (hr : 0 < r) [LinearOrder Word]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h (Slot Word))
    (x : ℕ → Slot Word) (hc : ∀ j, ChecksAt hr sends x j)
    {es : List (Access Word)} {rs : List (Record Word)}
    (he : Matches es rs) (ht : Timed es)
    (hp : rs.Perm ((List.ofFn (block (h + Nat.clog 2 r) 0 x)).filterMap Slot.record)) :
    (∃! sent : Boundary (2 ^ Nat.clog 2 r) Word, ∀ j, ∀ v : Owned hr j,
      BoundaryAt (Nat.two_pow_pos h) sent v.val (replay v.val _
        (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) _ sends) (block h v.val.val x))) ↔
      rs = transcript (fun _ => 0) es := by
  let rows := fun v : Fin (2 ^ Nat.clog 2 r) => replay v _
    (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) _ sends) (block h v.val x)
  let flat := (List.ofFn fun v => List.ofFn (rows v)).flatten
  have sorted : flat.Pairwise (· ≤ ·) := by
    dsimp only [flat, rows]
    rw [flatten_replay hr sends x hc]
    exact List.pairwise_ofFn.mpr fun _ _ hij => sort_monotone _ _ hij.le
  have hscan : scanSlots none flat ↔ rs = transcript (fun _ => 0) es :=
    (scan_sorted flat sorted none).trans (replayCheck_iff_transcript hr sends x hc he ht hp)
  have checksIff (sent : Boundary (2 ^ Nat.clog 2 r) Word) :
      (∀ j, ∀ v : Owned hr j, BoundaryAt (Nat.two_pow_pos h) sent v.val (rows v.val)) ↔
        sent = boundaryMessages (Nat.two_pow_pos h) rows ∧ scanSlots none flat :=
    (show (∀ j, ∀ v : Owned hr j, BoundaryAt (Nat.two_pow_pos h) sent v.val (rows v.val)) ↔
        ∀ v, BoundaryAt (Nat.two_pow_pos h) sent v (rows v) from
      ⟨fun hv v => hv (owner hr v) ⟨v, rfl⟩, fun hv _ v => hv v.val⟩).trans (boundaryAt_iff ..)
  constructor
  · rintro ⟨sent, hs, _⟩
    exact hscan.mp ((checksIff sent).mp hs).2
  · intro hactual
    exact ⟨boundaryMessages _ rows, (checksIff _).mpr ⟨rfl, hscan.mpr hactual⟩,
      fun sent hs => ((checksIff sent).mp hs).1⟩

end BoundaryChecks

end TeamSorting

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTranscript
section
/-!
# Weighted RAM histories in processor teams

In §7.2 of *An explicit VNP family requires superpolynomial border circuit size
over every field*, an ordinary instruction can access at most one word and a
local subroutine can read a consecutive interval. Fixing a path fixes these
operations, their private choices and their weights. The greedy processor
boundaries, guessed words and physical sorting messages are then uniquely
recoverable from their local checks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTranscript

open Filter VPVNP

/-- Memory action specified by a path at one instruction. Ordinary instructions can
omit the probe, read its address, or write a new value. A subroutine reads a burst. -/
inductive Action (Word : Type*) where
  | ordinary (probe : Option (ℕ × Option Word))
  | burst (start length : ℕ)

variable {Word A : Type*}

/-- Extra ticks charged for subroutine input. -/
def Action.extra : Action Word → ℕ
  | .ordinary _ => 0
  | .burst _ q => q

/-- Records emitted by an instruction starting at a given tick. -/
def Action.accesses (t : ℕ) : Action Word → List (TeamRecords.Access Word)
  | .ordinary none => []
  | .ordinary (some (a, v)) => [⟨a, t, v⟩]
  | .burst a q => TeamRecords.readBurst a t q

private theorem burst_bounds (a t q : ℕ) :
    let es := TeamRecords.readBurst (Word := Word) a t q
    es.length = q ∧ es.Pairwise (fun e f => e.tick < f.tick) ∧
      ∀ e ∈ es, t ≤ e.tick ∧ e.tick < t + q := by
  induction q generalizing a t with
  | zero => simp [TeamRecords.readBurst]
  | succ q ih =>
    obtain ⟨hlen, hp, hb⟩ := ih (a + 1) (t + 1)
    simp only [TeamRecords.readBurst, List.length_cons, hlen, List.pairwise_cons, true_and]
    refine ⟨⟨fun e he => (hb e he).1, hp⟩, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · have := hb e he; omega

private theorem action_bounds (t : ℕ) (x : Action Word) :
    (x.accesses t).length ≤ 1 + x.extra ∧
    (x.accesses t).Pairwise (fun e f => e.tick < f.tick) ∧
    ∀ e ∈ x.accesses t, t ≤ e.tick ∧ e.tick < t + (1 + x.extra) := by
  cases x with
  | ordinary p =>
    cases p with
    | none => simp [Action.accesses, Action.extra]
    | some p => obtain ⟨a, v⟩ := p; simp [Action.accesses, Action.extra]
  | burst a q =>
    obtain ⟨hlen, hp, hb⟩ := burst_bounds (Word := Word) a t q
    refine ⟨by simp [Action.accesses, Action.extra, hlen], hp, ?_⟩
    intro e he
    have ⟨hlo, hhi⟩ := hb e he
    exact ⟨hlo, by simp only [Action.extra]; omega⟩

/-- Chronological probes of a path, with the actual one-plus-burst tick charges. -/
def probes (action : A → Action Word) : ℕ → List A → List (TeamRecords.Access Word)
  | _, [] => []
  | t, x :: xs => (action x).accesses t ++ probes action (t + (1 + (action x).extra)) xs

/-- A path produces at most one record per charged tick. Its occupied slots are
strictly increasing in time, including when consecutive instructions share an address. -/
theorem probes_spec (action : A → Action Word) (t : ℕ) (xs : List A) :
    let es := probes action t xs
    es.length ≤ RAMBuckets.cost (fun x => (action x).extra) xs ∧
      es.Pairwise (fun e f => e.tick < f.tick) ∧ ∀ e ∈ es, t ≤ e.tick := by
  induction xs generalizing t with
  | nil => simp [probes, RAMBuckets.cost]
  | cons x xs ih =>
    have ⟨hlen, horder, htime⟩ := action_bounds t (action x)
    have ⟨hrest, horder', htime'⟩ := ih (t + (1 + (action x).extra))
    simp only [probes, List.length_append, RAMBuckets.cost, List.pairwise_append]
    refine ⟨Nat.add_le_add hlen hrest, ⟨horder, horder', fun e he f hf =>
      (htime e he).2.trans_le (htime' f hf)⟩, ?_⟩
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (htime e he).1
    · exact (Nat.le_add_right ..).trans (htime' _ he)

/-- All prescribed inputs are written at time zero. Logical instructions start at one. -/
def accesses (action : A → Action Word) (S : ℕ) (header : ℕ → Word) (xs : List A) :
    List (TeamRecords.Access Word) := TeamRecords.initialization S header ++ probes action 1 xs

/-- The chronology required by the adjacent-record test follows from the path clock. -/
theorem accesses_timed (action : A → Action Word) (S : ℕ) (header : ℕ → Word) (xs : List A) :
    TeamRecords.Timed (accesses action S header xs) := by
  have ⟨_, ho, hpos⟩ := probes_spec action 1 xs
  apply TeamRecords.timed_initialization _ hpos
  exact List.pairwise_map.mpr (ho.imp fun h => Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))

/-- For all sufficiently large lengths the processor boundary tests uniquely split
every admissible path, uniformly over positive team sizes. -/
theorem eventually_unique_blocks {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2)
    (action : A → Action Word) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r → ∀ xs : List A,
      (∀ x ∈ xs, (action x).extra ≤ TeamScales.width n (1 / 2)) →
      RAMBuckets.cost (fun x => (action x).extra) xs ≤ TeamScales.ticks ξ r n →
      ∃! bs : List (List A), bs.length = r ∧ bs.flatten = xs ∧
        Team.ValidBlocks (fun x => (action x).extra) (TeamScales.block ξ n) bs := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ'] with n hcap
  intro r hr xs bounded ht
  exact Team.existsUnique_teamBlocks _ _ _ _ _ bounded (ht.trans (hcap _ hr).le)

/-- At most three blocks of initialization plus one block of genuine instruction records
suffice for the initial sorting array. -/
theorem accesses_length_le {ξ : ℝ} {r n S : ℕ} (action : A → Action Word) (header : ℕ → Word)
    (xs : List A) (hi : S ≤ r * (3 * TeamScales.block ξ n))
    (ht : RAMBuckets.cost (fun x => (action x).extra) xs ≤ r * TeamScales.block ξ n) :
    (accesses action S header xs).length ≤
      2 ^ (Nat.clog 2 (4 * TeamScales.block ξ n) + Nat.clog 2 r) := by
  have hp := (probes_spec action 1 xs).1
  rw [accesses, List.length_append, TeamRecords.initialization, List.length_map, List.length_range]
  calc
    _ ≤ r * (3 * TeamScales.block ξ n) + r * TeamScales.block ξ n := Nat.add_le_add hi (hp.trans ht)
    _ = (4 * TeamScales.block ξ n) * r := by ring
    _ ≤ 2 ^ Nat.clog 2 (4 * TeamScales.block ξ n) * 2 ^ Nat.clog 2 r :=
      Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
    _ = _ := (Nat.pow_add ..).symm


def padded (rs : List (TeamRecords.Record Word)) (N : ℕ) : List (TeamRecords.Slot Word) :=
  rs.map (fun r => ⟨some r⟩) ++ List.replicate (N - rs.length) ⟨none⟩

/-- A placement of the chronological records into physical input slots. The permutation
allows local initialization and execution records to occupy consecutive slots at their owner. -/
def slotInput {b : ℕ} (place : Equiv.Perm (Fin (2 ^ b))) (rs : List (TeamRecords.Record Word))
    (i : ℕ) : TeamRecords.Slot Word :=
  if hi : i < 2 ^ b then ((padded rs (2 ^ b))[(place ⟨i, hi⟩).val]?).getD ⟨none⟩ else ⟨none⟩

private theorem slotInput_perm {b : ℕ} (place : Equiv.Perm (Fin (2 ^ b)))
    (rs : List (TeamRecords.Record Word)) (hfit : rs.length ≤ 2 ^ b) :
    rs.Perm ((List.ofFn (RAMSort.block b 0 (slotInput place rs))).filterMap TeamRecords.Slot.record) := by
  let p := padded rs (2 ^ b)
  have hlen : p.length = 2 ^ b := by simp [p, padded, Nat.add_sub_cancel' hfit]
  let f (i : Fin (2 ^ b)) := p[i.val]'(by rw [hlen]; exact i.isLt)
  have hf : List.ofFn f = p := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hj; simp [f]
  have hblock : RAMSort.block b 0 (slotInput place rs) = f ∘ place := by
    funext i
    have hpos : (place i).val < p.length := by rw [hlen]; exact (place i).isLt
    simp [RAMSort.block, slotInput, i.isLt, f, p, List.getElem?_eq_getElem (l := p) hpos]
  rw [hblock]
  have hp := ((place.ofFn_comp_perm f).symm).filterMap TeamRecords.Slot.record
  simpa only [hf, p, padded, List.filterMap_append, List.filterMap_map,
    Function.comp_def, List.filterMap_some, List.filterMap_replicate, List.append_nil] using hp

/-- A typed history records all processor chunks, the four-word chronological
transcript, and the actual cross-block messages of the Batcher network. -/
structure History (A Word : Type*) (r h : ℕ) where
  /-- Instructions and their chosen private data at each processor. -/
  chunks : List (List A)
  /-- Chronological records, including time-zero initialization. -/
  records : List (TeamRecords.Record Word)
  /-- Data sent by a block on each cross-block comparison layer. -/
  sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → RAMSort.Wires h (TeamRecords.Slot Word)
  /-- Record sent across each boundary between two adjacent sorted blocks. -/
  boundary : TeamSorting.Boundary (2 ^ Nat.clog 2 r) Word

/-- The local replays test their own adjacent words and the predecessor record on
each incoming boundary. The outgoing value is the final record of the local block. -/
def History.Boundaries [LinearOrder Word] [Zero Word] {r h : ℕ} (t : History A Word r h)
    (hr : 0 < r) (place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))) : Prop :=
  ∀ j, ∀ v : TeamSorting.Owned hr j, TeamSorting.BoundaryAt (Nat.two_pow_pos h) t.boundary v.val
    (RAMSort.replay v.val _ (RAMSort.physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) _ t.sends)
      (RAMSort.block h v.val.val (slotInput place t.records)))

/-- The processor stop rule, local instruction fields, cross-block sends and neighboring
word comparisons that must pass for the path `xs`. -/
def History.Valid [LinearOrder Word] [Zero Word] {r h : ℕ} (t : History A Word r h)
    (hr : 0 < r) (H : ℕ) (action : A → Action Word) (S : ℕ) (header : ℕ → Word)
    (place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))) (xs : List A) : Prop :=
  t.chunks.length = r ∧ t.chunks.flatten = xs ∧ Team.ValidBlocks (fun x => (action x).extra) H t.chunks ∧
  TeamRecords.Matches (accesses action S header xs) t.records ∧
  (∀ j, TeamSorting.ChecksAt hr t.sends (slotInput place t.records) j) ∧
  t.Boundaries hr place

/-- Product of the path weights recorded locally by the processors, in processor order. -/
def History.weight {M : Type*} [Monoid M] {r h : ℕ} (t : History A Word r h) (w : A → M) : M :=
  (t.chunks.map fun chunk => (chunk.map w).prod).prod

/-- All local multiplications retain the weight of the global chronological path. -/
theorem History.Valid.weight_eq {M : Type*} [Monoid M] [LinearOrder Word] [Zero Word] {r h H S : ℕ}
    {t : History A Word r h} {hr : 0 < r} {action : A → Action Word} {header : ℕ → Word}
    {place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))} {xs : List A}
    (valid : t.Valid hr H action S header place xs) (w : A → M) :
    t.weight w = (xs.map w).prod := Team.prod_block_weights w valid.2.1

/-- Passing the local boundary and send tests forces the global chronological memory
record, including the guessed old words at store instructions. -/
theorem History.Valid.records_eq [LinearOrder Word] [Zero Word] {r h H S : ℕ}
    {t : History A Word r h} {hr : 0 < r} {action : A → Action Word} {header : ℕ → Word}
    {place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))} {xs : List A}
    (valid : t.Valid hr H action S header place xs)
    (fit : (accesses action S header xs).length ≤ 2 ^ (h + Nat.clog 2 r)) :
    t.records = TeamRecords.transcript (fun _ => 0) (accesses action S header xs) := by
  obtain ⟨_, _, _, hm, hs, hb⟩ := valid
  apply (TeamSorting.existsUnique_boundary_iff_transcript hr t.sends _ hs hm (accesses_timed ..)
    (slotInput_perm place t.records (hm.length_eq ▸ fit))).mp
  refine ⟨t.boundary, hb, fun other ho => ?_⟩
  exact TeamSorting.boundary_ext (Nat.two_pow_pos h) _
    (fun v => ho (TeamSorting.owner hr v) ⟨v, rfl⟩) (fun v => hb (TeamSorting.owner hr v) ⟨v, rfl⟩)

/-- Below the effective tick capacity, a path has one accepted typed history at every
fixed physical placement of its records. Neither old words nor sorting sends contribute
additional path multiplicity. -/
theorem existsUnique_history [LinearOrder Word] [Zero Word] {r : ℕ} (hr : 0 < r)
    (h H maxBurst : ℕ) (action : A → Action Word) (S : ℕ) (header : ℕ → Word)
    (place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))) (xs : List A)
    (bounded : ∀ x ∈ xs, (action x).extra ≤ maxBurst)
    (cap : RAMBuckets.cost (fun x => (action x).extra) xs ≤ r * (H - maxBurst))
    (fit : (accesses action S header xs).length ≤ 2 ^ (h + Nat.clog 2 r)) :
    ∃! t : History A Word r h, t.Valid hr H action S header place xs := by
  obtain ⟨bs, hb, hub⟩ := Team.existsUnique_teamBlocks _ H maxBurst r xs bounded cap
  let es := accesses action S header xs
  let rs := TeamRecords.transcript (fun _ => 0) es
  have hm : TeamRecords.Matches es rs := TeamRecords.matches_transcript ..
  have ht : TeamRecords.Timed es := accesses_timed ..
  obtain ⟨ss, hs, hus⟩ := TeamSorting.existsUnique_sends hr h (slotInput place rs)
  have hp := slotInput_perm place rs (hm.length_eq ▸ fit)
  obtain ⟨boundary, hboundary, unique_boundary⟩ :=
    (TeamSorting.existsUnique_boundary_iff_transcript hr ss _ hs hm ht hp).mpr rfl
  let t : History A Word r h := ⟨bs, rs, ss, boundary⟩
  refine ⟨t, ⟨hb.1, hb.2.1, hb.2.2, hm, hs, hboundary⟩, ?_⟩
  intro t' hv
  obtain ⟨bs', rs', ss', boundary'⟩ := t'
  obtain rfl : rs' = rs := hv.records_eq fit
  obtain ⟨hn', hf', hb', _, hs', hc'⟩ := hv
  obtain rfl : bs' = bs := hub bs' ⟨hn', hf', hb'⟩
  obtain rfl := hus ss' hs'
  obtain rfl := unique_boundary boundary' hc'
  rfl

/-- Quantitative, weight-preserving transcript extension at the exact tick cutoff of
Lemma 7.1, uniformly in team size. The prescribed initialization field can include the
literal, exterior links and optional second pin field (at most `3H` bits per processor). -/
theorem eventually_unique_weighted_history {M : Type*} [Monoid M] [LinearOrder Word] [Zero Word]
    {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2) (action : A → Action Word) (w : A → M) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ hr : 0 < r, ∀ S : ℕ, S ≤ r * (3 * TeamScales.block ξ n) →
      ∀ (header : ℕ → Word) (xs : List A),
      (∀ x ∈ xs, (action x).extra ≤ TeamScales.width n (1 / 2)) →
      RAMBuckets.cost (fun x => (action x).extra) xs ≤ TeamScales.ticks ξ r n →
      let h := Nat.clog 2 (4 * TeamScales.block ξ n)
      ∀ place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r))), ∃! t : History A Word r h,
        t.Valid hr (TeamScales.block ξ n) action S header place xs ∧ t.weight w = (xs.map w).prod := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ'] with n hcap
  intro r hr S hi header xs bounded ht h place
  have hc := ht.trans (hcap r hr).le
  have hp := accesses_length_le action header xs hi (hc.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)))
  obtain ⟨t, hv, hu⟩ := existsUnique_history hr h _ _ action S header place xs bounded hc hp
  exact ⟨t, ⟨hv, hv.weight_eq w⟩, fun t' ht' => hu t' ht'.1⟩

end TeamTranscript

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueOutputAtPlace
section
/-!
# Reading prime-field boundary coordinates in the completed place

A regular coordinate which differs from a prime-field scalar by a nonunit at
the selected place has exactly that scalar as its Laurent constant coefficient.
This converts the output condition of Proposition 9.2 to the hypotheses of
the polynomial specialization and pin lemmas.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open IsLocalRing HahnSeries MvPolynomial

variable {K : Type*} [Field K] (V : ValuationSubring K) [IsDiscreteValuationRing V]
  (p : ℕ) [Fact p.Prime] [CharP V p] [CharP (ResidueField V) p]
  [Finite (ResidueField V)] [Algebra (ZMod p) K] [Algebra (ZMod p) (ResidueField V)]
  (s : V) (hs : Irreducible s)

/-- Regularity and value of a coefficient on the branch, expressed directly in
the Laurent completion used by the pin tests. -/
theorem completed_prime_output {y : K} (z : ZMod p) (hy : y ∈ V)
    (hz : y - algebraMap (ZMod p) K z ∈ V.nonunits) :
    let ρ := branchLaurentExpansion p s hs K
    0 ≤ (ρ y).order ∧ (ρ y).coeff 0 = algebraMap (ZMod p) (ResidueField V) z := by
  let φ : ZMod p →+* V := ZMod.castHom (by rfl) V
  have hK : V.subtype.comp φ = algebraMap (ZMod p) K := RingHom.ext_zmod _ _
  have hκ : (residue V).comp φ = algebraMap (ZMod p) (ResidueField V) := RingHom.ext_zmod _ _
  let b : V := ⟨y, hy⟩
  have hb : b - φ z ∈ maximalIdeal V := by
    apply V.coe_mem_nonunits_iff.mp
    change y - (V.subtype.comp φ) z ∈ V.nonunits
    rwa [hK]
  have hres := (residue_eq_zero_iff _).mpr hb
  rw [map_sub, sub_eq_zero] at hres
  have he : branchLaurentExpansion p s hs K y =
      ofPowerSeries ℤ (ResidueField V) (branchExpansion p s hs b) :=
    branchLaurentExpansion_regular p s hs K b
  dsimp only
  rw [he]
  refine ⟨ofPowerSeries_nonnegative _, ?_⟩
  have hcoeff := ofPowerSeries_apply_coeff (Γ := ℤ) (branchExpansion p s hs b) 0
  rw [coeff_zero_branchExpansion, hres] at hcoeff
  exact hcoeff.trans (RingHom.congr_fun hκ z)

/-- The same completion evaluates the integer parse table, including coefficients
with repeated variables. -/
theorem completed_table_outputs {σ ι : Type*} (x : σ → K)
    (Y : ι → MvPolynomial σ ℤ) (c : ι → ZMod p)
    (hy : ∀ i, eval₂ (Int.castRingHom K) x (Y i) ∈ V)
    (hc : ∀ i, eval₂ (Int.castRingHom K) x (Y i) - algebraMap (ZMod p) K (c i) ∈ V.nonunits) :
    let ρ := branchLaurentExpansion p s hs K
    ∀ i, let y := eval₂ (Int.castRingHom (LaurentSeries (ResidueField V))) (ρ ∘ x) (Y i)
         0 ≤ y.order ∧ y.coeff 0 = algebraMap (ZMod p) (ResidueField V) (c i) := by
  intro ρ i
  have h := completed_prime_output V p s hs (c i) (hy i) (hc i)
  change 0 ≤ (ρ ((eval₂Hom (Int.castRingHom K) x) (Y i))).order ∧
    (ρ ((eval₂Hom (Int.castRingHom K) x) (Y i))).coeff 0 = _ at h
  rw [map_eval₂Hom, Subsingleton.elim (ρ.comp (Int.castRingHom K)) (Int.castRingHom _)] at h
  exact h

end Residue

end BorderVNP
end Computability
end OAI
end
end
end

