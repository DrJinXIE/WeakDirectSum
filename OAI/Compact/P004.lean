module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Data.Set.PowersetCard
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Lemmas
public import OAI.Compact.P005
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic
public import OAI.Compact.P009
public import Mathlib.Data.Fin.Tuple.Basic
public import OAI.Compact.P002
public import OAI.Fused.B0022
public import Mathlib.Data.Fin.Embedding
public import OAI.Fused.B0021
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.GroupWithZero.WithZero
public import OAI.Computability.VPVNP.CircuitComposition
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

-- ORIGINAL MODULE OAI.Fused.B0020x0
section


-- SOURCE OAI.Computability.BorderVNP.BranchGridExtension
section
/-! # A common finite field for branch choices

The fixed points of an iterated Frobenius give an extension inside the specified
algebraically closed field. Its cardinality can be chosen between the forbidden
degree and that degree times the ground-field cardinality.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

variable (E₀ K : Type*) [Field E₀] [Fintype E₀] [Field K] [Algebra E₀ K]

/-- The field of constants in the algebraic closure fixed by the indicated Frobenius power. -/
noncomputable def gridExtension (m : ℕ) : IntermediateField E₀ K where
  __ := ((FiniteField.frobeniusAlgHom E₀ K ^ m).toRingHom).eqLocusField (RingHom.id K)
  algebraMap_mem' x := (FiniteField.frobeniusAlgHom E₀ K ^ m).commutes x

/-- Membership in the grid extension is tested by a single Frobenius equation. -/
theorem mem_gridExtension {m : ℕ} (x : K) :
    x ∈ gridExtension E₀ K m ↔ x ^ (Fintype.card E₀ ^ m) = x := by
  change (FiniteField.frobeniusAlgHom E₀ K ^ m) x = x ↔ _
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

/-- There are exactly `|E₀|^m` elements in the fixed field for `m > 0`. -/
theorem card_gridExtension [IsAlgClosed K] {m : ℕ} (hm : m ≠ 0) :
    Nat.card (gridExtension E₀ K m) = Fintype.card E₀ ^ m := by
  classical
  let g := (Polynomial.X ^ (Fintype.card E₀ ^ m) - Polynomial.X : Polynomial E₀)
  have hne : g ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (Nat.one_lt_pow hm Fintype.one_lt_card)
  obtain ⟨p, hp, k, _, hcard⟩ := FiniteField.card' E₀
  let := hp
  have hdiv : p ∣ Fintype.card E₀ ^ m := by
    rw [hcard, ← pow_mul]
    exact dvd_pow_self _ (Nat.mul_ne_zero k.pos.ne' hm)
  have hroots : Fintype.card (g.rootSet K) = Fintype.card E₀ ^ m := by
    rw [Polynomial.card_rootSet_eq_natDegree (galois_poly_separable p _ hdiv)
      (IsAlgClosed.splits _)]
    exact Polynomial.natDegree_X_pow_sub_X (Nat.one_lt_pow hm Fintype.one_lt_card)
  have hset : (↑(gridExtension E₀ K m) : Set K) = g.rootSet K := by
    ext x
    rw [SetLike.mem_coe, mem_gridExtension, Polynomial.mem_rootSet_of_ne hne]
    simp [g, sub_eq_zero]
  calc
    Nat.card (gridExtension E₀ K m) = Nat.card (g.rootSet K) := by
      change Nat.card (↑(gridExtension E₀ K m) : Set K) = _
      rw [hset]
    _ = _ := (Nat.card_eq_fintype_card).trans hroots

/-- A finite extension inside the ambient closure whose size exceeds the degree budget.
Its size increases by at most one factor of `|E₀|` beyond that budget. -/
theorem exists_gridExtension [IsAlgClosed K] (D : ℕ) :
    ∃ E : IntermediateField E₀ K, Finite E ∧
      D < Nat.card E ∧ Nat.card E ≤ Fintype.card E₀ * max D 1 := by
  let q := Fintype.card E₀
  let m := Nat.log q D + 1
  let E := gridExtension E₀ K m
  have hc : Nat.card E = q ^ m := card_gridExtension E₀ K (Nat.succ_ne_zero _)
  have hd : D < q ^ m := Nat.lt_pow_succ_log_self Fintype.one_lt_card D
  refine ⟨E, (Nat.card_pos_iff.mp (hc ▸ Nat.zero_lt_of_lt hd)).2, hc ▸ hd, ?_⟩
  rw [hc, show m = Nat.log q D + 1 from rfl, pow_succ', ← show Fintype.card E₀ = q from rfl]
  gcongr
  rcases D with _ | d
  · simp
  · exact (Nat.pow_log_le_self q (Nat.succ_ne_zero _)).trans (le_max_left ..)

/-- A singly exponential degree bound needs only its bit length plus the ground-field
bit length to encode each chosen constant. -/
theorem size_grid_card_le {D e q : ℕ} (h : e ≤ q * max D 1) :
    e.size ≤ q.size + (max D 1).size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact h.trans_lt <| Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self q)
    (Nat.lt_size_self (max D 1)).le (Nat.two_pow_pos _)

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchGrid
section
/-! # Grids for the choices in Proposition 9.2

The coefficients of the excluded hypersurface can lie in a larger field than the grid.
In particular, the last hypersurface in the slicing construction has rational-function
coefficients while the grid consists of constants.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Finset MvPolynomial

/-- A nonzero polynomial has a nonzero value on a grid of side greater than its degree. -/
theorem exists_grid_eval_ne_zero {R : Type*} [CommRing R] [IsDomain R] {h : ℕ}
    {P : MvPolynomial (Fin h) R} (hP : P ≠ 0) (S : Finset R) (hS : P.totalDegree < S.card) :
    ∃ x : Fin h → R, (∀ i, x i ∈ S) ∧ eval x P ≠ 0 := by
  classical
  by_contra! hvan
  have hfilter : (Fintype.piFinset fun _ : Fin h ↦ S).filter (fun x ↦ eval x P = 0) =
      Fintype.piFinset fun _ : Fin h ↦ S := by
    apply filter_true_of_mem
    intro x hx
    exact hvan x (Fintype.mem_piFinset.mp hx)
  have hz := schwartz_zippel_totalDegree hP S
  rw [hfilter, Fintype.card_piFinset] at hz
  have hc : (0 : ℚ≥0) < S.card := by exact_mod_cast Nat.zero_lt_of_lt hS
  have hn : (S.card : ℚ≥0) ^ h ≠ 0 := pow_ne_zero _ hc.ne'
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
    div_self hn] at hz
  have := (le_div_iff₀ hc).mp hz
  norm_cast at this
  omega

/-- One constant tuple avoids all the specified hypersurfaces simultaneously, including
hypersurfaces with coefficients in an extension of the finite field of constants. -/
theorem exists_constants_avoiding {E R : Type*} [Field E] [Fintype E] [Field R]
    (ι : E →+* R) {h k : ℕ} (P : Fin k → MvPolynomial (Fin h) R) (hne : ∀ j, P j ≠ 0)
    (hsize : (∑ j, (P j).totalDegree) < Fintype.card E) :
    ∃ x : Fin h → E, ∀ j, eval (ι ∘ x) (P j) ≠ 0 := by
  classical
  let S := Finset.univ.map ⟨ι, ι.injective⟩
  let Q := ∏ j, P j
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne j
  have hdeg : Q.totalDegree < S.card := by
    apply lt_of_le_of_lt (MvPolynomial.totalDegree_finsetProd ..)
    simpa [S] using hsize
  obtain ⟨y, hy, hyQ⟩ := exists_grid_eval_ne_zero hQ S hdeg
  have hy' : ∀ i, ∃ a : E, ι a = y i := by
    intro i
    simpa [S] using hy i
  choose x hx using hy'
  refine ⟨x, fun j ↦ ?_⟩
  have he : ι ∘ x = y := funext hx
  rw [he]
  rw [show Q = ∏ j, P j from rfl, map_prod, Finset.prod_ne_zero_iff] at hyQ
  exact hyQ j (mem_univ j)

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchSpecializationNumberField
section
/-!
# Good reduction of the fixed tensor constants

For a fixed tuple in a number field and a finite list of polynomial
nonvanishings, one integer clears denominators of the tuple and of the
reciprocals of the nonvanishings. At every prime away from this integer,
reducing the localized ring of integers preserves every polynomial identity
and every specified nonvanishing. The residue field has degree at most that
of the original number field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Specialization

open NumberField MvPolynomial
open scoped NumberField

universe u

/-- A prime of the ring of integers over `p` supplies a finite residue
field of cardinality at most `p^[K:ℚ]`. -/
theorem exists_residue_field (K : Type u) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) :
    ∃ (E : Type u) (_ : Field E) (_ : CharP E p) (_ : Finite E),
      Nat.card E ≤ p ^ Module.finrank ℚ K ∧ Nonempty (𝓞 K →+* E) := by
  have hz := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hz.ne_zero).mpr hz).isMaximal (by simpa using hz.ne_zero)
  obtain ⟨P, hmax, hP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K)
    (Ideal.span {(p : ℤ)}) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))]
      exact bot_le)
  let E := 𝓞 K ⧸ P
  let : Field E := Ideal.Quotient.field P
  have hmem : (p : 𝓞 K) ∈ P := by
    have h : (p : ℤ) ∈ P.under ℤ := hP ▸ Ideal.mem_span_singleton_self (p : ℤ)
    simpa only [Ideal.under, Ideal.mem_comap, map_natCast] using h
  have hzero : (p : E) = 0 := by
    simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  refine ⟨E, inferInstance, (CharP.charP_iff_prime_eq_zero hp).mpr hzero, inferInstance, ?_,
    ⟨Ideal.Quotient.mk P⟩⟩
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hdiv
  simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply, E] using
    Nat.le_of_dvd (pow_pos hp.pos _) hdiv

/-- Integral polynomial evaluations commute with reduction of their arguments. -/
private theorem map_eval_int {ι R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : ι → R) (q : MvPolynomial ι ℤ) :
    f (eval₂Hom (Int.castRingHom R) x q) = eval₂Hom (Int.castRingHom S) (f ∘ x) q := by
  rw [map_eval₂Hom]
  congr 2
  exact Subsingleton.elim _ _

private theorem localize_constants {K : Type u} [Field K] [NumberField K] (s : Finset K) :
    ∃ (d : ℤ) (_ : d ≠ 0)
      (emb : Localization.Away (d : 𝓞 K) →+* K), Function.Injective emb ∧
        ∀ x ∈ s, x ∈ Set.range emb := by
  obtain ⟨d, hd, hds⟩ := exists_integral_multiples ℤ ℚ s
  let L := Localization.Away (d : 𝓞 K)
  let j := algebraMap (𝓞 K) K
  have hunit : IsUnit (j (d : 𝓞 K)) := by
    rw [map_intCast]
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd)
  let emb : L →+* K := IsLocalization.Away.lift _ hunit
  have hbase (z : 𝓞 K) : emb (algebraMap (𝓞 K) L z) = j z := IsLocalization.Away.lift_eq _ _ _
  have hinj : Function.Injective emb := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (d : 𝓞 K)) emb).mpr
    intro x y
    constructor
    · exact congrArg emb
    · intro h
      rw [hbase, hbase] at h
      exact congrArg (algebraMap (𝓞 K) L) (Subtype.val_injective h)
  refine ⟨d, hd, emb, hinj, ?_⟩
  intro x hx
  let z : 𝓞 K := ⟨d • x, hds x hx⟩
  let inv : L := IsLocalization.Away.invSelf (d : 𝓞 K)
  have he : (d : K) * emb inv = 1 := by
    have h := congrArg emb (IsLocalization.Away.mul_invSelf (S := L) (d : 𝓞 K))
    simpa only [map_mul, hbase, map_intCast, map_one] using h
  refine ⟨algebraMap (𝓞 K) L z * inv, ?_⟩
  rw [map_mul, hbase]
  change (d • x) * emb inv = x
  rw [zsmul_eq_mul, mul_comm (d : K) x, mul_assoc, he, mul_one]

/-- Lemma 9.1 for fixed number-field constants. Outside the divisors of one
nonzero integer there is a common reduction of the tuple preserving all its
integral polynomial relations and the prescribed finite list of nonvanishings. -/
theorem exists_good_reduction {ι : Type*} [Fintype ι]
    (K : Type u) [Field K] [NumberField K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ p : ℕ, p.Prime → (¬ (p : ℤ) ∣ d) →
      ∃ (E : Type u) (_ : Field E) (_ : CharP E p) (_ : Finite E) (x' : ι → E),
        Nat.card E ≤ p ^ Module.finrank ℚ K ∧
        (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
          eval₂Hom (Int.castRingHom E) x' q = 0) ∧
        ∀ q ∈ tests, eval₂Hom (Int.castRingHom E) x' q ≠ 0 := by
  classical
  let invTest := fun q => (eval₂Hom (Int.castRingHom K) x q)⁻¹
  let s := Finset.univ.image x ∪ tests.image invTest
  obtain ⟨d, hd, emb, hinj, hrange⟩ := localize_constants s
  let L := Localization.Away (d : 𝓞 K)
  choose y hy using fun i => hrange (x i) (Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i)))
  have htuple : emb ∘ y = x := funext hy
  have hval (q : MvPolynomial ι ℤ) :
      emb (eval₂Hom (Int.castRingHom L) y q) = eval₂Hom (Int.castRingHom K) x q := by
    rw [map_eval_int, htuple]
  refine ⟨d, hd, ?_⟩
  intro p hp hpd
  obtain ⟨E, fE, cE, finE, hcard, ⟨g⟩⟩ := exists_residue_field K p hp
  have hg : IsUnit (g (d : 𝓞 K)) := by
    rw [map_intCast, isUnit_iff_ne_zero]
    exact fun h => hpd ((CharP.intCast_eq_zero_iff E p d).mp h)
  let red : L →+* E := IsLocalization.Away.lift _ hg
  refine ⟨E, fE, cE, finE, red ∘ y, hcard, ?_, ?_⟩
  · intro q hq
    have hz : eval₂Hom (Int.castRingHom L) y q = 0 := hinj ((hval q).trans (hq.trans (map_zero emb).symm))
    rw [← map_eval_int, hz, map_zero]
  · intro q hq
    obtain ⟨w, hw⟩ := hrange (invTest q) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
    have hunit : eval₂Hom (Int.castRingHom L) y q * w = 1 := by
      apply hinj
      rw [map_mul, map_one, hval, hw]
      exact mul_inv_cancel₀ (htests q hq)
    have h := congrArg red hunit
    rw [map_mul, map_one, map_eval_int] at h
    exact left_ne_zero_of_mul (h ▸ one_ne_zero)

end Specialization

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchSpecializationConstants
section
/-!
# Descending the fixed identities to a number field

A tuple in an arbitrary characteristic-zero field may have transcendental
entries. Its polynomial identities and finitely many required nonvanishings
can first be realized in a number field. This permits the good reduction used
in Lemma 9.1 without an algebraicity assumption on the original constants.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Specialization

open MvPolynomial

universe u v

/-- Over any base field, a tuple with a finite list of required inequations
specializes into a finite extension, preserving all its integral equations. -/
theorem exists_finiteExtension_realization {ι : Type u} [Fintype ι]
    (F : Type v) [Field F] (K : Type*) [Field K] [Algebra F K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (L : Type (max u v)) (_ : Field L) (_ : Algebra F L) (_ : Module.Finite F L) (y : ι → L),
      (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
        eval₂Hom (Int.castRingHom L) y q = 0) ∧
      ∀ q ∈ tests, eval₂Hom (Int.castRingHom L) y q ≠ 0 := by
  classical
  let T := ι ⊕ ↥tests
  let A := MvPolynomial T F
  let vars : ι → A := X ∘ Sum.inl
  let lift := eval₂Hom (Int.castRingHom A) vars
  let f : A →+* K := eval₂Hom (algebraMap F K) (Sum.elim x (fun q => (eval₂Hom (Int.castRingHom K) x q.val)⁻¹))
  have hf (q : MvPolynomial ι ℤ) : f (lift q) = eval₂Hom (Int.castRingHom K) x q := by
    rw [show lift q = eval₂Hom _ vars q from rfl, map_eval₂Hom]
    congr 2
    · exact Subsingleton.elim _ _
    · funext i
      exact eval₂Hom_X' _ _ _
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal (RingHom.ker f) (RingHom.ker_ne_top _)
  let L := A ⧸ P
  let : Field L := Ideal.Quotient.field P
  have : Algebra.IsIntegral F L := by
    rw [← algebraMap_isIntegral_iff]
    exact comp_C_integral_of_surjective_of_isJacobsonRing (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have : Module.Finite F L := Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨inferInstance, inferInstance⟩
  let g : A →+* L := Ideal.Quotient.mk P
  let y := g ∘ vars
  have hg (q : MvPolynomial ι ℤ) : g (lift q) = eval₂Hom (Int.castRingHom L) y q := by
    rw [show lift q = eval₂Hom _ vars q from rfl, map_eval₂Hom]
    congr 2
  have desc (a : A) (ha : f a = 0) : g a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha)
  refine ⟨L, inferInstance, inferInstance, inferInstance, y, fun q hq => (hg q).symm.trans (desc _ ((hf q).trans hq)), ?_⟩
  intro q hq
  let v : A := X (Sum.inr (⟨q, hq⟩ : ↥tests))
  have h : f (lift q * v - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hf]
    change _ * (eval₂Hom (algebraMap F K) _ (X (Sum.inr (⟨q, hq⟩ : ↥tests)))) - 1 = 0
    rw [eval₂Hom_X']
    exact sub_eq_zero.mpr (mul_inv_cancel₀ (htests q hq))
  have h' := desc _ h
  rw [map_sub, map_mul, map_one, hg, sub_eq_zero] at h'
  exact left_ne_zero_of_mul (h' ▸ one_ne_zero)

/-- Specialization to a number field keeps every integral identity and the
prescribed nonvanishings of an arbitrary characteristic-zero tuple. -/
theorem exists_numberField_realization {ι : Type u} [Fintype ι]
    (K : Type*) [Field K] [CharZero K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (y : ι → L),
      (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
        eval₂Hom (Int.castRingHom L) y q = 0) ∧
      ∀ q ∈ tests, eval₂Hom (Int.castRingHom L) y q ≠ 0 := by
  obtain ⟨L, fL, _, _, y, hy, ht⟩ := exists_finiteExtension_realization ℚ K x tests htests
  exact ⟨L, fL, NumberField.of_module_finite ℚ L, y, hy, ht⟩

/-- In fixed positive characteristic, the tuple of tensor constants can be
realized over one finite field of that characteristic. -/
theorem exists_finiteField_realization {ι : Type u} [Fintype ι]
    (K : Type*) [Field K] (p : ℕ) [CharP K p] (hp : p.Prime) (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : CharP L p) (_ : Finite L) (y : ι → L),
      (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
        eval₂Hom (Int.castRingHom L) y q = 0) ∧
      ∀ q ∈ tests, eval₂Hom (Int.castRingHom L) y q ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  obtain ⟨L, fL, aL, _, y, hy, ht⟩ := exists_finiteExtension_realization (ZMod p) K x tests htests
  have hc : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  exact ⟨L, fL, hc, Module.finite_of_finite (ZMod p), y, hy, ht⟩

/-- For constants from any characteristic-zero field, both the exclusion
integer and the extension degree bound can be chosen before the prime. -/
theorem exists_fixed_constants_reduction {ι : Type u} [Fintype ι]
    (K : Type*) [Field K] [CharZero K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (d : ℤ) (k : ℕ), d ≠ 0 ∧ ∀ p : ℕ, p.Prime → (¬ (p : ℤ) ∣ d) →
      ∃ (E : Type u) (_ : Field E) (_ : CharP E p) (_ : Finite E) (x' : ι → E),
        Nat.card E ≤ p ^ k ∧
        (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
          eval₂Hom (Int.castRingHom E) x' q = 0) ∧
        ∀ q ∈ tests, eval₂Hom (Int.castRingHom E) x' q ≠ 0 := by
  obtain ⟨L, _, _, y, hy, hytests⟩ := exists_numberField_realization K x tests htests
  obtain ⟨d, hd, hred⟩ := exists_good_reduction L y tests hytests
  refine ⟨d, Module.finrank ℚ L, hd, ?_⟩
  intro p hp hpd
  obtain ⟨E, fE, cE, finE, x', hsize, heq, ht⟩ := hred p hp hpd
  exact ⟨E, fE, cE, finE, x', hsize, fun q hq => heq q (hy q hq), ht⟩

end Specialization

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0024x3
section


-- SOURCE OAI.Computability.VPVNP.GreedyBasis
section
/-!
# The isolated minimum-weight basis in the rank query

Appendix D.2 of *VP and VNP differ over every field* assigns a row or column
its one-based index as a weight. Keeping exactly the vectors that increase the
span on a left-to-right scan gives the unique minimum-weight basis. The proof
uses prefix ranks and applies over every field, also when the rank is zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RankQuery

open scoped BigOperators

private theorem prefix_weight_balance {n : ℕ} (s : Finset (Fin n)) :
    (∑ i ∈ s, (i.val + 1)) + (∑ j : Fin n, (s.filter (· ≤ j)).card) =
      s.card * (n + 1) := by
  classical
  have hcount (i : Fin n) : (∑ j : Fin n, if i ≤ j then 1 else 0) = n - i.val := by
    rw [← Finset.card_filter]
    have h : Finset.univ.filter (fun j : Fin n => i ≤ j) = Finset.Ici i := by ext; simp
    rw [h, Fin.card_Ici]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm (s := Finset.univ) (t := s)]
  simp_rw [hcount]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ s, (n + 1) := Finset.sum_congr rfl fun i _ => by have := i.isLt; omega
    _ = _ := by simp

private theorem eq_of_prefix_counts {n : ℕ} {s t : Finset (Fin n)}
    (h : ∀ j : Fin n, (s.filter (· ≤ j)).card = (t.filter (· ≤ j)).card) :
    s = t := by
  classical
  ext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hlt : s.filter (· < j) = t.filter (· < j) := by
      ext i
      by_cases hi : i < j
      · simp [hi, ih i hi]
      · simp [hi]
    have count (u : Finset (Fin n)) :
        (u.filter (· ≤ j)).card = (u.filter (· < j)).card + if j ∈ u then 1 else 0 := by
      by_cases hj : j ∈ u
      · have hu : u.filter (· ≤ j) = insert j (u.filter (· < j)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_insert]
          grind
        simp [hu, hj]
      · have hu : u.filter (· ≤ j) = u.filter (· < j) := by
          ext i
          simp only [Finset.mem_filter]
          grind
        simp [hu, hj]
    have he := h j
    rw [count s, count t, hlt] at he
    by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp_all

/-- At fixed cardinality, domination of every prefix count strictly lowers the sum of
one-based indices unless the two sets coincide. -/
theorem weight_lt_of_prefix_dominance {n r : ℕ} {S T : Set.powersetCard (Fin n) r}
    (hdom : ∀ j : Fin n, (T.val.filter (· ≤ j)).card ≤ (S.val.filter (· ≤ j)).card)
    (hne : S ≠ T) : (∑ i ∈ S.val, (i.val + 1)) < ∑ i ∈ T.val, (i.val + 1) := by
  classical
  have hstrict : ∃ j : Fin n, (T.val.filter (· ≤ j)).card < (S.val.filter (· ≤ j)).card := by
    by_contra! he
    exact hne (Subtype.ext (eq_of_prefix_counts (fun j => (he j).antisymm (hdom j))))
  obtain ⟨j, hj⟩ := hstrict
  have hsum : (∑ i : Fin n, (T.val.filter (· ≤ i)).card) <
      ∑ i : Fin n, (S.val.filter (· ≤ i)).card :=
    Finset.sum_lt_sum (fun i _ => hdom i) ⟨j, Finset.mem_univ _, hj⟩
  have hs := prefix_weight_balance S.val
  have ht := prefix_weight_balance T.val
  have hcard : S.val.card = T.val.card := S.property.trans T.property.symm
  rw [hcard] at hs
  omega

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable {n : ℕ} (v : Fin n → V)

/-- Retain a row exactly when it increases the span of its predecessors. -/
noncomputable def greedyIndices : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => v i ∉ Submodule.span K (v '' Set.Iio i))

@[simp] theorem mem_greedyIndices (i : Fin n) :
    i ∈ greedyIndices K v ↔ v i ∉ Submodule.span K (v '' Set.Iio i) := by
  classical
  simp [greedyIndices]

/-- On each prefix the retained rows form an independent spanning family. -/
theorem greedyIndices_prefix (k : ℕ) :
    LinearIndepOn K v ((greedyIndices K v : Set (Fin n)) ∩ {i | i.val < k}) ∧
      Submodule.span K (v '' ((greedyIndices K v : Set (Fin n)) ∩ {i | i.val < k})) =
        Submodule.span K (v '' {i | i.val < k}) := by
  classical
  induction k with
  | zero => simp [linearIndepOn_empty]
  | succ k ih =>
    by_cases hk : k < n
    · let j : Fin n := ⟨k, hk⟩
      have hnext : {i : Fin n | i.val < k + 1} = insert j {i | i.val < k} := by
        ext i
        change i.val < k + 1 ↔ i = j ∨ i.val < k
        simp only [Fin.ext_iff, j]
        omega
      have hprev : Set.Iio j = {i : Fin n | i.val < k} := rfl
      rw [hnext, Set.image_insert_eq]
      by_cases hj : j ∈ (greedyIndices K v : Set (Fin n))
      · have hnew := (mem_greedyIndices K v j).mp hj
        rw [hprev] at hnew
        rw [Set.inter_insert_of_mem hj, Set.image_insert_eq]
        constructor
        · apply (linearIndepOn_insert ?_).mpr
          · exact ⟨ih.1, ih.2 ▸ hnew⟩
          · exact fun h => lt_irrefl k h.2
        · rw [Submodule.span_insert, Submodule.span_insert, ih.2]
      · have hdep : v j ∈ Submodule.span K (v '' {i : Fin n | i.val < k}) := by
          by_contra hn
          exact hj ((mem_greedyIndices K v j).mpr (hprev ▸ hn))
        rw [Set.inter_insert_of_notMem hj, Submodule.span_insert_eq_span hdep]
        exact ih
    · have hsame : {i : Fin n | i.val < k + 1} = {i | i.val < k} := by
        ext i
        have hi := i.isLt
        change i.val < k + 1 ↔ i.val < k
        omega
      rwa [hsame]

theorem greedyIndices_span_prefix (k : ℕ) :
    Submodule.span K (v '' ((greedyIndices K v : Set (Fin n)) ∩ {i | i.val < k})) =
      Submodule.span K (v '' {i | i.val < k}) :=
  (greedyIndices_prefix K v k).2

theorem greedyIndices_linearIndepOn :
    LinearIndepOn K v (greedyIndices K v : Set (Fin n)) := by
  simpa using (greedyIndices_prefix K v n).1

private theorem card_eq_finrank_image (v : Fin n → V) {S : Finset (Fin n)}
    (hind : LinearIndepOn K v (S : Set (Fin n))) :
    S.card = Module.finrank K (Submodule.span K (v '' (S : Set (Fin n)))) := by
  rw [Set.image_eq_range, finrank_span_eq_card hind]
  simp

private theorem card_prefix_le (v : Fin n → V) {S T : Finset (Fin n)}
    (hS : LinearIndepOn K v (S : Set (Fin n))) (hT : LinearIndepOn K v (T : Set (Fin n)))
    (hspan : ∀ k : ℕ, Submodule.span K (v '' ((S : Set (Fin n)) ∩ {i | i.val < k})) =
      Submodule.span K (v '' {i : Fin n | i.val < k})) (j : Fin n) :
    (T.filter (· ≤ j)).card ≤ (S.filter (· ≤ j)).card := by
  let early := {i : Fin n | i.val < j.val + 1}
  have hp (B : Finset (Fin n)) : ((B.filter (· ≤ j) : Finset (Fin n)) : Set (Fin n)) =
      (B : Set (Fin n)) ∩ early := by
    ext i
    simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff, early, Set.mem_ofPred_eq]
    exact and_congr_right' (Nat.lt_succ_iff.symm : i.val ≤ j.val ↔ i.val < j.val + 1)
  rw [card_eq_finrank_image K v (hT.mono (Finset.filter_subset _ _)),
    card_eq_finrank_image K v (hS.mono (Finset.filter_subset _ _)), hp, hp, hspan]
  let := Module.Finite.span_of_finite K ((Set.toFinite early).image v)
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono Set.inter_subset_right))

/-- Among all independent rank-sized subsets, the first basis selected in index order is
uniquely of smallest total weight. Its indices span the entire family. -/
theorem exists_isolatedBasis {r : ℕ}
    (hr : r = Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ S : Set.powersetCard (Fin n) r,
      LinearIndepOn K v (S : Set (Fin n)) ∧
      Submodule.span K (v '' (S : Set (Fin n))) = Submodule.span K (Set.range v) ∧
      ∀ T : Set.powersetCard (Fin n) r, LinearIndepOn K v (T : Set (Fin n)) → S ≠ T →
        (∑ i ∈ S.val, (i.val + 1)) < ∑ i ∈ T.val, (i.val + 1) := by
  have hspan : Submodule.span K (v '' (greedyIndices K v : Set (Fin n))) =
      Submodule.span K (Set.range v) := by simpa using greedyIndices_span_prefix K v n
  have hind := greedyIndices_linearIndepOn K v
  have hcard : (greedyIndices K v).card = r := by rw [card_eq_finrank_image K v hind, hspan, hr]
  let S : Set.powersetCard (Fin n) r := Set.powersetCard.ofCard hcard
  refine ⟨S, hind, hspan, ?_⟩
  intro T hT hne
  exact weight_lt_of_prefix_dominance (card_prefix_le K v hind hT (greedyIndices_span_prefix K v)) hne

end RankQuery

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PerronSimplex
section
/-!
# Counting monomials of bounded total degree for Perron's theorem

Bound the exponent of the first input variable by `B` and the sum of the
remaining `m` exponents by `B`. Substituting polynomials of degree at most
`D` gives output monomials of total degree at most `2 * B * D`.
Dividing each output exponent by `2 * (D + 1)` places the quotients in the
simplex of degree `B`. The remainders account for at most `B` possibilities
when `B = (2 * (D + 1)) ^ m`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

/-- Exponents of the monomials of total degree at most `d` in `m` variables. -/
abbrev Simplex (m d : ℕ) := {e : Fin m → Fin (d + 1) // ∑ i, (e i).val ≤ d}

/-- Degree bound on each of the two input blocks. -/
def perronRadius (m D : ℕ) : ℕ := (2 * (D + 1)) ^ m

/-- Total degree bound on the resulting polynomial relation. -/
def perronSimplexBound (m D : ℕ) : ℕ := 2 * perronRadius m D

/-- Divide each exponent by `q`, keeping both quotient and remainder. -/
private def divideSimplex {m d B q : ℕ} (hq : 0 < q) (hd : d ≤ B * q) :
    Simplex m d ↪ Simplex m B × (Fin m → Fin q) where
  toFun e := by
    have hsum : (∑ i, (e.val i).val / q) ≤ B := by
      apply Nat.le_of_mul_le_mul_right _ hq
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun i _ ↦ Nat.div_mul_le_self (e.val i).val q).trans
        (e.prop.trans hd)
    let quotient (i : Fin m) : Fin (B + 1) := ⟨(e.val i).val / q, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((e.val j).val / q))
        (Finset.mem_univ i)).trans hsum)⟩
    exact (⟨quotient, hsum⟩, fun i ↦ ⟨(e.val i).val % q, Nat.mod_lt _ hq⟩)
  inj' := by
    intro e f h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hdiv : (e.val i).val / q = (f.val i).val / q :=
      congrArg (fun x : Simplex m B × (Fin m → Fin q) ↦ (x.1.val i).val) h
    have hmod : (e.val i).val % q = (f.val i).val % q :=
      congrArg (fun x : Simplex m B × (Fin m → Fin q) ↦ (x.2 i).val) h
    calc
      _ = (e.val i).val % q + q * ((e.val i).val / q) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [hmod, hdiv, Nat.mod_add_div]

/-- There are strictly more input monomials in the two blocks than there are
output monomials of the possible substituted degrees. -/
theorem perron_simplex_card_lt (m D : ℕ) :
    Fintype.card (Simplex m (perronSimplexBound m D * D)) <
      Fintype.card (Fin (perronRadius m D + 1) × Simplex m (perronRadius m D)) := by
  let B := perronRadius m D
  let q := 2 * (D + 1)
  have hq : 0 < q := Nat.mul_pos Nat.zero_lt_two (Nat.succ_pos D)
  have hd : perronSimplexBound m D * D ≤ B * q := by
    change 2 * B * D ≤ B * (2 * (D + 1))
    rw [Nat.mul_comm 2 B, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hle := Fintype.card_le_of_embedding (divideSimplex (m := m) hq hd)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hle ⊢
  change _ ≤ Fintype.card (Simplex m B) * B at hle
  have : Nonempty (Simplex m B) := ⟨⟨fun _ ↦ 0, by simp⟩⟩
  exact hle.trans_lt (by rw [Nat.mul_comm]; exact
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self B) Fintype.card_pos)

end RadicalCertificate

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.ScalarDescent
section


/-!
# Descent of exact polynomial computations

Section 1 of *VP and VNP differ over every field* passes from a circuit over an
arbitrary field to the same circuit topology over the algebraic closure of the prime
field. Each scalar input of the topology can first be replaced by a parameter. The
coefficients of the resulting formal output are polynomials in these parameters.
Hilbert's Nullstellensatz descends the simultaneous coefficient equations to any
algebraically closed extension of the base field.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {k F K σ υ : Type*} [Field k] [Field F] [Field K]
    [Algebra k F] [Algebra k K] [IsAlgClosed K] [Finite σ]

/-- A polynomial system in finitely many unknowns that has a solution in an extension
field of `k` has a solution in every algebraically closed extension of `k`. -/
theorem polynomialSystem_descent (S : Set (MvPolynomial σ k)) (a : σ → F)
    (ha : ∀ p ∈ S, aeval a p = 0) :
    ∃ b : σ → K, ∀ p ∈ S, aeval b p = 0 := by
  have hproper : Ideal.span S ≠ ⊤ := by
    have hle : Ideal.span S ≤ vanishingIdeal k {a} :=
      Ideal.span_le.mpr fun p hp ↦ (mem_vanishingIdeal_singleton_iff a p).mpr (ha p hp)
    exact fun h ↦ (inferInstance : (vanishingIdeal k {a}).IsPrime).ne_top <|
      top_unique (h ▸ hle)
  obtain ⟨M, hM, hSM⟩ := Ideal.exists_le_maximal (Ideal.span S) hproper
  obtain ⟨b, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
  exact ⟨b, fun p hp ↦ (mem_vanishingIdeal_singleton_iff b p).mp
    (hSM (Ideal.subset_span hp))⟩

/-- An exact specialization of a formal output polynomial over a parameter ring descends
simultaneously in all its coefficients. This applies to a circuit with any degree of
intermediate cancellation, using its scalar inputs as the parameters. -/
theorem formalOutput_descent (P : MvPolynomial υ (MvPolynomial σ k)) (f : MvPolynomial υ k)
    (a : σ → F) (ha : map (aeval a).toRingHom P = map (algebraMap k F) f) :
    ∃ b : σ → K, map (aeval b).toRingHom P = map (algebraMap k K) f := by
  let eqn (m : υ →₀ ℕ) : MvPolynomial σ k := P.coeff m - C (f.coeff m)
  obtain ⟨b, hb⟩ := polynomialSystem_descent (K := K) (Set.range eqn) a (by
    rintro _ ⟨m, rfl⟩
    have h := congrArg (fun p : MvPolynomial υ F ↦ p.coeff m) ha
    simpa [eqn, sub_eq_zero, coeff_map] using h)
  refine ⟨b, MvPolynomial.ext _ _ fun m ↦ ?_⟩
  have h := hb (eqn m) (Set.mem_range_self m)
  simpa [eqn, sub_eq_zero, coeff_map] using h

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0028
section


-- SOURCE OAI.Computability.BorderVNP.CubeBalancing
section
/-!
# Independent cell labels and cable-count variance

For Lemma 8.2, a bit contributes to a specified count when the labels on its
incident cells take specified values. Cable bits have two distinct incident cells
and incoming data bits have one. Indicators on disjoint sets of cells are independent.
This gives a second-moment bound using only the number of bits incident at a cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open scoped BigOperators
open Finset

variable {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L] [Nonempty L]

/-- The required labels at a finite set of cells. Values off that set are ignored. -/
structure Pattern (C L : Type*) where
  /-- Cells whose labels are prescribed. -/
  sites : Finset C
  /-- The prescribed label at each participating cell. -/
  value : C → L

/-- A bit's zero-or-one contribution at a given full labeling. -/
def hit (p : Pattern C L) (x : C → L) : ℝ := if ∀ c ∈ p.sites, x c = p.value c then 1 else 0

/-- Probability of hitting the specified labels under uniform independent sampling. -/
noncomputable def chance (p : Pattern C L) : ℝ := (Fintype.card L : ℝ)⁻¹ ^ p.sites.card

omit [Fintype L] [Nonempty L] in
private theorem hit_bounds (p : Pattern C L) (x : C → L) : 0 ≤ hit p x ∧ hit p x ≤ 1 := by
  unfold hit; split <;> norm_num

/-- A finite product with `k` prescribed labels has density `|L|^(-k)`. -/
theorem expect_hit (p : Pattern C L) : (𝔼 x, hit p x) = chance p := by
  classical
  let fibers (c : C) := if c ∈ p.sites then {p.value c} else (univ : Finset L)
  have mem (x : C → L) : x ∈ Fintype.piFinset fibers ↔ ∀ c ∈ p.sites, x c = p.value c := by
    rw [Fintype.mem_piFinset]
    constructor
    · intro h c hc; simpa [fibers,hc] using h c
    · intro h c; by_cases hc : c ∈ p.sites <;> simp [fibers,hc,h]
  have hcard : (Fintype.piFinset fibers).card = Fintype.card L ^ p.sitesᶜ.card := by
    rw [Fintype.card_piFinset]
    calc
      _ = ∏ c : C, (if c ∈ p.sitesᶜ then Fintype.card L else 1) := by
        apply prod_congr rfl
        intro c _; by_cases h : c ∈ p.sites <;> simp [fibers, h]
      _ = _ := by rw [Fintype.prod_ite_mem]; simp
  have htot : p.sitesᶜ.card + p.sites.card = Fintype.card C := by
    simp
  have hpos : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card]
  simp only [hit, ← mem, Fintype.sum_ite_mem, sum_const, nsmul_eq_mul, mul_one, hcard,
    Fintype.card_fun, Nat.cast_pow, chance, ← htot, pow_add, inv_pow]
  field_simp
  push_cast
  rfl

/-- Independence of two bit indicators with disjoint endpoint sets. -/
theorem expect_hit_mul (p q : Pattern C L) (hd : Disjoint p.sites q.sites) :
    (𝔼 x, hit p x * hit q x) = chance p * chance q := by
  classical
  let r : Pattern C L := ⟨p.sites ∪ q.sites, fun c ↦ if c ∈ p.sites then p.value c else q.value c⟩
  have eqh (x : C → L) : hit p x * hit q x = hit r x := by
    have hr : (∀ c ∈ r.sites, x c = r.value c) ↔
        (∀ c ∈ p.sites, x c = p.value c) ∧ (∀ c ∈ q.sites, x c = q.value c) := by
      constructor
      · intro h
        exact ⟨fun c hc ↦ by simpa [r,hc] using h c (mem_union_left _ hc),
          fun c hc ↦ by simpa [r,Finset.disjoint_right.mp hd hc] using h c (mem_union_right _ hc)⟩
      · rintro ⟨hp,hq⟩ c hc
        rcases mem_union.mp hc with h | h
        · simpa [r,h] using hp c h
        · simpa [r,Finset.disjoint_right.mp hd h] using hq c h
    simp only [hit, hr]
    split_ifs <;> simp_all
  simp_rw [eqh, expect_hit]
  simp [chance, r, Finset.card_union_of_disjoint hd, pow_add]

private theorem covariance (p q : Pattern C L) :
    (𝔼 x, (hit p x - chance p) * (hit q x - chance q)) =
      (𝔼 x, hit p x * hit q x) - chance p * chance q := by
  simp_rw [sub_mul, mul_sub]
  rw [Finset.expect_sub_distrib, Finset.expect_sub_distrib, Finset.expect_sub_distrib,
    ← Finset.expect_mul, ← Finset.mul_expect, Fintype.expect_const, expect_hit, expect_hit]
  ring

variable {E : Type*} [Fintype E]

/-- Total number of bits whose prescribed cell labels match. -/
def load (p : E → Pattern C L) (x : C → L) : ℝ := ∑ i, hit (p i) x

/-- Cable or data count variance is bounded by the number of ordered pairs of bits
that have an endpoint in common. -/
theorem variance_le_overlaps (p : E → Pattern C L) :
    (𝔼 x, (load p x - ∑ i, chance (p i)) ^ 2) ≤
      ∑ i : E, ∑ j : E, if Disjoint (p i).sites (p j).sites then (0 : ℝ) else 1 := by
  classical
  have cov (i j : E) :
      (𝔼 x, (hit (p i) x - chance (p i)) * (hit (p j) x - chance (p j))) ≤
        if Disjoint (p i).sites (p j).sites then (0 : ℝ) else 1 := by
    rw [covariance]
    by_cases hd : Disjoint (p i).sites (p j).sites
    · simp [hd, expect_hit_mul _ _ hd]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
      have h : (𝔼 x, hit (p i) x * hit (p j) x) ≤ 1 :=
        Finset.expect_le univ_nonempty fun x _ ↦
          (mul_le_of_le_one_left (hit_bounds _ _).1 (hit_bounds _ _).2).trans (hit_bounds _ _).2
      have hp : 0 ≤ chance (p i) * chance (p j) := by unfold chance; positivity
      linarith
  have expand (x : C → L) : (load p x - ∑ i, chance (p i)) ^ 2 =
      ∑ i, ∑ j, (hit (p i) x - chance (p i)) * (hit (p j) x - chance (p j)) := by
    rw [load, ← Finset.sum_sub_distrib, sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [expand]
  rw [Finset.expect_sum_comm]
  apply sum_le_sum fun i _ ↦ ?_
  rw [Finset.expect_sum_comm]
  exact sum_le_sum fun j _ ↦ cov i j

/-- A bit with at most `r` incident cells overlaps at most `r*M` bits if at
most `M` bits meet each cell. -/
theorem variance_le_incidence (p : E → Pattern C L) (r M : ℕ)
    (hr : ∀ i, (p i).sites.card ≤ r)
    (hM : ∀ c, (univ.filter (fun i ↦ c ∈ (p i).sites)).card ≤ M) :
    (𝔼 x, (load p x - ∑ i, chance (p i))^2) ≤ Fintype.card E * (r * M : ℕ) := by
  classical
  let inc (c : C) := univ.filter (fun j ↦ c ∈ (p j).sites)
  have bound (i : E) : ∑ j : E, (if Disjoint (p i).sites (p j).sites then (0:ℝ) else 1) ≤
      (r*M : ℕ) := by
    let s := (p i).sites.biUnion inc
    have eq (j : E) : (if Disjoint (p i).sites (p j).sites then (0:ℝ) else 1) =
        if j ∈ s then 1 else 0 := by
      have h : j ∈ s ↔ ¬ Disjoint (p i).sites (p j).sites := by
        simp [s,inc, Finset.not_disjoint_iff]
      by_cases h' : Disjoint (p i).sites (p j).sites <;> simp [h,h']
    simp_rw [eq, Fintype.sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_biUnion_le_card_mul (p i).sites inc M
      (fun c _ ↦ hM c)).trans (Nat.mul_le_mul_right M (hr i))
  exact (variance_le_overlaps p).trans ((sum_le_sum fun i _ ↦ bound i).trans_eq (by simp))

end Cube.Balancing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabels
section
/-!
# Balancing all ordered cable counts and incoming data counts

Lemma 8.2 obtains one common labeling by bounding the sum of squared deviations
from the uniform means. This module gives the finite quantitative statement,
including the `u = v` cable counts, with an explicit numerical sufficient condition.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open scoped BigOperators
open Finset

variable {C L E A : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L] [Nonempty L]
  [Fintype E] [Fintype A]

/-- The two endpoint prescriptions for one oriented cable bit. -/
def cable (src dst : E → C) (u v : L) (e : E) : Pattern C L :=
  ⟨{src e, dst e}, fun c ↦ if c = src e then u else v⟩

/-- The label required at the receiving cell of a single data bit. -/
def datum (recv : A → C) (u : L) (b : A) : Pattern C L := ⟨{recv b}, fun _ ↦ u⟩

/-- The sum of squared deviations over all ordered cable bins and incoming data bins. -/
noncomputable def deviation (src dst : E → C) (recv : A → C) (x : C → L) : ℝ :=
  (∑ p : L × L, (load (cable src dst p.1 p.2) x -
    Fintype.card E/(Fintype.card L : ℝ)^2)^2) +
    ∑ u : L, (load (datum recv u) x - Fintype.card A/(Fintype.card L : ℝ))^2

/-- Any labeling whose total deviation is at most the uniform mean meets all bin bounds. -/
theorem balanced_of_le_mean (src dst : E → C) (recv : A → C) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e)
    (hcable : (Fintype.card E : ℝ) ≤ 2*W) (hdata : (Fintype.card A : ℝ) ≤ W)
    (hE : ∀ c, (univ.filter (fun e ↦ c ∈ ({src e,dst e} : Finset C))).card ≤ M)
    (hA : ∀ c, (univ.filter (fun b ↦ c = recv b)).card ≤ M)
    (hbudget : (Fintype.card L : ℝ)^2 * (4*W*M) + Fintype.card L * (W*M) ≤
      (W / (Fintype.card L : ℝ)^2)^2) (x : C → L)
    (hchoice : deviation src dst recv x ≤ 𝔼 y : C → L, deviation src dst recv y) :
      (∀ u v, load (cable src dst u v) x ≤ 4*W/(Fintype.card L : ℝ)^2) ∧
      (∀ u, load (datum recv u) x ≤ 4*W/Fintype.card L) := by
  classical
  let Z : ℝ := Fintype.card L
  have hZ : 1 ≤ Z := by
    change (1 : ℝ) ≤ Fintype.card L
    exact_mod_cast (show 1 ≤ Fintype.card L from Fintype.card_pos)
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ
  have hW : 0 ≤ W := (Nat.cast_nonneg _).trans hdata
  let μ := (Fintype.card E : ℝ) / Z^2
  let ν := (Fintype.card A : ℝ) / Z
  let cvar (p : L × L) (x : C → L) := (load (cable src dst p.1 p.2) x - μ)^2
  let dvar (u : L) (x : C → L) := (load (datum recv u) x - ν)^2
  have hcp (u v : L) : (∑ e : E, chance (cable src dst u v e)) = μ := by
    simp [chance, cable, Finset.card_pair (hne _), μ, Z, div_eq_mul_inv, inv_pow]
  have hdp (u : L) : (∑ b : A, chance (datum recv u b)) = ν := by
    simp [chance, datum, ν, Z, div_eq_mul_inv]
  have cableBound (p : L × L) : (𝔼 x, cvar p x) ≤ 4*W*M := by
    have h := variance_le_incidence (cable src dst p.1 p.2) 2 M
      (fun e ↦ (Finset.card_pair (hne e)).le) hE
    rw [hcp] at h
    change (𝔼 x, cvar p x) ≤ _
    apply h.trans
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hcable (Nat.cast_nonneg M)]
  have dataBound (u : L) : (𝔼 x, dvar u x) ≤ W*M := by
    have h := variance_le_incidence (datum recv u) 1 M (by simp [datum])
      (fun c ↦ by simpa only [datum, Finset.mem_singleton] using hA c)
    rw [hdp] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_right hdata (Nat.cast_nonneg M))
  let dev (x : C → L) := (∑ p : L × L, cvar p x) + ∑ u : L, dvar u x
  have meanBound : (𝔼 x, dev x) ≤ (W / Z^2)^2 := by
    unfold dev
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm, Finset.expect_sum_comm]
    apply (add_le_add (sum_le_sum fun p _ ↦ cableBound p) (sum_le_sum fun u _ ↦ dataBound u)).trans
    simpa [Z, sq, mul_assoc] using hbudget
  have hx : dev x ≤ (W / Z^2)^2 := hchoice.trans meanBound
  have cnon p : 0 ≤ cvar p x := sq_nonneg _
  have dnon u : 0 ≤ dvar u x := sq_nonneg _
  have csum := Finset.sum_nonneg (s := univ) fun i _ ↦ cnon i
  have dsum := Finset.sum_nonneg (s := univ) fun i _ ↦ dnon i
  have slack : 0 ≤ W/Z^2 := div_nonneg hW (sq_nonneg _)
  have one (z m : ℝ) (h : (z-m)^2 ≤ (W/Z^2)^2) : z ≤ m + W/Z^2 := by
    have ha : |z-m| ≤ W/Z^2 := (sq_le_sq₀ (abs_nonneg _) slack).mp (by simpa using h)
    linarith only [(le_abs_self _).trans ha]
  have hzle : W/Z^2 ≤ W/Z :=
    div_le_div_of_nonneg_left hW hZpos (by nlinarith only [sq_nonneg (Z-1), hZ])
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · have hb := Finset.single_le_sum (fun p _ ↦ cnon p) (Finset.mem_univ (u,v))
    have hs : cvar (u,v) x ≤ (W/Z^2)^2 := (hb.trans (le_add_of_nonneg_right dsum)).trans hx
    have hm := div_le_div_of_nonneg_right hcable (sq_nonneg Z)
    change _ ≤ 4*W/Z^2
    have hl := one _ μ hs
    dsimp only [μ] at hl
    rw [mul_div_assoc] at hm ⊢
    linarith only [hl, hm, slack]
  · have hb := Finset.single_le_sum (fun j _ ↦ dnon j) (Finset.mem_univ u)
    have hs : dvar u x ≤ (W/Z^2)^2 := (hb.trans (le_add_of_nonneg_left csum)).trans hx
    have hm := div_le_div_of_nonneg_right hdata hZpos.le
    change _ ≤ 4*W/Z
    have hl := one _ ν hs
    dsimp only [ν] at hl
    rw [mul_div_assoc]
    linarith only [hl, hm, hzle, div_nonneg hW hZpos.le]

/-- One common labeling meets all the cable and incoming-data bounds. The final
numeric hypothesis states that the second-moment estimate fits within the squared
slack `(W/Z²)²`, where `Z` is the number of labels. -/
theorem exists_balanced_labels (src dst : E → C) (recv : A → C) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e)
    (hcable : (Fintype.card E : ℝ) ≤ 2*W) (hdata : (Fintype.card A : ℝ) ≤ W)
    (hE : ∀ c, (univ.filter (fun e ↦ c ∈ ({src e,dst e} : Finset C))).card ≤ M)
    (hA : ∀ c, (univ.filter (fun b ↦ c = recv b)).card ≤ M)
    (hbudget : (Fintype.card L : ℝ)^2 * (4*W*M) + Fintype.card L * (W*M) ≤
      (W / (Fintype.card L : ℝ)^2)^2) :
    ∃ x : C → L,
      (∀ u v, load (cable src dst u v) x ≤ 4*W/(Fintype.card L : ℝ)^2) ∧
      (∀ u, load (datum recv u) x ≤ 4*W/Fintype.card L) := by
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_expect_le (f := deviation (L := L) src dst recv)
    univ_nonempty le_rfl
  exact ⟨x, balanced_of_le_mean src dst recv W M hne hcable hdata hE hA hbudget x hx⟩

end Cube.Balancing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeConditioning
section
/-!
# Conditional scores of cable and data counts

Fixing labels one cell at a time uses conditional means and covariances. A
pattern's mean reads only its own endpoint labels. A pair covariance vanishes
unless the two supports overlap, even after conditioning. Thus the conditional
score for a count has exactly the local records described in Section 8.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L] [Nonempty L]

/-- Keep the labels of the fixed cells and assign the free cells using `y`. -/
def fill (s : Finset C) (x y : C → L) (c : C) : L := if c ∈ s then x c else y c

/-- Conditional probability of a bit-pattern given labels on a fixed set. -/
noncomputable def pinnedChance (p : Pattern C L) (s : Finset C) (x : C → L) : ℝ :=
  if ∀ c ∈ p.sites ∩ s, x c = p.value c then
    (Fintype.card L : ℝ)⁻¹ ^ (p.sites \ s).card else 0

private def freePart (p : Pattern C L) (s : Finset C) : Pattern C L :=
  ⟨p.sites \ s, p.value⟩

omit [Fintype L] [Nonempty L] in
private theorem split_hit (p : Pattern C L) (s : Finset C) (x y : C → L) :
    hit p (fill s x y) =
      if ∀ c ∈ p.sites ∩ s, x c = p.value c then hit (freePart p s) y else 0 := by
  have iff : (∀ c ∈ p.sites, fill s x y c = p.value c) ↔
      (∀ c ∈ p.sites ∩ s, x c = p.value c) ∧ (∀ c ∈ p.sites \ s, y c = p.value c) := by
    constructor
    · intro h
      exact ⟨fun c hc ↦ by simpa [fill,(mem_inter.mp hc).2] using h c (mem_inter.mp hc).1,
        fun c hc ↦ by simpa [fill,(mem_sdiff.mp hc).2] using h c (mem_sdiff.mp hc).1⟩
    · rintro ⟨h₁,h₂⟩ c hc
      by_cases hs : c ∈ s
      · simpa [fill,hs] using h₁ c (mem_inter.mpr ⟨hc,hs⟩)
      · simpa [fill,hs] using h₂ c (mem_sdiff.mpr ⟨hc,hs⟩)
  simp only [hit, freePart, iff]; split_ifs <;> simp_all

/-- The conditional mean uses only the pattern's own cell labels and the
number of them still unfixed. -/
theorem expect_pinned_hit (p : Pattern C L) (s : Finset C) (x : C → L) :
    (𝔼 y, hit p (fill s x y)) = pinnedChance p s x := by
  simp_rw [split_hit]
  by_cases h : ∀ c ∈ p.sites ∩ s, x c = p.value c
  · simp only [pinnedChance,ite_eq_left h,expect_hit,chance,freePart]
  · simp only [pinnedChance,ite_eq_right h,Fintype.expect_const]

def combine (p q : Pattern C L) : Pattern C L :=
  ⟨p.sites ∪ q.sites, fun c ↦ if c ∈ p.sites then p.value c else q.value c⟩

/-- Conditional joint probability for a pair of bit-patterns. -/
noncomputable def jointChance (p q : Pattern C L) (s : Finset C) (x : C → L) : ℝ :=
  if ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c then pinnedChance (combine p q) s x else 0

omit [Fintype L] [Nonempty L] in
private theorem combined_hit (p q : Pattern C L) (y : C → L) :
    hit p y * hit q y =
      if ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c then hit (combine p q) y else 0 := by
  by_cases hc : ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c
  · have iff : (∀ c ∈ (combine p q).sites, y c = (combine p q).value c) ↔
        (∀ c ∈ p.sites, y c = p.value c) ∧ (∀ c ∈ q.sites, y c = q.value c) := by
      constructor
      · intro h
        refine ⟨fun c hcp ↦ by simpa [combine,hcp] using h c (mem_union_left _ hcp), ?_⟩
        intro c hcq
        by_cases hcp : c ∈ p.sites
        · simpa [combine,hcp,hc c (mem_inter.mpr ⟨hcp,hcq⟩)] using h c (mem_union_right _ hcq)
        · simpa [combine,hcp] using h c (mem_union_right _ hcq)
      · rintro ⟨hp,hq⟩ c h
        by_cases hcp : c ∈ p.sites
        · simpa [combine,hcp] using hp c hcp
        · simpa [combine,hcp] using hq c ((mem_union.mp h).resolve_left hcp)
    simp only [hit, iff]; split_ifs <;> simp_all
  · simp only [hc, ↓reduceIte, hit]
    split_ifs with hp hq
    · exact (hc (fun c h ↦ (hp c (mem_inter.mp h).1).symm.trans (hq c (mem_inter.mp h).2))).elim
    all_goals simp

/-- The joint conditional mean reads only the union of the two endpoint sets. -/
theorem expect_pinned_product (p q : Pattern C L) (s : Finset C) (x : C → L) :
    (𝔼 y, hit p (fill s x y) * hit q (fill s x y)) = jointChance p q s x := by
  simp_rw [combined_hit]
  by_cases hc : ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c
  · simp only [jointChance,ite_eq_left hc,expect_pinned_hit]
  · simp only [jointChance,ite_eq_right hc,Fintype.expect_const]

/-- After conditioning on fixed cell labels, patterns with disjoint endpoint sets
still have zero covariance. -/
theorem pinned_independent (p q : Pattern C L) (s : Finset C) (x : C → L)
    (hd : Disjoint p.sites q.sites) :
    jointChance p q s x = pinnedChance p s x * pinnedChance q s x := by
  rw [← expect_pinned_product]
  simp_rw [split_hit]
  have hfree : Disjoint (freePart p s).sites (freePart q s).sites :=
    hd.mono sdiff_subset sdiff_subset
  by_cases hp : ∀ c ∈ p.sites ∩ s, x c = p.value c <;>
    by_cases hq : ∀ c ∈ q.sites ∩ s, x c = q.value c <;>
      unfold pinnedChance
  · simp only [ite_eq_left hp,ite_eq_left hq]
    exact expect_hit_mul _ _ hfree
  · simp only [ite_eq_right hq,mul_zero,Fintype.expect_const]
  · simp only [ite_eq_right hp,zero_mul,Fintype.expect_const]
  · simp only [ite_eq_right hp,zero_mul,Fintype.expect_const]

variable {E : Type*} [Fintype E]

/-- The conditional squared deviation uses the squared mean shift and one covariance
per ordered pair of descriptors sharing a cell. The widths are the multiplicities
of cable or data bits represented by each descriptor. -/
theorem sparse_conditional_score (p : E → Pattern C L) (w : E → ℝ) (m : ℝ)
    (s : Finset C) (x : C → L) :
    (𝔼 y, ((∑ i, w i * hit (p i) (fill s x y)) - m)^2) =
      ((∑ i, w i * pinnedChance (p i) s x) - m)^2 +
      ∑ i, ∑ j with ¬ Disjoint (p i).sites (p j).sites,
        w i * w j * (jointChance (p i) (p j) s x - pinnedChance (p i) s x * pinnedChance (p j) s x) := by
  let X (i : E) (y : C → L) := w i * hit (p i) (fill s x y)
  let M (i : E) := w i * pinnedChance (p i) s x
  have hx (i : E) : (𝔼 y, X i y) = M i := by
    dsimp [X,M]; rw [← Finset.mul_expect, expect_pinned_hit]
  have hp (i j : E) : (𝔼 y, X i y * X j y) = w i * w j * jointChance (p i) (p j) s x := by
    simp only [X, mul_mul_mul_comm (w i) _ (w j)]
    rw [← Finset.mul_expect, expect_pinned_product]
  have hm : (𝔼 y, ∑ i, X i y) = ∑ i, M i := by rw [Finset.expect_sum_comm]; simp only [hx]
  have hsq : (𝔼 y, (∑ i, X i y)^2) = ∑ i, ∑ j, w i*w j*jointChance (p i) (p j) s x := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.expect_sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.expect_sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by simpa only [mul_comm (X i _) (X j _)] using hp i j
  have localRow (i : E) :
      (∑ j with ¬ Disjoint (p i).sites (p j).sites, w i*w j *
        (jointChance (p i) (p j) s x - pinnedChance (p i) s x * pinnedChance (p j) s x)) =
      (∑ j, w i*w j * jointChance (p i) (p j) s x) - M i * ∑ j, M j := by
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    by_cases h : Disjoint (p i).sites (p j).sites
    · simp [h,M,pinned_independent _ _ _ _ h]; ring
    · simp [h,M]; ring
  change (𝔼 y, ((∑ i, X i y)-m)^2) = ((∑ i, M i)-m)^2 + _
  simp_rw [localRow]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp_rw [sub_sq]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, Fintype.expect_const,
    ← Finset.expect_mul, ← Finset.mul_expect, hm, hsq]
  ring

end Cube.Balancing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGreedy
section
/-!
# Deterministic minimization of conditional label scores

Section 8.1 fixes the labels in a public order, breaking ties by label order.
An explicit finite minimum and the tower identity for one uniform coordinate
show that the completed labeling costs at most the initial mean. The conditional
scores for cable and data bins are the sparse expressions in `CubeConditioning`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- Find the first minimum by scanning the finite indices in their natural order. -/
def firstMinimum {β : Type*} [LinearOrder β] {n : ℕ} (f : Fin (n+1) → β) : Fin (n+1) :=
  ((List.finRange (n+1)).argmin f).getD 0

/-- The result of the scan has value no greater than any other index. -/
theorem firstMinimum_le {β : Type*} [LinearOrder β] {n : ℕ} (f : Fin (n+1) → β)
    (i : Fin (n+1)) : f (firstMinimum f) ≤ f i := by
  cases h : (List.finRange (n+1)).argmin f with
  | none =>
    have hm := List.mem_finRange i
    rw [List.argmin_eq_none.mp h] at hm
    contradiction
  | some j =>
    simpa only [firstMinimum,h,Option.getD_some] using
      List.le_of_mem_argmin (List.mem_finRange i) (show j ∈ (List.finRange (n+1)).argmin f from h)

namespace Balancing

open scoped BigOperators
open Finset

variable {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L] [Nonempty L]

/-- Conditional mean of an arbitrary score, given the current fixed labels. -/
noncomputable def conditioned (f : (C → L) → ℝ) (s : Finset C) (x : C → L) : ℝ :=
  𝔼 y, f (fill s x y)

private def coordinateSwap (c : C) : L × (C → L) ≃ (C → L) × L where
  toFun p := (Function.update p.2 c p.1,p.2 c)
  invFun p := (p.1 c,Function.update p.1 c p.2)
  left_inv p := by simp
  right_inv p := by simp

private theorem mean_product {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 p, f p) = 𝔼 a, 𝔼 b, f (a,b) := by
  simpa using Finset.expect_product univ univ f

/-- Averaging the possible values for one fresh cell recovers the parent score. -/
theorem conditioned_insert (f : (C → L) → ℝ) (s : Finset C) (x : C → L) {c : C}
    (hc : c ∉ s) : (𝔼 v, conditioned f (insert c s) (Function.update x c v)) =
      conditioned f s x := by
  let g (p : L × (C → L)) := f (fill (insert c s) (Function.update x c p.1) p.2)
  let h (p : (C → L) × L) := f (fill s x p.1)
  have same (p : L × (C → L)) : g p = h (coordinateSwap c p) := by
    apply congrArg f; funext j
    by_cases hj : j = c
    · subst j; simp [fill,coordinateSwap,hc]
    · simp [fill,coordinateSwap,hj]
  calc
    _ = 𝔼 p, g p := (mean_product g).symm
    _ = 𝔼 p, h p := Fintype.expect_equiv (coordinateSwap c) g h same
    _ = _ := by rw [mean_product]; simp only [h,Fintype.expect_const,conditioned]

/-- Fix labels in the supplied cell order, each time using the first minimizing symbol. -/
noncomputable def chooseLabels {z : ℕ} (f : (C → Fin (z+1)) → ℝ) :
    List C → Finset C → (C → Fin (z+1)) → (C → Fin (z+1))
  | [], _, x => x
  | c :: cs, s, x =>
    if c ∈ s then chooseLabels f cs s x else
      let score v := conditioned f (insert c s) (Function.update x c v)
      chooseLabels f cs (insert c s) (Function.update x c (firstMinimum score))

/-- Conditional expected cost never increases during the greedy traversal. -/
theorem chooseLabels_bound {z : ℕ} (f : (C → Fin (z+1)) → ℝ) (cs : List C)
    (s : Finset C) (x : C → Fin (z+1)) :
    conditioned f (cs.toFinset ∪ s) (chooseLabels f cs s x) ≤ conditioned f s x := by
  induction cs generalizing s x with
  | nil => simp [chooseLabels]
  | cons c cs ih =>
    by_cases hc : c ∈ s
    · have he : (c::cs).toFinset ∪ s = cs.toFinset ∪ s := by ext; simp; grind
      simpa only [chooseLabels,ite_eq_left hc,he] using ih s x
    · let score v := conditioned f (insert c s) (Function.update x c v)
      have hmean : score (firstMinimum score) ≤ 𝔼 v, score v := by
        apply Finset.le_expect univ_nonempty; exact fun v _ ↦ firstMinimum_le score v
      have hr : (𝔼 v, score v) = conditioned f s x := conditioned_insert f s x hc
      have he : (c::cs).toFinset ∪ s = cs.toFinset ∪ insert c s := by ext; simp
      rw [chooseLabels,ite_eq_right hc,he]
      exact (ih _ _).trans (hmean.trans hr.le)

/-- After every cell has been visited, the deterministic labeling's actual score
is at most the uniform mean. The initial labels are arbitrary. -/
theorem chooseLabels_le_mean {z : ℕ} (f : (C → Fin (z+1)) → ℝ) (cs : List C)
    (hcs : cs.toFinset = univ) (x : C → Fin (z+1)) :
    f (chooseLabels f cs ∅ x) ≤ 𝔼 y, f y := by
  have h := chooseLabels_bound f cs ∅ x
  have all (x y : C → Fin (z+1)) : fill univ x y = x := by ext; simp [fill]
  have none (x y : C → Fin (z+1)) : fill ∅ x y = y := by ext; simp [fill]
  simpa [hcs,conditioned,all,none,Fintype.expect_const] using h

end Balancing
end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeSparseRecords
section
/-!
# Endpoint indexing for conditional-expectation records

In Section 8.1 the public computation processes compressed cable descriptors with
widths. Each covariance record concerns two descriptors sharing a cell and is
indexed at the at most three cells in their union. Fixing a different cell has
no effect on that record. Counting visits to these indices bounds the total work
over the traversal, without expanding the cable widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C L E : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L]
  [Nonempty L] [Fintype E] [DecidableEq E]

/-- The list of descriptors touching a cell, before any labels have been fixed. -/
def incident (sites : E → Finset C) (c : C) := univ.filter fun i ↦ c ∈ sites i

/-- Ordered covariance records. A descriptor also has its own self-pair record. -/
def overlapRecords (sites : E → Finset C) : Finset (E × E) :=
  univ.filter fun p ↦ ¬ Disjoint (sites p.1) (sites p.2)

/-- Listing pairs in each incidence list gives a quadratic bound in the maximum
number of descriptors at a single cell. -/
theorem overlapRecords_card (sites : E → Finset C) {M : ℕ}
    (hM : ∀ c, (incident sites c).card ≤ M) :
    (overlapRecords sites).card ≤ Fintype.card C * M^2 := by
  let lists (c : C) := (incident sites c) ×ˢ (incident sites c)
  have cover : overlapRecords sites = univ.biUnion lists := by
    ext p; simp [overlapRecords,lists,incident,Finset.not_disjoint_iff]
  rw [cover]
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _c : C, M^2 := Finset.sum_le_sum fun c _ ↦ by
      simp only [lists,Finset.card_product,sq]; exact Nat.mul_le_mul (hM c) (hM c)
    _ = _ := by simp

/-- Total indexed covariance visits over the entire traversal. This counts a
record once for each of its endpoint cells, even when the same pair shares two. -/
theorem overlapRecord_visits (sites : E → Finset C) {M : ℕ}
    (hM : ∀ c, (incident sites c).card ≤ M) (hr : ∀ i, (sites i).card ≤ 2) :
    (∑ c : C, ((overlapRecords sites).filter fun p ↦ c ∈ sites p.1 ∪ sites p.2).card) ≤
      3 * Fintype.card C * M^2 := by
  have support (p : E × E) (hp : p ∈ overlapRecords sites) : (sites p.1 ∪ sites p.2).card ≤ 3 := by
    have hinter : (sites p.1 ∩ sites p.2).Nonempty := by
      obtain ⟨c,hc,hc'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hp).2
      exact ⟨c,mem_inter.mpr ⟨hc,hc'⟩⟩
    have hc := Finset.card_union_add_card_inter (sites p.1) (sites p.2)
    have := hinter.card_pos
    have := hr p.1
    have := hr p.2
    omega
  calc
    _ = ∑ p ∈ overlapRecords sites, (sites p.1 ∪ sites p.2).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      simp only [Fintype.sum_ite_mem,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    _ ≤ ∑ _p ∈ overlapRecords sites, 3 := Finset.sum_le_sum support
    _ ≤ _ := by
      rw [Finset.sum_const,smul_eq_mul]
      calc
        _ ≤ (Fintype.card C * M^2) * 3 := Nat.mul_le_mul_right _ (overlapRecords_card _ hM)
        _ = _ := by ring

omit [Nonempty L] in
/-- An unaffected descriptor keeps its exact pinned chance during a trial assignment. -/
theorem pinnedChance_unchanged (p : Pattern C L) (s : Finset C) (x : C → L)
    (c : C) (hc : c ∉ p.sites) (v : L) :
    pinnedChance p (insert c s) (Function.update x c v) = pinnedChance p s x := by
  have hsites : p.sites ∩ insert c s = p.sites ∩ s := by ext; simp; grind
  have condition : (∀ i ∈ p.sites ∩ s, Function.update x c v i = p.value i) ↔
      ∀ i ∈ p.sites ∩ s, x i = p.value i := by
    have eq (i : C) (hi : i ∈ p.sites ∩ s) : Function.update x c v i = x i :=
      Function.update_of_ne (show i ≠ c from fun h ↦ hc (h ▸ (mem_inter.mp hi).1)) _ _
    exact ⟨fun h i hi ↦ (eq i hi).symm.trans (h i hi), fun h i hi ↦ (eq i hi).trans (h i hi)⟩
  simp only [pinnedChance,hsites,condition,Finset.sdiff_insert_of_notMem hc]

omit [Nonempty L] in
/-- A covariance is unchanged at every cell outside the union of its two supports. -/
theorem covariance_unchanged (p q : Pattern C L) (s : Finset C) (x : C → L)
    (c : C) (hc : c ∉ p.sites ∪ q.sites) (v : L) :
    jointChance p q (insert c s) (Function.update x c v) -
      pinnedChance p (insert c s) (Function.update x c v) *
      pinnedChance q (insert c s) (Function.update x c v) =
    jointChance p q s x - pinnedChance p s x * pinnedChance q s x := by
  rw [pinnedChance_unchanged p s x c (fun h ↦ hc (mem_union_left _ h)) v,
    pinnedChance_unchanged q s x c (fun h ↦ hc (mem_union_right _ h)) v]
  unfold jointChance
  split
  · rw [pinnedChance_unchanged _ s x c hc v]
  · rfl

end Cube.Balancing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeFirstMinimum
section
/-! # The exact public tie rule for finite coordinate and team scans

The public scan orders finite indices numerically and changes the incumbent
only for a strict improvement. The returned index is smaller than every other
index with the same minimum value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

variable {β : Type*} [LinearOrder β] {n : ℕ}

/-- Characterization of the index returned by the public first-minimum scan,
including ties and a singleton search range. -/
theorem firstMinimum_eq_iff (f : Fin (n+1) → β) (i : Fin (n+1)) :
    firstMinimum f = i ↔ (∀ j, f i ≤ f j) ∧ ∀ j, f j ≤ f i → i ≤ j := by
  have hsome : (List.finRange (n+1)).argmin f ≠ none := by
    intro hn
    have hm := List.mem_finRange i
    rw [List.argmin_eq_none.mp hn] at hm
    contradiction
  have he : firstMinimum f = i ↔ (List.finRange (n+1)).argmin f = some i := by
    unfold firstMinimum
    cases h : (List.finRange (n+1)).argmin f <;> simp_all
  rw [he, List.argmin_eq_some_iff]
  simp only [List.mem_finRange, List.idxOf_finRange, true_implies, true_and]
  rfl

/-- Checking strict improvements before the advertised index and ordinary
minimality afterwards is equivalent to checking the exact first minimizer. -/
theorem firstMinimum_eq_iff_scan (f : Fin (n+1) → β) (i : Fin (n+1)) :
    firstMinimum f = i ↔ (∀ j < i, f i < f j) ∧ ∀ j, i < j → f i ≤ f j := by
  rw [firstMinimum_eq_iff]
  constructor
  · rintro ⟨h,hfirst⟩
    exact ⟨fun j hj => lt_of_not_ge fun hz => hj.not_ge (hfirst j hz), fun j _ => h j⟩
  · rintro ⟨hleft,hright⟩
    constructor
    · intro j
      rcases lt_trichotomy j i with h|rfl|h
      · exact (hleft j h).le
      · rfl
      · exact hright j h
    · intro j hj
      exact le_of_not_gt fun h => (hleft j h).not_ge hj

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeDeclaration
section
/-!
# Uniqueness of the pair-length declaration

Given the selectors in Section 8.2, the label-pair row of each packet or singleton
depends on the chosen grouping coordinate. Its contributions to all coordinate cuts
are independent of that choice. Summing rows therefore recovers the same global cut
vector for every proposed grouping, forcing the least minimizing coordinate and then
each individual row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

variable {E R : Type*} [Fintype E] [Fintype R] [DecidableEq R] {n : ℕ}

/-- Pair subtotals with rows defined by the proposed coordinate. The row type
can, in particular, be the unordered pairs of alphabet symbols including repetitions. -/
def subtotals (row : Fin (n+1) → E → R) (cross : E → Fin (n+1) → ℕ)
    (i : Fin (n+1)) (r : R) (j : Fin (n+1)) :=
  ∑ e : E, if row i e = r then cross e j else 0

/-- Every packet and singleton contributes to exactly one row. -/
theorem sum_subtotals (row : Fin (n+1) → E → R) (cross : E → Fin (n+1) → ℕ)
    (i j : Fin (n+1)) : ∑ r : R, subtotals row cross i r j = ∑ e, cross e j := by
  unfold subtotals
  rw [Finset.sum_comm]
  simp

/-- A passing declaration satisfies every local row check and the public least-minimizer rule. -/
def passes (row : Fin (n+1) → E → R) (cross : E → Fin (n+1) → ℕ)
    (decl : Fin (n+1) × (R → Fin (n+1) → ℕ)) : Prop :=
  (∀ r j, decl.2 r j = subtotals row cross decl.1 r j) ∧
    decl.1 = firstMinimum (fun j ↦ ∑ r, decl.2 r j)

/-- Each tuple of valid selectors has exactly one passing coordinate and length declaration. -/
theorem existsUnique_declaration (row : Fin (n+1) → E → R) (cross : E → Fin (n+1) → ℕ) :
    ∃! decl, passes row cross decl := by
  let i := firstMinimum (fun j ↦ ∑ e, cross e j)
  refine ⟨(i,subtotals row cross i), ⟨fun _ _ ↦ rfl, ?_⟩, ?_⟩
  · simp only [sum_subtotals,i]
  · rintro ⟨k,rows⟩ ⟨hrows,hk⟩
    change (∀ r j, rows r j = subtotals row cross k r j) at hrows
    change k = firstMinimum (fun j ↦ ∑ r, rows r j) at hk
    simp_rw [hrows,sum_subtotals] at hk
    exact Prod.ext hk (by ext r j; exact (hrows r j).trans (by rw [hk]))

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelChoice
section
/-!
# Deterministically balanced cell labels

The public greedy choice of labels realizes Lemma 8.2's two simultaneous budgets.
The statement works for any supplied visiting order covering the cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [Fintype A]

/-- The specific greedy output obeys the cable and incoming-data bounds simultaneously. -/
theorem chosen_labels_balanced (z : ℕ) (src dst : E → C) (recv : A → C)
    (cs : List C) (hcs : cs.toFinset = univ) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e)
    (hcable : (Fintype.card E : ℝ) ≤ 2*W) (hdata : (Fintype.card A : ℝ) ≤ W)
    (hE : ∀ c, (univ.filter (fun e ↦ c ∈ ({src e,dst e} : Finset C))).card ≤ M)
    (hA : ∀ c, (univ.filter (fun b ↦ c = recv b)).card ≤ M)
    (hbudget : (z+1 : ℝ)^2 * (4*W*M) + (z+1) * (W*M) ≤ (W / (z+1 : ℝ)^2)^2) :
    let x := chooseLabels (deviation (L := Fin (z+1)) src dst recv) cs ∅ (fun _ ↦ 0)
    (∀ u v, load (cable src dst u v) x ≤ 4*W/(z+1 : ℝ)^2) ∧
      ∀ u, load (datum recv u) x ≤ 4*W/(z+1 : ℝ) := by
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    balanced_of_le_mean (L := Fin (z+1)) src dst recv W M hne hcable hdata hE hA
      (by simpa using hbudget) _ (chooseLabels_le_mean _ cs hcs (fun _ ↦ 0))

end Cube.Balancing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeams
section
/-!
# Greedy assignment of symbol groups to teams

Section 8.2 assigns each group to a team of minimum current weight. We implement
the first-minimum tie rule and prove that every final weight is at most the mean
total weight plus the largest group weight. Rational weights accommodate the
raw-wire charge of one millionth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- The new load vector after assigning a group to a minimum-load team. -/
def assignGroup {r : ℕ} (x : Fin (r+1) → ℚ) (w : ℚ) : Fin (r+1) → ℚ :=
  fun j ↦ x j + if j = firstMinimum x then w else 0

/-- Traverse the group weights in the declared order. -/
def assignGroups {r : ℕ} (ws : List ℚ) (x : Fin (r+1) → ℚ) : Fin (r+1) → ℚ :=
  ws.foldl assignGroup x

private theorem total_assign {r : ℕ} (x : Fin (r+1) → ℚ) (w : ℚ) :
    (∑ j, assignGroup x w j) = (∑ j, x j) + w := by
  simp [assignGroup,Finset.sum_add_distrib]

private theorem sum_nonneg (ws : List ℚ) (hw : ∀ w ∈ ws, 0 ≤ w) : 0 ≤ ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih => exact add_nonneg (hw w (by simp)) (ih (fun t ht ↦ hw t (by simp [ht])))

/-- Adding any list of nonnegative group weights preserves the bound on the
largest load above the mean. -/
theorem assignGroups_bound {r : ℕ} (ws : List ℚ) (x : Fin (r+1) → ℚ) (M : ℚ)
    (hw : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ M)
    (hx : ∀ j, x j ≤ (∑ i, x i)/(r+1) + M) (j : Fin (r+1)) :
    assignGroups ws x j ≤ ((∑ i, x i)+ws.sum)/(r+1) + M := by
  induction ws generalizing x with
  | nil => simpa [assignGroups] using hx j
  | cons w ws ih =>
    obtain ⟨h0,hM⟩ := hw w (by simp)
    have hpos : (0 : ℚ) < r+1 := by positivity
    have hmin : x (firstMinimum x) ≤ (∑ i, x i)/(r+1) := by
      apply (le_div_iff₀ hpos).mpr
      simpa [mul_comm] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ firstMinimum_le x i)
    have step (i : Fin (r+1)) : assignGroup x w i ≤ (∑ k, assignGroup x w k)/(r+1) + M := by
      rw [total_assign,add_div]
      by_cases hi : i = firstMinimum x
      · rw [assignGroup,ite_eq_left hi,hi]
        linarith only [hmin,hM,div_nonneg h0 hpos.le]
      · rw [assignGroup,ite_eq_right hi,add_zero]
        linarith only [hx i,div_nonneg h0 hpos.le]
    have ht := ih (assignGroup x w) (fun t ht ↦ hw t (by simp [ht])) step
    simpa only [assignGroups,List.foldl_cons,List.sum_cons,total_assign,add_assoc] using ht

/-- Starting with empty teams, all final weights are at most the mean plus the
maximum admissible group weight. -/
theorem assigned_weight_le {r : ℕ} (ws : List ℚ) (M : ℚ) (hM : 0 ≤ M)
    (hw : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ M) (i : Fin (r+1)) :
    assignGroups ws (fun _ ↦ 0) i ≤ ws.sum/(r+1) + M := by
  simpa using assignGroups_bound ws (fun _ : Fin (r+1) ↦ 0) M hw (by simpa using hM) i

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScoreUpdates
section
/-!
# Updating the balancing score from incident descriptors

A trial label changes only the mean records touching that cell and the covariance
records indexed at it. One can consequently keep two running values per bin and
obtain the exact next score from the local lists. All arithmetic in the public
update is rational, including for the original integer cable widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C L E : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L]
  [Fintype E] [DecidableEq E]

/-- Rational mean of one bit-pattern after pinning a partial labeling. -/
def probability (p : Pattern C L) (s : Finset C) (x : C → L) : ℚ :=
  if ∀ c ∈ p.sites ∩ s, x c = p.value c then
    (Fintype.card L : ℚ)⁻¹ ^ (p.sites \ s).card else 0

/-- Rational joint mean for two bit-patterns. -/
def joint (p q : Pattern C L) (s : Finset C) (x : C → L) : ℚ :=
  if ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c then
    probability ⟨p.sites ∪ q.sites, fun c ↦ if c ∈ p.sites then p.value c else q.value c⟩ s x
  else 0

/-- Rational public arithmetic gives the exact real conditional mean. -/
theorem probability_cast (p : Pattern C L) (s : Finset C) (x : C → L) :
    (probability p s x : ℝ) = pinnedChance p s x := by
  unfold probability pinnedChance
  split <;> simp

/-- Rational joint means give the actual real conditional joint means. -/
theorem joint_cast (p q : Pattern C L) (s : Finset C) (x : C → L) :
    (joint p q s x : ℝ) = jointChance p q s x := by
  unfold joint jointChance
  split
  · exact probability_cast _ _ _
  · norm_num

/-- One compressed mean record with rational multiplicity. -/
def meanRecord (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L) (e : E) :=
  w e * probability (p e) s x

/-- One covariance record for an ordered pair of compressed descriptors. -/
def covRecord (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L) (e : E × E) :=
  w e.1*w e.2*(joint (p e.1) (p e.2) s x -
    probability (p e.1) s x * probability (p e.2) s x)

/-- The mean and variance values maintained for one label bin. -/
def moments (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L) : ℚ × ℚ :=
  (∑ e, meanRecord p w s x e, ∑ e ∈ overlapRecords (fun i ↦ (p i).sites), covRecord p w s x e)

/-- Exact squared-deviation score from the two cached rational values. -/
def score (m : ℚ) (v : ℚ × ℚ) := (v.1-m)^2 + v.2

omit [DecidableEq E] in
/-- The cached rational score equals the conditional mean of the squared deviation. -/
theorem score_cast [Nonempty L] (p : E → Pattern C L) (w : E → ℚ) (m : ℚ)
    (s : Finset C) (x : C → L) :
    (score m (moments p w s x) : ℝ) =
      𝔼 y, ((∑ e, (w e : ℝ)*hit (p e) (fill s x y))-(m:ℝ))^2 := by
  rw [sparse_conditional_score]
  simp only [score,moments,meanRecord,covRecord,overlapRecords,Finset.sum_filter]
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_pow,Rat.cast_sum,Rat.cast_mul,apply_ite Rat.cast,
    Rat.cast_zero,joint_cast,probability_cast,Fintype.sum_prod_type]

private theorem sum_update {T : Type*} [DecidableEq T] (I J : Finset T) (hJ : J ⊆ I)
    (f g : T → ℚ) (hout : ∀ e ∈ I, e ∉ J → f e = g e) :
    (∑ e ∈ I, f e) + ∑ e ∈ J, (g e-f e) = ∑ e ∈ I, g e := by
  rw [← Finset.sum_sdiff hJ (f := f), ← Finset.sum_sdiff hJ (f := g),
    Finset.sum_sub_distrib]
  have eq := Finset.sum_congr (s₁ := I \ J) rfl (fun e he ↦ hout e (mem_sdiff.mp he).1 (mem_sdiff.mp he).2)
  rw [eq]; ring

/-- Update the two public cached values using only incident mean and covariance
record IDs. Both lists can be constructed from the public endpoint data in advance. -/
def updateMoments (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L) (c : C) (v : L)
    (meanIDs : Finset E) (covIDs : Finset (E × E)) (old : ℚ × ℚ) : ℚ × ℚ :=
  let s' := insert c s
  let x' := Function.update x c v
  (old.1 + ∑ e ∈ meanIDs, (meanRecord p w s' x' e - meanRecord p w s x e),
    old.2 + ∑ e ∈ covIDs, (covRecord p w s' x' e - covRecord p w s x e))

/-- The public endpoint-indexed update agrees with recalculating the full moments. -/
theorem updateMoments_eq (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L)
    (c : C) (v : L) :
    let meanIDs := incident (fun e ↦ (p e).sites) c
    let covIDs := (overlapRecords (fun e ↦ (p e).sites)).filter fun e ↦
      c ∈ (p e.1).sites ∪ (p e.2).sites
    updateMoments p w s x c v meanIDs covIDs (moments p w s x) =
      moments p w (insert c s) (Function.update x c v) := by
  dsimp only [moments,updateMoments]
  apply Prod.ext
  · apply sum_update _ _ (Finset.subset_univ _)
    intro e _ h
    have hc : c ∉ (p e).sites := by simpa [incident] using h
    unfold meanRecord
    congr 1
    apply Rat.cast_injective (α := ℝ)
    rw [probability_cast,probability_cast,pinnedChance_unchanged _ _ _ _ hc]
  · apply sum_update _ _ (Finset.filter_subset _ _)
    intro e he hn
    have hc : c ∉ (p e.1).sites ∪ (p e.2).sites := fun h ↦ hn (mem_filter.mpr ⟨he,h⟩)
    unfold covRecord
    congr 1
    apply Rat.cast_injective (α := ℝ)
    push_cast
    simp only [joint_cast,probability_cast,covariance_unchanged _ _ _ _ _ hc v]

end Cube.Balancing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePublicLabels
section
/-!
# Executable rational public label choice

The public algorithm caches mean and variance for each cable or data bin.
Its inputs include lists of affected record IDs indexed by cell. A trial uses
the local updates and rational comparisons. Its output agrees with greedy
minimization of the full conditional real score.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C J E : Type*} [Fintype C] [DecidableEq C] [Fintype J] [Fintype E]
  [DecidableEq E] {z : ℕ}

/-- A compressed bin of weighted descriptors and its target mean. -/
structure Bin (C L E : Type*) where
  /-- Endpoint prescriptions for each public descriptor. -/
  pattern : E → Pattern C L
  /-- Width represented by the descriptor. -/
  weight : E → ℚ
  /-- Mean before any cells are pinned. -/
  target : ℚ

/-- Index lists for the trial update at one cell of one bin. -/
structure RecordIDs (E : Type*) where
  /-- Mean records incident to the cell. -/
  mean : Finset E
  /-- Overlapping descriptor pairs with the cell at an endpoint. -/
  covariance : Finset (E × E)

/-- The incidence lists determined by the public endpoints. -/
def index (b : Bin C (Fin (z+1)) E) (c : C) : RecordIDs E :=
  ⟨incident (fun e ↦ (b.pattern e).sites) c,
   (overlapRecords (fun e ↦ (b.pattern e).sites)).filter fun e ↦
     c ∈ (b.pattern e.1).sites ∪ (b.pattern e.2).sites⟩

/-- Full squared-deviation objective of a collection of bins. -/
noncomputable def binDeviation (bins : J → Bin C (Fin (z+1)) E) (x : C → Fin (z+1)) : ℝ :=
  ∑ j, ((∑ e, ((bins j).weight e : ℝ)*hit ((bins j).pattern e) x) - (bins j).target)^2

/-- Initial or reference moments for the bins under a partial labeling. -/
def initialMoments (bins : J → Bin C (Fin (z+1)) E) (s : Finset C) (x : C → Fin (z+1)) :=
  fun j ↦ moments (bins j).pattern (bins j).weight s x

/-- Update the entire array of bin moments from its cell-indexed lists. -/
def nextMoments (bins : J → Bin C (Fin (z+1)) E) (idx : J → C → RecordIDs E)
    (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) (old : J → ℚ × ℚ) :=
  fun j ↦ updateMoments (bins j).pattern (bins j).weight s x c v
    (idx j c).mean (idx j c).covariance (old j)

/-- Evaluate the objective from the bin moments, with exact rational arithmetic. -/
def totalScore (bins : J → Bin C (Fin (z+1)) E) (cache : J → ℚ × ℚ) : ℚ :=
  ∑ j, score (bins j).target (cache j)

/-- Execute one least-minimizer scan per fresh cell. The mathematical finite functions
`idx` are the incidence tables supplied by the public reconstruction. -/
def publicLabels (bins : J → Bin C (Fin (z+1)) E) (idx : J → C → RecordIDs E) :
    List C → Finset C → (C → Fin (z+1)) → (J → ℚ × ℚ) → (C → Fin (z+1))
  | [], _, x, _ => x
  | c :: cs, s, x, old =>
    if c ∈ s then publicLabels bins idx cs s x old else
      let trials v := nextMoments bins idx s x c v old
      let v := firstMinimum (fun t ↦ totalScore bins (trials t))
      publicLabels bins idx cs (insert c s) (Function.update x c v) (trials v)

private theorem firstMinimum_ratCast (f : Fin (z+1) → ℚ) :
    firstMinimum (fun i ↦ (f i : ℝ)) = firstMinimum f := by
  have eq (l : List (Fin (z+1))) : l.argmin (fun i ↦ (f i : ℝ)) = l.argmin f := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.argmin_cons,List.argmin_cons,ih]
      cases l.argmin f <;> simp
  exact congrArg (fun o : Option (Fin (z+1)) ↦ o.getD 0) (eq _)

omit [DecidableEq E] in
private theorem totalScore_cast (bins : J → Bin C (Fin (z+1)) E)
    (s : Finset C) (x : C → Fin (z+1)) :
    (totalScore bins (initialMoments bins s x) : ℝ) = conditioned (binDeviation bins) s x := by
  simp only [totalScore,initialMoments,Rat.cast_sum,score_cast,conditioned,binDeviation]
  rw [Finset.expect_sum_comm]

/-- The finite rational algorithm with the public incidence tables outputs
exactly the same labeling as the full conditional expectation scan. -/
theorem publicLabels_eq (bins : J → Bin C (Fin (z+1)) E)
    (cs : List C) (s : Finset C) (x : C → Fin (z+1)) :
    publicLabels bins (fun j ↦ index (bins j)) cs s x (initialMoments bins s x) =
      chooseLabels (binDeviation bins) cs s x := by
  induction cs generalizing s x with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c ∈ s
    · simpa only [publicLabels,chooseLabels,ite_eq_left hc] using ih s x
    · have upd (v : Fin (z+1)) :
          nextMoments bins (fun j ↦ index (bins j)) s x c v (initialMoments bins s x) =
            initialMoments bins (insert c s) (Function.update x c v) := by
        funext j; exact updateMoments_eq _ _ _ _ _ _
      rw [publicLabels,chooseLabels,ite_eq_right hc,ite_eq_right hc]
      simp_rw [upd]
      have eq : firstMinimum (fun v ↦ conditioned (binDeviation bins) (insert c s) (Function.update x c v)) =
          firstMinimum (fun v ↦ totalScore bins (initialMoments bins (insert c s) (Function.update x c v))) := by
        simp_rw [← totalScore_cast]; exact firstMinimum_ratCast _
      rw [eq]
      exact ih _ _

end Cube.Balancing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeCableChoice
section
/-!
# Compressed cable labels and their bitwise loads

The public label scan runs on weighted descriptors. Expanding a descriptor of width
`w` into `w` bit indicators gives the identical objective. This identifies the
executable scan's output with the labeling satisfying Lemma 8.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
  [Fintype A] [DecidableEq A] {z : ℕ}

/-- Individual bit positions of compressed public descriptors. -/
abbrev Bits {I : Type*} (w : I → ℕ) := (i : I) × Fin (w i)

/-- All ordered cable and incoming-data bins of the public label scan.
Unused descriptor kinds have zero width and empty support. -/
def labelBins (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) :
    (Fin (z+1) × Fin (z+1)) ⊕ Fin (z+1) → Bin C (Fin (z+1)) (E ⊕ A)
  | .inl (u,t) =>
    ⟨Sum.elim (cable src dst u t) (fun _ ↦ ⟨∅, fun _ ↦ u⟩),
     Sum.elim (fun e ↦ w e) (fun _ ↦ 0), Fintype.card (Bits w)/(z+1 : ℚ)^2⟩
  | .inr u =>
    ⟨Sum.elim (fun _ ↦ ⟨∅,fun _ ↦ u⟩) (datum recv u),
     Sum.elim (fun _ ↦ 0) (fun a ↦ v a), Fintype.card (Bits v)/(z+1 : ℚ)⟩

/-- Summing over individual bits of a descriptor is multiplication by its width. -/
theorem sum_bits {I : Type*} [Fintype I] (w : I → ℕ) (f : I → ℝ) :
    (∑ i : Bits w, f i.1) = ∑ i : I, (w i : ℝ)*f i := by
  rw [Fintype.sum_sigma]; simp

omit [DecidableEq E] [DecidableEq A] in
/-- The objective computed from compressed descriptors equals the true bitwise objective. -/
theorem labelBins_deviation (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) :
    binDeviation (labelBins (z := z) src dst recv w v) =
      deviation (L := Fin (z+1)) (fun b : Bits w ↦ src b.1) (fun b ↦ dst b.1)
        (fun b : Bits v ↦ recv b.1) := by
  funext x
  rw [binDeviation,deviation,Fintype.sum_sum_type]
  simp only [labelBins,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Rat.cast_natCast,
    Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero,zero_add,Rat.cast_div,Rat.cast_pow,
    Rat.cast_add,Rat.cast_one,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  congr 1
  · apply Finset.sum_congr rfl; intro p _
    rw [load]
    change ((∑ e, (w e : ℝ)*hit (cable src dst p.1 p.2 e) x)-_)^2 =
      ((∑ e : Bits w, hit (cable src dst p.1 p.2 e.1) x)-_)^2
    rw [sum_bits w (fun e ↦ hit (cable src dst p.1 p.2 e) x)]
  · apply Finset.sum_congr rfl; intro u _
    rw [load]
    change ((∑ a, (v a : ℝ)*hit (datum recv u a) x)-_)^2 =
      ((∑ a : Bits v, hit (datum recv u a.1) x)-_)^2
    rw [sum_bits v (fun a ↦ hit (datum recv u a) x)]

/-- The public executable labeling operating on weighted cable and data descriptors
meets the simultaneous bit-load bounds of Lemma 8.2. -/
theorem public_labels_balanced (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ)
    (cs : List C) (hcs : cs.toFinset = univ) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e)
    (hcable : (Fintype.card (Bits w) : ℝ) ≤ 2*W) (hdata : (Fintype.card (Bits v) : ℝ) ≤ W)
    (hE : ∀ c, (univ.filter (fun b : Bits w ↦ c ∈ ({src b.1,dst b.1} : Finset C))).card ≤ M)
    (hA : ∀ c, (univ.filter (fun b : Bits v ↦ c = recv b.1)).card ≤ M)
    (hbudget : (z+1 : ℝ)^2 * (4*W*M) + (z+1)*(W*M) ≤ (W/(z+1 : ℝ)^2)^2) :
    let bins := labelBins (z := z) src dst recv w v
    let x := publicLabels bins (fun j ↦ index (bins j)) cs ∅ (fun _ ↦ 0)
      (initialMoments bins ∅ (fun _ ↦ 0))
    (∀ u t, load (cable (fun b : Bits w ↦ src b.1) (fun b ↦ dst b.1) u t) x ≤
      4*W/(z+1 : ℝ)^2) ∧
      ∀ u, load (datum (fun b : Bits v ↦ recv b.1) u) x ≤ 4*W/(z+1 : ℝ) := by
  dsimp only
  rw [publicLabels_eq,labelBins_deviation]
  exact chosen_labels_balanced _ _ _ _ cs hcs W M (fun b ↦ hne b.1) hcable hdata hE hA hbudget

end Cube.Balancing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeMeanChoice
section
/-! # Balancing by the increments of conditional bin means

At a fresh cell choose a candidate minimizing the scalar product of its new mean loads
with the old mean loads. The scalar product of the increment with the old vector is
then nonpositive. The initial target is constant on each load group and the group totals
are conserved, so its scalar product with the increment vanishes. Each squared increment
is bounded by the squared width incident to the cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

variable {C J : Type*} [Fintype C] [DecidableEq C] [Fintype J] {z : ℕ}

/-- Scalar product on the list of cable and delivery bins. -/
def dot (x y : J → ℝ) : ℝ := ∑ j, x j * y j

/-- Squared distance of the conditional mean vector from its initial value. -/
def energy (x target : J → ℝ) : ℝ := ∑ j, (x j - target j)^2

/-- The vector of actual conditional means of the load in each bin. -/
noncomputable def mean (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C)
    (x : C → Fin (z+1)) : J → ℝ := fun j => conditioned (load j) s x

/-- Full candidate score. Subtracting the contribution of unaffected rows preserves its
least minimizer and gives the incident-row implementation. -/
noncomputable def trial (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C)
    (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) : ℝ :=
  dot (mean load s x) (mean load (insert c s) (Function.update x c v))

/-- Process cells in public order, choosing the first minimizing label at every fresh cell. -/
noncomputable def follow (load : J → (C → Fin (z+1)) → ℝ) :
    List C → Finset C → (C → Fin (z+1)) → (C → Fin (z+1))
  | [], _, x => x
  | c :: cs, s, x => if c ∈ s then follow load cs s x else
    follow load cs (insert c s) (Function.update x c (firstMinimum (trial load s x c)))

private theorem dot_expected (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C)
    (x : C → Fin (z+1)) (c : C) (hc : c ∉ s) :
    (𝔼 v, trial load s x c v) = dot (mean load s x) (mean load s x) := by
  unfold trial dot mean
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_expect, conditioned_insert _ _ _ hc]

/-- Choosing the minimum guarantees a nonpositive scalar product of the mean change with
the old loads, since averaging the candidate means gives back the old means. -/
theorem trial_le_self (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C) (x : C → Fin (z+1))
    (c : C) (hc : c ∉ s) : trial load s x c (firstMinimum (trial load s x c)) ≤
      dot (mean load s x) (mean load s x) := by
  rw [← dot_expected load s x c hc]
  exact Finset.le_expect Finset.univ_nonempty fun v _ => firstMinimum_le _ v

/-- The exact algebraic change of squared distance. -/
theorem energy_change (x y target : J → ℝ) :
    energy y target = energy x target + 2*(dot x y-dot x x) -
      2*(dot target y-dot target x) + ∑ j, (y j-x j)^2 := by
  unfold energy dot
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _; ring

/-- The candidate update increases the squared error by at most the sum of squared
per-bin incidence bounds, including when a neighboring endpoint was already fixed. -/
theorem energy_step (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C) (x : C → Fin (z+1))
    (c : C) (hc : c ∉ s) (target bound : J → ℝ)
    (conserve : ∀ v, dot target (mean load (insert c s) (Function.update x c v)) =
      dot target (mean load s x))
    (jump : ∀ v j, |mean load (insert c s) (Function.update x c v) j - mean load s x j| ≤ bound j) :
    let next := mean load (insert c s) (Function.update x c (firstMinimum (trial load s x c)))
    energy next target ≤ energy (mean load s x) target + ∑ j, (bound j)^2 := by
  intro next
  have hmin := trial_le_self load s x c hc
  change dot (mean load s x) next ≤ dot (mean load s x) (mean load s x) at hmin
  have htarget := conserve (firstMinimum (trial load s x c))
  change dot target next = _ at htarget
  have hsq : (∑ j, (next j-mean load s x j)^2) ≤ ∑ j, (bound j)^2 := by
    apply sum_le_sum
    intro j _
    have h := jump (firstMinimum (trial load s x c)) j
    change |next j-mean load s x j| ≤ bound j at h
    nlinarith only [sq_abs (next j-mean load s x j), mul_self_le_mul_self (abs_nonneg _) h]
  rw [energy_change (mean load s x) next target, htarget]
  linarith

/-- Accumulate the charges for each visited cell. Repeated names are skipped. -/
theorem follow_le (load : J → (C → Fin (z+1)) → ℝ) (cs : List C) (s : Finset C)
    (x : C → Fin (z+1)) (target : J → ℝ) (bound : C → J → ℝ)
    (conserve : ∀ s x c v, dot target (mean load (insert c s) (Function.update x c v)) =
      dot target (mean load s x))
    (jump : ∀ s x c v j, |mean load (insert c s) (Function.update x c v) j - mean load s x j| ≤ bound c j) :
    energy (mean load (cs.toFinset ∪ s) (follow load cs s x)) target ≤
      energy (mean load s x) target + (cs.map (fun c => ∑ j, (bound c j)^2)).sum := by
  induction cs generalizing s x with
  | nil => simp [follow]
  | cons c cs ih =>
    by_cases hc : c ∈ s
    · have he : (c::cs).toFinset ∪ s = cs.toFinset ∪ s := by ext; simp; grind
      rw [he, follow, ite_eq_left hc, List.map_cons, List.sum_cons]
      have hn : 0 ≤ ∑ j, (bound c j)^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      linarith only [ih s x, hn]
    · have he : (c::cs).toFinset ∪ s = cs.toFinset ∪ insert c s := by ext; simp
      rw [he, follow, ite_eq_right hc, List.map_cons, List.sum_cons]
      have h₁ := energy_step load s x c hc target (bound c) (conserve s x c) (jump s x c)
      have h₂ := ih (insert c s) (Function.update x c (firstMinimum (trial load s x c)))
      dsimp only at h₁
      linarith

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeMeanLoads
section
/-! # Conditional mean loads, endpoint incidence, and conserved totals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [Fintype A] {z : ℕ}

/-- Ordered cable bins and single-symbol data-delivery bins. -/
abbrev Bins (z : ℕ) := (Fin (z+1) × Fin (z+1)) ⊕ Fin (z+1)

/-- Load functions for the two kinds of bins, on individual cable bits and data bits. -/
def loads (src dst : E → C) (recv : A → C) : Bins z → (C → Fin (z+1)) → ℝ
  | .inl (u,v) => Balancing.load (cable src dst u v)
  | .inr u => Balancing.load (datum recv u)

/-- Uniform target in each bin, before the first cell is pinned. -/
noncomputable def target (E A : Type*) [Fintype E] [Fintype A] (z : ℕ) : Bins z → ℝ
  | .inl _ => Fintype.card E/(z+1 : ℝ)^2
  | .inr _ => Fintype.card A/(z+1 : ℝ)

/-- Width of the cables or deliveries incident to the current cell. -/
def limits (src dst : E → C) (recv : A → C) (c : C) : Bins z → ℝ
  | .inl _ => (univ.filter (fun e => c ∈ ({src e,dst e} : Finset C))).card
  | .inr _ => (univ.filter (fun a => c = recv a)).card

omit [Fintype E] in
/-- A cable between distinct cells contributes precisely to the bin of the ordered pair of
its endpoint labels, also when those labels coincide. -/
theorem cable_hit {L : Type*} [DecidableEq L] (src dst : E → C) (h : ∀ e, src e ≠ dst e)
    (x : C → L) (e : E) (u v : L) :
    hit (cable src dst u v e) x = if (x (src e),x (dst e)) = (u,v) then 1 else 0 := by
  simp [hit,cable,(h e).symm, Prod.ext_iff]

omit [Fintype A] in
/-- A delivery contributes once, in the bin of its receiving cell. -/
theorem datum_hit {L : Type*} [DecidableEq L] (recv : A → C) (x : C → L) (a : A) (u : L) :
    hit (datum recv u a) x = if x (recv a) = u then 1 else 0 := by simp [hit,datum]

private theorem totals (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e)
    (x : C → Fin (z+1)) :
    (∑ j : Fin (z+1) × Fin (z+1), loads src dst recv (.inl j) x) = Fintype.card E ∧
    (∑ j : Fin (z+1), loads src dst recv (.inr j) x) = Fintype.card A := by
  constructor
  · change (∑ j : Fin (z+1) × Fin (z+1), ∑ e, hit (cable src dst j.1 j.2 e) x) = _
    rw [sum_comm]
    simp [cable_hit src dst h]
  · change (∑ j : Fin (z+1), ∑ a, hit (datum recv j a) x) = _
    rw [sum_comm]
    simp [datum_hit]

private theorem constant_target (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e)
    (x : C → Fin (z+1)) : dot (target E A z) (fun j => loads src dst recv j x) =
      (Fintype.card E/(z+1 : ℝ)^2) * Fintype.card E + (Fintype.card A/(z+1 : ℝ))* Fintype.card A := by
  obtain ⟨he, ha⟩ := totals src dst recv h x
  rw [dot,Fintype.sum_sum_type]
  dsimp only [target]
  rw [← mul_sum, ← mul_sum, he, ha]

/-- The scalar product with the uniform target stays constant under every pinning,
because each cable still has one ordered label pair and each datum one receiving label. -/
theorem conserve (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e)
    (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    dot (target E A z) (mean (loads src dst recv) (insert c s) (Function.update x c v)) =
      dot (target E A z) (mean (loads src dst recv) s x) := by
  have fixed (s : Finset C) (x : C → Fin (z+1)) : dot (target E A z) (mean (loads src dst recv) s x) =
      (Fintype.card E/(z+1 : ℝ)^2)*Fintype.card E+(Fintype.card A/(z+1 : ℝ))*Fintype.card A := by
    unfold dot mean conditioned
    simp_rw [Finset.mul_expect]
    rw [← Finset.expect_sum_comm]
    change (𝔼 y, dot (target E A z) (fun j => loads src dst recv j (fill s x y))) = _
    simp_rw [constant_target src dst recv h]
    exact Fintype.expect_const _
  rw [fixed, fixed]

private theorem prob_bound {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L] (p : Pattern C L) (s : Finset C)
    (x : C → L) : 0 ≤ pinnedChance p s x ∧ pinnedChance p s x ≤ 1 := by
  have hz : 1 ≤ (Fintype.card L : ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card L from Fintype.card_pos)
  have hzinv : (Fintype.card L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz
  unfold pinnedChance
  split
  · exact ⟨by positivity, pow_le_one₀ (by positivity) hzinv⟩
  · norm_num

private theorem mean_count {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L] {I : Type*} [Fintype I]
    (p : I → Pattern C L) (s : Finset C) (x : C → L) :
    conditioned (Balancing.load p) s x = ∑ i, pinnedChance (p i) s x := by
  unfold conditioned Balancing.load
  rw [Finset.expect_sum_comm]; simp_rw [expect_pinned_hit]

private theorem jump_count {I : Type*} [Fintype I] (p : I → Pattern C (Fin (z+1)))
    (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    |conditioned (Balancing.load p) (insert c s) (Function.update x c v) -
      conditioned (Balancing.load p) s x| ≤ (univ.filter fun i => c ∈ (p i).sites).card := by
  classical
  rw [mean_count,mean_count,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [card_filter, Nat.cast_sum]
  apply sum_le_sum
  intro i _
  by_cases hc : c ∈ (p i).sites
  · simp only [hc,ite_true,Nat.cast_one]
    have h₁ := prob_bound (p i) (insert c s) (Function.update x c v)
    have h₂ := prob_bound (p i) s x
    rw [abs_le]; constructor <;> linarith
  · simp [hc,pinnedChance_unchanged (p i) s x c hc v]

/-- Fixing one cell changes a bin by at most the total incident width. Other cells'
already pinned labels are arbitrary. -/
theorem mean_jump (src dst : E → C) (recv : A → C) (s : Finset C) (x : C → Fin (z+1))
    (c : C) (v : Fin (z+1)) (j : Bins z) :
    |mean (loads src dst recv) (insert c s) (Function.update x c v) j -
      mean (loads src dst recv) s x j| ≤ limits src dst recv c j := by
  cases j with
  | inl j => exact jump_count (cable src dst j.1 j.2) s x c v
  | inr j => simpa [mean, loads, limits, datum] using jump_count (datum recv j) s x c v

/-- With no pinned cells, the mean vector is the uniform target, also for equal-label bins. -/
theorem mean_empty (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e) (x : C → Fin (z+1)) :
    mean (loads src dst recv) ∅ x = target E A z := by
  funext j
  cases j with
  | inl p =>
    change conditioned (Balancing.load (cable src dst p.1 p.2)) ∅ x = _
    rw [mean_count]
    simp [pinnedChance,cable,target,Finset.card_pair (h _),div_eq_mul_inv,inv_pow]
  | inr u =>
    change conditioned (Balancing.load (datum recv u)) ∅ x = _
    rw [mean_count]
    simp [pinnedChance,datum,target,div_eq_mul_inv]

/-- With every cell pinned the cached mean is exactly the actual bit load. -/
theorem mean_univ (src dst : E → C) (recv : A → C) (x : C → Fin (z+1)) :
    mean (loads src dst recv) univ x = fun j => loads src dst recv j x := by
  funext j
  have hf (y : C → Fin (z+1)) : fill univ x y = x := by funext c; simp [fill]
  simp [mean,conditioned,hf]

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeMeanFactors
section
/-! # Integer numerators for conditioned cable and delivery records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

variable {C : Type*} [DecidableEq C] {z : ℕ}

/-- A single endpoint has probability numerator one while free and zero or the full
denominator after its label is pinned. -/
def factor (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) : ℕ :=
  if c ∈ s then if x c = v then z+1 else 0 else 1

/-- The endpoint numerator fits the common one-symbol denominator. -/
theorem factor_le (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    factor s x c v ≤ z+1 := by unfold factor; split_ifs <;> omega

/-- Fixing an unrelated cell leaves this endpoint's probability unchanged. -/
theorem factor_unaffected (s : Finset C) (x : C → Fin (z+1)) (c k : C) (v t : Fin (z+1)) (hk : k ≠ c) :
    factor (insert c s) (Function.update x c v) k t = factor s x k t := by simp [factor,hk]

private theorem one_sdiff (s : Finset C) (c : C) :
    ({c} \ s : Finset C) = if c ∈ s then ∅ else {c} := by
  ext i; by_cases hc : c ∈ s <;> simp [hc] <;> aesop

variable [Fintype C]

/-- The data numerator represents exactly the conditioned one-endpoint probability. -/
theorem factor_datum (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    (factor s x c v : ℝ) = (z+1 : ℝ)*pinnedChance (datum (fun _ : Unit => c) v ()) s x := by
  by_cases hc : c ∈ s <;> by_cases hv : x c = v <;>
    simp [factor,pinnedChance,datum,one_sdiff,hc,hv] <;> field_simp

/-- The two endpoint numerators represent the conditioned joint cable probability
even when the two requested labels coincide. Only the cable's cells must be distinct. -/
theorem factor_cable (s : Finset C) (x : C → Fin (z+1)) (a b : C) (u v : Fin (z+1)) (hne : a ≠ b) :
    (factor s x a u * factor s x b v : ℕ) = (z+1 : ℝ)^2*
      pinnedChance (cable (fun _ : Unit => a) (fun _ => b) u v ()) s x := by
  have dis : Disjoint (datum (fun _ : Unit => a) u ()).sites (datum (fun _ : Unit => b) v ()).sites := by
    simp [datum,hne]
  have together := pinned_independent (datum (fun _ : Unit => a) u ()) (datum (fun _ : Unit => b) v ()) s x dis
  have hit_product (y : C → Fin (z+1)) :
      hit (datum (fun _ : Unit => a) u ()) y * hit (datum (fun _ : Unit => b) v ()) y =
      hit (cable (fun _ : Unit => a) (fun _ => b) u v ()) y := by
    by_cases hu : y a = u <;> by_cases hv : y b = v <;> simp [hit,datum,cable,hne.symm,hu,hv]
  have combined : jointChance (datum (fun _ : Unit => a) u ()) (datum (fun _ : Unit => b) v ()) s x =
      pinnedChance (cable (fun _ : Unit => a) (fun _ => b) u v ()) s x := by
    rw [← expect_pinned_product,← expect_pinned_hit]; simp_rw [hit_product]
  rw [Nat.cast_mul,factor_datum s x a u,factor_datum s x b v,← combined,together]
  ring

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeMeanRows
section
/-! # Incident-row arithmetic for the public cube-label scan

Each record carries the original integer width. The public cache contains the conditional bin
means scaled by the square of the alphabet size. Recomputing an incident subtotal before and
after one pin gives an exact update using natural subtraction without underflow.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

/-- One publicly oriented cable or one delivered block of data. -/
inductive Traffic (C : Type*) where
  | cable (src dst : C) (width : ℕ)
  | delivery (recv : C) (width : ℕ)
  deriving DecidableEq

variable {C I : Type*} [DecidableEq C] {z : ℕ}

/-- Number of unit bits in a public record. -/
def Traffic.width : Traffic C → ℕ
  | .cable _ _ w | .delivery _ w => w

/-- Exactly the records whose conditioned contribution can change at this pin. -/
def touches (c : C) : Traffic C → Prop
  | .cable a b _ => a = c ∨ b = c
  | .delivery a _ => a = c

instance (c : C) (r : Traffic C) : Decidable (touches c r) := by
  cases r <;> unfold touches <;> infer_instance

/-- Width times the common-denominator numerator of this row's conditioned bin hit. -/
def rowNat (s : Finset C) (x : C → Fin (z+1)) : Bins z → Traffic C → ℕ
  | .inl (u,v), .cable a b w => w*factor s x a u*factor s x b v
  | .inr u, .delivery a w => w*(z+1)*factor s x a u
  | _, _ => 0

/-- Each nonnegative bin contribution is at most the width times the common denominator. -/
theorem rowNat_le (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) (r : Traffic C) :
    rowNat s x j r ≤ r.width*(z+1)^2 := by
  rcases j with ⟨u,v⟩ | u
  · cases r with
    | cable a b w =>
      simpa only [rowNat,Traffic.width,pow_two,Nat.mul_assoc] using
        Nat.mul_le_mul (Nat.mul_le_mul_left w (factor_le s x a u)) (factor_le s x b v)
    | delivery a w => exact Nat.zero_le _
  · cases r with
    | cable a b w => exact Nat.zero_le _
    | delivery a w =>
      simpa only [rowNat,Traffic.width,pow_two,Nat.mul_assoc] using
        Nat.mul_le_mul_left (w*(z+1)) (factor_le s x a u)

/-- Only incident rows change, even if some other endpoint had been fixed earlier. -/
theorem rowNat_unaffected (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (j : Bins z) (r : Traffic C) (hn : ¬touches c r) :
    rowNat (insert c s) (Function.update x c v) j r = rowNat s x j r := by
  cases r with
  | cable a b w =>
    change ¬(a = c ∨ b = c) at hn
    rcases j with ⟨u,t⟩|u
    · simp only [rowNat,factor_unaffected s x c a v u (fun h => hn (.inl h)),
        factor_unaffected s x c b v t (fun h => hn (.inr h))]
    · rfl
  | delivery a w =>
    rcases j with j|u
    · rcases j with ⟨u,t⟩; rfl
    · simp only [rowNat,factor_unaffected s x c a v u hn]

variable [Fintype I]

/-- The common scaled mean of a bin, summed over all descriptors. -/
def cache (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) : ℕ :=
  ∑ i, rowNat s x j (rows i)

/-- The subtotal obtained from the publicly indexed incident rows. -/
def incidentSum (rows : I → Traffic C) (c : C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) : ℕ :=
  ∑ i ∈ univ.filter (fun i => touches c (rows i)), rowNat s x j (rows i)

private def restSum (rows : I → Traffic C) (c : C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) : ℕ :=
  ∑ i ∈ univ.filter (fun i => ¬touches c (rows i)), rowNat s x j (rows i)

private theorem splitSum (rows : I → Traffic C) (c : C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) :
    incidentSum rows c s x j + restSum rows c s x j = cache rows s x j :=
  Finset.sum_filter_add_sum_filter_not _ _ _

private theorem restSum_unaffected (rows : I → Traffic C) (c : C) (s : Finset C) (x : C → Fin (z+1))
    (v : Fin (z+1)) (j : Bins z) :
    restSum rows c (insert c s) (Function.update x c v) j = restSum rows c s x j :=
  sum_congr rfl fun _ hi => rowNat_unaffected _ _ _ _ _ _ (mem_filter.mp hi).2

/-- A commit updates an existing cache by replacing only the incident subtotal. -/
def commit (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (old : Bins z → ℕ) (j : Bins z) : ℕ :=
  old j - incidentSum rows c s x j + incidentSum rows c (insert c s) (Function.update x c v) j

/-- Committing a pin returns its exact new cache. -/
theorem commit_cache (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    commit rows s x c v (cache rows s x) = cache rows (insert c s) (Function.update x c v) := by
  funext j
  have h := splitSum rows c s x j
  have k := splitSum rows c (insert c s) (Function.update x c v) j
  rw [restSum_unaffected] at k
  unfold commit
  omega

/-- The incident-row candidate score, computed with an already materialized mean array. -/
def candidate (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C)
    (old : Bins z → ℕ) (v : Fin (z+1)) : ℕ :=
  ∑ j, old j*incidentSum rows c (insert c s) (Function.update x c v) j

/-- The incident-row score on the exact old means. -/
def scoreNat (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) :=
  candidate rows s x c (cache rows s x)

/-- The omitted part of the full dot product is a single constant for every trial label. -/
theorem exists_offset (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) :
    ∃ off : ℕ, ∀ v, scoreNat rows s x c v + off =
      ∑ j, cache rows s x j * cache rows (insert c s) (Function.update x c v) j := by
  refine ⟨∑ j, cache rows s x j * restSum rows c s x j, fun v => ?_⟩
  unfold scoreNat candidate
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have h := splitSum rows c (insert c s) (Function.update x c v) j
  rw [restSum_unaffected] at h
  rw [← Nat.mul_add,h]

/-- Sum of all delivered and cable widths. -/
def totalWidth (rows : I → Traffic C) := ∑ i, (rows i).width

/-- All maintained bin registers fit this uniform cap, including every trial cache. -/
theorem cache_le (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) :
    cache rows s x j ≤ totalWidth rows*(z+1)^2 := by
  unfold cache totalWidth
  rw [Finset.sum_mul]
  exact sum_le_sum fun i _ => rowNat_le _ _ _ _

/-- The nonnegative candidate fits the stated public word budget. -/
theorem scoreNat_le (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    scoreNat rows s x c v ≤ 2*(z+1)^6*(totalWidth rows)^2 := by
  let sj := insert c s
  let y := Function.update x c v
  have cap (j : Bins z) : incidentSum rows c sj y j ≤ cache rows sj y j := by
    have eq := splitSum rows c sj y j
    omega
  change (∑ j, cache rows s x j * incidentSum rows c sj y j) ≤ _
  calc (∑ j, cache rows s x j * incidentSum rows c sj y j) ≤ ∑ _j : Bins z, (totalWidth rows*(z+1)^2)^2 :=
         sum_le_sum fun j _ => (Nat.mul_le_mul (cache_le rows s x j) ((cap j).trans (cache_le rows sj y j))).trans_eq
           (pow_two _).symm
       _ = ((z+1)^2+(z+1))*(totalWidth rows*(z+1)^2)^2 := by simp [Bins,pow_two]
       _ ≤ (2*(z+1)^2)*(totalWidth rows*(z+1)^2)^2 := by
         gcongr; nlinarith
       _ = _ := by ring

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.MacaulayRows
section


/-!
# The bounded coefficient matrix of the finite slice

Appendix D.1 uses rows given by monomial multiples of the slicing equations.
The bounded Rabinowitsch certificate puts the coefficient vector of the required
power of a vanishing polynomial in this matrix's row space. Conversely, row-space
membership implies vanishing at every geometric zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {K : Type*} {t : ℕ} {ι : Type*}

/-- Multi-indices of total degree at most `D` in the original `t` variables. -/
def BoundedMonomial (t D : ℕ) := {a : Fin t →₀ ℕ // a.sum (fun _ e ↦ e) ≤ D}

/-- The exponent of each variable is at most the total degree bound. -/
def BoundedMonomial.encode {t D : ℕ} (a : BoundedMonomial t D) (i : Fin t) : Fin (D + 1) :=
  ⟨a.val i, Nat.lt_succ_of_le (le_trans (by
    by_cases hi : a.val i = 0
    · exact hi ▸ Nat.zero_le _
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)) a.prop)⟩

theorem BoundedMonomial.encode_injective {t D : ℕ} :
    Function.Injective (BoundedMonomial.encode (t := t) (D := D)) := by
  intro a b hab
  exact Subtype.ext <| Finsupp.ext fun i ↦ congrArg Fin.val (congrFun hab i)

instance (t D : ℕ) : Finite (BoundedMonomial t D) :=
  Finite.of_injective _ BoundedMonomial.encode_injective

noncomputable instance (t D : ℕ) : Fintype (BoundedMonomial t D) := Fintype.ofFinite _

/-- Each of the `t` exponents admits at most `D + 1` choices. -/
theorem card_boundedMonomial_le (t D : ℕ) :
    Fintype.card (BoundedMonomial t D) ≤ (D + 1) ^ t := by
  simpa using Fintype.card_le_of_injective (BoundedMonomial.encode (t := t) (D := D))
    BoundedMonomial.encode_injective

section

variable [CommSemiring K]

/-- Coefficient row in the ordered matrix columns through degree `D`. -/
noncomputable def coefficientRow (D : ℕ) :
    MvPolynomial (Fin t) K →ₗ[K] (BoundedMonomial t D → K) :=
  LinearMap.pi fun a ↦ lcoeff K a.val

/-- The row indexed by `(i, a)` is the coefficient vector of `X^a Fᵢ`. -/
noncomputable def macaulayMatrix (F : ι → MvPolynomial (Fin t) K) (L D : ℕ) :
    Matrix (ι × BoundedMonomial t L) (BoundedMonomial t D) K :=
  fun (i, a) ↦ coefficientRow D (monomial a.val 1 * F i)

/-- The coefficient of a monomial multiple is the original coefficient with its
exponent shifted, or zero if one of the exponents is too small. -/
theorem macaulayMatrix_apply (F : ι → MvPolynomial (Fin t) K) {L D : ℕ}
    (r : ι × BoundedMonomial t L) (j : BoundedMonomial t D) :
    macaulayMatrix F L D r j =
      if r.2.val ≤ j.val then (F r.1).coeff (j.val - r.2.val) else 0 := by
  change (monomial r.2.val 1 * F r.1).coeff j.val = _
  simp [coeff_monomial_mul']

/-- For integer equations, the same absolute coefficient bound applies to every row. -/
theorem macaulayMatrix_natAbs_le (F : ι → MvPolynomial (Fin t) ℤ) {L D B : ℕ}
    (hB : ∀ i a, ((F i).coeff a).natAbs ≤ B) (r : ι × BoundedMonomial t L)
    (j : BoundedMonomial t D) : (macaulayMatrix F L D r j).natAbs ≤ B := by
  rw [macaulayMatrix_apply]
  split_ifs <;> simp [hB]

/-- The row augmenting the certificate matrix has a single nonzero coefficient, one. -/
theorem coefficientRow_one_natAbs_le {D : ℕ} (j : BoundedMonomial t D) :
    ((coefficientRow D (1 : MvPolynomial (Fin t) ℤ)) j).natAbs ≤ 1 := by
  change ((1 : MvPolynomial (Fin t) ℤ).coeff j.val).natAbs ≤ 1
  rw [coeff_one]
  split_ifs <;> decide

private noncomputable def polynomialRows (F : ι → MvPolynomial (Fin t) K) (L : ℕ) :
    Submodule K (MvPolynomial (Fin t) K) :=
  Submodule.span K (Set.range (fun p : ι × BoundedMonomial t L ↦ monomial p.2.val 1 * F p.1))

private theorem rowSpan_eq (F : ι → MvPolynomial (Fin t) K) (L D : ℕ) :
    Submodule.span K (Set.range (macaulayMatrix F L D).row) =
      (polynomialRows F L).map (coefficientRow D) := by
  rw [polynomialRows, Submodule.map_span, ← Set.range_comp]
  rfl

private theorem mul_mem_rows (F : ι → MvPolynomial (Fin t) K) {L : ℕ} (i : ι)
    (g : MvPolynomial (Fin t) K) (hg : g.totalDegree ≤ L) : g * F i ∈ polynomialRows F L := by
  have he : g * F i = ∑ a ∈ g.support, g.coeff a • (monomial a 1 * F i) := by
    conv_lhs => rw [g.as_sum, Finset.sum_mul]
    simp only [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [he]
  exact Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ <|
    Submodule.subset_span ⟨(i, ⟨a, (le_totalDegree ha).trans hg⟩), rfl⟩

/-- Bounded multipliers express the coefficient row of a polynomial combination
in the span of the Macaulay rows, over any commutative semiring. -/
theorem coefficientRow_sum_mul_mem [Fintype ι] (F A : ι → MvPolynomial (Fin t) K)
    {L : ℕ} (D : ℕ) (hA : ∀ i, (A i).totalDegree ≤ L) :
    coefficientRow D (∑ i, A i * F i) ∈ Submodule.span K (Set.range (macaulayMatrix F L D).row) := by
  rw [rowSpan_eq]
  exact ⟨_, Submodule.sum_mem _ fun i _ ↦ mul_mem_rows F i _ (hA i), rfl⟩

end

variable [Field K]

/-- The row space test resulting from the bounded inconsistency certificate, with the
paper's multiplier bound `H + P * R₀` and column bound `H + P * R₀ + d`. -/
theorem coefficientRow_pow_mem [Fintype ι] (F : ι → MvPolynomial (Fin t) K)
    {f : MvPolynomial (Fin t) K} (A : ι → MvPolynomial (Fin (t + 1)) K)
    (B : MvPolynomial (Fin (t + 1)) K) {H P R₀ d : ℕ} (hHP : H ≤ P) (hP : P ≠ 0)
    (hA : ∀ i, (A i).totalDegree ≤ H) (hf : f.totalDegree ≤ R₀)
    (hcert : (∑ i, A i * rename Fin.succ (F i)) + B * (1 - X 0 * rename Fin.succ f) = 1) :
    coefficientRow (H + P * R₀ + d) (f ^ P) ∈ Submodule.span K
      (Set.range (macaulayMatrix F (H + P * R₀) (H + P * R₀ + d)).row) := by
  by_cases hz : f = 0
  · simp [hz, zero_pow hP]
  obtain ⟨he, hb⟩ := clear_certificate F hz A B hHP hA hcert
  rw [← he]
  exact coefficientRow_sum_mul_mem F _ _ fun i ↦
    (hb i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hf) _)

private theorem eq_of_coefficientRow_eq {D : ℕ} {p q : MvPolynomial (Fin t) K}
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D)
    (he : coefficientRow D p = coefficientRow D q) : p = q := by
  ext a
  by_cases ha : a.sum (fun _ e ↦ e) ≤ D
  · exact congrFun he ⟨a, ha⟩
  · have hp' : a ∉ p.support := fun h ↦ ha ((le_totalDegree h).trans hp)
    have hq' : a ∉ q.support := fun h ↦ ha ((le_totalDegree h).trans hq)
    simp_all [mem_support_iff]

private theorem rows_degree_le (F : ι → MvPolynomial (Fin t) K) {d L : ℕ}
    (hF : ∀ i, (F i).totalDegree ≤ d) :
    polynomialRows F L ≤ restrictTotalDegree (Fin t) K (L + d) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i, a⟩, rfl⟩
  apply (mem_restrictTotalDegree ..).mpr
  exact (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_monomial_le _ _).trans a.prop) (hF i))

/-- A coefficient row in the Macaulay row space vanishes at all common zeros of the
equations, including zeros in arbitrary extension fields. -/
theorem aeval_eq_zero_of_row_mem {E : Type*} [Field E] [Algebra K E]
    (F : ι → MvPolynomial (Fin t) K) {L d : ℕ} (hF : ∀ i, (F i).totalDegree ≤ d)
    (p : MvPolynomial (Fin t) K) (hp : p.totalDegree ≤ L + d)
    (hrow : coefficientRow (L + d) p ∈ Submodule.span K (Set.range (macaulayMatrix F L (L + d)).row))
    (x : Fin t → E) (hx : ∀ i, aeval x (F i) = 0) : aeval x p = 0 := by
  rw [rowSpan_eq] at hrow
  obtain ⟨q, hq, he⟩ := hrow
  have hdeg := (mem_restrictTotalDegree ..).mp (rows_degree_le F hF hq)
  have heq := eq_of_coefficientRow_eq hdeg hp he
  subst p
  have hker : polynomialRows F L ≤ LinearMap.ker (aeval x).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, a⟩, rfl⟩
    change aeval x (monomial a.val 1 * F i) = 0
    simp [hx i]
  exact hker hq

end RadicalCertificate

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.BooleanTranscript
section


/-!
# Boolean gate transcripts

Section 1.1 of *VP and VNP differ over every field* represents a deterministic
Boolean verifier by summing a product of local consistency tests over all gate
values. Each gate in the verifier may reuse any previously computed gate. On
Boolean inputs the product singles out its unique transcript over every field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BooleanTranscript

variable {σ R S : Type*} {n : ℕ}

/-- Encode a Boolean value by the corresponding ring element. -/
def bit [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

/-- Equality test on two Boolean-valued elements of a ring. -/
def equalBit [CommRing R] (a b : R) : R := a * b + (1 - a) * (1 - b)

theorem equalBit_bits [CommRing R] (a b : Bool) :
    equalBit (bit a : R) (bit b) = if a = b then 1 else 0 := by
  cases a <;> cases b <;> simp [equalBit, bit]

/-- AND and NOT with topologically ordered references, a complete Boolean gate basis. -/
inductive Gate (σ : Type*) (n : ℕ) where
  | and (a b : Ref Bool σ n)
  | not (a : Ref Bool σ n)

/-- Compute the Boolean result of an AND or NOT gate from its referenced inputs and earlier
wires. -/
def Gate.eval (input : σ → Bool) (wires : Fin n → Bool) : Gate σ n → Bool
  | .and a b => a.read id input wires && b.read id input wires
  | .not a => !(a.read id input wires)

/-- Interpret AND as multiplication and NOT as subtraction from one in the coefficient ring. -/
def Gate.arith [CommRing R] (input : σ → R) (wires : Fin n → R) : Gate σ n → R
  | .and a b => a.read bit input wires * b.read bit input wires
  | .not a => 1 - a.read bit input wires

private theorem read_bits [CommRing R] (input : σ → Bool) (w : Fin n → Bool) (r : Ref Bool σ n) :
    r.read (bit (R := R)) (bit ∘ input) (bit ∘ w) = bit (r.read id input w) := by
  cases r <;> rfl

theorem Gate.arith_bits [CommRing R] (input : σ → Bool) (w : Fin n → Bool) (g : Gate σ n) :
    g.arith (bit ∘ input) (bit ∘ w) = (bit (g.eval input w) : R) := by
  cases g with
  | and a b =>
    simp only [Gate.arith, Gate.eval, read_bits]
    cases a.read id input w <;> cases b.read id input w <;> simp [bit]
  | not a =>
    simp only [Gate.arith, Gate.eval, read_bits]
    cases a.read id input w <;> simp [bit]

/-- A Boolean program built by adjoining one gate at a time. Each new gate can refer to all
preceding gates. -/
inductive Program (σ : Type*) : ℕ → Type _ where
  | nil : Program σ 0
  | snoc {n : ℕ} (p : Program σ n) (g : Gate σ n) : Program σ (n + 1)

/-- The Boolean value at each gate after running the program on the given inputs. -/
def Program.run (input : σ → Bool) : {n : ℕ} → Program σ n → Fin n → Bool
  | _, .nil => Fin.elim0
  | _, .snoc p g => Fin.snoc (p.run input) (g.eval input (p.run input))

/-- Product of all gate tests, evaluated on a proposed transcript. -/
def Program.check [CommRing R] (input : σ → R) : {n : ℕ} → Program σ n → (Fin n → R) → R
  | _, .nil, _ => 1
  | k + 1, .snoc p g, w =>
    p.check input (Fin.init w) * equalBit (g.arith input (Fin.init w)) (w (Fin.last k))

/-- The gate tests have value one at the true transcript and zero at every other
Boolean transcript. This is an identity over any commutative ring. -/
theorem Program.check_bits [CommRing R] (input : σ → Bool) (p : Program σ n) (w : Fin n → Bool) :
    p.check (bit ∘ input) (bit ∘ w) = if w = p.run input then (1 : R) else 0 := by
  induction p with
  | nil => simp [Program.check, Subsingleton.elim w (Program.nil.run input)]
  | @snoc k p g ih =>
    obtain ⟨⟨b, v⟩, rfl⟩ := (Fin.snocEquiv (fun _ : Fin (k + 1) => Bool)).surjective w
    change (p.snoc g).check (bit ∘ input) (bit ∘ Fin.snoc v b) =
      if Fin.snoc v b = (p.snoc g).run input then (1 : R) else 0
    simp only [Program.check, Program.run, ← Fin.comp_init, Fin.init_snoc,
      Function.comp_apply, Fin.snoc_last, ih, Gate.arith_bits, equalBit_bits, Fin.snoc_inj]
    by_cases h : v = p.run input
    · subst v
      simp [eq_comm]
    · simp [h]

/-- A Boolean program together with the reference whose bit is returned to the verifier. -/
structure Circuit (σ : Type*) (n : ℕ) where
  /-- The ordered gates whose computed bits form the transcript. -/
  program : Program σ n
  /-- The input, Boolean constant, or gate bit chosen as the circuit's result. -/
  output : Ref Bool σ n

/-- Evaluate the program on the Boolean input and read its designated output bit. -/
def Circuit.eval (c : Circuit σ n) (input : σ → Bool) : Bool :=
  c.output.read id input (c.program.run input)

/-- The transcript tests multiplied by the acceptance indicator. -/
def Circuit.weight [CommRing R] (c : Circuit σ n) (input : σ → R) (w : Fin n → R) : R :=
  c.program.check input w * c.output.read bit input w

/-- Summing over gate assignments recovers the Boolean verifier's answer. -/
theorem Circuit.sum_weight_bits [CommRing R] (c : Circuit σ n) (input : σ → Bool) :
    ∑ w : Fin n → Bool, c.weight (bit ∘ input) (bit ∘ w) = (bit (c.eval input) : R) := by
  simp [Circuit.weight, Program.check_bits, ite_mul, read_bits, Circuit.eval]

private theorem read_hom [CommRing R] [CommRing S] (f : R →+* S) (input : σ → R)
    (w : Fin n → R) (r : Ref Bool σ n) :
    f (r.read bit input w) = r.read bit (f ∘ input) (f ∘ w) := by
  cases r with
  | const b => cases b <;> simp [Ref.read, bit]
  | var | gate => rfl

private theorem Gate.arith_hom [CommRing R] [CommRing S] (f : R →+* S) (input : σ → R)
    (w : Fin n → R) (g : Gate σ n) :
    f (g.arith input w) = g.arith (f ∘ input) (f ∘ w) := by
  cases g <;> simp [Gate.arith, read_hom]

theorem Program.check_hom [CommRing R] [CommRing S] (f : R →+* S) (input : σ → R)
    (p : Program σ n) (w : Fin n → R) :
    f (p.check input w) = p.check (f ∘ input) (f ∘ w) := by
  induction p with
  | nil => simp [Program.check]
  | snoc p g ih => simp [Program.check, equalBit, ih, Gate.arith_hom, Fin.comp_init]

theorem Circuit.weight_hom [CommRing R] [CommRing S] (f : R →+* S) (c : Circuit σ n)
    (input : σ → R) (w : Fin n → R) :
    f (c.weight input w) = c.weight (f ∘ input) (f ∘ w) := by
  simp [Circuit.weight, Program.check_hom, read_hom]

end BooleanTranscript

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.CircuitDescent
section


/-!
# Descent without changing the circuit topology

A circuit for a polynomial defined over a base field `k` can replace every scalar
label with a new value in an algebraically closed extension of `k`. This applies
when the original labels belong to an arbitrary extension of `k`. Binary gate
types, wiring, reuse, the designated output and the gate count all persist.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {R S T σ : Type*} {n : ℕ}

def Ref.scalarLabels : Ref R σ n → List R
  | .const c => [c]
  | .var _ | .gate _ => []

def Program.scalarLabels : {n : ℕ} → Program R σ n → List R
  | _, .nil => []
  | _, .snoc p _ a b => p.scalarLabels ++ a.scalarLabels ++ b.scalarLabels

/-- All scalar occurrences in a circuit, including an output that is a scalar. -/
def Circuit.scalarLabels (c : Circuit R σ n) : List R :=
  c.program.scalarLabels ++ c.output.scalarLabels

private theorem Ref.subst_inl_comp (r : Ref R σ n) (f : R → S) (g : S → T) :
    (r.subst Sum.inl f).subst Sum.inl g = r.subst Sum.inl (g ∘ f) := by cases r <;> rfl

private theorem Program.subst_inl_comp (p : Program R σ n) (f : R → S) (g : S → T) :
    (p.subst Sum.inl f).subst Sum.inl g = p.subst Sum.inl (g ∘ f) := by
  induction p with
  | nil => rfl
  | snoc p op a b ih => simp only [Program.subst, ih, Ref.subst_inl_comp]

theorem Circuit.mapConstants_comp (c : Circuit R σ n) (f : R → S) (g : S → T) :
    (c.mapConstants f).mapConstants g = c.mapConstants (g ∘ f) := by
  simp only [Circuit.mapConstants, Circuit.subst, Ref.subst_inl_comp, Program.subst_inl_comp]

private theorem Ref.subst_inl_self (r : Ref R σ n) (f : R → R)
    (hf : ∀ x ∈ r.scalarLabels, f x = x) : r.subst Sum.inl f = r := by
  cases r with
  | const x => simp [Ref.subst, hf x (by simp [Ref.scalarLabels])]
  | var | gate => rfl

private theorem Program.subst_inl_self (p : Program R σ n) (f : R → R)
    (hf : ∀ x ∈ p.scalarLabels, f x = x) : p.subst Sum.inl f = p := by
  induction p with
  | nil => rfl
  | snoc p op a b ih =>
    rw [Program.subst, ih (fun x hx ↦ hf x (by simp [Program.scalarLabels, hx])),
      a.subst_inl_self f (fun x hx ↦ hf x (by simp [Program.scalarLabels, hx])),
      b.subst_inl_self f (fun x hx ↦ hf x (by simp [Program.scalarLabels, hx]))]

theorem Circuit.mapConstants_self (c : Circuit R σ n) (f : R → R)
    (hf : ∀ x ∈ c.scalarLabels, f x = x) : c.mapConstants f = c := by
  simp only [Circuit.mapConstants, Circuit.subst,
    c.program.subst_inl_self f (fun x hx ↦ hf x (by simp [Circuit.scalarLabels, hx])),
    c.output.subst_inl_self f (fun x hx ↦ hf x (by simp [Circuit.scalarLabels, hx]))]

/-- Descent of an exact circuit by changing only its scalar labels. The formal target
polynomial is interpreted in the two fields by their respective algebra maps. -/
theorem Circuit.exists_scalar_relabeling {k F K : Type*} [Field k] [Field F] [Field K]
    [Algebra k F] [Algebra k K] [IsAlgClosed K] (c : Circuit F σ n) (p : MvPolynomial σ k)
    (hc : c.polynomial = map (algebraMap k F) p) :
    ∃ relabel : F → K, (c.mapConstants relabel).polynomial = map (algebraMap k K) p := by
  classical
  let labels := c.scalarLabels.toFinset
  let param (v : F) : MvPolynomial (↥labels) k :=
    if h : v ∈ labels then X ⟨v, h⟩ else 0
  let generic := c.mapConstants param
  let values : (↥labels) → F := Subtype.val
  have recover : generic.mapConstants (aeval values).toRingHom = c := by
    rw [Circuit.mapConstants_comp]
    apply Circuit.mapConstants_self
    intro v hv
    have hv' : v ∈ labels := List.mem_toFinset.mpr hv
    simp [param, values, hv']
  have hs : map (aeval values).toRingHom generic.polynomial = map (algebraMap k F) p := by
    rw [← Circuit.map_polynomial, recover, hc]
  obtain ⟨b, hb⟩ := formalOutput_descent (K := K) generic.polynomial p values hs
  exact ⟨(aeval b).toRingHom ∘ param, by
    rw [← Circuit.mapConstants_comp, Circuit.map_polynomial]
    exact hb⟩

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0083
section


-- SOURCE OAI.Computability.BorderVNP.CrossingProfileValue
section
/-!
# Local tables and contraction of the physical histogram network

The origin checks the common selector. A terminal reads only its own
selector, its external bundle and its zero-length feeders. Inside a term
bank each site evaluates copies of its original local table on its
incident cable blocks. No internal site reads the selector.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A D j : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {K : Type*}

/-- The center rejects unequal spokes, unused codes and the wrong histogram. -/
def originTest (first : P) (p : Fin A → ℕ) (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    Prop := ∃ w, readSpokes first s = some w ∧ histogram w = p

/-- A terminal checks its own feeders in the order prescribed by its
selector. The external block for each copy is supplied on exactly one feeder. -/
def terminalTest {b : ℕ} (p : Fin A → ℕ) (s : Fin j → Fin (Nat.clog 2 A) → Fin 2)
    (f : ∀ a, Fin (p a) → Fin b → Bool) (x : Fin (j * b) → Bool) : Prop :=
  ∃ (w : Fin j → Fin A) (hp : histogram w = p),
    decode s = some w ∧ ∀ a i, f a i = blocks x (slots w a hp i)

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

section Tables

variable [CommMonoidWithZero K]

/-- Local tables of the profile layout. The incidence constraints in
`Network.Tables` enforce the locality of every lookup. -/
noncomputable def tables (j : ℕ) (p : Fin A → ℕ) (first : P) (T : ∀ a, (N a).Tables K) :
    (network N place hball j p).Tables K := by
  classical
  intro site y x
  rcases site with ⟨⟩ | u | ⟨a,v⟩
  · exact if originTest first p (fun u => spokeBlocks (y ⟨.inl u, Or.inl rfl⟩)) then 1 else 0
  · exact if terminalTest p (spokeBlocks (y ⟨.inl u, Or.inr rfl⟩))
      (fun a i => blocks (y ⟨.inr (.inl (a, u)), Or.inl rfl⟩) i) (x ⟨u, rfl⟩) then 1 else 0
  · exact ∏ i : Fin (p a), T a v
      (fun e => blocks (y ⟨.inr (.inr ⟨a, e.val⟩), e.property.imp
        (congrArg (fun z => Sum.inr (Sum.inr (Sigma.mk a z))))
        (congrArg (fun z => Sum.inr (Sum.inr (Sigma.mk a z))))⟩) i)
      (fun u => blocks (y ⟨.inr (.inl (a, u.val)),
        Or.inr (congrArg (fun z => Sum.inr (Sum.inr (Sigma.mk a z))) u.property)⟩) i)

/-- A multiplicative map preserving zero sends every local profile entry to the profile
entry of the mapped tables. The selectors and their zero-one guards agree on both sides. -/
theorem map_tables {L : Type*} [CommMonoidWithZero L] (j : ℕ) (p : Fin A → ℕ)
    (first : P) (T : ∀ a, (N a).Tables K) (f : K →*₀ L)
    (site : (network N place hball j p).Site) (y x) :
    f (tables N place hball j p first T site y x) =
      tables N place hball j p first (fun a v z e => f (T a v z e)) site y x := by
  classical
  rcases site with ⟨⟩ | u | ⟨a, v⟩ <;> dsimp only [tables]
  · split <;> simp_all
  · split <;> simp_all
  · exact map_prod f _ _

end Tables

variable [CommSemiring K]
variable (p : Fin A → ℕ) (first : P) (T : ∀ a, (N a).Tables K)
variable (x : Ports (fun u => j * bits u))

noncomputable def weight (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2)
    (f : ∀ a, Fin (p a) → Ports bits) (z : ∀ a, Fin (p a) → (N a).Assignment) : K := by
  classical
  exact (if originTest first p s then 1 else 0) *
    ((∏ u, if terminalTest p (s u) (fun a i => f a i u) (x u) then 1 else 0) *
      ∏ a, ∏ i, ∏ v, (N a).read (T a) (z a i) (f a i) v)

private theorem localProduct (y : (network N place hball j p).Assignment) :
    (∏ site, (network N place hball j p).read (tables N place hball j p first T) y x site) =
      let u := assignmentEquiv N place hball j p y
      weight N p first T x u.1 u.2.1 u.2.2 := by
  classical
  let R := network N place hball j p
  let V := fun site : Unit ⊕ P ⊕ (Σ a, (N a).Site) => R.read (tables N place hball j p first T) y x site
  change ∏ site : Unit ⊕ P ⊕ (Σ a, (N a).Site), V site = _
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sigma]
  dsimp only [weight]
  congr 2
  apply Finset.prod_congr rfl
  intro a _
  rw [← Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (v : (N a).Site) (i : Fin (p a)) =>
    (N a).read (T a) ((assignmentEquiv N place hball j p y).2.2 a i)
      ((assignmentEquiv N place hball j p y).2.1 a i) v)]
  rfl

omit [Fintype P] in
private theorem routed_iff (w : Fin j → Fin A) (hw : histogram w = p)
    (f : ∀ a, Fin (p a) → Ports bits) :
    (∀ u, terminalTest p ((broadcast (P := P) w) u) (fun a i => f a i u) (x u)) ↔
      f = fun a i => externalBlock x (slots w a hw i) := by
  constructor
  · intro h
    funext a i u
    obtain ⟨w', hwp, hc, hf⟩ := h u
    have hd := (decode_eq_some_iff ((broadcast (P := P) w) u) w).2 rfl
    have e := Option.some.inj (hc.symm.trans hd)
    subst w'
    exact hf a i
  · rintro rfl u
    exact ⟨w, hw, (decode_eq_some_iff _ _).2 rfl, fun _ _ => rfl⟩

open scoped Classical in
private theorem sum_feeders (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    (∑ f : ∀ a, Fin (p a) → Ports bits, ∑ z : ∀ a, Fin (p a) → (N a).Assignment,
      weight N p first T x s f z) =
      (readSpokes first s).elim 0
        (bankContraction p (externalBlock x) (fun a input z => ∏ v, (N a).read (T a) z input v)) := by
  classical
  cases hs : readSpokes first s with
  | none =>
    have hn : ¬ originTest first p s := by rintro ⟨w, h, _⟩; simp [hs] at h
    simp [weight, hn]
  | some w =>
    by_cases hw : histogram w = p
    · have ho : originTest first p s := ⟨w, hs, hw⟩
      have hb : s = broadcast w := (readSpokes_eq_some_iff first _ _).1 hs
      subst s
      simp only [weight, ho, ite_true, one_mul, Fintype.prod_ite_zero, Finset.prod_const_one,
        routed_iff p x w hw, Option.elim_some, bankContraction, hw, dite_true]
      simp [ite_mul, Finset.sum_ite_irrel]
    · have hn : ¬ originTest first p s := by
        rintro ⟨w', hd, hwp⟩
        exact hw ((Option.some.inj (hs.symm.trans hd)) ▸ hwp)
      simp [weight, hn, bankContraction, hw]

/-- The physical histogram network computes the sum of the tensor products
of the original network values, over exactly the words of the specified
profile. Both the selector and internal bank assignments are summed in
`Network.value`. -/
theorem network_value :
    (network N place hball j p).value (tables N place hball j p first T) x =
      ∑ w : Fin j → Fin A with histogram w = p, ∏ i, (N (w i)).value (T (w i)) (externalBlock x i) := by
  classical
  unfold Network.value
  calc
    _ = ∑ y, weight N p first T x y.1 y.2.1 y.2.2 :=
      Fintype.sum_equiv (assignmentEquiv N place hball j p) _ _ (localProduct N place hball p first T x)
    _ = ∑ s, (readSpokes first s).elim 0
        (bankContraction p (externalBlock x) (fun a input z => ∏ v, (N a).read (T a) z input v)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_prod_type]
      exact sum_feeders N p first T x s
    _ = _ := profileContraction first p (externalBlock x) _

end Crossing.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingProfileSize
section
/-!
# Description and expanded size of a profile

A histogram of a `j`-letter word over an `A`-letter alphabet can be sent as
`A * ⌈log₂(j+1)⌉` bits. For a fixed identity, the profile wiring reads
linearly many bit positions and evaluates linearly many of the original local
tables. The constants below count all selector, feeder and internal cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A j D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- Profiles attainable by the given word length and alphabet. -/
def profiles (A j : ℕ) : Finset (Fin A → ℕ) := Finset.univ.image (@histogram A j)

/-- An attainable histogram has every count in `[0, j]`. -/
def countDigits (p : profiles A j) : Fin A → Fin (j + 1) := fun a => ⟨p.val a, by
  obtain ⟨w, _, hw⟩ := Finset.mem_image.mp p.property
  rw [← hw]
  have h : (positions w a).card ≤ j := by simpa using (positions w a).card_le_univ
  exact Nat.lt_succ_of_le h⟩

/-- No two profiles have the same fixed tuple of counts. -/
theorem countDigits_injective : Function.Injective (@countDigits A j) := by
  intro p q h
  exact Subtype.ext (funext fun a => congrArg Fin.val (congrFun h a))

/-- At most polynomially many profiles in `j`, with the identity fixed. -/
theorem profile_count (A j : ℕ) : (profiles A j).card ≤ (j + 1) ^ A := by
  simpa using Fintype.card_le_of_injective (@countDigits A j) countDigits_injective

/-- A single description of the public histogram using `A * clog 2 (j+1)` bits. -/
def profileDescription (p : profiles A j) : Fin (A * Nat.clog 2 (j + 1)) → Bool :=
  spokeBlocks.symm (fun a => encode (countDigits p a))

/-- The histogram description is lossless. -/
theorem profileDescription_injective : Function.Injective (@profileDescription A j) := by
  intro p q h
  apply countDigits_injective
  have he := spokeBlocks.symm.injective h
  funext a
  apply Fin.ext
  simpa only [encode, Equiv.apply_symm_apply, Fin.val_castLE] using
    congrArg (fun s => (finFunctionFinEquiv s).val) (congrFun he a)

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

/-- Sum of the bit widths of all the selector spokes, zero-length feeders,
and internal term-bank cables. -/
theorem totalWidth (j : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j) :
    (∑ e, (network N place hball j p).width e) =
      j * (Fintype.card P * Nat.clog 2 A + ∑ u, bits u) +
        ∑ a, p a * (∑ e, (N a).width e) := by
  dsimp (config := { instances := true }) only [network]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  dsimp only
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hp]
  simp only [Nat.cast_id]
  ring

/-- Count the external bit positions, both endpoint reads of every cable
position, and every one-copy local table used at the banks. This total is
bounded linearly in `j` by a constant fixed by the finite identity. -/
theorem expanded_reads_le (j : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j) :
    (∑ u, j * bits u) + 2 * (∑ e, (network N place hball j p).width e) +
      (∑ a, p a * Fintype.card (N a).Site) ≤
      j * ((∑ u, bits u) + 2 * (Fintype.card P * Nat.clog 2 A + (∑ u, bits u) +
        ∑ a, ∑ e, (N a).width e) + ∑ a, Fintype.card (N a).Site) := by
  have hbound (f : Fin A → ℕ) : ∑ a, p a * f a ≤ j * ∑ a, f a := by
    rw [← hp, Finset.sum_mul]
    gcongr with a
    exact Finset.single_le_sum (fun b _ => Nat.zero_le (f b)) (Finset.mem_univ a)
  rw [← Finset.mul_sum, totalWidth N place hball j p hp]
  calc
    _ ≤ j * (∑ u, bits u) + 2 * (j * (Fintype.card P * Nat.clog 2 A + ∑ u, bits u) +
        j * ∑ a, ∑ e, (N a).width e) + j * ∑ a, Fintype.card (N a).Site := by
      gcongr <;> apply hbound
    _ = _ := by ring

end Crossing.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingCellBox
section
/-!
# Reading one-copy gadget entries from a repeated private box

At a bank site of the physical profile, the tables read one row per
occurrence. A fixed directory lists the rows once, in little-endian
order. Repetitions of a box need only its starting address, stride and
copy count. The selected position is reported even when its scalar is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.CellBox

open CellSparse
open scoped Classical BigOperators
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- All individual input lanes of one local table at a given site. -/
abbrev Lane (N : Network D P bits) (v : N.Site) :=
  (Σ e : {e : N.Edge // N.src e = v ∨ N.dst e = v}, Fin (N.width e.val)) ⊕
  (Σ u : {u : P // N.attach u = v}, Fin (bits u.val))

/-- Recover the two port arguments of a site from its individual lanes. -/
def localRow {Y : Type*} (N : Network D P bits) (id : N.Tables Y) (v : N.Site)
    (bit : Lane N v → Bool) : Y :=
  id v (fun e k => bit (.inl ⟨e,k⟩)) (fun u k => bit (.inr ⟨u,k⟩))

/-- The fixed little-endian row directory for one site. -/
noncomputable def rows {d : ℕ} (N : Network D P bits) (id : N.Tables ℕ) (v : N.Site)
    (order : Lane N v ≃ Fin d) : List ℕ :=
  List.ofFn fun k : Fin (2^d) =>
    localRow N id v fun l => finTwoEquiv (finFunctionFinEquiv.symm k (order l))

/-- A single sparse gadget factor. The row table and relative bit addresses are
independent of the number of times this one-copy box is invoked. -/
noncomputable def factor {d : ℕ} (N : Network D P bits) (id : N.Tables ℕ) (v : N.Site)
    (order : Lane N v ≃ Fin d) (addr : Fin d → ℕ) : Factor :=
  .gadget (List.ofFn addr) (rows N id v order)

omit [Fintype P] in
/-- The sparse reader records exactly the position selected by the actual
local table when the advertised addresses hold its lane values. -/
theorem observe_factor {d : ℕ} (N : Network D P bits) (id : N.Tables ℕ) (v : N.Site)
    (order : Lane N v ≃ Fin d) (addr : Fin d → ℕ) (bank : ℕ → Bool) (offset copy : ℕ) :
    (factor N id v order addr).observe bank offset copy =
      some (false, some (localRow N id v fun l => bank (offset + addr (order l)))) := by
  let f (i : Fin d) := finTwoEquiv.symm (bank (offset + addr i))
  let r : Fin (2 ^ d) := finFunctionFinEquiv f
  have hword : word bank ((List.ofFn addr).map (offset + ·)) = r.val := by
    rw [List.map_ofFn]
    exact word_ofFn _ _
  have he : (rows N id v order)[r.val]? =
      some (localRow N id v fun l => bank (offset + addr (order l))) := by
    rw [List.getElem?_eq_getElem (by simp [rows])]
    simp only [rows, List.getElem_ofFn, Fin.eta, r, Equiv.symm_apply_apply, f, Equiv.apply_symm_apply]
  simp only [factor, Factor.observe, hword, he, Option.map_some]

/-- The lanes used by a bank site are read at its own copy ordinal from the
actual bank cable and the forced terminal feeders. -/
def bankLanes {A j : ℕ} (N : Fin A → Network D P bits)
    (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1) (p : Fin A → ℕ)
    (y : (Profile.network N place hball j p).Assignment) (a : Fin A) (v : (N a).Site)
    (i : Fin (p a)) : Lane (N a) v → Bool
  | .inl ⟨e,k⟩ => Profile.blocks (y (.inr (.inr ⟨a,e.val⟩))) i k
  | .inr ⟨u,k⟩ => Profile.blocks (y (.inr (.inl (a,u.val)))) i k

/-- Repacking a site's lane values uses one consecutive word per occurrence. -/
def packedBank {d copies : ℕ} (b : Fin copies → Fin d → Bool) (k : ℕ) : Bool :=
  if h : k < copies * d then
    let ix := finProdFinEquiv.symm (⟨k,h⟩ : Fin (copies*d))
    b ix.1 ix.2
  else false

/-- The canonical repeated box layout has the advertised stride. -/
theorem packedBank_read {d copies : ℕ} (b : Fin copies → Fin d → Bool)
    (i : Fin copies) (l : Fin d) : packedBank b (i.val*d+l.val) = b i l := by
  have h : i.val*d+l.val = (finProdFinEquiv (i,l)).val := by
    simp [Nat.add_comm, Nat.mul_comm]
  rw [h]
  simp only [packedBank, (finProdFinEquiv (i,l)).isLt, dite_true, Fin.eta, Equiv.symm_apply_apply]

/-- Reading each actual bank row by the same one-copy sparse box reports its
gadget ID. The table is fixed before the copy multiplicity or wire values. -/
theorem observe_bank {A j d : ℕ} (N : Fin A → Network D P bits)
    (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)
    (p : Fin A → ℕ) (y : (Profile.network N place hball j p).Assignment)
    (a : Fin A) (v : (N a).Site) (order : Lane (N a) v ≃ Fin d)
    (id : (N a).Tables ℕ) (i : Fin (p a)) :
    let lanes := bankLanes N place hball p y a v
    let bank := packedBank (fun l k => lanes l (order.symm k))
    (factor (N a) id v order Fin.val).observe bank (i.val*d) i.val =
      some (false, some (localRow (N a) id v (lanes i))) := by
  dsimp only
  rw [observe_factor]
  simp only [packedBank_read, Equiv.symm_apply_apply]

end Crossing.CellBox

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingCellBoxRecords
section
/-!
# The sparse box record of a bank junction

One directory entry suffices for all copies of a fixed one-copy local tensor.
Its observations give exactly the gadget-position list whose weights multiply
to the local profile table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.CellBox

open CellSparse
open scoped BigOperators Classical

/-- The public descriptor and fixed private directory for one repeated box. -/
def directory (f : Factor) (copies stride : ℕ) : Directory :=
  ⟨[[f]], [.box 0 0 copies stride], []⟩

/-- The sparse directory calls the same factor in copy order, with the prescribed stride. -/
theorem directory_occurrences (f : Factor) (copies stride : ℕ) :
    (directory f copies stride).occurrences =
      List.ofFn (fun i : Fin copies => (⟨f,i.val * stride,i.val⟩ : Occurrence)) := by
  simp only [Directory.occurrences, directory, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.getD_cons_zero, List.map_cons, List.map_nil, Nat.zero_add]
  rw [← List.map_eq_flatMap]
  apply List.ext_getElem <;> simp

private theorem mapM_ofFn {A B : Type} {n : ℕ} (f : A → Option B)
    (a : Fin n → A) (b : Fin n → B) (h : ∀ i, f (a i) = some (b i)) :
    (List.ofFn a).mapM f = some (List.ofFn b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.mapM_cons, h,
      ih (fun i => a i.succ) (fun i => b i.succ) (fun i => h i.succ)]
    rfl

variable {A D j d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)
variable (p : Fin A → ℕ) (a : Fin A) (v : (N a).Site) (order : Lane (N a) v ≃ Fin d)
variable (id : ∀ t, (N t).Tables ℕ)

/-- Fixed sparse private directory of a bank site, with one repeated descriptor. -/
noncomputable def bankDirectory : Directory :=
  directory (factor (N a) (id a) v order Fin.val) (p a) d

/-- One actual gadget-position observation per copy, even for positions of scalar zero. -/
theorem bankDirectory_observations (y : (Profile.network N place hball j p).Assignment) :
    let lanes := bankLanes N place hball p y a v
    let bank := packedBank (fun i k => lanes i (order.symm k))
    (bankDirectory N p a v order id).observations bank = some (List.ofFn
      fun i => (false, some (localRow (N a) (id a) v (lanes i)))) := by
  dsimp only
  rw [Directory.observations, bankDirectory, directory_occurrences]
  apply mapM_ofFn
  exact fun i => observe_bank N place hball p y a v order (id a) i

/-- Evaluating the listed positions multiplicatively is exactly the field (or tally)
weight read by this bank site of the physical network. -/
theorem bankSite_read {R : Type*} [CommMonoidWithZero R] (weight : ℕ → R) (first : P)
    (y : (Profile.network N place hball j p).Assignment)
    (x : Ports (fun u => j * bits u)) :
    (Profile.network N place hball j p).read
        (Profile.tables N place hball j p first (fun t v c b => weight (id t v c b)))
        y x (.inr (.inr ⟨a,v⟩)) =
      ∏ i : Fin (p a), weight (localRow (N a) (id a) v (bankLanes N place hball p y a v i)) :=
  rfl

end Crossing.CellBox

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingCellBoxStaging
section
/-!
# Sparse copies of a local row into a fixed-stride bank

The incident cable lanes of a site can have different copy strides. A
single sparse equality record per fixed one-copy lane gathers them into
rows of a common stride. All temporary bits are forced, so staging neither
changes the path multiplicity nor replicates a box description per copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.CellBox

open CellSparse

/-- The location of one lane in each consecutive staged row. -/
def stagePort {d : ℕ} (base : ℕ) (k : Fin d) : Port := ⟨base + k.val, d, 1⟩

/-- Copy the lane into every occurrence with one strided equality record. -/
def stageRecords {d : ℕ} (copies base : ℕ) (src : Fin d → Port) : List Record :=
  List.ofFn fun k => .equal copies 1 (src k) (stagePort base k)

/-- The public record count is the fixed one-copy lane count. -/
theorem stageRecords_length {d : ℕ} (copies base : ℕ) (src : Fin d → Port) :
    (stageRecords copies base src).length = d := by simp [stageRecords]

private theorem stagePort_addr {d : ℕ} (base i : ℕ) (k : Fin d) :
    (stagePort base k).atBit i 0 = base + (i*d+k.val) := by
  change base + k.val + i*d + 0*1 = _
  omega

/-- Checking the actual sparse equality records is precisely the assertion
that every staged bit equals its source. -/
theorem stageRecords_valid_iff {d copies : ℕ} (base : ℕ) (src : Fin d → Port)
    (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r ∈ stageRecords copies base src, r.Valid boxes bank) ↔
      ∀ (i : Fin copies) (k : Fin d), bank (base + (i.val*d+k.val)) = bank ((src k).atBit i.val 0) := by
  constructor
  · intro h i k
    have hv := h (.equal copies 1 (src k) (stagePort base k)) (List.mem_ofFn.mpr ⟨k,rfl⟩)
    simpa only [stagePort_addr] using (hv i.val i.isLt 0 (by decide)).symm
  · intro h r hr
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
    intro i hi l hl
    have hzero : l = 0 := by omega
    subst l
    simpa only [stagePort_addr] using (h ⟨i,hi⟩ k).symm

/-- Adjoin the unique canonical row-major staging bank after the old cell storage. -/
def stageBank {d copies : ℕ} (old : ℕ → Bool) (base : ℕ) (src : Fin d → Port) (t : ℕ) : Bool :=
  if t < base then old t else
    packedBank (copies := copies) (fun i k => old ((src k).atBit i.val 0)) (t-base)

/-- The appended bank respects every strided lane equality and preserves the old prefix. -/
theorem stageBank_valid {d copies : ℕ} (old : ℕ → Bool) (base : ℕ) (src : Fin d → Port)
    (hsrc : ∀ (i : Fin copies) (k : Fin d), (src k).atBit i.val 0 < base)
    (boxes : List (List Factor)) :
    (∀ t < base, stageBank (copies := copies) old base src t = old t) ∧
    ∀ r ∈ stageRecords copies base src, r.Valid boxes (stageBank (copies := copies) old base src) := by
  refine ⟨fun t ht => by simp [stageBank, ht], (stageRecords_valid_iff ..).mpr ?_⟩
  intro i k
  simp [stageBank, hsrc i k, packedBank_read]

/-- The new assignment is uniquely determined throughout the allocated
prefix and all `copies * d` appended bits. -/
theorem stageBank_unique {d copies : ℕ} (old bank : ℕ → Bool) (base : ℕ) (src : Fin d → Port)
    (hsrc : ∀ (i : Fin copies) (k : Fin d), (src k).atBit i.val 0 < base)
    (hold : ∀ t < base, bank t = old t) (boxes : List (List Factor))
    (hvalid : ∀ r ∈ stageRecords copies base src, r.Valid boxes bank) :
    ∀ t < base + copies*d, bank t = stageBank (copies := copies) old base src t := by
  intro t ht
  by_cases h : t < base
  · simp [stageBank, h, hold t h]
  · let u : Fin (copies*d) := ⟨t-base, by omega⟩
    obtain ⟨⟨i,k⟩, hik⟩ := finProdFinEquiv.surjective u
    have hi : i.val*d+k.val = t-base := by
      simpa [u, Nat.add_comm, Nat.mul_comm] using congrArg Fin.val hik
    have he : t = base + (i.val*d+k.val) := by omega
    have hv := (stageRecords_valid_iff base src boxes bank).mp hvalid i k
    rw [he, hv, hold _ (hsrc i k)]
    simp [stageBank, packedBank_read]

end Crossing.CellBox

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingProfileScan
section
/-!
# Reading a selector word in order

The occurrence ordinal used by each terminal is the prefix count for
that letter. One scan of the public alphabet counters produces all
ordinals and the final histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A j : ℕ}

/-- Count occurrences of a given term strictly before the scan position. -/
def prefixCount (w : Fin j → Fin A) (n : ℕ) (a : Fin A) : ℕ :=
  ((positions w a).filter (fun k => k.val < n)).card

/-- The histogram counters start at zero. -/
theorem prefixCount_zero (w : Fin j → Fin A) (a : Fin A) : prefixCount w 0 a = 0 := by
  simp [prefixCount]

/-- Reading one letter increments only its own counter. -/
theorem prefixCount_step (w : Fin j → Fin A) (i : Fin j) (a : Fin A) :
    prefixCount w (i.val + 1) a = prefixCount w i.val a + if w i = a then 1 else 0 := by
  by_cases h : w i = a
  · have hf : ((positions w a).filter (fun k => k.val < i.val + 1)) =
        insert i ((positions w a).filter (fun k => k.val < i.val)) := by
      ext k
      simp only [positions, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hk, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with ht | heq
        · exact Or.inr ⟨hk, ht⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hk, ht⟩)
        · exact ⟨h, Nat.lt_succ_self _⟩
        · exact ⟨hk, Nat.lt_succ_of_lt ht⟩
    unfold prefixCount
    rw [hf]
    simp [h]
  · have hf : ((positions w a).filter (fun k => k.val < i.val + 1)) =
        ((positions w a).filter (fun k => k.val < i.val)) := by
      ext k
      simp only [positions, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hk, hi⟩
        exact ⟨hk, lt_of_le_of_ne (Nat.lt_succ_iff.mp hi)
          (fun heq => h ((Fin.ext heq : k = i) ▸ hk))⟩
      · rintro ⟨hk, ht⟩
        exact ⟨hk, Nat.lt_succ_of_lt ht⟩
    unfold prefixCount
    rw [hf]
    simp [h]

/-- The final counters are the exact word histogram. -/
theorem prefixCount_end (w : Fin j → Fin A) (a : Fin A) :
    prefixCount w j a = histogram w a := by
  simp [prefixCount, histogram]

/-- The prefix count at a routed position is the ordinal of that term
copy. A terminal can therefore route the next input directly to its
counter's current position before performing the update. -/
theorem prefixCount_slot (w : Fin j → Fin A) {p : Fin A → ℕ} (hp : histogram w = p)
    (a : Fin A) (l : Fin (p a)) :
    prefixCount w (slots w a hp l).val.val a = l.val := by
  let e := slots w a hp
  let slot (i : Fin (p a)) : Fin j := (e i).val
  have hslot : Function.Injective slot := Subtype.val_injective.comp e.injective
  have himage : (Finset.Iio l).image slot =
      (positions w a).filter (fun i => i.val < (slot l).val) := by
    ext i
    constructor
    · intro hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨(e k).property, e.strictMono (Finset.mem_Iio.mp hk)⟩
    · intro hi
      obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hi
      let k := e.symm ⟨i, hmem⟩
      have he : e k = ⟨i, hmem⟩ := e.apply_symm_apply _
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Iio.mpr (e.lt_iff_lt.mp ?_), congrArg Subtype.val he⟩
      rw [he]
      exact hlt
  calc
    _ = ((Finset.Iio l).image slot).card := congrArg Finset.card himage.symm
    _ = (Finset.Iio l).card := Finset.card_image_of_injective _ hslot
    _ = l.val := Fin.card_Iio l

end Crossing.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingCellProfile
section
/-!
# Reading a profile selector in a private cell

The sparse address map reads consecutive copies and lanes at their declared
strides. Its little-endian label and prefix count agree with the physical
selector decoder and occurrence ordinal for every bank assignment, including
an empty selector when the alphabet has one term.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile.Cell

open CellSparse
variable {A j b : ℕ}

private theorem lanes_eq_ofFn (s : Port) (i width : ℕ) :
    s.lanes i width = List.ofFn (fun l : Fin width => s.atBit i l.val) := by
  apply List.ext_getElem
  · simp [Port.lanes]
  · intro n hn hm
    simp [Port.lanes]

/-- The physical selector obtained by reading each advertised cell-bank port. -/
def selector (bank : ℕ → Bool) (s : Port) :
    Fin j → Fin (Nat.clog 2 A) → Fin 2 :=
  fun i l => finTwoEquiv.symm (bank (s.atBit i l))

/-- The sparse label is the unsigned index of the same physical selector code. -/
theorem label_selector (bank : ℕ → Bool) (s : Port) (i : Fin j) :
    label bank s (Nat.clog 2 A) i =
      (finFunctionFinEquiv (selector (A := A) (j := j) bank s i)).val := by
  rw [label, lanes_eq_ofFn, word_ofFn]
  rfl

/-- Decoding a physical word is equivalent to equality of all its sparse numeric labels. -/
theorem decode_selector_iff (bank : ℕ → Bool) (s : Port) (w : Fin j → Fin A) :
    decode (selector bank s) = some w ↔
      ∀ i : Fin j, label bank s (Nat.clog 2 A) i = (w i).val := by
  rw [decode_eq_some_iff]
  constructor
  · intro h i
    rw [label_selector, congrFun h i]
    simp [encode]
  · intro h
    funext i
    apply finFunctionFinEquiv.injective
    apply Fin.ext
    simpa only [encode, Equiv.apply_symm_apply, Fin.val_castLE, label_selector] using h i

/-- The ordinal computed by scanning the record equals the physical prefix
histogram on every prefix of a decoded word. -/
theorem earlier_eq_prefixCount (bank : ℕ → Bool) (s : Port) {w : Fin j → Fin A}
    (hw : decode (selector bank s) = some w) (a : Fin A) {n : ℕ} (hn : n ≤ j) :
    earlier bank s (Nat.clog 2 A) a.val n = prefixCount w n a := by
  induction n with
  | zero => simp [earlier, prefixCount_zero]
  | succ n ih =>
    let i : Fin j := ⟨n, hn⟩
    have he := (decode_selector_iff bank s w).mp hw i
    have hr := prefixCount_step w i a
    change prefixCount w (n + 1) a = _ at hr
    rw [hr, ← ih (by omega)]
    simp only [earlier, List.range_succ, List.map_append, List.map_singleton, List.count_append]
    rw [show label bank s (Nat.clog 2 A) n = (w i).val from he]
    simp [List.count_cons, Fin.ext_iff]

/-- The sparse header accepts exactly the physical words with the advertised histogram. -/
theorem header_iff (bank : ℕ → Bool) (s : Port) (p : Fin A → ℕ) :
    ((∀ i < j, label bank s (Nat.clog 2 A) i < A) ∧
      ∀ a : Fin A, earlier bank s (Nat.clog 2 A) a.val j = p a) ↔
    ∃ w : Fin j → Fin A, decode (selector bank s) = some w ∧ histogram w = p := by
  constructor
  · rintro ⟨hlabel, hhist⟩
    let w (i : Fin j) : Fin A := ⟨label bank s (Nat.clog 2 A) i, hlabel i i.isLt⟩
    have hw := (decode_selector_iff bank s w).mpr (fun _ => rfl)
    refine ⟨w, hw, funext fun a => ?_⟩
    rw [← prefixCount_end w a, ← earlier_eq_prefixCount bank s hw a le_rfl]
    exact hhist a
  · rintro ⟨w, hw, hp⟩
    refine ⟨fun i hi => ?_, fun a => ?_⟩
    · rw [show label bank s (Nat.clog 2 A) i = (w ⟨i, hi⟩).val from
        (decode_selector_iff bank s w).mp hw ⟨i, hi⟩]
      exact (w ⟨i, hi⟩).isLt
    · rw [earlier_eq_prefixCount bank s hw a le_rfl, prefixCount_end, hp]

/-- Feeders in the cell's assignment bank, ordered by each term's occurrences. -/
def feeders (p : Fin A → ℕ) (bank : ℕ → Bool) (ports : Fin A → Port) :
    ∀ a, Fin (p a) → Fin b → Bool := fun a i l => bank ((ports a).atBit i l)

/-- The bundle of original external copy slots read from the cell bank. -/
def external (bank : ℕ → Bool) (original : Port) : Fin (j * b) → Bool :=
  blocks.symm fun i l => bank (original.atBit i l)

/-- One sparse ordinal-routing rule per term, using the same source bundle. -/
def routes (A b : ℕ) (original : Port) (compact : Fin A → Port) : List Route :=
  List.ofFn fun a => ⟨a.val, b, original, compact a⟩

/-- After decoding the header, all sparse lane comparisons are exactly the
physical terminal's one-copy block comparisons. -/
private theorem routes_iff (bank : ℕ → Bool) (s original : Port) (compact : Fin A → Port)
    {w : Fin j → Fin A} {p : Fin A → ℕ} (hd : decode (selector bank s) = some w)
    (hp : histogram w = p) :
    (∀ r ∈ routes A b original compact, r.term < A ∧
      ∀ i < j, label bank s (Nat.clog 2 A) i = r.term →
        ∀ l < r.lanes, bank (r.original.atBit i l) =
          bank (r.compact.atBit (earlier bank s (Nat.clog 2 A) r.term i) l)) ↔
    ∀ a i, feeders (b := b) p bank compact a i =
      blocks (external (j := j) bank original) (slots w a hp i) := by
  simp only [routes, List.forall_mem_ofFn_iff, Fin.isLt, true_and, external, Equiv.apply_symm_apply]
  constructor
  · intro h a i
    let k := (slots w a hp i).val
    have hsel : w k = a := (Finset.mem_filter.mp (slots w a hp i).property).2
    have hlabel : label bank s (Nat.clog 2 A) k = a.val :=
      ((decode_selector_iff bank s w).mp hd k).trans (congrArg Fin.val hsel)
    have hord : earlier bank s (Nat.clog 2 A) a.val k = i.val := by
      rw [earlier_eq_prefixCount bank s hd a k.isLt.le]
      exact prefixCount_slot w hp a i
    funext l
    simpa only [hord, feeders] using (h a k k.isLt hlabel l l.isLt).symm
  · intro h a n hn hl l hlt
    let k : Fin j := ⟨n, hn⟩
    have hsel : w k = a := Fin.ext (((decode_selector_iff bank s w).mp hd k).symm.trans hl)
    let v : positions w a := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsel⟩⟩
    let i := (slots w a hp).symm v
    have hk : (slots w a hp i).val = k := congrArg Subtype.val ((slots w a hp).apply_symm_apply v)
    have hord : earlier bank s (Nat.clog 2 A) a.val n = i.val := by
      rw [earlier_eq_prefixCount bank s hd a hn.le]
      change prefixCount w k.val a = i.val
      rw [← hk]
      exact prefixCount_slot w hp a i
    rw [hord]
    simpa only [feeders, hk] using (congrFun (h a i) (⟨l, hlt⟩ : Fin b)).symm

/-- Reading a row of the explicit public histogram gives its actual multiplicity. -/
theorem histRow_iff (f : ℕ → ℕ) (p : Fin A → ℕ) :
    (∀ a : Fin (List.ofFn p).length, f a.val = (List.ofFn p)[a.val]) ↔
      ∀ a : Fin A, f a.val = p a := by
  constructor
  · intro h a
    let a' : Fin (List.ofFn p).length := ⟨a.val, by simp⟩
    simpa [a'] using h a'
  · intro h a
    let a' : Fin A := ⟨a.val, by simpa using a.isLt⟩
    simpa [a'] using h a'

/-- The sparse terminal record has precisely the acceptance predicate of
the physical terminal table for the explicit selector, feeder and input ports. -/
theorem terminal_record_iff (bank : ℕ → Bool) (s original : Port) (compact : Fin A → Port)
    (j b : ℕ) (p : Fin A → ℕ) :
    profileValid bank j s (Nat.clog 2 A) (List.ofFn p) (routes A b original compact) ↔
      terminalTest p (selector bank s) (feeders p bank compact) (external (j := j) (b := b) bank original) := by
  simp only [profileValid, List.length_ofFn]
  have hhrow := histRow_iff (fun a => earlier bank s (Nat.clog 2 A) a j) p
  constructor
  · rintro ⟨hl, hh, hr⟩
    obtain ⟨w, hd, hp⟩ := (header_iff bank s p).mp ⟨hl, hhrow.mp hh⟩
    exact ⟨w, hp, hd, (routes_iff bank s original compact hd hp).mp hr⟩
  · rintro ⟨w, hp, hd, hr⟩
    have h := (header_iff bank s p).mpr ⟨w, hd, hp⟩
    exact ⟨h.1, hhrow.mpr h.2, (routes_iff bank s original compact hd hp).mpr hr⟩

end Crossing.Profile.Cell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingCellProfileRecords
section
/-!
# Sparse records for the profile origin and its terminals

Each terminal needs one profile record. The origin reads a route-free profile
on its reference spoke and compares all selector spokes with that spoke.
The resulting record predicates equal the local physical network tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile.Cell

open CellSparse
open scoped Classical
variable {A j D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {K : Type*} [CommSemiring K]

/-- One private cell record at a terminal, with one compact feeder for each term. -/
def terminalRecord (j b : ℕ) (p : Fin A → ℕ) (s original : Port) (compact : Fin A → Port) :
    Record :=
  .profile j s (Nat.clog 2 A) (List.ofFn p) (routes A b original compact)

/-- One reference header and one whole-selector equality per terminal spoke. -/
noncomputable def originRecords (j : ℕ) (p : Fin A → ℕ) (first : P) (spokes : P → Port) :
    List Record :=
  .profile j (spokes first) (Nat.clog 2 A) (List.ofFn p) [] ::
    List.ofFn fun i : Fin (Fintype.card P) =>
      .equal j (Nat.clog 2 A) (spokes ((Fintype.equivFin P).symm i)) (spokes first)

/-- Equality of all addressed binary lanes is exactly equality of the physical selector blocks. -/
theorem equalValid_selector (bank : ℕ → Bool) (s t : Port) (j A : ℕ) :
    equalValid bank j (Nat.clog 2 A) s t ↔
      selector (A := A) (j := j) bank s = selector bank t := by
  constructor
  · intro h
    funext i l
    exact congrArg finTwoEquiv.symm (h i i.isLt l l.isLt)
  · intro h i hi l hl
    exact finTwoEquiv.symm.injective (congrFun (congrFun h (⟨i, hi⟩ : Fin j))
      (⟨l, hl⟩ : Fin (Nat.clog 2 A)))

/-- The route-free reference record checks exactly the common selector's codes and counts. -/
theorem reference_record_iff (bank : ℕ → Bool) (s : Port) (j : ℕ) (p : Fin A → ℕ) :
    profileValid bank j s (Nat.clog 2 A) (List.ofFn p) [] ↔
      ∃ w : Fin j → Fin A, decode (selector bank s) = some w ∧ histogram w = p := by
  simp only [profileValid, List.length_ofFn, List.not_mem_nil, false_implies, implies_true, and_true]
  exact (and_congr_right fun _ => histRow_iff (fun a => earlier bank s (Nat.clog 2 A) a j) p).trans
    (header_iff bank s p)

/-- Simultaneous validity of the origin's sparse records is exactly the origin table predicate. -/
theorem origin_records_iff (bank : ℕ → Bool) (j : ℕ) (p : Fin A → ℕ) (first : P)
    (spokes : P → Port) (boxes : List (List Factor)) :
    (∀ r ∈ originRecords j p first spokes, r.Valid boxes bank) ↔
      originTest (j := j) first p (fun u => selector bank (spokes u)) := by
  simp only [originRecords, List.forall_mem_cons, Record.Valid, List.forall_mem_ofFn_iff,
    reference_record_iff, equalValid_selector]
  constructor
  · rintro ⟨⟨w, hd, hp⟩, hs⟩
    have he (u : P) : selector (A := A) (j := j) bank (spokes u) = selector bank (spokes first) := by
      simpa using hs (Fintype.equivFin P u)
    refine ⟨w, ?_, hp⟩
    rw [readSpokes, ite_eq_left he]
    exact hd
  · rintro ⟨w, hd, hp⟩
    have hb := (readSpokes_eq_some_iff first _ w).1 hd
    refine ⟨⟨w, (decode_eq_some_iff _ w).2 (congrFun hb first), hp⟩, fun i => ?_⟩
    exact (congrFun hb _).trans (congrFun hb first).symm

variable (N : Fin A → Network D P bits) (place : P → EuclideanSpace ℝ (Fin D))
variable (hball : ∀ u, ‖place u‖ ≤ 1) (p : Fin A → ℕ) (first : P) (T : ∀ a, (N a).Tables K)
variable (y : (network N place hball j p).Assignment) (x : Ports (fun u => j * bits u))

/-- Evaluating the actual terminal table agrees with the sparse record whenever
its selector, external bundle and compact feeders address those physical ports. -/
theorem terminal_read_record (u : P) (bank : ℕ → Bool) (s original : Port)
    (compact : Fin A → Port) (boxes : List (List Factor))
    (hs : selector bank s = (assignmentEquiv N place hball j p y).1 u)
    (hf : feeders p bank compact = fun a i => (assignmentEquiv N place hball j p y).2.1 a i u)
    (hx : external (j := j) (b := bits u) bank original = x u) :
    (network N place hball j p).read (tables N place hball j p first T) y x (.inr (.inl u)) =
      if (terminalRecord j (bits u) p s original compact).Valid boxes bank then 1 else 0 := by
  change (if terminalTest p ((assignmentEquiv N place hball j p y).1 u)
      (fun a i => (assignmentEquiv N place hball j p y).2.1 a i u) (x u) then 1 else 0) = _
  rw [← hs, ← hf, ← hx]
  rw [terminalRecord, Record.Valid, terminal_record_iff]

/-- Evaluating the actual origin table agrees with its sparse row list when
the origin reads the same selector bundles at its physical spokes. -/
theorem origin_read_records (bank : ℕ → Bool) (spokes : P → Port) (boxes : List (List Factor))
    (hs : (fun u => selector bank (spokes u)) = (assignmentEquiv N place hball j p y).1) :
    (network N place hball j p).read (tables N place hball j p first T) y x (.inl ()) =
      if ∀ r ∈ originRecords j p first spokes, r.Valid boxes bank then 1 else 0 := by
  change (if originTest first p (assignmentEquiv N place hball j p y).1 then 1 else 0) = _
  rw [← hs]
  have h := origin_records_iff bank j p first spokes boxes
  by_cases ho : originTest (j := j) first p (fun u => selector bank (spokes u))
  · rw [ite_eq_left ho, ite_eq_left (h.mpr ho)]
  · rw [ite_eq_right ho, ite_eq_right (mt h.mp ho)]

end Crossing.Profile.Cell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentBucketOrder
section
/-!
# Stable addresses for sparse fragment records

The count pass allocates one contiguous interval per cell. The scatter pass appends each
input record at the current cursor of its cell. The resulting order is exactly the
original input order restricted to that cell, including when some or all cells are empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open Crossing.Profile

variable {n cells : ℕ} (w : Fin n → Fin cells)

/-- Number of records assigned to a cell. -/
abbrev count := histogram w

/-- Number of records assigned to a cell among inputs strictly before position `t`. -/
abbrev prior := prefixCount w

/-- Exclusive prefix sum of the cell counts. -/
def start (k : ℕ) : ℕ :=
  ∑ c ∈ Finset.range k, if h : c < cells then count w ⟨c,h⟩ else 0

/-- The prefix scan starts at address zero. -/
theorem start_zero : start w 0 = 0 := by simp [start]

/-- Advancing to the next cell adds the complete width of the current cell. -/
theorem start_step (c : Fin cells) : start w (c.val+1) = start w c.val + count w c := by
  simp [start, Finset.sum_range_succ, c.isLt]

/-- Every input record contributes one to the sum of the cell counts. -/
theorem sum_count : ∑ c, count w c = n := by
  simpa only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.cast_id] using (cableWidth w rfl (fun _ => 1)).symm

/-- The exclusive prefix just past the last cell is the number of records. -/
theorem start_end : start w cells = n := (Finset.sum_fin_eq_sum_range (count w)).symm.trans (sum_count w)

/-- All cell-local write cursors start at zero. -/
theorem prior_zero (c : Fin cells) : prior w 0 c = 0 := prefixCount_zero w c

/-- Reading one record increments precisely the cursor of its own cell. -/
theorem prior_step (i : Fin n) (c : Fin cells) :
    prior w (i.val+1) c = prior w i.val c + if w i = c then 1 else 0 :=
  prefixCount_step w i c

/-- When the scatter finishes, each cell has received its entire allocated count. -/
theorem prior_end (c : Fin cells) : prior w n c = count w c := prefixCount_end w c

def inputSlot : (Σ c, Fin (count w c)) ≃ Fin n :=
  (Equiv.sigmaCongrRight fun c => (slots w c rfl).toEquiv.trans
    (Equiv.subtypeEquivRight fun i => by simp [positions] : positions w c ≃ {i // w i = c})).trans
    (Equiv.sigmaFiberEquiv w)

def outputSlot : (Σ c, Fin (count w c)) ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr (sum_count w))

/-- The flattened address of a particular entry of the contiguous cell block. -/
def cellPos (c : Fin cells) (k : Fin (count w c)) : Fin n := outputSlot w ⟨c,k⟩

/-- Block address as computed by the exclusive prefix scan. -/
theorem cellPos_val (c : Fin cells) (k : Fin (count w c)) :
    (cellPos w c k).val = start w c.val + k.val := by
  change (finSigmaFinEquiv (n := count w) ⟨c,k⟩).val = _
  rw [finSigmaFinEquiv_apply, start, Finset.sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [dite_eq_left (a.isLt.trans c.isLt)]
  rfl

/-- Stable scatter, as a bijection from input row IDs onto the allocated output addresses. -/
def dest : Fin n ≃ Fin n := (inputSlot w).symm.trans (outputSlot w)

/-- The native destination is the cell base plus its cursor before the current record. -/
theorem dest_val (i : Fin n) : (dest w i).val = start w (w i).val + prior w i.val (w i) := by
  obtain ⟨⟨c,k⟩,rfl⟩ := (inputSlot w).surjective i
  have own : w (inputSlot w ⟨c,k⟩) = c := by
    exact (Finset.mem_filter.mp (slots w c rfl k).property).2
  have offset : prior w (inputSlot w ⟨c,k⟩).val c = k.val := prefixCount_slot w rfl c k
  rw [own, offset]
  simpa only [dest, cellPos, Equiv.trans_apply, Equiv.symm_apply_apply] using cellPos_val w c k

private theorem read_cell (c : Fin cells) (k : Fin (count w c)) :
    (dest w).symm (cellPos w c k) = (positions w c).orderEmbOfFin (rfl : _ = count w c) k := by
  change (inputSlot w) ((outputSlot w).symm ((outputSlot w) ⟨c,k⟩)) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem sorted_positions (c : Fin cells) :
    (positions w c).sort = (List.finRange n).filter fun i => w i = c := by
  let ids := (List.finRange n).filter fun i => w i = c
  have positions_eq : positions w c = ids.toFinset := by
    ext i
    simp [positions, ids]
  rw [positions_eq]
  apply (List.toFinset_sort (· ≤ ·) ((List.nodup_finRange _).filter _)).mpr
  apply List.Pairwise.filter
  rw [← Fin.sort_univ]
  exact Finset.pairwise_sort _ _

/-- Reading the scattered records across a cell gives exactly the original rows filtered
to this cell, in their original order. Payloads can be arbitrary, including repeated records. -/
theorem stable_cell {A : Type*} (value : Fin n → A) (c : Fin cells) :
    (List.finRange (count w c)).map (fun k => value ((dest w).symm (cellPos w c k))) =
      ((List.finRange n).filter fun i => w i = c).map value := by
  simp_rw [read_cell]
  have ids := (Finset.listMap_orderEmbOfFin_finRange (positions w c) (rfl : _ = count w c)).trans
    (sorted_positions w c)
  simpa only [List.map_map, Function.comp_def] using congrArg (List.map value) ids

end FragmentBucket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingCellProfileBank
section
/-!
# Concrete assignment banks for physical profile sites

For the local comparison a bank can be laid out as a finite collection of
fixed-stride rows. Each row stores its blocks consecutively. Padding has the
unique default value false. This realizes the sparse records for every actual
assignment, including zero-width bundles and terms of multiplicity zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile.Cell

open CellSparse
open scoped Classical
variable {R : Type*} [Fintype R]

/-- Rectangular slices addressed by sparse ports. -/
structure BankLayout (R : Type*) where
  /-- Number of blocks on each slice. -/
  copies : R → ℕ
  /-- Number of bits in each block. -/
  lanes : R → ℕ

/-- A fixed row stride containing every slice of the bank. -/
def BankLayout.stride (L : BankLayout R) := ∑ r, L.copies r * L.lanes r

/-- Explicit strided port for one slice. -/
noncomputable def BankLayout.port (L : BankLayout R) (r : R) : Port :=
  ⟨(Fintype.equivFin R r).val * L.stride, L.lanes r, 1⟩

/-- The physical block data stored at the addresses in a layout. -/
abbrev BankLayout.Data (L : BankLayout R) := ∀ r, Fin (L.copies r) → Fin (L.lanes r) → Bool

theorem fits (L : BankLayout R) (r : R) : L.copies r * L.lanes r ≤ L.stride :=
  Finset.single_le_sum (fun i _ => Nat.zero_le (L.copies i * L.lanes i)) (Finset.mem_univ r)

noncomputable def bitIndex (L : BankLayout R)
    (z : Σ r, Fin (L.copies r) × Fin (L.lanes r)) : Fin (Fintype.card R * L.stride) :=
  finProdFinEquiv (Fintype.equivFin R z.1, (finProdFinEquiv z.2).castLE (fits L z.1))

private theorem bitIndex_injective (L : BankLayout R) : Function.Injective (bitIndex L) := by
  rintro ⟨r, a⟩ ⟨s, b⟩ h
  have he := finProdFinEquiv.injective h
  have hrs : r = s := (Fintype.equivFin R).injective (congrArg Prod.fst he)
  subst s
  have hab : a = b := finProdFinEquiv.injective (Fin.ext (congrArg (fun z => z.2.val) he))
  subst b
  rfl

private theorem bitIndex_val (L : BankLayout R) (r : R) (i : Fin (L.copies r)) (k : Fin (L.lanes r)) :
    (bitIndex L ⟨r, (i, k)⟩).val = (L.port r).atBit i k := by
  change k.val + L.lanes r * i.val + L.stride * (Fintype.equivFin R r).val =
    (Fintype.equivFin R r).val * L.stride + i.val * L.lanes r + k.val * 1
  ring

/-- Every active sparse address is in the allocated finite row bank. -/
theorem BankLayout.atBit_lt (L : BankLayout R) (r : R) (i : Fin (L.copies r))
    (k : Fin (L.lanes r)) : (L.port r).atBit i k < Fintype.card R * L.stride := by
  rw [← bitIndex_val L r i k]
  exact (bitIndex L ⟨r, (i,k)⟩).isLt

/-- Store all the slices and fill every unused bank address with zero. -/
noncomputable def BankLayout.bank (L : BankLayout R) (y : L.Data) : ℕ → Bool :=
  Function.extend (fun z => (bitIndex L z).val) (fun z => y z.1 z.2.1 z.2.2) (fun _ => false)

/-- Reading any lane at its sparse address returns the corresponding physical bit. -/
theorem BankLayout.bank_atBit (L : BankLayout R) (y : L.Data) (r : R)
    (i : Fin (L.copies r)) (k : Fin (L.lanes r)) :
    L.bank y ((L.port r).atBit i k) = y r i k := by
  rw [← bitIndex_val L r i k]
  exact (Fin.val_injective.comp (bitIndex_injective L)).extend_apply _ _ ⟨r, (i,k)⟩

variable {A j b : ℕ}

/-- Terminal rows for the selector, original input, and each compact feeder, respectively. -/
def terminalLayout (j b : ℕ) (p : Fin A → ℕ) : BankLayout (Unit ⊕ Unit ⊕ Fin A) where
  copies := Sum.elim (fun _ => j) (Sum.elim (fun _ => j) p)
  lanes := Sum.elim (fun _ => Nat.clog 2 A) (fun _ => b)

/-- With a genuine histogram the allocated row stride is linear in multiplicity.
It includes the selector, all original slots, and all compact term slots. -/
theorem terminalStride (j b : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j) :
    (terminalLayout j b p).stride = j * (Nat.clog 2 A + 2 * b) := by
  unfold BankLayout.stride
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
  change j * Nat.clog 2 A + (j * b + ∑ a, p a * b) = _
  rw [← Finset.sum_mul, hp]
  ring

/-- A terminal's three kinds of physical bit bundles in its sparse layout. -/
def terminalData (p : Fin A → ℕ) (s : Fin j → Fin (Nat.clog 2 A) → Fin 2)
    (f : ∀ a, Fin (p a) → Fin b → Bool) (x : Fin (j*b) → Bool) : (terminalLayout j b p).Data
  | .inl () => fun i k => finTwoEquiv (s i k)
  | .inr (.inl ()) => blocks x
  | .inr (.inr a) => f a

/-- The terminal descriptor expressed entirely in this layout's bit addresses. -/
noncomputable def canonicalTerminalRecord (j b : ℕ) (p : Fin A → ℕ) : Record :=
  let L := terminalLayout j b p
  terminalRecord j b p (L.port (.inl ())) (L.port (.inr (.inl ()))) (fun a => L.port (.inr (.inr a)))

/-- The canonical terminal bank realizes the physical predicate with no address-agreement premise. -/
theorem canonical_terminal_iff (boxes : List (List Factor)) (p : Fin A → ℕ)
    (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) (f : ∀ a, Fin (p a) → Fin b → Bool)
    (x : Fin (j*b) → Bool) :
    (canonicalTerminalRecord j b p).Valid boxes ((terminalLayout j b p).bank (terminalData p s f x)) ↔
      terminalTest p s f x := by
  let L := terminalLayout j b p
  let y := terminalData p s f x
  have hs : selector (A := A) (j := j) (L.bank y) (L.port (.inl ())) = s := by
    funext i k
    exact congrArg finTwoEquiv.symm (L.bank_atBit y (.inl ()) i k) |>.trans (finTwoEquiv.symm_apply_apply _)
  have hf : feeders (b := b) p (L.bank y) (fun a => L.port (.inr (.inr a))) = f := by
    funext a i k
    exact L.bank_atBit y (.inr (.inr a)) i k
  have hx : external (j := j) (b := b) (L.bank y) (L.port (.inr (.inl ()))) = x := by
    apply blocks.injective
    funext i k
    rw [external, Equiv.apply_symm_apply]
    exact L.bank_atBit y (.inr (.inl ())) i k
  change profileValid (L.bank y) j _ _ _ _ ↔ _
  rw [terminal_record_iff, hs, hf, hx]

variable {P : Type} [Fintype P]

/-- The origin has one row of selector blocks per spoke. -/
def originLayout (P : Type) (j A : ℕ) : BankLayout P where
  copies := fun _ => j
  lanes := fun _ => Nat.clog 2 A

/-- Only the fixed number of terminal selector bundles enters the origin stride. -/
theorem originStride (j A : ℕ) : (originLayout P j A).stride =
    Fintype.card P * (j * Nat.clog 2 A) := by
  simp [originLayout, BankLayout.stride]

/-- The canonical origin bank realizes the physical predicate for every spoke assignment. -/
theorem canonical_origin_iff (boxes : List (List Factor)) (p : Fin A → ℕ) (first : P)
    (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    (∀ r ∈ originRecords j p first (originLayout P j A).port,
      r.Valid boxes ((originLayout P j A).bank (fun u i k => finTwoEquiv (s u i k)))) ↔
      originTest first p s := by
  rw [origin_records_iff]
  have hs : (fun u => selector (j := j) (A := A)
      ((originLayout P j A).bank (fun u i k => finTwoEquiv (s u i k))) ((originLayout P j A).port u)) = s := by
    funext u i k
    exact congrArg finTwoEquiv.symm ((originLayout P j A).bank_atBit _ u i k) |>.trans
      (finTwoEquiv.symm_apply_apply _)
  rw [hs]

end Crossing.Profile.Cell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPadding
section
/-! # Canonical zero padding of sparse profile banks

The fixed-stride profile layout reserves one row for each bundle. A single
zero record constrains the whole unused suffix of each row. Consequently
padding cannot increase the number of admissible private assignments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open Crossing.Profile.Cell CellSparse
open scoped Classical

variable {R : Type*} [Fintype R] (L : BankLayout R)

/-- Occupied prefix of a row of the profile layout. -/
def active (r : R) : ℕ := L.copies r * L.lanes r

/-- Linear bit position in a reserved row. -/
noncomputable def address (r : R) (k : ℕ) : ℕ := (Fintype.equivFin R r).val * L.stride + k

/-- The one suffix descriptor required for this row, including empty suffixes. -/
noncomputable def padding (r : R) : Record :=
  .zero 1 (L.stride - active L r) ⟨address L r (active L r),0,1⟩

/-- Checking the suffix descriptor forces precisely the reserved but unused slots. -/
theorem padding_valid (r : R) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (padding L r).Valid boxes bank ↔
      ∀ k, active L r ≤ k → k < L.stride → bank (address L r k) = false := by
  constructor
  · intro h k hlo hhi
    have hz := h 0 (by decide) (k-active L r) (by omega)
    simpa only [Port.atBit,zero_mul,add_zero,mul_one,address,Nat.add_assoc,Nat.add_sub_of_le hlo] using hz
  · intro h i hi k hk
    have hzero : i = 0 := by omega
    subst i
    have hv := h (active L r+k) (Nat.le_add_right _ _) (by omega)
    simpa [Port.atBit,address,Nat.add_assoc] using hv

private theorem active_le (r : R) : active L r ≤ L.stride :=
  Finset.single_le_sum (fun i _ => Nat.zero_le (L.copies i * L.lanes i)) (Finset.mem_univ r)

private noncomputable def rowSlot (r : R) (k : Fin L.stride) : Fin (Fintype.card R * L.stride) :=
  finProdFinEquiv (Fintype.equivFin R r,k)

private theorem rowSlot_val (r : R) (k : Fin L.stride) : (rowSlot L r k).val = address L r k.val := by
  simp [rowSlot,address,Nat.mul_comm,Nat.add_comm]

noncomputable def slotData (y : L.Data) (r : R) (k : Fin L.stride) : Bool :=
  if h : k.val < active L r then
    let b := finProdFinEquiv.symm (⟨k.val,h⟩ : Fin (L.copies r * L.lanes r))
    y r b.1 b.2
  else false

noncomputable def packed (y : L.Data) (z : Fin (Fintype.card R * L.stride)) : Bool :=
  let a := finProdFinEquiv.symm z
  slotData L y ((Fintype.equivFin R).symm a.1) a.2

/-- Store the actual finite physical data and zero all unused bits. -/
noncomputable def paddedBank (y : L.Data) (t : ℕ) : Bool :=
  if h : t < Fintype.card R * L.stride then packed L y ⟨t,h⟩ else false

private theorem padded_address (y : L.Data) (r : R) (k : Fin L.stride) :
    paddedBank L y (address L r k.val) =
      if h : k.val < active L r then
        let b := finProdFinEquiv.symm (⟨k.val,h⟩ : Fin (L.copies r * L.lanes r))
        y r b.1 b.2 else false := by
  rw [← rowSlot_val L r k]
  rw [paddedBank,dite_eq_left (rowSlot L r k).isLt]
  change packed L y (rowSlot L r k) = _
  simp only [packed,rowSlot,Equiv.symm_apply_apply]
  rfl

/-- The exact finite assignment satisfies each of the padding records. -/
theorem padded_valid (y : L.Data) (boxes : List (List Factor)) (r : R) :
    (padding L r).Valid boxes (paddedBank L y) := by
  rw [padding_valid]
  intro k hlo hhi
  rw [padded_address L y r ⟨k,hhi⟩, dite_eq_right (Nat.not_lt.mpr hlo)]

private theorem lane_address (r : R) (i : Fin (L.copies r)) (k : Fin (L.lanes r)) :
    (L.port r).atBit i k = address L r (finProdFinEquiv (i,k)).val := by
  simp [BankLayout.port,Port.atBit,address,Nat.add_assoc,Nat.mul_comm,Nat.add_comm]

/-- Every occupied bit reads exactly the old physical bundle bit. -/
theorem padded_read (y : L.Data) (r : R) (i : Fin (L.copies r)) (k : Fin (L.lanes r)) :
    paddedBank L y ((L.port r).atBit i k) = y r i k := by
  let u := finProdFinEquiv (i,k)
  let k' : Fin L.stride := ⟨u.val,u.isLt.trans_le (active_le L r)⟩
  have hu : k'.val < active L r := u.isLt
  rw [lane_address]
  change paddedBank L y (address L r k'.val) = _
  rw [padded_address L y r k', dite_eq_left hu]
  change y r (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 = _
  simp [u]

/-- The physical data and the suffix checks uniquely determine the entire allocated bank. -/
theorem padded_unique (y : L.Data) (boxes : List (List Factor)) (bank : ℕ → Bool)
    (hpad : ∀ r, (padding L r).Valid boxes bank)
    (hread : ∀ r (i : Fin (L.copies r)) (k : Fin (L.lanes r)), bank ((L.port r).atBit i k) = y r i k)
    {t : ℕ} (ht : t < Fintype.card R * L.stride) : bank t = paddedBank L y t := by
  obtain ⟨⟨a,k⟩,ha⟩ := finProdFinEquiv.surjective (⟨t,ht⟩ : Fin (Fintype.card R * L.stride))
  let r := (Fintype.equivFin R).symm a
  have hr : address L r k.val = t := by
    rw [← rowSlot_val]
    simpa [rowSlot,r] using congrArg Fin.val ha
  rw [← hr]
  by_cases h : k.val < active L r
  · obtain ⟨⟨i,v⟩,hv⟩ := finProdFinEquiv.surjective (⟨k.val,h⟩ : Fin (L.copies r * L.lanes r))
    have hpos : (L.port r).atBit i v = address L r k.val := by rw [lane_address,hv]
    rw [← hpos, hread, padded_read]
  · have hlow := Nat.le_of_not_gt h
    exact ((padding_valid L r boxes bank).mp (hpad r) k hlow k.isLt).trans
      (((padding_valid L r boxes _).mp (padded_valid L y boxes r) k hlow k.isLt).symm)

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGrid
section
/-! # Uniform directed neighbor cables in Proposition 7.2

On each allowed directed neighbor pair a single public cable carries a word of width
`H`. The local tables read the private subwords and pin every unused bit to zero at
both endpoints. Thus the directory and the public cable widths depend only on the host.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {Q : Type} [Fintype Q] (source target : Q → N.Site) (H : ℕ)

/-- The public directory has one equal-width cable for each directed host channel.
External ports and site positions keep the numbering of the cell network. -/
abbrev uniformGrid : Network D P bits where
  Site := N.Site
  Edge := Q
  finiteSite := N.finiteSite
  finiteEdge := inferInstance
  src := source
  dst := target
  width := fun _ => H
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- A private assignment of fine wires to public channels. Each fine wire uses a
channel with precisely its endpoints, and the full bit load fits on the public cable. -/
structure ChannelPacking where
  /-- Which public cable carries a fine wire. -/
  channel : N.Edge → Q
  /-- The fine source is the initial public endpoint. -/
  src_eq : ∀ e, source (channel e) = N.src e
  /-- The fine target is the terminal public endpoint. -/
  dst_eq : ∀ e, target (channel e) = N.dst e
  /-- A channel can accommodate all its bits, counting every wire at its own width. -/
  load_le : ∀ q, (∑ e : {e : N.Edge // channel e = q}, N.width e.val) ≤ H

variable {N source target H}

namespace ChannelPacking

variable (c : N.ChannelPacking source target H)

abbrev WireBit := (e : N.Edge) × Fin (N.width e)
abbrev FiberBit (q : Q) := {p : WireBit (N := N) // c.channel p.1 = q}

def bitsEquiv (q : Q) : c.FiberBit q ≃
    ((e : {e : N.Edge // c.channel e = q}) × Fin (N.width e.val)) where
  toFun p := ⟨⟨p.val.1, p.property⟩, p.val.2⟩
  invFun p := ⟨⟨p.1.val, p.2⟩, p.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def slot (q : Q) : c.FiberBit q ↪ Fin H :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
    rw [Fintype.card_congr (c.bitsEquiv q), Fintype.card_sigma]
    simpa using c.load_le q))

/-- Each original bit receives a distinct public address on its own directed channel. -/
noncomputable def address : ((e : N.Edge) × Fin (N.width e)) ↪ Q × Fin H :=
  ((Equiv.sigmaFiberEquiv (fun p : WireBit (N := N) => c.channel p.1)).symm.toEmbedding.trans
    (Function.Embedding.sigmaMap (Function.Embedding.refl Q) c.slot)).trans
      (Equiv.sigmaEquivProd Q (Fin H)).toEmbedding

/-- Fill used addresses from the private assignment, and all other addresses with zero. -/
noncomputable def pack (a : N.Assignment) : (N.uniformGrid source target H).Assignment :=
  fun q i => Function.extend c.address (fun p => a p.1 p.2) (fun _ => false) (q,i)

/-- Read every private wire word at its address on the assigned public cable. -/
noncomputable def unpack (z : (N.uniformGrid source target H).Assignment) : N.Assignment :=
  fun e i => z (c.channel e) (c.address ⟨e,i⟩).2

/-- Packing and then reading a private wire recovers its entire word. -/
theorem unpack_pack (a : N.Assignment) : c.unpack (c.pack a) = a := by
  funext e i
  exact c.address.injective.extend_apply (fun p => a p.1 p.2) (fun _ => false) ⟨e,i⟩

/-- The unused positions of this channel must carry zero. -/
def ZeroPad (q : Q) (word : Fin H → Bool) : Prop :=
  ∀ i, (q,i) ∉ Set.range c.address → word i = false

/-- A padded global assignment is precisely the packed version of its private words. -/
theorem zeroPad_iff (z : (N.uniformGrid source target H).Assignment) :
    (∀ q, c.ZeroPad q (z q)) ↔ z = c.pack (c.unpack z) := by
  constructor
  · intro hz
    funext q i
    by_cases h : (q,i) ∈ Set.range c.address
    · obtain ⟨p, hp⟩ := h
      change Function.uncurry z (q,i) = Function.extend c.address _ _ (q,i)
      rw [← hp, c.address.injective.extend_apply]
      rfl
    · exact (hz q i h).trans (Function.extend_apply' (f := c.address) (fun p => c.unpack z p.1 p.2) (fun _ => false) (q,i) h).symm
  · intro hz q i hi
    rw [show z q i = c.pack (c.unpack z) q i from congrFun (congrFun hz q) i]
    exact Function.extend_apply' (f := c.address) (fun p => c.unpack z p.1 p.2) (fun _ => false) (q,i) hi

variable {R : Type*} [CommSemiring R]

/-- At a cell each incident cable is checked for zero padding. The cell then evaluates
its original table on its incident subwords and its own external ports. -/
noncomputable def tables (table : N.Tables R) : (N.uniformGrid source target H).Tables R :=
  fun v a x =>
    if ∀ q : {q : Q // source q = v ∨ target q = v}, c.ZeroPad q.val (a q) then
      table v (fun e i => a ⟨c.channel e.val,
        e.property.imp ((c.src_eq e.val).trans) ((c.dst_eq e.val).trans)⟩ (c.address ⟨e.val,i⟩).2) x
    else 0

private theorem prod_tables (table : N.Tables R) (z : (N.uniformGrid source target H).Assignment)
    (x : Ports bits) :
    (∏ v, (N.uniformGrid source target H).read (c.tables table) z x v) =
      if ∀ q, c.ZeroPad q (z q) then ∏ v, N.read table (c.unpack z) x v else 0 := by
  classical
  by_cases h : ∀ q, c.ZeroPad q (z q)
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro v _
    exact ite_eq_left (fun q : {q : Q // source q = v ∨ target q = v} => h q.val)
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨q,hq⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ (source q))
    exact ite_eq_right (fun hall => hq (hall ⟨q, Or.inl rfl⟩))

/-- Bundling parallel fine wires into one padded cable per allowed directed neighbor
preserves every tensor entry, in particular over any polynomial semiring of private entries. -/
theorem value_uniformGrid (table : N.Tables R) (x : Ports bits) :
    (N.uniformGrid source target H).value (c.tables table) x = N.value table x := by
  classical
  unfold value
  simp_rw [c.prod_tables]
  rw [← Finset.sum_filter]
  have himg : Finset.univ.filter (fun z => ∀ q, c.ZeroPad q (z q)) =
      Finset.univ.image c.pack := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      exact ⟨c.unpack z, ((c.zeroPad_iff z).mp hz).symm⟩
    · rintro ⟨a, rfl⟩
      exact (c.zeroPad_iff _).mpr (congrArg c.pack (c.unpack_pack a).symm)
  have inj : Function.Injective c.pack := fun a b hab =>
    (c.unpack_pack a).symm.trans ((congrArg c.unpack hab).trans (c.unpack_pack b))
  rw [himg, Finset.sum_image inj.injOn]
  simp_rw [c.unpack_pack]

end ChannelPacking

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistogramSum
section
/-! # Weighted requests in a sorted key table

Source rows sort before every query row of their key. Query rows have weight
zero, so the run total at each query equals the entire fiber sum, even when
several queries read the same key.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

/-- Sum of every input record at one dynamic address. -/
def bucket {N : ℕ} (key weight : Fin N → ℕ) (address : ℕ) : ℕ :=
  ∑ u : Fin N, if key u = address then weight u else 0

/-- Reordering records cannot affect their per-address total. -/
theorem bucket_perm {N : ℕ} (key weight : Fin N → ℕ) (π : Equiv.Perm (Fin N)) (a : ℕ) :
    bucket (key ∘ π) (weight ∘ π) a = bucket key weight a :=
  Equiv.sum_comp π (fun u => if key u = a then weight u else 0)

/-- Sort-key order implies address order, since the low tag is a single bit. -/
theorem key_mono {N : ℕ} (key : Fin N → ℕ) (tag : Fin N → Bool)
    (sorted : Monotone fun i => 2*key i + (tag i).toNat) : Monotone key := by
  intro i j hij
  have h := sorted hij
  change 2*key i + (tag i).toNat ≤ 2*key j + (tag j).toNat at h
  cases hi : tag i <;> cases hj : tag j <;> simp [hi, hj] at h <;> omega

/-- Sorted nonnegative prefix sums cannot exceed the full bin. -/
theorem segment_le_bucket {N : ℕ} (key weight : ℕ → ℕ)
    (sorted : Monotone fun i : Fin N => key i.val) (j : Fin N) :
    PackedScan.segmentTotal key weight j.val ≤ bucket (fun i : Fin N => key i.val)
      (fun i => weight i.val) (key j.val) := by
  rw [PackedScan.total_eq_sum key weight j.val (fun u v huv hv => sorted
    (show (⟨u, by omega⟩ : Fin N) ≤ ⟨v, by omega⟩ from huv)),
    bucket, Fin.sum_univ_eq_sum_range (fun u => if key u = key j.val then weight u else 0)]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono j.isLt)

/-- All same-key sources occur by the time the scan reaches a query. Later queries
have zero weight. Thus a single prefix scan supplies all repeated reads. -/
theorem segment_eq_bucket {N : ℕ} (key weight : ℕ → ℕ) (tag : Fin N → Bool)
    (sorted : Monotone fun i : Fin N => 2*key i.val + (tag i).toNat)
    (query_zero : ∀ i, tag i = true → weight i.val = 0)
    (j : Fin N) (hj : tag j = true) :
    PackedScan.segmentTotal key weight j.val = bucket (fun i : Fin N => key i.val)
      (fun i => weight i.val) (key j.val) := by
  have hs := key_mono (fun i : Fin N => key i.val) tag sorted
  rw [PackedScan.total_eq_sum key weight j.val (fun u v huv hv => hs
    (show (⟨u, by omega⟩ : Fin N) ≤ ⟨v, by omega⟩ from huv)),
    bucket, Fin.sum_univ_eq_sum_range (fun u => if key u = key j.val then weight u else 0)]
  apply Finset.sum_subset (Finset.range_mono j.isLt)
  intro i hi hbefore
  by_cases he : key i = key j.val
  · rw [ite_eq_left he]
    let l : Fin N := ⟨i, Finset.mem_range.mp hi⟩
    have hlj : j ≤ l := by
      change j.val ≤ i
      have := Finset.mem_range.not.mp hbefore
      omega
    have h := sorted hlj
    change 2 * key j.val + (tag j).toNat ≤ 2 * key i + (tag l).toNat at h
    rw [he, hj, Bool.toNat_true] at h
    apply query_zero l
    cases hc : tag l
    · simp [hc] at h
    · rfl
  · exact ite_eq_right he

end PackedHistogram

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenNetworkCut
section
/-!
# Cutting charged cables and inserting profile networks

A selected cable gives two new slots, one at each of its old endpoint sites.
Imposing equality on the slots recovers the original contraction. Consequently
a sum that realizes the joint wire equality may be inserted even when the
selected cables previously carried selector bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)

/-- Each selected cable has one exposed source slot and one exposed destination slot. -/
abbrev CutPorts (S : Finset N.Edge) := ↥S ⊕ ↥S

/-- Both exposed slots have the original cable's full bit width. -/
abbrev cutWidths (S : Finset N.Edge) : N.CutPorts S → ℕ :=
  Sum.elim (fun e => N.width e.val) (fun e => N.width e.val)

/-- The exterior of the selected cables. It keeps every old site, other
cable, external port, and location. -/
noncomputable def cut (S : Finset N.Edge) :
    Network D (P ⊕ N.CutPorts S) (Sum.elim bits (N.cutWidths S)) where
  Site := N.Site
  Edge := {e : N.Edge // e ∉ S}
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := N.src e.val
  dst e := N.dst e.val
  width e := N.width e.val
  attach := Sum.elim N.attach (Sum.elim (fun e => N.src e.val) (fun e => N.dst e.val))
  position := N.position
  in_ball := N.in_ball

variable {R : Type*} [CommSemiring R]

/-- The local tables in the exterior. At a loop, the old table reads one
index; the equality of the two new slots enforces their common value. -/
noncomputable def cutTables (S : Finset N.Edge) (table : N.Tables R) : (N.cut S).Tables R :=
  fun v a x => table v (fun e =>
    if h : e.val ∈ S then
      if hs : N.src e.val = v then x ⟨.inr (.inl ⟨e.val, h⟩), hs⟩
      else x ⟨.inr (.inr ⟨e.val, h⟩), e.property.resolve_left hs⟩
    else a ⟨⟨e.val, h⟩, e.property⟩) (fun p => x ⟨.inl p.val, p.property⟩)

/-- The joint equality tensor on the cut ends, including the empty cut. -/
noncomputable def cutEquality (S : Finset N.Edge) (s : Ports (N.cutWidths S)) : R :=
  if (fun e : ↥S => s (.inl e)) = (fun e : ↥S => s (.inr e)) then 1 else 0

private def doubled (S : Finset N.Edge) (a : ∀ e : ↥S, Fin (N.width e.val) → Bool) :
    Ports (N.cutWidths S) := joinedPorts a a

private theorem sum_cutEquality (S : Finset N.Edge) (f : Ports (N.cutWidths S) → R) :
    (∑ s, f s * N.cutEquality S s) = ∑ a, f (N.doubled S a) := by
  let half := (e : ↥S) → Fin (N.width e.val) → Bool
  let split : Ports (N.cutWidths S) ≃ half × half :=
    Equiv.sumPiEquivProdPi (fun i : N.CutPorts S => Fin (N.cutWidths S i) → Bool)
  calc
    _ = ∑ q, f (split.symm q) * (if q.1 = q.2 then 1 else 0) :=
      Fintype.sum_equiv split _ _ fun s => by
        rw [split.symm_apply_apply]
        have hcond : ((fun e : ↥S => s (.inl e)) = (fun e : ↥S => s (.inr e))) ↔
            (split s).1 = (split s).2 := Iff.rfl
        by_cases h : (split s).1 = (split s).2
        · simp only [cutEquality, ite_eq_left h, ite_eq_left (hcond.mpr h)]
        · simp only [cutEquality, ite_eq_right h, ite_eq_right (fun he => h (hcond.mp he))]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single a]
      · simp
        apply congrArg f
        funext i
        cases i <;> rfl
      · intro b _ hne
        simp [Ne.symm hne]
      · simp

/-- Equality on all selected cable ends contracts to exactly one shared
assignment per cable in the original graph. -/
theorem value_cut (S : Finset N.Edge) (table : N.Tables R) (x : Ports bits) :
    N.value table x =
      ∑ s, (N.cut S).value (N.cutTables S table) (joinedPorts x s) * N.cutEquality S s := by
  rw [N.sum_cutEquality S]
  let split : N.Assignment ≃ (∀ e : ↥S, Fin (N.width e.val) → Bool) × (N.cut S).Assignment :=
    Equiv.piEquivPiSubtypeProd (fun e : N.Edge => e ∈ S) (fun e => Fin (N.width e) → Bool)
  let weight := fun (a : (∀ e : ↥S, Fin (N.width e.val) → Bool) × (N.cut S).Assignment) =>
    ∏ v, (N.cut S).read (N.cutTables S table) a.2 (joinedPorts x (N.doubled S a.1)) v
  calc
    _ = ∑ a, weight a := by
      unfold Network.value
      refine Fintype.sum_equiv split _ weight ?_
      intro a
      apply Finset.prod_congr rfl
      intro v _
      change table v _ _ = table v _ _
      congr 1
      funext e
      by_cases he : e.val ∈ S
      · by_cases hs : N.src e.val = v <;> simp [he, hs, joinedPorts, doubled, split] <;> rfl
      · simp [he, split]; rfl
    _ = _ := Fintype.sum_prod_type weight

/-- Replacing any finite set of cables of a finite pack by a joint profile
identity preserves its full tensor on every old external assignment. -/
theorem value_replace {J : Type*} [Fintype J] (S : Finset N.Edge) (table : N.Tables R)
    (profile : J → Network D (N.CutPorts S) (N.cutWidths S))
    (entry : ∀ j, (profile j).Tables R)
    (identity : ∀ s, N.cutEquality S s = ∑ j, (profile j).value (entry j) s)
    (x : Ports bits) :
    N.value table x = ∑ j, ((N.cut S).sew (profile j)).value
      ((N.cut S).sewTables (profile j) (N.cutTables S table) (entry j)) x := by
  rw [N.value_cut S table]
  simp only [identity, value_sew, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext j
  congr 1
  exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenNetworkHistory
section
/-!
# Adaptive profile choices

An epoch may choose different charged cables, placements and profiles after
each previous choice. A path records public profiles, while the sums over
private wires stay inside the concrete networks at the leaves.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

/-- A placed pack with its local coefficient tables and specified free ports. -/
structure Pack (D : ℕ) (P : Type*) (bits : P → ℕ) (R : Type*) where
  /-- The sites, cables and attachments in this pack. -/
  layout : Network D P bits
  /-- Local factors read their incident indices. -/
  table : layout.Tables R

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {R : Type*} [CommSemiring R]

/-- Tensor on the surviving external connections. -/
noncomputable def Pack.tensor (p : Pack D P bits R) := p.layout.value p.table

/-- Local data supplied by a grouped shortening at a particular pack. -/
structure Replacement (p : Pack D P bits R) where
  /-- Cables selected by public geometry and previous choices. -/
  cables : Finset p.layout.Edge
  /-- Number of joint profiles of the matched bundles. -/
  count : ℕ
  /-- Wiring of each profile between the retained endpoint slots. -/
  profile : Fin count → Network D (p.layout.CutPorts cables) (p.layout.cutWidths cables)
  /-- Local tables in the profile wiring, including selector constraints. -/
  entry : ∀ i, (profile i).Tables R
  /-- The grouped identity on all exposed strings before attaching exterior factors. -/
  joint : ∀ s, p.layout.cutEquality cables s = ∑ i, (profile i).value (entry i) s

/-- The pack obtained by actual cable removal and insertion of a profile network. -/
noncomputable def Replacement.branch {p : Pack D P bits R} (r : Replacement p)
    (i : Fin r.count) : Pack D P bits R where
  layout := (p.layout.cut r.cables).sew (r.profile i)
  table := (p.layout.cut r.cables).sewTables (r.profile i)
    (p.layout.cutTables r.cables p.table) (r.entry i)

/-- A replacement preserves the tensor as an ordinary finite sum. -/
theorem Replacement.sum_branches {p : Pack D P bits R} (r : Replacement p) (x : Ports bits) :
    p.tensor x = ∑ i, (r.branch i).tensor x :=
  p.layout.value_replace r.cables p.table r.profile r.entry r.joint x

/-- A finite tree of adaptive replacements, indexed by the current pack.
Each successor's wiring can depend on the complete profile path leading to it. -/
inductive History : Pack D P bits R → Type _ where
  /-- Stop with the current concrete network. -/
  | stop (p : Pack D P bits R) : History p
  /-- Apply an exact change of representation, such as splitting a cable into
  ordered intervals, without adding a choice to the public path. -/
  | refinePack {p q : Pack D P bits R} (eq : ∀ x, p.tensor x = q.tensor x)
      (next : History q) : History p
  /-- Perform a replacement and continue independently along every profile branch. -/
  | step {p : Pack D P bits R} (r : Replacement p)
      (next : ∀ i : Fin r.count, History (r.branch i)) : History p

/-- One output network per full profile path, retaining multiplicities. -/
noncomputable def History.outputs {p : Pack D P bits R} : History p → List (Pack D P bits R)
  | .stop q => [q]
  | .refinePack _ next => next.outputs
  | .step r next => (List.ofFn (fun i : Fin r.count => (next i).outputs)).flatten

/-- The tensor of a finite pack equals the ordinary sum of the tensors of
its output packs, even when the replacement at a successor cuts selector
cables introduced along its own profile path. -/
theorem History.sum_outputs {p : Pack D P bits R} (history : History p) (x : Ports bits) :
    p.tensor x = (history.outputs.map (fun q => q.tensor x)).sum := by
  induction history with
  | stop q => simp [outputs]
  | refinePack eq _ ih => exact (eq x).trans ih
  | step r next ih =>
    rw [r.sum_branches x]
    simp only [outputs, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => ih i

end Shortening

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0061x1
section


-- SOURCE OAI.Computability.BorderVNP.CubeMeanExact
section
/-! # Exact agreement of the sparse integer label scan with the conditional-mean chooser

A descriptor represents every one of its bits with the same endpoint labels. Each bin's integer
cache is its true conditional mean times the square of the number of labels. The omitted
nonincident part of the trial score is constant across candidate labels, so natural-number
comparisons preserve both the order and the public first-minimum tie rule.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [Fintype A] {z : ℕ}

/-- Descriptor array consisting of all oriented cables and deliveries in their public order. -/
def trafficRows (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) : E ⊕ A → Traffic C :=
  Sum.elim (fun e => .cable (src e) (dst e) (w e)) (fun a => .delivery (recv a) (v a))

/-- Actual loads of all unit wires and data bits in the supplied descriptors. -/
abbrev bitLoads (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) :=
  loads (z := z) (fun b : Bits w => src b.1) (fun b : Bits w => dst b.1) (fun b : Bits v => recv b.1)

private theorem bits_mean {I : Type*} [Fintype I] (w : I → ℕ) (p : I → Pattern C (Fin (z+1)))
    (s : Finset C) (x : C → Fin (z+1)) :
    conditioned (load (fun b : Bits w => p b.1)) s x = ∑ i, (w i : ℝ)*pinnedChance (p i) s x := by
  unfold conditioned load
  rw [expect_sum_comm]
  simp_rw [expect_pinned_hit]
  exact sum_bits w (fun i => pinnedChance (p i) s x)

/-- The physical bin cache equals the conditioned mean of the expanded bits with common
denominator `(z+1)^2`, including bins whose two label symbols agree. -/
theorem cache_scaled (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) (hne : ∀ e, src e ≠ dst e)
    (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) :
    (cache (trafficRows src dst recv w v) s x j : ℝ) =
      (z+1 : ℝ)^2 * mean (bitLoads src dst recv w v) s x j := by
  rcases j with ⟨u,t⟩|u
  · change _ = (z+1 : ℝ)^2 * conditioned (load (fun b : Bits w => cable src dst u t b.1)) s x
    rw [bits_mean, mul_sum]
    simp only [cache,Fintype.sum_sum_type,trafficRows,Sum.elim_inl,Sum.elim_inr,rowNat,
      Finset.sum_const_zero,add_zero,Nat.cast_sum]
    apply sum_congr rfl
    intro e _
    have scaled := factor_cable s x (src e) (dst e) u t (hne e)
    change (factor s x (src e) u * factor s x (dst e) t : ℕ) = (z+1 : ℝ)^2 * pinnedChance (cable src dst u t e) s x at scaled
    rw [Nat.mul_assoc,Nat.cast_mul,scaled]
    ring
  · change _ = (z+1 : ℝ)^2 * conditioned (load (fun b : Bits v => datum recv u b.1)) s x
    rw [bits_mean,mul_sum]
    simp only [cache,Fintype.sum_sum_type,trafficRows,Sum.elim_inl,Sum.elim_inr,rowNat,
      Finset.sum_const_zero,zero_add,Nat.cast_sum]
    apply sum_congr rfl
    intro a _
    have scaled := factor_datum s x (recv a) u
    change (factor s x (recv a) u : ℝ) = (z+1 : ℝ)*pinnedChance (datum recv u a) s x at scaled
    rw [Nat.cast_mul,Nat.cast_mul,scaled]
    push_cast
    ring

/-- Each row-score comparison is the corresponding comparison of the full real trial
scores; equality is therefore preserved too. -/
theorem scoreNat_le_iff (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) (hne : ∀ e, src e ≠ dst e)
    (s : Finset C) (x : C → Fin (z+1)) (c : C) (u t : Fin (z+1)) :
    scoreNat (trafficRows src dst recv w v) s x c u ≤ scoreNat (trafficRows src dst recv w v) s x c t ↔
      trial (bitLoads src dst recv w v) s x c u ≤ trial (bitLoads src dst recv w v) s x c t := by
  let rows := trafficRows src dst recv w v
  obtain ⟨off, hoff⟩ := exists_offset rows s x c
  have scaled (q : Fin (z+1)) : (scoreNat rows s x c q : ℝ)+off =
      (z+1 : ℝ)^4*trial (bitLoads src dst recv w v) s x c q := by
    calc (scoreNat rows s x c q : ℝ)+off =
           ∑ j, (cache rows s x j : ℝ)*(cache rows (insert c s) (Function.update x c q) j : ℝ) := by
             exact_mod_cast hoff q
         _ = _ := by
           dsimp only [rows,trial,dot]
           rw [mul_sum]
           apply sum_congr rfl
           intro j _
           rw [cache_scaled src dst recv w v hne,cache_scaled src dst recv w v hne]
           ring
  change scoreNat rows s x c u ≤ scoreNat rows s x c t ↔ _
  rw [← Nat.cast_le (α := ℝ), ← add_le_add_iff_right (off : ℝ), scaled u, scaled t]
  exact mul_le_mul_iff_right₀ (by positivity)

/-- A finite increasing-order scan preserves its exact first result whenever all score
comparisons agree, even in the presence of repeated minimal values. -/
theorem firstMinimum_of_compare {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    (f : Fin (z+1) → X) (g : Fin (z+1) → Y) (h : ∀ a b, f a ≤ f b ↔ g a ≤ g b) :
    firstMinimum f = firstMinimum g := by
  have same (l : List (Fin (z+1))) : l.argmin f = l.argmin g := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.argmin_cons,List.argmin_cons,ih]
      cases l.argmin g with
      | none => rfl
      | some b =>
        have cmp : f b < f a ↔ g b < g a := lt_iff_not_ge.trans ((not_congr (h a b)).trans lt_iff_not_ge.symm)
        change (if f b < f a then some b else some a) = if g b < g a then some b else some a
        by_cases hlt : f b < f a
        · rw [ite_eq_left hlt,ite_eq_left (cmp.mp hlt)]
        · rw [ite_eq_right hlt,ite_eq_right (fun h => hlt (cmp.mpr h))]
  exact congrArg (fun m : Option (Fin (z+1)) => m.getD 0) (same _)

/-- An integer-only scan in public cell order, updating its existing cache after each pin. -/
def scanNat {I : Type*} [Fintype I] (rows : I → Traffic C) : List C → Finset C →
    (C → Fin (z+1)) → (Bins z → ℕ) → (C → Fin (z+1))
  | [], _, x, _ => x
  | c :: cs, s, x, old =>
    if c ∈ s then scanNat rows cs s x old else
      let u := firstMinimum (candidate rows s x c old)
      scanNat rows cs (insert c s) (Function.update x c u) (commit rows s x c u old)

/-- The returned labeling is exactly the one from the true conditioned-mean scan. -/
theorem scanNat_eq_follow (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) (hne : ∀ e, src e ≠ dst e)
    (cs : List C) (s : Finset C) (x : C → Fin (z+1)) :
    scanNat (trafficRows src dst recv w v) cs s x (cache (trafficRows src dst recv w v) s x) =
      follow (bitLoads src dst recv w v) cs s x := by
  induction cs generalizing s x with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c ∈ s
    · simpa only [scanNat,follow,ite_eq_left hc] using ih s x
    · have choose : firstMinimum (candidate (trafficRows src dst recv w v) s x c (cache (trafficRows src dst recv w v) s x)) =
          firstMinimum (trial (bitLoads src dst recv w v) s x c) :=
        firstMinimum_of_compare _ _ (scoreNat_le_iff src dst recv w v hne s x c)
      simp only [scanNat,follow,ite_eq_right hc,choose,commit_cache]
      exact ih _ _

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeMeanReindex
section
/-! # Reindexing live traffic into sparse public row slots

The cell names may be arbitrary public ordinals. Unoccupied rows and absorbed same-cell
cables contribute zero width. The integer scan still returns the same labels when zero-width
rows use dummy endpoint names, including actual crossing cables of width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Finset
open scoped BigOperators

variable {C D I K : Type*} [DecidableEq C] [DecidableEq D] [Fintype I] [Fintype K] {z : ℕ}

/-- Transport both endpoint names into the public numbering. -/
def Traffic.mapCells (e : C → D) : Traffic C → Traffic D
  | .cable a b w => .cable (e a) (e b) w
  | .delivery a w => .delivery (e a) w

/-- A zero-width descriptor may carry different dummy endpoint names. -/
def rowEquivalent (a b : Traffic C) : Prop := a = b ∨ a.width = 0 ∧ b.width = 0

/-- Indexed live rows and zero padding characterize the public input needed by the chooser. -/
structure RowPlacement (rows : I → Traffic C) (raw : K → Traffic D) (cells : C ≃ D) (slots : I ↪ K) : Prop where
  /-- The slot carries this row's width and named endpoints whenever its width is positive. -/
  live : ∀ i, rowEquivalent (raw (slots i)) ((rows i).mapCells cells)
  /-- Every other slot has zero width, regardless of its endpoint names. -/
  unused : ∀ k ∉ Set.range slots, (raw k).width = 0

private theorem update_map (cells : C ≃ D) (x : C → Fin (z+1)) (c : C) (u : Fin (z+1)) :
    (Function.update x c u) ∘ cells.symm = Function.update (x ∘ cells.symm) (cells c) u := by
  funext k
  obtain ⟨a,rfl⟩ := cells.surjective k
  by_cases h : a = c
  · subst a; simp
  · simp [Function.update_of_ne h,show cells a ≠ cells c from cells.injective.ne h]

private theorem factor_map (cells : C ≃ D) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    factor (s.map cells.toEmbedding) (x ∘ cells.symm) (cells c) v = factor s x c v := by
  simp [factor]

private theorem rowNat_map (cells : C ≃ D) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) (r : Traffic C) :
    rowNat (s.map cells.toEmbedding) (x ∘ cells.symm) j (r.mapCells cells) = rowNat s x j r := by
  rcases j with ⟨u,v⟩|u <;> cases r <;> simp [rowNat,Traffic.mapCells,factor_map]

private theorem rowNat_zero (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) {r : Traffic C} (h : r.width = 0) :
    rowNat s x j r = 0 := Nat.eq_zero_of_le_zero (by simpa [h] using rowNat_le s x j r)

private theorem sum_slots (slots : I ↪ K) (f : K → ℕ) (g : I → ℕ) (live : ∀ i, f (slots i) = g i)
    (unused : ∀ k ∉ Set.range slots, f k = 0) : ∑ k, f k = ∑ i, g i := by
  classical
  rw [← sum_subset (subset_univ (univ.map slots)) (fun k _ h => unused k (by
    rintro ⟨i,rfl⟩; exact h (mem_map.mpr ⟨i,mem_univ _,rfl⟩))),sum_map]
  exact sum_congr rfl fun i _ => live i

/-- Sparse row packing and public cell renaming preserve every scaled conditional mean. -/
theorem RowPlacement.cache_eq {rows : I → Traffic C} {raw : K → Traffic D} {cells : C ≃ D} {slots : I ↪ K}
    (p : RowPlacement rows raw cells slots) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) :
    cache raw (s.map cells.toEmbedding) (x ∘ cells.symm) j = cache rows s x j := by
  apply sum_slots slots
  · intro i
    rcases p.live i with same|⟨hraw,htyped⟩
    · rw [same,rowNat_map]
    · rw [rowNat_zero _ _ _ hraw,← rowNat_map cells s x j (rows i),rowNat_zero _ _ _ htyped]
  · intro k hk
    exact rowNat_zero _ _ _ (p.unused k hk)

private theorem RowPlacement.choose {rows : I → Traffic C} {raw : K → Traffic D} {cells : C ≃ D} {slots : I ↪ K}
    (p : RowPlacement rows raw cells slots) (s : Finset C) (x : C → Fin (z+1)) (c : C) :
    firstMinimum (scoreNat raw (s.map cells.toEmbedding) (x ∘ cells.symm) (cells c)) =
      firstMinimum (scoreNat rows s x c) := by
  obtain ⟨off,h⟩ := exists_offset rows s x c
  obtain ⟨off',h'⟩ := exists_offset raw (s.map cells.toEmbedding) (x ∘ cells.symm) (cells c)
  have eq (v : Fin (z+1)) : scoreNat raw (s.map cells.toEmbedding) (x ∘ cells.symm) (cells c) v + off' =
      scoreNat rows s x c v + off := by
    have next (j : Bins z) := p.cache_eq (insert c s) (Function.update x c v) j
    simp only [map_insert,Equiv.coe_toEmbedding,update_map] at next
    rw [h' v,h v]
    simp only [p.cache_eq,next]
  apply firstMinimum_of_compare
  intro u v
  have := eq u
  have := eq v
  omega

/-- Visiting the corresponding public cells in the same order produces identical
labels under the given renaming. -/
theorem RowPlacement.scan {rows : I → Traffic C} {raw : K → Traffic D} {cells : C ≃ D} {slots : I ↪ K}
    (p : RowPlacement rows raw cells slots) (cs : List C) (s : Finset C) (x : C → Fin (z+1)) :
    scanNat raw (cs.map cells) (s.map cells.toEmbedding) (x ∘ cells.symm) (cache raw (s.map cells.toEmbedding) (x ∘ cells.symm)) =
      (scanNat rows cs s x (cache rows s x)) ∘ cells.symm := by
  induction cs generalizing s x with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c ∈ s
    · simpa only [List.map_cons,scanNat,mem_map_equiv,Equiv.symm_apply_apply,ite_eq_left hc] using ih s x
    · have sel := p.choose s x c
      unfold scoreNat at sel
      simp only [List.map_cons,scanNat,mem_map_equiv,Equiv.symm_apply_apply,ite_eq_right hc,sel,commit_cache]
      simpa only [map_insert,Equiv.coe_toEmbedding,update_map] using
        ih (insert c s) (Function.update x c (firstMinimum (candidate rows s x c (cache rows s x))))

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelStages
section
/-! # Forward stages of the public sparse-label minimizer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice Finset

/-- The cells already visited by the native ascending loop. -/
def cellsBefore (n k : ℕ) : Finset (Fin n) := univ.filter fun c => c.val < k

/-- The numeric labels after the first `k` cells have been pinned. -/
def stage {n : ℕ} {I : Type*} [Fintype I] (rows : I → Traffic (Fin n)) (z : ℕ) : ℕ → Fin n → Fin (z+1)
  | 0 => fun _ => 0
  | k+1 => let x := stage rows z k
           if h : k < n then Function.update x ⟨k,h⟩ (firstMinimum (scoreNat rows (cellsBefore n k) x ⟨k,h⟩))
           else x

/-- Extending the assigned prefix inserts exactly its next cell. -/
theorem cellsBefore_succ {n k : ℕ} (h : k < n) : cellsBefore n (k+1) = insert ⟨k,h⟩ (cellsBefore n k) := by
  ext c
  simp [cellsBefore,Fin.ext_iff]; omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelBinOrdinals
section
/-! # Row-major numbering of cable and data bins in the public label chooser -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube.MeanChoice Finset
open scoped BigOperators

/-- Ordered pairs precede the single-label delivery bins. Within the first square
the source is the quotient and the destination the remainder. -/
def binOrdinal (z : ℕ) : Bins z ≃ Fin ((z+1)^2+(z+1)) :=
  (Equiv.sumCongr (finProdFinEquiv.trans (finCongr (pow_two (z+1)).symm))
    (Equiv.refl _)).trans finSumFinEquiv

/-- A directed pair occupies its row-major position in the first square. -/
theorem binOrdinal_cable {z : ℕ} (u v : Fin (z+1)) :
    (binOrdinal z (.inl (u,v))).val = u.val*(z+1)+v.val := by
  change v.val+(z+1)*u.val = _
  ac_rfl

/-- A delivery bin follows all ordered pairs. -/
theorem binOrdinal_data {z : ℕ} (u : Fin (z+1)) :
    (binOrdinal z (.inr u)).val = (z+1)^2+u.val := rfl

/-- A cable position passes the square guard and division/remainder recover both labels. -/
theorem binOrdinal_cable_decode {z : ℕ} (u v : Fin (z+1)) :
    let i := (binOrdinal z (.inl (u,v))).val
    i < (z+1)^2 ∧ i/(z+1) = u.val ∧ i%(z+1) = v.val := by
  dsimp only
  rw [binOrdinal_cable]
  have bound := (finProdFinEquiv (u,v)).isLt
  change v.val+(z+1)*u.val < (z+1)*(z+1) at bound
  rw [pow_two,Nat.mul_comm u.val (z+1)]
  refine ⟨by omega,?_,?_⟩
  · simp only [Nat.mul_add_div (Nat.zero_lt_succ z),Nat.div_eq_of_lt v.isLt,Nat.add_zero]
  · simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt v.isLt]

/-- The second region fails the cable guard, and subtraction recovers the label. -/
theorem binOrdinal_data_decode {z : ℕ} (u : Fin (z+1)) :
    let i := (binOrdinal z (.inr u)).val
    (z+1)^2 ≤ i ∧ i-(z+1)^2 = u.val := by
  dsimp only; rw [binOrdinal_data]; omega

/-- The complete native trial pass computes the finite incident-row objective
from its componentwise cache and incident contributions. -/
theorem pass_score_eq {C I : Type*} [DecidableEq C] [Fintype I] {z : ℕ}
    (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (b : PassBins) (m : ℕ → ℕ)
    (means : ∀ j, m (b.addr (binOrdinal z j).val) = cache rows s x j)
    (incident : ∀ j, b.after (binOrdinal z j).val =
      incidentSum rows c (insert c s) (Function.update x c v) j) :
    b.score m ((z+1)^2+(z+1)) = scoreNat rows s x c v := by
  unfold PassBins.score scoreNat candidate
  rw [← Fin.sum_univ_eq_sum_range (fun i => m (b.addr i)*b.after i)]
  rw [← (binOrdinal z).sum_comp (fun i => m (b.addr i.val)*b.after i.val)]
  exact sum_congr rfl (fun j _ => congrArg₂ Nat.mul (means j) (incident j))

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeMeanBudget
section
/-! # Uniform load bounds of the public mean-increment labeling -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Finset Balancing
open scoped BigOperators

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [Fintype A] {z : ℕ}

private def cableInc (src dst : E → C) (c : C) : ℕ := (univ.filter fun e => c ∈ ({src e,dst e} : Finset C)).card

private def dataInc (recv : A → C) (c : C) : ℕ := (univ.filter fun a => c = recv a).card

private theorem cable_total (src dst : E → C) (hne : ∀ e, src e ≠ dst e) :
    ∑ c, cableInc src dst c = 2*Fintype.card E := by
  simp only [cableInc,card_filter]
  rw [sum_comm]
  have each (e : E) : (∑ c : C, if c ∈ ({src e,dst e} : Finset C) then 1 else 0 : ℕ) = 2 := by
    rw [Fintype.sum_ite_mem, Finset.sum_const, Finset.card_pair (hne e)]
    rfl
  simp only [each, sum_const, card_univ, smul_eq_mul]; omega

private theorem data_total (recv : A → C) : ∑ c, dataInc recv c = Fintype.card A := by
  simp only [dataInc,card_filter]
  rw [sum_comm]; simp

omit [DecidableEq C] in
private theorem charge_le (inc : C → ℕ) (M : ℕ) (h : ∀ c, inc c ≤ M) :
    (∑ c, (inc c : ℝ)^2) ≤ (M : ℝ)*(∑ c, inc c : ℕ) := by
  rw [Nat.cast_sum,mul_sum]
  apply sum_le_sum; intro c _
  rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h c) (Nat.cast_nonneg _)

/-- The full squared-incidence charge uses each endpoint of each cable and exactly one
receiving cell for each delivered bit. -/
theorem incidence_budget (src dst : E → C) (recv : A → C) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e) (he : (Fintype.card E : ℝ) ≤ 2*W) (ha : (Fintype.card A : ℝ) ≤ W)
    (hm : ∀ c, (univ.filter fun e => c ∈ ({src e,dst e} : Finset C)).card ≤ M)
    (hd : ∀ c, (univ.filter fun a => c = recv a).card ≤ M) :
    (∑ c, ∑ j : Bins z, (limits src dst recv c j)^2) ≤
      (z+1 : ℝ)^2*(4*W*M)+(z+1 : ℝ)*(W*M) := by
  have hE := charge_le (cableInc src dst) M hm
  have hA := charge_le (dataInc recv) M hd
  rw [cable_total src dst hne, Nat.cast_mul, Nat.cast_ofNat] at hE
  rw [data_total recv] at hA
  have ec : (∑ c, (cableInc src dst c : ℝ)^2) ≤ 4*W*M := calc
    _ ≤ (M:ℝ)*(2*Fintype.card E) := hE
    _ ≤ (M:ℝ)*(2*(2*W)) := by gcongr
    _ = _ := by ring
  have ac : (∑ c, (dataInc recv c : ℝ)^2) ≤ W*M := calc
    _ ≤ (M:ℝ)*Fintype.card A := hA
    _ ≤ (M:ℝ)*W := by gcongr
    _ = _ := mul_comm _ _
  have hrow (c : C) : (∑ j : Bins z, (limits src dst recv c j)^2) =
      (z+1 : ℝ)^2*(cableInc src dst c : ℝ)^2+(z+1 : ℝ)*(dataInc recv c : ℝ)^2 := by
    rw [Fintype.sum_sum_type]
    simp [limits, cableInc, dataInc, sq]
  simp_rw [hrow]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left ec (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ac (by positivity))

/-- The mean-increment algorithm satisfies Lemma 8.2 on any duplicate-free visiting order
covering the cells, with precisely the manuscript's volume and variance slack. -/
theorem balanced (src dst : E → C) (recv : A → C) (cs : List C) (nodup : cs.Nodup)
    (cover : cs.toFinset = univ) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e) (he : (Fintype.card E : ℝ) ≤ 2*W) (ha : (Fintype.card A : ℝ) ≤ W)
    (hm : ∀ c, (univ.filter fun e => c ∈ ({src e,dst e} : Finset C)).card ≤ M)
    (hd : ∀ c, (univ.filter fun a => c = recv a).card ≤ M)
    (slack : (z+1 : ℝ)^2*(4*W*M)+(z+1 : ℝ)*(W*M) ≤ (W/(z+1 : ℝ)^2)^2) :
    let label := follow (loads (z := z) src dst recv) cs ∅ (fun _ => 0)
    (∀ u v, Balancing.load (cable src dst u v) label ≤ 4*W/(z+1 : ℝ)^2) ∧
      ∀ u, Balancing.load (datum recv u) label ≤ 4*W/(z+1 : ℝ) := by
  intro label
  have hW : 0 ≤ W := (Nat.cast_nonneg _).trans ha
  have hr := follow_le (loads (z := z) src dst recv) cs ∅ (fun _ => 0) (target E A z)
    (limits src dst recv) (conserve src dst recv hne) (mean_jump src dst recv)
  rw [← List.sum_toFinset _ nodup,cover,union_empty,mean_univ,mean_empty src dst recv hne] at hr
  have budget := incidence_budget (z:=z) src dst recv W M hne he ha hm hd
  have herr : energy (fun j => loads src dst recv j label) (target E A z) ≤ (W/(z+1 : ℝ)^2)^2 := by
    have hz : energy (target E A z) (target E A z) = 0 := by simp [energy]
    rw [hz,zero_add] at hr
    exact hr.trans (budget.trans slack)
  have one (j : Bins z) : loads src dst recv j label ≤ target E A z j + W/(z+1 : ℝ)^2 := by
    have hs := Finset.single_le_sum (f := fun k => (loads src dst recv k label-target E A z k)^2)
      (fun k _ => sq_nonneg _) (mem_univ j)
    have hsq := hs.trans herr
    have habs : |loads src dst recv j label-target E A z j| ≤ W/(z+1 : ℝ)^2 :=
      (sq_le_sq₀ (abs_nonneg _) (div_nonneg hW (sq_nonneg _))).mp (by simpa using hsq)
    linarith only [le_abs_self (loads src dst recv j label-target E A z j), habs]
  constructor
  · intro u v
    have h := one (.inl (u,v))
    change Balancing.load (cable src dst u v) label ≤ Fintype.card E/(z+1 : ℝ)^2 + W/(z+1 : ℝ)^2 at h
    have hdiv := div_le_div_of_nonneg_right he (sq_nonneg (z+1:ℝ))
    rw [mul_div_assoc] at hdiv ⊢
    linarith only [h,hdiv,div_nonneg hW (sq_nonneg (z+1:ℝ))]
  · intro u
    have h := one (.inr u)
    change Balancing.load (datum recv u) label ≤ Fintype.card A/(z+1 : ℝ)+W/(z+1 : ℝ)^2 at h
    have hz : 1 ≤ (z+1:ℝ) := by linarith only [Nat.cast_nonneg (α:=ℝ) z]
    have hzpos : 0 < (z+1:ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_right ha hzpos.le
    have hw : W/(z+1 : ℝ)^2 ≤ W/(z+1:ℝ) := div_le_div_of_nonneg_left hW hzpos
      (by nlinarith only [hz,mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hz])
    rw [mul_div_assoc]
    linarith only [h,hdiv,hw,div_nonneg hW hzpos.le]

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamNativeModel
section
/-! # Integer words for the rational team loads of Section 8.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

/-- Section 8.2's joint group weight, expressed in millionths of one word. -/
def scaledWeight (shared data raw : ℕ) : ℕ := 1000000*(shared+data)+raw

/-- Interpret the stored integer in the original rational units. -/
def unscale (x : ℕ) : ℚ := (x : ℚ)/1000000

/-- The integer weight records the exact raw-load charge. -/
theorem unscale_scaledWeight (shared data raw : ℕ) :
    unscale (scaledWeight shared data raw) = shared+data+(raw : ℚ)/1000000 := by
  simp [unscale,scaledWeight]
  ring

/-- Positive rescaling preserves the same minimizing team, including ties. -/
theorem firstMinimum_unscale {r : ℕ} (f : Fin (r+1) → ℕ) :
    firstMinimum (fun j => unscale (f j)) = firstMinimum f := by
  apply (firstMinimum_eq_iff _ _).2
  obtain ⟨hm,hfirst⟩ := (firstMinimum_eq_iff f _).1 rfl
  have he (a b : ℕ) : unscale a ≤ unscale b ↔ a ≤ b := by
    simp [unscale,div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 1000000)]
  exact ⟨fun j => (he _ _).2 (hm j), fun j hj => hfirst j ((he _ _).1 hj)⟩

/-- Team loads after the first `k` groups, measured in millionths of a word. -/
def loads (r : ℕ) (ws : ℕ → ℕ) : ℕ → Fin (r+1) → ℕ
  | 0 => fun _ => 0
  | k+1 => let x := loads r ws k; let team := firstMinimum x
           Function.update x team (x team + ws k)

/-- Public owner recorded when group `k` enters the schedule. -/
def owner (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) := firstMinimum (loads r ws k)

/-- No intermediate load exceeds the total charge of the groups already assigned. -/
theorem loads_le (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) (j : Fin (r+1)) :
    loads r ws k j ≤ ∑ i ∈ Finset.range k, ws i := by
  induction k generalizing j with
  | zero => simp [loads]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases h : j = owner r ws k
    · subst j
      simpa [loads,owner] using Nat.add_le_add_right (ih (owner r ws k)) (ws k)
    · simpa [loads,owner,show j ≠ firstMinimum (loads r ws k) from h] using
        (ih j).trans (Nat.le_add_right _ _)

/-- The computed team totals agree, in the original units, with the paper's
greedy traversal in public symbol order. -/
theorem loads_unscale (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) :
    (fun j => unscale (loads r ws k j)) =
      assignGroups ((List.range k).map (fun i => unscale (ws i))) (fun _ : Fin (r+1) => 0) := by
  induction k with
  | zero => simp [loads,unscale,assignGroups]
  | succ k ih =>
    rw [List.range_succ, List.map_append]
    simp only [assignGroups, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil]
    rw [show ((List.range k).map (fun i => unscale (ws i))).foldl assignGroup
        (fun _ : Fin (r+1) => 0) = _ from ih.symm]
    funext j
    by_cases h : j = firstMinimum (loads r ws k)
    · simp [loads,assignGroup,firstMinimum_unscale,h]
      simp [unscale,add_div]
    · simp [loads,assignGroup,firstMinimum_unscale,h]

end Cube.TeamNative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeEnergy
section
/-!
# Antipodal distance on the binary cube

Lemma 8.1 uses Enflo's inequality for maps of the binary cube into a CAT(0) space.
Averaging the squared quadrilateral inequality over translations bounds the cost of
all antipodal pairs by the largest cost of an edge times the square root of the dimension.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open VPVNP.SpectralGeometry

/-- The binary cube with coordinatewise addition modulo two. -/
abbrev Vertex (a : ℕ) := Fin a → ZMod 2

/-- Toggle just the given coordinate. -/
def step {a : ℕ} (i : Fin a) : Vertex a := Pi.single i 1

/-- The endpoint of an antipodal pair whose first bit is zero. -/
def start {n : ℕ} (x : Vertex n) : Vertex (n + 1) := Fin.cons 0 x

/-- The other endpoint of the same pair. -/
def stop {n : ℕ} (x : Vertex n) : Vertex (n + 1) := start x + 1

private theorem sum_translate {a : ℕ} (f : Vertex a → ℝ) (u : Vertex a) :
    (∑ x, f (x + u)) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight u) f

variable {X : Type*} [PseudoMetricSpace X]

/-- The sum of squared distances at displacement `u`. -/
noncomputable def energy {a : ℕ} (f : Vertex a → X) (u : Vertex a) : ℝ :=
  ∑ x, dist (f x) (f (x + u)) ^ 2

/-- Adding two displacements increases their squared-distance sum by at most
the sum of their individual squared-distance sums. -/
theorem energy_add_le {a : ℕ} (hc : HasCATZeroSegments X) (f : Vertex a → X)
    (u v : Vertex a) : energy f (u + v) ≤ energy f u + energy f v := by
  let D (x y : Vertex a) := dist (f x) (f y) ^ 2
  have hsym x y : D x y = D y x := by simp only [D, dist_comm (f x) (f y)]
  have cancel (x y : Vertex a) : x + y + y = x := by
    ext i; exact CharTwo.add_cancel_right (R := ZMod 2) _ _
  have trans (w u : Vertex a) :
      (∑ x, D (x + w) (x + w + u)) = energy f u :=
    sum_translate (fun x ↦ D x (x + u)) w
  have diag (x : Vertex a) : x + u + (u + v) = x + v := by rw [← add_assoc, cancel]
  have opp (x : Vertex a) : D (x + u + v) (x + v) = D (x + v) (x + v + u) := by
    rw [hsym]; congr 1; abel
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦
    quadrilateral_sq hc (f x) (f (x + u)) (f (x + u + v)) (f (x + v)))
  change (∑ x, (D x (x + u + v) + D (x + u) (x + v))) ≤
    ∑ x, (D x (x + u) + D (x + u) (x + u + v) + D (x + u + v) (x + v) + D (x + v) x) at h
  simp only [Finset.sum_add_distrib, opp, trans] at h
  have hdiag : (∑ x, D (x + u) (x + v)) = energy f (u + v) := by
    simpa only [diag] using trans u (u + v)
  have side : (∑ x, D (x + v) x) = energy f v := by
    exact Finset.sum_congr rfl (fun x _ ↦ hsym (x + v) x)
  rw [hdiag, side] at h
  simp only [add_assoc] at h
  change energy f (u + v) + energy f (u + v) ≤
    energy f u + (energy f v + (energy f u + energy f v)) at h
  linarith

/-- Full antipodal energy is bounded by the sum of the coordinate energies. -/
theorem energy_antipode_le {a : ℕ} (hc : HasCATZeroSegments X) (f : Vertex a → X) :
    energy f 1 ≤ ∑ i : Fin a, energy f (step i) := by
  classical
  have bound (s : Finset (Fin a)) :
      energy f (∑ i ∈ s, step i) ≤ ∑ i ∈ s, energy f (step i) := by
    induction s using Finset.induction_on with
    | empty => simp [energy]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (energy_add_le hc f _ _).trans (add_le_add_right ih _)
  have hs : (∑ i : Fin a, step i) = 1 := by
    change (∑ i : Fin a, Pi.single i ((1 : Vertex a) i)) = (1 : Vertex a)
    exact Finset.univ_sum_single 1
  exact hs ▸ bound Finset.univ

private theorem cons_flip {n : ℕ} (z : ZMod 2) (x : Vertex n) :
    Fin.cons z x + (1 : Vertex (n+1)) = Fin.cons (z+1) (x+1) := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

private theorem sum_half {n : ℕ} (f : Vertex (n + 1) → X) :
    energy f 1 = 2 * ∑ x : Vertex n, dist (f (start x)) (f (stop x)) ^ 2 := by
  unfold energy
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) ↦ ZMod 2)).sum_comp,
    Fintype.sum_prod_type]
  change (∑ i : Fin 2, ∑ x : Vertex n, dist (f (Fin.cons (i : ZMod 2) x))
    (f (Fin.cons (i : ZMod 2) x + 1)) ^ 2) = _
  rw [Fin.sum_univ_two]
  have flip (x : Vertex n) : dist (f (Fin.cons (1 : ZMod 2) x))
      (f (Fin.cons (1 : ZMod 2) x + 1)) =
      dist (f (start (x+1))) (f (stop (x+1))) := by
    have hx : x + 1 + 1 = x := by ext i; exact CharTwo.add_cancel_right (R := ZMod 2) _ _
    simp only [start, stop, cons_flip, zero_add, hx, CharTwo.add_self_eq_zero]
    exact dist_comm _ _
  change (∑ x : Vertex n, dist (f (start x)) (f (stop x)) ^ 2) +
    (∑ x : Vertex n, dist (f (Fin.cons 1 x)) (f (Fin.cons 1 x + 1)) ^ 2) = _
  simp_rw [flip]
  rw [sum_translate (fun x ↦ dist (f (start x)) (f (stop x)) ^ 2) 1]
  ring

/-- The cost of the `2^n` undirected antipodal pairs in dimension `n+1` is at most
`2^n * sqrt (n+1)` times an upper bound for the cost of each cube edge. -/
theorem antipodal_distance_le (n : ℕ) (hc : HasCATZeroSegments X)
    (f : Vertex (n + 1) → X) {m : ℝ} (hm : 0 ≤ m)
    (he : ∀ x i, dist (f x) (f (x + step i)) ≤ m) :
    (∑ x : Vertex n, dist (f (start x)) (f (stop x))) ≤
      2 ^ n * Real.sqrt (n+1) * m := by
  have count (k : ℕ) : Fintype.card (Vertex k) = 2 ^ k := by
    simp [Vertex, ZMod.card]
  have bound (i : Fin (n+1)) : energy f (step i) ≤ 2^(n+1) * m^2 := by
    calc
      _ ≤ ∑ _x : Vertex (n+1), m^2 :=
        Finset.sum_le_sum fun x _ ↦ (sq_le_sq₀ dist_nonneg hm).mpr (he x i)
      _ = _ := by simp [count]
  have henergy := (energy_antipode_le hc f).trans (Finset.sum_le_sum (fun i _ ↦ bound i))
  rw [sum_half] at henergy
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, pow_succ (2 : ℝ) n] at henergy
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Vertex n ↦ (1 : ℝ)) (fun x ↦ dist (f (start x)) (f (stop x)))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, count, nsmul_eq_mul,
    mul_one, Nat.cast_pow, Nat.cast_ofNat] at hcauchy
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (by positivity)).mp
  calc
    _ ≤ _ := hcauchy
    _ ≤ 2^n * ((n+1) * 2^n * m^2) := by gcongr; linarith only [henergy]
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewFieldCount
section
/-! # Public exterior cable records at an initial site

Physical fields are named by team, processor, and skipped partner rank.
A block of at most a link width meets at most two such fields. For each
of those fields, the corresponding offsets at the partner meet at most
two of its blocks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Finset
open scoped Classical

variable {F T : Type} {r R : ℕ} (ends : Bool × F ↪ T × (Fin r × Fin R))
variable (literal stride link g : ℕ)

/-- Absolute start of the exterior field, in processor and partner-rank order. -/
def endStart (f : F) (s : Bool) : ℕ :=
  (ends (s,f)).2.1.val * stride + literal + (ends (s,f)).2.2.val * link

/-- One cable descriptor at the indicated end, including the team name of its block. -/
def endBlock (c : Pieces (endStart ends literal stride link) g link) (s : Bool) : T × ℕ :=
  ((ends (s,c.1)).1, if s then c.2.val.2 else c.2.val.1)

/-- Lexicographic processor and partner-rank ordinal. -/
def fieldOrdinal (v : Fin r × Fin R) : ℕ := v.1.val*R + v.2.val

private theorem ordinal_inj : Function.Injective (fieldOrdinal (r := r) (R := R)) := by
  intro v w h
  apply finProdFinEquiv.injective
  apply Fin.ext
  simpa [fieldOrdinal,finProdFinEquiv_apply_val,Nat.add_comm,Nat.mul_comm] using h

private theorem proc_le {v w : Fin r × Fin R} (h : fieldOrdinal v ≤ fieldOrdinal w) : v.1.val ≤ w.1.val := by
  by_contra! hz
  have hx := Nat.mul_le_mul_right R (Nat.succ_le_of_lt hz)
  rw [Nat.succ_mul] at hx
  have := w.2.isLt
  dsimp [fieldOrdinal] at h
  omega

private theorem gap (fits : R*link ≤ stride) (a b : Bool × F) (k : ℕ)
    (h : fieldOrdinal (ends a).2 + k ≤ fieldOrdinal (ends b).2) :
    endStart ends literal stride link a.2 a.1 + k*link ≤ endStart ends literal stride link b.2 b.1 := by
  have hz (x : Bool × F) : endStart ends literal stride link x.2 x.1 =
      fieldOrdinal (ends x).2 * link + (ends x).2.1.val*(stride-R*link) + literal := by
    rcases x with ⟨s,f⟩
    unfold endStart fieldOrdinal
    rw [show stride = (stride-R*link)+R*link from (Nat.sub_add_cancel fits).symm] at ⊢
    rw [Nat.add_sub_cancel]
    ring
  have hl := Nat.mul_le_mul_right link h
  have hp := Nat.mul_le_mul_right (stride-R*link) (proc_le (show fieldOrdinal (ends a).2 ≤ fieldOrdinal (ends b).2 by omega))
  rw [Nat.add_mul] at hl
  rw [hz a,hz b]
  omega

private theorem same_block_lt {x y b : ℕ} (hb : 0 < b) (he : x/b = y/b) : x < y+b := by
  have hx := Nat.div_add_mod' x b
  have hy := Nat.div_add_mod' y b
  have hm := Nat.mod_lt x hb
  rw [he] at hx
  omega

private def sample (c : Pieces (endStart ends literal stride link) g link) : Fin link :=
  pieceOffset _ _ c ⟨0,pieceWidth_pos _ _ c⟩

private theorem sample_block (c : Pieces (endStart ends literal stride link) g link) (s : Bool) :
    (endStart ends literal stride link c.1 s + (sample ends literal stride link g c).val)/g =
      (endBlock ends literal stride link g c s).2 := by
  have h := pieceOffset_blocks _ _ c ⟨0,pieceWidth_pos _ _ c⟩
  cases s
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

variable {ends literal stride link g}

/-- One fixed-width block meets at most two successive fields in the actual
processor-major order, including the gap for literal and additional pin fields. -/
theorem field_ordinal_le_succ {a b : Bool × F} {i j : Fin link}
    (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link)
    (he : (endStart ends literal stride link a.2 a.1 + i.val)/g =
      (endStart ends literal stride link b.2 b.1 + j.val)/g) :
    fieldOrdinal (ends a).2 ≤ fieldOrdinal (ends b).2+1 := by
  by_contra! h
  have hh := gap ends literal stride link fits b a 2 (by omega)
  have hc := same_block_lt hg he
  have hj := j.isLt
  omega

/-- The public descriptors for positive exterior cables at one site of one
team number at most four. Empty intervals receive no descriptors. -/
theorem ends_per_block [Fintype F] [DecidableEq T] (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link) (u : T) (s : ℕ) :
    (univ.filter fun x : Bool × Pieces (endStart ends literal stride link) g link =>
      endBlock ends literal stride link g x.2 x.1 = (u,s)).card ≤ 4 := by
  let L := endStart ends literal stride link
  let A := {x : Bool × Pieces L g link // endBlock ends literal stride link g x.2 x.1 = (u,s)}
  let code (x : A) : Fin 2 × Fin 2 :=
    (⟨fieldOrdinal (ends (x.val.1,x.val.2.1)).2 % 2, Nat.mod_lt _ (by decide)⟩,
     ⟨(endBlock ends literal stride link g x.val.2 (!x.val.1)).2 % 2, Nat.mod_lt _ (by decide)⟩)
  have inj : Function.Injective code := by
    rintro ⟨⟨a,c⟩,ha⟩ ⟨⟨b,d⟩,hb⟩ he
    have hx := congrArg (fun y : Fin 2 × Fin 2 => y.1.val) he
    have hy := congrArg (fun y : Fin 2 × Fin 2 => y.2.val) he
    dsimp only [code] at hx hy
    let i := sample ends literal stride link g c
    let j := sample ends literal stride link g d
    have site : (L c.1 a + i.val)/g = (L d.1 b + j.val)/g :=
      (sample_block _ _ _ _ _ c a).trans ((congrArg Prod.snd (ha.trans hb.symm)).trans
        (sample_block _ _ _ _ _ d b).symm)
    have h₁ := field_ordinal_le_succ (a := (a,c.1)) (b := (b,d.1)) fits hg small site
    have h₂ := field_ordinal_le_succ (a := (b,d.1)) (b := (a,c.1)) fits hg small site.symm
    have hv : fieldOrdinal (ends (a,c.1)).2 = fieldOrdinal (ends (b,d.1)).2 := by omega
    have hteam := congrArg Prod.fst (ha.trans hb.symm)
    change (ends (a,c.1)).1 = (ends (b,d.1)).1 at hteam
    have hfield := ends.injective (Prod.ext hteam (ordinal_inj hv))
    rcases c with ⟨f,c,hc⟩
    rcases d with ⟨z,d,hd⟩
    change (a,f) = (b,z) at hfield
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hfield
    have ij := same_block_lt hg site
    have ji := same_block_lt hg site.symm
    change L f a + i.val < L f a + j.val + g at ij
    change L f a + j.val < L f a + i.val + g at ji
    have nr (v w : Fin link) (h : v.val < w.val+g) :
        (L f (!a)+v.val)/g ≤ (L f (!a)+w.val)/g + 1 := by
      rw [← Nat.add_div_right _ hg]
      exact Nat.div_le_div_right (by omega)
    have rem₁ := nr i j (by omega)
    have rem₂ := nr j i (by omega)
    have hi := sample_block ends literal stride link g (⟨f,⟨c,hc⟩⟩ : Pieces L g link) (!a)
    have hj := sample_block ends literal stride link g (⟨f,⟨d,hd⟩⟩ : Pieces L g link) (!a)
    change (L f (!a)+i.val)/g = _ at hi
    change (L f (!a)+j.val)/g = _ at hj
    rw [hi,hj] at rem₁ rem₂
    have hremote : (endBlock ends literal stride link g (⟨f,⟨c,hc⟩⟩ : Pieces L g link) (!a)).2 =
      (endBlock ends literal stride link g (⟨f,⟨d,hd⟩⟩ : Pieces L g link) (!a)).2 := by omega
    have hlocal := congrArg Prod.snd (ha.trans hb.symm)
    have hcd : c = d := by
      cases a
      · exact Prod.ext hlocal hremote
      · exact Prod.ext hremote hlocal
    subst d
    rfl
  simpa [A,Fintype.card_subtype] using Fintype.card_le_of_injective code inj

private theorem ordinal_le_of_raw {a b : Bool × F} {i j : Fin link}
    (fits : R*link ≤ stride)
    (he : endStart ends literal stride link a.2 a.1 + i.val =
      endStart ends literal stride link b.2 b.1 + j.val) :
    fieldOrdinal (ends a).2 ≤ fieldOrdinal (ends b).2 := by
  by_contra! h
  have hz := gap ends literal stride link fits b a 1 (by omega)
  have := j.isLt
  omega

/-- All bits in the incident exterior intervals at one team and block together
fit in its actual `g` raw slots. Distinct intervals cannot claim the same bit. -/
theorem width_per_block [Fintype F] [DecidableEq T] (fits : R*link ≤ stride) (hg : 0 < g) (u : T) (s : ℕ) :
    (∑ x : {x : Bool × Pieces (endStart ends literal stride link) g link //
      endBlock ends literal stride link g x.2 x.1 = (u,s)}, pieceWidth _ _ x.val.2) ≤ g := by
  let L := endStart ends literal stride link
  let A := {x : Bool × Pieces L g link // endBlock ends literal stride link g x.2 x.1 = (u,s)}
  let Bits := Σ x : A, Fin (pieceWidth L g x.val.2)
  let pos (x : Bits) := L x.1.val.2.1 x.1.val.1 + (pieceOffset L g x.1.val.2 x.2).val
  let loc (x : Bits) : Fin g := ⟨pos x % g,Nat.mod_lt _ hg⟩
  have addr (x : Bits) : pos x / g = s := by
    have h := pieceOffset_blocks L g x.1.val.2 x.2
    have he := congrArg Prod.snd x.1.property
    rcases x with ⟨⟨⟨a,c⟩,ha⟩,i⟩
    cases a
    · exact (congrArg Prod.fst h).trans he
    · exact (congrArg Prod.snd h).trans he
  have hi : Function.Injective loc := by
    intro x y h
    have hx := Nat.div_add_mod' (pos x) g
    have hy := Nat.div_add_mod' (pos y) g
    have hm := congrArg Fin.val h
    change pos x % g = pos y % g at hm
    rw [addr x,hm] at hx
    rw [addr y] at hy
    have he := hx.symm.trans hy
    rcases x with ⟨⟨⟨a,⟨f,⟨c,hc⟩⟩⟩,ha⟩,i⟩
    rcases y with ⟨⟨⟨b,⟨z,⟨d,hd⟩⟩⟩,hb⟩,j⟩
    let ci : Pieces L g link := ⟨f,⟨c,hc⟩⟩
    let cj : Pieces L g link := ⟨z,⟨d,hd⟩⟩
    change L f a + (pieceOffset L g ci i).val = L z b + (pieceOffset L g cj j).val at he
    have hv := Nat.le_antisymm (ordinal_le_of_raw (a := (a,f)) (b := (b,z)) fits he)
      (ordinal_le_of_raw (a := (b,z)) (b := (a,f)) fits he.symm)
    have ht := congrArg Prod.fst (ha.trans hb.symm)
    change (ends (a,f)).1 = (ends (b,z)).1 at ht
    have hfield := ends.injective (Prod.ext ht (ordinal_inj hv))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hfield
    have hoff := Fin.ext (Nat.add_left_cancel he)
    have hcd := (pieceOffset_blocks L g ci i).symm.trans
      ((congrArg (blockPair L g f) hoff).trans (pieceOffset_blocks L g cj j))
    change c = d at hcd
    subst d
    have hij := (pieceOffset_strictMono L g ci).injective hoff
    subst j
    rfl
  simpa [Bits,A,Fintype.card_sigma] using Fintype.card_le_of_injective loc hi

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewRow
section
/-! # Four arithmetic candidates for a low-team exterior cable record

A candidate inspects the first or last position of a public site block. Its
other selector chooses the first or next block at the partner. All offsets
are computed from the two field starts and block endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

/-- Numerical fields for one position in the fixed four-slot exterior directory. -/
structure Row where
  /-- Only live candidates represent a shared cable. -/
  live : Bool
  /-- Processor owning both field ends. -/
  proc : ℕ
  /-- Rank of the other team in the low team's exterior field list. -/
  rank : ℕ
  /-- High team at the opposite end. -/
  partner : ℕ
  /-- Public site block at the high-team end. -/
  remote : ℕ
  /-- First bit in the shared field. -/
  first : ℕ
  /-- Length of the shared interval. -/
  width : ℕ
  deriving DecidableEq

/-- Field-relative bounds of the intersection of the two site blocks. -/
def bounds (A B g link site remote : ℕ) : ℕ × ℕ :=
  (max (site*g-A) (remote*g-B),min link (min (site*g+g-A) (remote*g+g-B)))

/-- Produce one sparse candidate without visiting any individual field bits
or enumerating the set of live cables. A repeated first/last field is emitted
only by the first probe. -/
def row (R r literal stride link g team site : ℕ) (right next : Bool) : Row :=
  let base := site*g
  let pos := base + if right then g-1 else 0
  let proc := pos/stride
  let col := pos%stride
  let rank := (col-literal)/link
  let A := proc*stride + literal + rank*link
  let B := proc*stride + literal + team*link
  let remote := (B+(base-A))/g + next.toNat
  let cut := bounds A B g link site remote
  let live := proc<r ∧ literal≤col ∧ rank<R ∧ team≤rank ∧
    (right=false ∨ ¬(A≤base ∧ base<A+link)) ∧ cut.1<cut.2
  ⟨decide live,proc,rank,rank+1,remote,cut.1,cut.2-cut.1⟩

/-- Closed expression for an actual cable's clipped endpoints. -/
theorem bounds_piece {F : Type} {start : F → Bool → ℕ} {g link : ℕ} (c : Pieces start g link) :
    bounds (start c.1 false) (start c.1 true) g link c.2.val.1 c.2.val.2 = pieceBounds start g c := rfl

/-- A block containing a field bit meets the field at one of its two probe positions. -/
theorem probe_mem {A g link site i : ℕ} (hg : 0 < g) (small : g ≤ link) (hi : i < link)
    (hit : (A+i)/g = site) :
    let base := site*g
    let right := decide (¬ (A≤base ∧ base<A+link))
    let x := base + if right then g-1 else 0
    A ≤ x ∧ x < A+link := by
  have h := (Nat.div_eq_iff hg).mp hit
  dsimp only
  split <;> rename_i hside
  · simp only [decide_eq_true_eq] at hside
    omega
  · simp only [decide_eq_true_eq,not_not] at hside
    omega

/-- Decoding the processor and exterior partner rank at a probe in its true
field returns the original ordinals. -/
theorem decode_probe {R r literal stride link : ℕ} (p : Fin r) (k : Fin R) (x : ℕ)
    (positive : 0 < link) (fit : literal+R*link ≤ stride)
    (mem : p.val*stride+literal+k.val*link ≤ x ∧ x < p.val*stride+literal+k.val*link+link) :
    x/stride = p.val ∧ literal ≤ x%stride ∧ (x%stride-literal)/link = k.val := by
  have hk := Nat.mul_le_mul_right link (Nat.succ_le_of_lt k.isLt)
  rw [Nat.succ_mul] at hk
  have hs : 0 < stride := by omega
  have hp : x/stride = p.val := (Nat.div_eq_iff hs).mpr (by omega)
  have hx := Nat.div_add_mod' x stride
  rw [hp] at hx
  refine ⟨hp,by omega,(Nat.div_eq_iff positive).mpr ?_⟩
  omega

/-- At a clipped local field the partner block is either the first or the next. -/
theorem remote_eq {A B g site i : ℕ} (hg : 0 < g) (hit : (A+i)/g = site) :
    (B+i)/g = (B+(site*g-A))/g ∨ (B+i)/g = (B+(site*g-A))/g+1 := by
  have ha := (Nat.div_eq_iff hg).mp hit
  let lo := site*g-A
  have low : lo ≤ i := by dsimp [lo]; omega
  have high : i < lo+g := by dsimp [lo]; omega
  have hd : i-lo < g := by omega
  have h := Packing.interval_two_blocks (B+lo) g g le_rfl ⟨i-lo,hd⟩
  dsimp only at h
  rwa [show B+lo+(i-lo) = B+i by omega] at h

/-- A raw slot whose intra-processor position lies at or after the literal
belongs to the link-sized field decoded by division. -/
theorem mem_decoded {literal stride link x : ℕ} (positive : 0 < link) (h : literal ≤ x%stride) :
    let A := (x/stride)*stride + literal + ((x%stride-literal)/link)*link
    A ≤ x ∧ x < A+link := by
  have hp := Nat.div_add_mod' x stride
  have hk := Nat.div_add_mod' (x%stride-literal) link
  have hm := Nat.mod_lt (x%stride-literal) positive
  omega

/-- The live interval test can be performed on an arbitrary candidate before
constructing its proof of occupancy. -/
theorem mem_bounds_iff {A B g link s t i : ℕ} (hg : 0 < g) (hi : i < link) :
    (bounds A B g link s t).1 ≤ i ∧ i < (bounds A B g link s t).2 ↔
      (A+i)/g = s ∧ (B+i)/g = t := by
  simp only [bounds,max_le_iff,lt_min_iff,Nat.div_eq_iff hg]
  omega

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCellEntries
section
/-!
# Counting private factors without evaluating boundary parameters

The cell macro rejects a failed Boolean check. A passing assignment records
an exponent for each parameter and a multiplicity for each gadget position.
A zero-valued gadget position is still recorded. Its value is used only
when the aggregate residue matrix entry is read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing MvPolynomial
open scoped BigOperators Classical

/-- A rejected local assignment or two additive counter vectors. Multiplication
combines independently computed records and propagates failure. -/
abbrev Entry (Param Gadget : Type*) :=
  WithZero (Multiplicative ((Param →₀ ℕ) × (Gadget →₀ ℕ)))

variable {Param Gadget E : Type*} [CommSemiring E]

/-- Encode one passing local tally. -/
def passed (μ : Param →₀ ℕ) (δ : Gadget →₀ ℕ) : Entry Param Gadget :=
  (Multiplicative.ofAdd (μ, δ) : Multiplicative ((Param →₀ ℕ) × (Gadget →₀ ℕ)))

/-- Each used gadget position contributes one to its own counter, even if
the entry at that position is zero in the chosen field. -/
noncomputable def gadget (g : Gadget) : Entry Param Gadget := passed 0 (Finsupp.single g 1)

/-- Entry of the unary polynomial table on its supplied input bit. -/
noncomputable def unary (p : Param) (j : ℕ) (b : Bool) : Entry Param Gadget :=
  if b then passed (Finsupp.single p (2 ^ j)) 0 else 1

/-- Multiply entries after reconstructing the gadget coefficient. No
parameter need have a value in the field at the boundary. -/
noncomputable def interpret (value : Gadget → E) : Entry Param Gadget →*₀ MvPolynomial Param E :=
  WithZero.lift' {
    toFun := fun z => monomial z.toAdd.1 (z.toAdd.2.prod (fun g n => value g ^ n))
    map_one' := by change monomial 0 _ = _; simp
    map_mul' := by
      intro a b
      change monomial (a.toAdd.1 + b.toAdd.1)
        ((a.toAdd.2 + b.toAdd.2).prod (fun g n => value g ^ n)) = _
      rw [monomial_mul_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
        (fun _ _ _ => pow_add ..)] }

/-- Reading a passing tag recovers exactly the reconstructed formal monomial. -/
theorem interpret_passed (value : Gadget → E) (μ : Param →₀ ℕ) (δ : Gadget →₀ ℕ) :
    interpret value (passed μ δ) = monomial μ (δ.prod fun g n => value g ^ n) := rfl

/-- The tagged version of an original gadget table position. -/
theorem interpret_gadget (value : Gadget → E) (g : Gadget) :
    interpret (Param := Param) value (gadget g) = C (value g) := by
  rw [gadget, interpret_passed]
  simp

/-- The tagged version of an original polynomial unary table. -/
theorem interpret_unary (value : Gadget → E) (p : Param) (j : ℕ) (b : Bool) :
    interpret value (unary p j b) = if b then X p ^ (2 ^ j) else 1 := by
  cases b <;> simp [unary, interpret_passed, X_pow_eq_monomial]

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)

/-- Read and multiply all local tagged factors at their actual incidences. -/
noncomputable def assignmentEntry (tags : N.Tables (Entry Param Gadget))
    (inside : N.Assignment) (outside : Ports bits) : Entry Param Gadget :=
  ∏ v, N.read tags inside outside v

/-- The ordinary parameter-ring contraction is the sum of the interpreted
counter records of its complete bit assignments. -/
theorem value_eq_tag_sum (tags : N.Tables (Entry Param Gadget))
    (value : Gadget → E) (outside : Ports bits) :
    N.value (fun v a x => interpret value (tags v a x)) outside =
      ∑ z, interpret value (assignmentEntry N tags z outside) := by
  simp [Network.value, assignmentEntry, Network.read]

/-- Select the passing assignments by their Boolean tests. Rejected
assignments contribute zero, while a recorded scalar that evaluates to
zero still has a passing assignment with its full multiplicities. -/
theorem value_eq_passing_sum (tags : N.Tables (Entry Param Gadget))
    (value : Gadget → E) (outside : Ports bits) :
    N.value (fun v a x => interpret value (tags v a x)) outside =
      ∑ z ∈ Finset.univ.filter (fun z => assignmentEntry N tags z outside ≠ 0),
        interpret value (assignmentEntry N tags z outside) := by
  rw [value_eq_tag_sum]
  apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro z _ hz
  have hzero : assignmentEntry N tags z outside = 0 := by simpa using hz
  rw [hzero, map_zero]

variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]

/-- The tagged product read by one cell, with local wire variables supplied
once via the split of its private and public edge names. -/
noncomputable def cellEntry (cell : N.Site → Cell) (tags : N.Tables (Entry Param Gadget))
    (exterior : N.CrossingAssignment cell) (interior : ∀ c, N.InsideAssignment cell c)
    (x : Ports bits) (c : Cell) : Entry Param Gadget :=
  ∏ v : {v : N.Site // cell v = c},
    N.read tags ((N.cellAssignmentEquiv cell).symm (exterior, interior)) x v.val

/-- Multiplying the per-cell counter records recovers the complete assignment
record. No bit on an edge internal to one cell is counted in another. -/
theorem prod_cellEntry (cell : N.Site → Cell) (tags : N.Tables (Entry Param Gadget))
    (exterior : N.CrossingAssignment cell) (interior : ∀ c, N.InsideAssignment cell c)
    (x : Ports bits) :
    (∏ c, cellEntry N cell tags exterior interior x c) =
      assignmentEntry N tags ((N.cellAssignmentEquiv cell).symm (exterior, interior)) x := by
  exact Fintype.prod_fiberwise cell _

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellSlabs
section
/-! # Compact bit intervals in sparse public row order

The used rows of a cell may have arbitrary public IDs and widths, including zero.
The consecutive intervals in increasing ID order fill a vector of exactly the
sum of their widths. This makes guessing that vector equivalent to guessing
each live wire once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellSlabs

open scoped Classical BigOperators

variable {A : Type*} [Fintype A] (row : A ↪ ℕ) (width : A → ℕ)

/-- Bit address at which a row starts in its owning cell's slab. -/
noncomputable def start (a : A) : ℕ := ∑ t, if row t < row a then width t else 0

private theorem end_eq (a : A) :
    start row width a + width a = ∑ t, if row t ≤ row a then width t else 0 := by
  rw [start, ← show (∑ t : A, if t = a then width t else 0) = width a by simp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : t = a
  · subst t
    simp
  · have hn := row.injective.ne h
    rcases lt_or_gt_of_ne hn with hlt | hgt <;> simp [*,lt_asymm,le_of_lt,not_le_of_gt]

/-- The closed upper endpoint of every row fits, even when the row is empty. -/
theorem end_le_capacity (a : A) : start row width a + width a ≤ ∑ t, width t := by
  rw [end_eq]
  exact Finset.sum_le_sum fun t _ => by split <;> simp

theorem end_le_start {a b : A} (h : row a < row b) :
    start row width a + width a ≤ start row width b := by
  rw [end_eq, start]
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : row t ≤ row a
  · simp [ht,ht.trans_lt h]
  · simp [ht]

/-- Row-major interval packing is bijective on all and only the live bits. -/
noncomputable def ordinal : (Σ a, Fin (width a)) ≃ Fin (∑ t, width t) :=
  let f (x : Σ a, Fin (width a)) : Fin (∑ t, width t) :=
    ⟨start row width x.1 + x.2.val,
      (Nat.add_lt_add_left x.2.isLt _).trans_le (end_le_capacity row width x.1)⟩
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨by
    rintro ⟨a,i⟩ ⟨b,j⟩ eqn
    have he : start row width a + i.val = start row width b + j.val := congrArg Fin.val eqn
    rcases lt_trichotomy (row a) (row b) with h | h | h
    · have := end_le_start row width h
      have := i.isLt
      omega
    · obtain rfl := row.injective h
      obtain rfl := Fin.ext (Nat.add_left_cancel he)
      rfl
    · have := end_le_start row width h
      have := j.isLt
      omega, by simp⟩)

/-- Packed addresses retain the lane order within every cable or site. -/
theorem ordinal_val (a : A) (i : Fin (width a)) :
    (ordinal row width ⟨a,i⟩).val = start row width a + i.val := rfl

/-- Read a compact vector as the tuple of words stored in its physical rows. -/
noncomputable def words : (Fin (∑ t, width t) → Bool) ≃ (∀ t, Fin (width t) → Bool) :=
  ((Equiv.arrowCongr (ordinal row width).symm (Equiv.refl Bool)).trans (Equiv.piCurry (fun _ _ => Bool)))

/-- Reads use precisely the publicly determined base and the lane ordinal. -/
theorem words_apply (x : Fin (∑ t, width t) → Bool) (a : A) (i : Fin (width a)) :
    words row width x a i = x (ordinal row width ⟨a,i⟩) := rfl

end Packing.CellSlabs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellAddresses
section
/-! # Internal wire and supplied argument addresses of a contracted cell

Internal cables occupy one consecutive guessed word per cable in physical row order.
Supplied words are ordered by crossing source endpoint, crossing destination endpoint,
then external port. Both fine endpoints of a cell-internal cable read the same address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing Function
open scoped Classical BigOperators

variable {D m n s : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)

/-- Cross-cell wires having an endpoint in this cell. -/
abbrev Boundary := {e : N.CrossingEdge cell // cell (N.src e.val) = c ∨ cell (N.dst e.val) = c}

/-- Supplied words consist of crossing cables and attached argument ports. -/
abbrev Supplied := Boundary N cell c ⊕ {p : P // cell (N.attach p) = c}

/-- Live width of each supplied word. -/
def suppliedWidth : Supplied N cell c → ℕ := Sum.elim (fun e => N.width e.val.val) (fun p => bits p.val)

/-- Compact size of the guessed wire block. Each loop is counted once. -/
noncomputable def guessedSize : ℕ := ∑ e : N.InsideEdge cell c, N.width e.val

/-- Compact size of the supplied argument block. -/
noncomputable def suppliedSize [Fintype P] : ℕ := ∑ u : Supplied N cell c, suppliedWidth N cell c u

/-- Compact size of the private per-site staging storage for this cell. -/
noncomputable def siteSize (aux : N.Site → ℕ) : ℕ := ∑ v : {v : N.Site // cell v = c}, aux v.val

variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Internal cables use their original sparse public cable number. -/
def guessedRow : N.InsideEdge cell c ↪ ℕ :=
  ((Embedding.subtype _).trans edgeID).trans Fin.valEmbedding

noncomputable def endRow : Boundary N cell c ↪ Fin m ⊕ Fin m where
  toFun e := if cell (N.src e.val.val) = c then .inl (edgeID e.val.val) else .inr (edgeID e.val.val)
  inj' := by
    intro e f eqn
    apply Subtype.ext
    apply Subtype.ext
    apply edgeID.injective
    have h := congrArg (Sum.elim id id) eqn
    dsimp only at h
    split at h <;> split at h <;> exact h

/-- Supplied rows reserve both endpoint columns and the port column, skipping empty slots. -/
noncomputable def suppliedRow : Supplied N cell c ↪ ℕ :=
  ((((endRow N cell c edgeID).trans finSumFinEquiv.toEmbedding).sumMap
    ((Embedding.subtype _).trans portID)).trans finSumFinEquiv.toEmbedding).trans Fin.valEmbedding

/-- An auxiliary site slab follows the canonical internal words and earlier sites of the cell. -/
noncomputable def siteBase (siteID : N.Site ↪ Fin s) (aux : N.Site → ℕ)
    (v : {v : N.Site // cell v = c}) : ℕ :=
  guessedSize N cell c + CellSlabs.start (((Embedding.subtype _).trans siteID).trans Fin.valEmbedding)
    (fun w => aux w.val) v

/-- Site slab bounds in the complete private part of the assignment stack. -/
theorem siteBase_fits (siteID : N.Site ↪ Fin s) (aux : N.Site → ℕ)
    (v : {v : N.Site // cell v = c}) :
    siteBase N cell c siteID aux v + aux v.val ≤ guessedSize N cell c + siteSize N cell c aux := by
  rw [siteBase, Nat.add_assoc]
  exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

/-- The private bit vector is equivalent to all the cell's internal cable words. -/
noncomputable def guessedWords : (Fin (guessedSize N cell c) → Bool) ≃ N.InsideAssignment cell c :=
  CellSlabs.words (guessedRow N cell c edgeID) (fun e => N.width e.val)

/-- The supplied bit vector is equivalent to all crossing endpoints and argument ports. -/
noncomputable def suppliedWords [Fintype P] :
    (Fin (suppliedSize N cell c) → Bool) ≃ (∀ u : Supplied N cell c, Fin (suppliedWidth N cell c u) → Bool) :=
  CellSlabs.words (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)

/-- Bijection used to guess one copy of every private site staging slab. -/
noncomputable def siteWords (siteID : N.Site ↪ Fin s) (aux : N.Site → ℕ) :
    (Fin (siteSize N cell c aux) → Bool) ≃ (∀ v : {v : N.Site // cell v = c}, Fin (aux v.val) → Bool) :=
  CellSlabs.words (((Embedding.subtype _).trans siteID).trans Fin.valEmbedding) (fun v => aux v.val)

theorem ends {v : N.Site} (hv : cell v = c) {e : N.Edge} (he : N.src e = v ∨ N.dst e = v)
    (same : cell (N.src e) = cell (N.dst e)) : cell (N.src e) = c ∧ cell (N.dst e) = c := by
  rcases he with h | h
  · exact ⟨h ▸ hv, same.symm.trans (h ▸ hv)⟩
  · exact ⟨same.trans (h ▸ hv), h ▸ hv⟩

theorem incidence {v : N.Site} (hv : cell v = c) {e : N.Edge} (he : N.src e = v ∨ N.dst e = v) :
    cell (N.src e) = c ∨ cell (N.dst e) = c := by
  rcases he with h | h
  · exact Or.inl (h ▸ hv)
  · exact Or.inr (h ▸ hv)

variable [Fintype P]

/-- The position of a supplied bit within the compact external vector. -/
noncomputable def suppliedOrdinal (u : Supplied N cell c) (k : Fin (suppliedWidth N cell c u)) :
    Fin (suppliedSize N cell c) := CellSlabs.ordinal (suppliedRow N cell c edgeID portID) _ ⟨u,k⟩

/-- Address of the same shared wire bit as seen by a fine site inside the cell. -/
noncomputable def wire (v : {v : N.Site // cell v = c})
    (e : {e : N.Edge // N.src e = v.val ∨ N.dst e = v.val}) (k : Fin (N.width e.val)) :
    Fin (guessedSize N cell c) ⊕ Fin (suppliedSize N cell c) :=
  if h : cell (N.src e.val) = cell (N.dst e.val) then
    .inl (CellSlabs.ordinal (guessedRow N cell c edgeID) _ ⟨⟨e.val, ends N cell c v.property e.property h⟩, k⟩)
  else .inr (suppliedOrdinal N cell c edgeID portID
    (.inl ⟨⟨e.val,h⟩, incidence N cell c v.property e.property⟩) k)

/-- The external port word is supplied only to its attached fine site's cell. -/
noncomputable def port (v : {v : N.Site // cell v = c}) (p : {p : P // N.attach p = v.val})
    (k : Fin (bits p.val)) : Fin (suppliedSize N cell c) :=
  suppliedOrdinal N cell c edgeID portID (.inr ⟨p.val, (congrArg cell p.property).trans v.property⟩) k

variable {R : Type*} [CommSemiring R]

/-- The product read from two physical bit vectors. -/
noncomputable def factor (table : N.Tables R) (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) : R :=
  ∏ v : {v : N.Site // cell v = c}, table v.val
    (fun e k => (wire N cell c edgeID portID v e k).elim g x)
    (fun p k => x (port N cell c edgeID portID v p k))

/-- Summing compact internal guesses computes the contracted tensor's actual cell entry. -/
theorem sum_factor [Fintype C] [DecidableEq C]
    (pos : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (table : N.Tables R) (w : ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (args : ∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool) :
    let values : ∀ u : Supplied N cell c, Fin (suppliedWidth N cell c u) → Bool := fun u =>
      match u with | .inl e => w e | .inr p => args p
    let x := (suppliedWords N cell c edgeID portID).symm values
    (∑ g, factor N cell c edgeID portID table g x) = N.cellTables cell pos table c w args := by
  intro values x
  have read (u : Supplied N cell c) (i : Fin (suppliedWidth N cell c u)) :
      x (suppliedOrdinal N cell c edgeID portID u i) = values u i :=
    congrFun (congrFun ((suppliedWords N cell c edgeID portID).apply_symm_apply values) u) i
  unfold Network.cellTables
  apply Fintype.sum_equiv (guessedWords N cell c edgeID)
  intro g
  unfold factor
  apply Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
  intro v _
  congr 1
  · funext e k
    by_cases h : cell (N.src e.val) = cell (N.dst e.val)
    · simp only [wire,h,dite_true]
      rfl
    · simp only [wire,h,dite_false,Sum.elim_inr]
      apply read
  · funext p k
    apply read

omit [Fintype P] in
/-- A site staging area forced to specified values has exactly one valid assignment,
for each setting of the internal wires. -/
theorem sum_staged (siteID : N.Site ↪ Fin s) (aux : N.Site → ℕ)
    (expected : (Fin (guessedSize N cell c) → Bool) → ∀ v : {v : N.Site // cell v = c}, Fin (aux v.val) → Bool)
    (f : (Fin (guessedSize N cell c) → Bool) → R) :
    (∑ g, ∑ y : Fin (siteSize N cell c aux) → Bool,
      if siteWords N cell c siteID aux y = expected g then f g else 0) = ∑ g, f g := by
  apply Finset.sum_congr rfl
  intro g _
  simp only [← Equiv.eq_symm_apply]
  simp

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataSlabs
section
/-! # Distinct destination bits in the compacted data directory and the cell banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open CellSlabs Function
open scoped Classical

/-- Candidate numbers retained by the positive-width compacting writer. -/
def Layout.populated (d : Layout) (pp lp : ℕ → ℕ × ℕ) : List ℕ :=
  (List.range d.candidates).filter fun i => 0 < (d.row pp lp i).width

/-- The concrete demand directory preserves the exact increasing order of the
selected candidate numbers. -/
theorem Layout.directory_eq_populated (d : Layout) (pp lp : ℕ → ℕ × ℕ) :
    d.directory pp lp = (d.populated pp lp).map (d.row pp lp) := by
  simp [Layout.directory,Layout.populated,List.filter_map,Function.comp_def]

/-- Candidate number of each actual populated row. Filtering never identifies two
indices, including when two records have the same source or target team. -/
def Layout.populatedIndex (d : Layout) (pp lp : ℕ → ℕ × ℕ) :
    Fin (d.directory pp lp).length ↪ Fin d.candidates where
  toFun i :=
    let h : i.val < (d.populated pp lp).length := by simpa only [d.directory_eq_populated,List.length_map] using i.isLt
    let n := (d.populated pp lp)[i.val]'h
    ⟨n, List.mem_range.mp (List.mem_filter.mp (List.getElem_mem h)).1⟩
  inj' := by
    intro i j e
    have same := congrArg Fin.val e
    have nd : (d.populated pp lp).Nodup := List.nodup_range.filter _
    exact Fin.ext (nd.getElem_inj_iff.mp same)

/-- Reading a compacted input record is the candidate evaluated at its true public number. -/
theorem Layout.populatedRow (d : Layout) (pp lp : ℕ → ℕ × ℕ) (i : Fin (d.directory pp lp).length) :
    (d.directory pp lp)[i.val] = d.row pp lp (d.populatedIndex pp lp i) := by
  simp only [d.directory_eq_populated,List.getElem_map]
  rfl

namespace DataSlabs

variable {A : Type*} [Fintype A] {cells : ℕ}
variable (cell : A → Fin cells) (row : A ↪ ℕ) (width : A → ℕ)

/-- Physical size of the supplied-data portion of a cell bank. -/
noncomputable def size (c : Fin cells) : ℕ := ∑ t, if cell t = c then width t else 0

/-- Within-cell displacement of the first bit of a supplied private description or
live input block. Only the widths of earlier supplied words belonging to this cell
contribute. -/
noncomputable def base (a : A) : ℕ :=
  start row (fun t => if cell t = cell a then width t else 0) a

/-- The slot interval fits into its owning bank even for an empty supplied word. -/
theorem base_end_le (a : A) : base cell row width a + width a ≤ size cell width (cell a) := by
  simpa [base,size] using end_le_capacity row (fun t => if cell t = cell a then width t else 0) a

/-- The fixed-stride absolute address used by the two-word cell-owner directory. -/
noncomputable def address (origin stride : ℕ) (x : (a : A) × Fin (width a)) : ℕ :=
  origin+(cell x.1).val*stride+base cell row width x.1+x.2.val

/-- The absolute addresses distinguish every supplied slot on every cell. Within one
cell this uses the checked row-prefix bijection. Across cells it uses the fitted stride. -/
theorem address_injective (origin stride : ℕ) (room : ∀ c, size cell width c ≤ stride) :
    Injective (address cell row width origin stride) := by
  rintro ⟨a,k⟩ ⟨b,j⟩ eq
  change origin + (cell a).val*stride + base cell row width a + k.val =
    origin + (cell b).val*stride + base cell row width b + j.val at eq
  have ha := (Nat.add_lt_add_left k.isLt _).trans_le ((base_end_le cell row width a).trans (room _))
  have hb := (Nat.add_lt_add_left j.isLt _).trans_le ((base_end_le cell row width b).trans (room _))
  have same : cell a = cell b := by
    apply Fin.ext
    rcases lt_trichotomy (cell a).val (cell b).val with hl | he | hg
    · have h := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at h; omega
    · exact he
    · have h := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hg)
      rw [Nat.succ_mul] at h; omega
  let wid := fun t => if cell t = cell a then width t else 0
  let ka : Fin (wid a) := ⟨k.val, by simp [wid]⟩
  let jb : Fin (wid b) := ⟨j.val, by simp [wid,same]⟩
  have val : (ordinal row wid ⟨a,ka⟩).val = (ordinal row wid ⟨b,jb⟩).val := by
    have eb : base cell row width b = start row wid b := by simp [base,wid,same]
    change base cell row width a + k.val = start row wid b + j.val
    rw [← eb]
    rw [same] at eq
    omega
  have hk := (ordinal row wid).injective (Fin.ext val)
  have eab : a = b := congrArg Sigma.fst hk
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext (by omega : k.val = j.val))

end DataSlabs
end Packing.Directory

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0070x4
section


-- SOURCE OAI.Computability.VPVNP.CircuitSize
section
/-!
# Minimum exact circuit size

Every formal polynomial has a division-free arithmetic circuit. Taking the
minimum over topologically ordered circuits therefore defines the gate count
`L_F` of §1, including zero-gate circuits for variables and field constants.
-/

namespace OAI
namespace Computability
namespace VPVNP

variable {R σ τ : Type*} [CommRing R]

/-- A single scalar input is an output of a circuit with no binary gates. -/
def Circuit.constant (a : R) : Circuit R σ 0 := ⟨.nil, .const a⟩

/-- A single variable is an output of a circuit with no binary gates. -/
def Circuit.variable (i : σ) : Circuit R σ 0 := ⟨.nil, .var i⟩

@[simp] theorem Circuit.polynomial_constant (a : R) :
    (Circuit.constant a : Circuit R σ 0).polynomial = MvPolynomial.C a := rfl

@[simp] theorem Circuit.polynomial_variable (i : σ) :
    (Circuit.variable i : Circuit R σ 0).polynomial = MvPolynomial.X i := rfl

/-- Every multivariate polynomial is the formal output of a finite exact circuit. -/
theorem exists_circuit_polynomial (p : MvPolynomial σ R) :
    ∃ n, ∃ c : Circuit R σ n, c.polynomial = p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, Circuit.constant a, rfl⟩
  | add p q hp hq =>
    obtain ⟨n, c, rfl⟩ := hp
    obtain ⟨m, d, rfl⟩ := hq
    exact ⟨n + m + 1, Circuit.combine .add c d, Circuit.polynomial_combine ..⟩
  | mul_X p i hp =>
    obtain ⟨n, c, rfl⟩ := hp
    exact ⟨n + 0 + 1, Circuit.combine .mul c (Circuit.variable i),
      Circuit.polynomial_combine ..⟩

/-- The least number of binary addition, subtraction and multiplication gates
in a circuit computing `p` as a formal polynomial, with arbitrary scalar inputs. -/
noncomputable def circuitSize (p : MvPolynomial σ R) : ℕ := by
  classical
  exact Nat.find (exists_circuit_polynomial p)

theorem circuitSize_spec (p : MvPolynomial σ R) :
    ∃ c : Circuit R σ (circuitSize p), c.polynomial = p := by
  classical
  exact Nat.find_spec (exists_circuit_polynomial p)

theorem circuitSize_le_iff {p : MvPolynomial σ R} {n : ℕ} :
    circuitSize p ≤ n ↔ ∃ m ≤ n, ∃ c : Circuit R σ m, c.polynomial = p := by
  classical
  exact Nat.find_le_iff (exists_circuit_polynomial p) n

theorem circuitSize_le_of_circuit {n : ℕ} (c : Circuit R σ n) :
    circuitSize c.polynomial ≤ n :=
  circuitSize_le_iff.mpr ⟨n, le_rfl, c, rfl⟩

@[simp] theorem circuitSize_C (a : R) : circuitSize (MvPolynomial.C (σ := σ) a) = 0 :=
  Nat.eq_zero_of_le_zero (circuitSize_le_of_circuit (Circuit.constant a))

@[simp] theorem circuitSize_X (i : σ) : circuitSize (MvPolynomial.X (R := R) i) = 0 :=
  Nat.eq_zero_of_le_zero (circuitSize_le_of_circuit (Circuit.variable i))

theorem circuitSize_binOp_le (op : BinOp) (p q : MvPolynomial σ R) :
    circuitSize (op.apply p q) ≤ circuitSize p + circuitSize q + 1 := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  obtain ⟨d, hd⟩ := circuitSize_spec q
  simpa only [Circuit.polynomial_combine, hc, hd] using
    circuitSize_le_of_circuit (Circuit.combine op c d)

/-- Replacing variables by variables or constants preserves an upper bound
on the number of binary gates, regardless of the field constants used. -/
theorem circuitSize_projection_le (φ : Projection R σ τ) (p : MvPolynomial σ R) :
    circuitSize (φ.hom p) ≤ circuitSize p := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  simpa only [Circuit.project_polynomial, hc] using circuitSize_le_of_circuit (c.subst φ id)

/-- Applying a scalar homomorphism to the output cannot increase its minimum gate count. -/
theorem circuitSize_map_le {S : Type*} [CommRing S] (f : R →+* S) (p : MvPolynomial σ R) :
    circuitSize (MvPolynomial.map f p) ≤ circuitSize p := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  simpa only [Circuit.map_polynomial, hc] using circuitSize_le_of_circuit (c.mapConstants f)

/-- Section 1's reduction to one algebraically closed field. For a polynomial over
the prime field `k`, a lower bound over its algebraic closure `K` holds with the
same numerical value over every field extension `F` of `k`. -/
theorem circuitSize_descent_le {k K F : Type*} [Field k] [Field K] [Field F]
    [Algebra k K] [Algebra k F] [IsAlgClosed K] (p : MvPolynomial σ k) :
    circuitSize (MvPolynomial.map (algebraMap k K) p) ≤
      circuitSize (MvPolynomial.map (algebraMap k F) p) := by
  obtain ⟨c, hc⟩ := circuitSize_spec (MvPolynomial.map (algebraMap k F) p)
  obtain ⟨f, hf⟩ := c.exists_scalar_relabeling (K := K) p hc
  simpa only [hf] using circuitSize_le_of_circuit (c.mapConstants f)

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.Classes
section
/-! # Nonuniform arithmetic complexity classes

A family is indexed by its length. Its variables may be any finite type at that length.
The bounds are asymptotic, with an exponent and a leading constant independent of the
length. Circuits compute formal polynomials, and only Boolean witness variables are
specialized to field elements in the definition of VNP.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

/-- There are fixed natural numbers `A`, `d` and `N` such that `f n ≤ A * n^d` for every `n ≥
N`. -/
def PolynomiallyBounded (f : ℕ → ℕ) : Prop :=
  ∃ A d N : ℕ, ∀ n ≥ N, f n ≤ A * n ^ d

variable {F : Type*} [Field F] {σ τ : ℕ → Type} [∀ n, Fintype (σ n)]

/-- A sequence of formal polynomials over `F` whose variable type `σ n` may depend on the index
`n`. -/
abbrev Family (F : Type*) [CommSemiring F] (σ : ℕ → Type) :=
  (n : ℕ) → MvPolynomial (σ n) F

/-- Both the number of variables and the total degree of the indexed polynomials are
polynomially bounded in the family index. -/
def PFamily (p : Family F σ) : Prop :=
  PolynomiallyBounded (fun n => Fintype.card (σ n)) ∧
    PolynomiallyBounded (fun n => (p n).totalDegree)

/-- The family has polynomially bounded variable count and degree, and each member is computed
exactly as a formal polynomial by arithmetic circuits of polynomially bounded size with
arbitrary field constants. -/
def IsVP (p : Family F σ) : Prop :=
  PFamily p ∧ PolynomiallyBounded (fun n => circuitSize (p n))

/-- Substitution of the bits of a single witness, leaving the output variables formal. -/
noncomputable def witnessValue {X W : Type} (bits : W → Bool) :
    MvPolynomial (X ⊕ W) F →+* MvPolynomial X F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim MvPolynomial.X
    (fun i => MvPolynomial.C (if bits i then 1 else 0)))

/-- A polynomial family obtained by summing a VP family over all Boolean assignments to a
polynomially bounded number of witness variables, with the output variables left formal. -/
def IsVNP (p : Family F σ) : Prop :=
  PFamily p ∧ ∃ (W : ℕ → Type) (inst : ∀ n, Fintype (W n))
    (g : Family F (fun n => σ n ⊕ W n)),
    PolynomiallyBounded (fun n => @Fintype.card _ (inst n)) ∧ IsVP g ∧
    ∀ n, p n = ∑ y : W n → Bool, witnessValue y (g n)

/-- The source index can grow polynomially and need not be monotone. -/
def PProjects (target : Family F τ) (source : Family F σ) : Prop :=
  ∃ r : ℕ → ℕ, PolynomiallyBounded r ∧
    ∀ n, ∃ φ : Projection F (σ (r n)) (τ n), φ.hom (source (r n)) = target n

/-- The family belongs to VNP and every VNP family over the same field is obtained from it by a
polynomially bounded reindexing and substitutions of variables by target variables or field
constants. -/
def VNPComplete (p : Family F σ) : Prop :=
  IsVNP p ∧ ∀ (τ : ℕ → Type) [∀ n, Fintype (τ n)] (g : Family F τ), IsVNP g → PProjects g p

/-- The strict lower bound required in Theorem 1.1 excludes membership in VP. -/
theorem not_isVP_of_eventual_size {p : Family F σ}
    (h : EventuallySuperpolynomial (fun n => circuitSize (p n))) : ¬ IsVP p :=
  fun hp => h.not_polynomially_bounded hp.2

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseEventWeights
section
/-! # Weights of the interval events in an ordered parse

Each production occurrence contributes its grammar scalar. Each leaf also contributes
its input value. The interval coordinate distinguishes repeated occurrences of the same
production. Consequently a product over the finite event table counts these repetitions
with the same multiplicity as the recursive parse weight.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open MvPolynomial OrderedParse

variable {R S V H : Type*} {n : ℕ} [CommSemiring R]

/-- Scalar of a terminal or binary production. A binary coordinate outside the
layer or split bounds of the grammar receives zero. -/
def eventScalar (G : ParseGrammar R V H n) (e : ParseEvent V H) : R :=
  match e.production with
  | .inl v => G.terminal e.state v
  | .inr (b, i, j) =>
    if hd : e.layer < n then
      if hb : b < e.layer then G.binary ⟨e.layer, hd⟩ e.state ⟨b, hb⟩ i j else 0
    else 0

/-- Optional variable supplied by a leaf production. -/
def ParseEvent.leafVariable? (e : ParseEvent V H) : Option V :=
  e.production.elim some (fun _ => none)

/-- A terminal contributes its input value, and a binary production contributes one. -/
def ParseEvent.leafValue [One S] (e : ParseEvent V H) (input : V → S) : S :=
  e.leafVariable?.elim 1 input

/-- Multiplying the selected production scalars recovers the recursively defined
parse weight, independently of the left endpoint of the root interval. -/
theorem prod_eventScalar (G : ParseGrammar R V H n) {d : ℕ} (t : OrderedParse V H d)
    (hd : d < n) (l : ℕ) (h : H) :
    ∏ e ∈ t.events l h, G.eventScalar e = G.weight ⟨d, hd⟩ h t := by
  classical
  induction t generalizing l h with
  | leaf v => simp [events, rootEvent, eventScalar]
  | @node k b i j left right ih₁ ih₂ =>
    rw [events, Finset.prod_insert (rootEvent_notMem_children b i j left right l h),
      Finset.prod_union (disjoint_childEvents b i j left right l), weight_node]
    have hleft := (leftDegree ⟨k + 1, hd⟩ b).isLt
    have hright := (rightDegree ⟨k + 1, hd⟩ b).isLt
    rw [ih₁ hleft, ih₂ hright]
    simp [eventScalar, rootEvent, hd, b.isLt, mul_assoc, leftDegree, rightDegree]

/-- The product of the leaf inputs over the event table is the product of the
parse's left-to-right list of leaves. -/
theorem prod_leafValue [CommMonoid S] (input : V → S) {d : ℕ} (t : OrderedParse V H d)
    (l : ℕ) (h : H) :
    ∏ e ∈ t.events l h, e.leafValue input = (t.leaves.map input).prod := by
  classical
  induction t generalizing l h with
  | leaf v => simp [events, rootEvent, ParseEvent.leafValue, ParseEvent.leafVariable?, leaves]
  | node b i j left right ih₁ ih₂ =>
    rw [events, Finset.prod_insert (rootEvent_notMem_children b i j left right l h),
      Finset.prod_union (disjoint_childEvents b i j left right l), ih₁, ih₂]
    simp [rootEvent, ParseEvent.leafValue, ParseEvent.leafVariable?, leaves]

variable [CommSemiring S]

/-- Local scalar and leaf factors can be multiplied at each selected event. -/
theorem prod_eventWeights (G : ParseGrammar R V H n) (scalar : R →+* S) (input : V → S)
    (d : Fin n) (h : H) (t : OrderedParse V H d.val) (l : ℕ) :
    ∏ e ∈ t.events l h, scalar (G.eventScalar e) * e.leafValue input =
      scalar (G.weight d h t) * (t.leaves.map input).prod := by
  rw [Finset.prod_mul_distrib, ← map_prod, prod_eventScalar G t d.isLt, prod_leafValue]

/-- Evaluating the grammar is a sum of products over canonical finite event tables. -/
theorem eval₂_eq_sum_eventWeights [Fintype V] [Fintype H] (G : ParseGrammar R V H n)
    (scalar : R →+* S) (input : V → S) (d : Fin n) (h : H) (l : ℕ) :
    eval₂Hom scalar input (G.eval d h) = ∑ t : OrderedParse V H d.val,
      ∏ e ∈ t.events l h, scalar (G.eventScalar e) * e.leafValue input := by
  rw [G.eval₂_eq_sum]
  simp only [G.prod_eventWeights]

/-- The formal state polynomial is the weighted sum of its finite event tables. -/
theorem eval_eq_sum_eventWeights [Fintype V] [Fintype H] (G : ParseGrammar R V H n)
    (d : Fin n) (h : H) (l : ℕ) :
    G.eval d h = ∑ t : OrderedParse V H d.val,
      ∏ e ∈ t.events l h, C (G.eventScalar e) * e.leafValue X := by
  rw [G.eval_eq_sum]
  simp only [G.prod_eventWeights]

/-- In the Boolean witness sum, an output variable remains formal and a witness
variable contributes its chosen bit as a field constant at each leaf. -/
theorem witnessValue_eval_eq_sum_eventWeights {F : Type*} [Field F] {X W : Type}
    [Fintype X] [Fintype W] [Fintype H] (G : ParseGrammar F (X ⊕ W) H n)
    (bits : W → Bool) (d : Fin n) (h : H) (l : ℕ) :
    witnessValue bits (G.eval d h) = ∑ t : OrderedParse (X ⊕ W) H d.val,
      ∏ e ∈ t.events l h, C (G.eventScalar e) *
        e.leafValue (Sum.elim MvPolynomial.X (fun w => C (if bits w then 1 else 0))) :=
  G.eval₂_eq_sum_eventWeights ..

end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PolynomialBounds
section
/-!
# Closure properties of nonuniform polynomial bounds

The index of a p-projection may revisit small lengths infinitely often. A global
bound by a power of `n + 1` handles those lengths when composing two indices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PolynomiallyBounded

variable {f g : ℕ → ℕ}

/-- An eventual upper estimate by a polynomially bounded function suffices. -/
theorem of_eventually_le (hg : PolynomiallyBounded g) (N : ℕ)
    (h : ∀ n ≥ N, f n ≤ g n) : PolynomiallyBounded f := by
  obtain ⟨A, d, M, hM⟩ := hg
  refine ⟨A, d, max N M, fun n hn => ?_⟩
  exact (h n ((le_max_left ..).trans hn)).trans (hM n ((le_max_right ..).trans hn))

theorem of_le (hg : PolynomiallyBounded g) (h : ∀ n, f n ≤ g n) : PolynomiallyBounded f :=
  hg.of_eventually_le 0 fun n _ => h n

theorem const (c : ℕ) : PolynomiallyBounded (fun _ => c) :=
  ⟨c, 0, 0, fun _ _ => by simp⟩

theorem id : PolynomiallyBounded (fun n => n) :=
  ⟨1, 1, 0, fun _ _ => by simp⟩

theorem add (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n + g n) := by
  obtain ⟨A, a, N, hA⟩ := hf
  obtain ⟨B, b, M, hB⟩ := hg
  refine ⟨A + B, max a b, max 1 (max N M), fun n hn => ?_⟩
  have hn₁ : 1 ≤ n := (le_max_left ..).trans hn
  have hN : N ≤ n := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have hM : M ≤ n := (le_max_right ..).trans ((le_max_right ..).trans hn)
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · exact (hA n hN).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn₁ (le_max_left ..)))
  · exact (hB n hM).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn₁ (le_max_right ..)))

theorem mul (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n * g n) := by
  obtain ⟨A, a, N, hA⟩ := hf
  obtain ⟨B, b, M, hB⟩ := hg
  refine ⟨A * B, a + b, max N M, fun n hn => ?_⟩
  calc
    f n * g n ≤ (A * n ^ a) * (B * n ^ b) :=
      Nat.mul_le_mul (hA n ((le_max_left ..).trans hn)) (hB n ((le_max_right ..).trans hn))
    _ = (A * B) * n ^ (a + b) := by rw [pow_add]; ac_rfl

theorem pow (hf : PolynomiallyBounded f) (b : ℕ) :
    PolynomiallyBounded (fun n => f n ^ b) := by
  obtain ⟨A, a, N, hA⟩ := hf
  exact ⟨A ^ b, a * b, N, fun n hn =>
    by simpa only [mul_pow, pow_mul] using Nat.pow_le_pow_left (hA n hn) b⟩

theorem succ : PolynomiallyBounded (fun n => n + 1) := id.add (const 1)

/-- Absorb the finite initial segment of a bounded function into its leading constant. -/
theorem exists_global_bound (hf : PolynomiallyBounded f) :
    ∃ A d : ℕ, ∀ n, f n ≤ A * (n + 1) ^ d := by
  obtain ⟨A, d, N, hA⟩ := hf
  let B := ∑ i ∈ Finset.range N, f i
  refine ⟨A + B, d, fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hA n hn).trans (Nat.mul_le_mul (Nat.le_add_right ..)
      (Nat.pow_le_pow_left (Nat.le_succ _) d))
  · have hB : f n ≤ B := Finset.single_le_sum (fun i _ => Nat.zero_le (f i))
      (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
    exact hB.trans ((Nat.le_add_left B A).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))))

/-- Composition preserves polynomial bounds even for nonmonotone index functions. -/
theorem comp (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f (g n)) := by
  obtain ⟨A, d, hA⟩ := hf.exists_global_bound
  exact ((const A).mul ((hg.add (const 1)).pow d)).of_le (fun n => hA (g n))

end PolynomiallyBounded

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.CompleteFieldDescent
section
/-!
# Uniformity across fields of a fixed characteristic

Section 15.1 of *VP and VNP differ over every field* proves its bounds for the
Hamiltonian cycle and permanent over an algebraic closure of the prime field.
The sums defining these polynomials commute with coefficient maps. Thus the
same threshold and exponent in a bound over that closure apply to every field
of the given characteristic, even when circuits use arbitrary constants.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

@[simp] theorem map_hamiltonianCyclePolynomial (f : R →+* S) (m : ℕ) :
    map f (hamiltonianCyclePolynomial R m) = hamiltonianCyclePolynomial S m := by
  simp only [hamiltonianCyclePolynomial, map_sum, map_prod, map_X]

@[simp] theorem map_permanentPolynomial (f : R →+* S) (m : ℕ) :
    map f (permanentPolynomial R m) = permanentPolynomial S m := by
  simp only [permanentPolynomial_eq_sum, map_sum, map_prod, map_X]

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F]

/-- Every integer polynomial has minimum gate count over an algebraically closed
field among fields of the same characteristic. This includes characteristic zero. -/
theorem circuitSize_intCast_descent {σ : Type*} (q : ℕ) [CharP K q] [CharP F q]
    (P : MvPolynomial σ ℤ) :
    circuitSize (map (Int.castRingHom K) P) ≤ circuitSize (map (Int.castRingHom F) P) := by
  have through (k : Type) [Field k] [Algebra k K] [Algebra k F] :
      circuitSize (map (Int.castRingHom K) P) ≤ circuitSize (map (Int.castRingHom F) P) := by
    have hK : (algebraMap k K).comp (Int.castRingHom k) = Int.castRingHom K := Subsingleton.elim ..
    have hF : (algebraMap k F).comp (Int.castRingHom k) = Int.castRingHom F := Subsingleton.elim ..
    simpa only [map_map, hK, hF] using
      circuitSize_descent_le (K := K) (F := F) (map (Int.castRingHom k) P)
  rcases CharP.char_is_prime_or_zero K q with hp | rfl
  · have : Fact q.Prime := ⟨hp⟩
    let := ZMod.algebra K q
    let := ZMod.algebra F q
    exact through (ZMod q)
  · have := CharP.charP_to_charZero K
    have := CharP.charP_to_charZero F
    exact through ℚ

/-- For an integer family, a lower bound over one algebraically closed field
supplies a single threshold before quantifying over all fields of the characteristic. -/
theorem circuitSize_intCast_uniform_bound {σ : ℕ → Type*} (P : (n : ℕ) → MvPolynomial (σ n) ℤ)
    (q C N : ℕ) [CharP K q]
    (h : ∀ n ≥ N, n ^ C < circuitSize (map (Int.castRingHom K) (P n))) :
    ∀ n ≥ N, ∀ (F : Type*) [Field F] [CharP F q],
      n ^ C < circuitSize (map (Int.castRingHom F) (P n)) := by
  intro n hn F _ _
  exact (h n hn).trans_le (circuitSize_intCast_descent q (P n))

/-- Comparison of directed Hamiltonian-cycle circuit sizes at the same order. -/
theorem hamiltonianCyclePolynomial_size_descent (q m : ℕ) [CharP K q] [CharP F q] :
    circuitSize (hamiltonianCyclePolynomial K m) ≤ circuitSize (hamiltonianCyclePolynomial F m) := by
  simpa only [map_hamiltonianCyclePolynomial] using
    circuitSize_intCast_descent (K := K) (F := F) q (hamiltonianCyclePolynomial ℤ m)

/-- Comparison of permanent circuit sizes at the same order. Scalar descent
applies in every characteristic, including characteristic two. -/
theorem permanentPolynomial_size_descent (q m : ℕ) [CharP K q] [CharP F q] :
    circuitSize (permanentPolynomial K m) ≤ circuitSize (permanentPolynomial F m) := by
  simpa only [map_permanentPolynomial] using
    circuitSize_intCast_descent (K := K) (F := F) q (permanentPolynomial ℤ m)

/-- A threshold for Hamiltonian cycles over the algebraic closure works uniformly
for every field of its characteristic. -/
theorem hamiltonianCyclePolynomial_uniform_bound (q C N : ℕ) [CharP K q]
    (h : ∀ m ≥ N, m ^ C < circuitSize (hamiltonianCyclePolynomial K m)) :
    ∀ m ≥ N, ∀ (F : Type*) [Field F] [CharP F q],
      m ^ C < circuitSize (hamiltonianCyclePolynomial F m) := by
  intro m hm F _ _
  exact (h m hm).trans_le (hamiltonianCyclePolynomial_size_descent q m)

/-- A threshold for the permanent over the algebraic closure works uniformly
for every field of its characteristic. -/
theorem permanentPolynomial_uniform_bound (q C N : ℕ) [CharP K q]
    (h : ∀ m ≥ N, m ^ C < circuitSize (permanentPolynomial K m)) :
    ∀ m ≥ N, ∀ (F : Type*) [Field F] [CharP F q],
      m ^ C < circuitSize (permanentPolynomial F m) := by
  intro m hm F _ _
  exact (h m hm).trans_le (permanentPolynomial_size_descent q m)

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.LogBounds
section
/-!
# Polynomial bit-length bounds for natural arithmetic

The binary logarithms of sizes are closed under sums, products, and raising
a size to a polynomially bounded exponent.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PolynomiallyBounded

variable {f g : ℕ → ℕ}

theorem clog (hf : PolynomiallyBounded f) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n)) :=
  hf.of_le fun _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem clog_mul (hf : PolynomiallyBounded (fun n => Nat.clog 2 (f n)))
    (hg : PolynomiallyBounded (fun n => Nat.clog 2 (g n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n * g n)) := by
  refine (hf.add hg).of_le fun n => Nat.clog_le_of_le_pow ?_
  change f n * g n ≤ 2 ^ (Nat.clog 2 (f n) + Nat.clog 2 (g n))
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

theorem clog_add (hf : PolynomiallyBounded (fun n => Nat.clog 2 (f n)))
    (hg : PolynomiallyBounded (fun n => Nat.clog 2 (g n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n + g n)) := by
  refine ((hf.add hg).add (PolynomiallyBounded.const 1)).of_le fun n => Nat.clog_le_of_le_pow ?_
  let e := Nat.clog 2 (f n) + Nat.clog 2 (g n)
  have h₁ : f n ≤ 2 ^ e := (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have h₂ : g n ≤ 2 ^ e := (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  change f n + g n ≤ 2 ^ (e + 1)
  rw [pow_succ, Nat.mul_two]
  exact Nat.add_le_add h₁ h₂

theorem clog_pow (hf : PolynomiallyBounded (fun n => Nat.clog 2 (f n)))
    (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n ^ g n)) := by
  refine (hf.mul hg).of_le fun n => Nat.clog_le_of_le_pow ?_
  change f n ^ g n ≤ 2 ^ (Nat.clog 2 (f n) * g n)
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

end PolynomiallyBounded

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ProjectionClosure
section
/-!
# Closure of VP and VNP under p-projections

The family receiving a projection has polynomially many variables. Lift a projection
through the VNP sum by projecting the visible variables and keeping each Boolean
witness variable as a formal input to the new summand.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

variable {F : Type*} [Field F] {X Y : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)]

/-- Formal variable-or-scalar substitution preserves a polynomial bound on the degree. -/
theorem PFamily.of_pProjects {p : Family F X} {q : Family F Y}
    (hq : PFamily q) (hpq : PProjects p q)
    (hvar : PolynomiallyBounded (fun n => Fintype.card (X n))) : PFamily p := by
  obtain ⟨r, hr, hφ⟩ := hpq
  refine ⟨hvar, (hq.2.comp hr).of_le fun n => ?_⟩
  obtain ⟨φ, he⟩ := hφ n
  rw [← he]
  exact φ.totalDegree_hom_le _

theorem IsVP.of_pProjects {p : Family F X} {q : Family F Y}
    (hq : IsVP q) (hpq : PProjects p q)
    (hvar : PolynomiallyBounded (fun n => Fintype.card (X n))) : IsVP p := by
  refine ⟨hq.1.of_pProjects hpq hvar, ?_⟩
  obtain ⟨r, hr, hφ⟩ := hpq
  apply (hq.2.comp hr).of_le
  intro n
  obtain ⟨φ, he⟩ := hφ n
  rw [← he]
  exact circuitSize_projection_le _ _

/-- Extend a projection of visible variables by the identity on witness variables. -/
def Projection.withWitness {σ τ W : Type} (φ : Projection F σ τ) :
    Projection F (σ ⊕ W) (τ ⊕ W) :=
  Sum.elim (fun i => (φ i).map Sum.inl id) (fun i => .inl (.inr i))

/-- Specializing the Boolean witness before or after the visible projection agrees. -/
theorem Projection.witnessValue_comp {σ τ W : Type} (φ : Projection F σ τ) (y : W → Bool) :
    (witnessValue (X := τ) y).comp (φ.withWitness.hom) =
      φ.hom.comp (witnessValue (X := σ) y) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [Projection.hom, witnessValue]
  · rintro (i | j)
    · cases h : φ i <;> simp [Projection.withWitness, Projection.hom, witnessValue, h]
    · cases h : y j <;> simp [Projection.withWitness, Projection.hom, witnessValue, h]

theorem IsVNP.of_pProjects {p : Family F X} {q : Family F Y}
    (hq : IsVNP q) (hpq : PProjects p q)
    (hvar : PolynomiallyBounded (fun n => Fintype.card (X n))) : IsVNP p := by
  obtain ⟨hqf, W, instW, g, hw, hg, hsum⟩ := hq
  let : ∀ n, Fintype (W n) := instW
  refine ⟨hqf.of_pProjects hpq hvar, ?_⟩
  obtain ⟨r, hr, hproj⟩ := hpq
  choose φ hφ using hproj
  let s : Family F (fun n => X n ⊕ W (r n)) := fun n => (φ n).withWitness.hom (g (r n))
  refine ⟨fun n => W (r n), fun n => instW (r n), s, hw.comp hr, ?_, ?_⟩
  · apply hg.of_pProjects ⟨r, hr, fun n => ⟨(φ n).withWitness, rfl⟩⟩
    simpa only [Fintype.card_sum] using hvar.add (hw.comp hr)
  · intro n
    rw [← hφ n, hsum, map_sum]
    apply Finset.sum_congr rfl
    intro y _
    exact DFunLike.congr_fun ((φ n).witnessValue_comp y).symm _

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ProjectionComposition
section
/-!
# Composition of polynomial projections

Following two variable-or-constant substitutions gives another substitution of
the same kind. For families, the source length is obtained by composing the two
polynomially bounded index functions.
-/

namespace OAI
namespace Computability
namespace VPVNP

variable {R σ τ υ : Type*}

/-- Follow a variable of the intermediate polynomial through the second projection. -/
def Projection.comp (ψ : Projection R τ υ) (φ : Projection R σ τ) : Projection R σ υ :=
  fun i => (φ i).elim ψ Sum.inr

theorem Projection.hom_comp [CommSemiring R] (ψ : Projection R τ υ) (φ : Projection R σ τ) :
    (ψ.comp φ).hom = ψ.hom.comp φ.hom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [Projection.hom]
  · intro i
    cases hi : φ i <;> simp [Projection.comp, Projection.hom, hi]

/-- A p-projection of a p-projection is a p-projection. -/
theorem PProjects.trans {F : Type*} [Field F] {X Y Z : ℕ → Type}
    {p : Family F X} {q : Family F Y} {s : Family F Z}
    (hpq : PProjects p q) (hqs : PProjects q s) : PProjects p s := by
  obtain ⟨r, hr, hφ⟩ := hpq
  obtain ⟨t, ht, hψ⟩ := hqs
  refine ⟨fun n => t (r n), ht.comp hr, fun n => ?_⟩
  obtain ⟨φ, heqφ⟩ := hφ n
  obtain ⟨ψ, heqψ⟩ := hψ (r n)
  exact ⟨φ.comp ψ, by rw [Projection.hom_comp, RingHom.comp_apply, heqψ, heqφ]⟩

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PerronBounds
section
/-!
# Bit lengths of Perron degrees and Macaulay dimensions

The coefficient count for a Perron relation permits a degree that depends on
the number of variables. Its binary logarithm remains polynomially bounded
when the variable count and the input-degree logarithm are polynomially
bounded. The same holds for the dimensions of the resulting Macaulay matrix.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

/-- The multiplier degree allowance obtained by substituting in a Perron
relation fits the paper's bound `H(d,t) = (2d)^(4(t+2))`. -/
theorem perronSimplexBound_le_paper_envelope {d t : ℕ} (hd : 3 ≤ d) :
    2 * (d + 1) * (perronSimplexBound (t + 1) (d + 1) + 1) ^ 2 ≤
      (2 * d) ^ (4 * (t + 2)) := by
  let b := 2 * d
  have hradix : 2 * (d + 2) ≤ b ^ 2 := by dsimp [b]; nlinarith
  have hcoef : 2 * (d + 1) ≤ b ^ 2 := by dsimp [b]; nlinarith
  have hpos : 1 ≤ (2 * (d + 2)) ^ (t + 1) := one_le_pow₀ (by omega)
  have hbase : perronSimplexBound (t + 1) (d + 1) + 1 ≤ b ^ (2 * (t + 1) + 1) := calc
    _ ≤ 3 * (2 * (d + 2)) ^ (t + 1) := by
      change 2 * (2 * (d + 2)) ^ (t + 1) + 1 ≤ _
      omega
    _ ≤ b * (b ^ 2) ^ (t + 1) :=
      Nat.mul_le_mul (by dsimp [b]; omega) (Nat.pow_le_pow_left hradix _)
    _ = _ := by rw [← pow_mul, pow_succ]; ac_rfl
  calc
    _ ≤ b ^ 2 * (b ^ (2 * (t + 1) + 1)) ^ 2 :=
      Nat.mul_le_mul hcoef (Nat.pow_le_pow_left hbase _)
    _ = b ^ (4 * (t + 2)) := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- The Perron degree has polynomial bit length even for input degrees of
polynomial bit length. -/
theorem polynomiallyBounded_clog_perronSimplexBound {m d : ℕ → ℕ} (hm : PolynomiallyBounded m)
    (hd : PolynomiallyBounded (fun n => Nat.clog 2 (d n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (perronSimplexBound (m n) (d n))) := by
  have hc := PolynomiallyBounded.clog (PolynomiallyBounded.const 2)
  exact PolynomiallyBounded.clog_mul hc (PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul hc
    (PolynomiallyBounded.clog_add hd (PolynomiallyBounded.clog (PolynomiallyBounded.const 1)))) hm)

/-- The paper's effective Nullstellensatz multiplier allowance has polynomial bit length. -/
theorem polynomiallyBounded_clog_paperBound {t d : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (hd : PolynomiallyBounded (fun n => Nat.clog 2 (d n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 ((2 * d n) ^ (4 * (t n + 2)))) :=
  PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul (PolynomiallyBounded.clog (PolynomiallyBounded.const 2)) hd)
    ((PolynomiallyBounded.const 4).mul (ht.add (PolynomiallyBounded.const 2)))

/-- Bit length of the actual index set of columns in a bounded coefficient matrix. -/
theorem polynomiallyBounded_clog_boundedMonomial {t D : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (hD : PolynomiallyBounded (fun n => Nat.clog 2 (D n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (Fintype.card (BoundedMonomial (t n) (D n)))) :=
  (PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_add hD (PolynomiallyBounded.clog (PolynomiallyBounded.const 1))) ht).of_le
    fun _ => Nat.clog_mono_right _ (card_boundedMonomial_le _ _)

/-- For a Macaulay matrix formed from a certificate of multiplier degree `H`
and equations of degree `d`, both index sets have polynomial bit length. -/
theorem polynomiallyBounded_clog_macaulayDimensions {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {t H d : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (hι : PolynomiallyBounded (fun n => Nat.clog 2 (Fintype.card (ι n))))
    (hH : PolynomiallyBounded (fun n => Nat.clog 2 (H n)))
    (hd : PolynomiallyBounded (fun n => Nat.clog 2 (d n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (Fintype.card (ι n × BoundedMonomial (t n) (H n)))) ∧
    PolynomiallyBounded (fun n => Nat.clog 2 (Fintype.card (BoundedMonomial (t n) (H n + d n)))) := by
  simp only [Fintype.card_prod]
  exact ⟨PolynomiallyBounded.clog_mul hι (polynomiallyBounded_clog_boundedMonomial ht hH),
    polynomiallyBounded_clog_boundedMonomial ht (PolynomiallyBounded.clog_add hH hd)⟩

/-- The bit-length allowance for the prime in the characteristic-zero reduction
stays polynomial even if the coefficients have singly exponential bit length. -/
theorem polynomiallyBounded_good_prime_bits {t H d b : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (hH : PolynomiallyBounded (fun n => Nat.clog 2 (H n)))
    (hd : PolynomiallyBounded (fun n => Nat.clog 2 (d n)))
    (hb : PolynomiallyBounded (fun n => Nat.clog 2 (b n))) :
    PolynomiallyBounded (fun n => let a := Nat.clog 2 (H n + d n + 1) * t n
      2 * (a + Nat.clog 2 (a + b n + 2)) + 1) := by
  have ha := (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog_add hH hd)
    (PolynomiallyBounded.clog (PolynomiallyBounded.const 1))).mul ht
  exact ((PolynomiallyBounded.const 2).mul (ha.add
    (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog ha) hb)
      (PolynomiallyBounded.clog (PolynomiallyBounded.const 2))))).add (PolynomiallyBounded.const 1)

end RadicalCertificate

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.BalancedGrammar
section
/-! # Balanced degree factors of a graded circuit grammar

Section 4.2 uses the ideal generated by states of degree between one third and
two thirds of the output degree. In a binary production above that interval, at
least one child reaches its lower endpoint. This expresses the output as a sum
of multiples of the balanced states. Homogeneous projection retains only the
complementary degree of each multiplier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open MvPolynomial

variable {R V H : Type*} [CommSemiring R] [Fintype V] [Fintype H] {n : ℕ}

/-- States whose declared degree lies in the balanced interval for `ℓ`. -/
abbrev BalancedIndex (n : ℕ) (H : Type*) (ℓ : ℕ) :=
  {s : Fin n × H // ℓ ≤ 3 * (s.1.val + 1) ∧ 3 * (s.1.val + 1) ≤ 2 * ℓ}

/-- The ideal generated by all balanced states. -/
noncomputable def balancedIdeal (G : ParseGrammar R V H n) (ℓ : ℕ) : Ideal (MvPolynomial V R) :=
  Ideal.span (Set.range (fun s : BalancedIndex n H ℓ => G.eval s.val.1 s.val.2))

/-- A state at or above the lower endpoint of the interval belongs to the balanced ideal. -/
theorem eval_mem_balancedIdeal (G : ParseGrammar R V H n) (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    (d : Fin n) (h : H) (hdeg : ℓ ≤ 3 * (d.val + 1)) : G.eval d h ∈ G.balancedIdeal ℓ := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    by_cases upper : 3 * (d.val + 1) ≤ 2 * ℓ
    · exact Ideal.subset_span ⟨⟨(d, h), hdeg, upper⟩, rfl⟩
    · rw [G.eval_binary (by omega) h]
      refine (G.balancedIdeal ℓ).sum_mem (fun b _ => (G.balancedIdeal ℓ).sum_mem
        (fun i _ => (G.balancedIdeal ℓ).sum_mem (fun j _ => ?_)))
      have sumDeg := split_degrees d b
      by_cases left : ℓ ≤ 3 * ((leftDegree d b).val + 1)
      · exact (G.balancedIdeal ℓ).mul_mem_right _
          ((G.balancedIdeal ℓ).mul_mem_left _ (ih _ (leftDegree_lt d b) i left))
      · exact (G.balancedIdeal ℓ).mul_mem_left _ (ih _ (rightDegree_lt d b) j (by omega))

/-- Explicit linear combination indexed by the balanced states, with polynomial coefficients. -/
theorem exists_balanced_expansion (G : ParseGrammar R V H n) (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    (d : Fin n) (h : H) (hdeg : ℓ ≤ 3 * (d.val + 1)) :
    ∃ m : BalancedIndex n H ℓ → MvPolynomial V R,
      G.eval d h = ∑ b, m b * G.eval b.val.1 b.val.2 := by
  obtain ⟨m, hm⟩ := Ideal.mem_span_range_iff_exists_fun.mp (G.eval_mem_balancedIdeal ℓ hℓ d h hdeg)
  exact ⟨m, hm.symm⟩

omit [Fintype V] in
private theorem component_mul_homogeneous {p q : MvPolynomial V R} {j t : ℕ}
    (hq : q.IsHomogeneous j) (hjt : j ≤ t) :
    homogeneousComponent t (p * q) = homogeneousComponent (t - j) p * q := by
  classical
  rw [homogeneousComponent_mul, Finset.sum_eq_single (t - j, j)]
  · rw [homogeneousComponent_eq_self hq]
  · rintro ⟨a, b⟩ hab hneq
    have hs : a + b = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hb : b ≠ j := by rintro rfl; apply hneq; congr 1; omega
    simp [homogeneousComponent_of_mem hq, hb]
  · intro hn
    exact (hn (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simpa using Nat.sub_add_cancel hjt))).elim

/-- Above the balanced interval, each multiplier may be taken homogeneous of
exactly the complementary degree. -/
theorem exists_homogeneous_balanced_expansion (G : ParseGrammar R V H n) (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    (d : Fin n) (h : H) (high : 2 * ℓ < 3 * (d.val + 1)) :
    ∃ m : BalancedIndex n H ℓ → MvPolynomial V R,
      (∀ b, (m b).IsHomogeneous (d.val + 1 - (b.val.1.val + 1))) ∧
      G.eval d h = ∑ b, m b * G.eval b.val.1 b.val.2 := by
  obtain ⟨m, hm⟩ := G.exists_balanced_expansion ℓ hℓ d h (by omega)
  refine ⟨fun b => homogeneousComponent (d.val + 1 - (b.val.1.val + 1)) (m b),
    fun _ => homogeneousComponent_isHomogeneous _ _, ?_⟩
  calc
    G.eval d h = homogeneousComponent (d.val + 1) (G.eval d h) :=
      (homogeneousComponent_eq_self (G.eval_isHomogeneous d h)).symm
    _ = ∑ b, homogeneousComponent (d.val + 1) (m b * G.eval b.val.1 b.val.2) := by
      rw [hm, map_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun b _ => component_mul_homogeneous (G.eval_isHomogeneous ..) ?_
      have := b.property.2
      omega

end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.HamiltonianRelabel
section
/-!
# Weighted directed Hamiltonian cycles on a finite vertex type

Relabel the vertices by matrix indices, substitute zero on forbidden arcs, and
put the indicated variable or scalar on each allowed arc. In the resulting
formal polynomial only the permitted spanning permutations contribute.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial
open scoped Classical

private theorem cycle_relabel {α β : Type*} (e : α ≃ β) {π : Equiv.Perm α}
    (h : π.IsCycleOn Set.univ) : (e.permCongr π).IsCycleOn Set.univ := by
  refine ⟨(e.permCongr π).bijective.bijOn_univ, fun x _ y _ => ?_⟩
  obtain ⟨i, hi⟩ := h.2 (Set.mem_univ (e.symm x)) (Set.mem_univ (e.symm y))
  refine ⟨i, ?_⟩
  change (e.permCongrHom π ^ i) x = y
  rw [← map_zpow]
  simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, hi, Equiv.apply_symm_apply]

/-- The projected matrix has the given arc label on allowed arcs and zero elsewhere. -/
theorem hamiltonian_projection_on_allowed {V R τ : Type*} [Fintype V] [CommRing R] {m : ℕ}
    (e : Fin m ≃ V) (hm : 0 < m) (ok : V → V → Prop) (w : V → V → τ ⊕ R) :
    ∃ ψ : Projection R (Fin m × Fin m) τ, ψ.hom (hamiltonianCyclePolynomial R m) =
      ∑ π : {π : Equiv.Perm V // π.IsCycleOn Set.univ ∧ ∀ i, ok i (π i)},
        ∏ i, (w i (π.val i)).elim X C := by
  classical
  let ψ : Projection R (Fin m × Fin m) τ := fun (i,j) =>
    if ok (e i) (e j) then w (e i) (e j) else .inr 0
  let good (π : Equiv.Perm V) := π.IsCycleOn Set.univ ∧ ∀ i, ok i (π i)
  let weight (π : Equiv.Perm V) := ∏ i, (w i (π i)).elim (X (R := R)) C
  refine ⟨ψ, ?_⟩
  change ψ.hom (hamiltonianCyclePolynomial R m) = ∑ π : {π // good π}, weight π.val
  rw [← Finset.sum_subtype (Finset.univ.filter good) (by simp) weight, Finset.sum_filter,
    ← e.permCongr.sum_comp (fun π => if good π then weight π else 0)]
  simp only [hamiltonianCyclePolynomial, spanningCycles, map_sum, Finset.sum_filter,
    hm, true_and]
  apply Finset.sum_congr rfl
  intro π _
  have hc : (e.permCongr π).IsCycleOn Set.univ ↔ π.IsCycleOn Set.univ := by
    constructor
    · intro hc
      have hr := cycle_relabel e.symm hc
      change (e.permCongr.symm (e.permCongr π)).IsCycleOn Set.univ at hr
      rw [Equiv.symm_apply_apply] at hr
      exact hr
    · exact cycle_relabel e
  by_cases hcycle : π.IsCycleOn Set.univ
  · simp only [hcycle, ite_true, good, hc, true_and, map_prod]
    by_cases hok : ∀ i, ok i (e.permCongr π i)
    · rw [ite_eq_left hok]
      dsimp only [weight]
      rw [← e.prod_comp (fun i => (w i (e.permCongr π i)).elim X C)]
      apply Finset.prod_congr rfl
      intro i _
      have hi : ok (e i) (e (π i)) := by simpa using hok (e i)
      simp [Projection.hom, ψ, hi]
    · rw [ite_eq_right hok]
      obtain ⟨v, hv⟩ := not_forall.mp hok
      apply Finset.prod_eq_zero (Finset.mem_univ (e.symm v))
      have hi : ¬ok v (e (π (e.symm v))) := hv
      simp [Projection.hom, ψ, hi]
  · simp [hcycle, good, hc]

end VPVNP
end Computability
end OAI
end
end
