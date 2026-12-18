module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Source sections preserved. Import the prerequisites for this group once.
public import OAI.SpectralParts.Batch03
public import OAI.SpectralParts.Batch05
public import OAI.SpectralParts.Batch01
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Tactic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.MvPolynomial.Degrees
public import OAI.SpectralParts.Batch04
public import Mathlib.GroupTheory.Perm.Fin
public import OAI.SpectralParts.Batch02
public import Mathlib
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Subadditive
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Finset.Preimage

@[expose] public section

-- PART OAI.SpectralParts.P21
section


-- MODULE OAI.Fused.B0051
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.PartialDiagonal
section
/-! # The value of a diagonal supported on a subset of sites

The site set is partitioned into occupied sites `S` and auxiliary sites `O`.
The spectral point and its normalizing diagonal live on the entire set.
Multiplicativity and local coordinate projections force the value on the
partial diagonal to be a fixed power of its dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped NNReal

noncomputable section

variable (S O K : Type*) [Fintype S] [Fintype O] [Nonempty S] [CommSemiring K]

/-- A common label on `S`, with one-dimensional slots on `O`. -/
def Raw.supportDiagonal (α : Type) [Fintype α] : Raw.{0} (S ⊕ O) K :=
  Raw.withTrivial O (Raw.diagonal S K α)

/-- The partial diagonals form a multiplicative family of tensor classes. -/
def supportDiagonalHom : ℕ →* TensorClass.{0} (S ⊕ O) K where
  toFun n := ofRaw (Raw.supportDiagonal S O K (Fin n))
  map_one' := by
    have he := (Raw.diagonal_equiv S K (Equiv.ofUnique (Fin 1) PUnit))
    have hu := Raw.diagonal_unit_equivalent.{0} S K
    have h (X Y : Raw.{0} S K) (hXY : X.Equivalent Y) :
        ofRaw (Raw.withTrivial O X) = ofRaw (Raw.withTrivial O Y) :=
      ofRaw_eq_iff.mpr ⟨Raw.withTrivial_restricts O hXY.1, Raw.withTrivial_restricts O hXY.2⟩
    exact (h _ _ he).trans ((h _ _ hu).trans
      (ofRaw_eq_iff.mpr (Raw.withTrivial_one_equivalent O)))
  map_mul' n m := by
    have he := Raw.diagonal_equiv S K (finProdFinEquiv (m := n) (n := m)).symm
    have hm := (Raw.diagonal_product_equivalent (I := S) (K := K) (α := Fin n) (β := Fin m))
    have h (X Y : Raw.{0} S K) (hXY : X.Equivalent Y) :
        ofRaw (Raw.withTrivial O X) = ofRaw (Raw.withTrivial O Y) :=
      ofRaw_eq_iff.mpr ⟨Raw.withTrivial_restricts O hXY.1, Raw.withTrivial_restricts O hXY.2⟩
    exact (h _ _ he).trans ((h _ _ hm).symm.trans
      (ofRaw_eq_iff.mpr (Raw.withTrivial_mul_equivalent O _ _)))

/-- Increasing the number of labels can only increase a partial diagonal. -/
theorem supportDiagonalHom_mono : Monotone (supportDiagonalHom S O K) := by
  intro n m h
  exact Raw.withTrivial_restricts O (Raw.diagonal_restricts_of_embedding S K (Fin.castLEEmb h))

/-- For any normalized spectral point on all sites, the log value of the
`q`-diagonal on `S` equals the value of the binary diagonal times `log₂ q`.
This applies to arbitrary positive integers, including nonsquares and nonpowers of two. -/
theorem supportDiagonal_log_price
    (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (S ⊕ O) K → _ → Prop))
    {q : ℕ} (hq : 0 < q) :
    Real.logb 2 (f.val (ofRaw (Raw.supportDiagonal S O K (Fin q))) : ℝ) =
      Real.logb 2 (f.val (ofRaw (Raw.supportDiagonal S O K (Fin 2))) : ℝ) * Real.logb 2 q := by
  let v := (normalizedSpectrum.toRingHom f).toMonoidHom.comp (supportDiagonalHom S O K)
  apply spectral_natCast_logb (A := ℕ) (v := v) _ q hq
  intro a b _ hab
  exact f.property.2.2.2.2 _ _ (supportDiagonalHom_mono S O K hab)

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.MaskDiagonal
section
/-! # Common-label diagonals in a fixed space of sites

On the support a local basis index is a label. Off the support the local
space has one basis index. The type of functions from the membership
proposition implements both cases in one coordinate format.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped Classical

variable {I : Type*} [Fintype I]

abbrev MaskLeg (S : Finset I) (α : Type) (i : I) := i ∈ S → α

/-- A partial diagonal in the ambient site set `I`. -/
noncomputable def Raw.maskDiagonal (K : Type*) [Field K] (S : Finset I) (α : Type) [Fintype α] :
    Raw.{0} I K :=
  ⟨MaskLeg S α, fun _ ↦ Fintype.ofFinite _, Crossing.basisTensor (fun (a : α) i (_ : i ∈ S) ↦ a)⟩

/-- Pairing independent terms in two basis presentations is multiplication
in the tensor semiring, up to the indicated local changes of coordinates. -/
theorem basisTensor_paired_eq_mul {K : Type*} [Field K]
    {A B C : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    {J L : Type} [Fintype J] [Fintype L] (a : J → ∀ i, A i) (b : L → ∀ i, B i)
    (c : J × L → ∀ i, C i) (e : ∀ i, C i ≃ A i × B i)
    (h : ∀ s t i, e i (c (s,t) i) = (a s i, b t i)) :
    ofRaw (I := I) (K := K) ⟨C, inferInstance, Crossing.basisTensor c⟩ =
      ofRaw (I := I) (K := K) ⟨A, inferInstance, Crossing.basisTensor a⟩ *
        ofRaw (I := I) (K := K) ⟨B, inferInstance, Crossing.basisTensor b⟩ := by
  classical
  rw [← ofRaw_mul]
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent e
  intro x
  change Crossing.basisTensor c x = Crossing.basisTensor a (fun i ↦ (e i (x i)).1) *
    Crossing.basisTensor b (fun i ↦ (e i (x i)).2)
  simp only [Crossing.basisTensor, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  have heq : x = c (s, t) ↔ ((fun i ↦ (e i (x i)).1) = a s ∧
      (fun i ↦ (e i (x i)).2) = b t) := by
    constructor
    · rintro rfl
      exact ⟨funext fun i ↦ congrArg Prod.fst (h s t i), funext fun i ↦ congrArg Prod.snd (h s t i)⟩
    · rintro ⟨ha,hb⟩
      funext i
      exact (e i).injective ((Prod.ext (congrFun ha i) (congrFun hb i)).trans (h s t i).symm)
  by_cases ha : (fun i ↦ (e i (x i)).1) = a s <;> simp [heq, ha]

/-- A basis presentation with two independent labels factors into the partial
diagonals on the supports where the labels are read. -/
theorem basisTensor_eq_maskDiagonal_mul {K : Type*} [Field K]
    {C : I → Type} [∀ i, Fintype (C i)] {J L : Type} [Fintype J] [Fintype L]
    (S T : Finset I) (c : J × L → ∀ i, C i)
    (e : ∀ i, C i ≃ MaskLeg S J i × MaskLeg T L i)
    (h : ∀ s t i, e i (c (s,t) i) = (fun _ ↦ s, fun _ ↦ t)) :
    ofRaw (I := I) (K := K) ⟨C, inferInstance, Crossing.basisTensor c⟩ =
      ofRaw (Raw.maskDiagonal K S J) * ofRaw (Raw.maskDiagonal K T L) := by
  let (i : I) : Fintype (MaskLeg S J i) := (Raw.maskDiagonal K S J).finiteLeg i
  let (i : I) : Fintype (MaskLeg T L i) := (Raw.maskDiagonal K T L).finiteLeg i
  exact basisTensor_paired_eq_mul (K := K) (A := MaskLeg S J) (B := MaskLeg T L)
    (fun a _ _ ↦ a) (fun b _ _ ↦ b) c e h

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BasisSumClass
section
/-! # Finite tagged sums of basis presentations in the tensor semiring -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

noncomputable section

variable {I : Type*} [Fintype I] [Nonempty I] {K : Type*} [CommSemiring K]

/-- The raw tensor associated with a list of basis terms, allowing repetitions. -/
abbrev basisRaw {S : Type} [Fintype S] {A : I → Type} [∀ i, Fintype (A i)]
    (term : S → ∀ i, A i) : Raw I K :=
  ⟨A, inferInstance, Crossing.basisTensor term⟩

omit [Nonempty I] in
private theorem basisRaw_reindex {S S' : Type} [Fintype S] [Fintype S']
    {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (a : S → ∀ i, A i) (b : S' → ∀ i, B i) (e : S ≃ S') (f : ∀ i, A i ≃ B i)
    (hf : ∀ s i, f i (a s i) = b (e s) i) :
    ofRaw (K := K) (basisRaw a) = ofRaw (basisRaw b) := by
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent f ?_)
  intro (x : ∀ i, A i)
  simp only [basisRaw, Crossing.basisTensor]
  apply Fintype.sum_equiv e
  intro s
  have h : (fun i => f i (x i)) = b (e s) ↔ x = a s := by
    simp only [funext_iff, ← hf, Equiv.apply_eq_iff_eq]
  simp only [h]

private theorem push_basis {S X Y : Type*} [Fintype S] [Fintype X]
    [DecidableEq X] [DecidableEq Y] (f : X → Y) (a : S → X) (y : Y) :
    pushCoeff f (fun x => ∑ s, if x = a s then (1 : K) else 0) y =
      ∑ s, if y = f (a s) then 1 else 0 := by
  unfold pushCoeff
  have hx (x : X) : (if f x = y then ∑ s, if x = a s then (1 : K) else 0 else 0) =
      ∑ s, if x = a s then (if f x = y then 1 else 0) else 0 := by
    by_cases h : f x = y <;> simp [h]
  simp_rw [hx]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp [eq_comm]

private def sumTerm {S R : Type} {A B : I → Type}
    (a : S → ∀ i, A i) (b : R → ∀ i, B i) : S ⊕ R → ∀ i, A i ⊕ B i :=
  Sum.elim (fun s i => .inl (a s i)) (fun r i => .inr (b r i))

omit [Nonempty I] in
private theorem basisRaw_sumTerm {S R : Type} [Fintype S] [Fintype R]
    {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (a : S → ∀ i, A i) (b : R → ∀ i, B i) :
    ofRaw (K := K) (basisRaw (sumTerm a b)) = ofRaw (basisRaw a) + ofRaw (basisRaw b) := by
  rw [← ofRaw_add]
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (fun i => Equiv.refl (A i ⊕ B i))
  intro (x : ∀ i, A i ⊕ B i)
  let (i : I) : DecidableEq (A i ⊕ B i) := fun _ _ => Classical.propDecidable _
  change Crossing.basisTensor (sumTerm a b) x = sumCoeff (Crossing.basisTensor a) (Crossing.basisTensor b) x
  simp only [Fintype.sum_sum_type, sumCoeff, Crossing.basisTensor]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (push_basis (K := K) (fun (y : ∀ i, A i) i => (Sum.inl (y i) : A i ⊕ B i)) a x).symm
  · exact (push_basis (K := K) (fun (y : ∀ i, B i) i => (Sum.inr (y i) : A i ⊕ B i)) b x).symm

private def sigmaOption {E : Type} (A : Option E → Type) :
    (Σ l, A l) ≃ A none ⊕ (Σ l, A (some l)) where
  toFun
    | ⟨none, a⟩ => .inl a
    | ⟨some l, a⟩ => .inr ⟨l, a⟩
  invFun
    | .inl a => ⟨none, a⟩
    | .inr ⟨l, a⟩ => ⟨some l, a⟩
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩) <;> rfl

/-- Tagging the basis terms at every site represents the sum of their tensor classes. -/
theorem ofRaw_sumBasis {E : Type} [Fintype E] {S : E → Type}
    [∀ l, Fintype (S l)] {A : E → I → Type} [∀ l i, Fintype (A l i)]
    (term : ∀ l, S l → ∀ i, A l i) :
    ofRaw (K := K) (basisRaw (Crossing.sumBasis term)) = ∑ l, ofRaw (basisRaw (term l)) := by
  revert term
  let P (E : Type) [Fintype E] := ∀ {S : E → Type} [∀ l, Fintype (S l)]
    {A : E → I → Type} [∀ l i, Fintype (A l i)] (term : ∀ l, S l → ∀ i, A l i),
    ofRaw (K := K) (basisRaw (Crossing.sumBasis term)) = ∑ l, ofRaw (basisRaw (term l))
  apply (show P E from ?_)
  apply Fintype.induction_empty_option (P := fun E _ => P E)
  · intro α β _ e ih S _ A _ term
    let : Fintype α := Fintype.ofEquiv β e.symm
    let t (l : α) := term (e l)
    calc
      _ = ofRaw (K := K) (basisRaw (Crossing.sumBasis t)) := Eq.symm <|
        basisRaw_reindex _ _ (Equiv.sigmaCongrLeft e) (fun i => Equiv.sigmaCongrLeft (β := fun l => A l i) e)
          (fun _ _ => rfl)
      _ = _ := (ih t).trans (Fintype.sum_equiv e _ _ (fun _ => rfl))
  · intro S _ A _ term
    rw [Fintype.sum_empty]
    change ofRaw _ = ofRaw (Raw.zero I K)
    apply ofRaw_eq_iff.mpr
    apply Raw.reindex_equivalent (fun i => Equiv.equivOfIsEmpty (Σ l, A l i) PEmpty)
    intro x
    exact isEmptyElim ((x (Classical.arbitrary I)).1)
  · intro α _ ih S _ A _ term
    let t (l : α) := term (some l)
    rw [Fintype.sum_option]
    calc
      _ = ofRaw (K := K) (basisRaw (sumTerm (term none) (Crossing.sumBasis t))) := by
        apply basisRaw_reindex _ _ (sigmaOption S) (fun i => sigmaOption (fun l => A l i))
        rintro ⟨_ | _, _⟩ _ <;> rfl
      _ = _ := by rw [basisRaw_sumTerm, ih t]

end

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ScalarExtensionSpectrum
section
/-! # Restricting spectral points along scalar extension

Scalar extension applies the field homomorphism to every coefficient and every
local restricting matrix. It therefore induces an order-preserving semiring
homomorphism on tensor classes. A normalized spectral point over an extension
field restricts to a normalized spectral point on the ground tensors, with
simultaneous agreement on all their evaluations.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical NNReal

namespace SiteTensor

universe v
variable {I K L : Type*} [Fintype I] [CommSemiring K] [CommSemiring L]

/-- Apply a scalar homomorphism at every coefficient in the given format. -/
def Raw.mapScalars (h : K →+* L) (X : Raw.{v} I K) : Raw.{v} I L :=
  ⟨X.Leg, X.finiteLeg, fun a => h (X.coeff a)⟩

/-- The original local restrictions supply local restrictions after applying
the homomorphism to each matrix entry. -/
theorem Raw.mapScalars_restricts (h : K →+* L) {X Y : Raw.{v} I K} (hXY : X.Restricts Y) :
    (X.mapScalars h).Restricts (Y.mapScalars h) := by
  obtain ⟨A, hA⟩ := hXY
  refine ⟨fun i x y => h (A i x y), fun x => ?_⟩
  have t := congrArg h (hA x)
  simp only [map_sum, map_mul, map_prod] at t
  exact t

theorem map_sumCoeff {A B : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (h : K →+* L) (X : (∀ i, A i) → K) (Y : (∀ i, B i) → K) (a : ∀ i, A i ⊕ B i) :
    h (sumCoeff X Y a) = sumCoeff (fun b => h (X b)) (fun b => h (Y b)) a := by
  simp [sumCoeff, pushCoeff, apply_ite h]

variable [Nonempty I]

/-- Scalar extension on the tensor semiring. -/
noncomputable def mapScalars (h : K →+* L) : TensorClass.{v} I K →+* TensorClass.{v} I L where
  toFun := Quotient.map (Raw.mapScalars h) fun _ _ hXY =>
    ⟨Raw.mapScalars_restricts h hXY.1, Raw.mapScalars_restricts h hXY.2⟩
  map_zero' := Quotient.sound <| Raw.reindex_equivalent (fun _ => Equiv.refl _) (fun _ => h.map_zero)
  map_one' := Quotient.sound <| Raw.reindex_equivalent (fun _ => Equiv.refl _) (fun _ => h.map_one)
  map_mul' x y := Quotient.inductionOn₂ x y fun X Y => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.refl _) fun a =>
      map_mul h (X.coeff (fun i => (a i).1)) (Y.coeff (fun i => (a i).2))
  map_add' x y := Quotient.inductionOn₂ x y fun X Y => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.refl _) fun a => map_sumCoeff h X.coeff Y.coeff a

@[simp] theorem mapScalars_ofRaw (h : K →+* L) (X : Raw.{v} I K) :
    mapScalars h (ofRaw X) = ofRaw (X.mapScalars h) := rfl

/-- Scalar extension preserves the local restriction order. -/
theorem mapScalars_mono (h : K →+* L) :
    Monotone (mapScalars (I := I) h : TensorClass.{v} I K → TensorClass.{v} I L) := by
  intro x y
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Raw.mapScalars_restricts h

/-- A point over the extension evaluates every extended ground tensor at the
value of its pullback point. -/
noncomputable def pullbackSpectrum (h : K →+* L)
    (f : normalizedSpectrum (fun x y : TensorClass.{v} I L => x ≤ y)) :
    normalizedSpectrum (fun x y : TensorClass.{v} I K => x ≤ y) := by
  let g := (normalizedSpectrum.toRingHom f).comp (mapScalars h)
  refine ⟨g, g.map_zero, g.map_one, g.map_add, g.map_mul, ?_⟩
  exact fun x y hxy => f.2.2.2.2.2 _ _ (mapScalars_mono h hxy)

@[simp] theorem pullbackSpectrum_apply (h : K →+* L)
    (f : normalizedSpectrum (fun x y : TensorClass.{v} I L => x ≤ y)) (X : TensorClass.{v} I K) :
    (pullbackSpectrum h f).val X = f.val (mapScalars h X) := rfl

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.MatrixMinors
section
/-! # Identity minors of the matrix multiplication tensor

Fixing the wire opposite a site selects a square submatrix of its flattening
with one row for every local index. The matching-wire rule makes this
submatrix the identity, independently of the scalar characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation.Tensor

variable {K A B C : Type*} [CommSemiring K] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Fix the third wire and read off both indices of the first site. -/
theorem matrixMinor₁ (k : C) :
    Matrix.of (fun x x' : A × B =>
      matrixCoefficients (K := K) A B C x (x'.2, k) (k, x'.1)) = 1 := by
  ext x x'
  simp only [Matrix.of_apply, matrixCoefficients, Matrix.one_apply, Prod.ext_iff]
  by_cases ha : x.1 = x'.1 <;> by_cases hb : x.2 = x'.2 <;> simp_all [eq_comm]

/-- Fix the first wire and read off both indices of the second site. -/
theorem matrixMinor₂ (i : A) :
    Matrix.of (fun y y' : B × C =>
      matrixCoefficients (K := K) A B C (i, y'.1) y (y'.2, i)) = 1 := by
  ext y y'
  simp only [Matrix.of_apply, matrixCoefficients, Matrix.one_apply, Prod.ext_iff]
  by_cases hb : y.1 = y'.1 <;> by_cases hc : y.2 = y'.2 <;> simp_all [eq_comm]

/-- Fix the second wire and read off both indices of the third site. -/
theorem matrixMinor₃ (j : B) :
    Matrix.of (fun z z' : C × A =>
      matrixCoefficients (K := K) A B C (z'.2, j) (j, z'.1) z) = 1 := by
  ext z z'
  simp only [Matrix.of_apply, matrixCoefficients, Matrix.one_apply, Prod.ext_iff]
  by_cases hc : z.1 = z'.1 <;> by_cases ha : z.2 = z'.2 <;> simp_all [eq_comm]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ConcreteSpectrum
section
/-! # The compact spectrum of actual finite-party tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- The full diagonal indexed by the coefficient positions bounds the tensor class. -/
theorem exists_le_natCast (X : TensorClass.{v} I K) : ∃ n : ℕ, X ≤ n := by
  classical
  induction X using Quotient.inductionOn with
  | _ T =>
    refine ⟨Fintype.card (∀ i, T.Leg i), ?_⟩
    change ofRaw T ≤ (Fintype.card (∀ i, T.Leg i) : TensorClass.{v} I K)
    simpa only [ofRaw_diagonal_eq_natCast, Fintype.card_ulift, Fintype.card_fin] using
        (ofRaw_le_iff.mpr (T.restricts_diagonal I))

/-- The compactness assertion of the spectral comparison proposition with
the genuine tensor semiring and local restriction order. -/
theorem isCompact_spectrum :
    IsCompact (normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·)) :=
  isCompact_normalizedSpectrum _ exists_le_natCast

theorem ofRaw_one_le_of_nonzero (X : Raw.{v} I K) (h : X.coeff ≠ 0) :
    1 ≤ ofRaw X :=
  X.one_restricts_of_nonzero h

/-- Every normalized spectral point evaluates a nonzero tensor positively. -/
theorem spectral_value_pos
    (φ : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·))
    {X : TensorClass.{v} I K} (h : X ≠ 0) : 0 < φ.val X := by
  have hu := φ.property.2.2.2.2 1 X (one_le_of_ne_zero h)
  rw [φ.property.2.1] at hu
  exact zero_lt_one.trans_le hu

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.ComparisonBound
section
/-! # Bounding one tensor by copies of a nonzero tensor

A finite upper bound for tensor rank and a restriction to the unit from any
nonzero tensor give Strassen's boundedness condition for the restriction order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I]

instance [CommSemiring K] : IsOrderedAddMonoid (TensorClass.{v} I K) where
  add_le_add_left _ _ h _ := add_mono h le_rfl

instance [CommSemiring K] : IsOrderedMonoid (TensorClass.{v} I K) where
  mul_le_mul_left _ _ h _ := mul_mono h le_rfl

variable [Field K]

/-- Every tensor is a restriction of finitely many copies of any nonzero tensor. -/
theorem exists_le_nsmul_of_ne_zero (X Y : TensorClass.{v} I K) (hY : Y ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ X ≤ n • Y := by
  obtain ⟨r, hr⟩ := exists_le_natCast X
  have h : (r : TensorClass.{v} I K) ≤ r • Y := by
    simpa only [nsmul_one] using nsmul_le_nsmul_right (one_le_of_ne_zero hY) r
  refine ⟨r + 1, Nat.succ_pos _, (hr.trans h).trans ?_⟩
  simpa only [succ_nsmul, add_zero] using add_mono (le_refl (r • Y)) (zero_le_tensor Y)

/-- In multiplicative notation, the upper bound is a natural diagonal times the source. -/
theorem exists_le_natCast_mul_of_ne_zero (X Y : TensorClass.{v} I K) (hY : Y ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ X ≤ (n : TensorClass.{v} I K) * Y := by
  simpa only [nsmul_eq_mul] using exists_le_nsmul_of_ne_zero X Y hY

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.Padding
section
/-! # A uniform dyadic format for finite-site tensors

Padding each local basis by zeros allows every moving mark to have the same
power-of-two dimension. The projection back to the original coordinates is
a local restriction even when some local basis, or the site set, is empty.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

variable {I : Type*} [Fintype I] {K : Type*} [CommSemiring K]

/-- Mutual restriction preserves nonvanishing, including for empty site sets. -/
theorem Equivalent.coeff_ne_zero_iff {T U : Raw I K} (h : T.Equivalent U) :
    T.coeff ≠ 0 ↔ U.coeff ≠ 0 := by
  apply not_congr
  rw [← ofRaw_eq_zero_iff T, ← ofRaw_eq_zero_iff U, ofRaw_eq_iff.mpr h]

/-- Embed every local basis into a common dyadic index set and pad by zeros.
The exponent is positive, even for a tensor with no sites. -/
theorem exists_dyadic_padding (T : Raw.{0} I K) :
    ∃ k : ℕ, 0 < k ∧ ∃ U : Raw.{0} I K,
      (∀ i, Fintype.card (U.Leg i) = 2 ^ k) ∧ T.Equivalent U := by
  classical
  let d := Finset.univ.sup (fun i => Fintype.card (T.Leg i))
  let k := d + 1
  have hd (i : I) : Fintype.card (T.Leg i) ≤ d :=
    Finset.le_sup (f := fun i => Fintype.card (T.Leg i)) (Finset.mem_univ i)
  let e (i : I) : T.Leg i ↪ Fin (2 ^ k) :=
    (Fintype.equivFin (T.Leg i)).toEmbedding.trans
      (Fin.castLEEmb ((hd i).trans ((Nat.le_succ d).trans k.lt_two_pow_self.le)))
  let U : Raw.{0} I K := ⟨fun _ => Fin (2 ^ k), fun _ => inferInstance,
    pushCoeff (fun x i => e i (x i)) T.coeff⟩
  exact ⟨k, Nat.succ_pos _, U, fun _ => Fintype.card_fin _, equivalent_pushCoeff e T.coeff⟩

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentNamedRead
section
/-! # Reading a boundary coordinate by its original stub name -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch.TrivalentTree

variable {K V : Type*} {d : V → ℕ} {q : ℕ}

/-- Boundary readings in path order coincide with readings in the retained
label order, including zero-size alphabets whenever the assignment exists. -/
theorem map_leafRead (t : TrivalentTree K d q) (x : ∀ v, Fin (d v)) :
    t.leafPaths.map (t.leafRead x) = t.labels.map (fun v => (x v).val) := by
  induction t with
  | port => rfl
  | branch B l r hl hr =>
    simp only [leafPaths, labels, List.map_append, List.map_map, Function.comp_def, leafRead, hl, hr]

/-- The original assigned value is read by its triple-table tree leaf address. -/
theorem leafRead_eq_named (t : TrivalentTree K d q) (x : ∀ v, Fin (d v)) (p : t.Leaf) :
    t.leafRead x p.val = (x (t.leafName p)).val := by
  classical
  let i := ((t.leafPaths_nodup).getEquiv t.leafPaths).symm p
  have hget : t.leafPaths.get i = p.val := congrArg Subtype.val
    (((t.leafPaths_nodup).getEquiv t.leafPaths).apply_symm_apply p)
  have hl : i.val < t.labels.length := t.leafPaths_length ▸ i.isLt
  have he := congrArg (fun l : List ℕ => l[i.val]?) (t.map_leafRead x)
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem hl] at he
  exact hget ▸ Option.some.inj he

end PlanarPatch.TrivalentTree

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.RawLogPrice
section
/-!
# Scaled logarithmic prices on finite-site tensor classes

A nonzero field tensor restricts to the scalar unit, so every normalized point takes
values in `{0} ∪ [1,∞)`. Lean's convention `log 0 = 0` therefore extends a log
price monotonically to the zero tensor.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → _))

/-- The price of a raw tensor at a normalized spectral point and a common scale. -/
def rawLogPrice (c : ℝ) (X : Raw.{v} I K) : ℝ :=
  c * Real.logb 2 (φ.val (ofRaw X) : ℝ)

/-- The positivity needed when taking the logarithm of a nonzero tensor. -/
theorem one_le_raw_spectralValue (X : Raw.{v} I K) (h : X.coeff ≠ 0) :
    1 ≤ φ.val (ofRaw X) :=
  one_le_spectral_value φ (X.one_restricts_of_nonzero h)

/-- The zero tensor has price zero. -/
theorem rawLogPrice_zero (c : ℝ) (X : Raw.{v} I K) (h : X.coeff = 0) :
    rawLogPrice φ c X = 0 := by
  simp [rawLogPrice, (ofRaw_eq_zero_iff X).mpr h, φ.property.1]

/-- At a nonnegative scale every tensor has nonnegative price. -/
theorem rawLogPrice_nonneg {c : ℝ} (hc : 0 ≤ c) (X : Raw.{v} I K) :
    0 ≤ rawLogPrice φ c X := by
  by_cases h : X.coeff = 0
  · rw [rawLogPrice_zero φ c X h]
  · apply mul_nonneg hc (Real.logb_nonneg (by norm_num) _)
    exact_mod_cast one_le_raw_spectralValue φ X h

/-- Scaled log price respects the actual local-matrix restriction preorder,
including when a restriction annihilates the input. -/
theorem rawLogPrice_mono {c : ℝ} (hc : 0 ≤ c) {X Y : Raw.{v} I K}
    (h : X.Restricts Y) : rawLogPrice φ c X ≤ rawLogPrice φ c Y := by
  by_cases hX : X.coeff = 0
  · rw [rawLogPrice_zero φ c X hX]
    exact rawLogPrice_nonneg φ hc _
  · apply mul_le_mul_of_nonneg_left _ hc
    apply Real.logb_le_logb_of_le (by norm_num)
    · exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ X hX)
    · exact_mod_cast φ.property.2.2.2.2 (ofRaw X) (ofRaw Y) h

/-- Multiplicativity of a normalized point gives additivity of price on nonzero
tensor factors. -/
theorem rawLogPrice_mul (c : ℝ) (X Y : Raw.{v} I K)
    (hX : X.coeff ≠ 0) (hY : Y.coeff ≠ 0) :
    rawLogPrice φ c (X.mul Y) = rawLogPrice φ c X + rawLogPrice φ c Y := by
  have pos (T : Raw.{v} I K) (h : T.coeff ≠ 0) : (φ.val (ofRaw T) : ℝ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (one_le_raw_spectralValue φ T h)).ne'
  simp only [rawLogPrice, ofRaw_mul, φ.property.2.2.2.1, NNReal.coe_mul,
    Real.logb_mul (pos X hX) (pos Y hY), mul_add]

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.TensorGroupRaw
section
/-! # Grouping local indices along a placement

A matrix acting at an occupied site is the tensor product of the matrices
on its preimages. This makes grouping monotone for arbitrary placements.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped Classical

/-- Regrouping a coordinate tuple over the fibers of a placement is a bijection. -/
def groupIndexEquiv {I J : Type*} (σ : I → J) (A : I → Type*) :
    (∀ i, A i) ≃ (∀ j, (t : {i // σ i = j}) → A t.1) :=
  Equiv.piCongrFiberwise (fun _ => Equiv.refl _)

@[simp] theorem groupIndexEquiv_apply {I J : Type*} (σ : I → J) (A : I → Type*)
    (a : ∀ i, A i) (j : J) (t : {i // σ i = j}) : groupIndexEquiv σ A a j t = a t.1 := rfl

@[simp] theorem groupIndexEquiv_symm_apply {I J : Type*} (σ : I → J) (A : I → Type*)
    (a : ∀ j, (t : {i // σ i = j}) → A t.1) (i : I) :
    (groupIndexEquiv σ A).symm a i = a (σ i) ⟨i, rfl⟩ := rfl

namespace Raw

variable {I J K : Type*} [Fintype I] [Fintype J] [CommSemiring K]

/-- Grouped matrices are Kronecker products inside each fiber of the placement. -/
theorem group_restricts (σ : I → J) {X Y : Raw I K} (h : X.Restricts Y) :
    (X.group σ).Restricts (Y.group σ) := by
  classical
  obtain ⟨M, hM⟩ := h
  refine ⟨fun j b a => ∏ i : {i // σ i = j}, M i.1 (b i) (a i), fun x => ?_⟩
  change X.coeff ((groupIndexEquiv σ X.Leg).symm x) = _
  rw [hM]
  refine Fintype.sum_equiv (groupIndexEquiv σ Y.Leg) _ _ fun a => ?_
  apply congrArg (Y.coeff a * ·)
  let w (p : Σ j, {i // σ i = j}) := M p.2.1 (x p.1 p.2) (a p.2.1)
  calc
    _ = ∏ p, w p := Fintype.prod_equiv (Equiv.sigmaFiberEquiv σ).symm _ _ (fun i => rfl)
    _ = _ := Fintype.prod_sigma w

/-- Grouping commutes with the tensor product by collecting first and second coordinates. -/
theorem group_mul_equivalent (σ : I → J) (X Y : Raw I K) :
    ((X.mul Y).group σ).Equivalent ((X.group σ).mul (Y.group σ)) := by
  apply reindex_equivalent (fun j =>
    Equiv.arrowProdEquivProdArrow {i // σ i = j} (fun i => X.Leg i.1) (fun i => Y.Leg i.1))
  intro x
  rfl

/-- A grouped product of singleton bases still represents the scalar unit. -/
theorem group_one_equivalent (σ : I → J) :
    ((one I K).group σ).Equivalent (one J K) := by
  let (j : J) : Unique (((one I K).group σ).Leg j) := inferInstanceAs (Unique (∀ _ : {i // σ i = j}, PUnit))
  apply reindex_equivalent (fun _ => Equiv.equivPUnit _)
  intro x
  rfl

/-- A nonempty fiber contains an empty factor when every original leg is empty. -/
theorem group_zero_equivalent (σ : I → J) (hs : Function.Surjective σ) :
    ((zero I K).group σ).Equivalent (zero J K) := by
  classical
  have (j : J) : IsEmpty (((zero I K).group σ).Leg j) := by
    obtain ⟨i, hi⟩ := hs j
    exact ⟨fun x => (x ⟨i, hi⟩).elim⟩
  apply reindex_equivalent (fun _ => Equiv.equivPEmpty _)
  intro x
  rfl

end Raw
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.WireSymmetry
section
/-! # Relabeling the ends of a placed wire -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

open scoped Classical
universe u

/-- Permuting the indices of a common-label tensor does not change its
mutual-restriction class at the occupied sites. -/
theorem grouped_diagonal_reindex {A B : Type u} {J : Type*} [Fintype A] [Fintype B] [Fintype J]
    (K D : Type*) [CommSemiring K] [Fintype D] (e : A ≃ B) (σ : B → J) :
    ((diagonal B K D).group σ).Equivalent ((diagonal A K D).group (σ ∘ e)) := by
  let fiber (j : J) : {i : A // σ (e i) = j} ≃ {i : B // σ i = j} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  apply reindex_equivalent (fun j => Equiv.arrowCongr (fiber j).symm (Equiv.refl D))
  intro x
  apply Finset.sum_congr rfl
  intro d _
  change (if (fun i => x (σ i) ⟨i, rfl⟩) = (fun _ => d) then (1 : K) else 0) =
    (if (fun i => x (σ (e i)) ⟨e i, rfl⟩) = (fun _ => d) then 1 else 0)
  let labels (i : B) : D := x (σ i) ⟨i, rfl⟩
  have heq : (labels = fun _ => d) ↔ ((labels ∘ e) = fun _ => d) := by
    constructor
    · intro h
      exact funext fun i => congrFun h (e i)
    · intro h
      exact funext fun i => by simpa [Function.comp] using congrFun h (e.symm i)
  exact if_congr heq rfl rfl

/-- Interchanging the ends of a placed wire gives a mutual restriction,
including when the two endpoints coincide. -/
theorem grouped_wire_symm {J : Type*} [Fintype J] (K D : Type*) [CommSemiring K]
    [Fintype D] (s t : J) :
    ((diagonal (Fin 2) K D).group ![s, t]).Equivalent
      ((diagonal (Fin 2) K D).group ![t, s]) := by
  have h : ![s, t] ∘ Fin.revPerm = ![t, s] := by
    funext i
    fin_cases i <;> rfl
  rw [← h]
  exact grouped_diagonal_reindex K D (Fin.revPerm (n := 2)) ![s, t]

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.Fused.B0090
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.FormalCircuit
section
/-! # Formal polynomial semantics for division-free arithmetic circuits

Registers in the repository's straight-line programs can be interpreted in the
polynomial ring on the inputs. This distinguishes formal identities over a finite
field from equality of polynomial functions on its rational points.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
open scoped BigOperators
noncomputable section

variable {F I R : Type*} [CommRing F]

/-- The polynomial produced at one gate from the polynomials in its registers. -/
def gatePolynomial (g : Gate F I R) (v : R → MvPolynomial I F) : MvPolynomial I F :=
  g.casesOn (fun c => C c) (fun i => X i)
    (fun i j => v i + v j) (fun i j => v i - v j) (fun i j => v i * v j)

/-- Formal polynomial in each register of a straight-line program. -/
def registerPolynomial : {r : ℕ} → Program F I r → Fin r → MvPolynomial I F
  | _, .nil => Fin.elim0
  | _, .step p g => Fin.cases (gatePolynomial g (registerPolynomial p)) (registerPolynomial p)

@[simp] theorem registerPolynomial_zero {r : ℕ} (p : Program F I r) (g : Gate F I (Fin r)) :
    registerPolynomial (p.step g) 0 = gatePolynomial g (registerPolynomial p) := rfl

@[simp] theorem registerPolynomial_succ {r : ℕ} (p : Program F I r) (g : Gate F I (Fin r))
    (i : Fin r) : registerPolynomial (p.step g) i.succ = registerPolynomial p i := rfl

/-- Formal correctness in the paper, including over a finite ground field. -/
def FormalCorrect {a b c : ℕ} (P : MatrixAlgorithm F a b c) : Prop :=
  ∀ i k, registerPolynomial P.program (P.output i k) =
    ∑ j : Fin b, X (Sum.inl (i, j)) * X (Sum.inr (j, k))

private theorem gatePolynomial_mapRegister {S : Type*} (f : R → S)
    (v : S → MvPolynomial I F) (g : Gate F I R) :
    gatePolynomial (g.mapRegister f) v = gatePolynomial g (v ∘ f) := by
  cases g <;> rfl

theorem registerPolynomial_append_new {r s : ℕ} (p : Program F I r)
    (q : Program F I s) (i : Fin s) :
    registerPolynomial (p.append q) (Program.newIndex r s i) = registerPolynomial q i := by
  induction q with
  | nil => exact i.elim0
  | @step s q g ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Program.append, Program.newIndex_zero, registerPolynomial_zero,
        gatePolynomial_mapRegister]
      congr 1
      exact funext ih
    · simpa only [Program.append, Program.newIndex_succ, registerPolynomial_succ] using ih j

theorem registerPolynomial_append_old {r s : ℕ} (p : Program F I r)
    (q : Program F I s) (i : Fin r) :
    registerPolynomial (p.append q) (Program.oldIndex r s i) = registerPolynomial p i := by
  induction q with
  | nil => simp [Program.append]
  | @step s q g ih =>
    simpa only [Program.append, Program.oldIndex_succ, registerPolynomial_succ] using ih

end

noncomputable section

variable {F I : Type*} [Field F]

-- Keep the matcher name exported by earlier builds of this module.
set_option linter.auxLemma false in
abbrev expressionPolynomial.match_1 := @Expression.cost.match_1

theorem registerPolynomial_compile (e : Expression F I) :
    registerPolynomial e.compile.program e.compile.output = expressionPolynomial e := by
  induction e <;> simp_all [Expression.compile, expressionPolynomial, gatePolynomial,
    registerPolynomial_append_old, registerPolynomial_append_new]

private theorem registerPolynomial_compileFinFamily (n : ℕ) (f : Fin n → Expression F I)
    (i : Fin n) :
    registerPolynomial (Expression.compileFinFamily n f).program
      ((Expression.compileFinFamily n f).output i) = expressionPolynomial (f i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Expression.compileFinFamily, registerPolynomial_append_old, registerPolynomial_compile]
    · simp [Expression.compileFinFamily, registerPolynomial_append_new, ih]

theorem registerPolynomial_compileFamily {O : Type*} [Fintype O]
    (f : O → Expression F I) (i : O) :
    registerPolynomial (Expression.compileFamily f).program ((Expression.compileFamily f).output i)
      = expressionPolynomial (f i) := by
  simp [Expression.compileFamily, registerPolynomial_compileFinFamily]

theorem expressionPolynomial_sumFin {n : ℕ} (f : Fin n → Expression F I) :
    expressionPolynomial (Expression.sumFin f) = ∑ i, expressionPolynomial (f i) := by
  induction n with
  | zero => simp [Expression.sumFin, expressionPolynomial]
  | succ n ih => simp [Expression.sumFin, expressionPolynomial, ih, Fin.sum_univ_succ]

/-- The usual entrywise algorithm computes the formal matrix product over every field. -/
theorem formalCorrect_naiveAlgorithm (F : Type*) [Field F] (a b c : ℕ) :
    FormalCorrect (naiveAlgorithm (F := F) a b c) := by
  intro i k
  simp [naiveAlgorithm, registerPolynomial_compileFamily, naiveEntry, expressionPolynomial_sumFin,
    expressionPolynomial]

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FormalLinearExpr
section
/-! # Formal polynomials computed by families of linear expressions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial
open scoped BigOperators

noncomputable section

variable {F I O : Type*} [Field F]

private theorem expressionPolynomial_linear_sumFin (n : ℕ) (f : Fin n → Expression F I) :
    expressionPolynomial (LinearExpression.sumFin n f) = ∑ i, expressionPolynomial (f i) := by
  induction n with
  | zero => simp [LinearExpression.sumFin, expressionPolynomial]
  | succ n ih => simp [LinearExpression.sumFin, expressionPolynomial, ih, Fin.sum_univ_succ]

/-- A linear expression compiles to its coefficient-weighted sum of input variables. -/
theorem expressionPolynomial_linear {Term : Type*} [Fintype Term]
    (a : Term → F) (wire : Term → I) :
    expressionPolynomial (LinearExpression.linear a wire) = ∑ i, C (a i) * X (wire i) := by
  rw [LinearExpression.linear, expressionPolynomial_linear_sumFin]
  exact (Fintype.equivFin Term).symm.sum_comp (fun i => C (a i) * X (wire i))

/-- The output polynomial of a compiled family is the polynomial of the selected expression. -/
theorem registerPolynomial_expressions [Fintype O] (e : O → Expression F I) (o : O) :
    registerPolynomial (Family.expressions e).program ((Family.expressions e).output o) =
      expressionPolynomial (e o) :=
  registerPolynomial_compileFamily e o

/-- Each output may sum over its own finite set of input terms. -/
theorem registerPolynomial_expressions_linear [Fintype O] {Term : O → Type*}
    [∀ o, Fintype (Term o)] (a : (o : O) → Term o → F) (wire : (o : O) → Term o → I) (o : O) :
    let p := Family.expressions (fun j => LinearExpression.linear (a j) (wire j))
    registerPolynomial p.program (p.output o) = ∑ i, C (a o i) * X (wire o i) :=
  (registerPolynomial_expressions _ o).trans (expressionPolynomial_linear _ _)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FormalSubstitute
section
/-! # Formal polynomial semantics of program substitution -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial

variable {F I J : Type*} [Field F]

private theorem registerPolynomial_substitute_all {r s : ℕ} (p : Program F I r)
    (q : Program F J s) (inputs : J → Fin r) :
    (∀ i, registerPolynomial (p.substitute q inputs).program
      ((p.substitute q inputs).oldOutput i) = registerPolynomial p i) ∧
    (∀ i, registerPolynomial (p.substitute q inputs).program
      ((p.substitute q inputs).output i) =
      bind₁ (fun j => registerPolynomial p (inputs j)) (registerPolynomial q i)) := by
  induction q with
  | nil => exact ⟨fun _ => rfl, fun i => i.elim0⟩
  | step q g ih =>
    obtain ⟨hold, hnew⟩ := ih
    constructor
    · intro i
      cases g <;> exact hold i
    · intro i
      cases g <;> refine Fin.cases ?_ (fun j => hnew j) i <;> simp [gatePolynomial]
      case constant => rfl
      case input j => exact hold (inputs j)
      case add j k => exact congrArg₂ (· + ·) (hnew j) (hnew k)
      case sub j k => exact congrArg₂ (· - ·) (hnew j) (hnew k)
      case mul j k => exact congrArg₂ (· * ·) (hnew j) (hnew k)

/-- Substitution into a program acts on its register polynomials by polynomial substitution. -/
theorem registerPolynomial_substitute {r s : ℕ} (p : Program F I r)
    (q : Program F J s) (inputs : J → Fin r) (j : Fin s) :
    registerPolynomial (p.substitute q inputs).program ((p.substitute q inputs).output j) =
      bind₁ (fun i => registerPolynomial p (inputs i)) (registerPolynomial q j) :=
  (registerPolynomial_substitute_all p q inputs).2 j

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FormalPadding
section
/-! # Zero padding preserves formal matrix identities -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
noncomputable section

variable {F I J : Type*} [Field F]

/-- Replacing each circuit input by a variable or a scalar realizes the
corresponding substitution on its formal output polynomial. -/
theorem registerPolynomial_mapSource (f : I → J ⊕ F) {r : ℕ}
    (p : Program F I r) (i : Fin r) :
    registerPolynomial (p.mapSource f) i =
      aeval (fun j => Sum.elim X C (f j) : I → MvPolynomial J F) (registerPolynomial p i) := by
  induction p with
  | nil => exact i.elim0
  | step p g ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    cases g with
    | input j =>
      cases h : f j <;> simp [Program.mapSource, Gate.mapSource, gatePolynomial, h]
    | constant z => simp [Program.mapSource, Gate.mapSource, gatePolynomial]
    | add a b => simp [Program.mapSource, Gate.mapSource, gatePolynomial, ih]
    | sub a b => simp [Program.mapSource, Gate.mapSource, gatePolynomial, ih]
    | mul a b => simp [Program.mapSource, Gate.mapSource, gatePolynomial, ih]

theorem FormalCorrect.pad {a b c A B C : ℕ} {P : MatrixAlgorithm F A B C}
    (hP : FormalCorrect P) (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) :
    FormalCorrect (P.pad ha hb hc) := by
  intro i k
  change registerPolynomial (P.program.mapSource _) (P.output (i.castLE ha) (k.castLE hc)) = _
  rw [registerPolynomial_mapSource, hP, map_sum]
  simp only [map_mul, aeval_X]
  symm
  refine Fintype.sum_of_injective (Fin.castLE hb) (fun a b hab => Fin.ext (congrArg (fun v : Fin B => v.val) hab))
    _ _ ?_ ?_
  · intro j hj
    have hlarge : ¬ j.val < b := fun hsmall => hj ⟨⟨j.val, hsmall⟩, Fin.ext rfl⟩
    simp [padSource, hlarge, i.isLt]
  · intro j
    simp [padSource, i.isLt, j.isLt, k.isLt]

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchFormula
section
/-! # Formula sizes for contractions in a tree patch

The weight of a division-free expression is its number of arithmetic gates plus one.
Weights add under binary gates. This gives one bound for all the contractions
that eliminate scalar branches and absorb matrices at adjacent vertices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PlanarPatch

open Arithmetic MvPolynomial

variable {F I : Type*} [Field F]

/-- The polynomial is represented formally by a formula of the indicated weight. -/
def HasFormula (n : ℕ) (p : MvPolynomial I F) : Prop :=
  ∃ e : Expression F I, expressionPolynomial e = p ∧ e.cost + 1 ≤ n

namespace HasFormula

theorem mono {a b : ℕ} {p : MvPolynomial I F} (hp : HasFormula a p) (h : a ≤ b) :
    HasFormula b p := by
  obtain ⟨e, he, hc⟩ := hp
  exact ⟨e, he, hc.trans h⟩

theorem const (c : F) : HasFormula 1 (C c : MvPolynomial I F) :=
  ⟨.constant c, rfl, le_rfl⟩

theorem input (i : I) : HasFormula 1 (X i : MvPolynomial I F) :=
  ⟨.input i, rfl, le_rfl⟩

theorem add {a b : ℕ} {p r : MvPolynomial I F} (hp : HasFormula a p) (hr : HasFormula b r) :
    HasFormula (a + b) (p + r) := by
  obtain ⟨e, rfl, hc⟩ := hp
  obtain ⟨f, rfl, hd⟩ := hr
  exact ⟨.add e f, rfl, by simp only [Expression.cost]; omega⟩

theorem mul {a b : ℕ} {p r : MvPolynomial I F} (hp : HasFormula a p) (hr : HasFormula b r) :
    HasFormula (a + b) (p * r) := by
  obtain ⟨e, rfl, hc⟩ := hp
  obtain ⟨f, rfl, hd⟩ := hr
  exact ⟨.mul e f, rfl, by simp only [Expression.cost]; omega⟩

theorem finSum {n W : ℕ} {p : Fin n → MvPolynomial I F} (hW : 1 ≤ W)
    (hp : ∀ a, HasFormula W (p a)) : HasFormula ((n + 1) * W) (∑ a, p a) := by
  induction n with
  | zero =>
    simpa using (const (I := I) (0 : F)).mono hW
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact ((hp 0).add (ih (fun a ↦ hp a.succ))).mono (by rw [Nat.succ_mul (n + 1) W, Nat.add_comm])

end HasFormula

variable {C D q i j k l p : ℕ}

private theorem oneSum {n : ℕ} {f : Fin n → MvPolynomial I F} (hC : 1 ≤ C) (hn : n ≤ D)
    (hf : ∀ a, HasFormula (4 * C) (f a)) :
    HasFormula (4 * (D + 1)^2 * C) (∑ a, f a) := by
  apply (HasFormula.finSum (by omega) hf).mono
  calc
    (n + 1) * (4 * C) ≤ (D + 1) * (4 * C) := by gcongr
    _ ≤ (D + 1) * (4 * C) * (D + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ = _ := by ring

private theorem twoSum {n m : ℕ} {f : Fin n → Fin m → MvPolynomial I F}
    (hC : 1 ≤ C) (hn : n ≤ D) (hm : m ≤ D) (hf : ∀ a b, HasFormula (4 * C) (f a b)) :
    HasFormula (4 * (D + 1)^2 * C) (∑ a, ∑ b, f a b) := by
  have hp : 0 < (m + 1) * (4 * C) := Nat.mul_pos (by omega) (by omega)
  apply (HasFormula.finSum hp fun a ↦ HasFormula.finSum (by omega) (hf a)).mono
  calc
    (n + 1) * ((m + 1) * (4 * C)) ≤ (D + 1) * ((D + 1) * (4 * C)) := by gcongr
    _ = _ := by ring

theorem hasFormula_linId (q : ℕ) (o a : Fin q) :
    HasFormula 1 (linId (K := MvPolynomial I F) q o a) := by
  by_cases h : a = o
  · simpa [linId, h] using (HasFormula.const (I := I) (1 : F))
  · simpa [linId, h] using (HasFormula.const (I := I) (0 : F))

theorem hasFormula_linEval {M : LinTable (MvPolynomial I F) q i} {v : Fin i → MvPolynomial I F}
    (hC : 1 ≤ C) (hi : i ≤ D) (hM : ∀ o a, HasFormula C (M o a))
    (hv : ∀ a, HasFormula C (v a)) (o : Fin q) :
    HasFormula (4 * (D + 1)^2 * C) (linEval M v o) :=
  oneSum hC hi fun a ↦ ((hM o a).mul (hv a)).mono (by omega)

theorem hasFormula_linComp {M : LinTable (MvPolynomial I F) q i}
    {N : LinTable (MvPolynomial I F) i j} (hC : 1 ≤ C) (hi : i ≤ D)
    (hM : ∀ o a, HasFormula C (M o a)) (hN : ∀ a b, HasFormula C (N a b))
    (o : Fin q) (b : Fin j) : HasFormula (4 * (D + 1)^2 * C) (linComp M N o b) :=
  oneSum hC hi fun a ↦ ((hM o a).mul (hN a b)).mono (by omega)

theorem hasFormula_triLeftScalar {B : TriTable (MvPolynomial I F) q i j}
    {v : Fin i → MvPolynomial I F} (hC : 1 ≤ C) (hi : i ≤ D)
    (hB : ∀ o a b, HasFormula C (B o a b)) (hv : ∀ a, HasFormula C (v a)) (o : Fin q)
    (b : Fin j) : HasFormula (4 * (D + 1)^2 * C) (triLeftScalar B v o b) :=
  oneSum hC hi fun a ↦ ((hB o a b).mul (hv a)).mono (by omega)

theorem hasFormula_triRightScalar {B : TriTable (MvPolynomial I F) q i j}
    {w : Fin j → MvPolynomial I F} (hC : 1 ≤ C) (hj : j ≤ D)
    (hB : ∀ o a b, HasFormula C (B o a b)) (hw : ∀ b, HasFormula C (w b)) (o : Fin q)
    (a : Fin i) : HasFormula (4 * (D + 1)^2 * C) (triRightScalar B w o a) :=
  oneSum hC hj fun b ↦ ((hB o a b).mul (hw b)).mono (by omega)

theorem hasFormula_triEval {B : TriTable (MvPolynomial I F) q i j}
    {v : Fin i → MvPolynomial I F} {w : Fin j → MvPolynomial I F}
    (hC : 1 ≤ C) (hi : i ≤ D) (hj : j ≤ D)
    (hB : ∀ o a b, HasFormula C (B o a b)) (hv : ∀ a, HasFormula C (v a))
    (hw : ∀ b, HasFormula C (w b)) (o : Fin q) :
    HasFormula (4 * (D + 1)^2 * C) (triEval B v w o) :=
  twoSum hC hi hj fun a b ↦ (((hB o a b).mul (hv a)).mul (hw b)).mono (by omega)

theorem hasFormula_triPrecomp {B : TriTable (MvPolynomial I F) q i j}
    {M : LinTable (MvPolynomial I F) i k} {N : LinTable (MvPolynomial I F) j l}
    (hC : 1 ≤ C) (hi : i ≤ D) (hj : j ≤ D) (hB : ∀ o a b, HasFormula C (B o a b))
    (hM : ∀ a s, HasFormula C (M a s)) (hN : ∀ b t, HasFormula C (N b t))
    (o : Fin q) (s : Fin k) (t : Fin l) :
    HasFormula (4 * (D + 1)^2 * C) (triPrecomp B M N o s t) :=
  twoSum hC hi hj fun a b ↦ (((hB o a b).mul (hM a s)).mul (hN b t)).mono (by omega)

theorem hasFormula_triPostcomp {M : LinTable (MvPolynomial I F) p q}
    {B : TriTable (MvPolynomial I F) q i j} (hC : 1 ≤ C) (hq : q ≤ D)
    (hM : ∀ o t, HasFormula C (M o t)) (hB : ∀ t a b, HasFormula C (B t a b))
    (o : Fin p) (a : Fin i) (b : Fin j) :
    HasFormula (4 * (D + 1)^2 * C) (triPostcomp M B o a b) :=
  oneSum hC hq fun t ↦ ((hM o t).mul (hB t a b)).mono (by omega)

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BorderCircuit
section
/-!
# Degree-component border circuit size

The circuits are division-free straight-line programs with arbitrary fanout. Their scalar and
variable inputs are free, and each binary addition, subtraction or multiplication costs one.
Only coefficients of the specified total degree enter the affine space of the border model.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open Arithmetic MvPolynomial

variable {F σ ρ : Type*}

section PolynomialEvaluation

variable [CommRing F]

/-- Every formal polynomial occurs at an output register of a finite circuit. -/
theorem exists_registerPolynomial (f : MvPolynomial σ F) :
    ∃ (r : ℕ) (p : Program F σ r) (o : Fin r), registerPolynomial p o = f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨1, Program.nil.step (.constant a), 0, rfl⟩
  | add f g hf hg =>
    obtain ⟨r, p, i, rfl⟩ := hf
    obtain ⟨s, q, j, rfl⟩ := hg
    refine ⟨_, (p.append q).step (.add (Program.oldIndex _ _ i) (Program.newIndex _ _ j)), 0, ?_⟩
    exact congrArg₂ (· + ·) (registerPolynomial_append_old p q i) (registerPolynomial_append_new p q j)
  | mul_X f j hf =>
    obtain ⟨r, p, i, rfl⟩ := hf
    exact ⟨_, (p.step (.input j)).step (.mul i.succ 0), 0, rfl⟩

end PolynomialEvaluation

variable [Field F]

/-- One coordinate for each monomial of total degree exactly `d`. -/
abbrev DegreeMonomial (σ : Type*) (d : ℕ) := {m : σ →₀ ℕ // m.degree = d}

/-- Coefficients of the degree-`d` homogeneous component in the monomial basis. -/
def degreeCoefficientVector {R : Type*} [CommSemiring R] (d : ℕ) (f : MvPolynomial σ R) :
    DegreeMonomial σ d → R :=
  fun m ↦ f.coeff m.val

@[simp] theorem degreeCoefficientVector_homogeneousComponent (d : ℕ) (f : MvPolynomial σ F) :
    degreeCoefficientVector d (homogeneousComponent d f) = degreeCoefficientVector d f := by
  funext m
  simp [degreeCoefficientVector, coeff_homogeneousComponent, m.property]

/-- Degree-`d` coefficient vectors of outputs with at most `s` arithmetic gates. -/
def circuitCoefficientVectors (F σ : Type*) [Field F] (d s : ℕ) : Set (DegreeMonomial σ d → F) :=
  {v | ∃ (r : ℕ) (p : Program F σ r) (o : Fin r),
    p.cost ≤ s ∧ degreeCoefficientVector d (registerPolynomial p o) = v}

/-- Membership in the Zariski closure of the degree-component circuit outputs over the algebraic
closure. This is the inequality `L̲_F^[d](f) ≤ s` for homogeneous `f`. -/
def DegreeBorderSizeAtMost (d s : ℕ) (f : MvPolynomial σ F) : Prop :=
  degreeCoefficientVector d (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) ∈
    zeroLocus (AlgebraicClosure F) (vanishingIdeal (AlgebraicClosure F)
      (circuitCoefficientVectors (AlgebraicClosure F) σ d s))

theorem DegreeBorderSizeAtMost.mono {d s t : ℕ} {f : MvPolynomial σ F}
    (h : DegreeBorderSizeAtMost d s f) (hst : s ≤ t) : DegreeBorderSizeAtMost d t f := by
  apply zeroLocus_anti_mono (vanishingIdeal_anti_mono ?_) h
  rintro v ⟨r, p, o, hp, hv⟩
  exact ⟨r, p, o, hp.trans hst, hv⟩

theorem exists_degreeBorderSizeAtMost (d : ℕ) (f : MvPolynomial σ F) :
    ∃ s, DegreeBorderSizeAtMost d s f := by
  obtain ⟨r, p, o, hp⟩ := exists_registerPolynomial
    (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f)
  refine ⟨p.cost, zeroLocus_vanishingIdeal_le _ ⟨r, p, o, le_rfl, ?_⟩⟩
  rw [hp]

/-- The least size of a circuit in the degree-component border model. -/
def degreeBorderSize (d : ℕ) (f : MvPolynomial σ F) : ℕ := by
  classical exact Nat.find (exists_degreeBorderSizeAtMost d f)

theorem degreeBorderSize_le_iff (d s : ℕ) (f : MvPolynomial σ F) :
    degreeBorderSize d f ≤ s ↔ DegreeBorderSizeAtMost d s f := by
  classical
  exact ⟨fun h ↦ (Nat.find_spec (exists_degreeBorderSizeAtMost d f)).mono h, Nat.find_min' (exists_degreeBorderSizeAtMost d f)⟩

/-- Lower bound with a real threshold, as used for the bound `2^(n^ε)`. -/
def DegreeBorderSizeAtLeast (d : ℕ) (b : ℝ) (f : MvPolynomial σ F) : Prop :=
  b ≤ (degreeBorderSize d f : ℝ)

theorem degreeBorderSizeAtLeast_iff (d : ℕ) (b : ℝ) (f : MvPolynomial σ F) :
    DegreeBorderSizeAtLeast d b f ↔ ∀ s : ℕ, DegreeBorderSizeAtMost d s f → b ≤ (s : ℝ) := by
  constructor
  · intro h s hs
    exact h.trans (by exact_mod_cast (degreeBorderSize_le_iff d s f).mpr hs)
  · intro h
    exact h _ ((degreeBorderSize_le_iff d _ f).mp le_rfl)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.DivisionModel
section
/-! # Straight-line programs with division

A program computes rational functions in independent matrix entries. A division gate is
valid exactly when its divisor is a nonzero rational function. Thus formal correctness
is meaningful over both finite and infinite fields.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
open scoped BigOperators

/-- Straight-line programs over the field of rational functions in the inputs. -/
inductive RationalProgram (F I : Type*) : ℕ → Type _ where
  | nil : RationalProgram F I 0
  | step {r : ℕ} (p : RationalProgram F I r) (g : Gate F I (Fin r)) :
      RationalProgram F I (r + 1)
  | quot {r : ℕ} (p : RationalProgram F I r) (i j : Fin r) : RationalProgram F I (r + 1)

namespace RationalProgram

variable {F I R : Type*} {r : ℕ}

/-- Total number of scalar arithmetic operations. -/
def cost : {r : ℕ} → RationalProgram F I r → ℕ
  | _, .nil => 0
  | _, .step p g => p.cost + g.cost
  | _, .quot p _ _ => p.cost + 1

/-- Number of multiplications and divisions. -/
def productQuotientCount : {r : ℕ} → RationalProgram F I r → ℕ
  | _, .nil => 0
  | _, .step p (.mul _ _) => p.productQuotientCount + 1
  | _, .step p _ => p.productQuotientCount
  | _, .quot p _ _ => p.productQuotientCount + 1

theorem productQuotientCount_le_cost (p : RationalProgram F I r) :
    p.productQuotientCount ≤ p.cost := by
  induction p with
  | nil => rfl
  | step p g ih => cases g <;> simp [productQuotientCount, cost, Gate.cost] <;> omega
  | quot p i j ih => exact Nat.succ_le_succ ih

/-- Regard a division-free program as a rational program with the same registers. -/
def ofDivisionFree : {r : ℕ} → Program F I r → RationalProgram F I r
  | _, .nil => .nil
  | _, .step p g => .step (ofDivisionFree p) g

@[simp] theorem cost_ofDivisionFree (p : Program F I r) : (ofDivisionFree p).cost = p.cost := by
  induction p <;> simp_all [ofDivisionFree, cost, Program.cost]

noncomputable section

variable [Field F]

/-- Interpret the ordinary gates in the rational function field. -/
def gateValue (g : Gate F I R) (v : R → FractionRing (MvPolynomial I F)) :
    FractionRing (MvPolynomial I F) :=
  g.casesOn (fun c => algebraMap _ _ (C c : MvPolynomial I F)) (fun i => algebraMap _ _ (X i : MvPolynomial I F))
    (fun i j => v i + v j) (fun i j => v i - v j) (fun i j => v i * v j)

/-- The rational function recorded at a register. Register zero holds the latest gate. -/
def value : {r : ℕ} → RationalProgram F I r → Fin r → FractionRing (MvPolynomial I F)
  | _, .nil => Fin.elim0
  | _, .step p g => Fin.cases (gateValue g p.value) p.value
  | _, .quot p i j => Fin.cases (p.value i / p.value j) p.value

/-- Every denominator occurring during the computation is generically nonzero. -/
def Valid : {r : ℕ} → RationalProgram F I r → Prop
  | _, .nil => True
  | _, .step p _ => p.Valid
  | _, .quot p _ j => p.Valid ∧ p.value j ≠ 0

@[simp] theorem valid_ofDivisionFree (p : Program F I r) : (ofDivisionFree p).Valid := by
  induction p <;> simp_all [ofDivisionFree, Valid]

@[simp] theorem value_ofDivisionFree (p : Program F I r) (i : Fin r) :
    (ofDivisionFree p).value i = algebraMap _ _ (registerPolynomial p i) := by
  induction p with
  | nil => exact i.elim0
  | step p g ih =>
    refine Fin.cases ?_ ih i
    cases g <;> simp [ofDivisionFree, value, gateValue, gatePolynomial, ih]

end
end RationalProgram

/-- A rectangular matrix multiplication algorithm with division gates. -/
structure RationalMatrixAlgorithm (F : Type*) (a b c : ℕ) where
  registers : ℕ
  program : RationalProgram F (MatrixInput a b c) registers
  output : Fin a → Fin c → Fin registers

namespace RationalMatrixAlgorithm

variable {F : Type*} {a b c : ℕ}

def cost (P : RationalMatrixAlgorithm F a b c) : ℕ := P.program.cost

/-- Embed a division-free matrix multiplication algorithm in the division model. -/
def ofDivisionFree (P : MatrixAlgorithm F a b c) : RationalMatrixAlgorithm F a b c :=
  ⟨P.registers, RationalProgram.ofDivisionFree P.program, P.output⟩

@[simp] theorem cost_ofDivisionFree (P : MatrixAlgorithm F a b c) :
    (ofDivisionFree P).cost = P.cost := RationalProgram.cost_ofDivisionFree P.program

variable [Field F]

/-- Validity of the divisions and the formal identities for all output coordinates. -/
def Correct (P : RationalMatrixAlgorithm F a b c) : Prop :=
  P.program.Valid ∧ ∀ i k, P.program.value (P.output i k) = algebraMap _ _
    (∑ j : Fin b, X (Sum.inl (i, j)) * X (Sum.inr (j, k)) : MvPolynomial (MatrixInput a b c) F)

theorem correct_ofDivisionFree {P : MatrixAlgorithm F a b c} (h : FormalCorrect P) :
    (ofDivisionFree P).Correct :=
  ⟨RationalProgram.valid_ofDivisionFree _, fun i k =>
    (RationalProgram.value_ofDivisionFree _ _).trans (congrArg _ (h i k))⟩

/-- Entrywise matrix multiplication supplies a correct division-model algorithm at cubic cost. -/
theorem exists_correct_cost_eq_naive (F : Type*) [Field F] (a b c : ℕ) :
    ∃ P : RationalMatrixAlgorithm F a b c, P.Correct ∧ P.cost = 2 * a * b * c :=
  ⟨_, correct_ofDivisionFree (formalCorrect_naiveAlgorithm F a b c), by simp⟩

end RationalMatrixAlgorithm

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ParseSpan
section
/-!
# Homogeneous components of arithmetic circuits in the parse table

For each degree, expand linear dependencies between gates in topological order.
In degree one only variable inputs remain. In a higher degree only products of
positive-degree components of earlier registers remain.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial Finset.HasAntidiagonal

noncomputable section

variable {K σ : Type*} [CommRing K]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Multiplication of homogeneous components is convolution in the total degree. -/
theorem homogeneousComponent_product (d : ℕ) (f g : MvPolynomial σ K) :
    homogeneousComponent d (f * g) =
      ∑ uv ∈ antidiagonal d,
        homogeneousComponent uv.1 f * homogeneousComponent uv.2 g := by
  let A := homogeneousSubmodule σ K
  have h (x : MvPolynomial σ K) (j : ℕ) :
      (DirectSum.decompose A x j : MvPolynomial σ K) = homogeneousComponent j x :=
    MvPolynomial.decomposition.decompose'_apply x j
  rw [← h]
  rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply_eq_sum_antidiagonal]
  simp_rw [h]

/-- The generators admitted by `M` only need to involve registers older than the output.
In the program's register convention, the most recent register has index zero. -/
private theorem homogeneousComponent_register_mem {r d : ℕ} (p : Program K σ r) (o : Fin r)
    (hd : 0 < d) (M : Submodule K (MvPolynomial σ K))
    (hX : d = 1 → ∀ x : σ, X x ∈ M)
    (hprod : ∀ a b : Fin r, o < a → o < b → ∀ u v : ℕ, 0 < u → 0 < v → u + v = d →
      homogeneousComponent u (registerPolynomial p a) *
        homogeneousComponent v (registerPolynomial p b) ∈ M) :
    homogeneousComponent d (registerPolynomial p o) ∈ M := by
  induction p with
  | nil => exact o.elim0
  | @step r p gate ih =>
    refine Fin.cases (motive := fun o ↦ (∀ a b : Fin (r+1), o < a → o < b →
        ∀ u v : ℕ, 0 < u → 0 < v → u + v = d →
          homogeneousComponent u (registerPolynomial (p.step gate) a) *
            homogeneousComponent v (registerPolynomial (p.step gate) b) ∈ M) →
        homogeneousComponent d (registerPolynomial (p.step gate) o) ∈ M)
        ?_ (fun i hi ↦ ?_) o hprod
    · intro h
      have hprev (i : Fin r) : homogeneousComponent d (registerPolynomial p i) ∈ M :=
        ih i fun a b _ _ ↦ h a.succ b.succ (Fin.succ_pos _) (Fin.succ_pos _)
      rw [registerPolynomial_zero]
      cases gate with
      | constant z =>
        simp [gatePolynomial, homogeneousComponent_of_mem (isHomogeneous_C σ z), hd.ne']
      | input x =>
        by_cases h1 : d = 1
        · simpa [gatePolynomial, homogeneousComponent_of_mem (isHomogeneous_X K x), h1] using hX h1 x
        · simp [gatePolynomial, homogeneousComponent_of_mem (isHomogeneous_X K x), h1]
      | add i j => simpa only [gatePolynomial, map_add] using M.add_mem (hprev i) (hprev j)
      | sub i j => simpa only [gatePolynomial, map_sub] using M.sub_mem (hprev i) (hprev j)
      | mul i j =>
        simp only [gatePolynomial, homogeneousComponent_product]
        apply M.sum_mem
        rintro ⟨u, v⟩ huv
        have huv' : u + v = d := mem_antidiagonal.mp huv
        by_cases hu : u = 0
        · subst u
          simp only [zero_add] at huv'
          subst v
          simpa only [homogeneousComponent_zero, MvPolynomial.smul_eq_C_mul] using
            M.smul_mem ((registerPolynomial p i).coeff 0) (hprev j)
        by_cases hv : v = 0
        · subst v
          simp only [add_zero] at huv'
          subst u
          simpa only [homogeneousComponent_zero, MvPolynomial.smul_eq_C_mul, mul_comm] using
            M.smul_mem ((registerPolynomial p j).coeff 0) (hprev i)
        exact h i.succ j.succ (Fin.succ_pos _) (Fin.succ_pos _) u v
          (Nat.pos_of_ne_zero hu) (Nat.pos_of_ne_zero hv) huv'
    · exact ih i fun a b ha hb ↦ hi a.succ b.succ (Fin.succ_lt_succ_iff.mpr ha)
          (Fin.succ_lt_succ_iff.mpr hb)

/-- Linear coefficients for a register's degree-one parse table entry. -/
theorem exists_parse_linear [Fintype σ] {r : ℕ} (p : Program K σ r) (g : Fin r) :
    ∃ c : σ → K, homogeneousComponent 1 (registerPolynomial p g) = ∑ i, C (c i) * X i := by
  let M := Submodule.span K (Set.range (X : σ → MvPolynomial σ K))
  have h := homogeneousComponent_register_mem p g (by decide : 0 < 1) M
    (fun _ x ↦ Submodule.subset_span ⟨x, rfl⟩) (fun a b _ _ u v hu hv hsum ↦ by omega)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h
  exact ⟨c, by simpa only [MvPolynomial.smul_eq_C_mul] using hc.symm⟩

/-- Product coefficients for a register's degree-`k + 2` parse table entry. -/
theorem exists_parse_product {r : ℕ} (p : Program K σ r) (g : Fin r) (k : ℕ) :
    ∃ c : Fin (k+1) × Fin r × Fin r → K,
      homogeneousComponent (k+2) (registerPolynomial p g) = ∑ q, C (c q) *
        homogeneousComponent (q.1.val+1) (registerPolynomial p q.2.1) *
        homogeneousComponent (k-q.1.val+1) (registerPolynomial p q.2.2) := by
  let product (q : Fin (k+1) × Fin r × Fin r) :=
    homogeneousComponent (q.1.val+1) (registerPolynomial p q.2.1) *
      homogeneousComponent (k-q.1.val+1) (registerPolynomial p q.2.2)
  let M := Submodule.span K (Set.range product)
  have h := homogeneousComponent_register_mem p g (by omega : 0 < k+2) M (by omega)
    (fun a b _ _ u v hu hv huv ↦ by
      apply Submodule.subset_span
      refine ⟨(⟨u-1, by omega⟩, a, b), ?_⟩
      simp only [product]
      rw [show u - 1 + 1 = u by omega, show k - (u - 1) + 1 = v by omega])
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h
  exact ⟨c, by simpa only [product, MvPolynomial.smul_eq_C_mul, mul_assoc] using hc.symm⟩

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GateTrim
section
/-! # Bounding the register count of division-free programs

Inputs and constants cost no arithmetic operations. We can defer their
introduction until they occur as operands of a charged gate or as the output.
Each binary operation then uses at most three new registers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial

noncomputable section

variable {F I : Type*} [CommRing F]

def outputs {r : ℕ} (p : Program F I r) : Set (MvPolynomial I F) :=
  Set.range (registerPolynomial p)

private def available {r : ℕ} (p : Program F I r) : Set (MvPolynomial I F) :=
  outputs p ∪ (Set.range C ∪ Set.range X)

private theorem outputs_step {r : ℕ} (p : Program F I r) (g : Gate F I (Fin r)) :
    outputs p ⊆ outputs (p.step g) := by
  rintro _ ⟨i, rfl⟩
  exact ⟨i.succ, rfl⟩

private theorem available_mono {r m : ℕ} {p : Program F I r} {q : Program F I m}
    (h : outputs p ⊆ outputs q) : available p ⊆ available q :=
  Set.union_subset_union_left _ h

/-- Materialize a single deferred input or constant, if required. -/
private theorem materialize {r : ℕ} (p : Program F I r) {f : MvPolynomial I F}
    (h : f ∈ available p) :
    ∃ (m : ℕ) (q : Program F I m), m ≤ r + 1 ∧ q.cost = p.cost ∧
      outputs p ⊆ outputs q ∧ f ∈ outputs q := by
  rcases h with h | ⟨c, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨r, p, by omega, rfl, Set.Subset.rfl, h⟩
  · exact ⟨r + 1, p.step (.constant c), le_rfl, rfl, outputs_step _ _, 0, rfl⟩
  · exact ⟨r + 1, p.step (.input i), le_rfl, rfl, outputs_step _ _, 0, rfl⟩

private theorem binary_step {r : ℕ} (p : Program F I r) {f h : MvPolynomial I F}
    (hf : f ∈ available p) (hh : h ∈ available p)
    (g : ∀ {n}, Fin n → Fin n → Gate F I (Fin n))
    (op : MvPolynomial I F → MvPolynomial I F → MvPolynomial I F)
    (hc : ∀ {n} (i j : Fin n), (g i j).cost = 1)
    (hv : ∀ {n} (i j : Fin n) (v : Fin n → MvPolynomial I F),
      gatePolynomial (g i j) v = op (v i) (v j)) :
    ∃ (m : ℕ) (q : Program F I m), m ≤ r + 3 ∧ q.cost = p.cost + 1 ∧
      available p ⊆ available q ∧ op f h ∈ available q := by
  obtain ⟨a, A, ha, hAc, hA, hfA⟩ := materialize p hf
  obtain ⟨b, B, hb, hBc, hB, hhB⟩ := materialize A (available_mono hA hh)
  obtain ⟨i, hi⟩ := hB hfA
  obtain ⟨j, hj⟩ := hhB
  refine ⟨b + 1, B.step (g i j), by omega, ?_, ?_, Or.inl ⟨0, ?_⟩⟩
  · simp only [Program.cost, hc, hBc, hAc]
  · exact available_mono (hA.trans (hB.trans (outputs_step _ _)))
  · rw [registerPolynomial_zero, hv, hi, hj]

private theorem registers_available_step {r m : ℕ} {p : Program F I r} {q : Program F I m}
    (g : Gate F I (Fin r)) (h : ∀ i, registerPolynomial p i ∈ available q)
    (hg : gatePolynomial g (registerPolynomial p) ∈ available q) :
    ∀ i, registerPolynomial (p.step g) i ∈ available q :=
  Fin.cases hg h

private theorem defer_sources {r : ℕ} (p : Program F I r) :
    ∃ (m : ℕ) (q : Program F I m), m ≤ 3 * p.cost ∧ q.cost = p.cost ∧
      ∀ i, registerPolynomial p i ∈ available q := by
  induction p with
  | nil => exact ⟨0, .nil, le_rfl, rfl, fun i => i.elim0⟩
  | step p gate ih =>
    obtain ⟨m, q, hm, hq, h⟩ := ih
    have binary (g : ∀ {n}, Fin n → Fin n → Gate F I (Fin n))
        (op : MvPolynomial I F → MvPolynomial I F → MvPolynomial I F)
        (hc : ∀ {n} (i j : Fin n), (g i j).cost = 1)
        (hv : ∀ {n} (i j : Fin n) (v : Fin n → MvPolynomial I F),
          gatePolynomial (g i j) v = op (v i) (v j)) (i j) :
        ∃ (k : ℕ) (Q : Program F I k), k ≤ 3 * (p.step (g i j)).cost ∧
          Q.cost = (p.step (g i j)).cost ∧
          ∀ z, registerPolynomial (p.step (g i j)) z ∈ available Q := by
      obtain ⟨k, Q, hk, hQc, hQ, hnew⟩ := binary_step q (h i) (h j) g op hc hv
      refine ⟨k, Q, ?_, ?_, registers_available_step _ (fun z => hQ (h z)) ?_⟩
      · simp only [Program.cost, hc]
        omega
      · simp only [Program.cost, hc, hQc, hq]
      · rwa [hv]
    cases gate with
    | constant c =>
      exact ⟨m, q, hm, hq, registers_available_step _ h (Or.inr (Or.inl ⟨c, rfl⟩))⟩
    | input i =>
      exact ⟨m, q, hm, hq, registers_available_step _ h (Or.inr (Or.inr ⟨i, rfl⟩))⟩
    | add i j => exact binary Gate.add (· + ·) (fun _ _ => rfl) (fun _ _ _ => rfl) i j
    | sub i j => exact binary Gate.sub (· - ·) (fun _ _ => rfl) (fun _ _ _ => rfl) i j
    | mul i j => exact binary Gate.mul (· * ·) (fun _ _ => rfl) (fun _ _ _ => rfl) i j

/-- An output computed in at most `s` arithmetic operations has a program
with the same operation bound and at most `3 * s + 1` registers. -/
theorem exists_bounded_register_program {r s : ℕ} (p : Program F I r) (o : Fin r)
    (hs : p.cost ≤ s) :
    ∃ (m : ℕ) (q : Program F I m) (i : Fin m), m ≤ 3 * s + 1 ∧ q.cost ≤ s ∧
      registerPolynomial q i = registerPolynomial p o := by
  obtain ⟨a, A, ha, hAc, hA⟩ := defer_sources p
  obtain ⟨b, B, hb, hBc, _, i, hi⟩ := materialize A (hA o)
  exact ⟨b, B, i, by omega, by omega, hi⟩

private theorem pad_output {r m : ℕ} (p : Program F I m) (o : Fin m) (hm : m ≤ r) :
    ∃ (q : Program F I r) (i : Fin r), registerPolynomial q i = registerPolynomial p o := by
  induction hm with
  | refl => exact ⟨p, o, rfl⟩
  | step h ih =>
    obtain ⟨q, i, hi⟩ := ih
    exact ⟨q.step (.constant 0), i.succ, hi⟩

/-- A circuit of cost at most `s` may use a fixed register format with its
distinguished output in slot zero, uniformly in the circuit and its output. -/
theorem exists_fixed_register_program {r s : ℕ} (p : Program F I r) (o : Fin r)
    (hs : p.cost ≤ s) :
    ∃ q : Program F I (3 * s + 3), registerPolynomial q 0 = registerPolynomial p o := by
  obtain ⟨m, q, i, hm, _, hi⟩ := exists_bounded_register_program p o hs
  obtain ⟨v, j, hj⟩ := pad_output q i hm
  refine ⟨(v.step (.constant 0)).step (.add j.succ 0), ?_⟩
  simpa [gatePolynomial] using hj.trans hi

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FormalBlockFamily
section
/-! # Polynomial output of recursive block program families -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial
noncomputable section

variable {F I J O : Type*} [Field F]

/-- The formal polynomial at a designated output of a circuit family. -/
def familyPolynomial (p : Family F I O) (o : O) : MvPolynomial I F :=
  registerPolynomial p.program (p.output o)

/-- Composition of circuit families substitutes the inner output polynomials. -/
theorem familyPolynomial_compose (p : Family F I J) (q : Family F J O) (o : O) :
    familyPolynomial (p.compose q) o =
      bind₁ (familyPolynomial p) (familyPolynomial q o) :=
  registerPolynomial_substitute p.program q.program p.output (q.output o)

theorem registerPolynomial_mapInput (f : I → J) {r : ℕ}
    (p : Program F I r) (i : Fin r) :
    registerPolynomial (p.mapInput f) i = rename f (registerPolynomial p i) := by
  induction p with
  | nil => exact i.elim0
  | step p g ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    cases g <;> simp [Program.mapInput, Gate.mapInput, gatePolynomial, ih]

private theorem familyPolynomial_parallel (r : ℕ) (p : Fin r → Family F I O)
    (o : Fin r × O) :
    familyPolynomial (Family.parallel r p) o = familyPolynomial (p o.1) o.2 := by
  induction r with
  | zero => exact o.1.elim0
  | succ r ih =>
    rcases o with ⟨i, o⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact registerPolynomial_append_old _ _ _
    · exact (registerPolynomial_append_new _ _ _).trans (ih _ (j, o))

/-- A copy of a circuit renames each variable by attaching its copy index. -/
theorem familyPolynomial_copies (r : ℕ) (p : Family F I O) (o : Fin r × O) :
    familyPolynomial (Family.copies r p) o =
      rename (fun i => (o.1, i)) (familyPolynomial p o.2) := by
  rw [Family.copies, familyPolynomial_parallel]
  exact registerPolynomial_mapInput _ _ _

theorem familyPolynomial_ofMatrix {a b c : ℕ} (p : MatrixAlgorithm F a b c)
    (o : Fin a × Fin c) :
    familyPolynomial (Family.ofMatrix p) o = registerPolynomial p.program (p.output o.1 o.2) :=
  rfl

/-- Compiling a family of expressions computes their formal polynomials. -/
theorem familyPolynomial_expressions [Fintype O] (e : O → Expression F I) (o : O) :
    familyPolynomial (Family.expressions e) o = expressionPolynomial (e o) :=
  registerPolynomial_expressions e o

variable {n₁ n₂ n₃ r m₁ m₂ m₃ : ℕ}

theorem familyPolynomial_inputFamily_left
    (a : Fin r → Fin n₁ × Fin n₂ → F) (b : Fin r → Fin n₂ × Fin n₃ → F)
    (q : Fin r) (s : Fin m₁) (t : Fin m₂) :
    familyPolynomial (inputFamily (m₃ := m₃) a b) (q, .inl (s, t)) =
      ∑ x, C (a q x) * X (.inl (join x.1 s, join x.2 t)) := by
  rw [inputFamily, familyPolynomial_expressions, inputExpressions, expressionPolynomial_linear]

theorem familyPolynomial_inputFamily_right
    (a : Fin r → Fin n₁ × Fin n₂ → F) (b : Fin r → Fin n₂ × Fin n₃ → F)
    (q : Fin r) (t : Fin m₂) (u : Fin m₃) :
    familyPolynomial (inputFamily (m₁ := m₁) a b) (q, .inr (t, u)) =
      ∑ y, C (b q y) * X (.inr (join y.1 t, join y.2 u)) := by
  rw [inputFamily, familyPolynomial_expressions, inputExpressions, expressionPolynomial_linear]

/-- Substitution into the output linear combinations joins the two output indices. -/
theorem bind₁_outputFamily {V : Type*} (c : Fin r → Fin n₃ × Fin n₁ → F)
    (v : Fin r × (Fin m₁ × Fin m₃) → MvPolynomial V F)
    (i : Fin n₁) (k : Fin n₃) (s : Fin m₁) (u : Fin m₃) :
    bind₁ v (familyPolynomial (outputFamily c) (join i s, join k u)) =
      ∑ q, C (c q (k, i)) * v (q, (s, u)) := by
  simp only [outputFamily, familyPolynomial_expressions, outputExpressions,
    expressionPolynomial_linear, join, Equiv.symm_apply_apply, map_sum, map_mul,
    bind₁_C_right, bind₁_X_right]

/-- The formal products of the input block linear combinations computed by recursive copies. -/
theorem familyPolynomial_recursiveProducts
    (a : Fin r → Fin n₁ × Fin n₂ → F) (b : Fin r → Fin n₂ × Fin n₃ → F)
    (P : MatrixAlgorithm F m₁ m₂ m₃) (hP : FormalCorrect P)
    (q : Fin r) (s : Fin m₁) (u : Fin m₃) :
    familyPolynomial (recursiveProducts a b P) (q, (s, u)) =
      ∑ t : Fin m₂,
        (∑ x, C (a q x) * X (.inl (join x.1 s, join x.2 t))) *
        (∑ y, C (b q y) * X (.inr (join y.1 t, join y.2 u))) := by
  rw [recursiveProducts, familyPolynomial_compose, familyPolynomial_copies,
    familyPolynomial_ofMatrix, hP, bind₁_rename, map_sum]
  simp only [map_mul, bind₁_X_right, Function.comp_apply, familyPolynomial_inputFamily_left,
    familyPolynomial_inputFamily_right]

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchPruneCost
section
/-! # Gate cost of pruning a tree of patch tables

We run the scalar, unary, and trivalent pruning operations on formal polynomials
in the original patch entries. Each level performs at most two successive finite
contractions. The resulting expressions compile to one division-free program,
with an output register for every table entry of the pruned tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PlanarPatch

open Arithmetic
noncomputable section

variable {F I V : Type*} [Field F] {d : V → ℕ}

private abbrev Poly := MvPolynomial I F

/-- A common formula-weight bound on every local coefficient of an unpruned tree. -/
def OrderedTensorTree.FormulaBound (C : ℕ) :
    {q : ℕ} → OrderedTensorTree (MvPolynomial I F) d q → Prop
  | _, .scalar v => ∀ o, HasFormula C (v o)
  | _, .stub _ M => ∀ o a, HasFormula C (M o a)
  | _, .unary M t => (∀ o a, HasFormula C (M o a)) ∧ t.FormulaBound C
  | _, .branch B t u => (∀ o a b, HasFormula C (B o a b)) ∧ t.FormulaBound C ∧ u.FormulaBound C

/-- A common formula-weight bound on the coefficient tables of the output tree. -/
def TrivalentTree.FormulaBound {q : ℕ} (C : ℕ) (t : TrivalentTree (MvPolynomial I F) d q) :=
  ∀ e : t.Entry, HasFormula C (t.entry e)

private theorem branch_formulaBound {q i j C : ℕ} {B : TriTable (Poly (I := I) (F := F)) q i j}
    {t : TrivalentTree _ d i} {u : TrivalentTree _ d j} :
    (TrivalentTree.branch B t u).FormulaBound C ↔
      (∀ o a b, HasFormula C (B o a b)) ∧ t.FormulaBound C ∧ u.FormulaBound C := by
  constructor
  · intro h
    exact ⟨fun o a b ↦ h (Sum.inl (o,a,b)),
      fun e ↦ h (Sum.inr (Sum.inl e)), fun e ↦ h (Sum.inr (Sum.inr e))⟩
  · rintro ⟨h, ht, hu⟩ (⟨o,a,b⟩ | (e | e))
    · exact h o a b
    · exact ht e
    · exact hu e

private theorem TrivalentTree.FormulaBound.mono {q a b : ℕ} {t : TrivalentTree (MvPolynomial I F) d q}
    (h : t.FormulaBound a) (hab : a ≤ b) : t.FormulaBound b := fun e ↦ (h e).mono hab

def Pruned.FormulaBound {q : ℕ} (C : ℕ) : Pruned (MvPolynomial I F) d q → Prop
  | .scalar v => ∀ o, HasFormula C (v o)
  | .tree M t => (∀ o a, HasFormula C (M o a)) ∧ t.FormulaBound C

private theorem Pruned.FormulaBound.mono {q a b : ℕ} {t : Pruned (MvPolynomial I F) d q}
    (h : t.FormulaBound a) (hab : a ≤ b) : t.FormulaBound b := by
  cases t with
  | scalar => exact fun o ↦ (h o).mono hab
  | tree => exact ⟨fun o i ↦ (h.1 o i).mono hab, h.2.mono hab⟩

/-- A single table contraction on at most two summed indices grows the
weight bound by at most this factor. -/
def contractionFactor (D : ℕ) := 4 * (D+1)^2

private theorem le_factor_mul (D C : ℕ) : C ≤ contractionFactor D * C := by
  apply Nat.le_mul_of_pos_left
  unfold contractionFactor
  positivity

private theorem Pruned.formulaBound_post {q i C D : ℕ} {M : LinTable (MvPolynomial I F) q i}
    {t : Pruned _ d i} (hC : 1 ≤ C) (hi : i ≤ D) (hM : ∀ o a, HasFormula C (M o a))
    (ht : t.FormulaBound C) : (post M t).FormulaBound (contractionFactor D * C) := by
  cases t with
  | scalar v => exact fun o ↦ hasFormula_linEval hC hi hM ht o
  | tree N t =>
    exact ⟨fun o a ↦ hasFormula_linComp hC hi hM ht.1 o a, ht.2.mono (le_factor_mul ..)⟩

private theorem Pruned.formulaBound_fuse {q i j C D : ℕ} {B : TriTable (MvPolynomial I F) q i j}
    {t : Pruned _ d i} {u : Pruned _ d j} (hC : 1 ≤ C) (hi : i ≤ D) (hj : j ≤ D)
    (hB : ∀ o a b, HasFormula C (B o a b)) (ht : t.FormulaBound C) (hu : u.FormulaBound C) :
    (fuse B t u).FormulaBound (contractionFactor D * (contractionFactor D * C)) := by
  have h₁ := le_factor_mul D C
  have h₂ := le_factor_mul D (contractionFactor D * C)
  cases t with
  | scalar v =>
    cases u with
    | scalar w => exact fun o ↦ (hasFormula_triEval hC hi hj hB ht hu o).mono h₂
    | tree N u =>
      exact ⟨fun o a ↦ hasFormula_linComp (hC.trans h₁) hj
        (fun o b ↦ hasFormula_triLeftScalar hC hi hB ht o b)
        (fun c a ↦ (hu.1 c a).mono h₁) o a, hu.2.mono (h₁.trans h₂)⟩
  | tree M t =>
    cases u with
    | scalar w =>
      exact ⟨fun o a ↦ hasFormula_linComp (hC.trans h₁) hi
        (fun o a ↦ hasFormula_triRightScalar hC hj hB hu o a)
        (fun c a ↦ (ht.1 c a).mono h₁) o a, ht.2.mono (h₁.trans h₂)⟩
    | tree N u =>
      exact ⟨fun o a ↦ (hasFormula_linId q o a).mono (hC.trans (h₁.trans h₂)),
        branch_formulaBound.mpr ⟨fun o a b ↦ (hasFormula_triPrecomp hC hi hj hB ht.1 hu.1 o a b).mono h₂,
          ht.2.mono (h₁.trans h₂), hu.2.mono (h₁.trans h₂)⟩⟩

private def budget (D C h : ℕ) := contractionFactor D ^ (2*h) * C

private theorem budget_mono (D C : ℕ) {h k : ℕ} (hh : h ≤ k) : budget D C h ≤ budget D C k := by
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right (by unfold contractionFactor; positivity) (Nat.mul_le_mul_left 2 hh)

private theorem budget_base (D C h : ℕ) : C ≤ budget D C h := by
  simpa [budget] using budget_mono D C (Nat.zero_le h)

private theorem budget_succ (D C h : ℕ) :
    budget D C (h+1) = contractionFactor D * (contractionFactor D * budget D C h) := by
  simp only [budget, Nat.mul_add, Nat.mul_one, pow_add]
  ring

private theorem OrderedTensorTree.formulaBound_prune {q D C : ℕ}
    (t : OrderedTensorTree (MvPolynomial I F) d q)
    (hC : 1 ≤ C) (hb : t.Bounded D) (ht : t.FormulaBound C) :
    t.prune.FormulaBound (budget D C t.height) := by
  induction t with
  | scalar => simpa [height, budget, prune, Pruned.FormulaBound, FormulaBound] using ht
  | stub v M =>
    simp only [height, budget, Nat.mul_zero, pow_zero, one_mul, prune]
    exact ⟨ht, fun e ↦ Empty.elim e⟩
  | unary M t ih =>
    rw [height, budget_succ, prune]
    have h₀ := budget_base D C t.height
    exact (Pruned.formulaBound_post (hC.trans h₀) (root_bounded t hb.2)
      (fun o a ↦ (ht.1 o a).mono h₀) (ih hb.2 ht.2)).mono (le_factor_mul ..)
  | branch B t u ih jh =>
    rw [height, budget_succ, prune]
    have h₀ := budget_base D C (max t.height u.height)
    exact Pruned.formulaBound_fuse (hC.trans h₀) (root_bounded t hb.2.1) (root_bounded u hb.2.2)
      (fun o a b ↦ (ht.1 o a b).mono h₀)
      ((ih hb.2.1 ht.2.1).mono (budget_mono D C (le_max_left ..)))
      ((jh hb.2.2 ht.2.2).mono (budget_mono D C (le_max_right ..)))

/-- Pruning preserves the contraction as a formal polynomial in the patch inputs.
Every coefficient in the resulting tree admits an expression of bounded weight. -/
theorem OrderedTensorTree.trivalent_pruning_formulaBound {q D C : ℕ}
    (t : OrderedTensorTree (MvPolynomial I F) d q)
    (hC : 1 ≤ C) (hb : t.Bounded D) (ht : t.FormulaBound C) (hports : 2 ≤ t.labels.length) :
    ∃ (u : TrivalentTree (MvPolynomial I F) d q), u.labels = t.labels ∧ u.Bounded D ∧
      u.vertices + 2 = t.labels.length + 1 ∧ (∀ x, u.eval x = t.eval x) ∧
      u.FormulaBound (contractionFactor D ^ (2*t.height+1) * C) := by
  have hl := t.labels_prune
  have he := t.eval_prune
  have hdim := t.bounded_prune hb
  have hc := t.formulaBound_prune hC hb ht
  cases hp : t.prune with
  | scalar v =>
    rw [hp] at hl
    change [] = t.labels at hl
    simp [← hl] at hports
  | tree M u =>
    rw [hp] at hl hdim hc
    cases u with
    | port v =>
      change [v] = t.labels at hl
      simp [← hl] at hports
    | branch B l r =>
      let u := TrivalentTree.branch (triPostcomp M B) l r
      have hlu : u.labels = t.labels := hl
      have hdu : u.Bounded D := ⟨t.root_bounded hb, hdim.2⟩
      refine ⟨u, hlu, hdu, ?_, ?_, ?_⟩
      · have hh := u.vertices_add_one_eq_length
        rw [hlu] at hh
        omega
      · intro x
        specialize he x
        rw [hp] at he
        exact (triEval_postcomp M B _ _).trans he
      · have h₀ := hC.trans (budget_base D C t.height)
        obtain ⟨hB, hL, hR⟩ := branch_formulaBound.mp hc.2
        have hu : u.FormulaBound (contractionFactor D * budget D C t.height) :=
          branch_formulaBound.mpr ⟨fun o a b ↦ hasFormula_triPostcomp h₀ hdim.1 hc.1 hB o a b,
            hL.mono (le_factor_mul ..), hR.mono (le_factor_mul ..)⟩

        convert hu using 1
        simp only [budget, pow_succ]
        ring

/-- Pruning preserves the contraction as a formal polynomial in the patch inputs.
The same straight-line program computes all entries of the resulting tree. -/
theorem OrderedTensorTree.trivalent_pruning_cost {q D C : ℕ}
    (t : OrderedTensorTree (MvPolynomial I F) d q)
    (hC : 1 ≤ C) (hb : t.Bounded D) (ht : t.FormulaBound C) (hports : 2 ≤ t.labels.length) :
    ∃ (u : TrivalentTree (MvPolynomial I F) d q), u.labels = t.labels ∧ u.Bounded D ∧
      u.vertices + 2 = t.labels.length + 1 ∧ (∀ x, u.eval x = t.eval x) ∧
      ∃ (r : ℕ) (p : Program F I r) (out : u.Entry → Fin r),
        (∀ e, registerPolynomial p (out e) = u.entry e) ∧
          p.cost ≤ u.vertices * D^3 * (contractionFactor D ^ (2*t.height+1) * C) := by
  obtain ⟨u, hl, hbu, hv, he, hu⟩ := t.trivalent_pruning_formulaBound hC hb ht hports
  refine ⟨u, hl, hbu, hv, he, ?_⟩
  choose E hE hcost using hu
  let p := Expression.compileFamily E
  refine ⟨p.registers, p.program, p.output,
    fun e ↦ (registerPolynomial_compileFamily E e).trans (hE e), ?_⟩
  rw [p.cost_eq]
  calc
    _ ≤ ∑ _ : u.Entry, contractionFactor D ^ (2*t.height+1) * C :=
      Finset.sum_le_sum (fun e _ ↦ (Nat.le_succ _).trans (hcost e))
    _ = Fintype.card u.Entry * (contractionFactor D ^ (2*t.height+1) * C) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (u.card_entry_le hbu)

end
end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchBatchCost
section
/-! # Computing all pruned tables of a patch

A single program computes the table entries for all terms in the straightening
identity. The exponent is linear in the wire width when the patch size, hence
the maximum number of vertices and the triangulation depth, is fixed.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace PlanarPatch

open Arithmetic

variable {F I V T : Type*} [Field F] [Fintype T] {d : V → ℕ} {q : ℕ}

/-- Compile every entry at every vertex in every summand into one program. -/
theorem compile_tree_tables {D W n : ℕ} (u : T → TrivalentTree (MvPolynomial I F) d q)
    (hb : ∀ k, (u k).Bounded D) (hn : ∀ k, (u k).vertices ≤ n)
    (hw : ∀ k, (u k).FormulaBound W) :
    ∃ (r : ℕ) (p : Program F I r) (out : (k : T) → (u k).Entry → Fin r),
      (∀ k e, registerPolynomial p (out k e) = (u k).entry e) ∧
        p.cost ≤ Fintype.card T * n * D^3 * W := by
  classical
  choose E hE hC using fun ke : (k : T) × (u k).Entry ↦ hw ke.1 ke.2
  let p := Expression.compileFamily E
  refine ⟨p.registers, p.program, fun k e ↦ p.output ⟨k,e⟩,
    fun k e ↦ (registerPolynomial_compileFamily E ⟨k,e⟩).trans (hE ⟨k,e⟩), ?_⟩
  have hc : Fintype.card ((k : T) × (u k).Entry) ≤ Fintype.card T * (n * D^3) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : T, n * D^3 := Finset.sum_le_sum fun k _ ↦
        ((u k).card_entry_le (hb k)).trans (Nat.mul_le_mul_right _ (hn k))
      _ = _ := by simp
  rw [p.cost_eq]
  calc
    _ ≤ ∑ _ : (k : T) × (u k).Entry, W :=
      Finset.sum_le_sum fun ke _ ↦ (Nat.le_succ _).trans (hC ke)
    _ = Fintype.card ((k : T) × (u k).Entry) * W := by simp
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right W hc

/-- With width at most `8*w`, each pruning operation has formula growth
at most `2^(20*(w+1))`. -/
theorem contractionFactor_le_pow {D w : ℕ} (hD : D ≤ 2^(8*w)) :
    contractionFactor D ≤ 2^(20*(w+1)) := by
  have hd : D+1 ≤ 2^(8*w+1) := by
    rw [pow_succ]
    have hp : 0 < 2^(8*w) := by positivity
    omega
  calc
    _ ≤ 4 * (2^(8*w+1))^2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hd 2)
    _ = 2^(2 + (8*w+1)*2) := by rw [pow_add 2 2, pow_mul 2 (8*w+1) 2]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The gate budget for the whole patch, with the dependence on the width
and the fixed patch parameters separated explicitly. -/
theorem patch_table_gate_budget {m n D C H w a c : ℕ}
    (hm : m ≤ 2^(w+c)) (hD : D ≤ 2^(8*w)) (hC : C ≤ 2^(a*(w+1))) :
    m*n*D^3*(contractionFactor D^(2*H+1)*C) ≤
      2^((c+1+n+24+20*(2*H+1)+a)*(w+1)) := by
  have hn : n ≤ (2 : ℕ)^n := Nat.lt_two_pow_self.le
  have bound := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul hm hn) (Nat.pow_le_pow_left hD 3))
    (Nat.mul_le_mul (Nat.pow_le_pow_left (contractionFactor_le_pow hD) (2*H+1)) hC)
  refine bound.trans ?_
  simp only [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.zero_le (c*w), Nat.zero_le (n*w)]

/-- For given polynomial tables, prune an entire straightening decomposition
and compute the resulting coefficients together. There are at most `2^(w+c)`
terms, bonds have dimension at most `2^(8*w)`, and the starting coefficient
weight is at most `2^(a*(w+1))`. The final program has `2^O(w+1)` gates for
fixed `c, n, H, a`. -/
theorem compile_pruned_patch_with_formulas {w c a H n D C : ℕ}
    (t : T → OrderedTensorTree (MvPolynomial I F) d q)
    (hm : Fintype.card T ≤ 2^(w+c)) (hD : D ≤ 2^(8*w))
    (hC : 1 ≤ C) (hsize : C ≤ 2^(a*(w+1)))
    (hb : ∀ k, (t k).Bounded D) (hc : ∀ k, (t k).FormulaBound C)
    (hh : ∀ k, (t k).height ≤ H)
    (hp : ∀ k, 2 ≤ (t k).labels.length) (hn : ∀ k, (t k).labels.length ≤ n+1) :
    ∃ (u : T → TrivalentTree (MvPolynomial I F) d q),
      (∀ k, (u k).labels = (t k).labels ∧ (u k).Bounded D ∧
        (u k).vertices + 2 = (t k).labels.length + 1 ∧ ∀ x, (u k).eval x = (t k).eval x) ∧
      (∀ k, (u k).FormulaBound (2^((20*(2*H+1)+a)*(w+1)))) ∧
      ∃ (r : ℕ) (p : Program F I r) (out : (k : T) → (u k).Entry → Fin r),
        (∀ k e, registerPolynomial p (out k e) = (u k).entry e) ∧
          p.cost ≤ 2^((c+1+n+24+20*(2*H+1)+a)*(w+1)) := by
  classical
  choose u hul hub huv hue huf using fun k ↦
    (t k).trivalent_pruning_formulaBound hC (hb k) (hc k) (hp k)
  refine ⟨u, fun k ↦ ⟨hul k, hub k, huv k, hue k⟩, ?_⟩
  have hweight (k : T) : (u k).FormulaBound (contractionFactor D^(2*H+1)*C) := by
    intro e
    apply (huf k e).mono
    apply Nat.mul_le_mul_right
    exact Nat.pow_le_pow_right (by unfold contractionFactor; positivity) (by have := hh k; omega)
  have hvertex (k : T) : (u k).vertices ≤ n := by have := huv k; have := hn k; omega
  obtain ⟨r,p,out,he,hs⟩ := compile_tree_tables u hub hvertex hweight
  refine ⟨fun k e => (hweight k e).mono ?_, r,p,out,he,hs.trans (patch_table_gate_budget hm hD hsize)⟩
  calc
    _ ≤ (2^(20*(w+1)))^(2*H+1) * 2^(a*(w+1)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (contractionFactor_le_pow hD) _) hsize
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

/-- For given polynomial tables, prune an entire straightening decomposition
and compute the resulting coefficients together. There are at most `2^(w+c)`
terms, bonds have dimension at most `2^(8*w)`, and the starting coefficient
weight is at most `2^(a*(w+1))`. The final program has `2^O(w+1)` gates for
fixed `c, n, H, a`. -/
theorem compile_pruned_patch {w c a H n D C : ℕ}
    (t : T → OrderedTensorTree (MvPolynomial I F) d q)
    (hm : Fintype.card T ≤ 2^(w+c)) (hD : D ≤ 2^(8*w))
    (hC : 1 ≤ C) (hsize : C ≤ 2^(a*(w+1)))
    (hb : ∀ k, (t k).Bounded D) (hc : ∀ k, (t k).FormulaBound C)
    (hh : ∀ k, (t k).height ≤ H)
    (hp : ∀ k, 2 ≤ (t k).labels.length) (hn : ∀ k, (t k).labels.length ≤ n+1) :
    ∃ (u : T → TrivalentTree (MvPolynomial I F) d q),
      (∀ k, (u k).labels = (t k).labels ∧ (u k).Bounded D ∧
        (u k).vertices + 2 = (t k).labels.length + 1 ∧ ∀ x, (u k).eval x = (t k).eval x) ∧
      ∃ (r : ℕ) (p : Program F I r) (out : (k : T) → (u k).Entry → Fin r),
        (∀ k e, registerPolynomial p (out k e) = (u k).entry e) ∧
          p.cost ≤ 2^((c+1+n+24+20*(2*H+1)+a)*(w+1)) := by
  obtain ⟨u,hu,_,hprogram⟩ := compile_pruned_patch_with_formulas t hm hD hC hsize hb hc hh hp hn
  exact ⟨u,hu,hprogram⟩

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BorderCircuitShapes
section
/-!
# Scalar parameters of a circuit shape

Erase the scalar labels of a division-free program. Restoring arbitrary labels gives a polynomial
map from a finite affine space to the space of degree-`d` coefficient vectors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial

noncomputable section

variable {σ A B : Type*}

/-- Assign a scalar to an unlabelled gate when it is a scalar input. -/
def labelGate (a : A) {ρ : Type*} : Gate Unit σ ρ → Gate A σ ρ
  | .constant _ => .constant a
  | .input i => .input i
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j

/-- The scalar label of a register is used precisely when the register is a scalar input. -/
def labelProgram : {r : ℕ} → Program Unit σ r → (Fin r → A) → Program A σ r
  | 0, .nil, _ => .nil
  | _ + 1, .step p g, a => (labelProgram p (fun i ↦ a i.succ)).step (labelGate (a 0) g)

private theorem labelProgram_cost {r : ℕ} (p : Program Unit σ r) (a : Fin r → A) :
    (labelProgram p a).cost = p.cost := by
  induction p with
  | nil => rfl
  | step p g ih =>
    cases g <;> simp only [labelProgram, labelGate, Program.cost_step, ih, Gate.cost]

/-- Every labelled program is realized by its unlabelled shape. -/
private theorem exists_labelProgram [Zero A] {r : ℕ} (p : Program A σ r) :
    ∃ (q : Program Unit σ r) (a : Fin r → A), labelProgram q a = p := by
  induction p with
  | nil => exact ⟨.nil, Fin.elim0, rfl⟩
  | step p g ih =>
    obtain ⟨q, a, rfl⟩ := ih
    cases g with
    | constant c => exact ⟨q.step (.constant ()), Fin.cases c a, rfl⟩
    | input i => exact ⟨q.step (.input i), Fin.cases 0 a, rfl⟩
    | add i j => exact ⟨q.step (.add i j), Fin.cases 0 a, rfl⟩
    | sub i j => exact ⟨q.step (.sub i j), Fin.cases 0 a, rfl⟩
    | mul i j => exact ⟨q.step (.mul i j), Fin.cases 0 a, rfl⟩

/-- Mapping all scalar labels in a fixed circuit commutes with computing its formal output. -/
private theorem map_labelProgram_register [CommRing A] [CommRing B] (h : A →+* B)
    {r : ℕ} (q : Program Unit σ r) (a : Fin r → A) (i : Fin r) :
    MvPolynomial.map h (registerPolynomial (labelProgram q a) i) =
      registerPolynomial (labelProgram q (h ∘ a)) i := by
  induction q with
  | nil => exact Fin.elim0 i
  | step p g ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · cases g <;> simp [labelProgram, labelGate, gatePolynomial, ih, Function.comp_def]
    · exact ih (fun j ↦ a j.succ) j

/-- A size-bounded circuit shape with one designated output. The size bound counts binary
operations, so it is independent of scalar labels. -/
structure CircuitShape (σ : Type*) (s : ℕ) where
  registers : ℕ
  program : Program Unit σ registers
  output : Fin registers
  cost_le : program.cost ≤ s

/-- Polynomial map on the scalar labels of the registers of this shape. Coordinates corresponding
to variable inputs and arithmetic gates do not affect the map. -/
def circuitShapeCoordinates (K : Type*) [Field K] {s : ℕ} (d : ℕ) (q : CircuitShape σ s)
    (i : DegreeMonomial σ d) : MvPolynomial (Fin q.registers) K :=
  degreeCoefficientVector d (registerPolynomial (labelProgram q.program X) q.output) i

private theorem aeval_circuitShapeCoordinates {K L : Type*} [Field K] [Field L] [Algebra K L]
    {s : ℕ} (d : ℕ) (q : CircuitShape σ s) (a : Fin q.registers → L)
    (i : DegreeMonomial σ d) :
    aeval a (circuitShapeCoordinates K d q i) =
      degreeCoefficientVector d (registerPolynomial (labelProgram q.program a) q.output) i := by
  let h : MvPolynomial (Fin q.registers) K →+* L := (aeval a).toRingHom
  have hm := map_labelProgram_register h q.program X q.output
  have ha : h ∘ X = a := _root_.funext fun j ↦ aeval_X a j
  rw [ha] at hm
  simpa only [circuitShapeCoordinates, degreeCoefficientVector, coeff_map, h, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    using congrArg (fun f : MvPolynomial σ L ↦ f.coeff i.val) hm

/-- The union of parametrized circuit-shape images is exactly the family of degree-component
outputs, in any extension field. -/
theorem mem_circuitCoefficientVectors_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {d s : ℕ} {v : DegreeMonomial σ d → L} :
    v ∈ circuitCoefficientVectors L σ d s ↔
      ∃ (q : CircuitShape σ s) (a : Fin q.registers → L),
        (fun i ↦ aeval a (circuitShapeCoordinates K d q i)) = v := by
  constructor
  · rintro ⟨r, p, o, hp, rfl⟩
    obtain ⟨q, a, rfl⟩ := exists_labelProgram p
    let shape : CircuitShape σ s := ⟨r, q, o, (labelProgram_cost q a) ▸ hp⟩
    exact ⟨shape, a, _root_.funext (aeval_circuitShapeCoordinates (K := K) d shape a)⟩
  · rintro ⟨q, a, rfl⟩
    refine ⟨q.registers, labelProgram q.program a, q.output,
      (labelProgram_cost q.program a).trans_le q.cost_le, ?_⟩
    exact (_root_.funext (aeval_circuitShapeCoordinates (K := K) d q a)).symm

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ParseTable
section
/-! # Integral graded parse tables for homogeneous circuit outputs

Each node of an ordered parse chooses a variable at a leaf or an ordered pair of slots at
a product. Natural index `k` in `parseForm` denotes homogeneous degree `k + 1`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MvPolynomial
open scoped Classical

noncomputable section

/-- A leaf weight or a product weight indexed by the parent slot, degree, split, and child slots. -/
abbrev ParseParameter (n : ℕ) (G σ : Type*) := (G × σ) ⊕ (G × Fin (n+1) × Fin (n+1) × G × G)

variable {n : ℕ} {G σ R S : Type*} [Fintype G] [Fintype σ] [CommSemiring R] [CommSemiring S]

/-- The form of degree `k+1` in the designated slot. At degrees up to `n` all degree and split
indices lie in the parameter format without wrapping. -/
def parseForm (x : ParseParameter n G σ → R) : ℕ → G → MvPolynomial σ R
  | 0, g => ∑ i, C (x (.inl (g,i))) * X i
  | k + 1, g => ∑ q : Fin (k+1) × G × G,
      C (x (.inr (g, Fin.ofNat (n+1) k, Fin.ofNat (n+1) q.1.val, q.2.1, q.2.2))) *
        parseForm x q.1.val q.2.1 * parseForm x (k-q.1.val) q.2.2
termination_by k _ => k
decreasing_by all_goals have := q.1.isLt; omega

theorem parseForm_zero (x : ParseParameter n G σ → R) (g : G) :
    parseForm x 0 g = ∑ i, C (x (.inl (g,i))) * X i := by rw [parseForm]

theorem parseForm_succ (x : ParseParameter n G σ → R) (k : ℕ) (g : G) :
    parseForm x (k+1) g = ∑ q : Fin (k+1) × G × G,
      C (x (.inr (g, Fin.ofNat (n+1) k, Fin.ofNat (n+1) q.1.val, q.2.1, q.2.2))) *
        parseForm x q.1.val q.2.1 * parseForm x (k-q.1.val) q.2.2 := by rw [parseForm]

/-- The universal parse polynomial specializes over every coefficient semiring. -/
theorem map_parseForm (f : R →+* S) (x : ParseParameter n G σ → R) (k : ℕ) (g : G) :
    map f (parseForm x k g) = parseForm (f ∘ x) k g := by
  induction k using Nat.strong_induction_on generalizing g with
  | ind k ih =>
    cases k with
    | zero => simp only [parseForm_zero, map_sum, map_mul, map_C, map_X, Function.comp_apply]
    | succ k =>
      rw [parseForm_succ, parseForm_succ, map_sum]
      apply Finset.sum_congr rfl
      intro q _
      simp only [map_mul, map_C, Function.comp_apply, ih _ q.1.isLt,
        ih _ (Nat.lt_succ_of_le (Nat.sub_le _ _))]

/-- The integral coordinate map in the full space of homogeneous degree-`n` coefficients. -/
def parseCoordinates (n : ℕ) (g : G) (m : DegreeMonomial σ n) :
    MvPolynomial (ParseParameter n G σ) ℤ :=
  (parseForm (X : ParseParameter n G σ → MvPolynomial _ ℤ) (n - 1) g).coeff m.val

theorem eval₂_parseCoordinates {R : Type*} [CommRing R] (g : G) (m : DegreeMonomial σ n)
    (x : ParseParameter n G σ → R) :
    eval₂ (Int.castRingHom R) x (parseCoordinates n g m) = (parseForm x (n - 1) g).coeff m.val := by
  let f := eval₂Hom (Int.castRingHom R) x
  have hx : f ∘ (X : ParseParameter n G σ → MvPolynomial _ ℤ) = x := by
    funext j
    exact eval₂_X _ _ j
  have h := map_parseForm f (X : ParseParameter n G σ → MvPolynomial _ ℤ) (n - 1) g
  rw [hx] at h
  exact (coeff_map f _ _).symm.trans (congrArg (fun p : MvPolynomial σ R ↦ p.coeff m.val) h)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BorderCircuitTransport
section
/-! # Scalar extension for degree-component border circuits -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MvPolynomial

private theorem circuitCoefficientVectors_eq_image (K L σ : Type*) [Field K] [Field L] [Algebra K L]
    (d s : ℕ) :
    circuitCoefficientVectors L σ d s = polynomialFamilyImage L (@circuitShapeCoordinates σ K _ s d) := by
  ext v
  exact mem_circuitCoefficientVectors_iff (K := K)

/-- Over an infinite ground field, testing membership in the Zariski closure of bounded-size
degree-component circuit outputs gives the same answer after any field extension. -/
theorem circuitClosure_map_iff {K L σ : Type*} [Field K] [Field L] [Algebra K L] [Infinite K]
    (d s : ℕ) (f : MvPolynomial σ K) :
    (degreeCoefficientVector d (MvPolynomial.map (algebraMap K L) f) ∈
      zeroLocus L (vanishingIdeal L (circuitCoefficientVectors L σ d s))) ↔
    (degreeCoefficientVector d f ∈ zeroLocus K (vanishingIdeal K (circuitCoefficientVectors K σ d s))) := by
  have hmap : degreeCoefficientVector d (MvPolynomial.map (algebraMap K L) f) =
      algebraMap K L ∘ degreeCoefficientVector d f := by
    funext m
    exact coeff_map _ _ _
  rw [hmap, circuitCoefficientVectors_eq_image K L, circuitCoefficientVectors_eq_image K K]
  exact mem_polynomialFamilyClosure_baseChange_iff L _ _

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BorderCharacteristic
section
/-!
# Characteristic invariance of degree-component border circuit size

For a polynomial with integer coefficients, the border complexity of its image in a field
depends only on the characteristic. The common comparison field is the algebraic closure of
the prime field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MvPolynomial

/-- Extending the coefficient field preserves degree-component border size. -/
theorem degreeBorderSizeAtMost_map_iff {P F σ : Type*} [Field P] [Field F]
    [Algebra P F] (d s : ℕ) (f : MvPolynomial σ P) :
    DegreeBorderSizeAtMost d s (MvPolynomial.map (algebraMap P F) f) ↔
      DegreeBorderSizeAtMost d s f := by
  let : Algebra P (AlgebraicClosure F) :=
    ((algebraMap F (AlgebraicClosure F)).comp (algebraMap P F)).toAlgebra
  let e : AlgebraicClosure P →ₐ[P] AlgebraicClosure F := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure P) (AlgebraicClosure F) := e.toRingHom.toAlgebra
  have h := circuitClosure_map_iff (K := AlgebraicClosure P) (L := AlgebraicClosure F) d s
    (MvPolynomial.map (algebraMap P (AlgebraicClosure P)) f)
  unfold DegreeBorderSizeAtMost
  simp only [MvPolynomial.map_map] at h ⊢
  convert h using 3
  congr 2
  ext a
  exact (e.commutes a).symm

private theorem map_intCast_atMost_iff {σ : Type*} (d s : ℕ) (f : MvPolynomial σ ℤ)
    (P E : Type*) [Field P] [Field E] [Algebra P E] :
    DegreeBorderSizeAtMost d s (MvPolynomial.map (Int.castRingHom E) f) ↔
    DegreeBorderSizeAtMost d s (MvPolynomial.map (Int.castRingHom P) f) := by
  have h := degreeBorderSizeAtMost_map_iff (F := E) d s (MvPolynomial.map (Int.castRingHom P) f)
  rwa [MvPolynomial.map_map, show (algebraMap P E).comp (Int.castRingHom P) =
    Int.castRingHom E from Subsingleton.elim _ _] at h

/-- The border complexity of an integer polynomial agrees over all fields of a fixed
characteristic, including characteristic zero. -/
theorem degreeBorderSize_eq_of_charP (F G : Type*) [Field F] [Field G] (p : ℕ)
    [CharP F p] [CharP G p] {σ : Type*} (d : ℕ) (f : MvPolynomial σ ℤ) :
    degreeBorderSize d (MvPolynomial.map (Int.castRingHom F) f) =
      degreeBorderSize d (MvPolynomial.map (Int.castRingHom G) f) := by
  have equiv (s : ℕ) :
      DegreeBorderSizeAtMost d s (MvPolynomial.map (Int.castRingHom F) f) ↔
      DegreeBorderSizeAtMost d s (MvPolynomial.map (Int.castRingHom G) f) := by
    have compare (P : Type) [Field P] [Algebra P F] [Algebra P G] :=
      (map_intCast_atMost_iff d s f P F).trans (map_intCast_atMost_iff d s f P G).symm
    rcases CharP.char_is_prime_or_zero F p with hp | rfl
    · let : Fact p.Prime := ⟨hp⟩
      let := ZMod.algebra F p
      let := ZMod.algebra G p
      exact compare (ZMod p)
    · let : CharZero F := (CharP.charP_zero_iff_charZero F).mp inferInstance
      let : CharZero G := (CharP.charP_zero_iff_charZero G).mp inferInstance
      exact compare ℚ
  apply le_antisymm <;> apply (degreeBorderSize_le_iff ..).mpr
  · exact (equiv _).mpr ((degreeBorderSize_le_iff ..).mp le_rfl)
  · exact (equiv _).mp ((degreeBorderSize_le_iff ..).mp le_rfl)

end SpectralBooks
end LinearAlgebra
end OAI
end
end
end

-- PART OAI.SpectralParts.P22
section


-- MODULE OAI.Fused.B0172
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarPortRotation
section
/-! # Balanced separators for spherical port graphs

Turning around each vertex gives a permutation of the darts. Crossing an edge
and turning once gives the face permutation. This realizes a port graph as a
finite rotation system so that the planar separator theorem applies.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

open HyperbolicObstruction.PictureSwitch
open SpectralBooks.PlanarPatch

variable {V E : Type*} (G : PortGraph V E)

/-- The cyclic successor on ports has exactly one cycle at each nonisolated vertex. -/
structure Rotation where
  turn : Equiv.Perm (E × Bool)
  sameCycle : ∀ a b, turn.SameCycle a b ↔ G.vertex a.1 a.2 = G.vertex b.1 b.2

/-- Switch to the port at the other end of this edge. -/
def cross : Equiv.Perm (E × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv := by rintro ⟨e, b⟩; cases b <;> rfl
  right_inv := by rintro ⟨e, b⟩; cases b <;> rfl

theorem cross_sq : (cross (E := E)) * cross = 1 := by
  apply Equiv.ext
  rintro ⟨e, b⟩
  cases b <;> rfl

namespace Rotation

variable {G} (ρ : G.Rotation)

/-- The boundary permutation of an oriented ribbon graph turns immediately
after crossing the edge. -/
def picture : PictureMap (E × Bool) where
  face := ρ.turn * cross
  edge := cross
  edge_sq := cross_sq
  edge_ne := by
    rintro ⟨e, b⟩ h
    have := congrArg Prod.snd h
    cases b <;> contradiction

@[simp] theorem picture_vertex : ρ.picture.vertex = ρ.turn := by
  change (ρ.turn * cross) * cross = ρ.turn
  rw [mul_assoc, cross_sq, mul_one]

/-- Map each vertex to its literal dart cycle. All vertices are incident when
a connected graph has more than one vertex. -/
noncomputable def vertexCycle (hp : ∀ v, Nonempty (G.Port v)) (v : V) : ρ.picture.GraphVertex :=
  ρ.picture.vertexClass (Classical.choice (hp v)).val

@[simp] theorem vertexCycle_port (hp : ∀ v, Nonempty (G.Port v)) (p : E × Bool) :
    ρ.vertexCycle hp (G.vertex p.1 p.2) = ρ.picture.vertexClass p := by
  apply (ρ.picture.vertexClass_eq_iff _ _).mpr
  rw [ρ.picture_vertex, ρ.sameCycle]
  exact (Classical.choice (hp _)).property

theorem vertexCycle_injective (hp : ∀ v, Nonempty (G.Port v)) :
    Function.Injective (ρ.vertexCycle hp) := by
  intro v w h
  have h' := (ρ.picture.vertexClass_eq_iff _ _).mp h
  rw [ρ.picture_vertex, ρ.sameCycle] at h'
  exact (Classical.choice (hp v)).property.symm.trans (h'.trans (Classical.choice (hp w)).property)

/-- Parallel edges retain their darts, and loops induce no simple adjacency. -/
noncomputable def graphHom (hp : ∀ v, Nonempty (G.Port v)) :
    underlying G.tail G.head →g ρ.picture.underlyingGraph where
  toFun := ρ.vertexCycle hp
  map_rel' := by
    rintro v w ⟨hne, e, he⟩
    refine ⟨(ρ.vertexCycle_injective hp).ne hne, ?_⟩
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(e, false), (ρ.vertexCycle_port hp (e, false)).symm,
        (ρ.vertexCycle_port hp (e, true)).symm⟩
    · exact ⟨(e, true), (ρ.vertexCycle_port hp (e, true)).symm,
        (ρ.vertexCycle_port hp (e, false)).symm⟩

theorem ports_nonempty [Nontrivial V] (hc : (underlying G.tail G.head).Preconnected) (v : V) :
    Nonempty (G.Port v) := by
  obtain ⟨w, _, e, he⟩ := hc.exists_adj_of_nontrivial v
  rcases he with ⟨hh, _⟩ | ⟨_, hh⟩
  · exact ⟨(e, false), hh⟩
  · exact ⟨(e, true), hh⟩

variable [DecidableEq E] [Fintype E] [DecidableEq V]

/-- The hereditary separator bound follows from genus zero of the rotation
system. The subsingleton case also includes the isolated root with no darts. -/
theorem balancedSeparators (hc : (underlying G.tail G.head).Connected)
    (hg : ρ.picture.GenusZero) (S : Finset V) :
    BalancedSeparators (underlying G.tail G.head) S 11 := by
  classical
  intro T _ hn
  cases subsingleton_or_nontrivial V with
  | inl h =>
    refine ⟨T, Finset.Subset.refl _, ∅, ?_, ?_, ?_⟩
    · rw [Finset.sdiff_self]
      exact ⟨by simp, by simp, by simp, by simp, by simp⟩
    · have hcard : T.card = 1 := by
        have hle := Finset.card_le_one_of_subsingleton T
        have hpos := Finset.card_pos.mpr hn
        omega
      rw [hcard]
      norm_num
    · simp
  | inr h =>
    let hp := ports_nonempty hc.preconnected
    obtain ⟨D, hD, hcost, hparts⟩ := HyperbolicObstruction.PlanarRecursion.component_separator_pullback
      _ _ (ρ.graphHom hp) (ρ.vertexCycle_injective hp) 11 (ρ.picture.genusZero_component_separator hg) T
    obtain ⟨blocks, hblocks⟩ := componentPieces_exists (underlying G.tail G.head) (T \ D)
    refine ⟨D, hD, blocks, hblocks, ?_, ?_⟩
    · calc
        (D.card : ℝ) ≤ 11 * (Nat.sqrt T.card : ℝ) := by exact_mod_cast hcost
        _ ≤ 11 * Real.sqrt T.card := by gcongr; exact Real.nat_sqrt_le_real_sqrt
    · intro P hP
      have hp := hblocks.subset P hP
      have hh := hparts P (hp.trans Finset.sdiff_subset)
        (Finset.disjoint_left.mpr fun v hv => (Finset.mem_sdiff.mp (hp hv)).2) (hblocks.connected P hP).preconnected
      omega

end Rotation
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarPortEuler
section
/-!
# Euler's test on the port graph

For a connected rotation system with edges, its vertex cycles are the
graph vertices, and its darts give two representatives of each edge. The
count of certified face minima therefore gives the exact graph-level Euler
test. For the isolated vertex, the convention of one exterior face is used.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

variable {V E : Type*} (G : PortGraph V E)

theorem port_eq_of_number_eq (num : (v : V) → G.Port v ↪ Fin 4)
    {v w : V} (p : G.Port v) (q : G.Port w) (hv : v = w)
    (hn : num v p = num w q) : p.val = q.val := by
  subst w
  exact congrArg Subtype.val ((num v).injective hn)

/-- Name a port by the name of its incident vertex followed by its number
there. Injectivity holds for the two distinct ports of a loop as well. -/
def namedPortKey (key : V ↪ ℕ) (num : (v : V) → G.Port v ↪ Fin 4) :
    (E × Bool) ↪ (ℕ ×ₗ Fin 4) where
  toFun d := toLex (key (G.vertex d.1 d.2), num _ ⟨d, rfl⟩)
  inj' := by
    intro a b h
    have h₁ := congrArg (fun k : ℕ ×ₗ Fin 4 => (ofLex k).1) h
    have h₂ := congrArg (fun k : ℕ ×ₗ Fin 4 => (ofLex k).2) h
    exact port_eq_of_number_eq G num ⟨a, rfl⟩ ⟨b, rfl⟩ (key.injective h₁) h₂

/-- The exact port order used to identify the least port on a face. -/
@[instance_reducible] def namedPortOrder (key : V ↪ ℕ) (num : (v : V) → G.Port v ↪ Fin 4) : LinearOrder (E × Bool) :=
  LinearOrder.lift' (G.namedPortKey key num) (G.namedPortKey key num).injective

theorem namedPortOrder_lt (key : V ↪ ℕ) (num : (v : V) → G.Port v ↪ Fin 4) (a b : E × Bool) :
    letI := G.namedPortOrder key num
    a < b ↔ key (G.vertex a.1 a.2) < key (G.vertex b.1 b.2) ∨
      (key (G.vertex a.1 a.2) = key (G.vertex b.1 b.2) ∧ num _ ⟨a, rfl⟩ < num _ ⟨b, rfl⟩) :=
  Prod.Lex.toLex_lt_toLex

namespace Rotation

open Equiv HyperbolicObstruction.PictureSwitch PlanarPatch

variable {G} (ρ : G.Rotation)

theorem nonempty_ports_of_connected [Nonempty E] (hc : (underlying G.tail G.head).Connected)
    (v : V) : Nonempty (G.Port v) := by
  cases subsingleton_or_nontrivial V with
  | inl h => exact ⟨(Classical.choice ‹Nonempty E›, false), Subsingleton.elim _ _⟩
  | inr h => exact ports_nonempty hc.preconnected v

variable [DecidableEq E] [Fintype E]

omit [DecidableEq E] [Fintype E] in
/-- Every vertex-cycle in the picture is the cycle of an original vertex. -/
theorem vertexCycle_bijective (hp : ∀ v, Nonempty (G.Port v)) :
    Function.Bijective (ρ.vertexCycle hp) := by
  refine ⟨ρ.vertexCycle_injective hp, ?_⟩
  intro a
  induction a using Quotient.inductionOn with
  | h p => exact ⟨G.vertex p.1 p.2, ρ.vertexCycle_port hp p⟩

omit [DecidableEq E] in
/-- All the darts of a connected graph with edges belong to a single
component of the picture. -/
theorem picture_component_card [Nonempty E] (hc : (underlying G.tail G.head).Connected) :
    Nat.card (Quotient ρ.picture.components) = 1 := by
  let hp := nonempty_ports_of_connected hc
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩, ⟨Quotient.mk _ (Classical.choice ‹Nonempty E›, false)⟩⟩
  intro a b
  induction a,b using Quotient.inductionOn₂ with
  | h p q =>
    apply Quotient.sound
    apply (ρ.picture.underlying_reachable_iff p q).mp
    have h := (hc (G.vertex p.1 p.2) (G.vertex q.1 q.2)).map (ρ.graphHom hp)
    change ρ.picture.underlyingGraph.Reachable (ρ.vertexCycle hp (G.vertex p.1 p.2))
      (ρ.vertexCycle hp (G.vertex q.1 q.2)) at h
    simpa only [vertexCycle_port] using h

variable [Fintype V]

/-- The vertex term in the side-pairing Euler formula is the graph's actual
vertex count when every vertex is incident to a port. -/
theorem picture_vertex_count (hp : ∀ v, Nonempty (G.Port v)) :
    cycles ρ.picture.vertex = (Fintype.card V : ℤ) := by
  rw [cycles_eq_card_classes]
  have he := Nat.card_congr (Equiv.ofBijective (ρ.vertexCycle hp) (ρ.vertexCycle_bijective hp))
  exact_mod_cast he.symm.trans Nat.card_eq_fintype_card

omit [DecidableEq E] [Fintype E] in
private theorem isolated_vertex_card [IsEmpty E] (hc : (underlying G.tail G.head).Connected) :
    Fintype.card V = 1 := by
  have hg : underlying G.tail G.head = ⊥ := by
    ext v w
    simp [underlying]
  rw [hg] at hc
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_eq_one_iff_unique.mpr (SimpleGraph.connected_bot_iff.mp hc)

omit [Fintype V] in
private theorem picture_genusZero_of_no_edges [IsEmpty E] : ρ.picture.GenusZero := by
  simp [PictureMap.GenusZero, PictureMap.euler, cycles_eq_card_classes]

/-- With the manuscript's single-face convention on the isolated vertex, the
reported graph counts test precisely genus zero of the connected rotation system. -/
theorem certifiedEuler_iff_genusZero [LinearOrder (E × Bool)]
    (hc : (underlying G.tail G.head).Connected) {record : (E × Bool) → (E × Bool) × ℕ}
    (h : PlanarFace.Valid ρ.picture.face record) :
    (Fintype.card V : ℤ) - Fintype.card E + PlanarFace.faceCount record = 2 ↔ ρ.picture.GenusZero := by
  cases isEmpty_or_nonempty E with
  | inl hE =>
    rw [isolated_vertex_card hc]
    simp [PlanarFace.faceCount_dartless, ρ.picture_genusZero_of_no_edges]
  | inr hE =>
    have hcounts := ρ.picture_vertex_count (nonempty_ports_of_connected hc)
    have hfaces := PlanarFace.faceCount_eq_cycles h
    rw [hfaces, ← hcounts, PictureMap.GenusZero, PictureMap.euler, ρ.picture_component_card hc]
    simp only [cycles_eq_card_classes, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    omega

end Rotation
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarNumberedRotation
section
/-! # The rotation obtained by reading port numbers cyclically -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {V E : Type*} [DecidableEq V] [Fintype E] (G : PortGraph V E)

/-- The ports at each vertex are numbered consecutively, starting from zero. -/
abbrev Numbering := (v : V) → G.Port v ≃ Fin (Fintype.card (G.Port v))

namespace Numbering

variable {G} (num : G.Numbering)

/-- The next local port number, with wrapping at the last port. -/
def successor (v : V) : Perm (G.Port v) := (num v).symm.permCongr (finRotate _)

def groupPorts : (Σ v, G.Port v) ≃ E × Bool :=
  Equiv.sigmaFiberEquiv (fun p : E × Bool => G.vertex p.1 p.2)

/-- Apply the cyclic successor in the appropriate vertex fiber. -/
def turn : Perm (E × Bool) :=
  (groupPorts (G := G)).permCongr (Equiv.sigmaCongrRight num.successor)

theorem turn_port {v : V} (p : G.Port v) : num.turn p.val = (num.successor v p).val := by
  rcases p with ⟨p, rfl⟩
  rfl

theorem finRotate_sameCycle {n : ℕ} (a b : Fin n) : (finRotate n).SameCycle a b := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    cases n with
    | zero => exact (show a = b by apply Fin.ext; omega).sameCycle _
    | succ n => exact isCycle_finRotate.sameCycle (by simp) (by simp)

/-- The cyclic order obtained from port numbers has precisely the vertex fibers as cycles. -/
def rotation : G.Rotation where
  turn := num.turn
  sameCycle := by
    intro a b
    constructor
    · intro h
      apply sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm V))
        (j := fun p => G.vertex p.1 p.2) ?_ h)
      intro p
      have ht := num.turn_port (⟨p, rfl⟩ : G.Port (G.vertex p.1 p.2))
      change G.vertex (num.turn p).1 (num.turn p).2 = G.vertex p.1 p.2
      rw [ht]
      exact (num.successor _ ⟨p, rfl⟩).property
    · intro h
      let v := G.vertex a.1 a.2
      let f : Fin (Fintype.card (G.Port v)) → E × Bool := fun i => ((num v).symm i).val
      have hh : ∀ i, f (finRotate _ i) = num.turn (f i) := by
        intro i
        rw [show num.turn (f i) = _ from num.turn_port ((num v).symm i)]
        simp [f, successor]
      have t := semiconj_perm_sameCycle hh
        (finRotate_sameCycle (num v ⟨a, rfl⟩) (num v ⟨b, h.symm⟩))
      simpa [f] using t

end Numbering
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarCanonicalPartition
section
/-! # Canonical small-boundary patch partitions of spherical port graphs -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

universe u v

/-- There is a uniform size bound for a nonempty connected candidate in every
nonempty induced subgraph of a spherical port graph of maximum degree four. -/
theorem uniform_spherical_candidates (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (V : Type u) (E : Type v) [DecidableEq V] [DecidableEq E] [Fintype E]
      (G : PortGraph V E) (ρ : G.Rotation), (underlying G.tail G.head).Connected →
      ρ.picture.GenusZero → (∀ v, Fintype.card (G.Port v) ≤ 4) →
      ∀ R : Finset V, R.Nonempty → ∃ P, Candidate G.tail G.head K ε R P := by
  have hδ : 0 < ε / (4 + ε) := by positivity
  obtain ⟨K, split⟩ := exists_smallPieces_of_balancedSeparators.{u} 11 _ (by norm_num) hδ
  refine ⟨K, ?_⟩
  intro V E _ _ _ G ρ hc hg hdeg R hR
  obtain ⟨D, hDR, blocks, hb, hsize, hcost⟩ := split V _ R (ρ.balancedSeparators hc hg R)
  have hcover : blocks.biUnion id = R \ D := by
    ext x
    exact Finset.mem_biUnion.trans ⟨fun ⟨P, hP, hx⟩ => hb.subset P hP hx, hb.cover x⟩
  obtain ⟨hsurv, hbudget⟩ := budget_of_deletion_fraction hR hDR hε.le hcost
  obtain ⟨P, _, hP⟩ := exists_candidate_of_deletions G.tail G.head R D blocks K ε hsurv
    hcover hb.disjoint (fun P hP => edgeClosed_of_adj _ _ _ _ (hb.closed P hP))
    (fun P hP => ⟨Finset.nonempty_coe_sort.mp (hb.connected P hP).nonempty, hb.connected P hP, hsize P hP⟩)
    (fun v _ => (card_incidentEdges_le_ports G v).trans (hdeg v)) hbudget
  exact ⟨P, hP⟩

/-- The canonical patch families on a spherical map partition its vertices,
cut at most `ε |V|` edge identifiers, and have uniquely accepted removal
records. The cutoff is fixed before the map or its vertex bound is given. -/
theorem uniform_spherical_patch_partition (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (V : Type u) (E : Type v) [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
      (G : PortGraph V E) (ρ : G.Rotation), (underlying G.tail G.head).Connected →
      ρ.picture.GenusZero → (∀ v, Fintype.card (G.Port v) ≤ 4) →
      ∀ (key : V ↪ ℕ) (N : ℕ), Fintype.card V ≤ N →
        let vertices : Finset V := Finset.univ
        let blocks := canonicalBlocks key G.tail G.head K ε vertices N
        blocks.biUnion id = vertices ∧ (↑blocks : Set (Finset V)).PairwiseDisjoint id ∧
        (∀ P ∈ blocks, P.Nonempty ∧ Connected G.tail G.head P ∧ P.card ≤ K) ∧
        ((crossing G.tail G.head vertices blocks).card : ℝ) ≤ ε * Fintype.card V ∧
        ∃! record : V → ℕ × ℕ, RecordsValid key (candidatesOn G.tail G.head K ε) vertices N record := by
  obtain ⟨K, hk⟩ := uniform_spherical_candidates.{u,v} ε hε
  refine ⟨K, ?_⟩
  intro V E _ _ _ _ G ρ hc hg hdeg key N hN
  let C := candidatesOn G.tail G.head K ε
  have hex := hk V E G ρ hc hg hdeg
  have hsound : ∀ ⦃R P⦄, P ∈ C R → P.Nonempty ∧ P ⊆ R :=
    fun _ _ h => ⟨(mem_candidatesOn.mp h).1, (mem_candidatesOn.mp h).2.1⟩
  have hnon : ∀ ⦃R⦄, R.Nonempty → (C R).Nonempty := by
    intro R hR
    obtain ⟨P, hp⟩ := hex R hR
    exact ⟨P, mem_candidatesOn.mpr hp⟩
  have hn : (Finset.univ : Finset V).card ≤ N := by simpa using hN
  obtain ⟨cover, disj, sizes, bound⟩ :=
    (canonical_peeling key G.tail G.head K ε Finset.univ (fun R _ => hex R) hn).partition
  obtain ⟨record, hrecord⟩ := exists_recordsValid key C hsound hnon hn
  refine ⟨cover, disj, sizes, by simpa using bound, record, hrecord, ?_⟩
  intro other hother
  exact funext fun v => recordsValid_unique key C hsound hnon hother hrecord v (Finset.mem_univ _)

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarFaceTotals
section
/-! # The root Euler test from local port counts

At a vertex each outgoing port contributes one wire, and each port reporting
itself as face minimum contributes one marked dart. The two subtree totals
aggregate these local contributions. A connected map whose root has no ports
uses the single exterior face.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : PortGraph V E) {r : V} {parent : V → V} {depth total : V → ℕ}

/-- The wire contribution counts only tail ports at this vertex. -/
def edgeWeight (v : V) : ℕ :=
  (univ.filter (fun p : G.Port v => p.val.2 = false)).card

theorem edgeTotal_root_eq (ht : SubtreeTotals r parent (edgeWeight G) total) :
    total r = Fintype.card E := by
  simp only [SubtreeTotals, edgeWeight, count_tail_ports] at ht
  exact rootTotal_eq_card_fibers (s := univ) (owner := G.tail) (parent := parent) ht

theorem edgeTotal_le_card (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent (edgeWeight G) total) (v : V) : total v ≤ Fintype.card E :=
  (subtreeTotal_le_root hd ht v).trans_eq (edgeTotal_root_eq G ht)

/-- The adjustment for a root of degree zero uses only its own port count. -/
def observedFaces (root : V) (rawFaces : ℕ) : ℕ :=
  if Fintype.card (G.Port root) = 0 then 1 else rawFaces

variable [LinearOrder (E × Bool)]

/-- The face contribution counts the ports reporting themselves as the minimum. -/
def faceWeight (record : E × Bool → (E × Bool) × ℕ) (v : V) : ℕ :=
  (univ.filter (fun p : G.Port v => (record p.val).1 = p.val)).card

/-- The raw face total counts each reported minimum once at its own vertex. -/
theorem rawFaceTotal_root_eq (record : E × Bool → (E × Bool) × ℕ)
    (ht : SubtreeTotals r parent (faceWeight G record) total) :
    total r = (univ.filter (fun d => (record d).1 = d)).card := by
  let _ : DecidableEq E := Classical.decEq E
  let marked := univ.filter (fun d => (record d).1 = d)
  have hweight (v : V) : faceWeight G record v =
      (marked.filter (fun p => G.vertex p.1 p.2 = v)).card := by
    rw [← count_marked_ports G marked v]
    apply congrArg card
    ext p
    simp [marked]
  calc
    total r = marked.card := rootTotal_eq_card_fibers (s := marked)
      (owner := fun p : E × Bool => G.vertex p.1 p.2) (parent := parent)
      (by simpa only [SubtreeTotals, hweight] using ht)
    _ = _ := congrArg card (by ext d; simp [marked])

theorem rawFaceTotal_le_card (record : E × Bool → (E × Bool) × ℕ)
    (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent (faceWeight G record) total) (v : V) :
    total v ≤ Fintype.card (E × Bool) :=
  (subtreeTotal_le_root hd ht v).trans ((rawFaceTotal_root_eq G record ht).le.trans (card_le_univ _))

/-- The root recovers precisely the face count including the isolated vertex. -/
theorem observedFaces_eq_faceCount (hc : (underlying G.tail G.head).Connected)
    {record : E × Bool → (E × Bool) × ℕ} (ht : SubtreeTotals r parent (faceWeight G record) total) :
    observedFaces G r (total r) = PlanarFace.faceCount record := by
  cases isEmpty_or_nonempty E with
  | inl hempty =>
    simp [observedFaces, PlanarFace.faceCount_dartless]
  | inr hne =>
    have := PortGraph.Rotation.nonempty_ports_of_connected hc r
    simp [observedFaces, PlanarFace.faceCount, rawFaceTotal_root_eq G record ht]

/-- Checking the three local aggregate records at the root implements the
integer Euler test on the rotation system. -/
theorem rootEuler_iff_genusZero [DecidableEq E] (ρ : G.Rotation)
    (hc : (underlying G.tail G.head).Connected) {record : E × Bool → (E × Bool) × ℕ}
    (hrec : PlanarFace.Valid ρ.picture.face record) {size edges faces : V → ℕ}
    (hs : SubtreeTotals r parent (fun _ => 1) size)
    (he : SubtreeTotals r parent (edgeWeight G) edges)
    (hf : SubtreeTotals r parent (faceWeight G record) faces) :
    (size r : ℤ) - edges r + observedFaces G r (faces r) = 2 ↔ ρ.picture.GenusZero := by
  rw [root_subtreeSize_eq_card hs, edgeTotal_root_eq G he, observedFaces_eq_faceCount G hc hf]
  exact ρ.certifiedEuler_iff_genusZero hc hrec

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap
section
/-! # The finite set of rooted, numbered spherical maps

A map includes the edge directions and the consecutive numbers of all ports.
A drawing supplies no extra data. The root and port numbers make the
isomorphism between any two named presentations unique.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph

variable {V E W D X Y : Type*}

/-- A connected, rooted, oriented multigraph with at most four numbered ports
at each vertex. The root supplies a vertex even when the graph has no edges. -/
structure RootedMap (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] where
  graph : PortGraph V E
  root : V
  num : graph.Numbering
  degree : ∀ v, Fintype.card (graph.Port v) ≤ 4
  connected : graph.ConnectedFrom root

namespace RootedMap

variable [Fintype V] [Fintype E] [DecidableEq V]
variable [Fintype W] [Fintype D] [DecidableEq W]
variable [Fintype X] [Fintype Y] [DecidableEq X]
variable (M : RootedMap V E) (H : RootedMap W D)

/-- The genus of the rotation determined by the numbering is zero. -/
def Spherical [DecidableEq E] : Prop := M.num.rotation.picture.GenusZero

/-- The root flag and port directions read in order of the port numbers. -/
def typeAt (v : V) : MapType where
  degree := ⟨_, Nat.lt_succ_of_le (M.degree v)⟩
  root := decide (v = M.root)
  direction i := ((M.num v).symm i).val.2

/-- Number of the given end of an oriented edge at its incident vertex. -/
def portNumber (e : E) (b : Bool) : ℕ := (M.num _ ⟨(e,b),rfl⟩).val

theorem portNumber_injective {e d : E} {b : Bool}
    (hv : M.graph.vertex e b = M.graph.vertex d b)
    (hn : M.portNumber e b = M.portNumber d b) : e = d := by
  have h := port_eq_of_number_eq' ⟨(e,b),rfl⟩ ⟨(d,b),rfl⟩ hv hn
  exact congrArg Prod.fst h
where
  port_eq_of_number_eq' {v w : V} (p : M.graph.Port v) (q : M.graph.Port w)
      (h : v = w) (hs : (M.num v p).val = (M.num w q).val) : p.val = q.val := by
    subst w
    exact congrArg Subtype.val ((M.num v).injective (Fin.ext hs))

/-- A named presentation satisfies the graph-level Euler test exactly when it
is spherical, including the convention at an isolated root. -/
theorem spherical_iff_euler [DecidableEq E] [LinearOrder (E × Bool)]
    {record : E × Bool → (E × Bool) × ℕ}
    (h : PlanarFace.Valid M.num.rotation.picture.face record) :
    M.Spherical ↔ (Fintype.card V : ℤ) - Fintype.card E + PlanarFace.faceCount record = 2 :=
  (M.num.rotation.certifiedEuler_iff_genusZero
    (PlanarPatch.underlying_connected_of_connectedFrom _ _ M.connected) h).symm

/-- A map isomorphism preserves the root, orientation, and each port number. -/
@[ext] structure Iso where
  vertex : V ≃ W
  edge : E ≃ D
  incidence : ∀ e b, vertex (M.graph.vertex e b) = H.graph.vertex (edge e) b
  root : vertex M.root = H.root
  number : ∀ e b, M.portNumber e b = H.portNumber (edge e) b

namespace Iso

variable {M H} {T : RootedMap X Y}

def refl (M : RootedMap V E) : Iso M M :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

def symm (f : Iso M H) : Iso H M where
  vertex := f.vertex.symm
  edge := f.edge.symm
  incidence e b := by
    apply f.vertex.injective
    simpa using (f.incidence (f.edge.symm e) b).symm
  root := f.vertex.symm_apply_eq.mpr f.root.symm
  number e b := by simpa using (f.number (f.edge.symm e) b).symm

def trans (f : Iso M H) (g : Iso H T) : Iso M T where
  vertex := f.vertex.trans g.vertex
  edge := f.edge.trans g.edge
  incidence e b := (congrArg g.vertex (f.incidence e b)).trans (g.incidence _ _)
  root := (congrArg g.vertex f.root).trans g.root
  number e b := (f.number e b).trans (g.number _ _)

/-- The isomorphism supplies the incidence-by-incidence covering used in
the pinning argument. -/
def covering (f : Iso M H) : Covering M.graph H.graph where
  vertexName := f.vertex
  edgeName := f.edge
  incidence := f.incidence
  lift d b v hv := by
    refine ⟨f.edge.symm d, ⟨f.vertex.injective ?_, f.edge.apply_symm_apply _⟩, ?_⟩
    · simpa [f.incidence] using hv.symm
    · exact fun e he => f.edge.eq_symm_apply.mpr he.2

/-- Pinning identifies even parallel edges and the separate ports of loops. -/
instance : Subsingleton (Iso M H) where
  allEq f g := by
    obtain ⟨hv,he⟩ := f.covering.names_unique g.covering H.portNumber
      (fun _ _ _ => H.portNumber_injective) (fun e b => (f.number e b).symm.trans (g.number e b))
      M.connected (f.root.trans g.root.symm)
    exact Iso.ext (Equiv.ext (congrFun hv)) (Equiv.ext (congrFun he))

/-- A consistent covering preserving the numbered ports, with exactly one
preimage of the root, identifies the two maps. -/
def ofCovering (f : Covering M.graph H.graph) (root : f.vertexName M.root = H.root)
    (pinned : ∃! v, f.vertexName v = H.root)
    (number : ∀ e b, M.portNumber e b = H.portNumber (f.edgeName e) b) :
    Iso M H :=
  let h := f.bijective_names H.connected pinned
  ⟨Equiv.ofBijective _ h.1, Equiv.ofBijective _ h.2, f.incidence, root, number⟩

end Iso

private instance : Finite (PortGraph V E) :=
  Finite.of_injective (fun G : PortGraph V E => (G.tail, G.head)) (by
    rintro ⟨_,_⟩ ⟨_,_⟩ h
    simpa using h)

instance : Finite (RootedMap V E) :=
  Finite.of_injective (fun M : RootedMap V E => (⟨M.graph, (M.root, M.num)⟩ :
    Σ G : PortGraph V E, V × G.Numbering)) (by
      rintro ⟨G,r,n,d,c⟩ ⟨G',r',n',d',c'⟩ h
      cases h
      rfl)

end RootedMap

/-- A representative with finite integer vertex and edge names. Both
cardinalities are bounded because each edge uses two ports. -/
structure MapRep (N : ℕ) where
  vertexCount : Fin (N+1)
  edgeCount : Fin (2*N+1)
  map : RootedMap (Fin vertexCount.val) (Fin edgeCount.val)
  spherical : map.Spherical

namespace MapRep

variable {N : ℕ}

instance : Finite (MapRep N) :=
  Finite.of_injective (fun M : MapRep N => (⟨M.vertexCount, M.edgeCount, M.map⟩ :
    Σ n : Fin (N+1), Σ e : Fin (2*N+1), RootedMap (Fin n.val) (Fin e.val))) (by
      rintro ⟨v,e,m,h⟩ ⟨v',e',m',h'⟩ h
      cases h
      rfl)

def isoSetoid (N : ℕ) : Setoid (MapRep N) where
  r M H := Nonempty (RootedMap.Iso M.map H.map)
  iseqv := ⟨fun M => ⟨.refl M.map⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

end MapRep

/-- The manuscript's finite set `𝓜_N` of spherical maps up to isomorphism. -/
abbrev MapClass (N : ℕ) := Quotient (MapRep.isoSetoid N)

namespace MapClass

variable {N : ℕ}

noncomputable instance : Fintype (MapClass N) := Fintype.ofFinite _

/-- Equality of map classes is equivalent to an incidence-, numbering-, and
root-preserving isomorphism of their representatives. -/
theorem eq_iff_iso (M H : MapRep N) :
    (Quotient.mk (MapRep.isoSetoid N) M = Quotient.mk _ H) ↔ Nonempty (RootedMap.Iso M.map H.map) :=
  Quotient.eq

end MapClass
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPin.GridPinGeometry
section
/-! # The rooted rectangular grid with numbered ports

Horizontal edges point to the right, and vertical edges point down. At a
crossing the ports appear in left, top, right, bottom order. Each end of
a line has a single port.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace GridPin

open PortGraph

abbrev Vertex (m n : ℕ) := (Fin m × Bool) ⊕ ((Fin n × Bool) ⊕ (Fin m × Fin n))
abbrev Edge (m n : ℕ) := (Fin m × Fin (n+1)) ⊕ (Fin n × Fin (m+1))

variable {m n : ℕ}

abbrev rowEnd (i : Fin m) (b : Bool) : Vertex m n := Sum.inl (i,b)
abbrev colEnd (j : Fin n) (b : Bool) : Vertex m n := Sum.inr (Sum.inl (j,b))
abbrev cell (i : Fin m) (j : Fin n) : Vertex m n := Sum.inr (Sum.inr (i,j))
abbrev hor (i : Fin m) (k : Fin (n+1)) : Edge m n := Sum.inl (i,k)
abbrev ver (j : Fin n) (k : Fin (m+1)) : Edge m n := Sum.inr (j,k)

def graph (m n : ℕ) : PortGraph (Vertex m n) (Edge m n) where
  tail := Sum.elim (fun (i,k) => Fin.cases (rowEnd i false) (cell i) k)
    (fun (j,k) => Fin.cases (colEnd j false) (fun i => cell i j) k)
  head := Sum.elim (fun (i,k) => Fin.lastCases (rowEnd i true) (cell i) k)
    (fun (j,k) => Fin.lastCases (colEnd j true) (fun i => cell i j) k)

abbrev arity : Vertex m n → ℕ
  | .inl _ | .inr (.inl _) => 1
  | .inr (.inr _) => 4

def dart : (v : Vertex m n) → Fin (arity v) → Edge m n × Bool
  | .inl (i,false), _ => (hor i 0,false)
  | .inl (i,true), _ => (hor i (Fin.last n),true)
  | .inr (.inl (j,false)), _ => (ver j 0,false)
  | .inr (.inl (j,true)), _ => (ver j (Fin.last m),true)
  | .inr (.inr (i,j)), r => ![(hor i j.castSucc,true), (ver j i.castSucc,true),
                                (hor i j.succ,false), (ver j i.succ,false)] r

theorem dart_incident (v : Vertex m n) (r : Fin (arity v)) :
    (graph m n).vertex (dart v r).1 (dart v r).2 = v := by
  rcases v with ⟨i, _|_⟩ | (⟨j, _|_⟩ | ⟨i,j⟩)
  all_goals first | rfl | (change Fin 4 at r; fin_cases r <;> simp [dart, PortGraph.vertex, graph]) |
    simp [dart, PortGraph.vertex, graph]

theorem dart_injective (v : Vertex m n) : Function.Injective (dart v) := by
  rcases v with ⟨i,b⟩ | (⟨j,b⟩ | ⟨i,j⟩)
  · exact fun _ _ _ => Subsingleton.elim _ _
  · exact fun _ _ _ => Subsingleton.elim _ _
  · change Function.Injective (fun r : Fin 4 => dart (cell i j) r)
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [dart]

theorem dart_surjective (p : Edge m n × Bool) :
    ∃ r, dart ((graph m n).vertex p.1 p.2) r = p := by
  rcases p with ⟨⟨i,k⟩ | ⟨j,k⟩, _|_⟩
  · induction k using Fin.cases with
    | zero => exact ⟨(0 : Fin 1),rfl⟩
    | succ k => exact ⟨(2 : Fin 4),rfl⟩
  · change ∃ r, dart (Fin.lastCases (rowEnd i true) (cell i) k) r = _
    induction k using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact ⟨(0 : Fin 1), rfl⟩
    | cast k => rw [Fin.lastCases_castSucc]; exact ⟨(0 : Fin 4),rfl⟩
  · induction k using Fin.cases with
    | zero => exact ⟨(0 : Fin 1),rfl⟩
    | succ k => exact ⟨(3 : Fin 4),rfl⟩
  · change ∃ r, dart (Fin.lastCases (colEnd j true) (fun i => cell i j) k) r = _
    induction k using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact ⟨(0 : Fin 1), rfl⟩
    | cast k => rw [Fin.lastCases_castSucc]; exact ⟨(1 : Fin 4),rfl⟩

/-- The four crossing ports are explicitly numbered. Unary vertices have number zero. -/
noncomputable def ports (v : Vertex m n) : Fin (arity v) ≃ (graph m n).Port v :=
  Equiv.ofBijective (fun r => ⟨dart v r, dart_incident v r⟩)
    ⟨fun _ _ h => dart_injective v (congrArg Subtype.val h), by
      rintro ⟨p,rfl⟩
      obtain ⟨r,hr⟩ := dart_surjective p
      exact ⟨r, Subtype.ext hr⟩⟩

theorem port_card (v : Vertex m n) : Fintype.card ((graph m n).Port v) = arity v := by
  simpa using Fintype.card_congr (ports v).symm

noncomputable def numbering (m n : ℕ) : (graph m n).Numbering :=
  fun v => (ports v).symm.trans (finCongr (port_card v).symm)

theorem degree_bound (v : Vertex m n) : Fintype.card ((graph m n).Port v) ≤ 4 := by
  rw [port_card]
  rcases v with _ | (_ | _) <;> simp [arity]

theorem vertex_count (m n : ℕ) : Fintype.card (Vertex m n) = m*n + 2*(m+n) := by
  simp [Vertex]
  omega

theorem edge_count (m n : ℕ) : Fintype.card (Edge m n) = m*(n+1) + n*(m+1) := by
  simp [Edge]

@[simp] theorem hor_tail_zero (i : Fin m) :
    (graph m n).tail (hor i 0) = rowEnd i false := rfl
@[simp] theorem hor_tail_succ (i : Fin m) (j : Fin n) :
    (graph m n).tail (hor i j.succ) = cell i j := rfl
@[simp] theorem hor_head_last (i : Fin m) :
    (graph m n).head (hor i (Fin.last n)) = rowEnd i true := by
  simp [graph, hor, Fin.lastCases_last]
@[simp] theorem hor_head_cast (i : Fin m) (j : Fin n) :
    (graph m n).head (hor i j.castSucc) = cell i j := by
  simp [graph, hor, Fin.lastCases_castSucc]
@[simp] theorem ver_tail_zero (j : Fin n) :
    (graph m n).tail (ver j 0) = colEnd j false := rfl
@[simp] theorem ver_tail_succ (j : Fin n) (i : Fin m) :
    (graph m n).tail (ver j i.succ) = cell i j := rfl
@[simp] theorem ver_head_last (j : Fin n) :
    (graph m n).head (ver j (Fin.last m)) = colEnd j true := by
  simp [graph, ver, Fin.lastCases_last]
@[simp] theorem ver_head_cast (j : Fin n) (i : Fin m) :
    (graph m n).head (ver j i.castSucc) = cell i j := by
  simp [graph, ver, Fin.lastCases_castSucc]

private theorem forward (e : Edge m n) :
    (graph m n).Adj ((graph m n).tail e) ((graph m n).head e) :=
  ⟨e, false, rfl, rfl⟩

private theorem backward (e : Edge m n) :
    (graph m n).Adj ((graph m n).head e) ((graph m n).tail e) :=
  ⟨e, true, rfl, rfl⟩

/-- Every grid vertex is reachable from the first crossing when both classes are nonempty. -/
theorem connected (m n : ℕ) : (graph (m+1) (n+1)).ConnectedFrom (cell 0 0) := by
  let G := graph (m+1) (n+1)
  have vert (j : Fin (n+1)) (i : Fin m) : G.Adj (cell i.castSucc j) (cell i.succ j) := by
    have h := forward (ver j i.castSucc.succ)
    rw [ver_tail_succ, Fin.succ_castSucc, ver_head_cast] at h
    exact h
  have horiz (i : Fin (m+1)) (j : Fin n) : G.Adj (cell i j.castSucc) (cell i j.succ) := by
    have h := forward (hor i j.castSucc.succ)
    rw [hor_tail_succ, Fin.succ_castSucc, hor_head_cast] at h
    exact h
  have cross (i : Fin (m+1)) (j : Fin (n+1)) : Relation.ReflTransGen G.Adj (cell 0 0) (cell i j) := by
    have col0 (i : Fin (m+1)) : Relation.ReflTransGen G.Adj (cell 0 0) (cell i 0) :=
      Fin.inductionOn i .refl fun t ih => ih.tail (vert 0 t)
    exact Fin.inductionOn j (col0 i) fun t ih => ih.tail (horiz i t)
  rintro (⟨i,_|_⟩ | (⟨j,_|_⟩ | ⟨i,j⟩))
  · apply (cross i 0).tail
    have h := backward (hor i (0 : Fin (n+1)).castSucc)
    rw [hor_head_cast, Fin.castSucc_zero, hor_tail_zero] at h
    exact h
  · apply (cross i (Fin.last n)).tail
    have h := forward (hor i (Fin.last n).succ)
    rw [hor_tail_succ, Fin.succ_last, hor_head_last] at h
    exact h
  · apply (cross 0 j).tail
    have h := backward (ver j (0 : Fin (m+1)).castSucc)
    rw [ver_head_cast, Fin.castSucc_zero, ver_tail_zero] at h
    exact h
  · apply (cross (Fin.last m) j).tail
    have h := forward (ver j (Fin.last m).succ)
    rw [ver_tail_succ, Fin.succ_last, ver_head_last] at h
    exact h
  · exact cross i j

end GridPin

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPin.GridPinFaces
section
/-! # Sphericity of the rectangular grid

The numbered rotation gives a distinct face for each elementary square and one
further face touching a unary endpoint. These already reach the upper bound on
Euler characteristic for a connected rotation system.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace GridPin

open PortGraph Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {m n : ℕ}

def rooted (m n : ℕ) : RootedMap (Vertex (m+1) (n+1)) (Edge (m+1) (n+1)) :=
  ⟨graph _ _, cell 0 0, numbering _ _, degree_bound, connected _ _⟩

private theorem turn_cell (i : Fin m) (j : Fin n) (r : Fin 4) :
    (numbering m n).turn (dart (cell i j) r) = dart (cell i j) (finRotate 4 r) := by
  let v := cell i j
  let p := ports v r
  have h := (numbering m n).turn_port p
  change (numbering m n).turn p.val = _
  rw [h]
  change (((ports v) _) : (graph m n).Port v).val = _
  dsimp [Numbering.successor, numbering, p]
  simp only [Equiv.symm_apply_apply]
  apply congrArg (fun k : Fin 4 => dart (cell i j) k)
  apply Fin.ext
  exact rotate_cast (port_card v).symm r
where
  rotate_cast {a b : ℕ} (e : a = b) (i : Fin a) :
      (finRotate b (Fin.cast e i)).val = (finRotate a i).val := by subst b; rfl

abbrev face (m n : ℕ) := (rooted m n).num.rotation.picture.face

/-- The four outgoing darts of the unit square, starting at its top left and
going down the left side. -/
private def boundary (i : Fin m) (j : Fin n) : Fin 4 → Edge (m+1) (n+1) × Bool :=
  ![dart (cell i.castSucc j.castSucc) 3, dart (cell i.succ j.castSucc) 2,
    dart (cell i.succ j.succ) 1, dart (cell i.castSucc j.succ) 0]

private theorem face_boundary (i : Fin m) (j : Fin n) (r : Fin 4) :
    face m n (boundary i j r) = boundary i j (finRotate 4 r) := by
  fin_cases r
  · exact turn_cell i.succ j.castSucc 1
  · exact turn_cell i.succ j.succ 0
  · exact turn_cell i.castSucc j.succ 3
  · exact turn_cell i.castSucc j.castSucc 2

private theorem square_closed (i : Fin m) (j : Fin n) (x : Edge (m+1) (n+1) × Bool)
    (h : (face m n).SameCycle (boundary i j 0) x) : ∃ r, boundary i j r = x := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨finRotate 4 r, by rw [← face_boundary, hr, pow_succ', mul_apply]⟩

private def outside (m n : ℕ) : Edge (m+1) (n+1) × Bool := (hor 0 0, false)

private theorem outside_ne (i : Fin m) (j : Fin n) (r : Fin 4) :
    boundary i j r ≠ outside m n := by
  fin_cases r <;> simp [boundary, dart, outside, hor, ver]

private theorem square_injective (i : Fin m) (j : Fin n) (i' : Fin m) (j' : Fin n) (r : Fin 4)
    (h : boundary i j r = boundary i' j' 0) : (i,j) = (i',j') := by
  fin_cases r <;> simp [boundary, dart, hor, ver] at h
  exact Prod.ext h.2 h.1

private def rep (m n : ℕ) : Option (Fin m × Fin n) → Edge (m+1) (n+1) × Bool
  | none => outside m n
  | some (i,j) => boundary i j 0

private theorem faces_lower (m n : ℕ) : (m*n+1 : ℕ) ≤ Nat.card (Quotient (SameCycle.setoid (face m n))) := by
  let f (a : Option (Fin m × Fin n)) := Quotient.mk (SameCycle.setoid (face m n)) (rep m n a)
  have hinj : Function.Injective f := by
    intro a b h
    have hcycle := Quotient.exact h
    rcases a with _ | ⟨i,j⟩ <;> rcases b with _ | ⟨i',j'⟩
    · rfl
    · obtain ⟨r,hr⟩ := square_closed i' j' _ (Equiv.Perm.SameCycle.symm hcycle)
      exact (outside_ne _ _ _ hr).elim
    · obtain ⟨r,hr⟩ := square_closed i j _ hcycle
      exact (outside_ne _ _ _ hr).elim
    · obtain ⟨r,hr⟩ := square_closed i j _ hcycle
      exact congrArg some (square_injective _ _ _ _ _ hr)
  simpa using Nat.card_le_card_of_injective f hinj

theorem spherical (m n : ℕ) : (rooted m n).Spherical := by
  let ρ := (rooted m n).num.rotation
  have conn := PlanarPatch.underlying_connected_of_connectedFrom _ _ (connected m n)
  have comp : Nat.card (Quotient ρ.picture.components) = 1 :=
    ρ.picture_component_card conn
  have vert := ρ.picture_vertex_count (Rotation.nonempty_ports_of_connected conn)
  have low := faces_lower m n
  change ρ.picture.GenusZero
  apply le_antisymm ρ.picture.euler_le
  rw [comp, PictureMap.euler, vert, vertex_count, cycles_eq_card_classes,
    Fintype.card_prod, Fintype.card_bool, edge_count]
  push_cast
  have hh : ((m:ℤ)*n+1) ≤ Nat.card (Quotient (SameCycle.setoid (face m n))) := by exact_mod_cast low
  change (m:ℤ)*n+1 ≤ Nat.card (Quotient (SameCycle.setoid ρ.picture.face)) at hh
  change (m:ℤ)*n+1 ≤ Nat.card (VertexClasses ρ.picture.face) at hh
  ring_nf at hh ⊢
  omega

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPin.GridPinTables
section
/-! # Local entries of the independent-set grid -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace GridPin

open scoped BigOperators

variable {m n : ℕ} {R : Type*} [CommSemiring R]

/-- The horizontal and vertical wire labels, reindexed by oriented edges. -/
def assignments : IndependentSetGrid.Wires m n ≃ (Edge m n → Bool) where
  toFun w := Sum.elim (Function.uncurry w.1) (Function.uncurry w.2)
  invFun a := (fun i k => a (hor i k), fun j k => a (ver j k))
  left_inv _ := rfl
  right_inv a := funext fun e => by rcases e with ⟨i,k⟩ | ⟨j,k⟩ <;> rfl

/-- Variable tables at the entrances, all-one exits, and crossover
tables testing graph edges at the intersections. -/
def entry (E : Fin m → Fin n → Prop) (left : Fin m → Bool → R) (top : Fin n → Bool → R) :
    (v : Vertex m n) → (Fin (arity v) → Bool) → R
  | .inl (i,false), x => left i (x 0)
  | .inl (_,true), _ => 1
  | .inr (.inl (j,false)), x => top j (x 0)
  | .inr (.inl (_,true)), _ => 1
  | .inr (.inr (i,j)), x => IndependentSetGrid.crossing (E i j) (x 0) (x 1) (x 2) (x 3)

def table (E : Fin m → Fin n → Prop) (left : Fin m → Bool → R) (top : Fin n → Bool → R)
    (v : Vertex m n) (a : (graph m n).Port v → Bool) : R :=
  entry E left top v (fun r => a (ports v r))

/-- The literal port-graph contraction equals the segment-indexed grid sum. -/
theorem contraction_eq_grid (E : Fin m → Fin n → Prop)
    (left : Fin m → Bool → R) (top : Fin n → Bool → R) :
    (graph m n).contraction (A := fun _ => Bool) (table E left top) =
      IndependentSetGrid.contraction E left (fun _ _ => 1) top (fun _ _ => 1) := by
  classical
  unfold PortGraph.contraction IndependentSetGrid.contraction
  symm
  let : DecidableEq (Edge m n) := fun _ _ => Classical.propDecidable _
  refine Fintype.sum_equiv (assignments (m:=m) (n:=n)) _ _ ?_
  intro w
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, table,
    entry, mul_one, one_mul, PortGraph.atVertex, ports, Equiv.ofBijective_apply,
    dart, assignments,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  ac_rfl

theorem contraction_eq_polynomial (E : Fin m → Fin n → Prop) :
    (graph m n).contraction (A := fun _ => Bool)
      (table E (fun i b => MvPolynomial.X (Sum.inl i,b)) (fun j b => MvPolynomial.X (Sum.inr j,b))) =
    IndependentSetGrid.polynomial (R := R) E :=
  (contraction_eq_grid _ _ _).trans (IndependentSetGrid.contraction_eq_polynomial _)

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarPatchRecord
section
/-! # Canonical records of bounded, numbered old patches

A record lists the old vertex types and full certificates in name order.
An involution on the actual numbered darts represents internal mate pairs;
its fixed darts are the individually distinguished stubs. Each internal wire
is named by its outgoing dart, even at a loop.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph

/-- The numbered ports of a finite list of vertex types. -/
abbrev PatchDart {n : ℕ} (θ : Fin n → MapType) := Σ v, Fin (θ v).degree.val

def PatchDart.side {n : ℕ} {θ : Fin n → MapType} (p : PatchDart θ) : Bool :=
  (θ p.1).direction p.2

/-- The finite combinatorial part of an old patch record. Fixed darts are
stubs. Distinct darts paired by the involution must have opposite directions. -/
structure PatchShape (K : ℕ) where
  size : Fin (K+1)
  positive : 0 < size.val
  typeAt : Fin size.val → MapType
  opposite : Equiv.Perm (PatchDart typeAt)
  involutive : Function.Involutive opposite
  direction : ∀ p, opposite p ≠ p → (opposite p).side = !p.side

namespace PatchShape

variable {K : ℕ} (R : PatchShape K)
abbrev Vertex := Fin R.size.val
abbrev Dart := PatchDart R.typeAt
abbrev Stub := {p : R.Dart // R.opposite p = p}
/-- The tail of a nonfixed pair supplies a canonical internal wire name. -/
abbrev Wire := {p : R.Dart // R.opposite p ≠ p ∧ p.side = false}

def toPiece : OpenPiece R.Stub where
  Vertex := R.Vertex
  Edge := R.Wire
  graph := ⟨fun e => e.val.1, fun e => (R.opposite e.val).1⟩
  attach s := s.val.1

/-- Read a dart from its internal wire and side, or from its stub name. -/
def read : (R.Wire × Bool) ⊕ R.Stub → R.Dart
  | .inl (e,false) => e.val
  | .inl (e,true) => R.opposite e.val
  | .inr s => s.val

theorem read_bijective : Function.Bijective R.read := by
  have hn (e : R.Wire) : R.opposite (R.opposite e.val) ≠ R.opposite e.val := by
    rw [R.involutive]
    exact e.property.1.symm
  have ht (e : R.Wire) : (R.opposite e.val).side = true := by
    rw [R.direction _ e.property.1, e.property.2]
    rfl
  constructor
  · rintro (⟨e,(_|_)⟩|s) (⟨f,(_|_)⟩|t) h
    · exact congrArg (fun e : R.Wire => Sum.inl (e,false)) (Subtype.ext h)
    · exact False.elim (by have := congrArg PatchDart.side h; simp [read, ht, e.property.2] at this)
    · change e.val = t.val at h
      exact False.elim (e.property.1 (by rw [h, t.property]))
    · exact False.elim (by have := congrArg PatchDart.side h; simp [read, ht, f.property.2] at this)
    · exact congrArg (fun e : R.Wire => Sum.inl (e,true)) (Subtype.ext (R.opposite.injective h))
    · change R.opposite e.val = t.val at h
      exact False.elim (hn e (by rw [h, t.property]))
    · change s.val = f.val at h
      exact False.elim (f.property.1 (by rw [← h, s.property]))
    · change s.val = R.opposite f.val at h
      exact False.elim (hn f (by rw [← h, s.property]))
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro p
    by_cases hp : R.opposite p = p
    · exact ⟨.inr ⟨p,hp⟩,rfl⟩
    cases hs : p.side with
    | false => exact ⟨.inl (⟨p,hp,hs⟩,false),rfl⟩
    | true =>
      exact ⟨.inl (⟨R.opposite p, by rw [R.involutive]; exact Ne.symm hp,
        by rw [R.direction _ hp, hs]; rfl⟩,true),R.involutive _⟩

/-- Every port used when reassembling a piece is exactly one original
numbered port; neither unused slots nor extra stub names can be read. -/
def endEquiv : (R.toPiece.Edge × Bool) ⊕ R.Stub ≃ R.Dart :=
  Equiv.ofBijective R.read R.read_bijective

@[simp] theorem read_internal_owner (e : R.Wire) (b : Bool) :
    (R.read (.inl (e,b))).1 = R.toPiece.graph.vertex e b := by cases b <;> rfl

@[simp] theorem read_stub_owner (s : R.Stub) :
    (R.read (.inr s)).1 = R.toPiece.attach s := rfl

@[simp] theorem read_internal_side (e : R.Wire) (b : Bool) :
    (R.read (.inl (e,b))).side = b := by
  cases b
  · exact e.property.2
  · exact (R.direction _ e.property.1).trans (by rw [e.property.2]; rfl)

instance : Finite (PatchShape K) :=
  Finite.of_injective (fun R : PatchShape K =>
    (⟨R.size, R.typeAt, R.opposite⟩ : Σ n : Fin (K+1), Σ θ : Fin n.val → MapType, Equiv.Perm (PatchDart θ))) (by
      rintro ⟨n,h,t,o,i,d⟩ ⟨n',h',t',o',i',d'⟩ he
      cases he
      rfl)

noncomputable instance : Fintype (PatchShape K) := Fintype.ofFinite _

end PatchShape

/-- The certificates retain their entire alphabet, including the old vertex
name. This permits one common record per labelled patch. -/
structure PatchRecord (K : ℕ) (A : Type*) where
  shape : PatchShape K
  label : shape.Vertex → A

namespace PatchRecord

variable {K : ℕ} {A : Type*} (R : PatchRecord K A)

abbrev toPiece := R.shape.toPiece

/-- Canonical format and all old tests inspectable inside a single record.
Exterior wire tests refer to the records of the two corresponding stubs. -/
structure Valid {I : Type*} (name : A → ℕ) (patch : A → I)
    (vertex : MapType → A → Prop) (edge : Fin 4 → Fin 4 → A → A → Prop) : Prop where
  sorted : StrictMono (fun i => name (R.label i))
  commonPatch : ∀ i j, patch (R.label i) = patch (R.label j)
  connected : (PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head).Connected
  uniqueRoot : ∀ i j, (R.shape.typeAt i).root = true → (R.shape.typeAt j).root = true → i = j
  vertexTests : ∀ i, vertex (R.shape.typeAt i) (R.label i)
  edgeTests : ∀ e : R.shape.Wire, let p := e.val; let q := R.shape.opposite p
    edge (p.2.castLE (Nat.le_of_lt_succ (R.shape.typeAt p.1).degree.isLt))
      (q.2.castLE (Nat.le_of_lt_succ (R.shape.typeAt q.1).degree.isLt)) (R.label p.1) (R.label q.1)

def equivSigma : PatchRecord K A ≃ Σ s : PatchShape K, s.Vertex → A where
  toFun r := ⟨r.shape, r.label⟩
  invFun r := ⟨r.1, r.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance [Fintype A] : Fintype (PatchRecord K A) :=
  Fintype.ofEquiv _ equivSigma.symm

/-- The only fields whose range grows with the old map are the at most `K`
full vertex certificates. The number of shapes depends on `K` alone. -/
theorem card_le [Fintype A] [Nonempty A] :
    Fintype.card (PatchRecord K A) ≤ Fintype.card (PatchShape K) * Fintype.card A ^ K := by
  rw [Fintype.card_congr equivSigma, Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : PatchShape K, Fintype.card A ^ K := by
      apply Finset.sum_le_sum
      intro s _
      simp only [Fintype.card_fun, PatchShape.Vertex, Fintype.card_fin]
      exact Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_lt_succ s.size.isLt)
    _ = _ := by simp

/-- The actual radius-`2K+2` certificate alphabet of the map-labels lemma
therefore gives a polynomial-size catalogue, with exponent depending only on `K`. -/
theorem full_card_le {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    Fintype.card (PatchRecord K (PortView (PlanarCertSize.BaseAlphabet N) (2*K+2))) ≤
      (2*N) ^ (Nat.clog 2 (Fintype.card (PatchShape K)) + (80 * 5^(2*K+2)) * K) := by
  let : Nonempty (PortView (PlanarCertSize.BaseAlphabet N) (2*K+2)) :=
    ⟨(default, fun _ => none)⟩
  have hc := PortView.card_le_pow (2*K+2) hN (PlanarCertSize.baseAlphabet_card_le hN)
  have hs := (Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card (PatchShape K))).trans
    (Nat.pow_le_pow_left (by omega : 2 ≤ 2*N) _)
  exact (card_le (K := K)).trans (by rw [pow_add, pow_mul]; exact Nat.mul_le_mul hs (Nat.pow_le_pow_left hc _))

end PatchRecord
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsCore
section
/-! # Canonical records for rooted, numbered maps

The root-size and Euler checks use the very same tree as the preorder
certificate. Face minima are ordered by the certified names and the
actual port numbers. The patch records are indexed by those names.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.RootedMap

open PlanarPatch PlanarCertSize
universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E)

/-- Embed the consecutive port numbers in the four-slot alphabet. -/
def slots : M.graph.FourPortNumbering :=
  fun v => (M.num v).toEmbedding.trans (Fin.castLEEmb (M.degree v))

/-- The tree uses the same order as the local tensor ports. -/
def slotNat (v : V) (p : M.graph.Port v) : ℕ := (M.num v p).val

theorem slotNat_injective (v : V) : Function.Injective (M.slotNat v) :=
  fun _ _ h => (M.num v).injective (Fin.ext h)

abbrev NameChecks (rec : TreeNameRecord V) :=
  TreeNameChecks M.graph M.root M.slotNat M.slotNat_injective rec

/-- All fields before replacing the face-minimum dart by its two integer coordinates. -/
@[ext] structure Certificate (V E : Type*) extends TreeNameRecord V where
  face : E × Bool → (E × Bool) × ℕ
  edges : V → ℕ
  faces : V → ℕ
  patch : V → ℕ × ℕ

variable [DecidableEq E]

/-- Tests on the unpacked records, with a single certified preorder shared by
the face, subtree, and patch checks. -/
structure CertificateChecks (N K : ℕ) (ε : ℝ) (c : Certificate V E) : Prop where
  tree : M.NameChecks c.toTreeNameRecord
  cap : c.size M.root ≤ N
  face : letI := M.graph.namedPortOrder ⟨c.name, tree.name_injective⟩ M.slots
         PlanarFace.Valid M.num.rotation.picture.face c.face
  edges : SubtreeTotals M.root
    (canonicalParent M.graph M.slotNat M.slotNat_injective tree.distances)
    (edgeWeight M.graph) c.edges
  faces : letI := M.graph.namedPortOrder ⟨c.name, tree.name_injective⟩ M.slots
          SubtreeTotals M.root
            (canonicalParent M.graph M.slotNat M.slotNat_injective tree.distances)
            (faceWeight M.graph c.face) c.faces
  euler : (c.size M.root : ℤ) - c.edges M.root + observedFaces M.graph M.root (c.faces M.root) = 2
  patches : RecordsValid ⟨c.name, tree.name_injective⟩
    (candidatesOn M.graph.tail M.graph.head K ε) Finset.univ N c.patch

theorem CertificateChecks.member {N K : ℕ} {ε : ℝ} {c : Certificate V E}
    (h : M.CertificateChecks N K ε c) : Fintype.card V ≤ N ∧ M.Spherical := by
  let := M.graph.namedPortOrder ⟨c.name, h.tree.name_injective⟩ M.slots
  exact ⟨h.tree.size_root ▸ h.cap,
    (rootEuler_iff_genusZero M.graph M.num.rotation
      (underlying_connected_of_connectedFrom _ _ M.connected) h.face h.tree.sizes h.edges h.faces).mp h.euler⟩

/-- The separator supplies a single patch bound for all sizes and maps. -/
def HasCandidates (K : ℕ) (ε : ℝ) : Prop :=
  ∀ R : Finset V, R.Nonempty → ∃ P, Candidate M.graph.tail M.graph.head K ε R P

omit [DecidableEq E] in
theorem CertificateChecks.unique {N K : ℕ} {ε : ℝ} (hcand : M.HasCandidates K ε)
    {c c' : Certificate V E} (h : M.CertificateChecks N K ε c) (h' : M.CertificateChecks N K ε c') :
    c = c' := by
  rcases c with ⟨a, f, e, b, p⟩
  rcases c' with ⟨a', f', e', b', p'⟩
  obtain rfl : a' = a := (existsUnique_treeNameRecord _ _ _ _ M.connected).unique h'.tree h.tree
  let := M.graph.namedPortOrder ⟨a'.name, h.tree.name_injective⟩ M.slots
  obtain rfl : f' = f := funext fun d => (h'.face.eq_canonical d).trans (h.face.eq_canonical d).symm
  have depth := canonicalParent_depth_lt M.graph M.slotNat M.slotNat_injective h.tree.distances
  obtain rfl : e' = e := (existsUnique_subtreeTotals M.root _ _ _ depth).unique h'.edges h.edges
  obtain rfl : b' = b := (existsUnique_subtreeTotals M.root _ _ _ depth).unique h'.faces h.faces
  obtain rfl : p' = p := funext fun x => recordsValid_unique _ _
    (fun _ _ h => ⟨(mem_candidatesOn.mp h).1, (mem_candidatesOn.mp h).2.1⟩)
    (fun _ hR => let ⟨P,hP⟩ := hcand _ hR; ⟨P, mem_candidatesOn.mpr hP⟩)
    h'.patches h.patches x (Finset.mem_univ x)
  rfl

/-- A spherical map under the size cap has exactly one simultaneous solution
of the tree, face, Euler, and removal-round equations. -/
theorem existsUnique_certificate {N K : ℕ} {ε : ℝ} (hN : Fintype.card V ≤ N)
    (hs : M.Spherical) (hcand : M.HasCandidates K ε) :
    ∃! c, M.CertificateChecks N K ε c := by
  obtain ⟨a, ht, -⟩ := existsUnique_treeNameRecord M.graph M.root M.slotNat M.slotNat_injective M.connected
  let key : V ↪ ℕ := ⟨a.name, ht.name_injective⟩
  let := M.graph.namedPortOrder key M.slots
  let φ := M.num.rotation.picture.face
  let f := fun d => (PlanarFace.leastPort φ d, PlanarFace.forwardDistance φ d)
  have hf : PlanarFace.Valid φ f := PlanarFace.canonical_valid φ
  have hd := canonicalParent_depth_lt M.graph M.slotNat M.slotNat_injective ht.distances
  obtain ⟨e, he, -⟩ := existsUnique_subtreeTotals M.root _ _ (edgeWeight M.graph) hd
  obtain ⟨b, hb, -⟩ := existsUnique_subtreeTotals M.root _ _ (faceWeight M.graph f) hd
  obtain ⟨p, hp⟩ := exists_recordsValid key (candidatesOn M.graph.tail M.graph.head K ε)
    (fun _ _ h => ⟨(mem_candidatesOn.mp h).1, (mem_candidatesOn.mp h).2.1⟩)
    (fun _ hR => let ⟨P,hP⟩ := hcand _ hR; ⟨P, mem_candidatesOn.mpr hP⟩)
    (show (Finset.univ : Finset V).card ≤ N by simpa using hN)
  let c : Certificate V E := ⟨a, f, e, b, p⟩
  have hc : M.CertificateChecks N K ε c :=
    ⟨ht, ht.size_root.trans_le hN, hf, he, hb,
      (rootEuler_iff_genusZero M.graph M.num.rotation
        (underlying_connected_of_connectedFrom _ _ M.connected) hf ht.sizes he hb).mpr hs, hp⟩
  exact ⟨c, hc, fun _ h => h.unique M hcand hc⟩

end PortGraph.RootedMap

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ReplacementConnected
section
/-!
# Connectivity and size of a patch replacement

Contracting each patch to a point gives the graph of occurrences with one
edge per paired wire. Walks in the old map project to this graph. They lift
to the replacement by walking inside a connected piece between successive
stubs. In a connected graph with more than one occurrence each occurrence
has a stub, so the local vertex estimates sum to at most twice the cut size.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace PortGraph

universe u
variable {V E J : Type u} {S : J → Type u}

private theorem reverse_walk (G : PortGraph V E) {x y : V}
    (h : Relation.ReflTransGen G.Adj x y) : Relation.ReflTransGen G.Adj y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,b,rfl,rfl⟩ := h
    exact ih.head ⟨e,!b,rfl,by simp⟩

namespace StubPairing

variable (C : StubPairing S)

/-- Graph on occurrences with one edge for each exterior wire. -/
def occurrenceGraph : PortGraph J C.Wire :=
  ⟨fun e => (C.ends (e,false)).1, fun e => (C.ends (e,true)).1⟩

@[simp] theorem occurrenceGraph_vertex (e : C.Wire) (b : Bool) :
    C.occurrenceGraph.vertex e b = (C.ends (e,b)).1 := by cases b <;> rfl

variable (P : ∀ j, OpenPiece (S j))

/-- Contract an assembled walk onto its sequence of occurrences, dropping
the steps on internal wires. -/
theorem project_walk {x y : Vertex P}
    (h : Relation.ReflTransGen (C.assemble P).Adj x y) :
    Relation.ReflTransGen C.occurrenceGraph.Adj x.1 y.1 := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨(e | ⟨j,e⟩),b,rfl,rfl⟩ := h
    · exact ih.tail ⟨e,b,by cases b <;> rfl,by cases b <;> rfl⟩
    · simpa only [vertex_internal] using ih

/-- Connectivity of a decoded assembly implies connectivity of its
occurrences, because each occurrence supplies a role. -/
theorem occurrence_connected {x : Vertex P} (h : (C.assemble P).ConnectedFrom x)
    (represented : ∀ j, Nonempty (P j).Vertex) : C.occurrenceGraph.ConnectedFrom x.1 := by
  intro j
  exact C.project_walk P (h ⟨j,(represented j).some⟩)

/-- Walks inside a replacement tree remain walks after gluing. -/
theorem lift_piece_walk (j : J) {v w : (P j).Vertex}
    (h : Relation.ReflTransGen (P j).graph.Adj v w) :
    Relation.ReflTransGen (C.assemble P).Adj ⟨j,v⟩ ⟨j,w⟩ := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,b,rfl,rfl⟩ := h
    exact ih.tail ⟨.inr ⟨j,e⟩,b,C.vertex_internal P j e b,C.vertex_internal P j e (!b)⟩

/-- Given connected replacements, any chosen role in the root occurrence
connects the assembled graph. -/
theorem assemble_connected {j₀ : J} (v₀ : (P j₀).Vertex)
    (hocc : C.occurrenceGraph.ConnectedFrom j₀)
    (hpiece : ∀ j, ∃ r, (P j).graph.ConnectedFrom r) :
    (C.assemble P).ConnectedFrom ⟨j₀,v₀⟩ := by
  have inside (j : J) (x y : (P j).Vertex) :
      Relation.ReflTransGen (C.assemble P).Adj ⟨j,x⟩ ⟨j,y⟩ := by
    obtain ⟨r,hr⟩ := hpiece j
    exact C.lift_piece_walk P j ((reverse_walk _ (hr x)).trans (hr y))
  rintro ⟨j,w⟩
  induction hocc j with
  | refl => exact inside _ _ _
  | tail _ h ih =>
    obtain ⟨e,b,rfl,rfl⟩ := h
    have step : (C.assemble P).Adj (C.outside P e b) (C.outside P e (!b)) :=
      ⟨.inl e,b,C.vertex_exterior P e b,C.vertex_exterior P e (!b)⟩
    cases b <;> exact ((ih _).tail step).trans (inside _ _ _)

include C in
/-- A single occurrence has no exterior wires. -/
theorem isEmpty_stub_of_subsingleton [Subsingleton J] (j : J) : IsEmpty (S j) := by
  constructor
  intro s
  let e := (C.ends.symm ⟨j,s⟩).1
  exact C.cross e (Subsingleton.elim _ _)

/-- Every occurrence in a connected graph with at least two occurrences
meets an exterior wire. -/
theorem nonempty_stub [Nontrivial J] {j₀ : J}
    (hocc : C.occurrenceGraph.ConnectedFrom j₀) (j : J) : Nonempty (S j) := by
  obtain ⟨k,hk⟩ := exists_ne j
  have h := (reverse_walk _ (hocc j)).trans (hocc k)
  rcases h.cases_head with heq | ⟨l,⟨e,b,he,_⟩,_⟩
  · exact (hk heq.symm).elim
  · rw [occurrenceGraph_vertex] at he
    exact he ▸ ⟨(C.ends (e,b)).2⟩

/-- The old root occurrence marks precisely its chosen replacement role. -/
theorem existsUnique_marked {j₀ : J} (role : ∀ j, (P j).Vertex) :
    ∃! x : Vertex P, x.1 = j₀ ∧ x.2 = role x.1 := by
  refine ⟨⟨j₀,role j₀⟩, ⟨rfl,rfl⟩, ?_⟩
  rintro ⟨j,v⟩ ⟨hj,hv⟩
  change j = j₀ at hj
  subst j₀
  exact congrArg (Sigma.mk j) hv

variable [Fintype J] [∀ j, Fintype (S j)]

/-- The number of vertices after replacement satisfies the bound of the
compression step, including the single scalar patch. -/
theorem card_assemble_le {a N : ℕ} (ha : 0 < a) {j₀ : J}
    (hocc : C.occurrenceGraph.ConnectedFrom j₀)
    (localSize : ∀ j, Fintype.card (P j).Vertex ≤ max 1 (Fintype.card (S j)))
    (cutSize : Fintype.card C.Wire * (2*a) ≤ N) :
    Fintype.card (Vertex P) ≤ max 1 (N/a) := by
  rw [Fintype.card_sigma]
  rcases subsingleton_or_nontrivial J with hs | hn
  · let : Unique J := ⟨⟨j₀⟩,fun _ => Subsingleton.elim _ _⟩
    have := C.isEmpty_stub_of_subsingleton j₀
    have h : Fintype.card (P j₀).Vertex ≤ 1 := by simpa using localSize j₀
    rw [Fintype.sum_unique]
    exact h.trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    apply (Nat.le_div_iff_mul_le ha).2
    have hsum : (∑ j, Fintype.card (P j).Vertex) ≤ ∑ j, Fintype.card (S j) := by
      apply Finset.sum_le_sum
      intro j _
      have := C.nonempty_stub hocc j
      have hpos : 1 ≤ Fintype.card (S j) := Fintype.card_pos
      simpa only [max_eq_right hpos] using localSize j
    have hcard := Fintype.card_congr C.ends
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma] at hcard
    calc
      _ ≤ (∑ j, Fintype.card (S j)) * a := Nat.mul_le_mul_right a hsum
      _ = Fintype.card C.Wire * (2*a) := by rw [← hcard, Nat.mul_assoc]
      _ ≤ N := cutSize

/-- Real-valued separator budgets with ε = 1/(2a) give the integral
floor bound on the assembled vertex set. -/
theorem card_assemble_le_of_cut_budget {a N n : ℕ} (ha : 0 < a) (hn : n ≤ N) {j₀ : J}
    (hocc : C.occurrenceGraph.ConnectedFrom j₀)
    (localSize : ∀ j, Fintype.card (P j).Vertex ≤ max 1 (Fintype.card (S j)))
    (cutSize : (Fintype.card C.Wire : ℝ) ≤ 1 / (2 * (a : ℝ)) * n) :
    Fintype.card (Vertex P) ≤ max 1 (N/a) := by
  apply C.card_assemble_le P ha hocc localSize
  rw [one_div, inv_mul_eq_div] at cutSize
  have h := (le_div_iff₀ (show (0 : ℝ) < 2 * a by positivity)).mp cutSize
  exact le_trans (by exact_mod_cast h : Fintype.card C.Wire * (2*a) ≤ n) hn

/-- At each vertex, the chosen consecutive numbering is a numbering of its
local internal darts and attached stubs. -/
abbrev LocalPort (j : J) (v : (P j).Vertex) :=
  (P j).graph.Port v ⊕ {s : S j // (P j).attach s = v}

theorem card_assemble_port (j : J) (v : (P j).Vertex) :
    Fintype.card ((C.assemble P).Port ⟨j,v⟩) = Fintype.card (LocalPort P j v) :=
  Fintype.card_congr (C.portEquiv P j v)

/-- Any degree bound on the local port set holds at the assembled vertex. -/
theorem assemble_degree_le {d : ℕ} (deg : ∀ j v, Fintype.card (LocalPort P j v) ≤ d)
    (x : Vertex P) : Fintype.card ((C.assemble P).Port x) ≤ d :=
  (C.card_assemble_port P x.1 x.2).le.trans (deg x.1 x.2)

/-- Transport the piece port orders, including the exterior stubs. -/
def assembleNumbering
    (num : ∀ j v, LocalPort P j v ≃ Fin (Fintype.card (LocalPort P j v))) :
    (C.assemble P).Numbering := fun ⟨j,v⟩ =>
  ((C.portEquiv P j v).trans (num j v)).trans (finCongr (C.card_assemble_port P j v).symm)

/-- The global port number at a role is the local number of its dart or stub. -/
@[simp] theorem assembleNumbering_val
    (num : ∀ j v, LocalPort P j v ≃ Fin (Fintype.card (LocalPort P j v)))
    (j : J) (v : (P j).Vertex) (d : (C.assemble P).Port ⟨j,v⟩) :
    (C.assembleNumbering P num ⟨j,v⟩ d).val = (num j v (C.portEquiv P j v d)).val := rfl

/-- The connected numbered replacement with its marked role in the old root
occurrence as the distinguished vertex. -/
def rootedAssembly {j₀ : J} (v₀ : (P j₀).Vertex)
    (hocc : C.occurrenceGraph.ConnectedFrom j₀)
    (hpiece : ∀ j, ∃ r, (P j).graph.ConnectedFrom r)
    (num : ∀ j v, LocalPort P j v ≃ Fin (Fintype.card (LocalPort P j v)))
    (deg : ∀ j v, Fintype.card (LocalPort P j v) ≤ 4) :
    RootedMap (Vertex P) (C.Edge P) where
  graph := C.assemble P
  root := ⟨j₀,v₀⟩
  num := C.assembleNumbering P num
  degree := fun ⟨j,v⟩ => (C.card_assemble_port P j v).le.trans (deg j v)
  connected := C.assemble_connected P v₀ hocc hpiece

end StubPairing

/-- A walk in the original graph projects to a walk in the occurrence
graph after dropping steps internal to a patch. -/
theorem boundaryPairing_connected (G : PortGraph V E) [Fintype E] (p : V → J)
    (hp : Function.Surjective p) {r : V} (hG : G.ConnectedFrom r) :
    (G.boundaryPairing p).occurrenceGraph.ConnectedFrom (p r) := by
  intro j
  obtain ⟨v,rfl⟩ := hp j
  induction hG v with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,b,rfl,rfl⟩ := h
    by_cases he : p (G.tail e) = p (G.head e)
    · cases b <;> simpa [vertex,he] using ih
    · exact ih.tail ⟨⟨e,he⟩,b,by cases b <;> rfl,by cases b <;> rfl⟩

/-- Replace a partition of a rooted map by connected pieces with trivalent
or smaller local port sets. The marked role belongs to the occurrence of
the original root. -/
def rootedReplacement {V E J : Type u} [Fintype V] [Fintype E] [DecidableEq V] [Fintype J]
    (M : RootedMap V E) (p : V → J) (hp : Function.Surjective p)
    (P : ∀ j, OpenPiece (M.graph.PatchBoundary p j)) (mark : (P (p M.root)).Vertex)
    (hpiece : ∀ j, ∃ r, (P j).graph.ConnectedFrom r)
    (num : ∀ j v, StubPairing.LocalPort P j v ≃ Fin (Fintype.card (StubPairing.LocalPort P j v)))
    (deg : ∀ j v, Fintype.card (StubPairing.LocalPort P j v) ≤ 3) :
    RootedMap (StubPairing.Vertex P) ((M.graph.boundaryPairing p).Edge P) :=
  (M.graph.boundaryPairing p).rootedAssembly P mark
    (M.graph.boundaryPairing_connected p hp M.connected) hpiece num
    (fun j v => (deg j v).trans (by decide))

end PortGraph

namespace PlanarPatch.Peeling

open PortGraph

universe u
variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E]
    {tail head : E → V} {K : ℕ} {ε : ℝ} {blocks : Finset (Finset V)}
    (h : Peeling tail head K ε Finset.univ blocks)

include h in
theorem exists_block (v : V) : ∃ j : blocks, v ∈ j.val := by
  obtain ⟨Q,hQ,hv⟩ := Finset.mem_biUnion.mp (h.partition.1.symm ▸ Finset.mem_univ v)
  exact ⟨⟨Q,hQ⟩,hv⟩

/-- Occurrence containing a vertex of the canonical partition. -/
def blockOf (v : V) : blocks := (h.exists_block v).choose

theorem mem_blockOf (v : V) : v ∈ (h.blockOf v).val := (h.exists_block v).choose_spec

theorem blockOf_eq_iff (v : V) (j : blocks) : h.blockOf v = j ↔ v ∈ j.val := by
  refine ⟨fun he => he ▸ h.mem_blockOf v, fun hv => Subtype.ext ?_⟩
  apply h.partition.2.1.elim (h.blockOf v).property j.property
  exact fun hd => Finset.disjoint_left.mp hd (h.mem_blockOf v) hv

theorem blockOf_surjective : Function.Surjective h.blockOf := by
  intro j
  obtain ⟨v,hv⟩ := (h.partition.2.2.1 j j.property).1
  exact ⟨v,(h.blockOf_eq_iff v j).mpr hv⟩

variable {G : PortGraph V E} (h : Peeling G.tail G.head K ε Finset.univ blocks)

/-- Crossing edges in the separator estimate are exactly the wire names
of the boundary pairing. -/
def crossEquiv : G.CrossEdge h.blockOf ≃ crossing G.tail G.head Finset.univ blocks :=
  Equiv.subtypeEquivRight fun e => by
    simp only [crossing, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro hne ⟨Q,hQ,ht,hh⟩
      exact hne (((h.blockOf_eq_iff _ ⟨Q,hQ⟩).mpr ht).trans
        ((h.blockOf_eq_iff _ ⟨Q,hQ⟩).mpr hh).symm)
    · intro hsep he
      exact hsep ⟨_,(h.blockOf (G.head e)).property,
        (h.blockOf_eq_iff _ _).mp he,h.mem_blockOf _⟩

/-- The separator cut budget applies to the actual finite type of exterior wires. -/
theorem cut_budget : (Fintype.card (G.boundaryPairing h.blockOf).Wire : ℝ) ≤ ε * Fintype.card V := by
  let e : (G.boundaryPairing h.blockOf).Wire ≃ crossing G.tail G.head Finset.univ blocks :=
    h.crossEquiv
  rw [Fintype.card_congr e, Fintype.card_coe]
  simpa using h.partition.2.2.2

/-- The original piece has one vertex per member of the peeled block. -/
def oldVertexEquiv (j : blocks) : (G.originalPiece h.blockOf j).Vertex ≃ j.val :=
  Equiv.subtypeEquivRight (fun v => h.blockOf_eq_iff v j)

/-- Each old open piece meets the uniform size bound in the separator lemma. -/
theorem oldVertex_bound (j : blocks) : Fintype.card (G.originalPiece h.blockOf j).Vertex ≤ K := by
  rw [Fintype.card_congr (h.oldVertexEquiv j), Fintype.card_coe]
  exact (h.partition.2.2.1 j j.property).2.2

/-- The induced connectivity of the peeled block supplies paths on its
actual internal port graph, before replacing the block. -/
theorem oldPiece_connected (j : blocks) (r : (G.originalPiece h.blockOf j).Vertex) :
    (G.originalPiece h.blockOf j).graph.ConnectedFrom r := by
  let a := h.oldVertexEquiv j
  let L := (underlying G.tail G.head).induce (j.val : Set V)
  have conn : L.Connected := (h.partition.2.2.1 j j.property).2.1
  intro v
  have hw := (L.reachable_iff_reflTransGen (a r) (a v)).mp (conn.preconnected _ _)
  rw [← a.symm_apply_apply r, ← a.symm_apply_apply v]
  apply Relation.ReflTransGen.lift a.symm _ _ _ hw
  intro x y hadj
  obtain ⟨_,e,⟨ht,hh⟩ | ⟨ht,hh⟩⟩ := (SimpleGraph.induce_adj.mp hadj)
  · let d : G.PatchInternal h.blockOf j :=
      ⟨e,(congrArg h.blockOf ht).trans (a.symm x).property,
        (congrArg h.blockOf hh).trans (a.symm y).property⟩
    exact ⟨d,false,Subtype.ext ht,Subtype.ext hh⟩
  · let d : G.PatchInternal h.blockOf j :=
      ⟨e,(congrArg h.blockOf ht).trans (a.symm y).property,
        (congrArg h.blockOf hh).trans (a.symm x).property⟩
    exact ⟨d,true,Subtype.ext hh,Subtype.ext ht⟩

/-- The actual replacement of the chosen partition satisfies the vertex bound
for one compression step. -/
theorem replacement_size {a N : ℕ} (ha : 0 < a) (hN : Fintype.card V ≤ N)
    (h : Peeling G.tail G.head K (1 / (2 * (a : ℝ))) Finset.univ blocks)
    {r : V} (hconn : G.ConnectedFrom r)
    (P : ∀ j, OpenPiece (G.PatchBoundary h.blockOf j))
    (localSize : ∀ j, Fintype.card (P j).Vertex ≤ max 1 (Fintype.card (G.PatchBoundary h.blockOf j))) :
    Fintype.card (StubPairing.Vertex P) ≤ max 1 (N/a) :=
  (G.boundaryPairing h.blockOf).card_assemble_le_of_cut_budget P ha hN
    (G.boundaryPairing_connected h.blockOf h.blockOf_surjective hconn) localSize h.cut_budget

end PlanarPatch.Peeling

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementAssemblyIso
section
/-! # Relabelling occurrences in a paired assembly

Bijections of occurrences, their internal vertices and wires, and the exterior
wires induce a single bijection of the assembled graphs whenever they carry
the stub pairings to one another.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
namespace PortGraph.StubPairing

universe u
variable {J L : Type u} {S : J → Type u} {D : L → Type u}
  {C : StubPairing S} {C' : StubPairing D} {P : ∀ j, OpenPiece (S j)} {Q : ∀ j, OpenPiece (D j)}

/-- Incidence-preserving coordinate changes on all constituent sets,
including the actual pairing of named, oriented boundary stubs. -/
structure AssemblyIso (C : StubPairing S) (C' : StubPairing D)
    (P : ∀ j, OpenPiece (S j)) (Q : ∀ j, OpenPiece (D j)) where
  occ : J ≃ L
  vertex : ∀ j, (P j).Vertex ≃ (Q (occ j)).Vertex
  wire : ∀ j, (P j).Edge ≃ (Q (occ j)).Edge
  stub : ∀ j, S j ≃ D (occ j)
  outsideWire : C.Wire ≃ C'.Wire
  incidence : ∀ j e b, vertex j ((P j).graph.vertex e b) = (Q (occ j)).graph.vertex (wire j e) b
  attach : ∀ j s, vertex j ((P j).attach s) = (Q (occ j)).attach (stub j s)
  ends : ∀ e b, (Equiv.sigmaCongr occ stub) (C.ends (e,b)) = C'.ends (outsideWire e,b)

namespace AssemblyIso
variable (f : AssemblyIso C C' P Q)

def vertices : Vertex P ≃ Vertex Q := Equiv.sigmaCongr f.occ f.vertex

def edges : C.Edge P ≃ C'.Edge Q := f.outsideWire.sumCongr (Equiv.sigmaCongr f.occ f.wire)

theorem map_incidence (e : C.Edge P) (b : Bool) :
    f.vertices ((C.assemble P).vertex e b) = (C'.assemble Q).vertex (f.edges e) b := by
  rcases e with e | ⟨j,e⟩
  · change _ = (C'.assemble Q).vertex (.inl (f.outsideWire e)) b
    rw [vertex_exterior, vertex_exterior]
    let land (u : Σ j, D j) : Vertex Q := ⟨u.1,(Q u.1).attach u.2⟩
    exact (congrArg (Sigma.mk (f.occ (C.ends (e,b)).1)) (f.attach _ _)).trans
      (congrArg land (f.ends e b))
  · change _ = (C'.assemble Q).vertex (.inr ⟨f.occ j,f.wire j e⟩) b
    rw [vertex_internal,vertex_internal]
    exact congrArg (Sigma.mk _) (f.incidence j e b)

variable [Fintype J] [Fintype L] [DecidableEq (Vertex P)] [DecidableEq (Vertex Q)]

/-- A relabelling of all the assembly data preserves the rooted map as soon
as the marked root and the port numbers of corresponding ends agree. -/
def rootedIso (M : RootedMap (Vertex P) (C.Edge P)) (H : RootedMap (Vertex Q) (C'.Edge Q))
    (src : M.graph = C.assemble P) (dst : H.graph = C'.assemble Q)
    (root : f.vertices M.root = H.root)
    (number : ∀ e b, M.portNumber e b = H.portNumber (f.edges e) b) : M.Iso H :=
  ⟨f.vertices,f.edges,fun e b => by rw [src,dst]; exact f.map_incidence e b,root,number⟩

omit [Fintype J] [Fintype L] [DecidableEq (Vertex P)] [DecidableEq (Vertex Q)] in
/-- A label with a component depending on its record and index transports
with its actual local vertex. -/
theorem labels_eq {B : Type*} (z : ∀ j, (P j).Vertex → B) (w : ∀ j, (Q j).Vertex → B)
    (h : ∀ j v, z j v = w (f.occ j) (f.vertex j v)) (v : Vertex P) :
    z v.1 v.2 = w (f.vertices v).1 (f.vertices v).2 := h _ _

end AssemblyIso
end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0183
section
-- SOURCE OAI.Geometry.HyperbolicGroups.WordPicture
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable {A : Type u}

def invLetter (a : A × Bool) : A × Bool := (a.1,!a.2)
@[simp] lemma invLetter_invLetter (a : A × Bool) : invLetter (invLetter a) = a := by
  rcases a with ⟨a,b⟩; cases b <;> rfl

def SymmetricRelator (R : Set (Word A)) (w : Word A) : Prop :=
  w ∈ R ∨ FreeGroup.invRev w ∈ R

lemma symmetricRelator_inv {R : Set (Word A)} {w : Word A} (h : SymmetricRelator R w) :
    SymmetricRelator R (FreeGroup.invRev w) := by
  rcases h with h | h
  · exact Or.inr (by simpa using h)
  · exact Or.inl h

/-- Finite, genuinely genus-zero van Kampen side-pairings, with a literal
outside word and enumerated indexed relator boundaries on every interior
face. There is no disk-existence or isoperimetric field. -/
structure WordPicture (R : Set (Word A)) (w : Word A) where
  Dart : Type
  [finite : Fintype Dart]
  [decEq : DecidableEq Dart]
  pairing : PictureMap Dart
  genusZero : pairing.GenusZero
  label : Dart → A × Bool
  paired : ∀ x, label (pairing.edge x) = invLetter (label x)
  outside : List Dart
  boundary : IsBoundary pairing.face outside
  word : outside.map label = w
  interior : ∀ x, x ∉ outside → ∃ xs : List Dart,
    IsBoundary pairing.face xs ∧ x ∈ xs ∧ SymmetricRelator R (xs.map label)
attribute [instance] WordPicture.finite WordPicture.decEq

namespace WordPicture
variable {R : Set (Word A)} {w : Word A} (P : WordPicture R w)

lemma respects : P.pairing.Respects P.label (fun _ => ()) invLetter :=
  ⟨fun _ => rfl,P.paired⟩

def mirror : WordPicture R (FreeGroup.invRev w) where
  Dart := P.Dart
  pairing := P.pairing.mirror
  genusZero := P.pairing.mirror_genusZero P.genusZero
  label := invLetter ∘ P.label
  paired := fun x => by
    change invLetter (P.label (P.pairing.edge x)) = invLetter (invLetter (P.label x))
    rw [P.paired]
  outside := P.outside.reverse
  boundary := P.boundary.reverse
  word := by
    simp only [List.map_reverse,List.map_map,← P.word,FreeGroup.invRev]
    rfl
  interior := by
    intro x hx
    have hx' : x ∉ P.outside := by simpa using hx
    obtain ⟨xs,hs,hm,hr⟩ := P.interior x hx'
    refine ⟨xs.reverse,hs.reverse,by simpa using hm,?_⟩
    convert symmetricRelator_inv hr using 1
    simp only [List.map_reverse,List.map_map,FreeGroup.invRev]
    rfl

/-- No faces are required to fill the empty word. -/
def empty (R : Set (Word A)) : WordPicture R [] where
  Dart := PEmpty
  pairing := {
    face := 1
    edge := 1
    edge_sq := one_mul _
    edge_ne := fun x => PEmpty.elim x }
  genusZero := by
    simp only [PictureMap.GenusZero,PictureMap.euler,PictureMap.vertex,
      cycles,defect,Fintype.card_pempty,one_mul,support_one,Finset.card_empty,
      cycleType_one,Multiset.card_zero,Nat.cast_zero,sub_zero,add_zero,Int.zero_ediv,
      zero_eq_mul]
    right
    norm_cast
    apply Nat.card_eq_zero.mpr
    exact Or.inl ⟨fun x => Quotient.inductionOn x (fun x => PEmpty.elim x)⟩
  label := PEmpty.elim
  paired := fun x => PEmpty.elim x
  outside := []
  boundary := ⟨by simp,fun _ h => False.elim (List.not_mem_nil h)⟩
  word := rfl
  interior := fun x => PEmpty.elim x

end WordPicture
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordPictureBase
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

lemma finRange_boundary (n : ℕ) : IsBoundary (finRotate n) (List.finRange n) := by
  refine ⟨List.nodup_finRange n,?_⟩
  intro x _
  let : NeZero n := x.neZero
  have hi : x.val < (List.finRange n).length := by simp
  have hh := List.formPerm_apply_getElem (List.finRange n) (List.nodup_finRange n) x.val hi
  simp only [List.length_finRange,List.getElem_finRange] at hh
  have he : (List.finRange n).formPerm x = ⟨(x.val+1)%n,Nat.mod_lt _ (NeZero.pos n)⟩ := hh
  rw [he,finRotate_apply]
  apply Fin.ext
  change (x.val + 1 % n) % n = (x.val + 1) % n
  exact Nat.add_mod_mod _ _ _

end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w : Word A}
namespace WordPicture

/-- The two sides of a genuine relator disk and its distinguished exterior.
Every side is separately indexed, even when its letter is repeated. -/
def polygon (hw : w ∈ R) (hne : w ≠ []) : WordPicture R w where
  Dart := Bool × Fin w.length
  pairing := PolygonSphere.pairing (finRotate w.length)
  genusZero := PolygonSphere.genusZero _
    (fun i j => (finRange_boundary _).sameCycle (List.mem_finRange i) (List.mem_finRange j))
    ⟨0,List.length_pos_iff.mpr hne⟩
  label := fun x => if x.1 then w[x.2.val] else invLetter w[x.2.val]
  paired := by
    rintro ⟨b,i⟩
    cases b <;> simp [PolygonSphere.pairing,PolygonSphere.flip,invLetter_invLetter]
  outside := (List.finRange w.length).map (fun i => (true,i))
  boundary := (finRange_boundary _).map (fun i => (true,i))
    (fun i j h => congrArg Prod.snd h) (fun _ => rfl)
  word := by
    simp only [List.map_map,Function.comp_def,ite_true]
    exact List.map_getElem_finRange w
  interior := by
    rintro ⟨b,i⟩ hx
    cases b with
    | true => exact False.elim (hx (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
    | false =>
      refine ⟨(List.finRange w.length).reverse.map (fun i => (false,i)),
        (finRange_boundary _).reverse.map (fun i => (false,i))
          (fun i j h => congrArg Prod.snd h) (fun _ => rfl),?_,?_⟩
      · exact List.mem_map.mpr ⟨i,by simp,rfl⟩
      · have he : List.map (fun x : Bool × Fin w.length => if x.1 then w[x.2.val] else invLetter w[x.2.val])
            ((List.finRange w.length).reverse.map (fun i => (false,i))) = FreeGroup.invRev w := by
          simp only [List.map_map,Function.comp_def,Bool.false_eq_true,ite_false,List.map_reverse]
          change ((List.finRange w.length).map (invLetter ∘ fun i => w[i.val])).reverse = _
          rw [← List.map_map,List.map_getElem_finRange]
          rfl
        rw [he]
        exact Or.inr (by simpa using hw)

lemma of_relator (hw : w ∈ R) : Nonempty (WordPicture R w) := by
  by_cases h : w = []
  · subst w; exact ⟨empty R⟩
  · exact ⟨polygon hw h⟩

/-- A freely canceling pair is the boundary of a single thickened edge,
with no interior cell. -/
def freePair (R : Set (Word A)) (a : A × Bool) : WordPicture R [a,invLetter a] where
  Dart := Bool
  pairing := {
    face := swap false true
    edge := swap false true
    edge_sq := swap_mul_self _ _
    edge_ne := by intro b; cases b <;> decide }
  genusZero := by
    let M : PictureMap Bool := {
      face := swap false true
      edge := swap false true
      edge_sq := swap_mul_self _ _
      edge_ne := by intro b; cases b <;> decide }
    change M.GenusZero
    have hc : ∀ x y, M.components x y := by
      intro x y
      cases x <;> cases y
      · exact M.components.refl' _
      · exact M.edge_le_components (SameCycle.rfl (f := M.edge) (x := false)).apply_right
      · exact M.edge_le_components (SameCycle.rfl (f := M.edge) (x := true)).apply_right
      · exact M.components.refl' _
    let : Subsingleton (Quotient M.components) := ⟨by
      intro x y
      induction x,y using Quotient.inductionOn₂ with
      | h x y => exact Quotient.sound (hc x y)⟩
    have hd : Nat.card (Quotient M.components) = 1 := Nat.card_unique
    change M.euler = 2 * (Nat.card (Quotient M.components) : ℤ)
    rw [hd]
    norm_num [M,PictureMap.euler,PictureMap.vertex,cycles,defect]
    rw [isSwap_iff_cycleType.mp (show (swap false true).IsSwap from ⟨false,true,by decide,rfl⟩)]
    norm_num
  label := fun b => if b then invLetter a else a
  paired := by
    intro b
    cases b <;> simp [invLetter_invLetter]
  outside := [false,true]
  boundary := ⟨by simp,fun _ _ => rfl⟩
  word := rfl
  interior := by intro b hb; cases b <;> exact False.elim (hb (by simp))

end WordPicture
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordPictureAppend
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
namespace IsBoundary
variable {D : Type*} [DecidableEq D] {f : Perm D} {xs ys : List D}
lemma splice_nonempty (hx : IsBoundary f xs) (hy : IsBoundary f ys)
    (hxn : xs ≠ []) (hyn : ys ≠ []) (hd : ∀ x ∈ xs, x ∉ ys) :
    IsBoundary (f * swap (xs.getLast hxn) (ys.getLast hyn)) (xs++ys) := by
  obtain ⟨b,r,rfl⟩ := List.exists_cons_of_ne_nil hyn
  have h := splice_append (l := xs.dropLast) (a := xs.getLast hxn)
    (by simpa only [List.dropLast_append_getLast] using hx) hy
    (by simpa only [List.dropLast_append_getLast] using hd)
  simpa only [List.dropLast_append_getLast] using h
lemma splice_away (hx : IsBoundary f xs) {a b : D} (ha : a ∉ xs) (hb : b ∉ xs) :
    IsBoundary (f * swap a b) xs := by
  refine ⟨hx.nodup,?_⟩
  intro x hm
  have hxa : x ≠ a := fun h => ha (h ▸ hm)
  have hxb : x ≠ b := fun h => hb (h ▸ hm)
  rw [mul_apply,swap_apply_of_ne_of_ne hxa hxb]
  exact hx.turn x hm
end IsBoundary
end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {u v : Word A}
namespace WordPicture
variable (P : WordPicture R u) (Q : WordPicture R v)

/-- Literal concatenation by a genus-zero connected sum at exterior corners. -/
def appendNonempty (hp : P.outside ≠ []) (hq : Q.outside ≠ []) : WordPicture R (u++v) where
  Dart := P.Dart ⊕ Q.Dart
  pairing := (P.pairing.sum Q.pairing).splice
    (Sum.inl (P.outside.getLast hp)) (Sum.inr (Q.outside.getLast hq))
  genusZero := (P.pairing.sum Q.pairing).splice_genusZero
    (P.pairing.sum_genusZero Q.pairing P.genusZero Q.genusZero) _ _
    (P.pairing.sum_not_components Q.pairing _ _)
  label := Sum.elim P.label Q.label
  paired := by
    intro x; cases x with
    | inl x => exact P.paired x
    | inr x => exact Q.paired x
  outside := P.outside.map Sum.inl ++ Q.outside.map Sum.inr
  boundary := by
    have hp' : P.outside.map (Sum.inl (β := Q.Dart)) ≠ [] := by simpa using hp
    have hq' : Q.outside.map (Sum.inr (α := P.Dart)) ≠ [] := by simpa using hq
    have h := IsBoundary.splice_nonempty
      (P.boundary.map (g := (P.pairing.sum Q.pairing).face) (Sum.inl (β := Q.Dart)) Sum.inl_injective (fun _ => rfl))
      (Q.boundary.map (g := (P.pairing.sum Q.pairing).face) (Sum.inr (α := P.Dart)) Sum.inr_injective (fun _ => rfl))
      hp' hq' (by simp only [List.mem_map]; rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩; cases he)
    simpa only [List.getLast_map,PictureMap.splice] using h
  word := by simp only [List.map_append,List.map_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr,P.word,Q.word]
  interior := by
    intro z hz
    cases z with
    | inl x =>
      have hx : x ∉ P.outside := by intro hx; exact hz (List.mem_append_left _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
      obtain ⟨xs,hxs,hxm,hr⟩ := P.interior x hx
      have hdis : ∀ a ∈ xs, a ∉ P.outside := by
        intro a ha hoa
        exact hx (P.boundary.mem_of_sameCycle hoa (hxs.sameCycle ha hxm))
      refine ⟨xs.map Sum.inl,?_,List.mem_map.mpr ⟨x,hxm,rfl⟩,?_⟩
      · exact (hxs.map (Sum.inl (β := Q.Dart)) Sum.inl_injective (fun _ => rfl)).splice_away
          (by simp only [List.mem_map]; rintro ⟨y,hy,he⟩; exact hdis y hy (Sum.inl.inj he ▸ List.getLast_mem hp))
          (by simp)
      · simpa only [List.map_map,Function.comp_def,Sum.elim_inl] using hr
    | inr x =>
      have hx : x ∉ Q.outside := by intro hx; exact hz (List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
      obtain ⟨xs,hxs,hxm,hr⟩ := Q.interior x hx
      have hdis : ∀ a ∈ xs, a ∉ Q.outside := by
        intro a ha hoa
        exact hx (Q.boundary.mem_of_sameCycle hoa (hxs.sameCycle ha hxm))
      refine ⟨xs.map Sum.inr,?_,List.mem_map.mpr ⟨x,hxm,rfl⟩,?_⟩
      · exact (hxs.map (Sum.inr (α := P.Dart)) Sum.inr_injective (fun _ => rfl)).splice_away
          (by simp)
          (by simp only [List.mem_map]; rintro ⟨y,hy,he⟩; exact hdis y hy (Sum.inr.inj he ▸ List.getLast_mem hq))
      · simpa only [List.map_map,Function.comp_def,Sum.elim_inr] using hr

def append : WordPicture R (u++v) := by
  by_cases hp : P.outside = []
  · have hu : u = [] := by rw [← P.word,hp]; rfl
    simpa only [hu,List.nil_append] using Q
  by_cases hq : Q.outside = []
  · have hv : v = [] := by rw [← Q.word,hq]; rfl
    simpa only [hv,List.append_nil] using P
  exact P.appendNonempty Q hp hq
end WordPicture
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedWordPicture
section
namespace OAI

/-! Persistent cell identities on word pictures. Unlike a bare relator witness,
this marking remembers which actual cell each interior face uses. -/
noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V : Type*}
  {R : Set (Word E)} {w : Word E}
  (B : PolygonTarget.Boundary C (E × Bool) V) (P : WordPicture R w)

structure Indexing where
  index : P.Dart → Option B.Side
  outside : ∀ x, index x = none ↔ x ∈ P.outside
  commute : ∀ x, index (P.pairing.face x) = (index x).map B.next
  injective : ∀ {x y : P.Dart}, P.pairing.face.SameCycle x y →
    ∀ s, index x = some s → index y = some s → x = y
  label : ∀ x s, index x = some s → P.label x = B.sideLabel s

namespace Indexing
variable {B P} (I : Indexing B P)

include I in
lemma outside_face (x : P.Dart) : P.pairing.face x ∈ P.outside ↔ x ∈ P.outside := by
  rw [← I.outside, I.commute, Option.map_eq_none_iff, I.outside]

lemma commute_inv (x : P.Dart) :
    I.index (P.pairing.face⁻¹ x) = (I.index x).map B.next.symm := by
  have hh := I.commute (P.pairing.face⁻¹ x)
  simp only [Perm.inv_def,Equiv.apply_symm_apply] at hh
  rw [hh,Option.map_map]
  simp only [Function.comp_def,Perm.inv_def,Equiv.symm_apply_apply]
  cases I.index (P.pairing.face.symm x) <;> rfl

lemma reverse_prev (s : B.Side) : B.opposite (B.next⁻¹ s) = B.next (B.opposite s) := by
  have hh := congrArg B.next (B.reverse_next (B.next⁻¹ s))
  simpa only [Perm.inv_def,Equiv.apply_symm_apply] using hh.symm

def mirror (hrev : B.rev = invLetter) : Indexing B P.mirror where
  index x := (I.index x).map B.opposite
  outside x := by
    change P.Dart at x
    change (I.index x).map B.opposite = none ↔ x ∈ P.outside.reverse
    rw [Option.map_eq_none_iff,I.outside,List.mem_reverse]
  commute x := by
    change P.Dart at x
    change (I.index (P.pairing.face⁻¹ x)).map B.opposite = _
    rw [I.commute_inv,Option.map_map,Option.map_map]
    congr 1
    funext s
    exact reverse_prev s
  injective hxy s hx hy := by
    obtain ⟨a,ha,has⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨b,hb,hbs⟩ := Option.map_eq_some_iff.mp hy
    have he : a = b := B.opposite.injective (has.trans hbs.symm)
    exact I.injective (sameCycle_inv.mp hxy) a ha (he ▸ hb)
  label x s hx := by
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hx
    change invLetter (P.label x) = _
    rw [I.label x a ha,B.edge_opposite,hrev]

variable {A : Type*} [AddCommGroup A]

/-- Count one marked corner of every interior face. Exterior corners contribute
zero. This uses independent cell coefficients, not the word image. -/
def cornerWeight (weight : C → A) (s : Option B.Side) : A :=
  match s with
  | none => 0
  | some s => if s.2.2.val = 0 then B.weight weight s else 0

def chain (weight : C → A) : A := ∑ x : P.Dart, cornerWeight weight (I.index x)

lemma cornerWeight_opposite (weight : C → A) (s : Option B.Side) :
    cornerWeight weight (s.map B.opposite) = - cornerWeight weight s := by
  cases s with
  | none => exact (neg_zero).symm
  | some s =>
    rcases s with ⟨c,b,i⟩
    by_cases hi : i.val = 0 <;> cases b <;>
      simp [cornerWeight,PolygonTarget.Boundary.opposite,PolygonTarget.Boundary.weight,hi]

lemma mirror_chain (hrev : B.rev = invLetter) (weight : C → A) :
    (I.mirror hrev).chain weight = - I.chain weight := by
  change (∑ x : P.Dart, cornerWeight weight ((I.index x).map B.opposite)) = _
  simp only [cornerWeight_opposite,Finset.sum_neg_distrib,chain]

end Indexing
end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PolygonBoundaryList
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C L V : Type*} (B : PolygonTarget.Boundary C L V)

/-- The literal positive indexed attaching word, with no quotienting of
repeated labels or cyclic starting positions. -/
def positiveSides (c : C) : List B.Side :=
  (List.finRange (B.size c)).map (fun i => ⟨c,true,i⟩)

def attachingWord (c : C) : List L := List.ofFn (B.label c)

lemma positiveSides_boundary (c : C) : IsBoundary B.next (B.positiveSides c) := by
  change IsBoundary B.next ((List.finRange (B.size c)).map (fun i => (⟨c,true,i⟩ : B.Side)))
  apply (finRange_boundary (B.size c)).map (fun i : Fin (B.size c) => (⟨c,true,i⟩ : B.Side))
  · intro x y h
    exact Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2) |>.2
  · intro x
    rfl

lemma positiveSides_label (c : C) : (B.positiveSides c).map B.sideLabel = B.attachingWord c := by
  simp only [positiveSides,List.map_map,sideLabel,Function.comp_def,ite_true]
  exact List.ofFn_eq_map.symm

lemma positiveSides_mem (c : C) {s : B.Side} (hs : s ∈ B.positiveSides c) :
    s.1 = c ∧ s.2.1 = true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  exact ⟨rfl,rfl⟩

variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → L)
  (closed : ∀ i, B.start (word (finRotate ell i)) = B.start (B.rev (word i)))

/-- A single additional outside polygon, with a separate cell index. -/
def withOutside : PolygonTarget.Boundary (C ⊕ Unit) L V where
  size := Sum.elim B.size (fun _ => ell)
  positive := by rintro (c | c); exact B.positive c; exact hell
  label := fun c => match c with | .inl c => B.label c | .inr _ => word
  start := B.start
  rev := B.rev
  inv := B.inv
  closed := by rintro (c | c) i; exact B.closed c i; exact closed i

/-- `none` marks every genuine target cell, while the two exterior
orientations remain separately identifiable. -/
def outsideTag : (B.withOutside ell hell word closed).Side → Option Bool :=
  fun s => match s.1 with | .inl _ => none | .inr _ => some s.2.1

lemma positive_inside_tag (c : C) (s : (B.withOutside ell hell word closed).Side)
    (hs : s ∈ (B.withOutside ell hell word closed).positiveSides (.inl c)) :
    B.outsideTag ell hell word closed s = none ∧
    B.outsideTag ell hell word closed ((B.withOutside ell hell word closed).opposite s) = none := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  exact ⟨rfl,rfl⟩

lemma positive_outside_tag (s : (B.withOutside ell hell word closed).Side)
    (hs : s ∈ (B.withOutside ell hell word closed).positiveSides (.inr ())) :
    B.outsideTag ell hell word closed s = some true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  rfl

end HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordPictureExist
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
namespace IsBoundary
variable {D : Type*} [DecidableEq D] {f : Perm D} {xs : List D}
lemma rotate (h : IsBoundary f xs) (n : ℕ) : IsBoundary f (xs.rotate n) := by
  refine ⟨by simpa using h.nodup,?_⟩
  intro x hx
  rw [List.formPerm_rotate _ h.nodup]
  exact h.turn x (List.mem_rotate.mp hx)
end IsBoundary
end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w : Word A}
namespace WordPicture
variable (P : WordPicture R w)

def rotate (n : ℕ) : WordPicture R (w.rotate n) where
  Dart := P.Dart
  pairing := P.pairing
  genusZero := P.genusZero
  label := P.label
  paired := P.paired
  outside := P.outside.rotate n
  boundary := P.boundary.rotate n
  word := by rw [List.map_rotate,P.word]
  interior := by intro x hx; exact P.interior x (by simpa using hx)

def conjugateLetter (a : A × Bool) : WordPicture R (a::(w++[invLetter a])) := by
  have P' := (P.append (freePair R (invLetter a))).rotate (w.length+1)
  have he : (w++[invLetter a,invLetter (invLetter a)]).rotate (w.length+1) =
      a::(w++[invLetter a]) := by
    rw [invLetter_invLetter]
    have hh := List.rotate_append_length_eq (w++[invLetter a]) [a]
    simpa only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] using hh
  rw [he] at P'
  exact P'

def conjugate (q : Word A) : WordPicture R (q++w++FreeGroup.invRev q) := by
  induction q with
  | nil => simpa using P
  | cons a q ih =>
    have h := ih.conjugateLetter a
    rw [FreeGroup.invRev_cons,show FreeGroup.invRev [a] = [invLetter a] from rfl]
    simpa only [List.cons_append,List.append_assoc] using h
end WordPicture

/-- Elements represented by actual finite genus-zero diagrams. The subgroup
and its normality are proved by gluing, reflecting and attaching a whisker. -/
def pictureSubgroup (R : Set (Word A)) : Subgroup (FreeGroup A) where
  carrier := {g | ∃ w, FreeGroup.mk w = g ∧ Nonempty (WordPicture R w)}
  one_mem' := ⟨[],rfl,⟨WordPicture.empty R⟩⟩
  mul_mem' := by
    rintro _ _ ⟨u,rfl,⟨P⟩⟩ ⟨v,rfl,⟨Q⟩⟩
    exact ⟨u++v,rfl,⟨P.append Q⟩⟩
  inv_mem' := by
    rintro _ ⟨u,rfl,⟨P⟩⟩
    exact ⟨FreeGroup.invRev u,rfl,⟨P.mirror⟩⟩

instance (R : Set (Word A)) : (pictureSubgroup R).Normal where
  conj_mem := by
    rintro _ ⟨u,rfl,⟨P⟩⟩ g
    obtain ⟨q,rfl⟩ := Quot.exists_rep g
    exact ⟨q++u++FreeGroup.invRev q,rfl,⟨P.conjugate q⟩⟩

/-- Van Kampen realization at the freely represented boundary level: every
null element has an actual finite genus-zero side-pairing with only the
specified relator faces. The next literal-boundary step is free folding. -/
theorem picture_existence {R : Set (Word A)} (w : Word A)
    (h : PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) :
    ∃ v, FreeGroup.mk v = FreeGroup.mk w ∧ Nonempty (WordPicture R v) := by
  apply (Subgroup.normalClosure_le_normal (N := pictureSubgroup R) ?_) (PresentedGroup.mk_eq_one_iff.mp h)
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨v,rfl,WordPicture.of_relator hv⟩

end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedPictureAppend
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V : Type*} {R : Set (Word E)} {u v : Word E}
  {B : PolygonTarget.Boundary C (E × Bool) V}
  {P : WordPicture R u} {Q : WordPicture R v}
namespace Indexing
variable (I : Indexing B P) (J : Indexing B Q)
  (hp : P.outside ≠ []) (hq : Q.outside ≠ [])

lemma append_left_boundary {x : P.Dart} (hx : x ∉ P.outside) :
    ∃ xs : List P.Dart, IsBoundary P.pairing.face xs ∧ x ∈ xs ∧
      IsBoundary (P.appendNonempty Q hp hq).pairing.face (xs.map Sum.inl) := by
  obtain ⟨xs,hs,hxm,_⟩ := P.interior x hx
  have hdis : ∀ a ∈ xs, a ∉ P.outside := by
    intro a ha hoa
    exact hx (P.boundary.mem_of_sameCycle hoa (hs.sameCycle ha hxm))
  refine ⟨xs,hs,hxm,?_⟩
  exact (hs.map (Sum.inl (β := Q.Dart)) Sum.inl_injective (fun _ => rfl)).splice_away
    (by simp only [List.mem_map]; rintro ⟨y,hy,he⟩
        exact hdis y hy (Sum.inl.inj he ▸ List.getLast_mem hp))
    (by simp)

lemma append_right_boundary {x : Q.Dart} (hx : x ∉ Q.outside) :
    ∃ xs : List Q.Dart, IsBoundary Q.pairing.face xs ∧ x ∈ xs ∧
      IsBoundary (P.appendNonempty Q hp hq).pairing.face (xs.map Sum.inr) := by
  obtain ⟨xs,hs,hxm,_⟩ := Q.interior x hx
  have hdis : ∀ a ∈ xs, a ∉ Q.outside := by
    intro a ha hoa
    exact hx (Q.boundary.mem_of_sameCycle hoa (hs.sameCycle ha hxm))
  refine ⟨xs,hs,hxm,?_⟩
  exact (hs.map (Sum.inr (α := P.Dart)) Sum.inr_injective (fun _ => rfl)).splice_away
    (by simp)
    (by simp only [List.mem_map]; rintro ⟨y,hy,he⟩
        exact hdis y hy (Sum.inr.inj he ▸ List.getLast_mem hq))

def appendNonempty : Indexing B (P.appendNonempty Q hp hq) where
  index := Sum.elim I.index J.index
  outside x := by
    change P.Dart ⊕ Q.Dart at x
    change Sum.elim I.index J.index x = none ↔
      x ∈ P.outside.map Sum.inl ++ Q.outside.map Sum.inr
    have hmem {α β : Type} (xs : List α) (ys : List β) (z : α ⊕ β) :
        Sum.elim (fun x => x ∈ xs) (fun y => y ∈ ys) z ↔
          z ∈ xs.map Sum.inl ++ ys.map Sum.inr := by
      cases z <;> simp
    cases x with
    | inl x => exact (I.outside x).trans (hmem P.outside Q.outside (.inl x))
    | inr x => exact (J.outside x).trans (hmem P.outside Q.outside (.inr x))
  commute x := by
    change P.Dart ⊕ Q.Dart at x
    let j := Sum.elim I.index J.index
    let a : P.Dart ⊕ Q.Dart := .inl (P.outside.getLast hp)
    let b : P.Dart ⊕ Q.Dart := .inr (Q.outside.getLast hq)
    have ha : j a = none := (I.outside _).mpr (List.getLast_mem hp)
    have hb : j b = none := (J.outside _).mpr (List.getLast_mem hq)
    have hs : j (swap a b x) = j x := by
      by_cases hxa : x = a
      · subst x; rw [swap_apply_left,ha,hb]
      by_cases hxb : x = b
      · subst x; rw [swap_apply_right,ha,hb]
      rw [swap_apply_of_ne_of_ne hxa hxb]
    have hc : ∀ z, j ((P.pairing.sum Q.pairing).face z) = (j z).map B.next := by
      intro z; cases z with
      | inl z => exact I.commute z
      | inr z => exact J.commute z
    exact (hc (swap a b x)).trans (congrArg (Option.map B.next) hs)
  injective := by
    intro x y hxy s hx hy
    change P.Dart ⊕ Q.Dart at x y
    cases x with
    | inl x =>
      have hxo : x ∉ P.outside := by
        intro h; have hh : some s = none := hx.symm.trans ((I.outside x).mpr h); cases hh
      obtain ⟨xs,hs,hxm,hms⟩ := append_left_boundary hp hq hxo
      obtain ⟨y',hy',he⟩ := List.mem_map.mp
        (hms.mem_of_sameCycle (List.mem_map.mpr ⟨x,hxm,rfl⟩) hxy)
      subst y
      exact congrArg Sum.inl (I.injective (hs.sameCycle hxm hy') s hx hy)
    | inr x =>
      have hxo : x ∉ Q.outside := by
        intro h; have hh : some s = none := hx.symm.trans ((J.outside x).mpr h); cases hh
      obtain ⟨xs,hs,hxm,hms⟩ := append_right_boundary hp hq hxo
      obtain ⟨y',hy',he⟩ := List.mem_map.mp
        (hms.mem_of_sameCycle (List.mem_map.mpr ⟨x,hxm,rfl⟩) hxy)
      subst y
      exact congrArg Sum.inr (J.injective (hs.sameCycle hxm hy') s hx hy)
  label x s hx := by
    cases x with
    | inl x => exact I.label x s hx
    | inr x => exact J.label x s hx

variable {A : Type*} [AddCommGroup A]
lemma append_chain (weight : C → A) :
    (I.appendNonempty J hp hq).chain weight = I.chain weight + J.chain weight := by
  change (∑ x : P.Dart ⊕ Q.Dart, cornerWeight weight (Sum.elim I.index J.index x)) = _
  rw [Fintype.sum_sum_type]
  rfl

end Indexing
end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedPictureBasic
section
namespace OAI

/-! Exact cell disks, free spurs and cyclic basepoint changes with persistent
cell-side identities. -/
noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V A : Type*} [AddCommGroup A]
  {R : Set (Word E)} {w : Word E} {B : PolygonTarget.Boundary C (E × Bool) V}

namespace Indexing

def empty (B : PolygonTarget.Boundary C (E × Bool) V) (R : Set (Word E)) :
    Indexing B (WordPicture.empty R) where
  index := PEmpty.elim
  outside := fun x => PEmpty.elim x
  commute := fun x => PEmpty.elim x
  injective := fun {x} => PEmpty.elim x
  label := fun x => PEmpty.elim x

lemma empty_chain (weight : C → A) : (empty B R).chain weight = 0 := by
  change (∑ x : PEmpty, cornerWeight (B := B) weight (PEmpty.elim x)) = 0
  exact Finset.sum_eq_zero (fun x _ => PEmpty.elim x)

def freePair (B : PolygonTarget.Boundary C (E × Bool) V) (R : Set (Word E)) (a : E × Bool) :
    Indexing B (WordPicture.freePair R a) where
  index _ := none
  outside x := by
    change Bool at x
    change (none : Option B.Side) = none ↔ x ∈ ([false,true] : List Bool)
    refine iff_of_true rfl ?_
    cases x with
    | false => exact List.mem_cons_self
    | true => exact List.mem_cons_of_mem _ List.mem_cons_self
  commute _ := rfl
  injective := by intros; contradiction
  label := by intros; contradiction

lemma freePair_chain (weight : C → A) (a : E × Bool) : (freePair B R a).chain weight = 0 := by
  simp [chain,freePair,cornerWeight]

def rotate {P : WordPicture R w} (I : Indexing B P) (k : ℕ) : Indexing B (P.rotate k) where
  index := I.index
  outside x := by
    change P.Dart at x
    exact (I.outside x).trans List.mem_rotate.symm
  commute := I.commute
  injective := I.injective
  label := I.label

lemma rotate_chain {P : WordPicture R w} (I : Indexing B P) (weight : C → A) (k : ℕ) :
    (I.rotate k).chain weight = I.chain weight := rfl
end Indexing

variable (B) (hrev : B.rev = invLetter) (c : C)
/-- The literal indicated cell, not a reselected word-equivalent relator. -/
def cellDisk : WordPicture (Set.range B.attachingWord) (B.attachingWord c) where
  Dart := Bool × Fin (B.size c)
  pairing := PolygonSphere.pairing (finRotate (B.size c))
  genusZero := PolygonSphere.genusZero _
    (fun i j => (finRange_boundary _).sameCycle (List.mem_finRange i) (List.mem_finRange j))
    ⟨0,B.positive c⟩
  label x := if x.1 then B.label c x.2 else invLetter (B.label c x.2)
  paired := by
    rintro ⟨b,i⟩
    cases b <;> simp [PolygonSphere.pairing,PolygonSphere.flip,invLetter_invLetter]
  outside := (List.finRange (B.size c)).map (fun i => (true,i))
  boundary := (finRange_boundary _).map (fun i => (true,i))
    (fun i j h => congrArg Prod.snd h) (fun _ => rfl)
  word := by
    simp only [List.map_map,Function.comp_def,ite_true]
    exact List.ofFn_eq_map.symm
  interior := by
    rintro ⟨b,i⟩ hx
    cases b with
    | true => exact False.elim (hx (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
    | false =>
      refine ⟨(List.finRange (B.size c)).reverse.map (fun i => (false,i)),
        (finRange_boundary _).reverse.map (fun i => (false,i))
          (fun i j h => congrArg Prod.snd h) (fun _ => rfl),?_,?_⟩
      · exact List.mem_map.mpr ⟨i,by simp,rfl⟩
      · right
        refine ⟨c,?_⟩
        simp only [List.map_map,Function.comp_def,Bool.false_eq_true,ite_false,List.map_reverse]
        symm
        change FreeGroup.invRev (((List.finRange (B.size c)).map (invLetter ∘ B.label c)).reverse) = _
        rw [←List.map_map,←List.ofFn_eq_map]
        change FreeGroup.invRev (FreeGroup.invRev (B.attachingWord c)) = _
        exact FreeGroup.invRev_invRev

def cellDiskIndex : Indexing B (cellDisk B c) where
  index x := if x.1 then none else some ⟨c,false,x.2⟩
  outside x := by
    change Bool × Fin (B.size c) at x
    rcases x with ⟨b,i⟩
    have ht : (true,i) ∈ (List.finRange (B.size c)).map (fun j => (true,j)) :=
      List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    have hf : (false,i) ∉ (List.finRange (B.size c)).map (fun j => (true,j)) := by
      rintro h
      obtain ⟨j,_,he⟩ := List.mem_map.mp h
      have he := congrArg Prod.fst he
      cases he
    cases b with
    | false => exact iff_of_false (Option.some_ne_none _) hf
    | true => exact iff_of_true rfl ht
  commute x := by
    rcases x with ⟨b,i⟩
    cases b <;> rfl
  injective := by
    rintro ⟨b,i⟩ ⟨b',j⟩ hxy s hi hj
    cases b <;> cases b' <;> simp only [Bool.false_eq_true,ite_false,ite_true,Option.some.injEq,
      reduceCtorEq] at hi hj
    subst s
    have hij : i = j := by simpa using hj.symm
    exact congrArg (fun k => (false,k)) hij
  label x s hx := by
    rcases x with ⟨b,i⟩
    cases b with
    | true => contradiction
    | false =>
      simp only [Bool.false_eq_true,ite_false,Option.some.injEq] at hx
      subst s
      change invLetter (B.label c i) = B.rev (B.label c i)
      rw [hrev]

lemma cellDisk_chain (weight : C → A) :
    (cellDiskIndex B hrev c).chain weight = -weight c := by
  classical
  change (∑ x : Bool × Fin (B.size c), Indexing.cornerWeight weight
    (if x.1 then none else some ⟨c,false,x.2⟩)) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,Indexing.cornerWeight,
    PolygonTarget.Boundary.weight,Finset.sum_const_zero]
  have he : (∑ i : Fin (B.size c), if i.val = 0 then -weight c else 0) = -weight c := by
    have hh : ∀ i : Fin (B.size c), i.val = 0 ↔ i = ⟨0,B.positive c⟩ := fun i => by simp only [Fin.ext_iff]
    simp only [hh,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simpa only [zero_add] using he

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordPictureFold
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w : Word A}
namespace WordPicture
variable (P : WordPicture R w)

/-- Free boundary cancellation lands in a new actual genus-zero diagram,
retaining every interior relator face, with all repeated side indices intact. -/
def foldAt {l r : List P.Dart} {a b : P.Dart} (he : P.outside = l++a::b::r)
    (hc : P.label a = invLetter (P.label b)) : WordPicture R ((l++r).map P.label) := by
  have hb : IsBoundary P.pairing.face (l++a::b::r) := he ▸ P.boundary
  have hab : a ≠ b := by
    have hn := (List.nodup_append.mp hb.nodup).2.1
    exact fun he => (List.nodup_cons.mp hn).1 (by simp [he])
  let M := P.pairing.boundaryFold hab hb.middle_next
  have hp := IsBoundary.middle_offpair hb.nodup
  refine {
    Dart := {x // OffPair a b x}
    pairing := M
    genusZero := P.pairing.boundaryFold_genusZero hab hb.middle_next P.genusZero
    label := P.label ∘ Subtype.val
    paired := (P.pairing.boundaryFold_respects hab hb.middle_next P.respects hc).2
    outside := (l++r).attachWith (OffPair a b) hp
    boundary := P.pairing.boundaryFold_boundary hb hab
    word := List.attachWith_map_val hp
    interior := ?_ }
  intro x hx
  have hxo : x.val ∉ P.outside := by
    intro hm
    have he' : x.val ∈ l++r := by
      rw [he] at hm
      simp only [List.mem_append,List.mem_cons] at hm ⊢
      rcases hm with hm | hm
      · exact Or.inl hm
      · rcases hm with ha | hb | hr
        · exact False.elim (x.property.1 ha)
        · exact False.elim (x.property.2 hb)
        · exact Or.inr hr
    exact hx ((List.mem_attachWith hp x).mpr he')
  obtain ⟨xs,hxs,hxm,hr⟩ := P.interior x.val hxo
  have hdis : ∀ y ∈ xs, y ∉ P.outside := by
    intro y hy hyo
    exact hxo (P.boundary.mem_of_sameCycle hyo (hxs.sameCycle hy hxm))
  have ha : a ∈ P.outside := by rw [he]; simp
  have hb' : b ∈ P.outside := by rw [he]; simp
  have hp' : ∀ y ∈ xs, OffPair a b y := by
    intro y hy
    exact ⟨fun he => hdis y hy (he ▸ ha),fun he => hdis y hy (he ▸ hb')⟩
  refine ⟨xs.attachWith (OffPair a b) hp',?_,(List.mem_attachWith hp' x).mpr hxm,?_⟩
  · apply hxs.lift hp' M.face
    intro y hy
    apply P.pairing.boundaryFold_other_face hab hb.middle_next
    intro hf
    exact hdis y hy (P.boundary.mem_of_sameCycle ha hf)
  · simpa only [Function.comp_def,List.attachWith_map_val] using hr

include P

lemma of_step {v : Word A} (h : FreeGroup.Red.Step w v) : Nonempty (WordPicture R v) := by
  cases h with
  | @not l r x b =>
    obtain ⟨ls,rs,he,hl,hrs⟩ := List.map_eq_append_iff.mp P.word
    obtain ⟨a,rs',hr,ha,hrs'⟩ := List.map_eq_cons_iff.mp hrs
    obtain ⟨b',rs'',hr',hb,hrs''⟩ := List.map_eq_cons_iff.mp hrs'
    have hout : P.outside = ls++a::b'::rs'' := by rw [he,hr,hr']
    have hc : P.label a = invLetter (P.label b') := by rw [ha,hb]; simp [invLetter]
    have H := P.foldAt hout hc
    have hw : (ls++rs'').map P.label = l++r := by rw [List.map_append,hl,hrs'']
    exact ⟨hw ▸ H⟩

lemma of_red {v : Word A} (h : FreeGroup.Red w v) : Nonempty (WordPicture R v) := by
  induction h with
  | refl => exact ⟨P⟩
  | tail h h' ih => obtain ⟨Q⟩ := ih; exact Q.of_step h'

end WordPicture

/-- Source disk producer with a freely reduced exterior: a null word admits
an actual finite genus-zero relator diagram whose literal boundary is a
reduction of that word, hence has no greater boundary length. No diagram or
planarity hypothesis is assumed. -/
theorem reduced_picture_existence {R : Set (Word A)} (w : Word A)
    (h : PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) :
    ∃ z, FreeGroup.Red w z ∧ Nonempty (WordPicture R z) := by
  obtain ⟨v,hv,⟨P⟩⟩ := picture_existence w h
  obtain ⟨z,hvz,hwz⟩ := FreeGroup.Red.exact.mp hv
  exact ⟨z,hwz,P.of_red hvz⟩

end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordPictureLiteral
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w v : Word A}
namespace WordPicture

/-- Inserting a freely canceling pair is attaching a thickened edge at the
specified exterior corner, including the formerly empty exterior. -/
def insertAt (P : WordPicture R w) {l r : Word A} (he : w = l++r) (a : A × Bool) :
    WordPicture R (l++a::invLetter a::r) := by
  have P' := P.rotate l.length
  have he' : w.rotate l.length = r++l := by rw [he,List.rotate_append_length_eq]
  rw [he'] at P'
  have Q := (P'.append (freePair R a)).rotate r.length
  have he'' : ((r++l)++[a,invLetter a]).rotate r.length = l++a::invLetter a::r := by
    rw [List.append_assoc,List.rotate_append_length_eq]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  exact he'' ▸ Q

lemma of_reverse_step (P : WordPicture R v) (h : FreeGroup.Red.Step w v) :
    Nonempty (WordPicture R w) := by
  cases h with
  | @not l r x b => exact ⟨P.insertAt rfl (x,b)⟩

lemma of_reverse_red (h : FreeGroup.Red w v) :
    Nonempty (WordPicture R v) → Nonempty (WordPicture R w) := by
  induction h with
  | refl => exact id
  | tail h h' ih => rintro ⟨P⟩; exact ih (P.of_reverse_step h')

lemma of_free_eq (P : WordPicture R w) (he : FreeGroup.mk w = FreeGroup.mk v) :
    Nonempty (WordPicture R v) := by
  obtain ⟨z,hw,hv⟩ := FreeGroup.Red.exact.mp he
  exact of_reverse_red hv (P.of_red hw)

end WordPicture

/-- Literal van Kampen disk realization from the ordinary presented group.
All sides and relator boundaries are indexed; the map is genuinely finite
and genus zero. There is no disk realization, area bound, or planarity premise.
This producer handles arbitrary (not just reduced or nonempty) null words. -/
theorem literal_picture_existence {R : Set (Word A)} (w : Word A)
    (h : PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) :
    Nonempty (WordPicture R w) := by
  obtain ⟨v,hv,⟨P⟩⟩ := picture_existence w h
  exact P.of_free_eq hv

end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordPictureCell
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {S L V B : Type*} [DecidableEq S] [AddCommMonoid B]
namespace CellTarget
variable (T : CellTarget S L V B)

omit [DecidableEq S] in
lemma opposite_inv_next (s : S) : T.opposite (T.next⁻¹ s) = T.next (T.opposite s) := by
  have h := semiconj_perm_inv T.reverse_next s
  simpa only [inv_inv] using h

lemma reverse_boundary {xs : List S} (h : IsBoundary T.next xs) :
    IsBoundary T.next (xs.reverse.map T.opposite) := by
  have hrev : IsBoundary T.next⁻¹ xs.reverse := by
    refine ⟨by simpa using h.nodup,?_⟩
    intro x hx
    rw [List.formPerm_reverse]
    have hx' : x ∈ xs := List.mem_reverse.mp hx
    have hy : xs.formPerm⁻¹ x ∈ xs := by
      apply List.mem_of_formPerm_apply_mem
      simpa only [Perm.inv_def,Equiv.apply_symm_apply] using hx'
    apply T.next.injective
    rw [Perm.inv_def,Equiv.apply_symm_apply,h.turn _ hy,Perm.inv_def,Equiv.apply_symm_apply]
  exact hrev.map T.opposite T.opposite.injective T.opposite_inv_next

omit [DecidableEq S] in
lemma reverse_boundary_labels {xs : List S} :
    (xs.reverse.map T.opposite).map T.edge = (xs.map (T.rev ∘ T.edge)).reverse := by
  simp only [List.map_map,List.map_reverse,Function.comp_def,T.edge_opposite]

end CellTarget
end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A S V B : Type*} [DecidableEq S] [AddCommMonoid B]
variable (T : CellTarget S (A × Bool) V B) (hinv : T.rev = invLetter)
variable {R : Set (Word A)} {w : Word A}
include hinv
namespace WordPicture
variable (P : WordPicture R w)

/-- Each relator is represented by its genuine enumerated indexed target
boundary. Coherent cellular maps are CONSTRUCTED from this attaching data;
side labels need not be injective. -/
theorem cellular_index
    (hR : ∀ r ∈ R, ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = r)
    (hw : ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = w) :
    ∃ j : P.Dart → S, IndexedFaceMap P.pairing.face T.next j ∧
      ∀ x, T.edge (j x) = P.label x := by
  apply indexedFaceMap_exists
  intro x
  by_cases hx : x ∈ P.outside
  · obtain ⟨ys,hy,hyw⟩ := hw
    exact ⟨P.outside,ys,P.boundary,hx,hy,P.word.trans hyw.symm⟩
  · obtain ⟨xs,hxs,hxm,hr⟩ := P.interior x hx
    rcases hr with hr | hr
    · obtain ⟨ys,hys,hy⟩ := hR _ hr
      exact ⟨xs,ys,hxs,hxm,hys,hy.symm⟩
    · obtain ⟨ys,hys,hy⟩ := hR _ hr
      refine ⟨xs,ys.reverse.map T.opposite,hxs,hxm,T.reverse_boundary hys,?_⟩
      rw [T.reverse_boundary_labels,hinv]
      have he : (ys.map (invLetter ∘ T.edge)).reverse = FreeGroup.invRev (ys.map T.edge) := by
        simp only [FreeGroup.invRev,List.map_map,invLetter,Function.comp_def]
      rw [he,hy,FreeGroup.invRev_invRev]

/-- An actual mapped cellular picture, with the SAME side pairing and genus,
not a new picture-existence or normality assumption. The arbitrary exterior
must be supplied as its own target polygon, not confused with a relator. -/
theorem cellular_picture
    (hR : ∀ r ∈ R, ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = r)
    (hw : ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = w) :
    ∃ Q : CellPicture T, HEq Q.pairing P.pairing := by
  obtain ⟨j,hj,hl⟩ := P.cellular_index T hinv hR hw
  let Q : CellPicture T := {
    Dart := P.Dart
    pairing := P.pairing
    index := j
    mapped := hj
    respects := T.respects_of_edge P.pairing j hj (by
      intro x
      rw [hl,hl,hinv]
      exact P.paired x)
    genusZero := P.genusZero }
  exact ⟨Q,HEq.rfl⟩

end WordPicture

/-- Literal null words produce actual indexed target-cell pictures whenever
these are the given attaching polygons together with one exterior polygon. -/
theorem cellular_picture_existence
    (hR : ∀ r ∈ R, ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = r)
    (hw : ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = w)
    (h : PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) :
    Nonempty (CellPicture.{0} T) := by
  obtain ⟨P⟩ := literal_picture_existence w h
  obtain ⟨Q,_⟩ := P.cellular_picture T hinv hR hw
  exact ⟨Q⟩

end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordPictureMarked
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A S V B K : Type*} [DecidableEq S] [AddCommMonoid B]
variable (T : CellTarget S (A × Bool) V B) (hinv : T.rev = invLetter)
variable {R : Set (Word A)} {w : Word A}
include hinv
namespace WordPicture
variable (P : WordPicture R w)

/-- Coherent indexing retains a distinguished face tag. In particular the
outside can only map to the positive exterior polygon; no opposite exterior
face or extra exterior face is silently introduced. -/
theorem cellular_index_tag (tag : S → K) (inside outside : K)
    (hR : ∀ r ∈ R, ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = r ∧
      (∀ y ∈ ys, tag y = inside ∧ tag (T.opposite y) = inside))
    (hw : ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = w ∧
      (∀ y ∈ ys, tag y = outside)) :
    ∃ j : P.Dart → S, IndexedFaceMap P.pairing.face T.next j ∧
      (∀ x, T.edge (j x) = P.label x) ∧
      ∀ x, tag (j x) = if x ∈ P.outside then outside else inside := by
  let lab : P.Dart → K × (A × Bool) :=
    fun x => (if x ∈ P.outside then outside else inside, P.label x)
  let edge : S → K × (A × Bool) := fun s => (tag s,T.edge s)
  have hex : ∀ x : P.Dart, ∃ xs : List P.Dart, ∃ ys : List S,
      IsBoundary P.pairing.face xs ∧ x ∈ xs ∧ IsBoundary T.next ys ∧
        xs.map lab = ys.map edge := by
    intro x
    by_cases hx : x ∈ P.outside
    · obtain ⟨ys,hy,hyw,hyt⟩ := hw
      refine ⟨P.outside,ys,P.boundary,hx,hy,?_⟩
      have he1 : P.outside.map lab = P.outside.map (fun x => (outside,P.label x)) := by
        apply List.map_congr_left
        intro z hz
        simp only [lab,ite_eq_left hz]
      have he2 : ys.map edge = ys.map (fun y => (outside,T.edge y)) := by
        apply List.map_congr_left
        intro z hz
        simp only [edge,hyt z hz]
      rw [he1,he2]
      change P.outside.map ((fun l => (outside,l)) ∘ P.label) =
        ys.map ((fun l => (outside,l)) ∘ T.edge)
      rw [← List.map_map,← List.map_map,P.word,hyw]
    · obtain ⟨xs,hxs,hxm,hr⟩ := P.interior x hx
      have hout : ∀ z ∈ xs, z ∉ P.outside := by
        intro z hz hzo
        exact hx (P.boundary.mem_of_sameCycle hzo (hxs.sameCycle hz hxm))
      have he1 : xs.map lab = xs.map (fun x => (inside,P.label x)) := by
        apply List.map_congr_left
        intro z hz
        simp only [lab,ite_eq_right (hout z hz)]
      have present : ∀ ys : List S, IsBoundary T.next ys →
          ys.map T.edge = xs.map P.label → (∀ y ∈ ys, tag y = inside) →
          ∃ xs' ys', IsBoundary P.pairing.face xs' ∧ x ∈ xs' ∧ IsBoundary T.next ys' ∧
            xs'.map lab = ys'.map edge := by
        intro ys hys he htag
        refine ⟨xs,ys,hxs,hxm,hys,?_⟩
        have he2 : ys.map edge = ys.map (fun y => (inside,T.edge y)) := by
          apply List.map_congr_left
          intro z hz
          simp only [edge,htag z hz]
        rw [he1,he2]
        change xs.map ((fun l => (inside,l)) ∘ P.label) =
          ys.map ((fun l => (inside,l)) ∘ T.edge)
        rw [← List.map_map,← List.map_map,he]
      rcases hr with hr | hr
      · obtain ⟨ys,hys,hy,ht⟩ := hR _ hr
        exact present ys hys hy (fun y hy => (ht y hy).1)
      · obtain ⟨ys,hys,hy,ht⟩ := hR _ hr
        apply present (ys.reverse.map T.opposite) (T.reverse_boundary hys)
        · rw [T.reverse_boundary_labels,hinv]
          have he : (ys.map (invLetter ∘ T.edge)).reverse = FreeGroup.invRev (ys.map T.edge) := by
            simp only [FreeGroup.invRev,List.map_map,invLetter,Function.comp_def]
          rw [he,hy,FreeGroup.invRev_invRev]
        · intro y hy
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
          exact (ht z (List.mem_reverse.mp hz)).2
  obtain ⟨j,hj,hl⟩ := indexedFaceMap_exists _ _ lab edge hex
  exact ⟨j,hj,(fun x => congrArg Prod.snd (hl x)),(fun x => congrArg Prod.fst (hl x))⟩

end WordPicture
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.BoundaryRotation
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D]
lemma IsBoundary.rotate_append {p : Perm D} {l r : List D}
    (h : IsBoundary p (l++r)) : IsBoundary p (r++l) := by
  simpa only [List.rotate_append_length_eq] using h.rotate l.length

lemma IsBoundary.adjacent_rotate {p : Perm D} {xs : List D} (h : IsBoundary p xs)
    {a b : D} (ha : a ∈ xs) (hab : a ≠ b) (hp : p a = b) :
    ∃ k < xs.length, ∃ z, xs.rotate k = a::b::z := by
  obtain ⟨l,r,he⟩ := List.mem_iff_append.mp ha
  have hb : IsBoundary p ((a::r)++l) := (he ▸ h).rotate_append
  have hlen : r++l ≠ [] := by
    intro hn
    have hc := hb.turn a (by simp)
    rw [List.cons_append,hn,List.formPerm_singleton,one_apply,hp] at hc
    exact hab hc.symm
  obtain ⟨c,z,hz⟩ : ∃ c z, r++l = c::z := List.exists_cons_of_ne_nil hlen
  have hc := hb.turn a (by simp)
  rw [List.cons_append,hz,List.formPerm_apply_head _ _ _ (by simpa only [List.cons_append,hz] using hb.nodup),hp] at hc
  refine ⟨l.length,by simp [he],z,?_⟩
  rw [he,List.rotate_append_length_eq,List.cons_append,hz,hc]

end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
namespace Homotopy
variable {A : Type*} {R : Set (Word A)} {u v : Word A} {k : ℕ}
/-- Moving the boundary basepoint is area-free for a null word; it is not
asserted that a cyclic shift represents the same free-group element. -/
lemma rotate_null (h : Homotopy R (v++u) [] k) : Homotopy R (u++v) [] k := by
  have hf : FreeGroup.mk (u++v) = FreeGroup.mk (u++(v++u)++FreeGroup.invRev u) := by
    simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk]
    group
  simpa only [Nat.zero_add] using (Homotopy.free hf).trans (h.conjugate u)
lemma unrotate_null {w : Word A} (i : ℕ) (hi : i ≤ w.length)
    (h : Homotopy R (w.rotate i) [] k) : Homotopy R w [] k := by
  rw [List.rotate_eq_drop_append_take hi] at h
  simpa only [List.take_append_drop] using h.rotate_null
end Homotopy

namespace WordPicture
open HyperbolicObstruction.PictureSwitch
variable {A : Type*} {R : Set (Word A)} {w : Word A}
variable (P : WordPicture R w)

lemma all_outside_rotate (h : ∀ x, x ∈ P.outside) (k : ℕ) :
    ∀ x, x ∈ (P.rotate k).outside := fun x => List.mem_rotate.mpr (h x)

lemma all_outside_fold {l r : List P.Dart} {a b : P.Dart}
    (he : P.outside = l++a::b::r) (hc : P.label a = invLetter (P.label b))
    (h : ∀ x, x ∈ P.outside) : ∀ x, x ∈ (P.foldAt he hc).outside := by
  intro x
  change x ∈ (l++r).attachWith (OffPair a b) _
  apply (List.mem_attachWith _ x).mpr
  have hx := h x.val
  rw [he] at hx
  simp only [List.mem_append,List.mem_cons] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl hx
  · rcases hx with ha | hb | hx
    · exact False.elim (x.property.1 ha)
    · exact False.elim (x.property.2 hb)
    · exact Or.inr hx

end WordPicture
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.EdgeEraseBoundary
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]
namespace IsBoundary

lemma erase_head {f : Perm D} {a : D} {xs : List D} (h : IsBoundary f (a::xs)) :
    IsBoundary (bypass f a) xs := by
  refine ⟨h.nodup.of_cons,?_⟩
  intro x hx
  have ha : x ≠ a := fun he => (List.nodup_cons.mp h.nodup).1 (he ▸ hx)
  rw [← bypass_formPerm_head a xs h.nodup]
  rw [bypass_away _ _ _ ha,bypass_away _ _ _ ha,
    h.turn x (List.mem_cons_of_mem _ hx),h.turn a (by simp)]

lemma erase_at {f : Perm D} {a : D} {l r : List D} (h : IsBoundary f (l++a::r)) :
    IsBoundary (bypass f a) (l++r) := by
  have hh : IsBoundary f (a::(r++l)) := by
    simpa only [List.cons_append] using h.rotate_append
  exact hh.erase_head.rotate_append

/-- The two actual face cycles are spliced at the deleted paired sides. -/
lemma splice_heads {f : Perm D} {a b : D} {l r : List D}
    (hl : IsBoundary f (a::l)) (hr : IsBoundary f (b::r))
    (hd : ∀ x ∈ a::l, x ∉ b::r) :
    IsBoundary (f * swap a b) (a::(r++b::l)) := by
  have hl' : IsBoundary f (l++[a]) := by
    simpa using (hl.rotate_append (l := [a]) (r := l))
  have hr' : IsBoundary f (r++[b]) := by
    simpa using (hr.rotate_append (l := [b]) (r := r))
  obtain ⟨c,s,hs⟩ : ∃ c s, r++[b] = c::s := List.exists_cons_of_ne_nil (by simp)
  have hh := hl'.splice_append (hs ▸ hr') (by
    intro x hx hy
    apply hd x (by simpa only [List.mem_append,List.mem_singleton,List.mem_cons,List.not_mem_nil,or_false,false_or,or_comm] using hx)
    rw [← hs] at hy
    simpa only [List.mem_append,List.mem_singleton,List.mem_cons,List.not_mem_nil,or_false,false_or,or_comm] using hy)
  have hb : (c::s).getLast (by simp) = b := by simpa only [hs] using (List.getLast_append_singleton (a := b) r)
  rw [hb,← hs,List.append_assoc] at hh
  have hh' : IsBoundary (f*swap a b) (([a]++(r++[b]))++l) := hh.rotate_append
  simpa only [List.singleton_append,List.append_assoc,List.cons_append,List.nil_append] using hh'

omit [DecidableEq D] in
lemma splice_heads_offpair {a b : D} {l r : List D}
    (hn : (a::(r++b::l)).Nodup) : ∀ x ∈ r++l, OffPair a b x := by
  intro x hx
  have hh := List.nodup_cons.mp hn
  have hrl := List.nodup_append.mp hh.2
  refine ⟨?_,?_⟩
  · intro he
    apply hh.1
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (he ▸ hx)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (he ▸ hx))
  · intro he
    rcases List.mem_append.mp hx with hx | hx
    · exact hrl.2.2 x hx b (by simp) he
    · exact (List.nodup_cons.mp hrl.2.1).1 (he ▸ hx)

end IsBoundary
namespace PictureMap
variable (M : PictureMap D) {a : D} {l r : List D}

theorem eraseEdge_boundary (hl : IsBoundary M.face (a::l))
    (hr : IsBoundary M.face (M.edge a::r))
    (hne : ¬ M.face.SameCycle a (M.edge a)) :
    ∃ hp : ∀ x ∈ r++l, OffPair a (M.edge a) x,
      IsBoundary (M.eraseEdge a).face ((r++l).attachWith _ hp) := by
  have hs := hl.splice_heads hr (hl.disjoint hr (by simp) (by simp) hne)
  have hp := IsBoundary.splice_heads_offpair hs.nodup
  refine ⟨hp,?_⟩
  have hh : IsBoundary (bypassPair (M.face*swap a (M.edge a)) a (M.edge a)) (r++l) :=
    hs.erase_head.erase_at
  apply hh.lift hp (M.eraseEdge a).face
  intro x hx
  rfl

end PictureMap
end HyperbolicObstruction.PictureSwitch
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordPicturePeel
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]
namespace PictureMap
variable (M : PictureMap D) {a : D} {xs : List D}

lemma eraseEdge_other_boundary (h : IsBoundary M.face xs)
    (ha : a ∉ xs) (hb : M.edge a ∉ xs) :
    IsBoundary (M.eraseEdge a).face
      (xs.attachWith (OffPair a (M.edge a))
        (fun _ hx => ⟨fun he => ha (he ▸ hx), fun he => hb (he ▸ hx)⟩)) := by
  apply h.lift
  intro x hx
  have hxa : x ≠ a := fun he => ha (he ▸ hx)
  have hxb : x ≠ M.edge a := fun he => hb (he ▸ hx)
  have hfa : M.face x ≠ a := fun he => ha (he ▸ h.invariant hx)
  have hfb : M.face x ≠ M.edge a := fun he => hb (he ▸ h.invariant hx)
  change bypassPair (M.face*swap a (M.edge a)) a (M.edge a) x = M.face x
  rw [bypassPair,bypass_away _ _ _ hxb,bypass_away _ _ _ hxa]
  simp only [mul_apply,swap_apply_of_ne_of_ne hxa hxb,ite_eq_right hfa,ite_eq_right hfb]

end PictureMap
end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w : Word A}
variable (P : WordPicture R w)

/-- Peeling a genuine interior face adjacent to the outside deletes one
paired edge and retains every other indexed relator boundary and label. -/
def peelAt {a : P.Dart} {l r : List P.Dart} (he : P.outside = a::l)
    (hr : IsBoundary P.pairing.face (P.pairing.edge a::r))
    (hne : ¬ P.pairing.face.SameCycle a (P.pairing.edge a)) :
    WordPicture R ((r++l).map P.label) := by
  have hl : IsBoundary P.pairing.face (a::l) := he ▸ P.boundary
  have hs := hl.splice_heads hr (hl.disjoint hr (by simp) (by simp) hne)
  have hp := IsBoundary.splice_heads_offpair hs.nodup
  let M := P.pairing.eraseEdge a
  refine {
    Dart := {x // OffPair a (P.pairing.edge a) x}
    pairing := M
    genusZero := P.pairing.eraseEdge_genusZero a P.genusZero hne
    label := P.label ∘ Subtype.val
    paired := fun x => P.paired x.val
    outside := (r++l).attachWith (OffPair a (P.pairing.edge a)) hp
    boundary := ?_
    word := List.attachWith_map_val hp
    interior := ?_ }
  · apply hs.erase_head.erase_at.lift hp
    intro x hx
    rfl
  · intro x hx
    have hxrl : x.val ∉ r++l := fun h => hx ((List.mem_attachWith hp x).mpr h)
    have hxo : x.val ∉ P.outside := by
      rw [he]
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · exact x.property.1 h
      · exact hxrl (List.mem_append_right _ h)
    have hxi : x.val ∉ P.pairing.edge a::r := by
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · exact x.property.2 h
      · exact hxrl (List.mem_append_left _ h)
    obtain ⟨xs,hxs,hxm,hrel⟩ := P.interior x.val hxo
    have ha : a ∉ xs := by
      intro ha
      exact hxo (P.boundary.mem_of_sameCycle (by rw [he]; simp) (hxs.sameCycle ha hxm))
    have hb : P.pairing.edge a ∉ xs := by
      intro hb
      exact hxi (hr.mem_of_sameCycle (by simp) (hxs.sameCycle hb hxm))
    have hp' : ∀ y ∈ xs, OffPair a (P.pairing.edge a) y :=
      fun y hy => ⟨fun he => ha (he ▸ hy),fun he => hb (he ▸ hy)⟩
    refine ⟨xs.attachWith _ hp',P.pairing.eraseEdge_other_boundary hxs ha hb,
      (List.mem_attachWith hp' x).mpr hxm,?_⟩
    simpa only [Function.comp_def,List.attachWith_map_val] using hrel

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.OneFaceFilling
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)}

/-- Base case of planar extraction, proved from the combinatorial Euler
definition: a genus-zero picture with no interior darts has a zero-area
word filling. It is NOT postulated as a property of a picture. -/
theorem one_face_filling {w : Word A} (P : WordPicture R w) (hall : ∀ x, x ∈ P.outside) :
    Homotopy R w [] 0 := by
  by_cases he : P.outside = []
  · have hw : w = [] := by rw [← P.word,he]; rfl
    subst w
    exact .refl _
  obtain ⟨x,hx⟩ := P.pairing.single_face_leaf P.genusZero P.boundary hall he
  obtain ⟨i,hi,z,hz⟩ := P.boundary.adjacent_rotate (hall (P.pairing.edge x))
    (P.pairing.edge_ne x) hx
  let Q := P.rotate i
  have hq : Q.outside = []++P.pairing.edge x::x::z := hz
  have hc : Q.label (P.pairing.edge x) = invLetter (Q.label x) := P.paired x
  have H := one_face_filling (w := _) (Q.foldAt hq hc)
    (Q.all_outside_fold hq hc (P.all_outside_rotate hall i))
  have hword : w.rotate i = Q.label (P.pairing.edge x) :: Q.label x :: z.map Q.label :=
    Q.word.symm.trans (congrArg (List.map Q.label) hq)
  have hf : Homotopy R (w.rotate i) (z.map P.label) 0 := by
    rw [hword]
    apply Homotopy.free
    have hh : FreeGroup.mk [Q.label (P.pairing.edge x),Q.label x] = 1 := by
      rw [hc]
      change FreeGroup.mk (FreeGroup.invRev [Q.label x] ++ [Q.label x]) = 1
      rw [← FreeGroup.mul_mk,← FreeGroup.inv_mk,inv_mul_cancel]
    change FreeGroup.mk ([Q.label (P.pairing.edge x),Q.label x] ++ z.map Q.label) = _
    rw [← FreeGroup.mul_mk,hh,one_mul]
    rfl
  have hfill : Homotopy R (w.rotate i) [] 0 := by
    simpa only [List.nil_append,Nat.zero_add] using hf.trans H
  apply Homotopy.unrotate_null i _ hfill
  have heq : P.outside.length = w.length := by simpa using congrArg List.length P.word
  omega
termination_by Fintype.card P.Dart
decreasing_by
  have hc := card_offPair (P.pairing.edge_ne x)
  change Fintype.card {y : P.Dart // OffPair (P.pairing.edge x) x y} < Fintype.card P.Dart
  omega

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI
end
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.Rectangular.Growth
section
namespace OAI

/-! Rectangular matrix multiplication algorithms and their asymptotic exponents. -/

noncomputable section

namespace MatrixMultiplication.Arithmetic

variable {F : Type*} [Field F]

theorem rectangular_power_cost_padding_bound
    {a b : ℕ} (ha : 2 ≤ a) {k s C : ℝ} (hk : 0 ≤ k)
    (hab : (a : ℝ) ^ k ≤ (b : ℝ)) (hs : 0 ≤ s) (hC : 0 < C)
    (hpower : ∀ t : ℕ, ∃ P : MatrixAlgorithm F (a ^ t) (b ^ t) (a ^ t),
      P.Correct ∧ (P.cost : ℝ) ≤ C * ((a : ℝ) ^ s) ^ t) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ P : MatrixAlgorithm F n (innerSize n k) n,
        P.Correct ∧ (P.cost : ℝ) ≤ D * (n : ℝ) ^ s := by
  have hapos : 0 < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  refine ⟨C * (a : ℝ) ^ s, mul_pos hC (Real.rpow_pos_of_pos hapos s), ?_⟩
  intro n hn
  obtain ⟨t, hnt, htn⟩ := MatrixMultiplication.Foundation.Arithmetic.exists_power_cover ha hn
  obtain ⟨P, hP, hcost⟩ := hpower t
  obtain ⟨Q, hQ, hQP⟩ := MatrixAlgorithm.exists_restrict
    hnt (innerSize_le_pow hk hnt hab) hnt P hP
  refine ⟨Q, hQ, ?_⟩
  calc
    (Q.cost : ℝ) ≤ (P.cost : ℝ) := by exact_mod_cast hQP
    _ ≤ C * ((a : ℝ) ^ s) ^ t := hcost
    _ = C * ((a ^ t : ℕ) : ℝ) ^ s := by
      rw [Real.rpow_pow_comm hapos.le, Nat.cast_pow]
    _ ≤ C * ((a : ℝ) * (n : ℝ)) ^ s :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast htn) hs) hC.le
    _ = (C * (a : ℝ) ^ s) * (n : ℝ) ^ s := by
      rw [Real.mul_rpow hapos.le (Nat.cast_nonneg n)]
      ring

theorem rectangularAdmissibleExponent_of_power_costs
    {a b : ℕ} (ha : 2 ≤ a) {k τ : ℝ} (hk : 0 ≤ k)
    (hab : (a : ℝ) ^ k ≤ (b : ℝ)) (hτ : 0 ≤ τ)
    (hpower : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ t : ℕ, ∃ P : MatrixAlgorithm F (a ^ t) (b ^ t) (a ^ t),
        P.Correct ∧ (P.cost : ℝ) ≤ C * ((a : ℝ) ^ (τ + ε)) ^ t) :
    RectangularAdmissibleExponent F k τ := by
  intro ε hε
  obtain ⟨C, hC, hcost⟩ := hpower ε hε
  exact rectangular_power_cost_padding_bound ha hk hab (by linarith) hC hcost

def rectangularBlockCost (a b R K : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => R * rectangularBlockCost a b R K t + K * ((a * b) ^ t + (a ^ 2) ^ t)

@[simp] theorem rectangularBlockCost_zero (a b R K : ℕ) :
    rectangularBlockCost a b R K 0 = 1 := rfl

@[simp] theorem rectangularBlockCost_succ (a b R K t : ℕ) :
    rectangularBlockCost a b R K (t + 1) =
      R * rectangularBlockCost a b R K t + K * ((a * b) ^ t + (a ^ 2) ^ t) := rfl

theorem rectangularBlockCost_bound {a b R K : ℕ} (ha : 2 ≤ a)
    {τ ε : ℝ} (hε : 0 < ε)
    (hR : (R : ℝ) ≤ (a : ℝ) ^ τ)
    (hin : (a * b : ℕ) ≤ (a : ℝ) ^ τ)
    (hout : (a : ℝ) ^ (2 : ℕ) ≤ (a : ℝ) ^ τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t,
      (rectangularBlockCost a b R K t : ℝ) ≤ C * ((a : ℝ) ^ (τ + ε)) ^ t := by
  have haone : 1 < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hrate : (R : ℝ) < (a : ℝ) ^ (τ + ε) :=
    hR.trans_lt (Real.rpow_lt_rpow_of_exponent_lt haone (by linarith))
  have hlarge : (a : ℝ) ^ τ ≤ (a : ℝ) ^ (τ + ε) :=
    Real.rpow_le_rpow_of_exponent_le haone.le (by linarith)
  have hin0 : (0 : ℝ) ≤ (a * b : ℕ) := Nat.cast_nonneg _
  have hd : 0 ≤ max ((a * b : ℕ) : ℝ) ((a : ℝ) ^ (2 : ℕ)) :=
    hin0.trans (le_max_left _ _)
  apply MatrixMultiplication.Foundation.Arithmetic.geometric_cost_recurrence_bound
    (fun t => (rectangularBlockCost a b R K t : ℝ))
    (R : ℝ) (2 * K) (max ((a * b : ℕ) : ℝ) ((a : ℝ) ^ (2 : ℕ)))
    ((a : ℝ) ^ (τ + ε)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by positivity) hd hrate (max_le (hin.trans hlarge) (hout.trans hlarge))
  intro t
  simp only [rectangularBlockCost_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  have h1 : ((a : ℝ) * (b : ℝ)) ^ t ≤
      max ((a * b : ℕ) : ℝ) ((a : ℝ) ^ (2 : ℕ)) ^ t := by
    apply pow_le_pow_left₀ (by positivity)
    simpa only [Nat.cast_mul] using le_max_left ((a * b : ℕ) : ℝ) ((a : ℝ) ^ (2 : ℕ))
  have h2 : ((a : ℝ) ^ (2 : ℕ)) ^ t ≤
      max ((a * b : ℕ) : ℝ) ((a : ℝ) ^ (2 : ℕ)) ^ t :=
    pow_le_pow_left₀ (sq_nonneg _) (le_max_right _ _) t
  simp only [Nat.cast_mul] at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg K)]

theorem rectangular_power_programs_of_block_step {a b R K : ℕ}
    (hscalar : ∃ P : MatrixAlgorithm F 1 1 1, P.Correct ∧ P.cost ≤ 1)
    (hstep : ∀ m p : ℕ, ∀ P : MatrixAlgorithm F m p m, P.Correct →
      ∃ Q : MatrixAlgorithm F (a * m) (b * p) (a * m), Q.Correct ∧
        Q.cost ≤ R * P.cost + K * (m * p + m ^ 2)) :
    ∀ t : ℕ, ∃ P : MatrixAlgorithm F (a ^ t) (b ^ t) (a ^ t),
      P.Correct ∧ P.cost ≤ rectangularBlockCost a b R K t := by
  intro t
  induction t with
  | zero => simpa using hscalar
  | succ t ih =>
    obtain ⟨P, hP, hcost⟩ := ih
    obtain ⟨Q, hQ, hQcost⟩ := hstep (a ^ t) (b ^ t) P hP
    have hbound : Q.cost ≤ rectangularBlockCost a b R K (t + 1) := by
      apply hQcost.trans
      simp only [rectangularBlockCost_succ, mul_pow, ← pow_mul, Nat.mul_comm t 2]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left R hcost) _
    have hresult : ∃ Q : MatrixAlgorithm F (a * a ^ t) (b * b ^ t) (a * a ^ t),
        Q.Correct ∧ Q.cost ≤ rectangularBlockCost a b R K (t + 1) := ⟨Q, hQ, hbound⟩
    exact (pow_succ' a t).symm ▸ ((pow_succ' b t).symm ▸ hresult)

theorem rectangularAdmissibleExponent_of_block_step
    {a b R K : ℕ} (ha : 2 ≤ a) {k τ : ℝ} (hk : 0 ≤ k)
    (hab : (a : ℝ) ^ k ≤ (b : ℝ)) (hτ : 0 ≤ τ)
    (hR : (R : ℝ) ≤ (a : ℝ) ^ τ)
    (hin : (a * b : ℕ) ≤ (a : ℝ) ^ τ)
    (hout : (a : ℝ) ^ (2 : ℕ) ≤ (a : ℝ) ^ τ)
    (hscalar : ∃ P : MatrixAlgorithm F 1 1 1, P.Correct ∧ P.cost ≤ 1)
    (hstep : ∀ m p : ℕ, ∀ P : MatrixAlgorithm F m p m, P.Correct →
      ∃ Q : MatrixAlgorithm F (a * m) (b * p) (a * m), Q.Correct ∧
        Q.cost ≤ R * P.cost + K * (m * p + m ^ 2)) :
    RectangularAdmissibleExponent F k τ := by
  apply rectangularAdmissibleExponent_of_power_costs ha hk hab hτ
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := rectangularBlockCost_bound (K := K) ha hε hR hin hout
  refine ⟨C, hC, ?_⟩
  intro t
  obtain ⟨P, hP, hcost⟩ := rectangular_power_programs_of_block_step hscalar hstep t
  exact ⟨P, hP, (by exact_mod_cast hcost : (P.cost : ℝ) ≤
    (rectangularBlockCost a b R K t : ℝ)).trans (hbound t)⟩

end MatrixMultiplication.Arithmetic

end

end OAI
end
end

