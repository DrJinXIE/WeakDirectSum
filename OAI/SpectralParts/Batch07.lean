module
-- Split at an original section boundary. See NOTICE and audit/line-limits.md.
public import OAI.SpectralParts.Batch07First

@[expose] public section
-- PART OAI.SpectralParts.P28
section


-- MODULE OAI.Fused.B0078x1
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.SubsetPriceOrdinary
section
/-! # Ordinary sums priced by the diagonal of their support

Adjoining trivial slots preserves tensor products. A direct sum formed only
on the occupied sites restricts from the ambient direct sum. The induced
multiplicative evaluation is therefore subadditive. The polynomially many
multinomial profiles in high powers turn this subadditivity into the sharp
logarithmic cost involving the binary diagonal on the occupied sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators NNReal

namespace SiteTensor

universe v
variable {S O K : Type*} [Fintype S] [Fintype O] [Nonempty S] [CommSemiring K]

/-- Append scalar slots to each representative of a tensor class. -/
def withTrivialHom (O : Type*) [Fintype O] :
    TensorClass.{v} S K →* TensorClass.{v} (S ⊕ O) K where
  toFun := Quotient.map (Raw.withTrivial O) (fun _ _ h =>
    ⟨Raw.withTrivial_restricts O h.1, Raw.withTrivial_restricts O h.2⟩)
  map_one' := ofRaw_eq_iff.mpr (Raw.withTrivial_one_equivalent O)
  map_mul' X Y := Quotient.inductionOn₂ X Y fun x y =>
    ofRaw_eq_iff.mpr (Raw.withTrivial_mul_equivalent O x y)

theorem withTrivialHom_mono : Monotone (withTrivialHom (S := S) (K := K) O) := by
  intro X Y
  exact Quotient.inductionOn₂ X Y (fun _ _ => Raw.withTrivial_restricts O)

theorem withTrivialHom_add_le (X Y : TensorClass.{v} S K) :
    withTrivialHom O (X + Y) ≤ withTrivialHom O X + withTrivialHom O Y :=
  Quotient.inductionOn₂ X Y (Raw.withTrivial_add_restricts O)

@[simp] theorem withTrivialHom_zero :
    withTrivialHom O (0 : TensorClass.{v} S K) = 0 :=
  (ofRaw_eq_zero_iff _).mpr rfl

/-- The natural number in the smaller semiring becomes the corresponding
diagonal on the occupied sites in the ambient semiring. -/
theorem withTrivialHom_natCast (n : ℕ) :
    withTrivialHom O (n : TensorClass.{0} S K) = supportDiagonalHom S O K n := by
  rw [← ofRaw_diagonal_fin_eq_natCast S K n]
  rfl

section Field
variable {F : Type*} [Field F]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (S ⊕ O) F → _ → Prop))
variable {A : S → Type} [∀ s, Fintype (A s)]

/-- Equation `price-ordinary` for an ambient point on `S ⊔ O` evaluated on
tensors supported on `S`. The coefficient of `log₂ |J|` is the same price
evaluated at the binary diagonal supported on `S`. -/
theorem subset_ordinary_sum_logb_le {J : Type*} [Fintype J] (T : J → (∀ s, A s) → F)
    (hsum : ∑ j, T j ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    let H := fun X : TensorClass.{0} (S ⊕ O) F => c * Real.logb 2 (φ.val X)
    ∃ j, T j ≠ 0 ∧ H (withTrivialHom O (ofCoeffs (∑ k, T k))) ≤
      H (withTrivialHom O (ofCoeffs (T j))) +
        H (ofRaw (Raw.supportDiagonal S O F (Fin 2))) * Real.logb 2 (Fintype.card J) := by
  classical
  cases isEmpty_or_nonempty J with
  | inl _ => simp at hsum
  | inr _ =>
    let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (withTrivialHom (S := S) O)
    have hmono : Monotone v := fun _ _ h => φ.2.2.2.2.2 _ _ (withTrivialHom_mono h)
    have hadd (x y : TensorClass.{0} S F) : v (x + y) ≤ v x + v y := by
      change φ.val (withTrivialHom O (x + y)) ≤ _
      exact (φ.2.2.2.2.2 _ _ (withTrivialHom_add_le x y)).trans_eq (φ.2.2.2.1 _ _)
    have hnat {a b : ℕ} (_ : 0 < a) (h : a ≤ b) : v (a : TensorClass.{0} S F) ≤ v b := by
      change φ.val (withTrivialHom O _) ≤ φ.val (withTrivialHom O _)
      rw [withTrivialHom_natCast, withTrivialHom_natCast]
      exact φ.2.2.2.2.2 _ _ (supportDiagonalHom_mono S O F h)
    have hpos : 0 < v (ofCoeffs (∑ j, T j)) := by
      have h := hmono (show (1 : TensorClass.{0} S F) ≤ ofCoeffs (∑ j, T j) from
        ofRaw_le_iff.mpr (Crossing.unit_restricts_of_nonzero hsum))
      exact zero_lt_one.trans_le ((map_one v) ▸ h)
    have hs := hmono (ordinary_sum_le T)
    obtain ⟨j, hj, hbound⟩ := subadditiveSpectral_exists_logb_summand v
      (spectral_natCast_logb_nonneg v hnat 2 (by norm_num)) hadd
      (fun n hn => (spectral_natCast_eq_rpow v hnat n hn).le) (fun k => ofCoeffs (T k)) (hpos.trans_le hs)
    have hbj := (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast hpos) (by exact_mod_cast hs)).trans hbound
    have hdiag : v ((2 : ℕ) : TensorClass S F) = φ.val (ofRaw (Raw.supportDiagonal S O F (Fin 2))) :=
      congrArg φ.val (withTrivialHom_natCast (S := S) (O := O) (K := F) 2)
    rw [hdiag] at hbj
    refine ⟨j, ?_, ?_⟩
    · intro hz
      rw [hz, ofCoeffs_zero] at hj
      have hv0 : v 0 = 0 := (congrArg φ.val withTrivialHom_zero).trans φ.2.1
      simp [hv0] at hj
    · exact (mul_le_mul_of_nonneg_left hbj hc).trans_eq (by rw [mul_add, ← mul_assoc]; rfl)

/-- A zero price for the binary support diagonal forces the price of every
tensor on the support to vanish, since each tensor is bounded by a finite
diagonal. -/
theorem subset_log_price_eq_zero_of_diagonal
    (hδ : Real.logb 2 (φ.val (ofRaw (Raw.supportDiagonal S O F (Fin 2)))) = 0)
    (X : TensorClass.{0} S F) :
    Real.logb 2 (φ.val (withTrivialHom O X)) = 0 := by
  by_cases hx : X = 0
  · simp [hx, φ.property.1]
  obtain ⟨n, hn⟩ := exists_le_natCast X
  have hn' : 0 < n := by
    by_contra! h
    have h0 : n = 0 := by omega
    exact hx (le_antisymm (by simpa [h0] using hn) (zero_le_tensor _))
  have hlow := φ.property.2.2.2.2 _ _ (withTrivialHom_mono (O := O) (one_le_of_ne_zero hx))
  simp only [map_one, φ.property.2.1] at hlow
  have hhi := φ.property.2.2.2.2 _ _ (withTrivialHom_mono (O := O) hn)
  rw [withTrivialHom_natCast] at hhi
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast zero_lt_one.trans_le hlow) (by exact_mod_cast hhi)
  have hd := supportDiagonal_log_price S O F φ hn'
  rw [hδ, zero_mul] at hd
  exact le_antisymm (hlog.trans_eq hd) (Real.logb_nonneg (by norm_num) (by exact_mod_cast hlow))

end Field
end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SubsetNormalizedPoint
section
/-!
# The spectral point on a noncollapsed subset of sites

For an ambient spectral point, extending tensors on the occupied sites by
scalar slots gives a multiplicative evaluation. The reciprocal power of its
binary diagonal exponent is a normalized spectral point on the occupied sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open Real
open scoped NNReal
noncomputable section

variable {S O K : Type*} [Fintype S] [Fintype O] [Nonempty S] [CommSemiring K]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (S ⊕ O) K → _ → Prop))

/-- The binary diagonal price on the occupied sites in units of the ambient price. -/
def subsetDiagonalExponent : ℝ := logb 2 (φ.val (ofRaw (Raw.supportDiagonal S O K (Fin 2))))

/-- Normalizing an ambient point on the sites `S` gives a spectral point
on the tensor semiring of `S`. -/
def normalizedSubsetPoint (hp : 0 < subsetDiagonalExponent φ) :
    normalizedSpectrum ((· ≤ ·) : TensorClass.{0} S K → _ → Prop) := by
  let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (withTrivialHom (S := S) O)
  have hm : Monotone v := fun _ _ h => φ.2.2.2.2.2 _ _ (withTrivialHom_mono h)
  have hn {a b : ℕ} (_ : 0 < a) (h : a ≤ b) : v (a : TensorClass.{0} S K) ≤ v b := by
    apply hm
    rw [← ofRaw_diagonal_fin_eq_natCast S K a, ← ofRaw_diagonal_fin_eq_natCast S K b]
    exact Raw.diagonal_restricts_of_embedding S K (Fin.castLEEmb h)
  have hdiag : logb 2 (v 2) = subsetDiagonalExponent φ := congrArg (fun z => logb 2 (φ.val z))
    (withTrivialHom_natCast (S := S) (O := O) (K := K) 2)
  let F : TensorClass.{0} S K →+* ℝ≥0 := normalizeSpectralHom v hp (fun n hn' => by
    rw [← hdiag]; exact spectral_natCast_eq_rpow v hn n hn')
    ((congrArg φ.val withTrivialHom_zero).trans φ.2.1)
    (fun x y => (φ.2.2.2.2.2 _ _ (withTrivialHom_add_le x y)).trans_eq (φ.2.2.2.1 _ _))
    (fun x y => hm (by simpa only [add_zero] using add_mono (le_refl x) (zero_le_tensor y)))
  exact ⟨F, map_zero F, map_one F, map_add F, map_mul F, fun _ _ h =>
    NNReal.rpow_le_rpow (hm h) (inv_nonneg.mpr hp.le)⟩

theorem normalizedSubsetPoint_apply (hp : 0 < subsetDiagonalExponent φ) (X : TensorClass.{0} S K) :
    (normalizedSubsetPoint φ hp).val X =
      φ.val (withTrivialHom O X) ^ (subsetDiagonalExponent φ)⁻¹ := rfl

/-- The ambient price pulled back to `S` is the price of the binary diagonal
on `S` times the logarithm of the normalized subset point. -/
theorem normalizedSubsetPoint_price (hp : 0 < subsetDiagonalExponent φ)
    (X : TensorClass.{0} S K) (c : ℝ) :
    c * logb 2 (φ.val (withTrivialHom O X)) =
      (c * subsetDiagonalExponent φ) * logb 2 ((normalizedSubsetPoint φ hp).val X) := by
  rw [normalizedSubsetPoint_apply, NNReal.coe_rpow]
  by_cases hz : φ.val (withTrivialHom O X) = 0
  · simp [hz, Real.zero_rpow (inv_ne_zero hp.ne')]
  have hpos : 0 < (φ.val (withTrivialHom O X) : ℝ) := by
    exact_mod_cast (pos_iff_ne_zero.mpr hz)
  rw [Real.logb_rpow_eq_mul_logb_of_pos hpos]
  field_simp

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SitePriceEval.StretchPriceModel
section
/-!
# Spectral prices on the common site and its two private site families
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped BigOperators Classical NNReal

namespace SitePriceEval

open SiteTensor

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (BookSite B C) K → _ → _))

/-- Evaluate the scaled log of a normalized point on each individual-site tensor. -/
def ofSpectralPoint (c : ℝ) (hc : 0 ≤ c) : SitePriceEval K B C where
  value T := rawLogPrice φ c (bookRaw T)
  mono h := rawLogPrice_mono φ hc ((bookRaw_restricts_iff _ _).mpr h)

variable {U V : Type} {X X' : B → Type} {Y Y' : C → Type}
  [Fintype U] [Fintype V] [∀ b, Fintype (X b)] [∀ b, Fintype (X' b)]
  [∀ c, Fintype (Y c)] [∀ c, Fintype (Y' c)]

/-- Product coordinates at the common and private sites describe the raw tensor
product after reindexing the basis separately at each site. -/
theorem bookRaw_splitProduct
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (S : Tensor K V (∀ b, X' b) (∀ c, Y' c)) :
    ofRaw (bookRaw (splitProduct T S)) = ofRaw ((bookRaw T).mul (bookRaw S)) := by
  apply ofRaw_eq_iff.mpr
  let e : ∀ i, (bookRaw (splitProduct T S)).Leg i ≃ ((bookRaw T).mul (bookRaw S)).Leg i
    | .inl _ => Equiv.refl _
    | .inr (.inl _) => Equiv.refl _
    | .inr (.inr _) => Equiv.refl _
  exact Raw.reindex_equivalent e (fun _ => rfl)

/-- A normalized point's logarithmic price adds on nonzero book products. -/
theorem ofSpectralPoint_binaryProductAdditive (c : ℝ) (hc : 0 ≤ c) :
    (ofSpectralPoint φ c hc).BinaryProductAdditive := by
  intro U V X X' Y Y' _ _ _ _ _ _ T S hT hS
  change rawLogPrice φ c (bookRaw (splitProduct T S)) = _
  calc
    _ = rawLogPrice φ c ((bookRaw T).mul (bookRaw S)) :=
      congrArg (fun x => c * Real.logb 2 (φ.val x : ℝ)) (bookRaw_splitProduct T S)
    _ = _ := rawLogPrice_mul φ c _ _ ((bookRaw_coeff_ne_zero_iff _).mpr hT)
      ((bookRaw_coeff_ne_zero_iff _).mpr hS)

/-- In particular the price of a product word is the sum of the letter prices. -/
theorem ofSpectralPoint_wordProductAdditive (c : ℝ) (hc : 0 ≤ c) :
    (ofSpectralPoint φ c hc).WordProductAdditive :=
  wordProductAdditive_of_binaryProductAdditive _ (ofSpectralPoint_binaryProductAdditive φ c hc)

/-- The finite ordinary-sum estimate extends to a zero total or zero summands. -/
theorem ofSpectralPoint_ordinarySumBound (c : ℝ) (hc : 0 ≤ c) :
    (ofSpectralPoint φ c hc).OrdinarySumBound c := by
  intro L U X Y _ _ _ _ _ T
  let S : Tensor K U (∀ b, X b) (∀ i, Y i) := fun u x y => ∑ l, T l u x y
  let t : L → (∀ i, bookLeg U X Y i) → K := fun l => (bookRaw (T l)).coeff
  have he : (bookRaw S).coeff = ∑ l, t l := by
    funext a
    change (∑ l, t l a) = (∑ l, t l) a
    exact (Finset.sum_apply a Finset.univ t).symm
  change ∃ i, rawLogPrice φ c (bookRaw S) ≤ rawLogPrice φ c (bookRaw (T i)) + _
  by_cases hS : (bookRaw S).coeff = 0
  · refine ⟨Classical.arbitrary L, ?_⟩
    rw [rawLogPrice_zero φ c _ hS]
    apply add_nonneg (rawLogPrice_nonneg φ hc _) (mul_nonneg hc _)
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  · have ht : ∑ l, t l ≠ 0 := he ▸ hS
    obtain ⟨i, _, hi⟩ := ordinary_sum_logb_le φ t ht hc
    refine ⟨i, ?_⟩
    change c * Real.logb 2 (coeffValue φ (bookRaw S).coeff) ≤ _
    rw [he]
    exact hi

/-- On a submonoid of tensor classes dominating the scalar unit, this coordinate
evaluation agrees with the scaled additive price of the same class. -/
theorem ofSpectralPoint_agrees (c : ℝ) (hc : 0 ≤ c)
    {P : Submonoid (TensorClass.{0} (BookSite B C) K)} (hu : ∀ t : P, 1 ≤ t.val)
    (T : Tensor K U (∀ b, X b) (∀ i, Y i)) (hT : ofRaw (bookRaw T) ∈ P) :
    (ofSpectralPoint φ c hc).value T =
      (c • spectralLogHom hu φ) (Additive.ofMul (⟨ofRaw (bookRaw T), hT⟩ : P)) := rfl

end SitePriceEval

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchSupportedPrice
section
/-!
# Prices in the presence of auxiliary sites

The point lives on the full ambient tensor semiring. Book tensors have scalar
coordinates at the auxiliary sites. Their ordinary-sum coefficient is the
price of the binary diagonal on the occupied sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped BigOperators Classical NNReal

section

open SiteTensor

/-- Adding scalar slots preserves nonvanishing of the coefficient tensor. -/
theorem SiteTensor.Raw.withTrivial_coeff_ne_zero_iff {I K : Type*} [Zero K] (O : Type*)
    (T : Raw I K) : (Raw.withTrivial O T).coeff ≠ 0 ↔ T.coeff ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    funext x
    exact congrFun h ((Raw.withTrivialIndex O T).symm x)
  · intro h
    funext x
    exact congrFun h ((Raw.withTrivialIndex O T) x)

namespace SitePriceEval

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (BookSite B C ⊕ O) K → _ → _))

/-- Coordinate evaluation of an ambient price on tensors supported on the book sites. -/
def ofSupportedSpectralPoint (c : ℝ) (hc : 0 ≤ c) : SitePriceEval K B C where
  value T := rawLogPrice φ c (Raw.withTrivial O (bookRaw T))
  mono h := rawLogPrice_mono φ hc (Raw.withTrivial_restricts O ((bookRaw_restricts_iff _ _).mpr h))

/-- The tensor product is computed in the entire ambient site set. -/
theorem ofSupportedSpectralPoint_binaryProductAdditive (c : ℝ) (hc : 0 ≤ c) :
    (ofSupportedSpectralPoint φ c hc).BinaryProductAdditive := by
  intro U V X X' Y Y' _ _ _ _ _ _ T S hT hS
  have he := congrArg (withTrivialHom O) (bookRaw_splitProduct T S)
  have hl := ofRaw_eq_iff.mpr (Raw.withTrivial_mul_equivalent O (bookRaw T) (bookRaw S))
  change rawLogPrice φ c (Raw.withTrivial O (bookRaw (splitProduct T S))) = _
  calc
    _ = rawLogPrice φ c ((Raw.withTrivial O (bookRaw T)).mul (Raw.withTrivial O (bookRaw S))) :=
      congrArg (fun x => c * Real.logb 2 (φ.val x : ℝ)) (he.trans hl)
    _ = _ := rawLogPrice_mul φ c _ _
      ((Raw.withTrivial_coeff_ne_zero_iff O _).mpr ((bookRaw_coeff_ne_zero_iff _).mpr hT))
      ((Raw.withTrivial_coeff_ne_zero_iff O _).mpr ((bookRaw_coeff_ne_zero_iff _).mpr hS))

/-- Additivity on arbitrary products of letters with one-dimensional outside slots. -/
theorem ofSupportedSpectralPoint_wordProductAdditive (c : ℝ) (hc : 0 ≤ c) :
    (ofSupportedSpectralPoint φ c hc).WordProductAdditive :=
  wordProductAdditive_of_binaryProductAdditive _ (ofSupportedSpectralPoint_binaryProductAdditive φ c hc)

/-- Ordinary sums of tensors supported on the book use the supported binary
diagonal as their logarithmic coefficient. -/
theorem ofSupportedSpectralPoint_ordinarySumBound (c : ℝ) (hc : 0 ≤ c) :
    (ofSupportedSpectralPoint φ c hc).OrdinarySumBound
      (rawLogPrice φ c (Raw.supportDiagonal (BookSite B C) O K (Fin 2))) := by
  intro L U X Y _ _ _ _ _ T
  let S : Tensor K U (∀ b, X b) (∀ i, Y i) := fun u x y => ∑ l, T l u x y
  let t : L → (∀ i, bookLeg U X Y i) → K := fun l => (bookRaw (T l)).coeff
  have he : (bookRaw S).coeff = ∑ l, t l := by
    funext a
    exact (Finset.sum_apply a Finset.univ t).symm
  change ∃ i, rawLogPrice φ c (Raw.withTrivial O (bookRaw S)) ≤
    rawLogPrice φ c (Raw.withTrivial O (bookRaw (T i))) + _
  by_cases hS : (bookRaw S).coeff = 0
  · refine ⟨Classical.arbitrary L, ?_⟩
    have hz : (Raw.withTrivial O (bookRaw S)).coeff = 0 :=
      not_iff_not.mp (Raw.withTrivial_coeff_ne_zero_iff O _) |>.mpr hS
    rw [rawLogPrice_zero φ c _ hz]
    apply add_nonneg (rawLogPrice_nonneg φ hc _) (mul_nonneg (rawLogPrice_nonneg φ hc _) _)
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  · have ht : ∑ l, t l ≠ 0 := he ▸ hS
    obtain ⟨i, _, hi⟩ := subset_ordinary_sum_logb_le φ t ht hc
    refine ⟨i, ?_⟩
    change c * Real.logb 2 (φ.val (withTrivialHom O (ofCoeffs (bookRaw S).coeff)) : ℝ) ≤ _
    rw [he]
    exact hi

end SitePriceEval
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookDiagonalRaw
section
/-! # Identifying the common book diagonal with the full diagonal on its sites -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical
open MatrixMultiplication.Foundation

section

open PermutationStretch SiteTensor

variable {K : Type*} [Field K]

/-- The center supplies a reference label for equality at every other site, so
the common book diagonal is equivalent to the standard full diagonal. -/
theorem bookRaw_diagAll_equivalent {B C W : Type} [Fintype B] [Fintype C] [Fintype W] :
    (bookRaw (diagAll (K := K) B C W)).Equivalent (Raw.diagonal (BookSite B C) K W) := by
  let e : ∀ i, bookLeg W (fun _ : B => W) (fun _ : C => W) i ≃ W
    | .inl _ => Equiv.refl _
    | .inr (.inl _) => Equiv.refl _
    | .inr (.inr _) => Equiv.refl _
  apply Raw.reindex_equivalent e
  intro (x : ∀ i, bookLeg W (fun _ : B => W) (fun _ : C => W) i)
  refine Eq.trans ?_ (Raw.diagonal_coeff_at (K := K) (Sum.inl () : BookSite B C)
    (fun i => e i (x i))).symm
  obtain ⟨⟨u, l, r⟩, rfl⟩ := bookCoordinates.symm.surjective x
  let a := bookCoordinates.symm (u, l, r)
  have h : (∀ i : BookSite B C, e i (a i) = e (.inl ()) (a (.inl ()))) ↔
      (∀ b, l b = u) ∧ (∀ c, r c = u) := by
    constructor
    · exact fun h => ⟨fun b => h (.inr (.inl b)), fun c => h (.inr (.inr c))⟩
    · rintro ⟨hb, hc⟩ (⟨⟩ | b | c)
      · rfl
      · exact hb b
      · exact hc c
  have hb : (bookRaw (diagAll (K := K) B C W)).coeff a =
      diagonalCoeff u l * diagonalCoeff u r := rfl
  dsimp only [a] at hb h
  rw [hb]
  simp only [h, diagonalCoeff, ite_and, ite_mul, one_mul, zero_mul]
  split_ifs <;> rfl

/-- The two descriptions therefore define the same tensor-semiring class. -/
theorem ofRaw_bookRaw_diagAll {B C W : Type} [Fintype B] [Fintype C] [Fintype W] :
    ofRaw (bookRaw (diagAll (K := K) B C W)) = ofRaw (Raw.diagonal (BookSite B C) K W) :=
  ofRaw_eq_iff.mpr bookRaw_diagAll_equivalent

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GroupedPower
section
/-! # Tensor powers in a fixed coordinate representation

Grouping the `n` copies of each local leg identifies a coordinate tensor
power with the `n`th power in the tensor semiring of finite-site tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
  {A : I → Type v} [∀ i, Fintype (A i)]

/-- Group the `n` coordinates of each site into one local leg. -/
def groupedPower (n : ℕ) (T : (∀ i, A i) → K) (x : ∀ i, Fin n → A i) : K :=
  coordinatePower n T (fun j i ↦ x i j)

/-- The value of the grouped tensor power in the tensor semiring. -/
theorem ofRaw_groupedPower (n : ℕ) (T : (∀ i, A i) → K) :
    ofRaw (I := I) (K := K) ⟨fun i ↦ Fin n → A i, fun _ ↦ inferInstance, groupedPower n T⟩ =
      ofRaw (⟨A, inferInstance, T⟩ : Raw I K) ^ n := by
  classical
  induction n with
  | zero =>
    rw [pow_zero]
    apply Quotient.sound
    apply Raw.reindex_equivalent (fun i ↦ Equiv.equivPUnit (Fin 0 → A i))
    intro x
    change ∏ j : Fin 0, T (fun i ↦ x i j) = 1
    simp
  | succ n ih =>
    rw [pow_succ', ← ih, ← ofRaw_mul]
    apply Quotient.sound
    apply Raw.reindex_equivalent (fun i ↦ (Fin.consEquiv (fun _ : Fin (n + 1) ↦ A i)).symm)
    intro x
    exact Fin.prod_univ_succ (fun j ↦ T (fun i ↦ x i j))

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpanValue
section
/-! # Spectral evaluation on finite linear spans and tensor powers

A scalar coefficient can be absorbed at one site. Thus a linear combination
has spectral value at most the sum of the spectral values of its generators,
independently of the field coefficients. Powers evaluate multiplicatively.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

open scoped NNReal

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
  {A : I → Type v} [∀ i, Fintype (A i)]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

theorem coeffValue_smul_le (c : K) (T : (∀ i, A i) → K) :
    coeffValue φ (c • T) ≤ coeffValue φ T :=
  φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr (scalar_mul_restricts c T))

/-- The number of generators controls the spectral cost of any point in their span. -/
theorem coeffValue_span_le {J : Type*} [Fintype J] (U : J → (∀ i, A i) → K)
    {T : (∀ i, A i) → K} (hT : T ∈ Submodule.span K (Set.range U))
    {B : ℝ≥0} (hB : ∀ j, coeffValue φ (U j) ≤ B) :
    coeffValue φ T ≤ Fintype.card J * B := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hT
  calc
    _ ≤ ∑ j, coeffValue φ (c j • U j) := ordinary_sum_value_le φ _
    _ ≤ ∑ _j : J, B := Finset.sum_le_sum fun j _ ↦ (coeffValue_smul_le φ _ _).trans (hB j)
    _ = _ := by simp

/-- Grouped powers evaluate as powers at every point of the tensor spectrum. -/
theorem coeffValue_groupedPower (n : ℕ) (T : (∀ i, A i) → K) :
    coeffValue φ (groupedPower n T) = coeffValue φ T ^ n := by
  change normalizedSpectrum.toRingHom φ (ofRaw _) = normalizedSpectrum.toRingHom φ (ofRaw _) ^ n
  rw [ofRaw_groupedPower, map_pow]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.RestrictionProfiles
section
/-! # Matrix-entry histograms in a power of a restriction

In the `n`th grouped power each local matrix entry appears with an exponent
between `0` and `n`. Grouping by all these exponents simultaneously expresses
the power as a linear combination of restrictions by zero-one matrices.
These matrices and the source tensor are defined over the ground field even
when the original restriction matrices have extension-field entries.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped Classical

noncomputable section

variable {I K E : Type*} [Fintype I] [Field K] [Field E]
    {A B : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

/-- One multiplicity for each matrix entry at each site. -/
abbrev RestrictionProfile (A B : I → Type*) (n : ℕ) := (Σ i, B i × A i) → Fin (n + 1)

def localHistogram {n : ℕ} {V : Type*} (w : Fin n → V) (v : V) : Fin (n + 1) :=
  ⟨(Finset.univ.filter (w · = v)).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_filter_le Finset.univ (w · = v))⟩

private theorem prod_histogram {V : Type*} [Fintype V] {n : ℕ} (w : Fin n → V) (f : V → E) :
    ∏ v, f v ^ (localHistogram w v : ℕ) = ∏ j, f (w j) := by
  simpa only [localHistogram, Finset.prod_const] using Finset.prod_fiberwise' Finset.univ w f

def profileMatrix (n : ℕ) (p : RestrictionProfile A B n) (i : I)
    (b : Fin n → B i) (a : Fin n → A i) : K :=
  if (localHistogram fun j ↦ (b j, a j)) = fun v ↦ p ⟨i, v⟩ then 1 else 0

/-- A ground tensor obtained by restricting `S^n` with local histogram indicators. -/
def profileRestriction (n : ℕ) (S : (∀ i, A i) → K) (p : RestrictionProfile A B n)
    (b : ∀ i, Fin n → B i) : K :=
  ∑ a, groupedPower n S a * ∏ i, profileMatrix n p i (b i) (a i)

theorem profileRestriction_restricts (n : ℕ) (S : (∀ i, A i) → K) (p : RestrictionProfile A B n) :
    Crossing.IsRestriction (profileRestriction n S p) (groupedPower n S) :=
  ⟨profileMatrix n p, fun _ ↦ rfl⟩

omit [∀ i, Fintype (B i)] in
/-- A power of a restriction multiplies the corresponding local matrix entries
across the copies of each leg. -/
private theorem groupedPower_restrict_eq (n : ℕ) (S : (∀ i, A i) → E)
    (T : (∀ i, B i) → E) (M : ∀ i, B i → A i → E)
    (h : ∀ b, T b = ∑ a, S a * ∏ i, M i (b i) (a i)) (b : ∀ i, Fin n → B i) :
    groupedPower n T b = ∑ a, groupedPower n S a * ∏ i, ∏ j, M i (b i j) (a i j) := by
  unfold groupedPower coordinatePower
  simp_rw [h, Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.piComm (fun (_ : Fin n) i ↦ A i))
  intro a
  rw [Finset.prod_mul_distrib, Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i ↦ M i (b i j) (a j i))]
  rfl

/-- A family independent of the extension and restriction matrices spans all
`n`th powers of restrictions over the extension. -/
theorem groupedPower_mem_span_profileRestrictions [Algebra K E] (n : ℕ)
    (S : (∀ i, A i) → K) {T : (∀ i, B i) → E}
    (h : Crossing.IsRestriction T (fun a ↦ algebraMap K E (S a))) :
    groupedPower n T ∈ Submodule.span E (Set.range (fun p : RestrictionProfile A B n ↦
      fun x ↦ algebraMap K E (profileRestriction n S p x))) := by
  classical
  obtain ⟨M, hM⟩ := h
  let w (p : RestrictionProfile A B n) := ∏ i, ∏ v : B i × A i, M i v.1 v.2 ^ (p ⟨i, v⟩ : ℕ)
  apply (Submodule.mem_span_range_iff_exists_fun E).mpr
  refine ⟨w, ?_⟩
  ext b
  rw [groupedPower_restrict_eq n _ T M hM b]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, profileRestriction,
    map_sum, map_mul, map_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let p₀ : RestrictionProfile A B n := fun ⟨i,v⟩ ↦ localHistogram (fun j ↦ (b i j, a i j)) v
  have hind (p : RestrictionProfile A B n) :
      (∏ i, algebraMap K E (profileMatrix n p i (b i) (a i))) = if p = p₀ then 1 else 0 := by
    simp only [profileMatrix, apply_ite, map_one, map_zero, Fintype.prod_boole]
    have heq : (∀ i, (localHistogram fun j ↦ (b i j, a i j)) = fun v ↦ p ⟨i, v⟩) ↔ p = p₀ := by
      constructor
      · intro h
        funext ⟨i,v⟩
        exact (congrFun (h i) v).symm
      · rintro rfl i
        rfl
    simp only [heq]
    split <;> simp_all
  simp only [hind, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hw : w p₀ = ∏ i, ∏ j, M i (b i j) (a i j) :=
    Finset.prod_congr rfl (fun i _ ↦ prod_histogram (fun j ↦ (b i j, a i j)) (fun v ↦ M i v.1 v.2))
  simp only [hw, groupedPower, coordinatePower, map_prod, mul_comm]

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GeometricRestriction
section
/-! # Ground-field spectral values respect geometric border restriction

In a tensor power of fixed format the matrix-entry profiles give polynomially
many restrictions defined over the ground field. Their linear span contains
the powers of all restrictions over the extension field and consequently
of their Zariski closure. Descending span membership and taking powers
bounds the value at each individual spectral point of the ground field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped NNReal

universe v

variable {I K E : Type*} [Fintype I] [Nonempty I] [Field K] [Field E] [Algebra K E]
    {A B : I → Type v} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

omit [Nonempty I] in
/-- The power of a geometric degeneration of `S` belongs to the ground-field
span of the profile restrictions in every degree. -/
theorem groupedPower_mem_span_of_geometric_restriction (T : (∀ i, B i) → K) (S : (∀ i, A i) → K)
    (hTS : (fun b ↦ algebraMap K E (T b)) ∈ affineZariskiClosure
      {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K E (S a))}) (n : ℕ) :
    groupedPower n T ∈ Submodule.span K (Set.range (profileRestriction (B := B) n S)) := by
  classical
  apply mem_span_of_map_mem_span (E := E)
  let U := Submodule.span E (Set.range (fun p : RestrictionProfile A B n ↦
    fun x ↦ algebraMap K E (profileRestriction n S p x)))
  let f (b : ∀ i, Fin n → B i) : MvPolynomial (∀ i, B i) E := ∏ j, MvPolynomial.X (fun i ↦ b i j)
  have hmap : Set.MapsTo (fun Y w ↦ MvPolynomial.eval Y (f w))
      {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K E (S a))} (U : Set _) := by
    intro Y hY
    have heval : (fun w ↦ MvPolynomial.eval Y (f w)) = groupedPower n Y := by
      funext w
      simp [f, groupedPower, coordinatePower]
    change (fun w ↦ MvPolynomial.eval Y (f w)) ∈ U
    rw [heval]
    exact groupedPower_mem_span_profileRestrictions n S hY
  have hh := mapsTo_affineZariskiClosure_of_polynomial f hmap hTS
  simpa [affineZariskiClosure_submodule, groupedPower, coordinatePower, f, U] using hh

/-- If a tensor belongs after scalar extension to the Zariski closure of the
sitewise linear restrictions of another tensor, its value at every spectral
point of the ground field is bounded by the value of the source. -/
theorem coeffValue_le_of_geometric_restriction
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))
    (T : (∀ i, B i) → K) (S : (∀ i, A i) → K)
    (hTS : (fun b ↦ algebraMap K E (T b)) ∈ affineZariskiClosure
      {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K E (S a))}) :
    coeffValue φ T ≤ coeffValue φ S := by
  classical
  apply nnreal_le_of_pow_le_polynomial_mul_pow (Fintype.card (Σ i, B i × A i))
  intro n _
  have hb (p : RestrictionProfile A B n) :
      coeffValue φ (profileRestriction n S p) ≤ coeffValue φ S ^ n := by
    rw [← coeffValue_groupedPower φ n S]
    exact φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr (profileRestriction_restricts n S p))
  have ht := coeffValue_span_le φ (profileRestriction n S)
    (groupedPower_mem_span_of_geometric_restriction T S hTS n) hb
  simpa [RestrictionProfile, coeffValue_groupedPower] using ht

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralSublevels
section
/-! # Zariski closed sublevels of finite-site spectral values

For finitely many sites in a fixed format, the degree-`n` powers of points
of a set lie in the span of a polynomial number of powers of its members.
The span includes the powers of all points in its Zariski closure. Taking
`n`th roots eliminates the polynomial factor in the spectral evaluation.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
  {A : I → Type v} [∀ i, Fintype (A i)]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

/-- A fixed-format spectral value bound on a set persists on its Zariski
closure. This holds for the points of the actual restriction-class semiring. -/
theorem coeffValue_le_of_mem_closure {S : Set ((∀ i, A i) → K)} {T : (∀ i, A i) → K}
    (hT : T ∈ affineZariskiClosure S) {b : ℝ≥0} (hb : ∀ Y ∈ S, coeffValue φ Y ≤ b) :
    coeffValue φ T ≤ b := by
  classical
  apply nnreal_le_of_pow_le_polynomial_mul_pow (Fintype.card (∀ i, A i))
  intro n _
  obtain ⟨s, hs, hcard, hspan⟩ := exists_finset_coordinatePower_span n S
  have hmem := coordinatePower_mem_span_of_closure hT n
  rw [← hspan] at hmem
  let U (y : s) := groupedPower n y.val
  let regroup : ((Fin n → ∀ i, A i) → K) →ₗ[K] ((∀ i, Fin n → A i) → K) :=
    { toFun := fun f x ↦ f (fun j i ↦ x i j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hle : Submodule.span K (coordinatePower n '' (s : Set _)) ≤
      (Submodule.span K (Set.range U)).comap regroup := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
  have hgroup : groupedPower n T ∈ Submodule.span K (Set.range U) := hle hmem
  calc
    _ = coeffValue φ (groupedPower n T) := (coeffValue_groupedPower φ n T).symm
    _ ≤ (s.card : ℝ≥0) * b ^ n := by
      have hv (y : s) : coeffValue φ (U y) ≤ b ^ n := by
        rw [show U y = groupedPower n y.val from rfl, coeffValue_groupedPower]
        exact pow_le_pow_left' (hb y (hs y.property)) _
      simpa only [Fintype.card_coe] using coeffValue_span_le φ U hgroup hv
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- Closedness of the value sublevel itself. -/
theorem affineZariskiClosure_coeffValue_sublevel (b : ℝ≥0) :
    affineZariskiClosure {T : (∀ i, A i) → K | coeffValue φ T ≤ b} =
      {T | coeffValue φ T ≤ b} :=
  Set.Subset.antisymm (fun _ hT ↦ coeffValue_le_of_mem_closure φ hT (fun _ h ↦ h))
    (subset_affineZariskiClosure _)

/-- Closure of scaled base-two log-price sublevels at nonzero tensors,
including the collapsed price of scale zero. -/
theorem logPrice_le_of_mem_closure {S : Set ((∀ i, A i) → K)} {T : (∀ i, A i) → K}
    (hT : T ∈ affineZariskiClosure S) (hne : T ≠ 0) {c b : ℝ} (hc : 0 ≤ c)
    (hb : ∀ Y ∈ S, Y ≠ 0 → c * Real.logb 2 (coeffValue φ Y : ℝ) ≤ b) :
    c * Real.logb 2 (coeffValue φ T : ℝ) ≤ b := by
  have hpos {Y : (∀ i, A i) → K} (hY : Y ≠ 0) : 0 < (coeffValue φ Y : ℝ) := by
    exact_mod_cast zero_lt_one.trans_le (coeffValue_one_le φ hY)
  rcases hc.eq_or_lt with rfl | hc
  · simp only [zero_mul] at hb ⊢
    by_contra! h
    have hz : coeffValue φ T ≤ 0 := coeffValue_le_of_mem_closure φ hT (by
      intro Y hY
      by_cases h0 : Y = 0
      · simp [h0]
      · exact False.elim (h.not_ge (hb Y hY h0)))
    exact (not_lt_of_ge hz) (zero_lt_one.trans_le (coeffValue_one_le φ hne))
  · let B : ℝ≥0 := ⟨(2 : ℝ) ^ (b / c), Real.rpow_nonneg (by norm_num) _⟩
    have bound (Y : (∀ i, A i) → K) (hY : Y ≠ 0) :
        c * Real.logb 2 (coeffValue φ Y : ℝ) ≤ b ↔ coeffValue φ Y ≤ B := by
      rw [mul_comm, ← le_div_iff₀ hc, Real.logb_le_iff_le_rpow (by norm_num) (hpos hY)]
      rfl
    apply (bound T hne).mpr (coeffValue_le_of_mem_closure φ hT ?_)
    intro Y hY
    by_cases h0 : Y = 0
    · simp [h0]
    · exact (bound Y h0).mp (hb Y hY h0)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TriangleAPDegeneration
section
/-! # Specializing the wire triangle to arithmetic-progression support

The square `(i - 2j + k)²` splits into three integer weights, each depending
only on the two edge labels at one site. The local Laurent weights give a
polynomial path on the support of the triangle tensor. Its value at zero
retains exactly the arithmetic progressions, in every characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Polynomial

section

open scoped Classical

/-- For a sum of coordinate basis tensors, locally additive integer weights
with nonnegative total on each term specialize to the terms of total weight zero. -/
theorem basisTensor_zeroWeight_mem_closure (K : Type*) [Field K] [Infinite K]
    {I J : Type*} [Fintype I] [Fintype J] {A : I → Type*} [∀ i, Fintype (A i)]
    (a : J → ∀ i, A i) (w : ∀ i, A i → ℤ) (hw : ∀ j, 0 ≤ ∑ i, w i (a j i)) :
    (fun x ↦ ∑ j, if x = a j ∧ ∑ i, w i (a j i) = 0 then 1 else 0) ∈
      affineZariskiClosure {Y | Crossing.IsRestriction Y (Crossing.basisTensor (F := K) a)} := by
  classical
  let e (j : J) : ℤ := ∑ i, w i (a j i)
  let P (x : ∀ i, A i) : K[X] := ∑ j, if x = a j then X ^ (e j).toNat else 0
  have ht (t : K) (ht : t ≠ 0) : (fun x ↦ (P x).eval t) ∈
      {Y | Crossing.IsRestriction Y (Crossing.basisTensor (F := K) a)} := by
    apply (Crossing.restriction_basisTensor_iff _ _).mpr
    refine ⟨fun i b c ↦ if b = c then t ^ w i c else 0, fun x ↦ ?_⟩
    simp only [P, Polynomial.eval_finsetSum, Fintype.prod_ite_zero]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : x = a j
    · subst x
      simp only [ite_true, eval_X_pow, ← zpow_natCast, e, Int.toNat_of_nonneg (hw j)]
      rw [ite_eq_left_of_eq_true _ _ (propext ⟨fun _ ↦ trivial, fun _ _ ↦ trivial⟩)]
      exact Finset.induction_on (motive := fun s ↦ t ^ (∑ i ∈ s, w i (a j i)) =
        ∏ i ∈ s, t ^ w i (a j i)) Finset.univ (by simp) (fun i s hi ih ↦ by
          simp [hi, zpow_add₀ ht, ih])
    · simp [h, ← funext_iff]
  have hzero (x : ∀ i, A i) : (P x).eval 0 =
      ∑ j, if x = a j ∧ ∑ i, w i (a j i) = 0 then 1 else 0 := by
    simp only [P, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hx : x = a j
    · by_cases he : e j = 0
      · have he' : ∑ i, w i (a j i) = 0 := he
        simp [hx, he, he']
      · have hpos : (e j).toNat ≠ 0 := by have hh := hw j; change 0 ≤ e j at hh; omega
        simp [hx, zero_pow hpos, ← show e j = ∑ i, w i (a j i) from rfl, he]
    · simp [hx]
  rw [← funext hzero]
  exact polynomialCurve_zero_mem_affineZariskiClosure P ht

/-- The three weights sum to a square on every term of the triangle tensor. -/
private def triangleAPWeight (q : ℕ) : Fin 3 → Fin q × Fin q → ℤ :=
  ![fun x ↦ ((x.1.val : ℤ) - 2 * x.2.val) ^ 2,
    fun x ↦ (x.2.val : ℤ) ^ 2 - 4 * x.1.val * x.2.val,
    fun x ↦ 2 * (x.1.val : ℤ) * x.2.val]

private theorem triangleAPWeight_sum {q : ℕ} (s : Fin q × Fin q × Fin q) :
    ∑ i, triangleAPWeight q i (triangleWireTerm q s i) =
      ((s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val) ^ 2 := by
  rw [Fin.sum_univ_three]
  change ((s.1.val : ℤ) - 2 * s.2.1.val) ^ 2 +
    ((s.2.2.val : ℤ) ^ 2 - 4 * s.2.1.val * s.2.2.val) +
    2 * (s.2.2.val : ℤ) * s.1.val = _
  ring

/-- The AP tensor belongs to the restriction closure of the wire triangle. -/
theorem triangleAPTensor_mem_restrictionClosure (K : Type*) [Field K] [Infinite K] (q : ℕ) :
    triangleAPTensor K q ∈ affineZariskiClosure {Y | Crossing.IsRestriction Y
      (Crossing.basisTensor (F := K) (triangleWireTerm q))} := by
  have h := basisTensor_zeroWeight_mem_closure K (triangleWireTerm q) (triangleAPWeight q)
    (fun j ↦ triangleAPWeight_sum j ▸ sq_nonneg _)
  convert h using 1
  funext x
  simp [triangleAPTensor, triangleAPWeight_sum]

/-- This comparison is valid for every spectral point of the original field,
including finite fields, by descent from the algebraic closure. -/
theorem triangleAPTensor_value_le_wire (K : Type*) [Field K] (q : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} (Fin 3) K → _ → Prop)) :
    SiteTensor.coeffValue φ (triangleAPTensor K q) ≤ SiteTensor.coeffValue φ
      (Crossing.basisTensor (F := K) (triangleWireTerm q)) := by
  apply SiteTensor.coeffValue_le_of_geometric_restriction (E := AlgebraicClosure K)
  have ht : (fun b ↦ algebraMap K (AlgebraicClosure K) (triangleAPTensor K q b)) =
      triangleAPTensor (AlgebraicClosure K) q := by
    funext b
    simp [triangleAPTensor]
  have hs : (fun b ↦ algebraMap K (AlgebraicClosure K) (Crossing.basisTensor (triangleWireTerm q) b)) =
      Crossing.basisTensor (F := AlgebraicClosure K) (triangleWireTerm q) := by
    funext b
    simp [Crossing.basisTensor]
  rw [ht, hs]
  exact triangleAPTensor_mem_restrictionClosure (AlgebraicClosure K) q

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TriangleAPDiagonal
section
/-! # The diagonal inside the arithmetic-progression tensor

The triples `(2s, s+t, 2t)` for `s,t < r` are arithmetic progressions in
`Fin (2*r)`. At each of the three sites the incident pair determines both
parameters. Selecting those local pairs therefore leaves an independent
common label of size `r²`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SiteTensor

private def twiceLabel {r : ℕ} (s : Fin r) : Fin (2*r) := ⟨2*s.val, by omega⟩
private def sumLabel {r : ℕ} (s t : Fin r) : Fin (2*r) := ⟨s.val+t.val, by omega⟩

private def progression {r : ℕ} (a : Fin r × Fin r) : Fin (2*r) × Fin (2*r) × Fin (2*r) :=
  (twiceLabel a.1, sumLabel a.1 a.2, twiceLabel a.2)

private def readPair {r : ℕ} (i : Fin 3) (a : Fin r × Fin r) :=
  triangleWireTerm (2*r) (progression a) i

private theorem progression_weight {r : ℕ} (a : Fin r × Fin r) :
    let s := progression a
    (s.1.val : ℤ) - 2 * (s.2.1.val : ℤ) + (s.2.2.val : ℤ) = 0 := by
  simp [progression, twiceLabel, sumLabel]
  ring

private theorem coherent_of_progression {r : ℕ} (x : Fin 3 → Fin r × Fin r)
    (s : Fin (2*r) × Fin (2*r) × Fin (2*r))
    (hread : (fun i ↦ readPair i (x i)) = triangleWireTerm (2*r) s)
    (hAP : (s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val = 0) : ∀ i, x i = x 0 := by
  have h₀ : (twiceLabel (x 0).1, sumLabel (x 0).1 (x 0).2) = (s.1, s.2.1) := congrFun hread 0
  have h₁ : (sumLabel (x 1).1 (x 1).2, twiceLabel (x 1).2) = (s.2.1, s.2.2) := congrFun hread 1
  have h₂ : (twiceLabel (x 2).2, twiceLabel (x 2).1) = (s.2.2, s.1) := congrFun hread 2
  have first {a b c d : Fin (2*r)} (h : (a,b) = (c,d)) : a.val = c.val := congrArg (fun p ↦ p.1.val) h
  have second {a b c d : Fin (2*r)} (h : (a,b) = (c,d)) : b.val = d.val := congrArg (fun p ↦ p.2.val) h
  have h0a := first h₀
  have h0b := second h₀
  have h1a := first h₁
  have h1b := second h₁
  have h2a := first h₂
  have h2b := second h₂
  simp only [twiceLabel, sumLabel] at h0a h0b h1a h1b h2a h2b
  intro i
  fin_cases i
  · rfl
  · change x 1 = x 0
    apply Prod.ext <;> apply Fin.ext <;> omega
  · change x 2 = x 0
    apply Prod.ext <;> apply Fin.ext <;> omega

private theorem triangleAPTensor_eq_indicator (K : Type*) [Field K] (q : ℕ)
    (x : Fin 3 → Fin q × Fin q) :
    triangleAPTensor K q x = if ∃ s : Fin q × Fin q × Fin q, x = triangleWireTerm q s ∧
      (s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val = 0 then 1 else 0 := by
  classical
  unfold triangleAPTensor
  split_ifs with h
  · obtain ⟨s, hs, hp⟩ := h
    rw [Finset.sum_eq_single s]
    · simp [hs,hp]
    · intro t _ hts
      exact ite_eq_right fun hc ↦ hts (triangleWireTerm_injective q (hc.1.symm.trans hs))
    · simp
  · apply Finset.sum_eq_zero
    intro s _
    exact ite_eq_right fun hp ↦ h ⟨s,hp⟩

/-- Projecting to the incident pairs of the indicated progressions supplies
one common independent pair `(s,t)` at the three sites. -/
theorem diagonal_restricts_triangleAPTensor (K : Type*) [Field K] (r : ℕ) :
    Crossing.IsRestriction (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff (triangleAPTensor K (2*r)) := by
  classical
  let Y : Raw.{0} (Fin 3) K := ⟨fun _ ↦ Fin (2*r) × Fin (2*r), fun _ ↦ inferInstance, triangleAPTensor K (2*r)⟩
  apply Raw.restrict_by_read (X := Raw.diagonal (Fin 3) K (Fin r × Fin r)) (Y := Y) readPair
  intro x
  change (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff x = triangleAPTensor K _ (fun i ↦ readPair i (x i))
  rw [Raw.diagonal_coeff_at (0 : Fin 3) x, triangleAPTensor_eq_indicator]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨progression (x 0), funext (fun i ↦ congrArg (readPair i) (h i)), progression_weight _⟩
  · rintro ⟨s, hs, hp⟩
    exact coherent_of_progression x s hs hp

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0093x1
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.OldSiteEmbedding
section
/-! # Adjoining an unoccupied tensor site

The new leg has a single basis vector, so adjoining it preserves old
restrictions, products and nonvanishing.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators Classical

namespace SiteTensor

universe v u w
variable {I : Type u} {K : Type w}

namespace Raw

/-- Extend a tensor on the old sites by the one-dimensional new leg. -/
def embedOld (X : Raw.{v} I K) : Raw.{v} (Option I) K where
  Leg := fun j => j.elim PUnit X.Leg
  finiteLeg := fun j => by cases j <;> dsimp <;> infer_instance
  coeff := fun x => X.coeff fun i => x (some i)

/-- The enlarged coordinates are in bijection with the original ones. -/
def embedOldCoords (X : Raw.{v} I K) :
    (∀ j, X.embedOld.Leg j) ≃ (∀ i, X.Leg i) where
  toFun x i := x (some i)
  invFun x j := match j with
    | none => PUnit.unit
    | some i => x i
  left_inv x := by funext j; cases j <;> rfl
  right_inv x := rfl

@[simp] theorem embedOld_coeff_ne_zero_iff [Zero K] (X : Raw.{v} I K) :
    X.embedOld.coeff ≠ 0 ↔ X.coeff ≠ 0 := by
  constructor
  · intro h he
    exact h (funext fun x => congrFun he (X.embedOldCoords x))
  · intro h he
    exact h (funext fun x => congrFun he (X.embedOldCoords.symm x))

variable [Fintype I] [CommSemiring K]

/-- Extend each old local map by the identity on the new scalar leg. -/
theorem embedOld_restricts {X Y : Raw.{v} I K} (h : X.Restricts Y) :
    X.embedOld.Restricts Y.embedOld := by
  let : DecidableEq (Option I) := fun _ _ ↦ Classical.propDecidable _
  obtain ⟨M, hM⟩ := h
  let N : ∀ j, X.embedOld.Leg j → Y.embedOld.Leg j → K
    | none => fun _ _ => 1
    | some i => M i
  refine ⟨N, fun x => ?_⟩
  change X.coeff (fun i => x (some i)) = _
  refine (hM (X.embedOldCoords x)).trans ?_
  apply Fintype.sum_equiv Y.embedOldCoords.symm
  intro y
  rw [Fintype.prod_option]
  simp [embedOld, embedOldCoords, N]
  rfl

/-- A map on the scalar leg acts by a scalar which an old site can absorb. -/
@[simp] theorem embedOld_restricts_iff [Nonempty I] {X Y : Raw.{v} I K} :
    X.embedOld.Restricts Y.embedOld ↔ X.Restricts Y := by
  refine ⟨?_, embedOld_restricts⟩
  rintro ⟨M, hM⟩
  let : DecidableEq (Option I) := Classical.decEq _
  let c := M none PUnit.unit PUnit.unit
  let Z : Raw.{v} I K := {Y with coeff := c • Y.coeff}
  have hZ : Z.Restricts Y := scalar_mul_restricts c Y.coeff
  refine restrict_trans (Y := Z.coeff) ?_ hZ
  refine ⟨fun i => M (some i), fun x => ?_⟩
  refine (hM (X.embedOldCoords.symm x)).trans ?_
  apply Fintype.sum_equiv Y.embedOldCoords
  intro y
  rw [Fintype.prod_option]
  let P := ∏ i, M (some i) (x i) (y (some i))
  change Y.coeff (Y.embedOldCoords y) * (c * P) = (c * Y.coeff (Y.embedOldCoords y)) * P
  ac_rfl

private theorem embedOld_one_equivalent :
    (one I K).embedOld.Equivalent (one (Option I) K : Raw.{v} _ _) := by
  refine reindex_equivalent (fun j => ?_) (fun _ => rfl)
  cases j <;> exact Equiv.refl _

private theorem embedOld_mul_equivalent (X Y : Raw.{v} I K) :
    (X.mul Y).embedOld.Equivalent (X.embedOld.mul Y.embedOld) := by
  let e : ∀ j, (X.mul Y).embedOld.Leg j ≃ (X.embedOld.mul Y.embedOld).Leg j
    | none => (Equiv.punitProd PUnit).symm
    | some i => Equiv.refl _
  exact reindex_equivalent e fun _ => rfl

end Raw

variable [Fintype I] [CommSemiring K]

/-- The old restriction class on the enlarged site set. -/
def embedOldClass : TensorClass.{v} I K → TensorClass.{v} (Option I) K :=
  Quotient.map Raw.embedOld fun _ _ h => ⟨Raw.embedOld_restricts h.1, Raw.embedOld_restricts h.2⟩

@[simp] theorem embedOldClass_ofRaw (X : Raw.{v} I K) :
    embedOldClass (ofRaw X) = ofRaw X.embedOld := rfl

theorem embedOldClass_mono : Monotone (embedOldClass (I := I) (K := K)) :=
  fun X Y => Quotient.inductionOn₂ X Y fun _ _ => Raw.embedOld_restricts

@[simp] theorem embedOldClass_one [Nonempty I] :
    embedOldClass (1 : TensorClass.{v} I K) = 1 :=
  ofRaw_eq_iff.mpr Raw.embedOld_one_equivalent

@[simp] theorem embedOldClass_mul [Nonempty I] (X Y : TensorClass.{v} I K) :
    embedOldClass (X * Y) = embedOldClass X * embedOldClass Y :=
  Quotient.inductionOn₂ X Y fun x y => ofRaw_eq_iff.mpr (Raw.embedOld_mul_equivalent x y)

/-- Restriction order on the old classes is preserved and reflected. -/
@[simp] theorem embedOldClass_le_iff [Nonempty I] (X Y : TensorClass.{v} I K) :
    embedOldClass X ≤ embedOldClass Y ↔ X ≤ Y :=
  Quotient.inductionOn₂ X Y fun _ _ => Raw.embedOld_restricts_iff

theorem embedOldClass_injective [Nonempty I] : Function.Injective (embedOldClass.{v} (I := I) (K := K)) := by
  intro X Y h
  exact le_antisymm ((embedOldClass_le_iff _ _).1 h.le) ((embedOldClass_le_iff _ _).1 h.ge)

section Field

variable {I : Type u} {K : Type w} [Fintype I] [Nonempty I] [Field K]

omit [Nonempty I] in
theorem embedOldClass_ne_zero_iff (X : TensorClass.{v} I K) :
    embedOldClass X ≠ 0 ↔ X ≠ 0 := by
  induction X using Quotient.inductionOn with | _ X =>
    change ofRaw X.embedOld ≠ 0 ↔ ofRaw X ≠ 0
    simp only [ne_eq, ofRaw_eq_zero_iff]
    exact X.embedOld_coeff_ne_zero_iff

/-- Adjoining the new scalar leg gives an additive homomorphism in log-product notation. -/
def embedOldProduct : NonzeroProduct.{v} I K →+ NonzeroProduct.{v} (Option I) K where
  toFun x := Additive.ofMul ⟨embedOldClass (classOfProduct x),
    (embedOldClass_ne_zero_iff _).2 x.toMul.property⟩
  map_zero' := Subtype.ext embedOldClass_one
  map_add' _ _ := Subtype.ext (embedOldClass_mul _ _)

@[simp] theorem classOfProduct_embedOldProduct (x : NonzeroProduct.{v} I K) :
    classOfProduct (embedOldProduct x) = embedOldClass (classOfProduct x) := rfl

theorem embedOldProduct_injective :
    Function.Injective (embedOldProduct.{v} (I := I) (K := K)) := by
  intro X Y heq
  apply Subtype.ext
  apply embedOldClass_injective
  exact congrArg classOfProduct heq

end Field

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionPlacement
section
/-! # Old placements after adjoining a site

Grouping along the inclusion of the old sites contributes an empty product of
coordinate bases at the new site. This scalar factor realizes the old tensor
embedding, including when several slots occupy the same old site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v
variable {A I : Type} {K : Type*} [Fintype A] [Fintype I] [CommSemiring K]

private def groupSomeLegEquiv (T : Raw.{v} I K) (j : Option I) :
    (T.group some).Leg j ≃ T.embedOld.Leg j := by
  cases j with
  | none =>
    exact ⟨fun _ => PUnit.unit, fun _ t => (nomatch t.property),
      fun _ => funext fun t => (nomatch t.property), fun _ => rfl⟩
  | some i =>
    exact ⟨fun x => x ⟨i, rfl⟩,
      fun x t => (Option.some.inj t.property).symm ▸ x,
      fun x => by
        funext ⟨k, hk⟩
        cases Option.some.inj hk
        rfl,
      fun _ => rfl⟩

/-- The tensor with a trivial new slot is the old tensor placed by inclusion. -/
theorem ofRaw_embedOld_eq_group_some (T : Raw.{v} I K) :
    ofRaw T.embedOld = ofRaw (T.group some) := by
  symm
  exact ofRaw_eq_iff.mpr (Raw.reindex_equivalent (groupSomeLegEquiv T) (fun _ => rfl))

/-- Any placement using the old sites agrees with its composite with the inclusion. -/
theorem ofRaw_embedOld_group (T : Raw.{v} A K) (σ : A → I) :
    ofRaw (T.group σ).embedOld = ofRaw (T.group (some ∘ σ)) :=
  (ofRaw_embedOld_eq_group_some _).trans (ofRaw_eq_iff.mpr (Raw.group_group_equivalent T σ some))

section Prices

variable {F : Type*} [Field F] [Nonempty I]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I F → _ → Prop))
variable (ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} (Option I) F → _ → Prop))

/-- Agreement on the nonzero old tensors gives agreement for all their placements,
including zero tensors, at the respective price scales. -/
theorem rawLogPrice_group_some_comp (c d : ℝ)
    (h : ∀ X : Raw.{v} I F, X.coeff ≠ 0 →
      rawLogPrice ψ d X.embedOld = rawLogPrice φ c X)
    (T : Raw.{v} A F) (σ : A → I) :
    rawLogPrice ψ d (T.group (some ∘ σ)) = rawLogPrice φ c (T.group σ) := by
  by_cases hT : T.coeff = 0
  · have hzero {J : Type} (p : A → J) : (T.group p).coeff = 0 :=
      funext fun x => congrFun hT _
    rw [rawLogPrice_zero ψ _ _ (hzero _), rawLogPrice_zero φ _ _ (hzero _)]
  · have he := h (T.group σ) ((T.group_ne_zero_iff σ).mpr hT)
    simpa only [rawLogPrice, ofRaw_embedOld_group] using he

end Prices
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.OldSiteContraction
section
/-! # The old price of an embedded tensor factor

Contracting the extra leg commutes with tensoring by a tensor supported on
the old sites. Maximizing over the contracting covector adds the old factor's
logarithmic price.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Classical

noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

namespace Raw

omit [Nonempty I] in
/-- Old factors pass unchanged through contraction of the extra leg. -/
theorem contractNew_embedOld_mul (X : Raw.{v} I K) (T : Raw.{v} (Option I) K)
    (ξ : (X.embedOld.mul T).Leg none → K) :
    ofRaw ((X.embedOld.mul T).contractNew ξ) =
      ofRaw (X.mul (T.contractNew (fun b ↦ ξ (PUnit.unit, b)))) := by
  apply ofRaw_eq_iff.mpr
  apply reindex_equivalent (fun i ↦ Equiv.refl (X.Leg i × T.Leg (some i)))
  intro a
  change (∑ c : PUnit × T.Leg none, ξ c *
      (X.coeff (fun i ↦ (a i).1) * T.coeff (fun j ↦
        ((Equiv.piOptionEquivProd (β := (X.embedOld.mul T).Leg)).symm (c, a) j).2))) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  change (∑ b, ξ (PUnit.unit, b) *
      (X.coeff (fun i ↦ (a i).1) * T.coeff (fun j ↦
        ((Equiv.piOptionEquivProd (β := (X.embedOld.mul T).Leg)).symm ((PUnit.unit, b), a) j).2))) =
    X.coeff (fun i ↦ (a i).1) * ∑ b, ξ (PUnit.unit, b) *
      T.coeff (Equiv.piOptionEquivProd.symm (b, fun i ↦ (a i).2))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have eq : (fun j ↦
      ((Equiv.piOptionEquivProd (β := (X.embedOld.mul T).Leg)).symm ((PUnit.unit, b), a) j).2) =
      Equiv.piOptionEquivProd.symm (b, fun i ↦ (a i).2) := by
    funext j
    cases j <;> rfl
  rw [eq]
  ring

end Raw

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

/-- At nonzero tensors, the contraction price is additive in an embedded old factor. -/
theorem contractionPrice_embedOld_mul (X : Raw.{v} I K) (T : Raw.{v} (Option I) K)
    (hX : X.coeff ≠ 0) (hT : T.coeff ≠ 0) :
    contractionPrice φ (X.embedOld.mul T) = rawLogPrice φ 1 X + contractionPrice φ T := by
  have hcontract (ξ : (X.embedOld.mul T).Leg none → K) :
      rawLogPrice φ 1 ((X.embedOld.mul T).contractNew ξ) =
        rawLogPrice φ 1 (X.mul (T.contractNew (fun b ↦ ξ (PUnit.unit, b)))) := by
    simp only [rawLogPrice, Raw.contractNew_embedOld_mul]
  have hlower (η : T.Leg none → K) (hn : (T.contractNew η).coeff ≠ 0) :
      rawLogPrice φ 1 X + rawLogPrice φ 1 (T.contractNew η) ≤
        contractionPrice φ (X.embedOld.mul T) := by
    have h := le_contractionPrice φ (X.embedOld.mul T) (fun c ↦ η c.2)
    rw [hcontract, rawLogPrice_mul φ 1 _ _ hX hn] at h
    exact h
  apply le_antisymm
  · apply ciSup_le
    intro ξ
    rw [hcontract]
    let U := T.contractNew (fun b ↦ ξ (PUnit.unit, b))
    change rawLogPrice φ 1 (X.mul U) ≤ _
    by_cases hu : U.coeff = 0
    · have hz : (X.mul U).coeff = 0 := by ext; simp [Raw.mul, hu]
      rw [rawLogPrice_zero φ 1 _ hz]
      exact add_nonneg (rawLogPrice_nonneg φ zero_le_one X) (contractionPrice_nonneg φ T)
    · rw [rawLogPrice_mul φ 1 _ _ hX hu]
      exact add_le_add_right (le_contractionPrice φ T _) _
  · suffices h : contractionPrice φ T ≤
        contractionPrice φ (X.embedOld.mul T) - rawLogPrice φ 1 X by linarith
    apply ciSup_le
    intro η
    by_cases hn : (T.contractNew η).coeff = 0
    · obtain ⟨ζ, hz⟩ := T.exists_contractNew_ne_zero hT
      have hp := hlower ζ hz
      have hzpos := rawLogPrice_nonneg φ zero_le_one (T.contractNew ζ)
      rw [rawLogPrice_zero φ 1 _ hn]
      linarith
    · have hp := hlower η hn
      linarith

/-- Tensoring a nonzero class by an old class adds its spectral log price. -/
theorem classContractionPrice_embedOldProduct_add (x : NonzeroProduct.{v} I K)
    (t : NonzeroProduct.{v} (Option I) K) :
    classContractionPrice φ (classOfProduct (embedOldProduct x + t)) =
      logPoint φ x + classContractionPrice φ (classOfProduct t) := by
  obtain ⟨X, hX⟩ := Quotient.exists_rep (classOfProduct x)
  obtain ⟨T, hT⟩ := Quotient.exists_rep (classOfProduct t)
  change ofRaw X = classOfProduct x at hX
  change ofRaw T = classOfProduct t at hT
  have h := contractionPrice_embedOld_mul φ X T
    (fun h ↦ x.toMul.property (hX.symm.trans ((ofRaw_eq_zero_iff _).2 h)))
    (fun h ↦ t.toMul.property (hT.symm.trans ((ofRaw_eq_zero_iff _).2 h)))
  change classContractionPrice φ (embedOldClass (classOfProduct x) * classOfProduct t) =
    Real.logb 2 (φ.val (classOfProduct x) : ℝ) + _
  rw [← hX, ← hT, embedOldClass_ofRaw, ← ofRaw_mul]
  change contractionPrice φ (X.embedOld.mul T) = _ + contractionPrice φ T
  simpa only [rawLogPrice, one_mul] using h

/-- The unit at the enlarged site set has contraction price zero. -/
@[simp] theorem classContractionPrice_one : classContractionPrice φ 1 = 0 := by
  let U := Raw.one.{v} (Option I) K
  change contractionPrice φ U = 0
  apply le_antisymm _ (contractionPrice_nonneg φ _)
  apply ciSup_le
  intro ξ
  let i₀ : I := Classical.choice inferInstance
  have h : (U.contractNew ξ).Restricts (Raw.one I K) := by
    refine ⟨fun i _ _ ↦ if i = i₀ then ξ PUnit.unit else 1, fun _ ↦ ?_⟩
    change (∑ b : PUnit, ξ b * (1 : K)) =
      ∑ _ : I → PUnit, (1 : K) * ∏ i, (if i = i₀ then ξ PUnit.unit else (1 : K))
    simp only [Fintype.sum_unique, mul_one, one_mul, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    exact Fintype.sum_unique (f := fun b : PUnit ↦ ξ b)
  simpa [rawLogPrice, φ.property.2.1] using rawLogPrice_mono φ zero_le_one h

/-- On an old class the contraction price recovers the prescribed spectral evaluation. -/
@[simp] theorem classContractionPrice_embedOldProduct (x : NonzeroProduct.{v} I K) :
    classContractionPrice φ (classOfProduct (embedOldProduct x)) = logPoint φ x := by
  simpa [show classOfProduct (0 : NonzeroProduct.{v} (Option I) K) = 1 from rfl] using
    classContractionPrice_embedOldProduct_add φ x 0

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0094x3
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.TensorRestrictionDescent
section
/-! # Spectral comparisons of ground tensors after any scalar extension -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

universe v
variable {I K L : Type*} [Fintype I] [Nonempty I] [Field K] [Field L] [Algebra K L]

/-- Every ground spectral point is monotone for comparisons of ground tensors
proved over any extension field. The finitely many defining equations specialize
to an algebraic closure and then descend, up to a fixed factor, to the ground
field on all powers. -/
theorem spectral_le_of_baseChange
    (φ : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·))
    {X Y : TensorClass.{v} I K}
    (h : mapScalars (algebraMap K L) X ≤ mapScalars (algebraMap K L) Y) :
    φ.val X ≤ φ.val Y := by
  induction X using Quotient.inductionOn with | _ X
  induction Y using Quotient.inductionOn with | _ Y
  obtain ⟨S, hS, hxy⟩ := Raw.exists_finite_restriction_of_mapScalars (X := X) (Y := Y) h
  exact spectral_le_of_finite_baseChange (L := S) φ hxy

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.StretchClassSum
section
/-! # Applying a coefficient sum estimate to a sum of restriction classes

An ordinary sum of classes may initially use any representative of its target.
Transfer the local maps to the diagonal-times-private representative, discard its
zero images, and remove the one-dimensional auxiliary slots. This produces a sum
of actual coefficient tensors in the fixed format of the stretch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

namespace SiteTensor

variable {K : Type*} [Field K] {B C O U : Type} [Fintype B] [Fintype C] [Fintype O] [Fintype U]
  {X : B → Type} {Y : C → Type} [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

/-- Realize nonzero summands in the chosen book coordinates, including when the
original restriction used all the auxiliary sites. -/
theorem ClassOrdinarySum.in_book_format
    {A : NonzeroProduct.{0} (BookSite B C ⊕ O) K} {L : ℕ} {Z : Fin L → _}
    (hs : ClassOrdinarySum A L Z) (S : Tensor K U (∀ b, X b) (∀ c, Y c))
    (hA : ofRaw (Raw.withTrivial O (bookRaw S)) = classOfProduct A) :
    ∃ N : ℕ, 0 < N ∧ N ≤ L ∧ ∃ T : Fin N → Tensor K U (∀ b, X b) (∀ c, Y c),
      S = ∑ j, T j ∧
      ∀ j, T j ≠ 0 ∧ ∃ l, ofRaw (Raw.withTrivial O (bookRaw (T j))) ≤ classOfProduct (Z l) := by
  let R := Raw.withTrivial O (bookRaw S)
  let e : (∀ i, R.Leg i) ≃ U × (∀ b, X b) × (∀ c, Y c) :=
    (Raw.withTrivialIndex O (bookRaw S)).trans bookCoordinates
  obtain ⟨N, hN, hNL, t, he, ht⟩ := hs.nonzero_in_format R hA
  let T (j : Fin N) (u : U) (x : ∀ b, X b) (y : ∀ c, Y c) := t j (e.symm (u, x, y))
  have hraw (j : Fin N) : Raw.withTrivial O (bookRaw (T j)) = { R with coeff := t j } := by
    have h : (Raw.withTrivial O (bookRaw (T j))).coeff = t j := by
      funext q
      change t j (e.symm (e q)) = t j q
      exact congrArg (t j) (e.symm_apply_apply q)
    exact congrArg (fun f : (∀ i, R.Leg i) → K => { R with coeff := f }) h
  refine ⟨N, hN, hNL, T, ?_, fun j => ?_⟩
  · funext u x y
    have hx := congrFun he (e.symm (u, x, y))
    change S (e (e.symm (u, x, y))).1 (e (e.symm (u, x, y))).2.1 (e (e.symm (u, x, y))).2.2 = _ at hx
    simpa only [e.apply_symm_apply, Finset.sum_apply, T] using hx
  · refine ⟨fun h => (ht j).1 ?_, ?_⟩
    · funext q
      have hq := congrFun (congrFun (congrFun h (e q).1) (e q).2.1) (e q).2.2
      change t j (e.symm (e q)) = 0 at hq
      change t j q = 0
      simpa only [Equiv.symm_apply_apply] using hq
    · rw [hraw]
      exact (ht j).2

/-- Carry a finite coefficient estimate to any ordinary sum in the nonzero class
monoid. The coefficient functional `p` agrees with `h` on the nonzero classes in
this format. The constant `d` is the coefficient of `log₂ L` in the estimate. -/
theorem ClassOrdinarySum.exists_selected_of_book_format
    {A : NonzeroProduct.{0} (BookSite B C ⊕ O) K} {L : ℕ} {Z : Fin L → _}
    (hs : ClassOrdinarySum A L Z) (S : Tensor K U (∀ b, X b) (∀ c, Y c))
    (hA : ofRaw (Raw.withTrivial O (bookRaw S)) = classOfProduct A)
    (h : NonzeroProduct.{0} (BookSite B C ⊕ O) K → ℝ)
    (hmono : ∀ {x y}, classOfProduct x ≤ classOfProduct y → h x ≤ h y)
    (p : Tensor K U (∀ b, X b) (∀ c, Y c) → ℝ)
    (hprice : ∀ T t, ofRaw (Raw.withTrivial O (bookRaw T)) = classOfProduct t → p T = h t)
    {d : ℝ} (hd : 0 ≤ d)
    (hbound : ∀ N : ℕ, 0 < N → ∀ T : Fin N → Tensor K U (∀ b, X b) (∀ c, Y c),
      (∀ j, T j ≠ 0) → S = ∑ j, T j → ∃ j, p S ≤ p (T j) + d * Real.logb 2 N) :
    ∃ l, h A ≤ h (Z l) + d * Real.logb 2 L := by
  obtain ⟨N, hN, hNL, T, hsum, hT⟩ := hs.in_book_format S hA
  obtain ⟨j, hj⟩ := hbound N hN T (fun i => (hT i).1) hsum
  let r := Raw.withTrivial O (bookRaw (T j))
  have hnz : r.coeff ≠ 0 := by
    intro hz
    apply (hT j).1
    funext u x y
    exact congrFun hz ((Raw.withTrivialIndex O (bookRaw (T j))).symm (bookCoordinates.symm (u, x, y)))
  let z : NonzeroProduct.{0} (BookSite B C ⊕ O) K := Additive.ofMul ⟨ofRaw r,
    fun hz => hnz ((ofRaw_eq_zero_iff r).mp hz)⟩
  obtain ⟨l, hl⟩ := (hT j).2
  refine ⟨l, ?_⟩
  rw [hprice S A hA, hprice (T j) z rfl] at hj
  refine hj.trans (add_le_add (hmono (x := z) (y := Z l) hl) (mul_le_mul_of_nonneg_left ?_ hd))
  exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hN) (by exact_mod_cast hNL)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteWireClasses
section
/-! # Three-site wire classes as partial diagonals -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

open scoped Classical

private def occupiedLeg {α : Type} {p : Prop} (h : p) : α ≃ (p → α) where
  toFun a _ := a
  invFun f := f h
  left_inv _ := rfl
  right_inv _ := rfl

private def emptyLeg {α : Type} {p : Prop} (h : ¬ p) : Unit ≃ (p → α) where
  toFun _ hp := (h hp).elim
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := funext fun hp ↦ (h hp).elim

private def threeLegs {A : Fin 3 → Type*} (x : A 0) (y : A 1) (z : A 2) : ∀ i, A i :=
  Fin.cons x (Fin.cons y (Fin.cons z (fun i ↦ i.elim0)))

variable (F : Type*) [Field F]

private theorem coeff_pair {I α : Type} [Fintype I] [DecidableEq I] [Fintype α]
    (i j : I) (x : ∀ k, MaskLeg {i, j} α k) :
    (Raw.maskDiagonal F {i, j} α).coeff x =
      if x i (by simp) = x j (by simp) then 1 else 0 := by
  classical
  rw [Raw.maskDiagonal_coeff_at (K := F) {i, j} (Finset.mem_insert_self _ _) x]
  congr 1
  apply propext
  constructor
  · intro h
    exact (h j (by simp)).symm
  · intro h k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rfl
    · obtain rfl := Finset.mem_singleton.mp hk
      exact h.symm

/-- The first two factors of the curried wire carry its common label. -/
theorem ofRaw_ofThree_wire12 (n : ℕ) :
    ofRaw (ofThree (wire12 F n)) = ofRaw (Raw.maskDiagonal F ({0, 1} : Finset (Fin 3)) (Fin n)) := by
  let S : Finset (Fin 3) := {0, 1}
  let e : ∀ i, (ofThree (wire12 F n)).Leg i ≃ MaskLeg S (Fin n) i :=
    threeLegs (occupiedLeg (by decide)) (occupiedLeg (by decide)) (emptyLeg (by decide))
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  refine Eq.trans ?_ (coeff_pair F (0 : Fin 3) 1 (fun i ↦ e i (x i))).symm
  simp only [ofThree, wire12]
  split_ifs <;> first | rfl | contradiction

/-- The last two factors of the curried wire carry its common label. -/
theorem ofRaw_ofThree_wire23 (n : ℕ) :
    ofRaw (ofThree (wire23 F n)) = ofRaw (Raw.maskDiagonal F ({1, 2} : Finset (Fin 3)) (Fin n)) := by
  let S : Finset (Fin 3) := {1, 2}
  let e : ∀ i, (ofThree (wire23 F n)).Leg i ≃ MaskLeg S (Fin n) i :=
    threeLegs (emptyLeg (by decide)) (occupiedLeg (by decide)) (occupiedLeg (by decide))
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  refine Eq.trans ?_ (coeff_pair F (1 : Fin 3) 2 (fun i ↦ e i (x i))).symm
  simp only [ofThree, wire23]
  split_ifs <;> first | rfl | contradiction

/-- The third and first factors of the curried wire carry its common label. -/
theorem ofRaw_ofThree_wire31 (n : ℕ) :
    ofRaw (ofThree (wire31 F n)) = ofRaw (Raw.maskDiagonal F ({2, 0} : Finset (Fin 3)) (Fin n)) := by
  let S : Finset (Fin 3) := {2, 0}
  let e : ∀ i, (ofThree (wire31 F n)).Leg i ≃ MaskLeg S (Fin n) i :=
    threeLegs (occupiedLeg (by decide)) (emptyLeg (by decide)) (occupiedLeg (by decide))
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  refine Eq.trans ?_ (coeff_pair F (2 : Fin 3) 0 (fun i ↦ e i (x i))).symm
  simp only [ofThree, wire31]
  split_ifs <;> first | rfl | contradiction

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BorderComparison
section
/-! # Asymptotic rank is bounded by geometric border rank over every field

For a fixed rank bound, tensor powers of the rank locus lie in the span of a
polynomial number of histogram tensors. Each histogram tensor is defined
over the ground field. A polynomial vanishing argument extends power-span
membership to the closure, and linear descent gives the same expansion over
the ground field. The polynomial factor disappears when taking power roots.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

variable {F X Y Z : Type*} [Field F]

private theorem scalarExtension_rankProfileTensor {n r : ℕ}
    (a : RankProfile r n X) (b : RankProfile r n Y) (c : RankProfile r n Z) :
    toAlgebraicClosure (rankProfileTensor (F := F) a b c) =
      rankProfileTensor (F := AlgebraicClosure F) a b c := by
  classical
  funext x y z
  simp [toAlgebraicClosure, rankProfileTensor, Tensor.rankOne, rankProfileIndicator,
    apply_ite (algebraMap F (AlgebraicClosure F))]

private theorem scalarExtension_power (T : Tensor F X Y Z) (n : ℕ) :
    toAlgebraicClosure (Tensor.power T n) = Tensor.power (toAlgebraicClosure T) n := by
  funext x y z
  simp [toAlgebraicClosure, Tensor.power]

variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Uniform rank bound for powers of a tensor in the geometric rank-`r` closure. -/
theorem tensorRank_power_le_of_geometricBorderRankAtMost {T : Tensor F X Y Z} {r : ℕ}
    (hT : GeometricBorderRankAtMost T r) (n : ℕ) :
    tensorRank (Tensor.power T n) ≤
      (n + 1) ^ (r * Fintype.card X + r * Fintype.card Y + r * Fintype.card Z) * r ^ n := by
  classical
  let W := fun p : TripleRankProfile r n X Y Z => rankProfileTensor (F := F) p.1 p.2.1 p.2.2
  have hW : Tensor.power T n ∈ Submodule.span F (Set.range W) := by
    apply mem_span_of_toAlgebraicClosure_mem_span
    simp only [W, scalarExtension_power, scalarExtension_rankProfileTensor]
    exact power_mem_span_of_closure hT _ (fun _ hS => power_mem_span_rankProfileTensors hS n)
  have hbound := tensorRank_le_of_rankAtMost (rankAtMost_of_mem_span W
    (fun p => rankProfileTensor_rankAtMost p.1 p.2.1 p.2.2) hW)
  simpa only [TripleRankProfile, RankProfile, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, pow_add, Nat.mul_assoc] using hbound

/-- The middle inequality of the paper's rank comparison, including finite ground fields. -/
theorem asymptoticRank_le_geometricBorderRank (T : Tensor F X Y Z) :
    asymptoticRank T ≤ geometricBorderRank T :=
  asymptoticRank_le_of_polynomial_power_bound T (geometricBorderRank T) _
    (tensorRank_power_le_of_geometricBorderRankAtMost (geometricBorderRankAtMost_geometricBorderRank T))

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickContractionForward
section
/-! # The forward finite contraction kernel

Only modes `r ≥ j` contribute to the contraction of a field at one with
a field at `X`. Reindexing by `t = r - j` yields the truncation of the
forward power series at degree `N - j` (exclusive).
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open LaurentPolynomial Finset
noncomputable section

/-- The contraction at `(1, X)` is the truncated Taylor expansion of the kernel. -/
theorem contractionPolynomial_forward (N i j : ℕ) :
    contractionPolynomial N (false, i) (true, j) =
      ∑ t ∈ range (N - j), C (kernelNumerator i j * forwardKernel (i + j + 1) (t : ℤ)) *
        T (t : ℤ) := by
  rw [contractionPolynomial, Fin.sum_univ_eq_sum_range
    (fun r ↦ annihilationCoeff (false, i) r * creationCoeff (true, j) r)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    by_cases hj : j ≤ N
    · rw [show N + 1 - j = (N - j) + 1 by omega, sum_range_succ]
      congr 1
      simp only [annihilationCoeff, creationCoeff, fieldExponent, Bool.false_eq_true, ite_false,
        ite_true, T_zero, mul_one, Nat.cast_sub hj, ← mul_assoc, ← map_mul, differentiated_kernel]
    · have h₀ : N.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [show N + 1 - j = 0 by omega, show N - j = 0 by omega, creationCoeff, h₀]

end
end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0097x0
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickFinite
section
/-! # Finite exterior-algebra matrices for the Laurent fields -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

/-- Creation part of a differentiated field with modes below `N`. -/
def creationField (N : ℕ) (f : FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, creationCoeff f r.val • creation (LaurentPolynomial ℤ) r

/-- Annihilation part of a differentiated field with modes below `N`. -/
def annihilationField (N : ℕ) (f : FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, annihilationCoeff f r.val • annihilation (LaurentPolynomial ℤ) r

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickFiniteExpansion
section
/-! # Wick expansion of the truncated differentiated fields -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open scoped BigOperators

theorem creationField_anticommute (N : ℕ) (f g : FieldLabel) :
    creationField N f * creationField N g + creationField N g * creationField N f = 0 :=
  weighted_same_modes _ (creation_mul_creation (LaurentPolynomial ℤ)) _ _

theorem annihilationField_anticommute (N : ℕ) (f g : FieldLabel) :
    annihilationField N f * annihilationField N g + annihilationField N g * annihilationField N f = 0 :=
  weighted_same_modes _ (annihilation_mul_annihilation (LaurentPolynomial ℤ)) _ _

theorem annihilationField_creationField (N : ℕ) (f g : FieldLabel) :
    annihilationField N f * creationField N g + creationField N g * annihilationField N f =
      algebraMap (LaurentPolynomial ℤ) _ (contractionPolynomial N f g) :=
  weighted_mixed_modes _ _ (annihilation_mul_creation (LaurentPolynomial ℤ)) _ _

/-- Wick expansion for the actual exterior-algebra operators at finite cutoff. -/
theorem finite_normal_mul_normal (N : ℕ) (l r : List FieldLabel) :
    normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) l *
      normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) r =
      ∑ p : Matching l r, p.weight (contractionPolynomial N) •
        normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) p.residual :=
  normal_mul_normal _ _ _ (annihilationField_creationField N) (annihilationField_anticommute N) l r

/-- Exchanging two consecutive normal subwords gives the parity of the block exchange. -/
theorem finite_normal_append_swap (N : ℕ) (l r : List FieldLabel) :
    normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (l ++ r) =
      (-1 : LaurentPolynomial ℤ) ^ (l.length * r.length) •
        normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (r ++ l) :=
  normal_append_swap _ _ _ (creationField_anticommute N) (annihilationField_anticommute N) l r

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickNormalMatrix
section
/-! # Stabilization of normal products on finite Fock spaces -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open Finset LaurentPolynomial

private theorem sum_fock_modes {N : ℕ} (S : FockState N) (g : ℕ → LaurentPolynomial ℤ) :
    (∑ r : Fin N, if r.val ∈ S.val then g r.val else 0) = ∑ r ∈ S.val, g r := by
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ if r ∈ S.val then g r else 0), ← Finset.sum_filter]
  congr 1
  exact Finset.filter_mem_eq_inter.trans (inter_eq_right.mpr (mem_powerset.mp S.property))

/-- Every finite normal-product matrix element agrees with its unrestricted Laurent polynomial.
This holds for every cutoff containing its input and output, including residual words in
the two expansion orders. -/
theorem normal_matrix_apply (N : ℕ) (l : List FieldLabel) (α β : FockState N) :
    normal (LaurentPolynomial ℤ)
      (creationField N) (annihilationField N)
      l α β = mixedNormal l α.val β.val := by
  change normal (LaurentPolynomial ℤ)
    (fun f ↦ ∑ r : Fin N, creationCoeff f r • creation (LaurentPolynomial ℤ) r)
    (fun f ↦ ∑ r : Fin N, annihilationCoeff f r • annihilation (LaurentPolynomial ℤ) r)
    l α β = _
  induction l generalizing α β with
  | nil => simp only [normal, mixedNormal, Matrix.one_apply, Subtype.ext_iff]
  | cons f l ih =>
    simp only [normal, mixedNormal, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      creation_mul_apply, mul_annihilation_apply, mul_ite, mul_zero, ih, FockState.erase]
    rw [← sum_fock_modes α, ← sum_fock_modes β]
    congr 1
    · apply sum_congr rfl
      intro r _
      simp [mul_assoc]
    · apply sum_congr rfl
      intro r _
      simp [mul_left_comm, mul_comm]

/-- The increasing word of divided derivatives for a single block at one variable. -/
def fieldWord (side : Bool) (I : State) : List FieldLabel :=
  (I.sort (· ≤ ·)).map (Prod.mk side)

/-- The matrix of a normal block in the cutoff Fock space. -/
def fieldMatrix (N : ℕ) (side : Bool) (I : State) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (fieldWord side I)

/-- The cutoff matrix of a pure block has exactly the mode coefficient in its possible
degree. On setting the first variable to one this becomes a constant Laurent polynomial. -/
theorem fieldMatrix_apply (N : ℕ) (side : Bool) (I : State) (α β : FockState N) :
    fieldMatrix N side I α β =
      C (blockMode I (modeDegree (I.sort (· ≤ ·)) α.val β.val) α.val β.val) *
        T (fieldExponent side (modeDegree (I.sort (· ≤ ·)) α.val β.val)) := by
  rw [fieldMatrix, normal_matrix_apply, fieldWord, mixedNormal_one_variable]
  rfl

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickSum
section
/-! # Summation of the cleared matching coefficients -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Filter LaurentPolynomial
open scoped BigOperators

/-- The energy of the tagged, sorted list agrees with the state's energy. -/
theorem wordWeight_fieldWord (i : State) (b : Bool) :
    wordWeight Prod.snd (fieldWord b i) = weight i := by
  simp only [wordWeight, fieldWord, List.map_map]
  change (Multiset.map (fun t : ℕ ↦ 2*t+1) (i.sort (· ≤ ·) : Multiset ℕ)).sum = _
  rw [Finset.sort_eq]
  rfl

/-- Sum the stabilized matching coefficients. There are finitely many matchings,
and the completely contracted ones sum to the Pascal determinant. -/
theorem eventually_cleared_wick_sum (i j α β : State) (hij : i.card = j.card)
    (s : ℤ) (L : ℕ)
    (hterm : ∀ p : Matching (fieldWord false i) (fieldWord true j),
      ∀ᶠ N : ℕ in atTop,
        ((1 - T 1)^L * (p.weight (contractionPolynomial N) * mixedNormal p.residual α β)).coeff s -
        ((1 - T 1)^L * (p.weight (fun f g ↦ -(contractionPolynomial N g f)) *
          mixedNormal p.residual α β)).coeff s =
        (if p.residual.isEmpty then p.weight (fun f g ↦ kernelNumerator f.2 g.2) else 0) *
          (if α = β then 1 else 0)) :
    ∀ᶠ N : ℕ in atTop,
      ((1 - T 1)^L * (∑ p : Matching (fieldWord false i) (fieldWord true j),
        (p.weight (contractionPolynomial N) - p.weight (fun f g ↦ -(contractionPolynomial N g f))) *
          mixedNormal p.residual α β)).coeff s = pairing i j * (if α = β then 1 else 0) := by
  filter_upwards [eventually_all.mpr hterm] with N hN
  rw [← fullContractions_tagged_kernelNumerator i j hij.symm false true]
  simp only [fullContractions, Finset.sum_mul, Finset.mul_sum, sub_mul, mul_sub,
    AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_sub, Finsupp.finsetSum_apply, Finsupp.sub_apply]
  exact Finset.sum_congr rfl (fun p _ ↦ hN p)

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickCommutator
section
/-! # The finite supercommutator as a single sum over matchings

Reversing the second Wick expansion matches its terms with those of the first.
The unmatched normal matrix entry is common to both terms, leaving the difference
of their scalar kernel products.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

/-- An entry of the supercommutator is the sum of its signed matching contributions. -/
theorem supercommutator_apply_eq_sum (N : ℕ) (l r : List FieldLabel) (α β : FockState N) :
    let n := normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N)
    (n l * n r - (-1 : LaurentPolynomial ℤ) ^ (l.length * r.length) • (n r * n l)) α β =
      ∑ p : Matching l r,
        (p.weight (contractionPolynomial N) - p.weight (fun x y ↦ -contractionPolynomial N y x)) *
          mixedNormal p.residual α.val β.val := by
  let n := normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N)
  have h lr rr : n lr * n rr = wickSum (contractionPolynomial N) n lr rr :=
    finite_normal_mul_normal N lr rr
  have hrev := wickSum_reverse _ _ (creationField_anticommute N) (annihilationField_anticommute N)
    (contractionPolynomial N) r l
  rw [Nat.mul_comm r.length l.length] at hrev
  change (n l * n r - _ • (n r * n l)) α β = _
  rw [h, h, ← hrev]
  simp only [wickSum, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  change _ * n p.residual α β - _ * n p.residual α β = _
  rw [← sub_mul, show n p.residual α β = mixedNormal p.residual α.val β.val from normal_matrix_apply ..]

/-- The entrywise matching expansion for the forward block at one and the second
block at the Laurent indeterminate. -/
theorem fieldMatrix_commutator_apply (N : ℕ) (i j : State) (α β : FockState N) :
    (fieldMatrix N false i * fieldMatrix N true j) α β -
        (-1 : LaurentPolynomial ℤ) ^ (i.card * j.card) *
          (fieldMatrix N true j * fieldMatrix N false i) α β =
      ∑ p : Matching (fieldWord false i) (fieldWord true j),
        (p.weight (contractionPolynomial N) - p.weight (fun x y ↦ -contractionPolynomial N y x)) *
          mixedNormal p.residual α.val β.val := by
  have word_length (s : Bool) (I : State) : (fieldWord s I).length = I.card := by
    simp [fieldWord]
  simpa only [fieldMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, word_length] using
    supercommutator_apply_eq_sum N (fieldWord false i) (fieldWord true j) α β

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.FermionProduct
section
/-! # Extracting a pair of homogeneous field modes at a fixed energy -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open LaurentPolynomial

/-- If one Laurent variable is specialized to one, the missing exponent can
still be recovered from the total coupled degree of the two homogeneous modes. -/
private lemma coeff_pair (f g : ℤ → ℤ) (d e B w : ℤ)
    (hf : ∀ b, f b ≠ 0 → d = b) (hg : ∀ b, g b ≠ 0 → e = b)
    (hs : f d ≠ 0 → g e ≠ 0 → d + e = B) :
    (C (f d) * (C (g e) * T e) : LaurentPolynomial ℤ).coeff w =
      f (B-w) * g w := by
  rw [← mul_assoc, ← map_mul, ← single_eq_C_mul_T]
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases he : e = w
  · subst w
    rw [ite_eq_left rfl]
    by_cases hg0 : g e = 0
    · simp [hg0]
    by_cases hd : d = B-e
    · rw [hd]
    have hfd : f d = 0 := by
      by_contra hn
      have := hs hn hg0
      omega
    have hfb : f (B-e) = 0 := by
      by_contra hn
      exact hd (hf _ hn)
    simp [hfd, hfb]
  · rw [ite_eq_right he]
    have hgw : g w = 0 := by
      by_contra hn
      exact he (hg _ hn)
    simp [hgw]

/-- One block uses the constant field, the other uses the Laurent variable.
In either multiplication order, equal total energy shift fixes the other
exponent once the Laurent degree is prescribed. -/
theorem coeff_field_pair {N : ℕ} (i j : State) (α β γ δ : FockState N) (L : ℕ) (w : ℤ)
    (hw : (weight α.val : ℤ) - weight β.val + (weight γ.val - weight δ.val) = 0)
    (hL : 2*(L : ℤ)+2 = (weight i : ℤ)+weight j) :
    (fieldMatrix N false i α β * fieldMatrix N true j γ δ).coeff w =
      blockMode i (-1-L-w) α.val β.val * blockMode j w γ.val δ.val := by
  rw [fieldMatrix_apply, fieldMatrix_apply]
  simp only [fieldExponent, Bool.false_eq_true, ↓reduceIte, T_zero, mul_one]
  let di := modeDegree (i.sort (· ≤ ·)) α.val β.val
  let dj := modeDegree (j.sort (· ≤ ·)) γ.val δ.val
  apply coeff_pair (fun b ↦ blockMode i b α.val β.val) (fun b ↦ blockMode j b γ.val δ.val)
    di dj (-1-L) w
  · exact fun _ hn ↦ modeDegree_of_listMode_ne_zero hn
  · exact fun _ hn ↦ modeDegree_of_listMode_ne_zero hn
  · intro h₁ h₂
    have h₃ := weight_eq_of_blockMode_ne_zero h₁
    have h₄ := weight_eq_of_blockMode_ne_zero h₂
    omega

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.FermionLaurent
section
/-! # The equal-energy Laurent coefficient of the finite fermionic supercommutator -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Filter LaurentPolynomial

/-- The two truncated product expansions at a fixed equal-energy pair of
states. The states are held fixed while the occupied-mode cutoff goes to infinity. -/
def LaurentCrossingIdentity : Prop :=
  ∀ (i j a b : State), i.Nonempty → i.card = j.card → weight a = weight b → ∀ s : ℤ,
    ∀ᶠ N : ℕ in atTop, ∀ (α β : FockState N), α.val = a → β.val = b →
      (((1 - T 1) ^ order (weight i) (weight j)) *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1 : LaurentPolynomial ℤ)^(i.card*j.card) *
            ((fieldMatrix N true j * fieldMatrix N false i) α β))).coeff s =
        pairing i j * (if a = b then 1 else 0)

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.FermionExtract
section
/-! # Extracting the two shifted integer matrix products -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open Finset Filter LaurentPolynomial

private theorem coeff_sign_mul (n : ℕ) (p : LaurentPolynomial ℤ) (w : ℤ) :
    (((-1 : LaurentPolynomial ℤ)^n) * p).coeff w = ((-1 : ℤ)^n) * p.coeff w := by
  rw [show (-1 : LaurentPolynomial ℤ)^n = C ((-1 : ℤ)^n) by simp,
    ← single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
  simp

private theorem coeff_supercomm {N : ℕ} (i j : State) (hi : i.Nonempty)
    (hij : i.card = j.card) (α β : FockState N) (hαβ : weight α.val = weight β.val)
    (s : ℤ) :
    (((1 - T 1) ^ order (weight i) (weight j)) *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1 : LaurentPolynomial ℤ)^(i.card*j.card) *
            ((fieldMatrix N true j * fieldMatrix N false i) α β))).coeff s =
      truncatedRhs i j α.val β.val s N := by
  rw [coeff_clear_pow_multiplier]
  apply sum_congr rfl
  intro a _
  congr 1
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_sign_mul, Matrix.mul_apply,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  let L := order (weight i) (weight j)
  have hL := two_mul_order_add hi hij
  have hb : -1-(L : ℤ)-(s-a) = -s-1-L+a := by ring
  congr 1
  · trans ∑ k : FockState N, blockMode i (-s-1-L+a) α.val k.val *
      blockMode j (s-a) k.val β.val
    · apply sum_congr rfl
      intro k _
      rw [coeff_field_pair i j α k k β L (s-a) (by omega) hL, hb]
    · exact sum_coe_sort (range N).powerset (fun k ↦
        blockMode i (-s-1-L+a) α.val k * blockMode j (s-a) k β.val)
  · congr 1
    trans ∑ k : FockState N, blockMode j (s-a) α.val k.val *
      blockMode i (-s-1-L+a) k.val β.val
    · apply sum_congr rfl
      intro k _
      rw [mul_comm (fieldMatrix N true j α k),
        coeff_field_pair i j k β α k L (s-a) (by omega) hL, hb, mul_comm]
    · exact sum_coe_sort (range N).powerset (fun k ↦
        blockMode j (s-a) α.val k * blockMode i (-s-1-L+a) k β.val)

private theorem eventually_fits (a : State) : ∀ᶠ N : ℕ in atTop, a ∈ (range N).powerset := by
  filter_upwards [eventually_ge_atTop (weight a)] with N hN
  exact mem_powerset.mpr fun i hi ↦ mem_range.mpr ((mode_lt_weight hi).trans_le hN)

/-- The Laurent coefficient identity at equal weights implies the literal
two-mode coefficient identity at all weights. Different weights give zero
by homogeneity in each multiplication order. -/
theorem truncatedIdentity_of_laurent (h : LaurentCrossingIdentity) : TruncatedIdentity := by
  intro i j a b hi hij s
  change ∀ᶠ N : ℕ in atTop, pairing i j * (if a = b then 1 else 0) = truncatedRhs i j a b s N
  by_cases hab : weight a = weight b
  · filter_upwards [h i j a b hi hij hab s, eventually_fits a, eventually_fits b] with N hN ha hb
    let α : FockState N := ⟨a,ha⟩
    let β : FockState N := ⟨b,hb⟩
    exact (hN α β rfl rfl).symm.trans (coeff_supercomm i j hi hij α β hab s)
  · exact Eventually.of_forall fun N ↦ by
      rw [truncatedRhs_eq_zero_of_weight_ne hi hij hab]
      simp [show a ≠ b from fun he ↦ hab (congrArg weight he)]

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickContractionReverse
section
/-! # Reverse Laurent expansion of a truncated contraction

For the reversed pair the first possible mode is `i`, and its translate by
`t` contributes at Laurent degree `-t-i-j-1`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion
open LaurentPolynomial

private theorem reverse_kernelNumerator (i j : ℕ) :
    -kernelNumerator j i = (-1) ^ (i + j + 1) * kernelNumerator i j := by
  have hsign : (-1 : ℤ)^i * (-1)^i = 1 := by rw [← mul_pow]; simp
  unfold kernelNumerator
  rw [add_comm j i, ← Nat.choose_symm_add (a := i) (b := j), pow_succ, pow_add]
  linear_combination ((-1 : ℤ)^j * ((i+j).choose i : ℤ)) * hsign

private theorem reverse_contraction_mode (i j t : ℕ) :
    -(annihilationCoeff (true,j) (i+t) * creationCoeff (false,i) (i+t)) =
      C (((-1) ^ (i+j+1) : ℤ) * kernelNumerator i j * forwardKernel (i+j+1) (t : ℤ)) *
        T (-(t : ℤ) - i - j - 1) := by
  have hd := differentiated_kernel (i+t) j i
  rw [Nat.cast_add, add_sub_cancel_left, add_comm j i] at hd
  simp only [annihilationCoeff, creationCoeff, fieldExponent, ite_true, Bool.false_eq_true, ite_false,
    T_zero, mul_one, Nat.cast_add]
  rw [mul_right_comm (C _) (T _) (C _), ← map_mul, ← neg_mul, ← map_neg, hd, ← neg_mul,
    reverse_kernelNumerator]
  congr 2
  ring

/-- The negative truncated contraction of a reversed field pair, as a Laurent
polynomial in the second variable. -/
theorem neg_contractionPolynomial_reverse (N i j : ℕ) :
    -contractionPolynomial N (true,j) (false,i) =
      ∑ t ∈ Finset.range (N-i),
        C (((-1)^(i+j+1) : ℤ) * kernelNumerator i j * forwardKernel (i+j+1) (t:ℤ)) *
          T (-(t:ℤ)-i-j-1) := by
  unfold contractionPolynomial
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ annihilationCoeff (true,j) r * creationCoeff (false,i) r),
    ← Finset.sum_neg_distrib]
  have hvanish (n : ℕ) (hn : n ≤ i) :
      ∑ r ∈ Finset.range n, -(annihilationCoeff (true,j) r * creationCoeff (false,i) r) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    simp [creationCoeff, Nat.choose_eq_zero_of_lt ((Finset.mem_range.mp hr).trans_le hn)]
  rcases le_total N i with hN | hN
  · rw [hvanish N hN, Nat.sub_eq_zero_of_le hN]
    simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [Finset.sum_range_add, hvanish i le_rfl, zero_add, Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun t _ ↦ reverse_contraction_mode i j t

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.PrivateProducts
section
/-! # Private products in the proof of doubling

We keep a coefficient tensor in its actual private format. Multiplication
pairs the local indices on its occupied side and leaves one-dimensional
slots everywhere else. This identifies the private classes with additive
submonoids of the nonzero tensor products on all sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor.BookFactors

open PermutationStretch Foundation
open scoped Classical BigOperators

variable (K : Type*) [Field K] (B C O : Type) [Fintype B] [Fintype C] [Fintype O]

/-- A nonzero coefficient tensor occupying the center and one list of sites. -/
structure PrivateData where
  Center : Type
  Leg : B → Type
  finiteCenter : Fintype Center
  finiteLeg : ∀ b, Fintype (Leg b)
  coeff : Center → (∀ b, Leg b) → K
  coeff_ne : coeff ≠ 0

attribute [instance] PrivateData.finiteCenter PrivateData.finiteLeg

variable {K B C O}

/-- Insert scalar slots at all auxiliary sites, preserving nonvanishing. -/
def bookProduct {U : Type} {X : B → Type} {Y : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (O : Type) [Fintype O] (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (hT : T ≠ 0) :
    NonzeroProduct (BookSite B C ⊕ O) K :=
  Additive.ofMul ⟨ofRaw (Raw.withTrivial O (bookRaw T)), by
    change ofRaw (Raw.withTrivial O (bookRaw T)) ≠ 0
    rw [ne_eq, ofRaw_eq_zero_iff]
    intro he
    apply (bookRaw_coeff_ne_zero_iff T).mpr hT
    funext a
    exact congrFun he ((Raw.withTrivialIndex O (bookRaw T)).symm a)⟩

/-- The class of the binary diagonal occupied by both private sides. -/
def jointDiagonal (K : Type*) [Field K] (B C O : Type) [Fintype B] [Fintype C] [Fintype O] :
    NonzeroProduct (BookSite B C ⊕ O) K :=
  bookProduct O (diagAll (K := K) B C (Fin 2)) fun h => by
    simpa [diagAll, diagonalCoeff] using congrFun (congrFun (congrFun h 0) (fun _ => 0)) (fun _ => 0)

namespace PrivateData

/-- The private unit, with a one-dimensional slot at each occupied site. -/
def unit (K : Type*) [Field K] (B : Type) : PrivateData K B where
  Center := Unit
  Leg := fun _ => Unit
  finiteCenter := inferInstance
  finiteLeg _ := inferInstance
  coeff := fun _ _ => 1
  coeff_ne h := one_ne_zero (congrFun (congrFun h ()) (fun _ => ()))

/-- A product of two private tensors is still a private tensor. -/
def mul (P Q : PrivateData K B) : PrivateData K B where
  Center := P.Center × Q.Center
  Leg b := P.Leg b × Q.Leg b
  finiteCenter := inferInstance
  finiteLeg _ := inferInstance
  coeff u x := P.coeff u.1 (fun b => (x b).1) * Q.coeff u.2 (fun b => (x b).2)
  coeff_ne := by
    obtain ⟨p, x, hx⟩ : ∃ p x, P.coeff p x ≠ 0 := by
      by_contra! h
      exact P.coeff_ne (funext fun u => funext (h u))
    obtain ⟨q, y, hy⟩ : ∃ q y, Q.coeff q y ≠ 0 := by
      by_contra! h
      exact Q.coeff_ne (funext fun u => funext (h u))
    intro hz
    exact (mul_ne_zero hx hy) (congrFun (congrFun hz (p,q)) (fun b => (x b, y b)))

/-- Embed a tensor on the first private side on all sites. -/
def left (O C : Type) [Fintype O] [Fintype C] (P : PrivateData K B) :
    NonzeroProduct (BookSite B C ⊕ O) K :=
  bookProduct O (placeB C P.coeff) fun h => P.coeff_ne
    (funext fun u => funext fun x => congrFun (congrFun (congrFun h u) x) (fun _ => ()))

/-- Embed a tensor on the second private side on all sites. -/
def right (O B : Type) [Fintype O] [Fintype B] (Q : PrivateData K C) :
    NonzeroProduct (BookSite B C ⊕ O) K :=
  bookProduct O (placeC B Q.coeff) fun h => Q.coeff_ne
    (funext fun u => funext fun y => congrFun (congrFun (congrFun h u) (fun _ => ())) y)

@[simp] theorem left_unit :
    left O C (unit K B) = 0 := by
  apply Additive.ext <| Subtype.ext ?_
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (X := Raw.withTrivial O (bookRaw (placeB C (unit K B).coeff)))
    (Y := Raw.one (BookSite B C ⊕ O) K)
    (fun i => ?_)
  · intro a; rfl
  · rcases i with ((_ | (_ | _)) | _) <;> exact Equiv.refl _

@[simp] theorem right_unit :
    right O B (unit K C) = 0 := by
  apply Additive.ext <| Subtype.ext ?_
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (X := Raw.withTrivial O (bookRaw (placeC B (unit K C).coeff)))
    (Y := Raw.one (BookSite B C ⊕ O) K)
    (fun i => ?_)
  · intro a; rfl
  · rcases i with ((_ | (_ | _)) | _) <;> exact Equiv.refl _

@[simp] theorem left_mul (P Q : PrivateData K B) :
    left O C (P.mul Q) = left O C P + left O C Q := by
  apply Additive.ext <| Subtype.ext ?_
  let X := Raw.withTrivial O (bookRaw (placeB C (mul P Q).coeff))
  let Y := (Raw.withTrivial O (bookRaw (placeB C P.coeff))).mul
    (Raw.withTrivial O (bookRaw (placeB C Q.coeff)))
  change ofRaw X = ofRaw Y
  let e (i : BookSite B C ⊕ O) : X.Leg i ≃ Y.Leg i := by
    rcases i with ((_ | (_ | _)) | _)
    · exact Equiv.refl _
    · exact Equiv.refl _
    · exact (Equiv.prodUnique Unit Unit).symm
    · exact (Equiv.prodUnique PUnit PUnit).symm
  exact ofRaw_eq_iff.mpr (Raw.reindex_equivalent e fun _ => rfl)

@[simp] theorem right_mul (P Q : PrivateData K C) :
    right O B (P.mul Q) = right O B P + right O B Q := by
  apply Additive.ext <| Subtype.ext ?_
  let X := Raw.withTrivial O (bookRaw (placeC B (mul P Q).coeff))
  let Y := (Raw.withTrivial O (bookRaw (placeC B P.coeff))).mul
    (Raw.withTrivial O (bookRaw (placeC B Q.coeff)))
  change ofRaw X = ofRaw Y
  let e (i : BookSite B C ⊕ O) : X.Leg i ≃ Y.Leg i := by
    rcases i with ((_ | (_ | _)) | _)
    · exact Equiv.refl _
    · exact (Equiv.prodUnique Unit Unit).symm
    · exact Equiv.refl _
    · exact (Equiv.prodUnique PUnit PUnit).symm
  exact ofRaw_eq_iff.mpr (Raw.reindex_equivalent e fun _ => rfl)

end PrivateData

/-- The submonoid of products of any number of binary joint diagonals and
private tensors. It is used only after adjoining one more binary diagonal. -/
def targetProducts (K : Type*) [Field K] (B C O : Type) [Fintype B] [Fintype C] [Fintype O] :
    AddSubmonoid (NonzeroProduct (BookSite B C ⊕ O) K) where
  carrier := {t | ∃ n : ℕ, ∃ (p : PrivateData K B) (q : PrivateData K C),
    t = n • jointDiagonal K B C O + p.left O C + q.right O B}
  zero_mem' := ⟨0, PrivateData.unit K B, PrivateData.unit K C, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n, p, q, rfl⟩ ⟨m, p', q', rfl⟩
    refine ⟨n+m, p.mul p', q.mul q', ?_⟩
    simp only [add_nsmul, PrivateData.left_mul, PrivateData.right_mul]
    abel

theorem left_mem (p : PrivateData K B) : p.left O C ∈ targetProducts K B C O :=
  ⟨0, p, PrivateData.unit K C, by simp⟩

theorem right_mem (q : PrivateData K C) : q.right O B ∈ targetProducts K B C O :=
  ⟨0, PrivateData.unit K B, q, by simp⟩

theorem diagonal_mem : jointDiagonal K B C O ∈ targetProducts K B C O :=
  ⟨1, PrivateData.unit K B, PrivateData.unit K C, by simp⟩

/-- Every positive power of a target has a positive diagonal exponent and
one private tensor on each side. -/
theorem power_target {x : NonzeroProduct (BookSite B C ⊕ O) K}
    (hx : x ∈ targetProducts K B C O) {m : ℕ} (hm : 0 < m) :
    ∃ k : ℕ, 0 < k ∧ ∃ (p : PrivateData K B) (q : PrivateData K C),
      m • (jointDiagonal K B C O + x) = k • jointDiagonal K B C O + p.left O C + q.right O B := by
  have hmx := (targetProducts K B C O).nsmul_mem hx m
  obtain ⟨n, p, q, h⟩ := hmx
  refine ⟨m + n, Nat.add_pos_left hm _, p, q, ?_⟩
  rw [nsmul_add, h, add_nsmul]
  abel

end SiteTensor.BookFactors

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.Fused.B0093x0
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.ComparisonStates
section
/-! # A spectral point from absence of additive compression

We apply the compact state-space construction with a zero detector. The
resulting multiplicative state takes nonnegative real values, so it defines a
point of the normalized spectrum.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.AuxiliarySeparation

/-- A bounded Strassen preorder which cannot absorb a positive scalar into an
additive catalyst admits a normalized monotone semiring homomorphism. -/
theorem spectralPoint_of_no_compression {S : Type*} [CommSemiring S] [Preorder S]
    (R : S → ℕ) (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    (hmul : ∀ z a b : S, a ≤ b → z * a ≤ z * b)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hno : ∀ (D : S) (m : ℕ), 0 < m → ¬ D + (m : S) ≤ D) :
    (normalizedSpectrum ((· ≤ ·) : S → S → Prop)).Nonempty := by
  have hstates := normalizedStates_nonempty_of_no_catalyst R 0 0 hzero hbound hadd
    (fun D s m hm => by simpa only [Nat.cast_zero, zero_mul, add_zero] using hno D m hm)
  have hdom (z x : S) : z * x ≤ (R x : S) * z :=
    (hmul z _ _ (hbound x)).trans_eq (mul_comm _ _)
  obtain ⟨f, hf, hfbound, _⟩ :=
    exists_monotone_semiringHom_of_normalizedStates R 0 0 hunit hmul hdom (by simpa only [Nat.cast_zero] using hstates)
  refine ⟨fun x => ⟨f x, (hfbound x).1⟩, ?_⟩
  exact ⟨Subtype.ext (map_zero f), Subtype.ext (map_one f),
    fun x y => Subtype.ext (map_add f x y), fun x y => Subtype.ext (map_mul f x y),
    fun _ _ h => hf h⟩

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GroundFieldComparison
section
/-!
# Strict spectral comparison over every field

Adjoin the comparison `y ≤ x` to the restriction order. A normalized spectral
point for the enlarged order would contradict the strict price gap. The state
existence theorem therefore supplies a compression in that order, which pays
for the tensor powers in the original order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped NNReal

/-- Strict separation by all spectral points forces one uniform comparison for
all positive powers. Boundedness by naturals and the unit lower bound on
nonzero elements are the rank hypotheses in Strassen's restriction semiring. -/
theorem powerComparison_of_spectral_lt {S : Type*} [CommSemiring S] [Preorder S]
    [IsOrderedAddMonoid S] [IsOrderedMonoid S] (hzero : ∀ z : S, 0 ≤ z)
    (hbound : ∀ z : S, ∃ n : ℕ, z ≤ (n : S)) (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    {x y : S} (hy : y ≠ 0)
    (hgap : ∀ f : normalizedSpectrum ((· ≤ ·) : S → S → Prop), f.val x < f.val y) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  classical
  by_contra hnone
  let R (a : S) : ℕ := (hbound a).choose
  have hno (D : S) (m : ℕ) (hm : 0 < m) : ¬ TradeLE x y (D + m) D :=
    fun h => hnone (powerComparison_of_tradeCompression hzero hbound (hunit y hy) hm h)
  obtain ⟨f, hf⟩ := @spectralPoint_of_no_compression S _ (tradePreorder x y) R
    (fun a => TradeLE.of_le (hzero a)) (fun a => TradeLE.of_le (hbound a).choose_spec)
    (fun _ _ _ _ h g => TradeLE.add h g) (fun z _ _ h => TradeLE.mul_left z h)
    (fun z hz => TradeLE.of_le (hunit z hz)) hno
  have point : f ∈ normalizedSpectrum ((· ≤ ·) : S → S → Prop) :=
    ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun a b h => hf.2.2.2.2 a b (TradeLE.of_le h)⟩
  exact (hgap ⟨f, point⟩).not_ge (hf.2.2.2.2 y x (TradeLE.reversed x y))

namespace SiteTensor

universe v
variable (I K : Type*) [Fintype I] [Nonempty I] [Field K]

/-- Strict comparison in Proposition 2.1, for local linear restriction of
actual finite tensors, over the given ground field. -/
theorem strictSpectralComparison : StrictSpectralComparison.{v} I K :=
  fun _ _ _ hy hgap => powerComparison_of_spectral_lt zero_le_tensor exists_le_natCast
    (fun _ => one_le_of_ne_zero) hy hgap

/-- The finite-family ordinary-sum expansion now has no external
strict-comparison hypothesis. -/
theorem expandedStrictComparison :
    ExpandedStrictComparison (Set.range (logPoint.{v} (I := I) (K := K)))
      (fun x y => classOfProduct x ≤ classOfProduct y) ClassOrdinarySum :=
  expandedStrictComparison_of_strict (strictSpectralComparison I K)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralExtension
section
/-!
# Selecting a normalized spectral point in a one-party extension

In the finite interpolation argument of the circuit dichotomy, a monomial
specifies old tensors and wires to a newly added party. Its prescribed log
value bounds the old log prices after contraction at that party. The bound is
sharp on the submonoid where the two wire multiplicities agree. This file
proves the separation step. The same spectral point realizes all the sharp
bounds and simultaneously respects the upper bounds on the other monomials.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators NNReal
noncomputable section

section

variable {M T : Type*} [AddCommMonoid M] [AddCommMonoid T]

/-- Pull expanded strict comparison back to formal products of generators.
The ordinary summands live in the target format and are bounded by local
linear images of the indicated products. -/
private theorem comparison_on_generators
    {E : Type*} (F : E → T →+ ℝ) (eval : M →+ T)
    {res : T → T → Prop} {ordinary : T → (L : ℕ) → (Fin L → T) → Prop}
    (h : ExpandedStrictComparison (Set.range F) res ordinary) :
    ExpandedStrictComparison (Set.range fun f ↦ (F f).comp eval) Eq
      (fun x L y ↦ ∃ z : Fin L → T, ordinary (eval x) L z ∧ ∀ l, res (z l) (eval (y l))) := by
  intro J x y hj cover
  obtain ⟨k, hk, hi⟩ := h (eval x) (eval ∘ y) hj (by
    rintro _ ⟨f,rfl⟩
    exact cover _ ⟨f, rfl⟩)
  refine ⟨k, hk, fun n hn ↦ ?_⟩
  obtain ⟨L, hL, hcount, z, hsum, words⟩ := hi n hn
  choose w hw using words
  refine ⟨L, hL, hcount, fun l ↦ ∑ t, y (w l t), ?_, fun l ↦ ⟨w l, rfl⟩⟩
  exact ⟨z, by simpa using hsum, fun l ↦ by simpa using hw l⟩

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nontrivial I] [Field K]

/-- Spectral interpolation from the contraction estimates. The hypothesis on
`cost` for ordinary sums is the old spectral point's direct-sum bound after
contracting the new party. In the interval interpolation application, `G`
contains the old tensors, the full diagonal, and the balanced two-wire supply. -/
theorem spectral_extension_of_contraction_bounds
    (eval : M →+ NonzeroProduct.{v} I K) (target : M →+ ℝ) (G : AddSubmonoid M)
    (cost : NonzeroProduct.{v} I K → ℝ)
    (hmono : ∀ {x y}, classOfProduct x ≤ classOfProduct y → cost x ≤ cost y)
    (upper : ∀ x, cost (eval x) ≤ target x)
    (sharp : ∀ x ∈ G, target x ≤ cost (eval x))
    (nneg : ∀ x, 0 ≤ target x)
    (cost_sum : ∀ (x L z), ClassOrdinarySum x L z →
      ∃ l, cost x ≤ cost (z l) + Real.logb 2 L)
    (u : M) (hu : u ∈ G) (h1 : target u = 1)
    (hu1 : ∀ f, logPoint.{v} (I := I) (K := K) f (eval u) = 1) :
    ∃ f, (∀ x, logPoint.{v} (I := I) (K := K) f (eval x) ≤ target x) ∧
      ∀ x ∈ G, logPoint f (eval x) = target x := by
  classical
  let E := normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop)
  let : CompactSpace E := isCompact_iff_compactSpace.mp isCompact_spectrum
  let : Nonempty E := (spectrum_nonempty.{v} I K).to_subtype
  let F (f : E) : M →+ ℝ := (logPoint f).comp eval
  have cont (x : M) : Continuous (fun f ↦ F f x) :=
    continuous_spectralLogHom unit_le_nonzeroClass (eval x)
  have pos (f : E) (x : M) : 0 ≤ F f x := spectralLogHom_nonneg unit_le_nonzeroClass f _
  let ord (x : M) (L : ℕ) (y : Fin L → M) := ∃ z : Fin L → NonzeroProduct.{v} I K,
    ClassOrdinarySum (eval x) L z ∧ ∀ l, classOfProduct (z l) ≤ classOfProduct (eval (y l))
  have compare : ExpandedStrictComparison (Set.range F) Eq ord := @comparison_on_generators M (NonzeroProduct.{v} I K) _ _ E
    (logPoint (I := I) (K := K)) eval (fun x y ↦ classOfProduct x ≤ classOfProduct y)
    ClassOrdinarySum (expandedStrictComparison I K)
  obtain ⟨f, c, _, hle, heq⟩ := select_spectral_price_of_finite_comparison F target G 0 u
    cont pos nneg hu (h1 ▸ zero_lt_one) (fun f ↦ ⟨u, (hu1 f).symm ▸ zero_lt_one⟩) (by
      intro x hx J y cover
      obtain ⟨j, _⟩ := cover (Classical.choice inferInstance)
      refine finite_comparison_of_ordinary_sum (spectrum := Set.range F) (restricts := Eq)
        (ordinarySum := ord) (fun {j} ↦ @compare j) target (fun he ↦ (congrArg target he).le)
        (C := 1) zero_le_one ?_ (Fin.pos j) y ?_
      · intro n L Y _ hord
        obtain ⟨z, hsum, hz⟩ := hord
        obtain ⟨l, hl⟩ := cost_sum _ _ _ hsum
        have htarget := sharp (n • (0 + x)) (G.nsmul_mem (show 0 + x ∈ G by simpa) n)
        have hh := (hmono (hz l)).trans (upper _)
        exact ⟨l, by simpa only [one_mul] using htarget.trans (hl.trans (add_le_add_left hh _))⟩
      · rintro _ ⟨q, rfl⟩
        exact cover q)
  have hc : c = 1 := by
    have h := heq u hu
    change c * logPoint f (eval u) = target u at h
    simpa [hu1, h1] using h
  exact ⟨f, fun x ↦ by simpa [hc, F] using hle x, fun x hx ↦ by simpa [hc, F] using heq x hx⟩

end SiteTensor
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CrossingPacket
section
/-!
# Straightening one packet of crossing wires

When every normalized point assigns the crossing a value at most the larger
of the two noncrossing pairings, a direct sum gives a strict comparison even
at points where the crossing saturates the four-point inequality. Expansion
of a power trades the crossing packet for two side pairings whose widths
add to the original packet width.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators NNReal Classical
noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- The source classes `X,A,B` may be any three nonzero tensors. For the
four marked sites they are respectively the crossing and the two side
pairings, each initially of width one. -/
theorem exists_relative_packet (X A B : TensorClass.{v} I K) (hX : X ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0)
    (four : ∀ f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop),
      f.val X ≤ max (f.val A) (f.val B)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ b : ℕ, 0 < b ∧ ∀ R : Raw.{v} I K, ofRaw R = X^b →
      ∃ L : ℕ, (L:ℝ) ≤ (2:ℝ)^(σ*b) ∧ ∃ z : Fin L → (∀ i, R.Leg i) → K,
        R.coeff = ∑ l, z l ∧ ∀ l, ∃ u v : ℕ, u + v = b ∧ ofRaw {R with coeff := z l} ≤ A^u * B^v := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / σ)
  have hk' : 2 < σ*k := by simpa [mul_comm] using (div_lt_iff₀ hσ).mp hk
  have hkpos : 0 < k := by
    exact_mod_cast (div_pos (by norm_num : (0:ℝ) < 2) hσ).trans hk
  have nz : A^k + B^k ≠ 0 := by
    intro h
    apply pow_ne_zero k hA
    apply le_antisymm _ (zero_le_tensor _)
    calc
      A^k ≤ A^k + B^k := by simpa using add_mono (le_refl (A^k)) (zero_le_tensor (B^k))
      _ = 0 := h
  have gap (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop)) :
      f.val (X ^ k) < f.val (A^k + B^k) := by
    let φ := normalizedSpectrum.toRingHom f
    change φ (X^k) < φ (A^k + B^k)
    rw [map_add, map_pow, map_pow, map_pow]
    have apos : 0 < φ A := spectral_value_pos f hA
    have bpos : 0 < φ B := spectral_value_pos f hB
    rcases le_max_iff.mp (four f) with h | h
    · exact (pow_le_pow_left' h k).trans_lt (lt_add_of_pos_right _ (pow_pos bpos k))
    · exact (pow_le_pow_left' h k).trans_lt (lt_add_of_pos_left _ (pow_pos apos k))
  obtain ⟨C, hC, hp⟩ := strictSpectralComparison I K (X^k) (A^k+B^k) (pow_ne_zero k hX) nz gap
  let P := Fin C × (Fin C → Bool)
  let e := Fintype.equivFin P
  let factors (w : Fin C → Bool) (t : Fin C) := if w t then A^k else B^k
  let S (p : P) := ∏ t, factors p.2 t
  have hs : C • ((A^k + B^k)^C) = ∑ p, S p := by
    change _ = ∑ p : Fin C × (Fin C → Bool), ∏ t, if p.2 t then A^k else B^k
    rw [Fintype.sum_prod_type]
    simp_rw [← Fintype.prod_sum (fun (_ : Fin C) (b : Bool) => if b then A^k else B^k)]
    simp
  refine ⟨k*C, Nat.mul_pos hkpos hC, fun R hR => ?_⟩
  obtain ⟨z, hz, hu⟩ := images_of_le_sum R S (by rw [hR, ← hs, pow_mul]; exact hp C hC)
  have hcost : (Fintype.card P:ℝ) ≤ (2:ℝ)^(σ*((k*C:ℕ):ℝ)) := by
    have hpow : (C:ℝ) ≤ (2:ℝ)^C := by exact_mod_cast (Nat.lt_two_pow_self (n:=C)).le
    calc
      _ = C * (2:ℝ)^C := by simp [P]
      _ ≤ (2:ℝ)^C * (2:ℝ)^C := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (2:ℝ)^(2*(C:ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ)<2), two_mul]
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [Nat.cast_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hk'.le (Nat.cast_nonneg _)
  refine ⟨Fintype.card P,hcost,z ∘ e.symm, hz.trans (Fintype.sum_equiv e _ _ fun p => by simp), ?_⟩
  intro l
  let w := (e.symm l).2
  let left := (Finset.univ : Finset (Fin C)).filter (fun i => w i = true)
  let right := (Finset.univ : Finset (Fin C)).filter (fun i => ¬w i = true)
  have hc : left.card + right.card = C := by
    simpa [left, right] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin C)))
      (fun i => w i = true)
  refine ⟨k * left.card, k * right.card, by rw [← Nat.mul_add, hc], (hu (e.symm l)).trans_eq ?_⟩
  change (∏ t, if w t then A^k else B^k) = _
  rw [Finset.prod_ite]
  simp [left, right, pow_mul]

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.IntervalGenerators
section
/-!
# Price interpolation with two wires to a new site

A formal product records an old tensor, the numbers of copies of the two
new wires, and the number of copies of the full binary diagonal. Equal wire
counts give the products on which the contraction bound must be sharp.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor

variable {O T : Type*} [AddCommMonoid O] [AddCommMonoid T]

/-- Tensor product on the old tensors, with three independent copy counts. -/
abbrev IntervalMonomial (O : Type*) := O × ℕ × ℕ × ℕ

/-- Evaluate a formal product of an old tensor, two wires and a full diagonal. -/
def intervalEval (embed : O →+ T) (A B D : T) : IntervalMonomial O →+ T where
  toFun x := embed x.1 + x.2.1 • A + x.2.2.1 • B + x.2.2.2 • D
  map_zero' := by simp
  map_add' := by
    rintro ⟨x, m, n, k⟩ ⟨y, p, q, r⟩
    simp [add_nsmul]
    abel

/-- The target is additive, with prescribed prices on both new wires. -/
def intervalTarget (old : O →+ ℝ) (la lb : ℝ) : IntervalMonomial O →+ ℝ where
  toFun x := old x.1 + (x.2.1 : ℝ) * la + (x.2.2.1 : ℝ) * lb + (x.2.2.2 : ℝ)
  map_zero' := by simp
  map_add' := by
    rintro ⟨x, m, n, k⟩ ⟨y, p, q, r⟩
    simp [add_mul]
    ring

/-- Balanced products have the same number of copies of each wire. -/
def intervalBalanced (O : Type*) [AddCommMonoid O] : AddSubmonoid (IntervalMonomial O) where
  carrier := {x | x.2.1 = x.2.2.1}
  zero_mem' := rfl
  add_mem' := by
    rintro x y (hx : x.2.1 = x.2.2.1) (hy : y.2.1 = y.2.2.1)
    exact congrArg₂ (· + ·) hx hy

/-- Individual upper bounds and equality on balanced products determine both
wire prices, as well as the price on every embedded old tensor. -/
theorem interval_prices_of_balanced (embed : O →+ T) (A B D : T)
    (old : O →+ ℝ) (la lb : ℝ) (price : T →+ ℝ)
    (upper : ∀ x, price (intervalEval embed A B D x) ≤ intervalTarget old la lb x)
    (exactOn : ∀ x ∈ intervalBalanced O,
      price (intervalEval embed A B D x) = intervalTarget old la lb x) :
    (∀ X, price (embed X) = old X) ∧ price A = la ∧ price B = lb := by
  refine ⟨fun X ↦ ?_, ?_⟩
  · simpa [intervalEval, intervalTarget] using exactOn (X, 0, 0, 0) rfl
  have ha : price A ≤ la := by
    simpa [intervalEval, intervalTarget] using upper (0, 1, 0, 0)
  have hb : price B ≤ lb := by
    simpa [intervalEval, intervalTarget] using upper (0, 0, 1, 0)
  have hab : price A + price B = la + lb := by
    simpa [intervalEval, intervalTarget] using exactOn (0, 1, 1, 0) rfl
  constructor <;> linarith

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- If the maximum old price obtained by contracting a product is bounded by
the smaller wire supply and is attained for equal supplies, a single normalized
spectral point preserves the old prices and splits the wire price in the
prescribed proportions. The full binary diagonal fixes its scale. -/
theorem spectral_interval_of_contraction_formula
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))
    (embed : NonzeroProduct.{v} I K →+ NonzeroProduct.{v} (Option I) K)
    (A B D : NonzeroProduct.{v} (Option I) K) (hD : classOfProduct D = 2)
    (la lb : ℝ) (ha : 0 ≤ la) (hb : 0 ≤ lb)
    (upper : ∀ X (m n k : ℕ),
      classContractionPrice φ (classOfProduct (intervalEval embed A B D (X, m, n, k))) ≤
        logPoint φ X + (min m n : ℕ) * (la + lb) + (k : ℝ))
    (sharp : ∀ X (m k : ℕ),
      logPoint φ X + (m : ℝ) * (la + lb) + (k : ℝ) ≤
        classContractionPrice φ (classOfProduct (intervalEval embed A B D (X, m, m, k)))) :
    ∃ f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} (Option I) K → _ → Prop),
      (∀ X, logPoint f (embed X) = logPoint φ X) ∧ logPoint f A = la ∧ logPoint f B = lb := by
  let eval := intervalEval embed A B D
  let target := intervalTarget (logPoint φ) la lb
  let G := intervalBalanced (NonzeroProduct.{v} I K)
  let u : IntervalMonomial (NonzeroProduct.{v} I K) := (0, 0, 0, 1)
  have upper' (x) : classContractionPrice φ (classOfProduct (eval x)) ≤ target x := by
    obtain ⟨X, m, n, k⟩ := x
    refine (upper X m n k).trans ?_
    have hm : ((min m n : ℕ) : ℝ) ≤ m := by exact_mod_cast min_le_left m n
    have hn : ((min m n : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_right m n
    change _ ≤ logPoint φ X + (m : ℝ) * la + (n : ℝ) * lb + (k : ℝ)
    rw [mul_add]
    linarith [mul_le_mul_of_nonneg_right hm ha, mul_le_mul_of_nonneg_right hn hb]
  have sharp' (x) (hx : x ∈ G) : target x ≤ classContractionPrice φ (classOfProduct (eval x)) := by
    obtain ⟨X, m, n, k⟩ := x
    change m = n at hx
    subst n
    simpa [target, intervalTarget, eval, mul_add, add_assoc] using sharp X m k
  have nneg (x) : 0 ≤ target x := by
    change 0 ≤ logPoint φ x.1 + _ * la + _ * lb + _
    have := spectralLogHom_nonneg unit_le_nonzeroClass φ x.1
    positivity
  have normalized (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} (Option I) K → _ → Prop)) :
      logPoint f (eval u) = 1 := by
    have h : eval u = D := by simp [eval, u, intervalEval]
    rw [h]
    change Real.logb 2 (f.val (classOfProduct D) : ℝ) = 1
    rw [hD, show f.val 2 = 2 from map_ofNat (normalizedSpectrum.toRingHom f) 2]
    exact Real.logb_self_eq_one (by norm_num)
  obtain ⟨f, hf, hG⟩ := spectral_extension_of_contraction_bounds eval target G
    (fun x ↦ classContractionPrice φ (classOfProduct x))
    (fun h ↦ classContractionPrice_mono φ h) upper' sharp' nneg
    (classContractionPrice_ordinary_sum φ) u rfl (by simp [target, intervalTarget, u]) normalized
  exact ⟨f, interval_prices_of_balanced embed A B D (logPoint φ) la lb (logPoint f) hf hG⟩

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.TreeWirePacket
section
/-! # Tree straightening for a packet of two crossing wires

Each wire is the two-site equality tensor grouped at its actual endpoints.
At cyclically ordered terminals `a,b,c,d` the crossing pairs `a,c` and
`b,d`. The two side matchings pair `a,b` with `c,d` and `a,d` with `b,c`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators NNReal
noncomputable section

namespace SiteTensor

variable {I : Type} [Fintype I] [Nonempty I] (K : Type*) [Field K]

/-- Two independent equality tensors of dimension `q`, on the pairs
`(i,j)` and `(k,l)` with the other tensor legs trivial. -/
def wireMatching (q : ℕ) (i j k l : I) : Raw.{0} I K :=
  ((Raw.diagonal (Fin 2) K (Fin q)).group ![i, j]).mul
    ((Raw.diagonal (Fin 2) K (Fin q)).group ![k, l])

/-- A width-`m` matching has the class of `m` independent binary matchings. -/
theorem ofRaw_wireMatching_pow (i j k l : I) (m : ℕ) :
    ofRaw (wireMatching K (2 ^ m) i j k l) = ofRaw (wireMatching K 2 i j k l) ^ m := by
  simp only [wireMatching, ofRaw_mul, ofRaw_group_diagonal_fin_pow, mul_pow]

omit [Fintype I] [Nonempty I] in
private theorem grouped_bitWire_ne_zero (i j : I) :
    ((Raw.diagonal (Fin 2) K (Fin 2)).group ![i, j]).coeff ≠ 0 := by
  apply ((Raw.diagonal (Fin 2) K (Fin 2)).group_ne_zero_iff _).mpr
  intro h
  have hh := congrFun h (fun _ => (0 : Fin 2))
  change (Raw.diagonal (Fin 2) K (Fin 2)).coeff (fun _ => (0 : Fin 2)) = (0 : K) at hh
  simp [Raw.diagonal, funext_iff] at hh

private theorem ofRaw_wireMatching_ne_zero (i j k l : I) : ofRaw (wireMatching K 2 i j k l) ≠ 0 := by
  rw [wireMatching, ofRaw_mul]
  exact mul_ne_zero (fun h => grouped_bitWire_ne_zero K i j ((ofRaw_eq_zero_iff _).mp h))
    (fun h => grouped_bitWire_ne_zero K k l ((ofRaw_eq_zero_iff _).mp h))

private theorem log_wireMatching
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (i j k l : I) :
    Real.logb 2 (φ.val (ofRaw (wireMatching K 2 i j k l)) : ℝ) =
      rawWireDistance φ 1 i j + rawWireDistance φ 1 k l := by
  simpa only [wireMatching, rawWireDistance, rawLogPrice, one_mul] using
    rawLogPrice_mul φ 1 _ _ (grouped_bitWire_ne_zero K i j) (grouped_bitWire_ne_zero K k l)

/-- Tree's four-point inequality on binary wire prices bounds the spectral
value of the crossing by the larger value of the two adjacent matchings. -/
theorem wireMatching_le_max_of_fourPoint
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (a b c d : I)
    (four : rawWireDistance φ 1 a c + rawWireDistance φ 1 b d ≤
      max (rawWireDistance φ 1 a b + rawWireDistance φ 1 c d)
          (rawWireDistance φ 1 a d + rawWireDistance φ 1 b c)) :
    φ.val (ofRaw (wireMatching K 2 a c b d)) ≤
      max (φ.val (ofRaw (wireMatching K 2 a b c d))) (φ.val (ofRaw (wireMatching K 2 a d b c))) := by
  simp only [← log_wireMatching] at four
  have pos (i j k l : I) : 0 < (φ.val (ofRaw (wireMatching K 2 i j k l)) : ℝ) := by
    exact_mod_cast spectral_value_pos φ (ofRaw_wireMatching_ne_zero K i j k l)
  rw [le_max_iff] at four ⊢
  rcases four with h | h
  · left
    exact_mod_cast (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (pos a c b d) (pos a b c d)).mp h
  · right
    exact_mod_cast (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (pos a c b d) (pos a d b c)).mp h

/-- A packet of parallel crossing wires decomposes with the prescribed
overhead into local linear images of the two adjacent matchings. -/
def HasWirePacket (a b c d : I) (σ : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧
    let R := wireMatching K (2 ^ m) a c b d
    ∃ L : ℕ, (L : ℝ) ≤ (2 : ℝ) ^ (σ * m) ∧ ∃ z : Fin L → (∀ i, R.Leg i) → K,
      R.coeff = ∑ l, z l ∧ ∀ l, ∃ u v : ℕ, u + v = m ∧
        ({R with coeff := z l} : Raw I K).Restricts
          ((wireMatching K (2 ^ u) a b c d).mul (wireMatching K (2 ^ v) a d b c))

/-- At any tolerance `σ > 0` some packet of crossing bits is an ordinary
sum of at most `2^(σ*m)` local linear images of adjacent matchings. In each
summand the two side widths add to the original width `m`. -/
theorem exists_tree_wire_packet (a b c d : I)
    (tree : ∀ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop),
      rawWireDistance φ 1 a c + rawWireDistance φ 1 b d ≤
        max (rawWireDistance φ 1 a b + rawWireDistance φ 1 c d)
            (rawWireDistance φ 1 a d + rawWireDistance φ 1 b c)) {σ : ℝ} (hσ : 0 < σ) :
    HasWirePacket K a b c d σ := by
  obtain ⟨m, hm, hp⟩ := exists_relative_packet _ _ _
    (ofRaw_wireMatching_ne_zero K a c b d) (ofRaw_wireMatching_ne_zero K a b c d)
    (ofRaw_wireMatching_ne_zero K a d b c) (fun φ => wireMatching_le_max_of_fourPoint K φ a b c d
      (tree φ)) hσ
  obtain ⟨L, hL, z, hz, hrestr⟩ := hp _ (ofRaw_wireMatching_pow K a c b d m)
  refine ⟨m, hm, L, hL, z, hz, fun l => ?_⟩
  obtain ⟨u, v, huv, hr⟩ := hrestr l
  refine ⟨u, v, huv, ofRaw_le_iff.mp ?_⟩
  simpa only [ofRaw_mul, ofRaw_wireMatching_pow] using hr

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ChordGraph.ChordWiring
section
/-! # Restriction classes of chord graphs

A chord of width `m` carries `m` binary equality tensors between its
endpoints. An ordinary packet decomposition straightens two crossing chords
in the restriction order on the entire polygon.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace ChordGraph

open SiteTensor
open scoped BigOperators

variable {k : ℕ} (K : Type*) [Field K] [Nonempty (Fin k)]

/-- A binary equality tensor placed at the endpoints of one chord. -/
def wire (e : Chord k) : TensorClass.{0} (Fin k) K :=
  ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![e.1.1, e.1.2])

/-- Tensor product over the chords with their prescribed widths. -/
def graphClass (w : Widths k) : TensorClass.{0} (Fin k) K :=
  w.prod fun e m => wire K e ^ m

@[simp] theorem graphClass_zero : graphClass (k := k) K 0 = 1 :=
  Finsupp.prod_zero_index

@[simp] theorem graphClass_add (w w' : Widths k) :
    graphClass K (w + w') = graphClass K w * graphClass K w' :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

@[simp] theorem graphClass_single (e : Chord k) (m : ℕ) :
    graphClass K (Finsupp.single e m) = wire K e ^ m :=
  Finsupp.prod_single_index (pow_zero _)

@[simp] theorem graphClass_unitChord (e : Chord k) :
    graphClass K (unitChord e) = wire K e := by simp [unitChord]

@[simp] theorem graphClass_nsmul (m : ℕ) (w : Widths k) :
    graphClass K (m • w) = graphClass K w ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, graphClass_add, ih, pow_succ]

/-- Every wire is a restriction of the complete two-label diagonal. -/
theorem wire_le_two (e : Chord k) : wire K e ≤ 2 := by
  let D := Raw.diagonal (Fin k) K (Fin 2)
  calc
    wire K e ≤ ofRaw (D.group id) := ofRaw_le_iff.mpr
      (Raw.group_diagonal_restricts_of_comp id ![e.1.1, e.1.2] (Fin 2))
    _ = ofRaw D := ofRaw_eq_iff.mpr D.group_id_equivalent
    _ = 2 := ofRaw_diagonal_fin_eq_natCast (Fin k) K 2

/-- The entire graph is a restriction of the diagonal on all its bit labels. -/
theorem graphClass_le (w : Widths k) :
    graphClass K w ≤ ((2 ^ total w : ℕ) : TensorClass.{0} (Fin k) K) := by
  classical
  have htotal : total w = ∑ e ∈ w.support, w e := by
    change ∑ e ∈ w.support, 1 * w e = _
    simp
  rw [Nat.cast_pow, Nat.cast_ofNat, htotal, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun e _ => pow_le_pow_left' (wire_le_two K e) _

private theorem ofRaw_matching (i j s t : Fin k) (hij : i < j) (hst : s < t) (m : ℕ) :
    ofRaw (wireMatching K (2 ^ m) i j s t) =
      graphClass K (m • (unitChord (edge i j hij) + unitChord (edge s t hst))) := by
  rw [ofRaw_wireMatching_pow, graphClass_nsmul, graphClass_add, graphClass_unitChord,
    graphClass_unitChord]
  rfl

variable {a b c d : Fin k}

/-- The packet witness gives a direct-sum upper bound for a crossing packet.
Each leaf has the same total width and is a product of the two side matchings. -/
theorem chord_packet_of_wire_packet (hab : a < b) (hbc : b < c) (hcd : c < d) {σ : ℝ}
    (packet : HasWirePacket K a b c d σ) :
    ∃ m : ℕ, 0 < m ∧ ∃ L : ℕ, (L : ℝ) ≤ (2 : ℝ) ^ (σ * m) ∧
      ∃ u v : Fin L → ℕ, (∀ l, u l + v l = m) ∧
        graphClass K (m • crossing hab hbc hcd) ≤
          ∑ l, graphClass K (u l • parallel hab hbc hcd + v l • nested hab hbc hcd) := by
  classical
  obtain ⟨m, hm, L, hL, z, hz, hr⟩ := packet
  choose u v huv hrestr using hr
  let R := wireMatching K (2 ^ m) a c b d
  have hsum : ofRaw R ≤ ∑ l, ofRaw ({R with coeff := z l} : Raw (Fin k) K) := by
    change ofCoeffs R.coeff ≤ ∑ l, ofCoeffs (z l)
    rw [show R.coeff = ∑ l, z l from hz]
    exact ordinary_sum_le z
  refine ⟨m, hm, L, hL, u, v, huv, ?_⟩
  calc
    _ = ofRaw R := (ofRaw_matching K a c b d (hab.trans hbc) (hbc.trans hcd) m).symm
    _ ≤ _ := hsum
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro l _
      exact (ofRaw_le_iff.mpr (hrestr l)).trans_eq (by
        rw [ofRaw_mul, ofRaw_matching K a b c d hab hcd,
          ofRaw_matching K a d b c (hab.trans (hbc.trans hcd)) hbc, graphClass_add]
        rfl)

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ChordGraph.BoundedPatchReplacementWiring
section
/-! # The coordinate wiring of an integer-width polygon graph -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical BigOperators
noncomputable section

namespace ChordGraph

open SiteTensor

variable {k : ℕ}

/-- A bundle of parallel wires is one chord. Unused chords have singleton alphabet. -/
def portGraph (k : ℕ) : PortGraph (Fin k) (Chord k) := ⟨fun e => e.1.1, fun e => e.1.2⟩

abbrev Index (g : Widths k) (e : Chord k) := Fin (2 ^ g e)

abbrev State (g : Widths k) (i : Fin k) := (portGraph k).State (Index g) i

/-- Equality of the two copies of every chord index in the independent vertex states. -/
def raw (F : Type*) [Field F] (g : Widths k) : Raw.{0} (Fin k) F :=
  ⟨State g, fun _ => inferInstance, (portGraph k).wiring (Index g)⟩

theorem sum_port_width (g : Widths k) (i : Fin k) :
    ∑ p : (portGraph k).Port i, g p.1.1 = load i g := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, Finset.sum_add_distrib, hx,hy]
  | single e m =>
    rw [load_single]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Chord k × Bool => (portGraph k).vertex p.1 p.2 = i)) (by simp) (fun p => Finsupp.single e m p.1)]
    rw [Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    classical
    simp only [Fintype.sum_bool]
    rw [Finset.sum_eq_single e]
    · simp only [Finsupp.single_eq_same, PortGraph.vertex, portGraph, add_mul, ite_mul, one_mul,
        zero_mul]
      simp only [@eq_comm _ i, add_comm]
    · intro f _ h
      simp [Finsupp.single_eq_of_ne h]
    · simp

theorem card_state (g : Widths k) (i : Fin k) : Fintype.card (State g i) = 2^(load i g) := by
  rw [← sum_port_width]
  simp [State, PortGraph.State, Index, Fintype.card_pi, Finset.prod_pow_eq_pow_sum]

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end
end

-- PART OAI.SpectralParts.P29
section


-- MODULE OAI.Fused.B0093x3
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionContraction
section
/-! # Contraction prices for the two wires through the new party

A contraction yields an arbitrary matrix on the two old endpoints. Both the
row-label and the column-label wire supply this matrix. When the two label
types agree, the equality covector attains the old wire.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical NNReal
noncomputable section

namespace SiteTensor

variable {I : Type} {K : Type*} [Fintype I] [Nonempty I] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))

omit [Nonempty I] in
private theorem contractNew_newStar_eq (a b : I) (A B : Type) [Fintype A] [Fintype B]
    (ξ : A × B → K) :
    (Raw.newStar K a b A B).contractNew ξ =
      Raw.endpointMatrix a b A B (fun s t ↦ ξ (s,t)) := by
  exact congrArg (Raw.mk _ _) (funext (Raw.contractNew_newStar_coeff K a b A B ξ))

/-- Every covector on the two new-party wires yields a matrix supplied by
either old endpoint wire. -/
theorem contractionPrice_newStar_le (a b : I) (A B : Type) [Fintype A] [Fintype B] :
    contractionPrice φ (Raw.newStar K a b A B) ≤
      min (rawLogPrice φ 1 ((Raw.diagonal (Fin 2) K A).group ![a,b]))
          (rawLogPrice φ 1 ((Raw.diagonal (Fin 2) K B).group ![a,b])) := by
  apply ciSup_le
  intro ξ
  rw [contractNew_newStar_eq a b A B ξ]
  exact le_min (rawLogPrice_mono φ zero_le_one (Raw.endpointMatrix_restricts_leftWire a b _))
    (rawLogPrice_mono φ zero_le_one (Raw.endpointMatrix_restricts_rightWire a b _))

/-- Choosing the equality covector on a pair of wires with the same label
space realizes exactly the old wire joining their other endpoints. -/
theorem contractionPrice_newStar_self (a b : I) (A : Type) [Fintype A] :
    contractionPrice φ (Raw.newStar K a b A A) =
      rawLogPrice φ 1 ((Raw.diagonal (Fin 2) K A).group ![a,b]) := by
  apply le_antisymm ((contractionPrice_newStar_le φ a b A A).trans (min_le_left _ _))
  let ξ (s : A × A) : K := if s.1 = s.2 then 1 else 0
  have h := le_contractionPrice φ (Raw.newStar K a b A A) ξ
  rw [contractNew_newStar_eq, rawLogPrice, Raw.ofRaw_endpointMatrix_diagonal] at h
  exact h

private theorem logPrice_wire_power (a b : I) (n : ℕ) :
    rawLogPrice φ 1 ((Raw.diagonal (Fin 2) K (Fin n → Fin 2)).group ![a,b]) =
      n * rawWireDistance φ 1 a b := by
  rw [rawLogPrice, ofRaw_group_diagonal_fun_fin]
  change 1 * Real.logb 2 (normalizedSpectrum.toRingHom φ (_ ^ n) : ℝ≥0) = _
  rw [map_pow, NNReal.coe_pow, Real.logb_pow, one_mul]
  simp [rawWireDistance, rawLogPrice, normalizedSpectrum.toRingHom]

private theorem ofRaw_newStar_words (a b : I) (m n : ℕ) :
    ofRaw (Raw.newStar K a b (Fin m → Fin 2) (Fin n → Fin 2)) =
      ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some a]) ^ m *
      ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some b]) ^ n := by
  rw [ofRaw_newStar, ofRaw_group_diagonal_fun_fin, ofRaw_group_diagonal_fun_fin]

/-- The smaller of the two wire multiplicities bounds the old contraction
price in units of the old endpoint distance. -/
theorem classContractionPrice_wire_powers_le (a b : I) (m n : ℕ) :
    classContractionPrice φ
      (ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some a]) ^ m *
       ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some b]) ^ n) ≤
      min (m : ℝ) n * rawWireDistance φ 1 a b := by
  rw [← ofRaw_newStar_words]
  have h := contractionPrice_newStar_le φ a b (Fin m → Fin 2) (Fin n → Fin 2)
  have hdist : 0 ≤ rawWireDistance φ 1 a b := rawLogPrice_nonneg φ zero_le_one _
  rw [logPrice_wire_power, logPrice_wire_power, ← min_mul_of_nonneg _ _ hdist] at h
  exact h

/-- Equal powers of the new wires attain the prescribed old distance. -/
theorem classContractionPrice_wire_powers_self (a b : I) (m : ℕ) :
    classContractionPrice φ
      (ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some a]) ^ m *
       ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some b]) ^ m) =
      (m : ℝ) * rawWireDistance φ 1 a b := by
  rw [← ofRaw_newStar_words]
  exact (contractionPrice_newStar_self φ a b (Fin m → Fin 2)).trans
    (logPrice_wire_power φ a b m)

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IntervalPlacement
section
/-! # Wire generators for inserting an interval point -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical NNReal
noncomputable section

namespace SiteTensor

variable {I : Type} {K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- The binary wire from the new party to an old site. -/
def intervalWire (K : Type*) [Field K] (a : I) : NonzeroProduct.{0} (Option I) K := by
  let W := Raw.diagonal (Fin 2) K (Fin 2)
  have hn : W.coeff ≠ 0 := by
    intro he
    have h : W.coeff (fun _ => (0 : Fin 2)) = (0 : K) := congrFun he (fun _ => (0 : Fin 2))
    simp [W, Raw.diagonal, funext_iff] at h
  let X := W.group ![none, some a]
  exact Additive.ofMul ⟨ofRaw X, fun h ↦ (W.group_ne_zero_iff _).mpr hn ((ofRaw_eq_zero_iff X).mp h)⟩

@[simp] theorem classOfProduct_intervalWire (a : I) :
    classOfProduct (intervalWire K a) =
      ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none, some a]) := rfl

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))

theorem contractionPrice_intervalWires_le (a b : I) (m n : ℕ) :
    classContractionPrice φ (classOfProduct (m • intervalWire K a + n • intervalWire K b)) ≤
      min (m : ℝ) n * rawWireDistance φ 1 a b :=
  classContractionPrice_wire_powers_le φ a b m n

theorem contractionPrice_intervalWires_equal (a b : I) (m : ℕ) :
    classContractionPrice φ (classOfProduct (m • intervalWire K a + m • intervalWire K b)) =
      m * rawWireDistance φ 1 a b :=
  classContractionPrice_wire_powers_self φ a b m

/-- Agreement on old products gives agreement on every old raw tensor, including zero. -/
theorem group_some_logPrice_of_old_logPoint
    (ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Option I) K → _ → Prop))
    (hold : ∀ X, logPoint ψ (embedOldProduct X) = logPoint φ X) (T : Raw.{0} I K) :
    rawLogPrice ψ 1 (T.group some) = rawLogPrice φ 1 T := by
  by_cases h : T.coeff = 0
  · have hh : (T.group some).coeff = 0 := not_not.mp (fun hn => ((T.group_ne_zero_iff some).mp hn) h)
    rw [rawLogPrice_zero _ _ _ h, rawLogPrice_zero _ _ _ hh]
  let X : NonzeroProduct.{0} I K := Additive.ofMul ⟨ofRaw T, fun he => h ((ofRaw_eq_zero_iff _).mp he)⟩
  have he := hold X
  change Real.logb 2 (ψ.val (ofRaw T.embedOld) : ℝ) = Real.logb 2 (φ.val (ofRaw T) : ℝ) at he
  simpa only [rawLogPrice, one_mul, ofRaw_embedOld_eq_group_some] using he

theorem logPoint_intervalWire_eq
    (ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Option I) K → _ → Prop)) (a : I) :
    logPoint ψ (intervalWire K a) = rawWireDistance ψ 1 none (some a) := by
  simp only [rawWireDistance, rawLogPrice, one_mul]
  rfl

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0114x1
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.WirePowerClass
section
/-!
# Restriction classes of direct sums of wire powers

The source of the local linear maps in the crossing construction has one copy
tag at each site, one wire tag per factor, and one equality string for each
selected wire. These coefficient coordinates give the multiple of a semiring
power that occurs in strict spectral comparison.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace Crossing

open SiteTensor

variable {I : Type*} [Fintype I] [Nonempty I] (F : Type*) [Field F]

/-- Tagging every local basis with a common copy index realizes an additive
multiple of the restriction class. -/
theorem ofRaw_copiesBasis {S : Type} [Fintype S] {A : I → Type} [∀ i, Fintype (A i)]
    (term : S → ∀ i, A i) (k : ℕ) :
    ofRaw (I := I) (K := F) ⟨fun i ↦ Fin k × A i, fun _ ↦ inferInstance,
      basisTensor (copiesBasis term k)⟩ =
      k • ofRaw (I := I) (K := F) ⟨A, inferInstance, basisTensor term⟩ := by
  have h := basisTensor_paired_eq_mul (K := F) (fun (r : Fin k) (_ : I) ↦ r) term
    (copiesBasis term k) (fun i ↦ Equiv.refl (Fin k × A i)) (fun _ _ _ ↦ rfl)
  rw [h, nsmul_eq_mul, ← ofRaw_diagonal_fin_eq_natCast I F k]
  congr 1
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (fun _ ↦ Equiv.refl (Fin k))
  intro x
  simp only [basisTensor, Raw.diagonal]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> first | rfl | contradiction

/-- Choosing a basis term independently in each of the copies realizes the
semiring tensor power. -/
theorem ofRaw_powerBasis {S : Type} [Fintype S] {A : I → Type} [∀ i, Fintype (A i)]
    (term : S → ∀ i, A i) (j : ℕ) :
    ofRaw (I := I) (K := F) ⟨fun i ↦ Fin j → A i, fun _ ↦ inferInstance,
      basisTensor (powerBasis term j)⟩ =
      ofRaw (I := I) (K := F) ⟨A, inferInstance, basisTensor term⟩ ^ j := by
  have he : basisTensor (F := F) (powerBasis term j) = groupedPower j (basisTensor term) :=
    funext (basisTensor_power term j)
  rw [he, ofRaw_groupedPower]

/-- The concrete local-coordinate source in strict spectral comparison is
the indicated additive multiple of the power of the sum of wire classes. -/
theorem ofRaw_copiesOfWirePower {E : Type} [Fintype E] (wires : E → Wire I) (k j : ℕ) :
    ofRaw (I := I) (K := F) ⟨fun i ↦ Fin k × (Fin j → Σ e, (wires e).Leg i),
      fun _ ↦ inferInstance, copiesOfWirePower (F := F) wires k j⟩ =
      k • (∑ e, ofRaw ((wires e).raw F)) ^ j := by
  rw [copiesOfWirePower, ofRaw_copiesBasis, ofRaw_powerBasis]
  exact congrArg (fun z : TensorClass.{0} I F ↦ k • z ^ j)
    (SiteTensor.ofRaw_sumBasis (I := I) (A := fun e ↦ (wires e).Leg) (K := F) (fun e ↦ (wires e).basisTerm))

end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.WireWidthClass
section
/-! # Factorization of a wire by its width

The coefficient is the indicator of equality of the two endpoint strings.
Separating the bits in every local coordinate realizes a width-`m` wire as
the `m`th tensor power of the one-bit wire.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical BigOperators
noncomputable section

namespace Crossing.Wire

open SiteTensor

variable {I : Type*}

/-- A wire enforces equality, bit for bit, at its two endpoints. -/
theorem raw_coeff [Fintype I] (K : Type*) [CommSemiring K] (e : Wire I) (x : ∀ i, e.Leg i) :
    (e.raw K).coeff x = if (fun t : Fin e.width => x e.left ⟨t, Or.inl rfl⟩) =
      (fun t : Fin e.width => x e.right ⟨t, Or.inr rfl⟩) then 1 else 0 := by
  let l := fun t : Fin e.width => x e.left ⟨t, Or.inl rfl⟩
  let r := fun t : Fin e.width => x e.right ⟨t, Or.inr rfl⟩
  have he (s : Fin e.width → Bool) : x = e.basisTerm s ↔ l = s ∧ r = s := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨hl, hr⟩
      funext i ⟨t, hi⟩
      rcases hi with rfl | rfl
      · exact congrFun hl t
      · exact congrFun hr t
  change (e.raw K).coeff x = if l = r then 1 else 0
  simp only [raw, basisTensor, he]
  by_cases h : l = r
  · simp [h]
  · have hn (s) : ¬(l = s ∧ r = s) := fun ⟨hl, hr⟩ => h (hl.trans hr.symm)
    simp [h, hn]

private def widthLegEquiv (e : Wire I) (m : ℕ) (i : I) :
    ({e with width := m} : Wire I).Leg i ≃ (Fin m → ({e with width := 1} : Wire I).Leg i) where
  toFun x j t := x ⟨j, t.2⟩
  invFun y t := y t.1 ⟨0, t.2⟩
  left_inv _ := rfl
  right_inv y := by
    funext j t
    exact congrArg (y j) (Subtype.ext (Subsingleton.elim _ _))

/-- Decomposing both endpoint strings into their individual bits identifies
the wire class with the corresponding semiring power, including width zero. -/
theorem ofRaw_setWidth_eq_pow [Fintype I] [Nonempty I] (F : Type*) [Field F] (e : Wire I)
    (m : ℕ) : ofRaw (({e with width := m} : Wire I).raw F) =
      ofRaw (({e with width := 1} : Wire I).raw F) ^ m := by
  let b : Wire I := {e with width := 1}
  let d : Wire I := {e with width := m}
  change ofRaw (d.raw F) = ofRaw (b.raw F) ^ m
  rw [← ofRaw_groupedPower m (b.raw F).coeff]
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (widthLegEquiv e m)
  intro x
  change (d.raw F).coeff x = ∏ j : Fin m, (b.raw F).coeff (fun i => widthLegEquiv e m i (x i) j)
  rw [raw_coeff F d (fun i => x i)]
  simp_rw [raw_coeff]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro he j
    funext t
    exact congrFun he j
  · intro he
    funext j
    exact congrFun (he j) 0

private theorem binaryEnds_injective (e : Wire I) :
    Function.Injective (![e.left, e.right] : Fin 2 → I) := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [e.distinct, Ne.symm e.distinct]

/-- The binary diagonal before grouping the two labelled endpoints. -/
private theorem binary_diagonal_coeff (F : Type*) [Field F] (y : Fin 2 → Fin 2) :
    (Raw.diagonal (Fin 2) F (Fin 2)).coeff y = if y 0 = y 1 then 1 else 0 := by
  have he (t : Fin 2) : y = (fun _ => t) ↔ y 0 = t ∧ y 1 = t := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      funext j
      fin_cases j <;> assumption
  by_cases h : y 0 = y 1
  · simp [Raw.diagonal, he, h]
  · have hn (t) : ¬(y 0 = t ∧ y 1 = t) := fun ⟨h0, h1⟩ => h (h0.trans h1.symm)
    simp [Raw.diagonal, he, h, hn]

private def endpointFiberEquiv (e : Wire I) (i : I) :
    {j : Fin 2 // ![e.left, e.right] j = i} ≃ {_t : Fin 1 // i = e.left ∨ i = e.right} := by
  let f (j : {j : Fin 2 // ![e.left, e.right] j = i}) :
      {_t : Fin 1 // i = e.left ∨ i = e.right} := ⟨0, by
    obtain ⟨j, hj⟩ := j
    fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr hj.symm⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b _
    exact Subtype.ext (binaryEnds_injective e (a.property.trans b.property.symm))
  · rintro ⟨t, ht⟩
    rcases ht with rfl | rfl
    · exact ⟨⟨0, rfl⟩, Subtype.ext (Subsingleton.elim _ _)⟩
    · exact ⟨⟨1, rfl⟩, Subtype.ext (Subsingleton.elim _ _)⟩

/-- Grouping the two labelled slots of the binary diagonal at their endpoints
produces the one-bit wire restriction class, with unit-dimensional slots away
from the endpoints. -/
theorem ofRaw_binary_eq_group_diagonal [Fintype I] (F : Type*) [Field F] (e : Wire I) :
    ofRaw (({e with width := 1} : Wire I).raw F) =
      ofRaw ((Raw.diagonal (Fin 2) F (Fin 2)).group ![e.left, e.right]) := by
  let b : Wire I := {e with width := 1}
  let E (i : I) := (endpointFiberEquiv e i).symm.arrowCongr finTwoEquiv.symm
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent E
  intro x
  let a := x e.left ⟨0, Or.inl rfl⟩
  let c := x e.right ⟨0, Or.inr rfl⟩
  let y (j : Fin 2) : Fin 2 := E (![e.left, e.right] j) (x _) ⟨j, rfl⟩
  change (b.raw F).coeff x = (Raw.diagonal (Fin 2) F (Fin 2)).coeff y
  rw [raw_coeff F b (fun i => x i), binary_diagonal_coeff]
  have h0 : y 0 = finTwoEquiv.symm a := by rfl
  have h1 : y 1 = finTwoEquiv.symm c := by rfl
  simp only [h0, h1, Equiv.apply_eq_iff_eq]
  congr 1
  apply propext
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    funext t
    simpa only [Subsingleton.elim t 0] using h

end Crossing.Wire

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CrossingWireClass
section
/-!
# The crossing as a product of ordinary wires

The coefficient tensor with equality constraints on the diameters is the
tensor product, in the semiring of marked-site tensors, of those diameter
wires. Thus every normalized spectral point evaluates it as their product.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- Group local coordinates of finitely many, possibly different, factors. -/
def Raw.finProduct {n : ℕ} (T : Fin n → Raw.{v} I K) : Raw.{v} I K :=
  ⟨fun i => ∀ j, (T j).Leg i, fun _ => inferInstance,
    fun x => ∏ j, (T j).coeff (fun i => x i j)⟩

/-- Grouping the factors represents their product in the restriction semiring. -/
theorem ofRaw_finProduct {n : ℕ} (T : Fin n → Raw.{v} I K) :
    ofRaw (Raw.finProduct T) = ∏ j, ofRaw (T j) := by
  classical
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    apply Quotient.sound
    apply Raw.reindex_equivalent (fun i => Equiv.equivPUnit ((j : Fin 0) → (T j).Leg i))
    intro x
    change ∏ j : Fin 0, (T j).coeff (fun i => x i j) = 1
    simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, ← ih, ← ofRaw_mul]
    apply Quotient.sound
    apply Raw.reindex_equivalent (fun i => (Fin.consEquiv (fun j => (T j).Leg i)).symm)
    intro x
    exact Fin.prod_univ_succ _

end SiteTensor

namespace Crossing

open SiteTensor

variable {D : ℕ}

/-- The marked diameter wire of width `m`. -/
def diameterWire (i : Fin D) (m : ℕ) : Wire (AxisSite D) :=
  ⟨some (i, false), some (i, true), by simp, m⟩

/-- The crossing tensor as a finite-site raw tensor. -/
def crossingRaw (F : Type*) [Field F] (D m : ℕ) : Raw.{0} (AxisSite D) F where
  Leg := AxisLeg m
  finiteLeg
    | none => inferInstanceAs (Fintype Unit)
    | some _ => inferInstanceAs (Fintype (BitString m))
  coeff := crossingTensor F D m

private def diameterLegEquiv (m : ℕ) (p : AxisSite D) :
    (∀ i : Fin D, (diameterWire i m).Leg p) ≃ AxisLeg m p :=
  match p with
  | none =>
    { toFun := fun _ => ()
      invFun := fun _ _ _ => false
      left_inv := fun _ => by funext i t; rcases t.2 with h | h <;> cases h
      right_inv := fun _ => rfl }
  | some (i, b) =>
    { toFun := fun x t => x i ⟨t, by cases b <;> simp [diameterWire]⟩
      invFun := fun u _ t => u t.1
      left_inv := fun x => by
        funext j t
        rcases t with ⟨v, ht⟩
        rcases ht with h | h <;> cases h <;> rfl
      right_inv := fun _ => rfl }

/-- The grouped product of diameter wires is precisely the crossing array. -/
theorem ofRaw_crossingRaw (F : Type*) [Field F] (D m : ℕ) :
    ofRaw (crossingRaw F D m) = ∏ i : Fin D, ofRaw ((diameterWire i m).raw F) := by
  rw [← ofRaw_finProduct]
  symm
  apply Quotient.sound
  apply Raw.reindex_equivalent (diameterLegEquiv m)
  intro x
  change ∀ p : AxisSite D, ∀ i : Fin D, (diameterWire i m).Leg p at x
  change (∏ i : Fin D, ((diameterWire i m).raw F).coeff (fun p => x p i)) = _
  change _ = ∏ i : Fin D, equalityEntry F
    (diameterLegEquiv m _ (x (some (i, false)))) (diameterLegEquiv m _ (x (some (i, true))))
  apply Finset.prod_congr rfl
  intro i _
  exact Wire.raw_coeff F (diameterWire i m) (fun p => x p i)

/-- Separate bits give independent copies of the unit-width crossing. -/
theorem ofRaw_crossingRaw_eq_pow (F : Type*) [Field F] (D m : ℕ) :
    ofRaw (crossingRaw F D m) = ofRaw (crossingRaw F D 1) ^ m := by
  rw [ofRaw_crossingRaw, ofRaw_crossingRaw, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact Wire.ofRaw_setWidth_eq_pow F (diameterWire i 1) m

/-- Multiplying the bit width corresponds to a tensor power. -/
theorem ofRaw_crossingRaw_mul_width (F : Type*) [Field F] (D m j : ℕ) :
    ofRaw (crossingRaw F D (m * j)) = ofRaw (crossingRaw F D m) ^ j := by
  rw [ofRaw_crossingRaw_eq_pow F D (m * j), ofRaw_crossingRaw_eq_pow F D m, pow_mul]

/-- Assigning the zero string everywhere is a nonzero coefficient of a wire. -/
theorem Wire.raw_coeff_ne_zero {I : Type*} [Fintype I] (F : Type*) [Field F] (e : Wire I) :
    (e.raw F).coeff ≠ 0 := by
  intro h
  have hh := congrFun h (e.basisTerm (fun _ => false))
  change (e.raw F).coeff (e.basisTerm (fun _ => false)) = (0 : F) at hh
  rw [Wire.raw_coeff] at hh
  simp [Wire.basisTerm] at hh

/-- The crossing with equal zero strings on every diameter has coefficient one. -/
theorem crossingRaw_coeff_ne_zero (F : Type*) [Field F] (D m : ℕ) :
    (crossingRaw F D m).coeff ≠ 0 := by
  let x : ∀ p : AxisSite D, AxisLeg m p := fun p =>
    match p with
    | none => ()
    | some _ => fun _ => false
  intro h
  have hz := congrFun h x
  change (∏ i : Fin D, equalityEntry F (fun _ : Fin m => false) (fun _ => false)) = 0 at hz
  simp [equalityEntry] at hz

/-- The crossing price at unit width is the sum of all diameter wire prices. -/
theorem logb_crossingRaw_one_eq_sum (F : Type*) [Field F] {D : ℕ}
    (φ : normalizedSpectrum (fun a b : TensorClass.{0} (AxisSite D) F => a ≤ b)) :
    Real.logb 2 (φ.val (ofRaw (crossingRaw F D 1)) : ℝ) =
      ∑ i, Real.logb 2 (φ.val (ofRaw ((diameterWire i 1).raw F)) : ℝ) := by
  change Real.logb 2 ((normalizedSpectrum.toRingHom φ) (ofRaw (crossingRaw F D 1)) : ℝ) = _
  rw [ofRaw_crossingRaw, map_prod, NNReal.coe_prod]
  apply Real.logb_prod
  intro i _
  apply ne_of_gt
  change 0 < (φ.val (ofRaw ((diameterWire i 1).raw F)) : ℝ)
  apply NNReal.coe_pos.mpr
  apply spectral_value_pos φ
  exact fun h => (Wire.raw_coeff_ne_zero F _) ((ofRaw_eq_zero_iff _).mp h)

end Crossing
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0116x0
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchClassPrice
section
/-! # Coordinate evaluation of a spectral price on nonzero tensor classes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open MatrixMultiplication.Foundation
open scoped Classical BigOperators NNReal

section
open SiteTensor

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- Extend a price from the nonzero tensor classes by zero. -/
def classPrice (g : NonzeroProduct.{v} I K →+ ℝ) (x : TensorClass.{v} I K) : ℝ :=
  if h : x = 0 then 0 else g (Additive.ofMul (⟨x, h⟩ : nonzeroClasses I K))

@[simp] theorem classPrice_eq (g : NonzeroProduct.{v} I K →+ ℝ) (x : NonzeroProduct.{v} I K) :
    classPrice g (classOfProduct x) = g x := by
  have h : classOfProduct x ≠ 0 := x.toMul.property
  simp only [classPrice, h, ↓reduceDIte]
  rfl

@[simp] theorem classPrice_zero (x : TensorClass.{v} I K) :
    classPrice 0 x = 0 := by
  simp [classPrice]

theorem classPrice_scaled_log (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → _))
    (c : ℝ) (x : TensorClass.{v} I K) :
    classPrice (c • logPoint φ) x = c * Real.logb 2 (φ.val x : ℝ) := by
  by_cases hx : x = 0
  · simp [classPrice, hx, φ.property.1]
  · simp only [classPrice, hx, ↓reduceDIte]
    rfl

end SiteTensor

namespace SitePriceEval

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]
variable (g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ)
variable (hg : IsSpectralPrice unit_le_nonzeroClass g)

/-- The supported coordinate evaluation for a spectral price on the nonzero
tensor classes, including the zero price of a collapsed placement. -/
def ofSupportedClassPrice : SitePriceEval K B C where
  value T := classPrice g (ofRaw (Raw.withTrivial O (bookRaw T)))
  mono := by
    intro U V X X' Y Y' _ _ _ _ _ _ T T' h
    rcases hg with rfl | ⟨φ, c, hc, rfl⟩
    · simp
    · simp only [classPrice_scaled_log]
      exact (ofSupportedSpectralPoint φ c hc.le).mono h

/-- This coordinate price agrees with the original additive price whenever
the given tensor represents the specified nonzero class. -/
theorem ofSupportedClassPrice_agrees {U : Type} {X : B → Type} {Y : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c))
    (t : NonzeroProduct.{0} (BookSite B C ⊕ O) K)
    (ht : ofRaw (Raw.withTrivial O (bookRaw T)) = classOfProduct t) :
    (ofSupportedClassPrice g hg).value T = g t := by
  simp [ofSupportedClassPrice, ht]

theorem ofSupportedClassPrice_binaryProductAdditive :
    (ofSupportedClassPrice g hg).BinaryProductAdditive := by
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · intro U V X X' Y Y' _ _ _ _ _ _ T S hT hS
    simp [ofSupportedClassPrice]
  · intro U V X X' Y Y' _ _ _ _ _ _ T S hT hS
    simp only [ofSupportedClassPrice, classPrice_scaled_log]
    exact ofSupportedSpectralPoint_binaryProductAdditive φ c hc.le T S hT hS

theorem ofSupportedClassPrice_wordProductAdditive :
    (ofSupportedClassPrice g hg).WordProductAdditive :=
  wordProductAdditive_of_binaryProductAdditive _ (ofSupportedClassPrice_binaryProductAdditive g hg)

/-- The binary diagonal on the support gives the ordinary-sum coefficient for
every spectral price, including a collapsed price. -/
theorem ofSupportedClassPrice_ordinarySumBound :
    (ofSupportedClassPrice g hg).OrdinarySumBound
      (classPrice g (ofRaw (Raw.supportDiagonal (BookSite B C) O K (Fin 2)))) := by
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · intro L U X Y _ _ _ _ _ T
    exact ⟨Classical.arbitrary L, by simp [ofSupportedClassPrice]⟩
  · intro L U X Y _ _ _ _ _ T
    simp only [ofSupportedClassPrice, classPrice_scaled_log]
    exact ofSupportedSpectralPoint_ordinarySumBound φ c hc.le T

/-- The book's common diagonal represents the partial diagonal in the ambient class. -/
theorem ofSupportedClassPrice_diagAll (W : Type) [Fintype W] :
    (ofSupportedClassPrice g hg).value (PermutationStretch.diagAll B C W) =
      classPrice g (ofRaw (Raw.supportDiagonal (BookSite B C) O K W)) :=
  congrArg (classPrice g) (congrArg (withTrivialHom O) (ofRaw_bookRaw_diagAll (W := W)))

/-- The sharp ordinary-sum loss in coordinates is the price of the binary common diagonal. -/
theorem ofSupportedClassPrice_ordinarySumBound_diagAll :
    let p := ofSupportedClassPrice g hg
    p.OrdinarySumBound (p.value (PermutationStretch.diagAll B C (Fin 2))) := by
  dsimp only
  rw [ofSupportedClassPrice_diagAll]
  exact ofSupportedClassPrice_ordinarySumBound g hg

end SitePriceEval
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlacementPullback
section
/-! # Pulling a price back to the indices of a placement

A placement can list the same metric point many times. Factor it through the
finite set of occupied points. On that set the injective placement supplies
a normalized spectral point; grouping along the surjection pulls this point
back to the original tensor semiring.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SpectralPlacementPrices

open SiteTensor

variable {I : Type} [Fintype I] [Nonempty I] {X K : Type*} [MetricSpace X] [Field K]

/-- All tensors placed according to a fixed list are priced by a single
spectral price on the original finite set of indices. The list may have
repetitions, and a constant list yields the zero price. -/
theorem exists_spectralPrice_of_placement (P : SpectralPlacementPrices K X) (σ : I → X) :
    ∃ g : NonzeroProduct.{0} I K →+ ℝ, IsSpectralPrice unit_le_nonzeroClass g ∧
      ∀ T : Raw.{0} I K, P.price T σ = classPrice g (ofRaw T) := by
  classical
  let A := Set.range σ
  let : Fintype A := Fintype.ofFinite A
  let J := Fin (Fintype.card A)
  let e : A ≃ J := Fintype.equivFin A
  let v : J ↪ X := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let q : I → J := e ∘ Set.rangeFactorization σ
  have hq : Function.Surjective q := e.surjective.comp Set.rangeFactorization_surjective
  have hvq : v ∘ q = σ := funext fun i => congrArg Subtype.val (e.symm_apply_apply _)
  let : Nonempty J := ⟨q (Classical.arbitrary I)⟩
  rcases subsingleton_or_nontrivial J with hJ | hJ
  · let i := Classical.arbitrary I
    have hs : σ = fun _ => σ i := by
      rw [← hvq]
      exact funext fun j => congrArg v (Subsingleton.elim (q j) (q i))
    refine ⟨0, Or.inl rfl, fun T => ?_⟩
    exact (congrArg (P.price T) hs).trans <|
      (P.collapsed T (σ i)).trans (classPrice_zero _).symm
  · obtain ⟨φ, hpos, hφ⟩ := P.normalized_group v
    let ψ := groupSpectralPoint q hq φ
    let d := P.price (Raw.diagonal J K (Fin 2)) v
    refine ⟨d • logPoint ψ, Or.inr ⟨ψ, d, hpos, rfl⟩, fun T => ?_⟩
    by_cases hT : T.coeff = 0
    · rw [P.zero_tensor T hT σ, (ofRaw_eq_zero_iff T).mpr hT]
      simp [classPrice]
    rw [← hvq, hφ q T hT, classPrice_scaled_log]
    rfl

end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Prices
section
/-! # Prices for the exterior-algebra relocation argument

Tensor powers and wire dimensions may change at each depth of the exterior
splitting argument. A fixed finite list of sites supplies one common scaling
factor for the ordinary addition loss throughout the argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section
namespace SiteTensor

variable {I J : Type} [Fintype I] [Fintype J] {K : Type*} [Field K]

/-- Group the copies of each leg of a tensor power into one leg. -/
def Raw.powerTensor (T : Raw.{0} I K) (n : ℕ) : Raw.{0} I K :=
  ⟨fun i ↦ Fin n → T.Leg i, fun _ ↦ inferInstance, groupedPower n T.coeff⟩

omit [Fintype I] in
theorem Raw.powerTensor_ne_zero (T : Raw.{0} I K) (hT : T.coeff ≠ 0) (n : ℕ) :
    (T.powerTensor n).coeff ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, T.coeff x ≠ 0 := Function.ne_iff.mp hT
  intro h
  have hz := congrFun h (fun i _ ↦ x i)
  change (∏ _ : Fin n, T.coeff x) = 0 at hz
  exact (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hx) hz

variable [Nonempty I] [Nonempty J]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)

/-- Every placement multiplies its log price by the exponent of the tensor power. -/
theorem rawLogPrice_group_powerTensor (T : Raw.{0} I K) (σ : I → J) (n : ℕ) :
    rawLogPrice φ c ((T.powerTensor n).group σ) = n * rawLogPrice φ c (T.group σ) := by
  let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (groupMulHom (K := K) σ)
  have he (S : Raw.{0} I K) : φ.val (ofRaw (S.group σ)) = v (ofRaw S) := rfl
  simp only [rawLogPrice, he, Raw.powerTensor, ofRaw_groupedPower, map_pow, NNReal.coe_pow,
    Real.logb_pow]
  ring

/-- A nonzero ordinary sum of two arrays is priced within one normalization
factor of a nonzero summand. The two arrays share their format. -/
theorem rawLogPrice_add_select (hc : 0 ≤ c) {A : J → Type} [∀ j, Fintype (A j)]
    (U V : (∀ j, A j) → K) (hne : U + V ≠ 0) :
    (U ≠ 0 ∧ rawLogPrice φ c ⟨A, inferInstance, U + V⟩ ≤
      rawLogPrice φ c ⟨A, inferInstance, U⟩ + c) ∨
    (V ≠ 0 ∧ rawLogPrice φ c ⟨A, inferInstance, U + V⟩ ≤
      rawLogPrice φ c ⟨A, inferInstance, V⟩ + c) := by
  classical
  let T : Fin 2 → (∀ j, A j) → K := ![U,V]
  have hsum : ∑ i, T i = U + V := by simp [T, Fin.sum_univ_two]
  obtain ⟨i, hi, hp⟩ := ordinary_sum_logb_le φ T (hsum ▸ hne) hc
  rw [hsum] at hp
  fin_cases i
  · left
    exact ⟨hi, by simpa [rawLogPrice, coeffValue, ofCoeffs, T,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hp⟩
  · right
    exact ⟨hi, by simpa [rawLogPrice, coeffValue, ofCoeffs, T,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hp⟩

end SiteTensor

namespace SpectralPlacementPrices
open SiteTensor

variable {K X : Type*} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)

/-- For a finite list of sites, either every grouped price vanishes or one
positively scaled normalized spectral point gives all grouped prices, even
when the original list has repetitions. -/
theorem zero_or_common_group_price {J : Type} [Fintype J] [Nonempty J] (p : J → X) :
    (∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (σ : I → J), P.price T (p ∘ σ) = 0) ∨
    ∃ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ),
      0 < c ∧ ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (σ : I → J),
        P.price T (p ∘ σ) = rawLogPrice φ c (T.group σ) := by
  obtain ⟨g, hg, hprice⟩ := P.exists_spectralPrice_of_placement p
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · left
    intro I _ T σ
    simp only [P.group, hprice, classPrice_zero]
  · refine Or.inr ⟨φ, c, hc, ?_⟩
    intro I _ T σ
    rw [P.group, hprice, classPrice_scaled_log]
    rfl

/-- A tensor power at any finite placement, including a collapsed one. -/
theorem price_powerTensor {I : Type} [Fintype I] [Nonempty I] (T : Raw.{0} I K)
    (x : I → X) (n : ℕ) : P.price (T.powerTensor n) x = n * P.price T x := by
  rcases P.zero_or_common_group_price x with h | ⟨φ, c, _, h⟩
  · have hT : P.price T x = 0 := h T id
    rw [hT, mul_zero]
    exact h (T.powerTensor n) id
  · simpa only [Function.comp_id] using (h (T.powerTensor n) id).trans
      ((rawLogPrice_group_powerTensor φ c T id n).trans (congrArg ((n : ℝ) * ·) (h T id).symm))

end SpectralPlacementPrices
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.ShortenPrice
section
/-! # Placement prices used in the two-cut comparison -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace SpectralPlacementPrices

open SiteTensor

variable {I : Type} [Fintype I] [Nonempty I] {E K : Type*} [MetricSpace E] [Field K]
    (P : SpectralPlacementPrices K E)

/-- A single price normalization applies to all formats at a fixed placement.
The constant placement has price zero on all tensors. -/
theorem all_zero_or_normalized_at (p : I → E) :
    (∀ T : Raw.{0} I K, P.price T p = 0) ∨
      ∃ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (c : ℝ),
        0 < c ∧ ∀ T : Raw.{0} I K, P.price T p = rawLogPrice φ c T := by
  obtain ⟨g, hg, hp⟩ := P.exists_spectralPrice_of_placement p
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · exact Or.inl fun T => (hp T).trans (classPrice_zero _)
  · exact Or.inr ⟨φ, c, hc, fun T => (hp T).trans (classPrice_scaled_log φ c _)⟩

theorem placed_mono (p : I → E) {X Y : Raw.{0} I K} (h : X.Restricts Y) :
    P.price X p ≤ P.price Y p := by
  rcases P.all_zero_or_normalized_at p with hz | ⟨φ, c, hc, hp⟩
  · simp [hz]
  · simpa only [hp] using rawLogPrice_mono φ hc.le h

theorem placed_product (p : I → E) {X Y : Raw.{0} I K} (hx : X.coeff ≠ 0) (hy : Y.coeff ≠ 0) :
    P.price (X.mul Y) p = P.price X p + P.price Y p := by
  rcases P.all_zero_or_normalized_at p with hz | ⟨φ, c, _, hp⟩
  · simp [hz]
  · simp only [hp, rawLogPrice_mul φ c X Y hx hy]

/-- A fixed placement costs at most one constant extra for a sum of two tensors,
independently of all leg dimensions. -/
theorem exists_binary_sum_overhead (p : I → E) : ∃ C : ℝ,
    ∀ {A : I → Type} [∀ i, Fintype (A i)] (T U : (∀ i, A i) → K), T + U ≠ 0 →
      P.price ⟨A, inferInstance, T + U⟩ p ≤
        max (P.price ⟨A, inferInstance, T⟩ p) (P.price ⟨A, inferInstance, U⟩ p) + C := by
  rcases P.all_zero_or_normalized_at p with hz | ⟨φ, c, hc, hp⟩
  · exact ⟨0, fun _ _ _ => by simp [hz]⟩
  refine ⟨c, ?_⟩
  intro A _ T U h
  let H : Fin 2 → (∀ i, A i) → K := ![T,U]
  have hs : ∑ i, H i = T + U := by simp [Fin.sum_univ_two, H]
  obtain ⟨j, _, hj⟩ := ordinary_sum_logb_le φ H (hs ▸ h) hc.le
  rw [hs] at hj
  simp only [hp]
  fin_cases j <;> simp [H] at hj
  · exact hj.trans (add_le_add_left (le_max_left _ _) _)
  · exact hj.trans (add_le_add_left (le_max_right _ _) _)

/-- A two-terminal identity wire of dimension q. -/
theorem placed_diagonal_pair (p : Fin 2 → E) (q : ℕ) :
    P.price (Raw.diagonal (Fin 2) K (Fin q)) p = dist (p 0) (p 1) * Real.logb 2 q := by
  rw [← P.wire p]
  rcases P.all_zero_or_normalized_at p with hz | ⟨φ, c, _, hp⟩
  · simp [hz]
  simp only [hp, rawLogPrice, ofRaw_diagonal_fin_eq_natCast, Nat.cast_ofNat]
  have he (n : ℕ) : φ.val (n : TensorClass.{0} (Fin 2) K) = n :=
    map_natCast (normalizedSpectrum.toRingHom φ) n
  rw [he q, show (2 : TensorClass.{0} (Fin 2) K) = ((2 : ℕ) : TensorClass.{0} (Fin 2) K) from rfl,
      he 2]
  norm_num [Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ShiftedCrossing.ShortenTensor
section
/-! # The four-terminal tensor and its two opposite cuts -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace ShiftedCrossing

open SiteTensor

local instance (priority := 4000) {α : Type*} : DecidableEq α := Classical.decEq α

abbrev Site := Fin 2 ⊕ Fin 2

/-- Each wire carries its own dimension at both ends. -/
def Leg (dX dY : ℕ) : Site → Type := Sum.elim (fun _ ↦ Fin dX) (fun _ ↦ Fin dY)

instance (dX dY : ℕ) : ∀ i, Fintype (Leg dX dY i)
  | .inl _ => inferInstanceAs (Fintype (Fin dX))
  | .inr _ => inferInstanceAs (Fintype (Fin dY))

variable {K : Type*} [Field K] {dX dY r : ℕ}

def target (K : Type*) [Field K] (dX dY : ℕ) : Raw Site K :=
  ⟨Leg dX dY, inferInstance, fun a =>
    if a (.inl 0) = a (.inl 1) ∧ a (.inr 0) = a (.inr 1) then 1 else 0⟩

/-- On the minus cut the second pair of terminals is exchanged. -/
def partner : Bool → Fin 2 → Fin 2
  | false => id
  | true => Fin.rev

@[simp] theorem partner_partner (b : Bool) (i : Fin 2) : partner b (partner b i) = i := by
  cases b <;> simp [partner]

def cut (b : Bool) : Site → Fin 2 := Sum.elim id (partner b)

def term (b : Bool) (W : Fin 2 → Fin dX → Fin dY → Fin r → K) : Raw Site K :=
  ⟨Leg dX dY, inferInstance, fun a =>
    ∑ k, ∏ j, W j (a (.inl j)) (a (.inr (partner b j))) k⟩

/-- At the two centers, the matrices of the stated factorization are precisely the
two local maps from the diagonal on the shared index. -/
theorem term_group_restricts (b : Bool) (W : Fin 2 → Fin dX → Fin dY → Fin r → K) :
    ((term b W).group (cut b)).Restricts (Raw.diagonal (Fin 2) K (Fin r)) := by
  let M (j : Fin 2) (z : ((term b W).group (cut b)).Leg j) (k : Fin r) :=
    W j (z ⟨.inl j, rfl⟩) (z ⟨.inr (partner b j), partner_partner b j⟩) k
  refine ⟨M, fun x => ?_⟩
  change _ = ∑ a : Fin 2 → Fin r, (∑ k, if a = fun _ => k then (1 : K) else 0) *
    ∏ j, M j (x j) (a j)
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  dsimp only [Raw.group, term]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.prod_congr rfl
  intro j _
  dsimp only [M]
  cases b <;> fin_cases j <;> rfl

/-- Ordinary sum decomposition into two factorizations on their respective cuts. -/
structure Factorization (K : Type*) [Field K] (dX dY rp rm : ℕ) where
  plus : Fin 2 → Fin dX → Fin dY → Fin rp → K
  minus : Fin 2 → Fin dX → Fin dY → Fin rm → K
  identity : ∀ x : ∀ i, Leg dX dY i, (target K dX dY).coeff x =
    (term false plus).coeff x + (term true minus).coeff x

theorem target_ne_zero (hx : 0 < dX) (hy : 0 < dY) : (target K dX dY).coeff ≠ 0 := by
  let a : ∀ j, Leg dX dY j
    | .inl _ => ⟨0,hx⟩
    | .inr _ => ⟨0,hy⟩
  intro h
  have hh := congrFun h a
  change (if _ then (1 : K) else 0) = 0 at hh
  rw [ite_eq_left ⟨rfl, rfl⟩] at hh
  exact one_ne_zero hh

/-- The integral matrix identity yields exactly the two fixed-format tensors over each field. -/
def Factorization.ofInt {rp rm : ℕ}
    (Lp Rp : Fin dX → Fin dY → Fin rp → ℤ) (Lm Rm : Fin dX → Fin dY → Fin rm → ℤ)
    (h : ∀ i j a b, (if i = j ∧ a = b then (1 : ℤ) else 0) =
      (∑ k, Lp i a k * Rp j b k) + ∑ k, Lm i b k * Rm j a k) :
    Factorization K dX dY rp rm where
  plus j i a k := (![Lp,Rp] j i a k : ℤ)
  minus j i a k := (![Lm,Rm] j i a k : ℤ)
  identity := by
    intro x
    let i : Fin dX := x (.inl 0)
    let j : Fin dX := x (.inl 1)
    let a : Fin dY := x (.inr 0)
    let b : Fin dY := x (.inr 1)
    have p := h i j a b
    change (if i = j ∧ a = b then (1 : K) else 0) =
      (∑ k, ∏ s, ((![Lp,Rp] s (x (.inl s)) (x (.inr (partner false s))) k : ℤ) : K)) +
        ∑ k, ∏ s, ((![Lm,Rm] s (x (.inl s)) (x (.inr (partner true s))) k : ℤ) : K)
    simp only [Fin.prod_univ_two]
    change (if i = j ∧ a = b then (1 : K) else 0) =
      (∑ k, (Lp i a k : K) * (Rp j b k : K)) + ∑ k, (Lm i b k : K) * (Rm j a k : K)
    split_ifs at p ⊢ with he
    · simpa using congrArg (Int.castRingHom K) p
    · simpa using congrArg (Int.castRingHom K) p

end ShiftedCrossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ShiftedCrossing.ShortenWires
section
/-! # The price of the two original opposite wires -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace ShiftedCrossing

open SiteTensor

variable {K E : Type*} [Field K] [MetricSpace E]

private abbrev wireX (K : Type*) [Field K] (q : ℕ) : Raw Site K :=
  (Raw.diagonal (Fin 2) K (Fin q)).group Sum.inl

private abbrev wireY (K : Type*) [Field K] (q : ℕ) : Raw Site K :=
  (Raw.diagonal (Fin 2) K (Fin q)).group Sum.inr

private def pairLegEquiv (dX dY : ℕ) : ∀ i : Site,
    Leg dX dY i ≃ ((wireX K dX).mul (wireY K dY)).Leg i
  | .inl j =>
    { toFun := fun x => (fun _ => x, fun h => nomatch h.property)
      invFun := fun w => w.1 ⟨j,rfl⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨a,b⟩
        apply Prod.ext
        · funext ⟨i,hi⟩
          cases Sum.inl.inj hi
          rfl
        · funext h
          exact nomatch h.property }
  | .inr j =>
    { toFun := fun x => ((fun h => nomatch h.property), fun _ => x)
      invFun := fun w => w.2 ⟨j,rfl⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨a,b⟩
        apply Prod.ext
        · funext h
          exact nomatch h.property
        · funext ⟨i,hi⟩
          cases Sum.inr.inj hi
          rfl }

private theorem wire_coeff {q : ℕ} (v : Fin 2 → Fin q) :
    (Raw.diagonal (Fin 2) K (Fin q)).coeff v = if v 0 = v 1 then 1 else 0 := by
  have h (a : Fin q) : v = (fun _ => a) ↔ v 0 = a ∧ v 1 = a := by
    constructor
    · rintro rfl; simp
    · intro he
      funext i
      fin_cases i <;> simp [he]
  simp only [Raw.diagonal, h, ite_and]
  simp [eq_comm]

private theorem target_product (dX dY : ℕ) : (target K dX dY).Equivalent
    ((wireX K dX).mul (wireY K dY)) := by
  apply Raw.reindex_equivalent (pairLegEquiv dX dY)
  intro a
  change (if a (.inl 0) = a (.inl 1) ∧ a (.inr 0) = a (.inr 1) then (1 : K) else 0) =
    (Raw.diagonal (Fin 2) K (Fin dX)).coeff (fun j => a (.inl j)) *
    (Raw.diagonal (Fin 2) K (Fin dY)).coeff (fun j => a (.inr j))
  erw [wire_coeff (K := K) (fun j => a (.inl j)), wire_coeff (K := K) (fun j => a (.inr j))]
  have h (v : Fin 2 → Fin dX) (w : Fin 2 → Fin dY) :
      (if v 0 = v 1 ∧ w 0 = w 1 then (1 : K) else 0) =
      (if v 0 = v 1 then 1 else 0) * (if w 0 = w 1 then 1 else 0) := by
    split_ifs <;> simp_all
  convert! h (fun j => a (.inl j)) (fun j => a (.inr j))

private theorem wire_ne_zero {q : ℕ} (hq : 0 < q) :
    (Raw.diagonal (Fin 2) K (Fin q)).coeff ≠ 0 := by
  intro h
  have hh := congrFun h (fun _ => (⟨0,hq⟩ : Fin q))
  rw [wire_coeff, ite_eq_left rfl] at hh
  exact one_ne_zero hh

theorem target_price (P : SpectralPlacementPrices K E) (p : Site → E)
    {dX dY : ℕ} (hX : 0 < dX) (hY : 0 < dY) :
    P.price (target K dX dY) p =
      dist (p (.inl 0)) (p (.inl 1)) * Real.logb 2 dX +
      dist (p (.inr 0)) (p (.inr 1)) * Real.logb 2 dY := by
  have eqv := target_product (K := K) dX dY
  rw [le_antisymm (P.placed_mono p eqv.1) (P.placed_mono p eqv.2), P.placed_product p
    ((Raw.group_ne_zero_iff _ _).mpr (wire_ne_zero hX))
    ((Raw.group_ne_zero_iff _ _).mpr (wire_ne_zero hY))]
  rw [← P.group, ← P.group, P.placed_diagonal_pair, P.placed_diagonal_pair]
  rfl

end ShiftedCrossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ShiftedCrossing.ShortenLimits
section
/-! # Passing to normalized rates in the shifted crossing

The two cuts can use different channels. Only upper bounds on their normalized
logarithms are needed. The additive price of the ordinary sum disappears after
division by the size parameter.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace ShiftedCrossing

open Filter Real
open scoped Topology

/-- The two wire dimensions converge at their prescribed logarithmic rates, while
the channel dimensions obey the shifted square-root bounds. -/
def AsymptoticFactorizations (K : Type*) [Field K] : Prop :=
  ∀ t u δ : ℝ, 0 < t → 0 < u → -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 →
    ∃ (dx dy rp rm : ℕ → ℕ) (bp bm : ℕ → ℝ),
      (∀ᶠ n in atTop, 0 < dx n ∧ 0 < dy n ∧ Nonempty (Factorization K (dx n) (dy n) (rp n) (rm n))) ∧
      Tendsto (fun n => logb 2 (dx n) / n) atTop (𝓝 t) ∧
      Tendsto (fun n => logb 2 (dy n) / n) atTop (𝓝 u) ∧
      (∀ᶠ n in atTop, logb 2 (rp n) / n ≤ bp n ∧ logb 2 (rm n) / n ≤ bm n) ∧
      Tendsto bp atTop (𝓝 (√(t ^ 2 + u ^ 2 + δ))) ∧
      Tendsto bm atTop (𝓝 (√(t ^ 2 + u ^ 2 - δ)))

/-- Normalizing a bound by the larger of the two finite cut costs preserves
the maximum in the limit, even if the winning cut changes with `n`. -/
theorem cost_limit {X Y Rp Rm Bp Bm : ℕ → ℝ}
    {t u bp bm xp yp dp xm ym dm C : ℝ} (hdp : 0 ≤ dp) (hdm : 0 ≤ dm)
    (hx : Tendsto (fun n => X n / n) atTop (𝓝 t)) (hy : Tendsto (fun n => Y n / n) atTop (𝓝 u))
    (hbp : Tendsto Bp atTop (𝓝 bp)) (hbm : Tendsto Bm atTop (𝓝 bm))
    (hr : ∀ᶠ n in atTop, Rp n / n ≤ Bp n ∧ Rm n / n ≤ Bm n)
    (hc : ∀ᶠ n in atTop, 2 * (X n + Y n) ≤
      max (2 * (X n * xp + Y n * yp + dp * Rp n))
        (2 * (X n * xm + Y n * ym + dm * Rm n)) + C) :
    t + u ≤ max (t * xp + u * yp + dp * bp) (t * xm + u * ym + dm * bm) := by
  have hp := ((hx.mul_const xp).add (hy.mul_const yp)).add (hbp.const_mul dp)
  have hm := ((hx.mul_const xm).add (hy.mul_const ym)).add (hbm.const_mul dm)
  have ho : Tendsto (fun n : ℕ => (C / 2) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply le_of_tendsto_of_tendsto (hx.add hy)
    (by simpa only [add_zero] using (hp.max hm).add ho)
  filter_upwards [hr, hc, eventually_gt_atTop 0] with n hrn hcn hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  change X n / n + Y n / n ≤
    max (X n / n * xp + Y n / n * yp + dp * Bp n)
      (X n / n * xm + Y n / n * ym + dm * Bm n) + (C / 2) / n
  let k : ℝ := (2 * (n : ℝ))⁻¹
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have h := mul_le_mul_of_nonneg_right hcn hk
  rw [add_mul, max_mul_of_nonneg _ _ hk] at h
  calc
    _ = 2 * (X n + Y n) * k := by dsimp [k]; field_simp
    _ ≤ _ := h
    _ = max (X n / n * xp + Y n / n * yp + dp * (Rp n / n))
         (X n / n * xm + Y n / n * ym + dm * (Rm n / n)) + (C / 2) / n := by
       dsimp [k]
       congr 1
       · congr 1 <;> field_simp
       · ring
    _ ≤ _ := by
       gcongr
       · exact hrn.1
       · exact hrn.2

end ShiftedCrossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.FermionTensor
section
/-! # The two integral fermionic channels over every coefficient field -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace Fermion

open scoped BigOperators Classical

/-- Reindex the ordered states and both channels by finite ordinals, then
reduce the integral identity over the chosen field. -/
def Factors.toFactorization {I A P M : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Fintype P] [Fintype M]
    (F : Factors I A P M) (hF : ∀ i j α β, F.entry i j α β = if i=j ∧ α=β then 1 else 0)
    (K : Type*) [Field K] : ShiftedCrossing.Factorization K
      (Fintype.card I) (Fintype.card A) (Fintype.card P) (Fintype.card M) := by
  let c (T : Type) [Fintype T] := (Fintype.equivFin T).symm
  apply ShiftedCrossing.Factorization.ofInt
    (fun i α k ↦ F.plusLeft (c I i) (c A α) (c P k))
    (fun j β k ↦ F.plusRight (c I j) (c A β) (c P k))
    (fun i β k ↦ F.minusLeft (c I i) (c A β) (c M k))
    (fun j α k ↦ F.minusRight (c I j) (c A α) (c M k))
  intro i j α β
  have h := hF (c I i) (c I j) (c A α) (c A β)
  simp only [Equiv.apply_eq_iff_eq, Factors.entry] at h
  by_cases he : i = j ∧ α = β <;> simp only [he, ↓reduceIte] at h ⊢ <;> rw [← h] <;> congr 1
  all_goals
    apply Fintype.sum_equiv (Fintype.equivFin _) _ _
    simp [c]

/-- Integer channel sizes for input doubled energies `H,E` and integer shift `s`. -/
theorem finite_factorization {C : State → State → ℤ} {Y : ModeMatrix}
    (h : CoefficientIdentity C Y) (hzero : ∀ i j : State, i.card ≠ j.card → C i j = 0)
    (H E : ℕ) (s : ℤ) (B : Matrix (Label H) (Label H) ℤ)
    (hB : B * (Matrix.of fun i j : Label H ↦ C i.val j.val) = 1) (K : Type*) [Field K] :
    Nonempty (ShiftedCrossing.Factorization K ((states H).card-1) (states E).card
      ((H+1)^3 * (states (E+H+2*s)).card) ((H+1)^3 * (states (E+H-2*s)).card)) := by
  obtain ⟨F, hF⟩ := exists_integral_factors h hzero H E s B hB
  simpa only [Finset.card_erase_of_mem (empty_mem_states_nat H), card_channel, PlusStates, MinusStates, Fintype.card_coe] using
    (⟨F.toFactorization hF K⟩ : Nonempty _)

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0118x0
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.IncrementFieldTransfer
section
/-! # The common-label comparison over arbitrary ground fields

The source and target have coefficients obtained by counting compatible labels.
Base change commutes with this presentation, so the degeneration over the
algebraic closure concerns the scalar extensions of the original two tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical

theorem Crossing.map_basisTensor {K E I J : Type*} [CommSemiring K] [CommSemiring E]
    [Fintype I] [Fintype J] {A : I → Type*} (f : K →+* E) (a : J → ∀ i, A i) (x : ∀ i, A i) :
    f (basisTensor (F := K) a x) = basisTensor (F := E) a x := by
  simp [basisTensor]

/-- Over the algebraic closure the base-changed target is in the fixed-format
closure of restrictions of the base-changed source. -/
theorem commonLabel_geometricRestriction (K : Type*) [Field K] (q k m : ℕ) :
    (fun b ↦ algebraMap K (AlgebraicClosure K)
      (Crossing.basisTensor (F := K) (incrementTargetBasis q k m) b)) ∈
      affineZariskiClosure {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K (AlgebraicClosure K)
        (Crossing.basisTensor (F := K)
          (incrementSourceBasis q k m (2 * (k + 1) * (q - 1) + 1)) a))} := by
  simpa only [Crossing.map_basisTensor] using commonLabel_borderRestriction (AlgebraicClosure K) q k m

/-- Comparison at every spectral point of the original field, including all finite fields. -/
theorem commonLabel_value_le (K : Type*) [Field K] (q k m : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} (IncrementSite k m) K → _ → Prop)) :
    SiteTensor.coeffValue φ (Crossing.basisTensor (F := K) (incrementTargetBasis q k m)) ≤
      SiteTensor.coeffValue φ (Crossing.basisTensor (F := K)
        (incrementSourceBasis q k m (2 * (k+1) * (q-1) + 1))) :=
  SiteTensor.coeffValue_le_of_geometric_restriction (E := AlgebraicClosure K) φ _ _
    (commonLabel_geometricRestriction K q k m)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IntersectingSubmodularity
section
/-! # Intersecting submodularity at a spectral placement

The four partial diagonals are evaluated by a single point of the tensor
spectrum on the same placement. We apply the finite common-label degeneration
at that point, eliminate its linear label overhead and telescope.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

section

open SiteTensor

variable {K X : Type*} [Field K] [PseudoMetricSpace X]

/-- In every characteristic, the diagonal prices in a spectral space are
intersecting submodular (Lemma `lem:submod`). -/
theorem SpectralPlacementPrices.intersectingSubmodular
    (P : SpectralPlacementPrices K X) [DecidableEq X] :
    IntersectingSubmodular P.diagonal := by
  classical
  apply intersectingSubmodular_iff_diminishingIncrements.mpr
  intro I A z hI hIA hz
  let k := I.card - 1
  let m := (A \ I).card
  obtain ⟨e, hj, ho, ha, hu⟩ := exists_incrementSite_embedding hI hIA hz
  have hcard := Finset.card_pos.mpr hI
  have hk : k + 1 = I.card := by dsimp [k]; omega
  have hjne : (incrementJointMask k m).Nonempty := ⟨.inl 0, by simp [incrementJointMask]⟩
  have hone : (incrementOldMask k m).Nonempty := ⟨.inl 0, by simp [incrementOldMask]⟩
  have hane : (incrementAuxMask k m).Nonempty := Finset.insert_nonempty _ _
  have hune : (Finset.univ : Finset (IncrementSite k m)).Nonempty := Finset.univ_nonempty
  obtain ⟨φ, c, hc, hd⟩ := P.exists_point_diagonal_map e
  apply priceIncrement_of_finite_diagonal hcard (P.diagonal_nonneg _)
  intro q hq
  let L := 2 * (k+1) * (q-1) + 1
  have hqpos : 0 < q := by omega
  have hL : 0 < L := Nat.zero_lt_succ _
  let D (S : Finset (IncrementSite k m)) (n : ℕ) :=
    (φ.val (ofRaw (Raw.maskDiagonal K S (Fin n))) : ℝ)
  have hD (S : Finset (IncrementSite k m)) (hs : S.Nonempty) (n : ℕ) (hn : 0 < n) :
      0 < D S n := by
    let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    have h := φ.property.2.2.2.2 _ _
      (show (1 : TensorClass.{0} (IncrementSite k m) K) ≤ ofRaw (Raw.maskDiagonal K S (Fin n)) from
        Raw.one_restricts_of_nonzero _ (Raw.maskDiagonal_ne_zero S hs (Fin n)))
    rw [φ.property.2.1] at h
    exact_mod_cast zero_lt_one.trans_le h
  have comp := commonLabel_value_le K q k m φ
  unfold coeffValue at comp
  rw [ofCoeffs_incrementTargetBasis, ofCoeffs_incrementSourceBasis,
    φ.property.2.2.2.1, φ.property.2.2.2.1] at comp
  have hr : D Finset.univ q * D (incrementJointMask k m) q ≤
      D (incrementOldMask k m) q * D (incrementAuxMask k m) L := by exact_mod_cast comp
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (mul_pos (hD _ hune q hqpos) (hD _ hjne q hqpos)) hr
  rw [Real.logb_mul (hD _ hune _ hqpos).ne' (hD _ hjne _ hqpos).ne',
    Real.logb_mul (hD _ hone _ hqpos).ne' (hD _ hane _ hL).ne'] at hlog
  have hp (S : Finset (IncrementSite k m)) (hs : S.Nonempty) (n : ℕ) (hn : 0 < n) :
      c * Real.logb 2 (D S n) = P.diagonal (S.map e) * Real.logb 2 n := by
    dsimp only [D]
    rw [maskDiagonal_log_price φ S hs hn, hd S hs, mul_assoc]
  have res := mul_le_mul_of_nonneg_left hlog hc
  rw [mul_add, mul_add, hp _ hune _ hqpos, hp _ hjne _ hqpos, hp _ hone _ hqpos,
    hp _ hane _ hL, hu, hj, ho, ha, ← add_mul] at res
  simpa only [L, hk] using res

/-- Equation `eq:width-increment` for the cost of adjoining one new site. -/
theorem SpectralPlacementPrices.diminishingIncrements
    (P : SpectralPlacementPrices K X) [DecidableEq X] : DiminishingIncrements P.diagonal :=
  intersectingSubmodular_iff_diminishingIncrements.mp P.intersectingSubmodular

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CopyLabelOneShot
section
/-! # Spectral estimate for a single shared-label degeneration -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section
open scoped Classical NNReal

variable {I : Type} [Fintype I] [Nonempty I] {K : Type*} [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (c : ℝ)

omit [Fintype I] [Nonempty I] in
private theorem Raw.grouped_label_ne_zero {D H : Type} [Fintype D] [Fintype H]
    [Nonempty H] [Nonempty D] (σ : H → I) : ((Raw.diagonal H K D).group σ).coeff ≠ 0 := by
  apply ((Raw.diagonal H K D).group_ne_zero_iff σ).mpr
  let d := Classical.arbitrary D
  intro hh
  have hd := congrFun hh (fun _ => d)
  change (Raw.diagonal H K D).coeff (fun _ => d) = (0 : K) at hd
  have he (a : D) : (fun _ : H => d) = (fun _ => a) ↔ d = a :=
    ⟨fun h => congrFun h (Classical.arbitrary H), by rintro rfl; rfl⟩
  simp [Raw.diagonal, he] at hd

/-- Zariski closure of local restrictions is monotone for the log price. -/
theorem rawLogPrice_le_of_restrictionClosure (hc : 0 ≤ c) {X Y : Raw.{0} I K}
    (h : X.coeff ∈ affineZariskiClosure {S | Crossing.IsRestriction S Y.coeff}) :
    rawLogPrice φ c X ≤ rawLogPrice φ c Y := by
  by_cases hX : X.coeff = 0
  · rw [rawLogPrice_zero φ c X hX]
    exact rawLogPrice_nonneg φ hc Y
  apply logPrice_le_of_mem_closure φ h hX hc
  intro U hU _
  exact rawLogPrice_mono φ hc (X := ⟨X.Leg, X.finiteLeg, U⟩) (Y := Y) hU

/-- A diagonal of width `4(q-1)+1` pays for the copy and returns an
independent wire of width `q`. -/
theorem rawLogPrice_copy_one_shot [Infinite K] (hc : 0 ≤ c) (T : Raw.{0} I K)
    (σ : Fin 3 → I) {q : ℕ} (hq : 0 < q)
    (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q)
    (hmatch : ∀ x, T.coeff x ≠ 0 → hA (x (σ 0)) = hB (x (σ 1))) (hT : T.coeff ≠ 0) :
    rawLogPrice φ c (T.appendLabel (σ 2) (Fin q) (fun x => hA (x (σ 0)))) +
      rawWireDistance φ c (σ 0) (σ 1) * Real.logb 2 q ≤ rawLogPrice φ c T +
      rawLogPrice φ c ((Raw.diagonal (Fin 3) K (Fin 2)).group σ) *
        Real.logb 2 (4 * (q - 1) + 1 : ℕ) := by
  let : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  let L := 4 * (q - 1) + 1
  let w := ![σ 0, σ 1]
  let : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp (Nat.succ_pos _)
  have h := rawLogPrice_le_of_restrictionClosure φ c hc (T.copyOutput_mem_closure σ hA hB hmatch)
  have e := ofRaw_eq_iff.mpr (T.copyOutput_equivalent σ hA)
  have ep := congrArg (fun x : TensorClass I K => c * Real.logb 2 (φ.val x : ℝ)) e
  change rawLogPrice φ c (T.copyOutput σ hA) = rawLogPrice φ c _ at ep
  rw [ep, rawLogPrice_mul φ c _ _ ((T.appendLabel_nonzero_iff ..).mpr hT)
    (Raw.grouped_label_ne_zero w), rawLogPrice_mul φ c T _ hT (Raw.grouped_label_ne_zero σ),
    rawLogPrice_group_diagonal φ w c (α := Fin q),
    rawLogPrice_group_diagonal φ σ c (α := Fin L), Fintype.card_fin, Fintype.card_fin] at h
  exact h

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchOrdinary
section
/-! # The ordinary-sum estimate for a diagonal times two private tensors

This combines the independent-diagonal restriction with the ordinary-sum expansion
and the two bounds on the same tagged word. Balanced-word covers yield the base-two
loss `((λ + 1)D + E) log₂ L` after division by the tensor-power length.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

section
open PermutationStretch PermutationControl

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

/-- Agreement on all nonzero tensors private to the common site and `B`. -/
def SitePriceEval.AgreesB (p q : SitePriceEval K B C) : Prop :=
  ∀ {U : Type} {X : B → Type} [Fintype U] [∀ b, Fintype (X b)] (T : U → (∀ b, X b) → K),
    T ≠ 0 → p.value (placeB C T) = q.value (placeB C T)

/-- Agreement on all nonzero tensors private to the common site and `C`. -/
def SitePriceEval.AgreesC (p q : SitePriceEval K B C) : Prop :=
  ∀ {U : Type} {Y : C → Type} [Fintype U] [∀ c, Fintype (Y c)] (T : U → (∀ c, Y c) → K),
    T ≠ 0 → p.value (placeC B T) = q.value (placeC B T)

private theorem private_slice_le (a b c : SitePriceEval K B C) (ha : a.BinaryProductAdditive)
    (hb : b.MonoGroupedC) (hc : c.MonoGroupedB) (hagB : b.AgreesB a) (hagC : c.AgreesC a)
    {U : Type} {X : B → Type} {Y : C → Type} [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (h : T ≠ 0) : a.value T ≤ b.value T + c.value T := by
  apply collapsed_slice_price_le a b c ha hb hc T h
  · apply (hagB (fun (p : U × (∀ c, Y c)) x => T p.1 x p.2) ?_).symm
    exact fun hz => h (funext fun u => funext fun x => funext fun y => congrFun (congrFun hz (u,y)) x)
  · apply (hagC (fun (p : U × (∀ b, X b)) y => T p.1 p.2 y) ?_).symm
    exact fun hz => h (funext fun u => funext fun x => funext fun y => congrFun (congrFun hz (u,x)) y)

/-- The permutation-stretch estimate expressed in terms of the product, sum,
collapse, private agreement, and diagonal evaluations of actual site prices. -/
theorem permutationStretch_ordinary_sum {R L : ℕ} (hR : 0 < R) (hL : 0 < L)
    {lam D E : ℝ} (hlam : 0 ≤ lam) (hE : 0 ≤ E)
    (a b c : SitePriceEval K B C) (ha : a.BinaryProductAdditive)
    (hwordA : a.WordProductAdditive) (hwordB : b.WordProductAdditive) (hwordC : c.WordProductAdditive)
    (hsumA : a.OrdinarySumBound D) (hsumC : c.OrdinarySumBound E)
    (hb : b.MonoGroupedC) (hc : c.MonoGroupedB) (hagB : b.AgreesB a) (hagC : c.AgreesC a)
    (hdiagB : ∀ (W : Type) [Fintype W] [Nonempty W],
      a.value (diagB (K := K) B C W) = D * Real.logb 2 (Fintype.card W))
    (hdiagC : ∀ (W : Type) [Fintype W] [Nonempty W],
      a.value (diagC (K := K) B C W) = E * Real.logb 2 (Fintype.card W))
    (hdiag : a.value (diagAll (K := K) B C (Fin R)) = D * Real.logb 2 R)
    {U V : Type} {X : B → Type} {Y : C → Type} [Fintype U] [Fintype V]
    [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (P : U → (∀ b, X b) → K) (Q : V → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (T : Fin L → Tensor K (Fin R × U × V) (∀ b, Fin R × X b) (∀ c, Fin R × Y c))
    (hT : ∀ l, T l ≠ 0)
    (hsum : sharedTarget (R := Fin R) P Q = ∑ l, T l)
    (hinc : let S := sharedTarget (R := Fin R) P Q
      b.value S + c.value S = a.value S + E * Real.logb 2 R) :
    let S := sharedTarget (R := Fin R) P Q
    ∃ l, lam * a.value S + (b.value S + c.value S) ≤
      lam * a.value (T l) + (b.value (T l) + c.value (T l)) + ((lam + 1) * D + E) * Real.logb 2 L := by
  let : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  let : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  apply permutationStretch_sum_bound_of_covers hR hL hlam (fun l => a.value (T l))
    (fun l => b.value (T l) + c.value (T l)) hinc
  intro k _ tags htags
  let W := BalancedWords R k
  have hw : 0 < Fintype.card W := Nat.pos_of_mul_pos_right
    ((card_balancedWords_mul_factorial R k) ▸ Nat.factorial_pos _)
  let nw : Nonempty W := Fintype.card_pos_iff.mp hw
  let word : W ↪ (Fin (R * k) → Fin R) := ⟨Subtype.val, Subtype.val_injective⟩
  let perm : tags → Equiv.Perm (Fin (R * k)) := Subtype.val
  have cover (i j : W) : ∃ t : tags, word j ∘ perm t = word i := by
    obtain ⟨t, ht, he⟩ := htags i j
    exact ⟨⟨t, ht⟩, he⟩
  let : Nonempty tags := (cover nw.some nw.some).elim (fun t _ => ⟨t⟩)
  have he w u v x y := congrFun (congrFun (congrFun hsum (w, u, v)) x) y
  obtain ⟨s, z, hlow, hua, hubc⟩ := exists_stretch_word a b c hsumA
    (a.diagonalControlBound_of_product ha hE hdiagC) hb hc hsumC word perm cover P Q T
    (fun w u v x y => by simpa [sharedTarget, Finset.sum_apply] using he w u v x y)
    (fun s => private_slice_le a b c ha hb hc hagB hagC _
      (tagged_permutations_ne_zero perm _ (wordProduct_ne_zero T hT s)))
  have hlowval := value_independent_eq_sharedTarget_sub (R := Fin R) (M := Fin (R * k)) (W := W)
    a ha hwordA P Q hP hQ (by simpa using hdiag) (hdiagB W) (hdiagC W)
  rw [hlowval] at hlow
  refine ⟨s, z, ?_, ?_, ?_⟩
  · simpa only [W, Fintype.card_fin, Nat.cast_mul] using hlow
  · simpa only [hwordA T hT, Fintype.card_coe] using hua
  · simpa only [hwordB T hT, hwordC T hT, Finset.sum_add_distrib, Fintype.card_fin,
      Nat.cast_mul] using hubc

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchEstimate
section
/-! # Permutation stretch at two collapsed placements

All diagonal values here are evaluations on binary diagonals. Their powers, the
zero cost of a fully collapsed private tensor, and the target increment are
consequences of product additivity and the grouped-site local maps.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators Classical
open MatrixMultiplication.Foundation

section
open PermutationStretch

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

/-- Lemma `stretch` for finite site coefficients. Its price operations are
restriction monotonicity, nonzero product additivity, and the ordinary-sum
estimate at the two binary diagonal prices. -/
theorem permutationStretch_of_collapses {R L : ℕ} (hR : 0 < R) (hL : 0 < L)
    {lam : ℝ} (hlam : 0 ≤ lam) (a b c : SitePriceEval K B C)
    (ha : a.BinaryProductAdditive) (hb : b.BinaryProductAdditive) (hc : c.BinaryProductAdditive)
    (haSum : a.OrdinarySumBound (a.value (diagAll (K := K) B C (Fin 2))))
    (hcSum : c.OrdinarySumBound (c.value (diagAll (K := K) B C (Fin 2))))
    (hbc : b.MonoGroupedC) (hcb : c.MonoGroupedB) (hagB : b.AgreesB a) (hagC : c.AgreesC a)
    (hD : a.value (diagAll (K := K) B C (Fin 2)) = a.value (diagB (K := K) B C (Fin 2)))
    {U V : Type} {X : B → Type} {Y : C → Type} [Fintype U] [Fintype V]
    [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (P : U → (∀ b, X b) → K) (Q : V → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (T : Fin L → Tensor K (Fin R × U × V) (∀ b, Fin R × X b) (∀ c, Fin R × Y c))
    (hT : ∀ l, T l ≠ 0) (hsum : sharedTarget (R := Fin R) P Q = ∑ l, T l) :
    let S := sharedTarget (R := Fin R) P Q
    let D := a.value (diagAll (K := K) B C (Fin 2))
    let E := a.value (diagC (K := K) B C (Fin 2))
    ∃ l, lam * a.value S + (b.value S + c.value S) ≤
      lam * a.value (T l) + (b.value (T l) + c.value (T l)) + ((lam + 1) * D + E) * Real.logb 2 L := by
  let : Nonempty (Fin R) := ⟨⟨0,hR⟩⟩
  have diagNZ {I W : Type} [Nonempty W] : diagonalCoeff (K := K) (B := I) (W := W) ≠ 0 := by
    intro hz
    let w := Classical.arbitrary W
    simpa [diagonalCoeff] using congrFun (congrFun hz w) (fun _ => w)
  have bdiag (W : Type) [Fintype W] [Nonempty W] :
      b.value (diagAll (K := K) B C W) = a.value (diagB (K := K) B C W) :=
    (hbc.value_diagAll_eq_diagB W).trans (hagB _ diagNZ)
  have cdiag (W : Type) [Fintype W] [Nonempty W] :
      c.value (diagAll (K := K) B C W) = a.value (diagC (K := K) B C W) :=
    (hcb.value_diagAll_eq_diagC W).trans (hagC _ diagNZ)
  rw [cdiag (Fin 2)] at hcSum
  apply permutationStretch_ordinary_sum hR hL hlam (value_diagC_two_nonneg a ha) a b c ha
    (a.wordProductAdditive_of_binaryProductAdditive ha) (b.wordProductAdditive_of_binaryProductAdditive hb)
    (c.wordProductAdditive_of_binaryProductAdditive hc) haSum hcSum hbc hcb hagB hagC
    (fun W _ _ => hD ▸ value_diagB_eq_logb a ha W) (fun W _ _ => value_diagC_eq_logb a ha W)
    (by simpa only [Fintype.card_fin] using value_diagAll_eq_logb a ha (Fin R)) P Q hP hQ T hT hsum
  simpa only [Fintype.card_fin] using sharedTarget_increment (R := Fin R) a b c ha hb hc P Q hP hQ
    (value_diagAll_eq_logb a ha (Fin R))
    ((bdiag (Fin R)).trans (hD ▸ value_diagB_eq_logb a ha (Fin R)))
    ((cdiag (Fin R)).trans (value_diagC_eq_logb a ha (Fin R))) (hagB P hP)
    (hbc.value_placeC_eq_zero hb Q hQ) (hcb.value_placeB_eq_zero hc P hP) (hagC Q hQ)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SitePriceEval.GroupedPriceLaws
section
/-! # Price invariance under grouping and monotonicity of grouped operations

A linear map on grouped coordinates is an ordinary matrix at the common site
after grouping. This identifies the grouping-invariance statement of the
transport estimate with the grouped monotonicity used in permutation stretch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped Classical

namespace SitePriceEval

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]
  (p : SitePriceEval K B C)

/-- The price is invariant under relocating every `C` coordinate to the common site. -/
def GroupingInvariantC : Prop :=
  ∀ {U : Type} {X : B → Type} {Y : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)), p.value (groupRight T) = p.value T

/-- The corresponding invariance under relocation of the `B` coordinates. -/
def GroupingInvariantB : Prop :=
  ∀ {U : Type} {X : B → Type} {Y : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)), p.value (groupLeft T) = p.value T

theorem monoGroupedC_iff_groupingInvariant : p.MonoGroupedC ↔ p.GroupingInvariantC := by
  constructor
  · intro hp U X Y _ _ _ T
    apply le_antisymm (hp.groupRight_le T)
    exact hp (groupRight T) (LinearMap.funLeft K K
      (fun t : U × (∀ c, Y c) => (t, fun _ : C => ())))
  · intro hinv U V X Y Y' _ _ _ _ _ T A
    rw [← hinv (fun v x y => A (fun t => T t.1 x t.2) (v, y)), ← hinv T]
    apply p.mono
    apply siteRestriction_central_map _ _ (LinearMap.toMatrix' A)
    intro v x _
    exact congrFun (A.toMatrix'_mulVec (fun t => T t.1 x t.2)) v

theorem monoGroupedB_iff_groupingInvariant : p.MonoGroupedB ↔ p.GroupingInvariantB := by
  constructor
  · intro hp U X Y _ _ _ T
    apply le_antisymm (hp.groupLeft_le T)
    exact hp (groupLeft T) (LinearMap.funLeft K K
      (fun t : U × (∀ b, X b) => (t, fun _ : B => ())))
  · intro hinv U V X X' Y _ _ _ _ _ T A
    rw [← hinv (fun v x y => A (fun t => T t.1 t.2 y) (v, x)), ← hinv T]
    apply p.mono
    apply siteRestriction_central_map _ _ (LinearMap.toMatrix' A)
    intro v _ y
    exact congrFun (A.toMatrix'_mulVec (fun t => T t.1 t.2 y)) v

end SitePriceEval

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookCollapseLeft
section
/-! # Grouping the left private sites at the common site -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation
open scoped Classical

/-- Move every site of the left branch to the common site. -/
def collapseBookLeft {B C : Type} : BookSite B C → BookSite B C
  | .inl _ => .inl ()
  | .inr (.inl _) => .inl ()
  | .inr (.inr c) => .inr (.inr c)

variable {B C U : Type} {X : B → Type} {Y : C → Type}

private def leftCommonFiber :
    ((k : {k : BookSite B C // collapseBookLeft k = .inl ()}) → bookLeg U X Y k.val) ≃
      U × (∀ b, X b) where
  toFun f := (f ⟨.inl (), rfl⟩, fun b => f ⟨.inr (.inl b), rfl⟩)
  invFun p
    | ⟨.inl _, _⟩ => p.1
    | ⟨.inr (.inl b), _⟩ => p.2 b
    | ⟨.inr (.inr _), h⟩ => nomatch h
  left_inv f := by
    funext ⟨k, hk⟩
    rcases k with _ | b | c
    · rfl
    · rfl
    · cases hk
  right_inv _ := rfl

private def leftCollapseLeg (j : BookSite B C) :
    ((k : {k // collapseBookLeft k = j}) → bookLeg U X Y k.val) ≃
      bookLeg (U × (∀ b, X b)) (fun _ : B => Unit) Y j := by
  rcases j with _ | b | c
  · exact leftCommonFiber
  · apply fiberEmptyEquiv
    rintro (_ | _ | _) <;> simp [collapseBookLeft]
  · apply fiberAtEquiv collapseBookLeft _ (.inr (.inr c))
    rintro (_ | _ | _) <;> simp [collapseBookLeft]

/-- The literal grouped tensor and the array with a pair at the common site
are related in both directions by the local coordinate identifications. -/
theorem bookRaw_group_collapseLeft {K : Type*} [Field K] [Fintype B] [Fintype C] [Fintype U]
    [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)] (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    ((bookRaw T).group collapseBookLeft).Equivalent (bookRaw (groupLeft T)) := by
  apply SiteTensor.Raw.reindex_equivalent (fun j => leftCollapseLeg (U := U) (X := X) (Y := Y) j)
  intro x
  rfl

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookCollapseRight
section
/-! # The placement grouping the right-hand family at the common site -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation SiteTensor
open scoped Classical

variable {B C : Type}

/-- Move every index of the right-hand family to the common site. -/
def collapseBookRight : BookSite B C → BookSite B C
  | .inl _ => .inl ()
  | .inr (.inl b) => .inr (.inl b)
  | .inr (.inr _) => .inl ()

/-- The coordinates grouped at the center are the old center coordinate
and one coordinate from every right-hand site. -/
private def centerRightEquiv {U : Type} (X : B → Type) (Y : C → Type) :
    ((i : {i : BookSite B C // collapseBookRight i = .inl ()}) → bookLeg U X Y i.val) ≃
      (U × (∀ c, Y c)) where
  toFun x := (x ⟨.inl (), rfl⟩, fun c => x ⟨.inr (.inr c), rfl⟩)
  invFun p
    | ⟨.inl _, _⟩ => p.1
    | ⟨.inr (.inr c), _⟩ => p.2 c
  left_inv _ := by
    funext ⟨i, hi⟩
    obtain _ | (b | c) := i
    · rfl
    · contradiction
    · rfl
  right_inv _ := rfl

/-- A grouped placement and the explicit private tensor obtained by moving
the right-hand coordinates are mutually restrictive. -/
theorem bookRaw_group_collapseRight {K : Type*} {U : Type} [CommSemiring K] [Fintype B] [Fintype C]
    {X : B → Type} {Y : C → Type} [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    ((bookRaw T).group collapseBookRight).Equivalent (bookRaw (groupRight T)) := by
  let e : ∀ j, ((bookRaw T).group collapseBookRight).Leg j ≃ (bookRaw (groupRight T)).Leg j
    | .inl _ => centerRightEquiv X Y
    | .inr (.inl b) => fiberAtEquiv collapseBookRight (bookLeg U X Y) (.inr (.inl b)) (by
        rintro (u | (b' | c)) h
        · contradiction
        · simpa [collapseBookRight] using h
        · contradiction)
    | .inr (.inr c) => fiberEmptyEquiv collapseBookRight (bookLeg U X Y) (.inr (.inr c)) (by
        rintro (u | (b | c')) h <;> simp [collapseBookRight] at h)
  exact Raw.reindex_equivalent e (fun _ => rfl)

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0126x0
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.DoublingSelection
section
/-! # Price selection on the tensor semiring of an actual field

All tensors, including those occupying auxiliary sites, are priced on the same
restriction quotient. The only ordinary-sum estimate used in the selection is
for a positive binary diagonal power times one tensor private to each side.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor.BookFactors

open PermutationStretch
open scoped NNReal

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]

/-- The binary diagonal on a private side, retaining a basis at the common site. -/
def privateDiagonal (K : Type*) [Field K] (B : Type) : PrivateData K B where
  Center := Fin 2
  Leg _ := Fin 2
  finiteCenter := inferInstance
  finiteLeg _ := inferInstance
  coeff := diagonalCoeff
  coeff_ne h := by
    simpa [diagonalCoeff] using congrFun (congrFun h 0) (fun _ => 0)

/-- The compactness step of doubling, with all semiring and restriction data
instantiated. Its two inputs from tensor comparison are explicitly named.
Private agreement is needed here at the anchor on the first side to fix the
common scale. Agreement at all other private tensors is used in proving the
ordinary-sum estimate `stretch`. -/
theorem doubling_of_class_stretch
    (strict : StrictSpectralComparison.{0} (BookSite B C ⊕ O) K)
    (a b c : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ)
    (ha : IsSpectralPrice unit_le_nonzeroClass a)
    (hb : IsSpectralPrice unit_le_nonzeroClass b)
    (hc : IsSpectralPrice unit_le_nonzeroClass c)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hD : 0 < a ((privateDiagonal K B).left O C))
    (hag : b ((privateDiagonal K B).left O C) = a ((privateDiagonal K B).left O C))
    (stretch : ∀ {k L : ℕ}, 0 < k →
      ∀ (p : PrivateData K B) (q : PrivateData K C)
        (Z : Fin L → NonzeroProduct.{0} (BookSite B C ⊕ O) K),
      let x := k • jointDiagonal K B C O + p.left O C + q.right O B
      ClassOrdinarySum x L Z → ∃ l,
        (lam • a + b + c) x ≤ (lam • a + b + c) (Z l) +
          ((lam + 1) * a ((privateDiagonal K B).left O C) +
            a ((privateDiagonal K C).right O B)) * Real.logb 2 L) :
    ∃ g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ,
      IsSpectralPrice unit_le_nonzeroClass g ∧
      (∀ t, g t ≤ (lam • a + b + c) t) ∧
      (∀ p : PrivateData K B, g (p.left O C) = (lam • a + b + c) (p.left O C)) ∧
      (∀ q : PrivateData K C, g (q.right O B) = (lam • a + b + c) (q.right O B)) ∧
      g (jointDiagonal K B C O) = (lam • a + b + c) (jointDiagonal K B C O) := by
  have hne : (normalizedSpectrum
      (S := TensorClass.{0} (BookSite B C ⊕ O) K) (· ≤ ·)).Nonempty := by
    rcases ha with hz | ⟨f, _, _, _⟩
    · simp [hz] at hD
    · exact ⟨f.val, f.property⟩
  have h₂ : (2 : TensorClass.{0} (BookSite B C ⊕ O) K) ∈ nonzeroClasses _ _ := by
    obtain ⟨v, hv⟩ := hne
    let f := normalizedSpectrum.toRingHom ⟨v, hv⟩
    change (2 : TensorClass.{0} (BookSite B C ⊕ O) K) ≠ 0
    intro heq
    have hbad := congrArg f heq
    rw [map_ofNat, map_zero] at hbad
    norm_num at hbad
  have hcost : 0 ≤ (lam + 1) * a ((privateDiagonal K B).left O C) +
      a ((privateDiagonal K C).right O B) :=
    add_nonneg (mul_nonneg (by positivity) hD.le) (ha.nonneg _)
  have hanchor : 0 < (lam • a + b + c) ((privateDiagonal K B).left O C) := by
    change 0 < lam * _ + b _ + c _
    rw [hag]
    linarith only [hD, mul_nonneg hlam hD.le, hc.nonneg ((privateDiagonal K B).left O C)]
  obtain ⟨g, hg, hle, heq⟩ := spectral_price_of_permutation_stretch unit_le_nonzeroClass h₂
    exists_le_natCast hne ClassOrdinarySum (expandedStrictComparison_of_strict strict)
    (targetProducts K B C O) (jointDiagonal K B C O) ((privateDiagonal K B).left O C)
    (left_mem _) a b c ha hb hc lam _ hlam hcost hanchor (by
      intro x hx m L Z hm hZ
      obtain ⟨k, hk, p, q, heq⟩ := power_target hx hm
      rw [heq] at hZ ⊢
      exact stretch hk p q Z hZ)
  exact ⟨g, hg, hle, fun p => heq _ (left_mem p), fun q => heq _ (right_mem q), heq _ diagonal_mem⟩

end SiteTensor.BookFactors

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PermutationStretch.StretchTargetClass
section
/-! # The class of a stretch target

The finite coordinate expression for the permutation stretch represents the
product of the shared diagonal and both private factors in the tensor
semiring. Adjoining one-dimensional auxiliary sites preserves this product.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical
namespace PermutationStretch
open SiteTensor SitePriceEval

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]
  {U V : Type} [Fintype U] [Fintype V] {X : B → Type} {Y : C → Type}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

/-- The two private factors differ from their local product only by
one-dimensional slots on their opposite sides. -/
theorem ofRaw_joinedPrivate (P : U → (∀ b, X b) → K) (Q : V → (∀ c, Y c) → K) :
    ofRaw (bookRaw (joinedPrivate P Q)) =
      ofRaw (bookRaw (placeB C P)) * ofRaw (bookRaw (placeC B Q)) := by
  apply ofRaw_eq_iff.mpr
  let e : ∀ i, (bookRaw (joinedPrivate P Q)).Leg i ≃
      ((bookRaw (placeB C P)).mul (bookRaw (placeC B Q))).Leg i
    | .inl _ => Equiv.refl _
    | .inr (.inl b) => (Equiv.prodUnique (X b) Unit).symm
    | .inr (.inr c) => (Equiv.uniqueProd (Y c) Unit).symm
  exact Raw.reindex_equivalent e (fun _ => rfl)

/-- The one-copy shared target as an actual tensor semiring product. -/
theorem ofRaw_sharedTarget (R : Type) [Fintype R] (P : U → (∀ b, X b) → K)
    (Q : V → (∀ c, Y c) → K) :
    ofRaw (bookRaw (sharedTarget (R := R) P Q)) = ofRaw (bookRaw (diagAll (K := K) B C R)) *
      ofRaw (bookRaw (placeB C P)) * ofRaw (bookRaw (placeC B Q)) := by
  have he : sharedTarget (R := R) P Q = splitProduct (diagAll B C R) (joinedPrivate P Q) := by
    funext u x y
    simp only [sharedTarget, splitProduct, diagAll, joinedPrivate, mul_assoc]
  rw [he, bookRaw_splitProduct, ofRaw_mul, ofRaw_joinedPrivate, mul_assoc]

/-- Inserting trivial auxiliary sites identifies the target with a power of
the binary diagonal times the two private tensors. -/
theorem ofRaw_withTrivial_sharedTarget {O : Type} [Fintype O] (k : ℕ)
    (P : U → (∀ b, X b) → K) (Q : V → (∀ c, Y c) → K) :
    ofRaw (Raw.withTrivial O (bookRaw (sharedTarget (R := Fin (2^k)) P Q))) =
      ofRaw (Raw.withTrivial O (bookRaw (diagAll (K := K) B C (Fin 2)))) ^ k *
        ofRaw (Raw.withTrivial O (bookRaw (placeB C P))) *
        ofRaw (Raw.withTrivial O (bookRaw (placeC B Q))) := by
  have he : ofRaw (bookRaw (diagAll (K := K) B C (Fin (2^k)))) =
      ofRaw (bookRaw (diagAll (K := K) B C (Fin 2))) ^ k := by
    simp only [ofRaw_bookRaw_diagAll, ofRaw_diagonal_fin_eq_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have h := congrArg (withTrivialHom O) (ofRaw_sharedTarget (Fin (2^k)) P Q)
  rwa [he, map_mul, map_mul, map_pow] at h

/-- The additive notation for nonzero products used in clearing private
denominators is represented by the shared coefficient tensor. -/
theorem bookProduct_sharedTarget {O : Type} [Fintype O] (k : ℕ)
    (P : BookFactors.PrivateData K B) (Q : BookFactors.PrivateData K C) :
    BookFactors.bookProduct O (sharedTarget (R := Fin (2^k)) P.coeff Q.coeff)
      (sharedTarget_ne_zero P.coeff_ne Q.coeff_ne) =
      k • BookFactors.jointDiagonal K B C O + P.left O C + Q.right O B := by
  apply Additive.ext <| Subtype.ext ?_
  exact ofRaw_withTrivial_sharedTarget k P.coeff Q.coeff

end PermutationStretch

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.GridPrivateFormat
section
/-! # Recognizing the private tensors in a doubled-grid selection

When a nonzero coefficient tensor has subsingleton legs outside a private
page, those legs are one-dimensional. Reading its coefficients on the
remaining sites recovers a private tensor with exactly the same class.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor.BookFactors

open PermutationStretch

variable {B C O : Type} [Fintype B] [Fintype C] [Fintype O] {K : Type*} [Field K]

private def equivSingletonLeg {A D : Type} [Unique A] (d : D) (h : Subsingleton D) : A ≃ D :=
  ⟨fun _ ↦ d, fun _ ↦ default, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ h.elim _ _⟩

/-- A nonzero raw tensor trivial on the right page and auxiliary sites is a left private class. -/
theorem exists_privateData_left_of_subsingleton (T : Raw.{0} (BookSite B C ⊕ O) K)
    (hT : T.coeff ≠ 0) (hC : ∀ c, Subsingleton (T.Leg (.inl (.inr (.inr c)))))
    (hO : ∀ o, Subsingleton (T.Leg (.inr o))) :
    ∃ P : PrivateData K B, classOfProduct (P.left O C) = ofRaw T := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, T.coeff a ≠ 0 := by
    by_contra! h
    exact hT (funext h)
  let extend (u : T.Leg (.inl (.inl ()))) (x : ∀ b : B, T.Leg (.inl (.inr (.inl b)))) :
      ∀ i, T.Leg i
    | .inl (.inl ()) => u
    | .inl (.inr (.inl b)) => x b
    | .inl (.inr (.inr c)) => a (.inl (.inr (.inr c)))
    | .inr o => a (.inr o)
  let P : PrivateData K B := {
    Center := T.Leg (.inl (.inl ()))
    Leg := fun b ↦ T.Leg (.inl (.inr (.inl b)))
    finiteCenter := inferInstance
    finiteLeg := fun _ ↦ inferInstance
    coeff := fun u x ↦ T.coeff (extend u x)
    coeff_ne := by
      intro hz
      have he : extend (a (.inl (.inl ()))) (fun b ↦ a (.inl (.inr (.inl b)))) = a := by
        funext i
        rcases i with ((⟨⟩ | (_ | _)) | _) <;> rfl
      apply ha
      rw [← he]
      exact congrFun (congrFun hz _) _ }
  refine ⟨P, ofRaw_eq_iff.mpr ?_⟩
  let R := Raw.withTrivial O (bookRaw (placeB C P.coeff))
  let e (i : BookSite B C ⊕ O) : R.Leg i ≃ T.Leg i := by
    rcases i with ((⟨⟩ | (b | c)) | o)
    · exact Equiv.refl _
    · exact Equiv.refl _
    · exact equivSingletonLeg (A := Unit) (a _) (hC c)
    · exact equivSingletonLeg (A := PUnit) (a _) (hO o)
  apply Raw.reindex_equivalent e
  intro y
  apply congrArg T.coeff
  funext i
  rcases i with ((⟨⟩ | (_ | _)) | _) <;> rfl

/-- A nonzero raw tensor trivial on the left page and auxiliary sites is a right private class. -/
theorem exists_privateData_right_of_subsingleton (T : Raw.{0} (BookSite B C ⊕ O) K)
    (hT : T.coeff ≠ 0) (hB : ∀ b, Subsingleton (T.Leg (.inl (.inr (.inl b)))))
    (hO : ∀ o, Subsingleton (T.Leg (.inr o))) :
    ∃ P : PrivateData K C, classOfProduct (P.right O B) = ofRaw T := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, T.coeff a ≠ 0 := by
    by_contra! h
    exact hT (funext h)
  let extend (u : T.Leg (.inl (.inl ()))) (x : ∀ c : C, T.Leg (.inl (.inr (.inr c)))) :
      ∀ i, T.Leg i
    | .inl (.inl ()) => u
    | .inl (.inr (.inl b)) => a (.inl (.inr (.inl b)))
    | .inl (.inr (.inr c)) => x c
    | .inr o => a (.inr o)
  let P : PrivateData K C := {
    Center := T.Leg (.inl (.inl ()))
    Leg := fun c ↦ T.Leg (.inl (.inr (.inr c)))
    finiteCenter := inferInstance
    finiteLeg := fun _ ↦ inferInstance
    coeff := fun u x ↦ T.coeff (extend u x)
    coeff_ne := by
      intro hz
      have he : extend (a (.inl (.inl ()))) (fun c ↦ a (.inl (.inr (.inr c)))) = a := by
        funext i
        rcases i with ((⟨⟩ | (_ | _)) | _) <;> rfl
      apply ha
      rw [← he]
      exact congrFun (congrFun hz _) _ }
  refine ⟨P, ofRaw_eq_iff.mpr ?_⟩
  let R := Raw.withTrivial O (bookRaw (placeC B P.coeff))
  let e (i : BookSite B C ⊕ O) : R.Leg i ≃ T.Leg i := by
    rcases i with ((⟨⟩ | (b | c)) | o)
    · exact Equiv.refl _
    · exact equivSingletonLeg (A := Unit) (a _) (hB b)
    · exact Equiv.refl _
    · exact equivSingletonLeg (A := PUnit) (a _) (hO o)
  apply Raw.reindex_equivalent e
  intro y
  apply congrArg T.coeff
  funext i
  rcases i with ((⟨⟩ | (_ | _)) | _) <;> rfl

end SiteTensor.BookFactors

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.IntervalWireBounds
section
set_option maxHeartbeats 1200000

/-! # Removing old factors and full diagonals from the interpolation bound

An embedded old tensor adds its old price exactly. Each full binary diagonal
adds one to the contraction price. Thus the upper bound and sharpness need
only be proved on the two wire factors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

theorem fullBinary_nonzero : (2 : TensorClass.{v} (Option I) K) ≠ 0 := by
  obtain ⟨v, hv⟩ := spectrum_nonempty.{v} (Option I) K
  let f := normalizedSpectrum.toRingHom ⟨v, hv⟩
  intro h
  have hf := congrArg f h
  rw [map_ofNat, map_zero] at hf
  norm_num at hf

/-- In logarithmic product notation, the full binary diagonal has one unit of
price for every normalized spectral point on the enlarged site set. -/
def intervalFullBinary : NonzeroProduct.{v} (Option I) K :=
  Additive.ofMul ⟨2, fullBinary_nonzero⟩

private theorem interval_contraction_split
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))
    (A B : NonzeroProduct.{v} (Option I) K) (X : NonzeroProduct.{v} I K) (m n k : ℕ) :
    classContractionPrice φ (classOfProduct
      (intervalEval embedOldProduct A B intervalFullBinary (X, m, n, k))) =
      logPoint φ X + classContractionPrice φ (classOfProduct (m • A + n • B)) + (k : ℝ) := by
  let P := embedOldProduct X + (m • A + n • B)
  have he : intervalEval embedOldProduct A B intervalFullBinary (X, m, n, k) =
      k • intervalFullBinary + P := by
    change (embedOldProduct X + m • A + n • B) + k • intervalFullBinary = _
    rw [add_comm _ (k • intervalFullBinary), add_assoc (embedOldProduct X)]
  have hd : classOfProduct (k • intervalFullBinary + P) =
      (((2 ^ k : ℕ) : TensorClass.{v} (Option I) K)) * classOfProduct P := by
    change (2 : TensorClass.{v} (Option I) K)^k * _ = _
    rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [he, hd, classContractionPrice_natCast_mul φ (pow_pos (by decide : 0 < 2) _) P.toMul.property]
  rw [show classContractionPrice φ (classOfProduct P) = _ from
    classContractionPrice_embedOldProduct_add φ X (m • A + n • B)]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  exact add_comm _ _

/-- The costs of the two new wires suffice to prescribe their prices while
retaining all old log prices at the same spectral point. -/
theorem spectral_interval_of_wire_bounds
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))
    (A B : NonzeroProduct.{v} (Option I) K) (la lb : ℝ) (ha : 0 ≤ la) (hb : 0 ≤ lb)
    (upper : ∀ m n : ℕ, classContractionPrice φ (classOfProduct (m • A + n • B)) ≤
      min (m : ℝ) n * (la + lb))
    (sharp : ∀ m : ℕ, (m : ℝ) * (la + lb) ≤
      classContractionPrice φ (classOfProduct (m • A + m • B))) :
    ∃ f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} (Option I) K → _ → Prop),
      (∀ X, logPoint f (embedOldProduct X) = logPoint φ X) ∧ logPoint f A = la ∧ logPoint f B = lb := by
  apply spectral_interval_of_contraction_formula φ embedOldProduct A B intervalFullBinary rfl la lb ha hb
  · intro X m n k
    rw [interval_contraction_split, Nat.cast_min]
    linarith [upper m n]
  · intro X m k
    rw [interval_contraction_split]
    linarith [sharp m]

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SpectrumExtension
section
/-! # Extending spectral evaluations

A point missing from a compact family of semiring homomorphisms can be
separated from that family by finitely many strict comparisons. Their
amplified sum contradicts strict comparison in the target semiring.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped NNReal
open Set

section

private theorem exists_finite_opposition {S E : Type*} [Semiring S]
    [TopologicalSpace E] [CompactSpace E] (f : S →+* ℝ≥0) (g : E → S →+* ℝ≥0)
    (hcont : ∀ s, Continuous (fun e ↦ g e s))
    (hne : ∀ e, f ≠ g e) :
    ∃ (J : Finset E) (A B : J → S), (∀ j, f (A j) < f (B j)) ∧
      (∀ e j, 0 < g e (B j)) ∧ ∀ e, ∃ j, g e (B j) < g e (A j) := by
  classical
  choose a b hf hg hpos using fun e ↦ exists_opposing_evaluations f (g e) (hne e)
  let U (e : E) := {q : E | g q (b e) < g q (a e)}
  have hopen (e : E) : IsOpen (U e) := isOpen_lt (hcont _) (hcont _)
  have hcover : (univ : Set E) ⊆ ⋃ e, U e :=
    fun e _ ↦ mem_iUnion.mpr ⟨e, hg e⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  refine ⟨J, fun j ↦ a j.val, fun j ↦ b j.val, fun j ↦ hf j.val,
    fun e j ↦ (hpos j.val (g e)).2, ?_⟩
  intro e
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hJ (mem_univ e))
  obtain ⟨hj, he⟩ := mem_iUnion.mp hj
  exact ⟨⟨j, hj⟩, he⟩

/-- A normalized source homomorphism which respects every order comparison
of its images extends provided the target spectrum is compact and gives
strict comparison of positive powers. -/
theorem exists_spectrum_extension {S T : Type*} [CommSemiring S] [CommSemiring T]
    [Preorder T] (i : S →+* T) (f : S →+* ℝ≥0)
    (hmono : ∀ x y, i x ≤ i y → f x ≤ f y)
    (hcompact : IsCompact (normalizedSpectrum ((· ≤ ·) : T → T → Prop)))
    (hcompare : ∀ (x y : T), x ≠ 0 → y ≠ 0 →
      (∀ g : normalizedSpectrum ((· ≤ ·) : T → T → Prop), g.val x < g.val y) →
      ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n) :
    ∃ g : normalizedSpectrum ((· ≤ ·) : T → T → Prop), ∀ x, g.val (i x) = f x := by
  classical
  let E := normalizedSpectrum ((· ≤ ·) : T → T → Prop)
  let : CompactSpace E := isCompact_iff_compactSpace.mp hcompact
  let g (e : E) := (normalizedSpectrum.toRingHom e).comp i
  by_contra hnone
  have hne (e : E) : f ≠ g e := fun he ↦
    hnone ⟨e, fun x ↦ (DFunLike.congr_fun he x).symm⟩
  have hcont (x : S) : Continuous (fun e ↦ g e x) :=
    (continuous_apply (i x)).comp continuous_subtype_val
  obtain ⟨J, A, B, hf, hpos, hcover⟩ := exists_finite_opposition f g hcont hne
  obtain ⟨X, Y, hXY, hYX⟩ := exists_separating_pair_of_finite A B f (range g) hf
    (by rintro _ ⟨e, rfl⟩; exact hpos e) (by rintro _ ⟨e, rfl⟩; exact hcover e)
  exact hXY.not_ge (le_of_strict_restricted_spectral_comparison i f hmono hcompare Y X
    (fun e ↦ hYX (g e) ⟨e, rfl⟩))

namespace SiteTensor

universe v
variable {I F K : Type*} [Fintype I] [Nonempty I] [Field F] [Field K] [Algebra F K]

/-- Simultaneously extend a ground spectral point across any field extension. -/
theorem exists_spectrum_mapScalars
    (f : normalizedSpectrum (S := TensorClass.{v} I F) (· ≤ ·)) :
    ∃ g : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·),
      ∀ x, g.val (mapScalars (algebraMap F K) x) = f.val x :=
  exists_spectrum_extension (mapScalars (algebraMap F K)) (normalizedSpectrum.toRingHom f)
    (fun _ _ h ↦ spectral_le_of_baseChange f h) isCompact_spectrum (strictSpectralComparison I K)

/-- Scalar extension preserves the exact set of possible joint spectral values
on every family of tensors, including infinite families. -/
theorem range_joint_spectrum_mapScalars {ι : Type*} (x : ι → TensorClass.{v} I F) :
    range (fun g : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·) ↦
      fun j ↦ g.val (mapScalars (algebraMap F K) (x j))) =
    range (fun f : normalizedSpectrum (S := TensorClass.{v} I F) (· ≤ ·) ↦
      fun j ↦ f.val (x j)) := by
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨pullbackSpectrum (algebraMap F K) g, rfl⟩
  · rintro ⟨f, rfl⟩
    obtain ⟨g, hg⟩ := exists_spectrum_mapScalars (K := K) f
    exact ⟨g, funext (fun j ↦ hg (x j))⟩

end SiteTensor
end

end SpectralBooks
end LinearAlgebra
end OAI
end
end
