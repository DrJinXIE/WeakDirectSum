module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Source sections preserved. Import the prerequisites for this group once.
public import OAI.SpectralParts.Batch02
public import OAI.SpectralParts.Batch01
public import OAI.SpectralParts.Batch06
public import OAI.SpectralParts.Batch05
public import OAI.SpectralParts.Batch03
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PrimeField
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import OAI.Grouped.G004
public import OAI.SpectralParts.Batch04
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Matrix.Basic
public import OAI.Compact.P004
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

-- PART OAI.SpectralParts.P25
section


-- MODULE OAI.Fused.B0082x0
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.DiagonalRestriction
section
/-! # Degenerating to the product of independent diagonals

In the coordinate format for the increment lemma, the old label `h` is
copied to the new site and an independent label `a` is shared among the
intersection sites. The construction works over every infinite field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Polynomial

section

private theorem specialize_local_scalings {F : Type*} [Field F] [Infinite F]
    {q k m L : ℕ} {S T : IncrementCoordinate q k m → F}
    (u : F → Fin q → Fin q → F) (b : F → Fin k → Fin q → Fin q → F)
    (z : F → Fin q → F)
    (hS : S ∈ affineZariskiClosure (commonLabelRestrictions F q k m L))
    (hcurve : ∀ c, ∃ P : F[X],
      (∀ t : F, t ≠ 0 → P.eval t =
        (u t c.h c.a * (∏ j, b t j (c.hOther j) (c.v j)) * z t c.g) * S c) ∧
      P.eval 0 = T c) :
    T ∈ affineZariskiClosure (commonLabelRestrictions F q k m L) := by
  choose P hP hP₀ using hcurve
  rw [← affineZariskiClosure_idem, ← funext hP₀]
  apply polynomialCurve_zero_mem_affineZariskiClosure
  intro t ht
  simp only [hP _ t ht]
  exact mapsTo_affineZariskiClosure_of_mul _
    (localScaling_preserves_commonLabelRestrictions q k m L (u t) (b t) (z t)) hS

/-- The two common labels of the target are independent. The first, present
at all old sites, also occurs at the new site. The second is common to the
`k + 1` sites of the intersection. -/
def commonLabelTarget (F : Type*) [Field F] {q k m : ℕ} (c : IncrementCoordinate q k m) : F :=
  if c.shared ∧ c.g = c.h ∧ ∀ j, c.v j = c.a then 1 else 0

/-- Starting with the two diagonals of dimensions `q` and
`2 (k + 1) (q - 1) + 1`, the product of the desired independent
`q`-diagonals belongs to the Zariski closure of their local restrictions. -/
theorem commonLabelTarget_mem_closure (F : Type*) [Field F] [Infinite F] (q k m : ℕ) :
    commonLabelTarget F ∈ affineZariskiClosure
      (commonLabelRestrictions F q k m (2 * (k + 1) * (q - 1) + 1)) := by
  classical
  let S (c : IncrementCoordinate q k m) : F :=
    if c.shared ∧ (c.g.val : ℤ) = c.h.val + (∑ j, ((c.v j).val : ℤ)) - (k : ℤ) * c.a.val
    then 1 else 0
  let T (c : IncrementCoordinate q k m) : F :=
    if c.shared ∧ (c.g.val : ℤ) = c.h.val ∧ (∑ j, ((c.v j).val : ℤ)) = (k : ℤ) * c.a.val
    then 1 else 0
  have hS : S ∈ affineZariskiClosure
      (commonLabelRestrictions F q k m (2 * (k + 1) * (q - 1) + 1)) :=
    subset_affineZariskiClosure _ (commonLabelEquation_mem_restrictions F q k m)
  have hT : T ∈ affineZariskiClosure
      (commonLabelRestrictions F q k m (2 * (k + 1) * (q - 1) + 1)) := by
    apply specialize_local_scalings
      (fun t h a ↦ t ^ (-(h.val : ℤ) ^ 2 + 2 * h.val * ((k : ℤ) * a.val)))
      (fun t _ h v ↦ t ^ (-(2 * (h.val : ℤ) * v.val)))
      (fun t g ↦ t ^ ((g.val : ℤ) ^ 2)) hS
    intro c
    by_cases hc : c.shared
    · obtain ⟨P, hP, hP₀⟩ := firstDiagonalSpecialization F
        (c.g.val : ℤ) c.h.val c.a.val (fun j ↦ ((c.v j).val : ℤ))
      refine ⟨P, fun t ht ↦ ?_, ?_⟩
      · rw [hP t ht]
        simp only [Fintype.card_fin, hc.1, S, hc, true_and]
        ac_rfl
      · simpa only [Fintype.card_fin, T, hc, true_and] using hP₀
    · exact ⟨0, by simp [S, hc], by simp [T, hc]⟩
  apply specialize_local_scalings
    (fun t _ a ↦ t ^ (-(k : ℤ) * (a.val : ℤ) ^ 2))
    (fun t _ _ v ↦ t ^ ((v.val : ℤ) ^ 2)) (fun _ _ ↦ 1) hT
  intro c
  by_cases hc : c.shared
  · obtain ⟨P, hP, hP₀⟩ := secondDiagonalSpecialization F
      (c.g.val : ℤ) c.h.val c.a.val (fun j ↦ ((c.v j).val : ℤ))
    refine ⟨P, fun t ht ↦ ?_, ?_⟩
    · rw [hP t ht]
      simp only [Fintype.card_fin, T, hc, true_and, one_mul, mul_comm]
    · simpa only [commonLabelTarget, hc, true_and, Nat.cast_inj, Fin.val_inj] using hP₀
  · exact ⟨0, by simp [T, hc], by simp [commonLabelTarget, hc]⟩

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IncrementRestriction
section
/-! # Restriction of the product of common-label diagonals

The two input diagonals have independent labels `h : Fin q` and `l : Fin L`.
Their tensor product at the specified sites is a sum of pure coordinate
tensors indexed by `(h,l)`. We expand the local coefficient maps of the
increment proof into a many-site tensor restriction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {F : Type*} [Field F]

/-- A basis term of the tensor product of the original `q`-diagonal on the
old sites and the `L`-diagonal on the intersection together with the new site. -/
def incrementSourceBasis (q k m L : ℕ) (s : Fin q × Fin L) :
    ∀ i, incrementOldInput q k m L i
  | .inl _ => s
  | .inr none => s.2
  | .inr (some _) => s.1

private def incrementLocalMatrices {q k m L : ℕ}
    (U : Fin q → Fin q → Fin L → F) (V : Fin k → Fin q → Fin q → Fin L → F)
    (Z : Fin q → Fin L → F) :
    ∀ i, incrementSiteOutput q k m i → incrementOldInput q k m L i → F
  | .inl j => Fin.cases
      (fun y s ↦ if y.1 = s.1 then U y.1 y.2 s.2 else 0)
      (fun j y s ↦ if y.1 = s.1 then V j y.1 y.2 s.2 else 0) j
  | .inr none => Z
  | .inr (some _) => fun (y h : Fin q) ↦ if y = h then 1 else 0

/-- Every member of `commonLabelRestrictions` is an actual restriction by
sitewise linear maps of the specified product of diagonals. -/
theorem isRestriction_of_mem_commonLabelRestrictions {q k m L : ℕ}
    {T : IncrementCoordinate q k m → F} (hT : T ∈ commonLabelRestrictions F q k m L) :
    Crossing.IsRestriction (T ∘ incrementOutputCoordinate q k m)
      (Crossing.basisTensor (incrementSourceBasis q k m L)) := by
  classical
  obtain ⟨U, V, Z, hT⟩ := hT
  apply (Crossing.restriction_basisTensor_iff _ _).mpr
  refine ⟨incrementLocalMatrices U V Z, fun x ↦ ?_⟩
  let c := incrementOutputCoordinate q k m x
  change T c = _
  rw [hT c, Fintype.sum_prod_type]
  simp only [Fintype.prod_sum_type, Fintype.prod_option, Fin.prod_univ_succ]
  change _ = ∑ h : Fin q, ∑ l : Fin L,
    ((if c.h = h then U c.h c.a l else 0) *
      (∏ j, if c.hOther j = h then V j (c.hOther j) (c.v j) l else 0)) *
        (Z c.g l * ∏ j, (if c.hExtra j = h then (1 : F) else 0))
  rw [Finset.sum_eq_single c.h]
  · simp only [ite_true, Fintype.prod_ite_zero, eq_self]
    by_cases ha : ∀ j, c.hOther j = c.h <;> by_cases hb : ∀ j, c.hExtra j = c.h <;>
      simp [IncrementCoordinate.shared, ha, hb]
  · intro h _ hne
    simp [Ne.symm hne]
  · simp

/-- Passing from the explicit locally label-preserving matrices to all local
linear maps also gives an inclusion of their Zariski closures. -/
theorem mem_restrictionClosure_of_mem_commonLabelClosure {q k m L : ℕ}
    {T : IncrementCoordinate q k m → F} (hT : T ∈ affineZariskiClosure
      (commonLabelRestrictions F q k m L)) :
    T ∈ affineZariskiClosure {S | Crossing.IsRestriction (S ∘ incrementOutputCoordinate q k m)
      (Crossing.basisTensor (incrementSourceBasis q k m L))} :=
  fun p hp ↦ hT p fun S hS ↦ hp S (isRestriction_of_mem_commonLabelRestrictions hS)

/-- In the dependent local coordinate format the limiting tensor belongs to
the Zariski closure of the many-site restrictions of the source. -/
theorem mem_siteRestrictionClosure_of_mem_commonLabelClosure {q k m L : ℕ}
    {T : IncrementCoordinate q k m → F} (hT : T ∈ affineZariskiClosure
      (commonLabelRestrictions F q k m L)) :
    T ∘ incrementOutputCoordinate q k m ∈ affineZariskiClosure {S | Crossing.IsRestriction S
      (Crossing.basisTensor (incrementSourceBasis q k m L))} := by
  let f (x : ∀ i, incrementSiteOutput q k m i) : MvPolynomial (IncrementCoordinate q k m) F :=
    MvPolynomial.X (incrementOutputCoordinate q k m x)
  have heval (S : IncrementCoordinate q k m → F) :
      (fun x ↦ MvPolynomial.eval S (f x)) = S ∘ incrementOutputCoordinate q k m := by
    funext x
    simp [f]
  refine heval T ▸ mapsTo_affineZariskiClosure_of_polynomial f (fun S hS ↦ ?_) hT
  simp only [heval]
  exact isRestriction_of_mem_commonLabelRestrictions hS

/-- Border restriction between the two explicit tensor products of diagonals
in the increment argument. The required auxiliary dimension is linear in `q`. -/
theorem commonLabel_borderRestriction (F : Type*) [Field F] [Infinite F] (q k m : ℕ) :
    Crossing.basisTensor (F := F) (incrementTargetBasis q k m) ∈
      affineZariskiClosure {S | Crossing.IsRestriction S (Crossing.basisTensor
        (incrementSourceBasis q k m (2 * (k + 1) * (q - 1) + 1)))} := by
  have ht : Crossing.basisTensor (F := F) (incrementTargetBasis q k m) =
      commonLabelTarget F ∘ incrementOutputCoordinate q k m :=
    funext (incrementTargetBasis_apply F q k m)
  rw [ht]
  exact mem_siteRestrictionClosure_of_mem_commonLabelClosure (commonLabelTarget_mem_closure F q k m)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CopyLabelDegeneration
section
/-! # Degeneration for copying a label shared by two sites

The common-label specialization with two original recipients and one new
recipient acts on an arbitrary tensor carrying that same label at the two
original recipients. Each coefficient of the old tensor multiplies the
corresponding auxiliary coordinate throughout the degeneration.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw
noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] {K : Type*} [Field K] [Infinite K]

/-- The copied tensor times a returned independent wire occurs in the
fixed-format Zariski closure of restrictions from the original tensor times
a diagonal of dimension `4 * (q - 1) + 1`. -/
theorem copyOutput_mem_closure {q : ℕ} (T : Raw.{0} I K) (σ : Fin 3 → I)
    (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q)
    (hmatch : ∀ x, T.coeff x ≠ 0 → hA (x (σ 0)) = hB (x (σ 1))) :
    (T.copyOutput σ hA).coeff ∈ affineZariskiClosure
      {S | Crossing.IsRestriction S
        (T.mul ((diagonal (Fin 3) K (Fin (4 * (q - 1) + 1))).group σ)).coeff} := by
  let Y := T.copyOutput σ hA
  let old (y : ∀ i, Y.Leg i) (i : I) := (y i).1
  let aux (y : ∀ i, Y.Leg i) (r : Fin 3) := (y (σ r)).2 ⟨r, rfl⟩
  let read (y : ∀ i, Y.Leg i) : IncrementCoordinate q 1 0 :=
    ⟨hA (old y (σ 0)), aux y 0, aux y 2, fun _ => hB (old y (σ 1)),
      fun _ => aux y 1, Fin.elim0⟩
  let pol (y : ∀ i, Y.Leg i) : MvPolynomial (IncrementCoordinate q 1 0) K :=
    MvPolynomial.C (T.coeff (old y)) * MvPolynomial.X (read y)
  have eval (Z : IncrementCoordinate q 1 0 → K) (y : ∀ i, Y.Leg i) :
      MvPolynomial.eval Z (pol y) = T.coeff (old y) * Z (read y) := by simp [pol]
  have shared (y : ∀ i, Y.Leg i) (hy : T.coeff (old y) ≠ 0) : (read y).shared := by
    exact ⟨fun _ => (hmatch (old y) hy).symm, fun j => j.elim0⟩
  have target : (T.copyOutput σ hA).coeff =
      fun y => MvPolynomial.eval (commonLabelTarget K) (pol y) := by
    funext y
    rw [eval]
    change T.coeff (old y) * (if aux y 0 = aux y 1 ∧ aux y 2 = hA (old y (σ 0)) then 1 else 0) =
      T.coeff (old y) * _
    by_cases hy : T.coeff (old y) = 0
    · simp [hy]
    · simp [commonLabelTarget, shared y hy, read, (eq_comm (a := aux y 0) (b := aux y 1)), and_comm]
  rw [target]
  apply mapsTo_affineZariskiClosure_of_polynomial pol _
    (commonLabelTarget_mem_closure K q 1 0)
  rintro Z ⟨U, V, G, hZ⟩
  let L := 4 * (q - 1) + 1
  let M : (r : Fin 3) → T.Leg (σ r) → Fin q → Fin L → K := Fin.cons
    (fun t a l => U (hA t) a l) (Fin.cons (fun t b l => V 0 (hB t) b l)
      (Fin.cons (fun _ g l => G g l) (fun j => j.elim0)))
  have h := restrict_controlled_diagonal σ T (fun _ => Fin q) L M
  change Crossing.IsRestriction _ _
  suffices hcoeff : (fun y => MvPolynomial.eval Z (pol y)) =
      (controlledDiagonal σ T (fun _ => Fin q) L M).coeff by
    obtain ⟨N, hN⟩ := h
    exact ⟨N, fun y => (congrFun hcoeff y).trans (hN y)⟩
  funext y
  rw [eval, hZ]
  by_cases hy : T.coeff (old y) = 0
  · change T.coeff (old y) * _ = T.coeff (old y) * _
    simp [hy]
  · simp only [shared y hy, ↓reduceIte]
    apply congrArg (T.coeff (old y) * ·)
    apply Finset.sum_congr rfl
    intro l _
    simp [Fin.prod_univ_succ, M, read, old, aux, mul_assoc]

end
end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IncrementMasks
section
/-! # Factoring the source and target of the common-label degeneration

In the ambient site set the three masks are the intersection `I`, the old
sites `A`, and `I ∪ {z}`. The fourth mask, `A ∪ {z}`, is the full site set.
The two independent labels in each basis presentation give the product of
the corresponding partially supported diagonal classes.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SiteTensor

/-- The old sites that receive both labels. -/
def incrementJointMask (k m : ℕ) : Finset (IncrementSite k m) :=
  Finset.univ.map Function.Embedding.inl

/-- The occupied sites before inserting the new site. -/
def incrementOldMask (k m : ℕ) : Finset (IncrementSite k m) :=
  Finset.univ.erase (.inr none)

/-- The sites on which the auxiliary label is initially supplied. -/
def incrementAuxMask (k m : ℕ) : Finset (IncrementSite k m) :=
  insert (.inr none) (incrementJointMask k m)

private def bothLabels {α β : Type} {P Q : Prop} (h : P) (k : Q) :
    α × β ≃ (P → α) × (Q → β) where
  toFun x := (fun _ ↦ x.1, fun _ ↦ x.2)
  invFun x := (x.1 h, x.2 k)
  left_inv _ := rfl
  right_inv _ := rfl

private def leftLabel {α β : Type} {P Q : Prop} (h : P) (k : ¬Q) :
    α ≃ (P → α) × (Q → β) where
  toFun a := (fun _ ↦ a, fun z ↦ (k z).elim)
  invFun x := x.1 h
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (funext fun z ↦ (k z).elim)

private def rightLabel {α β : Type} {P Q : Prop} (h : ¬P) (k : Q) :
    β ≃ (P → α) × (Q → β) where
  toFun b := (fun z ↦ (h z).elim, fun _ ↦ b)
  invFun x := x.2 k
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun z ↦ (h z).elim) rfl

private def sourceLegEquiv (q k m L : ℕ) (i : IncrementSite k m) : incrementOldInput q k m L i ≃
    MaskLeg (incrementOldMask k m) (Fin q) i × MaskLeg (incrementAuxMask k m) (Fin L) i := by
  rcases i with j | j
  · exact bothLabels (by simp [incrementOldMask]) (by simp [incrementAuxMask, incrementJointMask])
  · cases j with
    | none => exact rightLabel (by simp [incrementOldMask]) (by simp [incrementAuxMask])
    | some j => exact leftLabel (by simp [incrementOldMask]) (by simp [incrementAuxMask, incrementJointMask])

private def targetLegEquiv (q k m : ℕ) (i : IncrementSite k m) : incrementSiteOutput q k m i ≃
    MaskLeg Finset.univ (Fin q) i × MaskLeg (incrementJointMask k m) (Fin q) i := by
  rcases i with j | j
  · exact bothLabels (Finset.mem_univ _) (by simp [incrementJointMask])
  · exact leftLabel (Finset.mem_univ _) (by simp [incrementJointMask])

/-- The supplied tensor is the product of the old and auxiliary diagonals. -/
theorem ofCoeffs_incrementSourceBasis (K : Type*) [Field K] (q k m L : ℕ) :
    ofCoeffs (Crossing.basisTensor (F := K) (incrementSourceBasis q k m L)) =
      ofRaw (Raw.maskDiagonal K (incrementOldMask k m) (Fin q)) *
        ofRaw (Raw.maskDiagonal K (incrementAuxMask k m) (Fin L)) := by
  classical
  apply basisTensor_eq_maskDiagonal_mul (K := K) (incrementOldMask k m) (incrementAuxMask k m)
    (incrementSourceBasis q k m L) (sourceLegEquiv q k m L)
  intro s t i
  rcases i with j | j
  · rfl
  · cases j with
    | none => exact Prod.ext (funext fun h ↦ by simp [incrementOldMask] at h) rfl
    | some j => exact Prod.ext rfl (funext fun h ↦ by simp [incrementAuxMask, incrementJointMask] at h)

/-- On the target, the first independent label occurs at all sites and the
second independent label occurs precisely in the intersection. -/
theorem ofCoeffs_incrementTargetBasis (K : Type*) [Field K] (q k m : ℕ) :
    ofCoeffs (Crossing.basisTensor (F := K) (incrementTargetBasis q k m)) =
      ofRaw (Raw.maskDiagonal K (Finset.univ : Finset (IncrementSite k m)) (Fin q)) *
        ofRaw (Raw.maskDiagonal K (incrementJointMask k m) (Fin q)) := by
  classical
  apply basisTensor_eq_maskDiagonal_mul (K := K) Finset.univ (incrementJointMask k m)
    (incrementTargetBasis q k m) (targetLegEquiv q k m)
  intro s t i
  rcases i with j | j
  · rfl
  · exact Prod.ext rfl (funext fun h ↦ by simp [incrementJointMask] at h)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IncrementEmbedding
section
/-! # Enumerating the sites in a one-site increment -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Embed the coordinate format for an increment into the original site space.
The joint, old, auxiliary and full masks map to the four sets in the
diminishing-increments inequality. -/
theorem exists_incrementSite_embedding {X : Type*} [DecidableEq X]
    {I A : Finset X} (hI : I.Nonempty) (hIA : I ⊆ A) {z : X} (hz : z ∉ A) :
    ∃ e : IncrementSite (I.card - 1) (A \ I).card ↪ X,
      (incrementJointMask _ _).map e = I ∧ (incrementOldMask _ _).map e = A ∧
      (incrementAuxMask _ _).map e = insert z I ∧ Finset.univ.map e = insert z A := by
  have hcard : 0 < I.card := Finset.card_pos.mpr hI
  let i := (I.equivFinOfCardEq (show I.card = (I.card - 1) + 1 by omega)).symm
  let j := (A \ I).equivFin.symm
  let f : IncrementSite (I.card - 1) (A \ I).card → X
    | .inl k => i k
    | .inr none => z
    | .inr (some k) => j k
  have hInject : Function.Injective f := by
    have hi (k) := (i k).property
    have hj (k) := Finset.mem_sdiff.mp (j k).property
    rintro (a | _ | a) (b | _ | b) h <;> dsimp only [f] at h
    · exact congrArg Sum.inl (i.injective (Subtype.ext h))
    · exact (hz (h ▸ hIA (hi a))).elim
    · exact ((hj b).2 (h ▸ hi a)).elim
    · exact (hz (h.symm ▸ hIA (hi b))).elim
    · rfl
    · exact (hz (h.symm ▸ (hj b).1)).elim
    · exact ((hj a).2 (h.symm ▸ hi b)).elim
    · exact (hz (h ▸ (hj a).1)).elim
    · exact congrArg (fun k => Sum.inr (some k)) (j.injective (Subtype.ext h))
  let e : IncrementSite (I.card - 1) (A \ I).card ↪ X := ⟨f, hInject⟩
  have joint : (incrementJointMask _ _).map e = I := by
    ext x
    simp only [incrementJointMask, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.inl_apply, exists_exists_eq_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact (i k).property
    · intro hx
      exact ⟨i.symm ⟨x,hx⟩, by change (i (i.symm _) : X) = x; simp⟩
  have old : (incrementOldMask _ _).map e = A := by
    ext x
    simp only [incrementOldMask, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rcases k with k | _ | k
      · exact hIA (i k).property
      · exact (hk rfl).elim
      · exact (Finset.mem_sdiff.mp (j k).property).1
    · intro hx
      by_cases hin : x ∈ I
      · exact ⟨.inl (i.symm ⟨x,hin⟩), by simp, by change (i (i.symm _) : X) = x; simp⟩
      · have hj : x ∈ A \ I := Finset.mem_sdiff.mpr ⟨hx,hin⟩
        exact ⟨.inr (some (j.symm ⟨x,hj⟩)), by simp, by change (j (j.symm _) : X) = x; simp⟩
  have ez : e (.inr none) = z := rfl
  refine ⟨e, joint, old, ?_, ?_⟩
  · rw [incrementAuxMask, Finset.map_insert, ez, joint]
  · calc
      Finset.univ.map e = (insert (.inr none) (incrementOldMask _ _)).map e := by
        simp [incrementOldMask]
      _ = insert z A := by rw [Finset.map_insert, old, ez]

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0094x0
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.ProfileWireCost
section
/-! # Cost of the grouped wires and selector cables of one profile -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

open scoped BigOperators
noncomputable section

/-- A block of `n` width-`b` strings carries exactly `n*b` bits. -/
def blockCable (n b : ℕ) : (Fin n → Fin b → Bool) ≃ (Fin (n*b) → Bool) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))

/-- The number of cables is fixed by the one-copy configuration. Data widths are multiples of
letter counts, and each center-to-endpoint selector cable carries `j*b` bits. -/
def profileWireCost {D A : ℕ} (count : Fin A → ℕ)
    (wires : (a : Fin A) → Fin (count a) → Wire (AxisSite D)) (π : Fin A → ℕ) (j b : ℕ) : ℝ :=
  (∑ a, ∑ u, ((π a * (wires a u).width : ℕ) : ℝ) *
    dist (axisPoint (wires a u).left) (axisPoint (wires a u).right)) +
  ∑ v : Fin D × Bool, ((j * b : ℕ) : ℝ) * dist (axisPoint none) (axisPoint (some v))

theorem profileWireCost_le {D A m j b : ℕ} {budget ν : ℝ} {count : Fin A → ℕ}
    {wires : (a : Fin A) → Fin (count a) → Wire (AxisSite D)} {π : Fin A → ℕ}
    (hπ : ∑ a, π a = j)
    (hcost : ∀ a, ∑ u, wireCost (fun p q ↦ dist (axisPoint p) (axisPoint q)) (wires a u) ≤ budget)
    (hsave : budget + 2 * D * b ≤ (1 - ν) * 2 * D * m) :
    profileWireCost count wires π j b ≤ (1 - ν) * 2 * D * m * j := by
  have hunit (v : Fin D × Bool) : dist (axisPoint none) (axisPoint (some v)) = 1 := by
    rcases v with ⟨i, e⟩
    cases e <;> simp [axisPoint]
  have hc (a : Fin A) :
      ∑ u, ((π a * (wires a u).width : ℕ) : ℝ) *
          dist (axisPoint (wires a u).left) (axisPoint (wires a u).right) ≤ (π a : ℝ) * budget := by
    simpa only [wireCost, Finset.mul_sum, Nat.cast_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left (hcost a) (Nat.cast_nonneg (π a))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦ hc a)
  rw [← Finset.sum_mul, ← Nat.cast_sum, hπ] at hsum
  simp only [Nat.cast_mul] at hsum
  unfold profileWireCost
  simp only [hunit, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith [mul_le_mul_of_nonneg_right hsave (Nat.cast_nonneg j)]

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ProfileShortening
section
/-! # Shortening with profiles from an exact sum of crossing networks

The finite set of term cables is reused at every power. The endpoints reorder their external
slots by the common selector. A cable of one term carries the strings of its consecutive
occurrences, ordered by their positions in the selected word.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

noncomputable section
open scoped BigOperators Classical

variable {F : Type*} [CommSemiring F] {D M A b j : ℕ} {budget : ℝ}

/-- Data assigned to all shared wires of one summand. -/
abbrev CrossingNetworkSum.Assignment (S : CrossingNetworkSum F D M A budget) (a : Fin A) :=
  (u : Fin (S.count a)) → BitString (S.wires a u).width

/-- At one vertex use its incident bits and the external data in the original word slot. -/
def profileEntry (S : CrossingNetworkSum F D M A budget)
    (x : Fin j → (v : AxisSite D) → AxisLeg M v)
    (a : Fin A) (i : Fin j) (s : S.Assignment a) (v : AxisSite D) : F :=
  S.tables a v (x i v) (fun u ↦ (S.wires a u).basisTerm (s u) v)

/-- Local contraction for a fixed histogram. The selectors have `j*b` bits each. For each wire
of summand `a`, the corresponding block in `z` has `π a` strings of that wire's width. -/
def profileContraction (S : CrossingNetworkSum F D M A budget)
    (code : Fin A ↪ BitString b) (π : Fin A → ℕ)
    (x : Fin j → (v : AxisSite D) → AxisLeg M v) : F :=
  ∑ z : (a : Fin A) → Fin (π a) → S.Assignment a,
    selectorBroadcast (profileCode (π := π) (j := j) code) fun v w ↦
      ∏ a, ∏ k, profileEntry S x a (w.occurrence a k).val (z a k) v

/-- The original multiplicities and external slots are preserved, in every characteristic. -/
theorem profileContraction_eq (S : CrossingNetworkSum F D M A budget)
    (code : Fin A ↪ BitString b) (π : Fin A → ℕ)
    (x : Fin j → (v : AxisSite D) → AxisLeg M v) :
    profileContraction S code π x =
      ∑ w : WordsOfContent (Fin j) (Fin A) π,
        ∏ i, network (S.wires (w.val i)) (S.tables (w.val i)) (x i) := by
  simp only [profileContraction, selectorBroadcast_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [network, Fintype.prod_sum]
  symm
  apply Fintype.sum_equiv (w.assignmentEquiv S.Assignment)
  intro s
  let entry (a : Fin A) (i : Fin j) (u : S.Assignment a) := ∏ v, profileEntry S x a i u v
  change ∏ i, entry (w.val i) i (s i) = _
  rw [w.contraction_prod_blocks entry]
  dsimp [entry]
  conv_lhs =>
    congr
    · skip
    · ext a
      rw [Finset.prod_comm]
  rw [Finset.prod_comm]

/-- A fixed one-copy identity and profile shortening at every power. The same local wiring rule
and finite sets of terminals and data cables work for every histogram, and all selector cables
are included in the relative saving. -/
def HasProfileShortening (F : Type*) [CommSemiring F] (D : ℕ) : Prop :=
    ∃ (m A b : ℕ) (budget ν : ℝ) (S : CrossingNetworkSum F D m A budget)
      (code : Fin A ↪ BitString b), 0 < m ∧ 0 < A ∧ 0 < ν ∧ ν < 1 ∧
      ∀ (j : ℕ) (π : Fin A → ℕ), ∑ a, π a = j →
        profileWireCost S.count S.wires π j b ≤ (1 - ν) * 2 * D * m * j ∧
        ∀ x : Fin j → (v : AxisSite D) → AxisLeg m v,
          profileContraction S code π x =
            ∑ w : WordsOfContent (Fin j) (Fin A) π,
              ∏ i, network (S.wires (w.val i)) (S.tables (w.val i)) (x i)

/-- The exact-identity case of the companion manuscript's shortening lemma. -/
theorem ShortenedCrossing.hasProfileShortening (h : ShortenedCrossing F D M)
    (hD : 2 ≤ D) (hM : 0 < M) : HasProfileShortening F D := by
  obtain ⟨m, A, b, budget, ν, hm, hA, hν, hν', hsave, ⟨code⟩, ⟨S⟩⟩ :=
    h.exists_profile_block (by omega) hM
  exact ⟨m, A, b, budget, ν, S, code, hm, hA, hν, hν', fun j π hπ ↦
    ⟨profileWireCost_le hπ S.cost_le hsave, profileContraction_eq S code π⟩⟩

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.MatrixPower
section
/-! # Tensor powers of rectangular matrix multiplication -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

private theorem matrixCoefficients_rankAtMost_reindex {F A B C A' B' C' : Type*}
    [Field F] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq A'] [DecidableEq B'] [DecidableEq C']
    (f : A' ≃ A) (g : B' ≃ B) (j : C' ≃ C) {r : ℕ}
    (h : Tensor.RankAtMost (Tensor.matrixCoefficients (K := F) A B C) r) :
    Tensor.RankAtMost (Tensor.matrixCoefficients (K := F) A' B' C') r := by
  have h' := h.pullback (Prod.map f g) (Prod.map g j) (Prod.map j f)
  convert h' using 1
  funext x y z
  simp [Tensor.pullback, Tensor.matrixCoefficients]

/-- The `k`-fold tensor power of a matrix multiplication tensor has the same rank
as the matrix multiplication tensor with each wire dimension raised to `k`. -/
theorem tensorRank_matrixTensor_power (F : Type*) [Field F] (a b c k : ℕ) :
    tensorRank (Tensor.power (matrixTensor F a b c) k) =
      tensorRank (matrixTensor F (a ^ k) (b ^ k) (c ^ k)) := by
  let e (n : ℕ) : (Fin k → Fin n) ≃ Fin (n ^ k) := Fintype.equivFinOfCardEq (by simp)
  apply le_antisymm <;> apply tensorRank_le_of_rankAtMost
  · have h := matrixCoefficients_rankAtMost_reindex (e c) (e a) (e b)
      (rankAtMost_tensorRank (matrixTensor F (a ^ k) (b ^ k) (c ^ k)))
    have h' := h.pullback
      (fun x : Fin k → Fin c × Fin a => (fun i => (x i).1, fun i => (x i).2))
      (fun y : Fin k → Fin a × Fin b => (fun i => (y i).1, fun i => (y i).2))
      (fun z : Fin k → Fin b × Fin c => (fun i => (z i).1, fun i => (z i).2))
    convert h' using 1
    funext x y z
    exact Tensor.matrixCoefficients_power k
      (fun i => (x i).1, fun i => (x i).2)
      (fun i => (y i).1, fun i => (y i).2)
      (fun i => (z i).1, fun i => (z i).2)
  · exact matrixCoefficients_rankAtMost_reindex (e c).symm (e a).symm (e b).symm
      (matrix_power_rankAtMost F k)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentHeight
section
/-! # The Student bound from the spine-ball price inequality

Conditioning on the Gaussian spine radius evaluates each expected positive
part. At the optimizing height the Laplace transform term cancels the price of
the load, and size-biasing the radius leaves a Student upper tail.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-- Expected increase of the support of the spine ball on adding a tip of height `a`. -/
def spineHinge (q : ℕ) (a : ℝ) : ℝ :=
  ∫ h : ℝ, chiDensity q h * ∫ z : ℝ, max (a * z - h) 0 ∂gaussianReal 0 1

/-- Evaluating the radial and normal integrals leaves an exponential moment
and a size-biased Gaussian upper tail. -/
theorem spineHinge_eq {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 < a) :
    spineHinge q a =
      (a * (Real.sqrt (2 * Real.pi))⁻¹) * (1 + a⁻¹ ^ 2) ^ (-(q : ℝ) / 2) -
      chiMean q * studentTail (q + 1) (Real.sqrt ((q : ℝ) + 1) / a) := by
  have hd : (Real.sqrt ((q : ℝ) + 1)) ≠ 0 := by positivity
  have hratio : Real.sqrt ((q : ℝ) + 1) / a / Real.sqrt (↑(q + 1 : ℕ)) = a⁻¹ := by
    push_cast
    field_simp
  have hp (h : ℝ) : chiDensity q h * (∫ z, max (a * z - h) 0 ∂gaussianReal 0 1) =
      a * (Real.sqrt (2 * Real.pi))⁻¹ * (chiDensity q h * Real.exp (-(a⁻¹ ^ 2 * h ^ 2) / 2)) -
        chiMean q * (chiDensity (q+1) h * normalTail (a⁻¹ * h)) := by
    rw [normalHinge_integral a h ha, mul_sub, ← mul_assoc (chiMean q), ← chiDensity_sizeBias hq,
      show h / a = a⁻¹ * h by ring, mul_pow]
    ring
  simp only [spineHinge, hp, studentTail, hratio]
  rw [integral_sub ((integrable_chiDensity_laplace hq (sq_nonneg a⁻¹)).const_mul _)
      ((integrable_chiDensity_mul_normalTail (Nat.succ_pos q) a⁻¹).const_mul _),
    integral_const_mul, integral_const_mul, integral_chiDensity_laplace hq (sq_nonneg a⁻¹)]

theorem spineHinge_nonneg {q : ℕ} (hq : 0 < q) (a : ℝ) : 0 ≤ spineHinge q a :=
  integral_nonneg fun h ↦ mul_nonneg (chiDensity_nonneg hq h)
    (integral_nonneg fun _ ↦ le_max_right _ _)

theorem tendsto_spineHinge_zero {q : ℕ} (hq : 0 < q) :
    Tendsto (spineHinge q) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun a : ℝ ↦ a * (Real.sqrt (2 * Real.pi))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousWithinAt_id (s := Ioi 0) (x := (0 : ℝ))).tendsto.mul_const
      (Real.sqrt (2 * Real.pi))⁻¹
  apply tendsto_const_nhds.squeeze' hlim (Eventually.of_forall (spineHinge_nonneg hq))
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hap : 0 < a := ha
  rw [spineHinge_eq hq hap]
  apply (sub_le_self _ (mul_nonneg (chiMean_pos hq).le (studentTail_nonneg _ _))).trans
  exact mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg a⁻¹]) (by have := Nat.cast_nonneg (α := ℝ) q; linarith))

/-- The finite Student tail test for nonnegative loads, deduced from the
spine-ball price inequality for all positive choices of tip heights. -/
theorem student_bound_of_spine_price {ι : Type*} [Fintype ι] {q : ℕ} (hq : 0 < q)
    {L : ℝ} (hL : 0 ≤ L) {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (hmL : ∀ i, m i ≤ L)
    (hprice : ∀ a : ι → ℝ, (∀ i, 0 < a i) →
      ∑ i, a i * m i ≤ L * Real.sqrt (2 * Real.pi) * (chiMean q + ∑ i, spineHinge q (a i))) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < m i),
      studentTail (q + 1) (Real.sqrt (((q : ℝ) + 1) * ((L / m i) ^ (2 / (q : ℝ)) - 1))) ≤ 1 := by
  classical
  obtain rfl | hL := hL.eq_or_lt
  · have hm0 (i : ι) : m i = 0 := le_antisymm (hmL i) (hm i)
    simp [hm0]
  let k := L * Real.sqrt (2 * Real.pi)
  have hk : 0 < k := by dsimp [k]; positivity
  apply student_bound_of_height (C := k * chiMean q) (cost := fun a ↦ k * spineHinge q a)
    (tailAtLoad := fun x ↦ studentTail (q + 1)
      (Real.sqrt (((q : ℝ) + 1) * ((L / x) ^ (2 / (q : ℝ)) - 1))))
    (mul_pos hk (chiMean_pos hq)) hL hm hmL
  · simpa only [mul_add, Finset.mul_sum, k] using hprice
  · simpa using (tendsto_spineHinge_zero hq).const_mul k
  · intro x hx hxL
    obtain ⟨a, ha, hcancel, hthreshold⟩ := exists_studentHeight hq hx hxL
    refine ⟨a, ha, ?_⟩
    rw [spineHinge_eq hq ha, hthreshold]
    have hid : k * (a * (Real.sqrt (2 * Real.pi))⁻¹ * (1 + a⁻¹ ^ 2) ^ (-(q : ℝ) / 2)) =
        a * x := by
      rw [← hcancel]
      calc
        _ = a * (L * (1 + a⁻¹ ^ 2) ^ (-(q : ℝ) / 2)) *
              (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) := by dsimp [k]; ring
        _ = _ := by rw [mul_inv_cancel₀ (by positivity), mul_one]
    rw [mul_sub k, hid]
    linarith only
  · apply (studentTail_continuous (Nat.succ_pos q)).continuousAt.comp_continuousWithinAt
    exact (continuousWithinAt_const.mul
      (((continuousWithinAt_const.div continuousWithinAt_id hL.ne').rpow_const
        (Or.inl (div_ne_zero hL.ne' hL.ne'))).sub continuousWithinAt_const)).sqrt

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpineRadial
section
/-! # The Student test for a Gaussian spine

The product integral for each tip separates into an expectation over the
spine radius and one over the independent normal page coordinate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- Express the spine-ball cost in terms of the chi mean and the radial hinge gains. -/
theorem spineBallExpectation_eq_radial {q : ℕ} (hE : Module.finrank ℝ E = q)
    (hq : 0 < q) (a : ι → ℝ) :
    spineBallExpectation E a = chiMean q + ∑ i, spineHinge q (a i) := by
  subst q
  have hr := integral_stdGaussian_norm_eq_chi_finrank E hq
  have hn : Integrable (fun w : E × ℝ ↦ ‖w.1‖) (spineGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).norm.comp_fst _
  have hz (i : ι) : Integrable (fun w : E × ℝ ↦ a i * w.2) (spineGaussian E) :=
    ((IsGaussian.integrable_id (μ := gaussianReal 0 1)).comp_snd _).const_mul (a i)
  unfold spineBallExpectation
  congr 1
  · rw [integral_fun_fst, probReal_univ, one_smul]
    exact (hr (fun h ↦ h)).trans (by simpa [mul_comm] using integral_mul_chiDensity hq)
  · apply Finset.sum_congr rfl
    intro i _
    have hi : Integrable (fun w : E × ℝ ↦ max (a i * w.2 - ‖w.1‖) 0) (spineGaussian E) :=
      ((hz i).sub hn).sup (integrable_const 0)
    rw [integral_prod _ hi]
    exact hr (fun h ↦ ∫ z : ℝ, max (a i * z - h) 0 ∂gaussianReal 0 1)

/-- Equation `eq:student-bound` follows from the Gaussian book price inequality in
any spine of the specified positive dimension. -/
theorem student_bound_of_spineBall {q : ℕ} (hE : Module.finrank ℝ E = q) (hq : 0 < q)
    {L : ℝ} (hL : 0 ≤ L) {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (hmL : ∀ i, m i ≤ L)
    (hprice : ∀ a : ι → ℝ, (∀ i, 0 < a i) →
      ∑ i, a i * m i ≤ L * Real.sqrt (2 * Real.pi) * spineBallExpectation E a) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < m i),
      studentTail (q + 1) (Real.sqrt (((q : ℝ) + 1) * ((L / m i) ^ (2 / (q : ℝ)) - 1))) ≤ 1 := by
  apply student_bound_of_spine_price hq hL hm hmL
  simpa only [spineBallExpectation_eq_radial hE hq] using hprice

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentQuotient
section
/-! # The finite-dimensional law of the coupled Student quotient -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open ProbabilityTheory MeasureTheory Filter
open scoped Topology

section

/-- The Gaussian vector forming the denominator of the Student quotient. -/
noncomputable def studentCoordinates (d : ℕ) (x : ℕ → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ x (i.val + 1))

/-- The denominator vector is a standard Gaussian independent of the numerator. -/
theorem studentCoordinates_hasLaw (d : ℕ) :
    HasLaw (fun x ↦ (studentCoordinates d x, x 0))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (gaussianReal 0 1)) gaussianSequence := by
  have hfin : MeasurePreserving (fun (x : ℕ → ℝ) (i : Fin (d + 1)) ↦ x i)
      gaussianSequence (Measure.pi (fun _ ↦ gaussianReal 0 1)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianSequence, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
      Measure.infinitePi_eq_pi]
  have heuc : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (Measure.pi (fun _ ↦ gaussianReal 0 1)) (stdGaussian _) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hsplit := (measurePreserving_piFinSuccAbove
    (α := fun _ : Fin (d + 1) ↦ ℝ) (fun _ ↦ gaussianReal 0 1) 0).comp hfin
  have hpair := ((heuc.prod (MeasurePreserving.id (gaussianReal 0 1))).comp
      (Measure.measurePreserving_swap.comp hsplit)).hasLaw
  convert hpair using 1
  funext x
  apply Prod.ext
  · ext i
    simp [studentCoordinates, Function.comp_def, MeasurableEquiv.piFinSuccAbove, Fin.tail]
  · rfl

theorem studentVariate_eq_norm (d : ℕ) (x : ℕ → ℝ) :
    studentVariate d x = Real.sqrt d * x 0 / ‖studentCoordinates d x‖ := by
  have hnorm : ‖studentCoordinates d x‖ ^ 2 = ∑ i ∈ Finset.range d, x (i + 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Fin.sum_univ_eq_sum_range]
    rfl
  rw [studentVariate, ← hnorm, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), div_div_eq_mul_div, mul_comm]

/-- The upper tail of the coupled quotient agrees exactly with its radial integral. -/
theorem studentVariate_tail_eq {d : ℕ} (hd : 0 < d) (s : ℝ) :
    gaussianSequence.real {x | s ≤ studentVariate d x} = studentTail d s := by
  simp_rw [studentVariate_eq_norm]
  exact ((studentCoordinates_hasLaw d).measureReal_eq
    (p := fun yz ↦ s ≤ Real.sqrt d * yz.2 / ‖yz.1‖)
    (measurableSet_le measurable_const (by fun_prop))).trans (gaussianRatio_tail hd s)

/-- The strict upper tail used in the manuscript has the same value.
Approach the threshold from above and use continuity of the radial tail. -/
theorem studentVariate_strictTail_eq {d : ℕ} (hd : 0 < d) (s : ℝ) :
    gaussianSequence.real {x | s < studentVariate d x} = studentTail d s := by
  let t (n : ℕ) := s + 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 s) := by
    simpa [t] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add s
  have hprob : Tendsto (fun n ↦ gaussianSequence {x | t n ≤ studentVariate d x}) atTop
      (𝓝 (gaussianSequence {x | s < studentVariate d x})) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
        (measurableSet_lt measurable_const (measurable_studentVariate d))
        (fun _ ↦ measurableSet_le measurable_const (measurable_studentVariate d))
    filter_upwards with x
    by_cases hx : s < studentVariate d x
    · filter_upwards [ht.eventually_lt tendsto_const_nhds hx] with n hn
      exact iff_of_true hn.le hx
    · apply Eventually.of_forall
      intro n
      have hst : s < t n := lt_add_of_pos_right s (by positivity)
      exact iff_of_false (not_le.mpr ((le_of_not_gt hx).trans_lt hst)) hx
  have htail : Tendsto (fun n ↦ gaussianSequence.real {x | t n ≤ studentVariate d x}) atTop
      (𝓝 (studentTail d s)) := by
    simp_rw [studentVariate_tail_eq hd]
    exact (studentTail_continuous hd).continuousAt.tendsto.comp ht
  exact tendsto_nhds_unique ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hprob) htail

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentLaw
section
/-! # Convergence of Student upper tails to the Gaussian upper tail

The denominator of the coupled Student quotient converges almost surely to one
by the strong law for squared normal coordinates. The standard normal law has
no atoms, so its upper tails are limits even when the thresholds vary.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

section

/-- Student laws converge weakly to the standard normal law. -/
theorem studentVariate_tendstoInDistribution :
    TendstoInDistribution studentVariate atTop id (fun _ ↦ gaussianSequence)
      (gaussianReal 0 1) := by
  have h := tendstoInDistribution_of_ae_tendsto (fun d ↦ (measurable_studentVariate d).aemeasurable)
    (measurable_pi_apply 0).aemeasurable studentVariate_tendsto
  refine ⟨h.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
  have hμ : (⟨gaussianSequence.map (fun x ↦ x 0), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 1).map id, inferInstance⟩ := by
    ext1
    simpa using gaussianSequence_map_zero
  rw [← hμ]
  exact h.tendsto

/-- Student upper tails converge at moving thresholds to the standard normal upper tail. -/
theorem studentTail_tendsto {s : ℕ → ℝ} {a : ℝ} (hs : Tendsto s atTop (𝓝 a)) :
    Tendsto (fun d ↦ studentTail d (s d)) atTop (𝓝 ((gaussianReal 0 1).real (Ioi a))) := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [measureReal_congr (Ioi_ae_eq_Ici (μ := gaussianReal 0 1))]
  apply (studentVariate_tail_tendsto hs).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  exact studentVariate_tail_eq hd (s d)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Dimension
section
/-! # From unbounded flat dimensions to the Gaussian rectangular test -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology

section

/-- The finite-dimensional sum of Student upper tails in the higher-flat theorem.
The variable `d` counts degrees of freedom. -/
def StudentBound (d : ℕ) (m : Fin 3 → ℝ) (L : ℝ) : Prop :=
  ∑ i ∈ Finset.univ.filter (fun i => 0 < m i),
    studentTail d (Real.sqrt ((d : ℝ) * ((L / m i) ^ (2 / ((d : ℝ) - 1)) - 1))) ≤ 1

/-- If the Student tests hold in arbitrarily large dimensions, the Gaussian
test holds. No common probability space for the different dimensions is required. -/
theorem gaussianBound_of_frequently_studentBound {m : Fin 3 → ℝ} {L : ℝ}
    (hmL : ∀ i, m i ≤ L) (h : ∃ᶠ d : ℕ in atTop, StudentBound d m L) :
    GaussianBound m L := by
  let s := Finset.univ.filter (fun i => 0 < m i)
  have hlim := tendsto_finsetSum s fun i hi =>
    studentTail_tendsto (tendsto_studentThreshold ((Finset.mem_filter.mp hi).2) (hmL i))
  exact le_of_tendsto_of_frequently hlim h

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentBook
section
/-! # The finite Student test in a spectral book

The Gaussian diagonal law on each Euclidean flat of the book bounds the
price denominator of three tips. A bound on their normalized tensor price
then yields the Student test at the incident loads.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped Classical NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The finite Student inequality from the flat diagonal law and the spectral
upper bound on the matrix multiplication price evaluated on the three tips. -/
theorem student_bound_of_page_law {q : ℕ} (hE : Module.finrank ℝ E = q) (hq : 0 < q)
    (δ : Finset (Book E) → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    (hflat : ∀ (e : Book.Lift E → Book E), Isometry e →
      ∀ (S : Finset (Book.Lift E)) (hS : S.Nonempty), δ (S.image e) = meanWidth S hS)
    {L : ℝ} {m : Fin 3 → ℝ} (hm : ∀ i, 0 ≤ m i) (hmL : ∀ i, m i ≤ L)
    (hprice : ∀ a : Fin 3 → ℝ≥0, (∀ i, 0 < a i) →
      ∑ i, (a i : ℝ) * m i ≤ L * δ (Finset.univ.image (fun i ↦ bookPoint i (a i) (0 : E)))) :
    StudentBound (q + 1) m L := by
  have hL := (hm 0).trans (hmL 0)
  have hp (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
      ∑ i, a i * m i ≤ L * Real.sqrt (2 * Real.pi) * spineBallExpectation E a := by
    let b : Fin 3 → ℝ≥0 := fun i ↦ ⟨a i, (ha i).le⟩
    have hb := hprice b (fun i ↦ ha i)
    refine hb.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (book_tips_le_spineBall δ hmono hsub hflat b) hL
  simpa only [StudentBound, Nat.cast_add_one, add_sub_cancel_right] using
    student_bound_of_spineBall hE hq hL hm hmL hp

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.AbsoluteTensorRank
section
/-! # Asymptotic rank over all fields of a characteristic

The polynomial equations expressing a decomposition over any field extension
have a solution over the algebraic closure. Combining this specialization
with finite-extension descent gives scalar invariance without an algebraicity
hypothesis, hence characteristic invariance for matrix multiplication tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

section

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable (K : Type*) [Field K] [Algebra F K] [IsAlgClosed K]

/-- Specialize a finite tuple to an algebraically closed field while preserving
all polynomial equalities over its ground field. -/
theorem exists_specialization {V : Type*} [Finite V] (a : V → E) :
    ∃ b : V → K, ∀ p : MvPolynomial V F, MvPolynomial.aeval a p = 0 →
      MvPolynomial.aeval b p = 0 := by
  let I := MvPolynomial.vanishingIdeal F {a}
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I (Ideal.IsPrime.ne_top (inferInstance : I.IsPrime))
  obtain ⟨b, hb⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hJ
  refine ⟨b, fun p hp ↦ (MvPolynomial.mem_vanishingIdeal_singleton_iff b p).mp ?_⟩
  rw [← hb]
  exact hIJ ((MvPolynomial.mem_vanishingIdeal_singleton_iff a p).mpr hp)

/-- A finite tensor defined over `F` admitting an exact rank decomposition over
`E` admits one of the same size over an algebraically closed `K` extending `F`. -/
theorem rankAtMost_of_extension_to_algClosed {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] {T : Tensor F X Y Z} {r : ℕ}
    (h : Tensor.RankAtMost (fun x y z ↦ algebraMap F E (T x y z)) r) :
    Tensor.RankAtMost (fun x y z ↦ algebraMap F K (T x y z)) r := by
  classical
  obtain ⟨A, B, C, habc⟩ := h
  let v : Fin r × (X ⊕ Y ⊕ Z) → E := fun p ↦ p.2.elim (A p.1) (Sum.elim (B p.1) (C p.1))
  obtain ⟨w, hw⟩ := exists_specialization (F := F) K v
  refine ⟨fun i x ↦ w (i, .inl x), fun i y ↦ w (i, .inr (.inl y)),
    fun i z ↦ w (i, .inr (.inr z)), ?_⟩
  funext x y z
  let p : MvPolynomial (Fin r × (X ⊕ Y ⊕ Z)) F := MvPolynomial.C (T x y z) - ∑ i,
    MvPolynomial.X (i, .inl x) * MvPolynomial.X (i, .inr (.inl y)) * MvPolynomial.X (i, .inr (.inr z))
  have hp : MvPolynomial.aeval v p = 0 := by
    simpa [p, v, Tensor.rankOne, sub_eq_zero] using congrFun (congrFun (congrFun habc x) y) z
  simpa [p, Tensor.rankOne, sub_eq_zero] using hw p hp

/-- A scalar extension of any transcendence degree preserves the asymptotic
rank of every finite three-tensor. -/
theorem asymptoticRank_map_eq {X Y Z : Type*} [Fintype X] [Fintype Y] [Finite Z]
    (T : Tensor F X Y Z) :
    asymptoticRank (fun x y z ↦ algebraMap F E (T x y z)) = asymptoticRank T := by
  apply le_antisymm (asymptoticRank_map_le T)
  rw [← asymptoticRank_map_eq_of_isAlgebraic (K := AlgebraicClosure F) T]
  apply le_ciInf
  intro n
  let U := fun x y z ↦ algebraMap F E (T x y z)
  let V := fun x y z ↦ algebraMap F (AlgebraicClosure F) (T x y z)
  have h : Tensor.RankAtMost (fun x y z ↦ algebraMap F E (Tensor.power T (n + 1) x y z))
      (tensorRank (Tensor.power U (n + 1))) := by
    rw [← power_scalarExtension (K := E)]
    exact rankAtMost_tensorRank _
  have hV := rankAtMost_of_extension_to_algClosed (AlgebraicClosure F) h
  have hle : tensorRank (Tensor.power V (n + 1)) ≤ tensorRank (Tensor.power U (n + 1)) := by
    apply tensorRank_le_of_rankAtMost
    rw [← power_scalarExtension (K := AlgebraicClosure F)] at hV
    exact hV
  apply (ciInf_le (f := fun k : ℕ ↦ (tensorRank (Tensor.power V (k+1)) : ℝ) ^ ((k+1:ℝ)⁻¹))
    ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩ n).trans
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) (by positivity)

/-- All fields extending `F` give the same asymptotic rank to the matrix tensor. -/
theorem asymptoticRank_matrixTensor_baseChange (F E : Type*) [Field F] [Field E] [Algebra F E]
    (a b c : ℕ) : asymptoticRank (matrixTensor E a b c) = asymptoticRank (matrixTensor F a b c) := by
  convert asymptoticRank_map_eq (E := E) (matrixTensor F a b c) using 2
  funext x y z
  simp only [matrixTensor, Tensor.matrixCoefficients]
  split <;> simp

/-- The rectangular matrix tensor's asymptotic rank depends only on the
characteristic, including characteristic zero. -/
theorem asymptoticRank_matrixTensor_eq_of_ringChar_eq (F E : Type*) [Field F] [Field E]
    (hchar : ringChar F = ringChar E) (a b c : ℕ) :
    asymptoticRank (matrixTensor F a b c) = asymptoticRank (matrixTensor E a b c) := by
  by_cases hzero : ringChar F = 0
  · let : CharZero F := (CharP.ringChar_zero_iff_CharZero F).mp hzero
    let : CharZero E := (CharP.ringChar_zero_iff_CharZero E).mp (hchar.symm.trans hzero)
    exact (asymptoticRank_matrixTensor_baseChange ℚ F a b c).trans
      (asymptoticRank_matrixTensor_baseChange ℚ E a b c).symm
  · let : Fact (ringChar F).Prime := ⟨(CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hzero⟩
    let : CharP E (ringChar F) := ringChar.eq_iff.mp hchar.symm
    let : Algebra (ZMod (ringChar F)) E := ZMod.algebra _ _
    let : Algebra (ZMod (ringChar F)) F := ZMod.algebra _ _
    exact (asymptoticRank_matrixTensor_baseChange (ZMod (ringChar F)) F a b c).trans
      (asymptoticRank_matrixTensor_baseChange (ZMod (ringChar F)) E a b c).symm

/-- The characteristic-wise comparison in the notation `CharP F p`, with `p = 0`
allowed. -/
theorem matrix_asymptoticRank_eq_of_charP (F G : Type*) [Field F] [Field G]
    (p : ℕ) [CharP F p] [CharP G p] (x y z : ℕ) :
    asymptoticRank (matrixTensor F x y z) = asymptoticRank (matrixTensor G x y z) :=
  asymptoticRank_matrixTensor_eq_of_ringChar_eq F G
    ((ringChar.eq_iff.mpr (inferInstance : CharP F p)).trans
      (ringChar.eq_iff.mpr (inferInstance : CharP G p)).symm) x y z

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SiteTensor.Split
section
/-! # Local restrictions for the two exterior factorizations

The background indices carry arbitrary coefficients and arbitrary placements.
The three additional indices of a child are the fresh mark, exterior column,
and exterior row in that order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace SiteTensor.Relocation

variable {I J Q H M : Type} {K : Type*} {A : I → Type}
variable [Fintype I] [Fintype J] [∀ i, Fintype (A i)]
variable [Fintype Q] [Fintype H] [Fintype M] [CommSemiring K]

/-- A coefficient array with one distinguished factor. -/
def marked (A : I → Type) [∀ i, Fintype (A i)] (Q : Type) [Fintype Q]
    (T : (∀ i, A i) → Q → K) : Raw (I ⊕ Unit) K where
  Leg := Sum.elim A (fun _ => Q)
  finiteLeg := fun k => by
    rcases k with i | _
    · exact inferInstanceAs (Fintype (A i))
    · exact inferInstanceAs (Fintype Q)
  coeff x := T (fun i => x (.inl i)) (x (.inr ()))

/-- A split coefficient array with independent mark, column, and row factors. -/
def split (A : I → Type) [∀ i, Fintype (A i)] (Q H : Type) [Fintype Q] [Fintype H]
    (S : (∀ i, A i) → Q → H → H → K) : Raw (I ⊕ Fin 3) K where
  Leg := Sum.elim A ![Q,H,H]
  finiteLeg := fun k => by
    rcases k with i | t
    · exact inferInstanceAs (Fintype (A i))
    · change Fintype (![Q,H,H] t)
      exact Fin.cases (motive := fun k => Fintype (![Q,H,H] k)) (inferInstanceAs (Fintype Q))
        (fun t => Fin.cases (motive := fun k => Fintype (![H,H] k)) (inferInstanceAs (Fintype H))
          (fun t => Fin.cases (motive := fun k => Fintype (![H] k)) (inferInstanceAs (Fintype H))
            (fun t => t.elim0) t) t) t
  coeff x := S (fun i => x (.inl i)) (x (.inr 0)) (x (.inr 1)) (x (.inr 2))

/-- Place just the marked factor, preserving all background sites. -/
def placeMark (σ : I → J) (p : J) : I ⊕ Unit → J := Sum.elim σ (fun _ => p)

/-- Place the marked factor and its exterior column and row. -/
def placeSplit (σ : I → J) (c a b : J) : I ⊕ Fin 3 → J := Sum.elim σ ![c,a,b]

/-- The first exterior factorization, in operator order DL. -/
def plusCoeff (T : (∀ i, A i) → Q → K) (L : Q → M → H → K) (D : Q → H → M → K)
    (x : ∀ i, A i) (i : Q) (α β : H) : K :=
  ∑ j, ∑ m, T x j * L i m α * D j β m

/-- The second exterior factorization, in operator order LD. -/
def minusCoeff (T : (∀ i, A i) → Q → K) (D : Q → M → H → K) (L : Q → H → M → K)
    (x : ∀ i, A i) (i : Q) (α β : H) : K :=
  ∑ j, ∑ m, T x j * D j m α * L i β m

/-- The wire supplying the common intermediate label for a local contraction. -/
def wire (K : Type*) (M : Type) [CommSemiring K] [Fintype M] (p q : J) : Raw J K :=
  (Raw.diagonal (Fin 2) K M).group ![p,q]

private def markTupleEquiv (A : I → Type) (Q : Type) :
    ((∀ i, A i) × Q) ≃ (∀ k : I ⊕ Unit, Sum.elim A (fun _ => Q) k) where
  toFun w k := match k with
    | .inl i => w.1 i
    | .inr _ => w.2
  invFun x := (fun i => x (.inl i), x (.inr ()))
  left_inv _ := rfl
  right_inv x := by funext k; rcases k with i | ⟨⟩ <;> rfl

/-- Two local matrices sharing a wire index, while all background indices are
copied at their own sites. This also permits the two matrices to act together. -/
theorem restricts_contraction (T : (∀ i, A i) → Q → K) (σ : I → J)
    (p q : J) (S : Raw J K) (readBg : ∀ i, S.Leg (σ i) → A i)
    (P : S.Leg p → M → K) (R : S.Leg q → Q → M → K)
    (hs : ∀ x, S.coeff x = ∑ j, ∑ m, T (fun i => readBg i (x (σ i))) j *
        P (x p) m * R (x q) j m) :
    S.Restricts (((marked A Q T).group (placeMark σ q)).mul (wire K M p q)) := by
  classical
  let U := (marked A Q T).group (placeMark σ q)
  let W := wire K M p q
  let V := U.mul W
  let E : (((∀ i, A i) × Q) × (Fin 2 → M)) ≃ (∀ k, V.Leg k) :=
    ((markTupleEquiv A Q).trans (groupIndexEquiv (placeMark σ q) (marked A Q T).Leg)).prodCongr
      (groupIndexEquiv ![p,q] (fun _ => M)) |>.trans
      (Equiv.arrowProdEquivProdArrow J U.Leg W.Leg).symm
  let ok (k : J) (x : S.Leg k) (y : V.Leg k) :=
    ∀ (i : I) (h : σ i = k), y.1 ⟨.inl i, h⟩ = readBg i (h ▸ x)
  let F (k : J) (x : S.Leg k) (y : V.Leg k) : K :=
    (if ok k x y then 1 else 0) *
      (if hp : p = k then P (hp ▸ x) (y.2 ⟨0,hp⟩) else 1) *
      (if hq : q = k then R (hq ▸ x) (y.1 ⟨.inr (),hq⟩) (y.2 ⟨1,hq⟩) else 1)
  refine ⟨F, fun x => ?_⟩
  rw [← E.sum_comp]
  let b (i : I) := readBg i (x (σ i))
  have term (s : ((∀ i, A i) × Q) × (Fin 2 → M)) :
      V.coeff (E s) * ∏ k, F k (x k) (E s k) =
        ∑ m : M, if s.1.1 = b ∧ s.2 = fun _ => m then
          T b s.1.2 * P (x p) m * R (x q) s.1.2 m else 0 := by
    have hok : (∀ k, ok k (x k) (E s k)) ↔ s.1.1 = b := by
      constructor
      · intro h
        exact funext fun i => h (σ i) i rfl
      · intro h k i hi
        subst k
        exact congrFun h i
    have hp : (∏ k, if hp : p = k then
        P (hp ▸ x k) ((E s k).2 ⟨0,hp⟩) else 1) = P (x p) (s.2 0) := by
      rw [Finset.prod_eq_single p]
      · simp only; rfl
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    have hq : (∏ k, if hq : q = k then
        R (hq ▸ x k) ((E s k).1 ⟨.inr (),hq⟩) ((E s k).2 ⟨1,hq⟩) else 1) =
        R (x q) s.1.2 (s.2 1) := by
      rw [Finset.prod_eq_single q]
      · simp only; rfl
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    have hcoeff : V.coeff (E s) = T s.1.1 s.1.2 * (∑ m : M, if s.2 = fun _ => m then 1 else 0) := by
      change _ * _ = _ * _
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      congr 1
    rw [hcoeff]
    change (T s.1.1 s.1.2 * (∑ m : M, if s.2 = fun _ => m then 1 else 0)) * _ = _
    have hbprod : (∏ k, if ok k (x k) (E s k) then (1 : K) else 0) =
        if s.1.1 = b then 1 else 0 := Fintype.prod_boole.trans (if_congr hok rfl rfl)
    simp only [F, Finset.prod_mul_distrib, hbprod, hp, hq]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hb : s.1.1 = b <;> by_cases hm : s.2 = fun _ => m <;>
      simp [hb, hm, mul_assoc]
  change S.coeff x = ∑ s, V.coeff (E s) * ∏ k, F k (x k) (E s k)
  simp_rw [term]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [hs]
  symm
  rw [Finset.sum_eq_single b]
  · simp [Finset.sum_comm (f := fun (z : Fin 2 → M) (m : M) => _), b]
  · intro a _ ha; simp [ha]
  · simp

/-- For DL the fresh mark and column meet at the first end, while the old
mark and row meet at the second end of the intermediate wire. -/
theorem plus_restricts_opposite (T : (∀ i, A i) → Q → K)
    (L : Q → M → H → K) (D : Q → H → M → K) (σ : I → J) (c b : J) :
    ((split A Q H (plusCoeff T L D)).group (placeSplit σ c c b)).Restricts
      (((marked A Q T).group (placeMark σ b)).mul (wire K M c b)) :=
  restricts_contraction T σ c b _ (fun i x => x ⟨.inl i, rfl⟩)
    (fun x m => L (x ⟨.inr 0,rfl⟩) m (x ⟨.inr 1,rfl⟩))
    (fun x j m => D j (x ⟨.inr 2,rfl⟩) m) (fun _ => rfl)

/-- For LD the fresh mark and row meet at the first end, and the old mark
and column meet at the second. -/
theorem minus_restricts_opposite (T : (∀ i, A i) → Q → K)
    (D : Q → M → H → K) (L : Q → H → M → K) (σ : I → J) (c a : J) :
    ((split A Q H (minusCoeff T D L)).group (placeSplit σ c a c)).Restricts
      (((marked A Q T).group (placeMark σ a)).mul (wire K M c a)) := by
  refine restricts_contraction T σ c a _ (fun i x => x ⟨.inl i, rfl⟩)
    (fun x m => L (x ⟨.inr 0,rfl⟩) (x ⟨.inr 2,rfl⟩) m)
    (fun x j m => D j m (x ⟨.inr 1,rfl⟩)) ?_
  intro x
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro m _
  exact mul_right_comm _ _ _

/-- Supplying the exterior column from an arbitrary third site. -/
theorem plus_restricts (T : (∀ i, A i) → Q → K)
    (L : Q → M → H → K) (D : Q → H → M → K) (σ : I → J) (c a b : J) :
    ((split A Q H (plusCoeff T L D)).group (placeSplit σ c a b)).Restricts
      ((((marked A Q T).group (placeMark σ b)).mul (wire K M c b)).mul (wire K H c a)) := by
  let S := split A Q H (plusCoeff T L D)
  have h := Raw.move_restricts_with_wire S (placeSplit σ c c b) (placeSplit σ c a b)
    (.inr 1) (by
      intro t ht
      rcases t with i | t
      · rfl
      · fin_cases t <;> first | rfl | exact (ht rfl).elim)
  exact restrict_trans h (Raw.mul_restricts (plus_restricts_opposite T L D σ c b) (restrict_refl _))

/-- Supplying the exterior row from an arbitrary third site. -/
theorem minus_restricts (T : (∀ i, A i) → Q → K)
    (D : Q → M → H → K) (L : Q → H → M → K) (σ : I → J) (c a b : J) :
    ((split A Q H (minusCoeff T D L)).group (placeSplit σ c a b)).Restricts
      ((((marked A Q T).group (placeMark σ a)).mul (wire K M c a)).mul (wire K H c b)) := by
  let S := split A Q H (minusCoeff T D L)
  have h := Raw.move_restricts_with_wire S (placeSplit σ c a c) (placeSplit σ c a b)
    (.inr 2) (by
      intro t ht
      rcases t with i | t
      · rfl
      · fin_cases t <;> first | rfl | exact (ht rfl).elim)
  exact restrict_trans h (Raw.mul_restricts (minus_restricts_opposite T D L σ c a) (restrict_refl _))

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SiteTensor.TensorGrouping
section
/-! # Grouping placed tensors on restriction classes

Even with unoccupied sites, grouping commutes with tensor products and is
monotone for restriction. Applied to a diagonal of arbitrary label dimension,
any normalized spectral point therefore evaluates a power of that dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section
open scoped NNReal

universe v u u' w
variable {I : Type u} {J : Type u'} {K : Type w} [Fintype I] [Fintype J] [CommSemiring K]

/-- Group local indices over the fibers of a placement at the level of tensor classes. -/
def groupClass (σ : I → J) : TensorClass.{v} I K → TensorClass.{max u v} J K :=
  Quotient.map (fun X => X.group σ) fun _ _ h =>
    ⟨Raw.group_restricts σ h.1, Raw.group_restricts σ h.2⟩

@[simp] theorem groupClass_ofRaw (σ : I → J) (X : Raw.{v} I K) :
    groupClass σ (ofRaw X) = ofRaw (X.group σ) := rfl

theorem groupClass_mono (σ : I → J) : Monotone (groupClass (K := K) σ) :=
  fun X Y => Quotient.inductionOn₂ X Y fun _ _ => Raw.group_restricts σ

/-- Arbitrary (possibly colliding) placements preserve products and the scalar unit. -/
def groupMulHom [Nonempty I] [Nonempty J] (σ : I → J) :
    TensorClass.{v} I K →* TensorClass.{max u v} J K where
  toFun := groupClass σ
  map_one' := ofRaw_eq_iff.mpr (Raw.group_one_equivalent σ)
  map_mul' X Y := Quotient.inductionOn₂ X Y fun x y =>
    ofRaw_eq_iff.mpr (Raw.group_mul_equivalent σ x y)

/-- Grouping along a surjection also preserves direct sums, because each grouped
site can distinguish the two uniform tags. -/
def groupRingHom [Nonempty I] [Nonempty J] (σ : I → J) (hs : Function.Surjective σ) :
    TensorClass.{v} I K →+* TensorClass.{max u v} J K where
  __ := groupMulHom σ
  map_zero' := ofRaw_eq_iff.mpr (Raw.group_zero_equivalent σ hs)
  map_add' X Y := Quotient.inductionOn₂ X Y fun x y =>
    ofRaw_eq_iff.mpr (Raw.group_add_equivalent σ hs x y)

/-- Pull back a normalized spectral point when sites have been identified. -/
def groupSpectralPoint [Nonempty I] [Nonempty J] (σ : I → J) (hs : Function.Surjective σ)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{max u v} J K → _ → Prop)) :
    normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop) := by
  let ψ := (normalizedSpectrum.toRingHom φ).comp (groupRingHom σ hs)
  exact ⟨ψ, ψ.map_zero, ψ.map_one, ψ.map_add, ψ.map_mul,
    fun x y h => φ.property.2.2.2.2 _ _ (groupClass_mono σ h)⟩

section Logarithms

variable {A B : Type} {F : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Field F]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} B F → _ → Prop))

/-- A grouped diagonal, including a wire with arbitrary endpoints, has log price
equal to its binary price times the base-two logarithm of its dimension. -/
theorem rawLogPrice_group_diagonal (σ : A → B) (c : ℝ) {α : Type} [Fintype α] [Nonempty α] :
    rawLogPrice φ c ((Raw.diagonal A F α).group σ) =
      rawLogPrice φ c ((Raw.diagonal A F (Fin 2)).group σ) * Real.logb 2 (Fintype.card α) := by
  let v : TensorClass.{0} A F →* ℝ≥0 := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (groupMulHom σ)
  have hv : ∀ {m n : ℕ}, 0 < m → m ≤ n → v m ≤ v n := by
    intro m n _ h
    apply φ.property.2.2.2.2
    apply groupClass_mono σ
    rw [← ofRaw_diagonal_fin_eq_natCast A F m, ← ofRaw_diagonal_fin_eq_natCast A F n]
    exact Raw.diagonal_restricts_of_embedding A F (Fin.castLEEmb h)
  have h := spectral_natCast_logb v hv (Fintype.card α) Fintype.card_pos
  have eval (β : Type) [Fintype β] : φ.val (ofRaw ((Raw.diagonal A F β).group σ)) =
      v (Fintype.card β : TensorClass.{0} A F) := by
    rw [← ofRaw_diagonal_eq_natCast A F β]
    rfl
  rw [rawLogPrice, rawLogPrice, eval α, eval (Fin 2), Fintype.card_fin, Nat.cast_ofNat, h, mul_assoc]

end Logarithms
end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.Fused.B0078x0
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.TangentApproximation
section
/-!
# Simultaneous realization of tangent-cone distances by rescaled configurations

Each finite configuration in the completed tangent cone can be approximated
at every sufficiently small scale from the sequence `1 / (n + 1)`. Directing
these configurations by finite sets of marked points and increasing precision
gives a single pointed blowup which realizes all the tangent distances.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Topology UniformSpace HyperbolicObstruction

variable {X : Type*} [MetricSpace X] (h : CATZero X) (o : X)

/-- Every sufficiently fine rescaling approximately realizes the distances of a
given finite family in the completed tangent cone, and preserves its basepoint. -/
theorem tangentCone_finite_approx (s : Finset (TangentCone h o)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ f : TangentCone h o → X, f (TangentCone.vertex h o) = o ∧
      ∀ p ∈ s, ∀ q ∈ s,
        dist (dist (f p) (f q) / TangentCone.shrink n) (dist p q) < ε := by
  classical
  let v := TangentCone.vertex h o
  choose a ha using fun p : TangentCone h o =>
    Completion.denseRange_coe.exists_dist_lt p (show 0 < ε / 4 by positivity)
  let r (p : TangentCone h o) : TangentRay h o := if p = v then TangentRay.vertex h o else a p
  have hclose (p : TangentCone h o) : dist p (r p : TangentCone h o) < ε / 4 := by
    by_cases hp : p = v
    · subst p
      simpa [r, v, TangentCone.vertex] using (show (0 : ℝ) < ε / 4 by positivity)
    · simpa [r, hp] using ha p
  have hev (p q : TangentCone h o) : ∀ᶠ n : ℕ in atTop,
      dist (TangentCone.approxDist h o (r p) (r q) n) (dist (r p) (r q)) < ε / 2 :=
    (Metric.tendsto_nhds.mp (TangentCone.approxDist_tendsto h o (r p) (r q)))
      (ε / 2) (by positivity)
  filter_upwards [(s.eventually_all).2 (fun p _ => (s.eventually_all).2 (fun q _ => hev p q))]
    with n hn
  refine ⟨fun p => TangentCone.atScale h o (TangentCone.shrink n) (r p), ?_, ?_⟩
  · dsimp only [TangentCone.atScale, r, v]
    simp [TangentRay.vertex, (CATZero.segment_spec h o o).1]
  · intro p hp q hq
    have hnear := dist_dist_dist_le p q (r p : TangentCone h o) (r q : TangentCone h o)
    rw [Completion.dist_eq, dist_comm (dist p q)] at hnear
    change dist (TangentCone.approxDist h o (r p) (r q) n) (dist p q) < ε
    exact (dist_triangle _ (dist (r p) (r q)) _).trans_lt
      (by linarith [hn p hp q hq, hclose p, hclose q])

/-- A single net of positive rescalings realizes every tangent distance. The
maps fix the vertex, so taking one point there gives the corresponding
convergence of the rescaled distances to the basepoint. -/
theorem tangentCone_pointed_approx :
    ∃ (scale : Finset (TangentCone h o) × ℕ → ℝ)
      (point : Finset (TangentCone h o) × ℕ → TangentCone h o → X),
      (∀ i, 0 < scale i) ∧ Tendsto scale atTop (𝓝[>] 0) ∧
      (∀ i, point i (TangentCone.vertex h o) = o) ∧
      ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i) atTop
        (𝓝 (dist p q)) := by
  classical
  let I := Finset (TangentCone h o) × ℕ
  have hx (i : I) : ∃ k : ℕ, i.2 ≤ k ∧ ∃ f : TangentCone h o → X,
      f (TangentCone.vertex h o) = o ∧ ∀ p ∈ i.1, ∀ q ∈ i.1,
        dist (dist (f p) (f q) / TangentCone.shrink k) (dist p q) < TangentCone.shrink i.2 :=
    ((eventually_ge_atTop i.2).and
      (tangentCone_finite_approx h o i.1 (TangentCone.shrink_pos i.2))).exists
  choose k hk f hf hdist using hx
  have hsnd : Tendsto (fun i : I => i.2) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    exact (eventually_ge_atTop ((∅, n) : I)).mono fun _ hi => hi.2
  refine ⟨fun i => TangentCone.shrink (k i), f, fun i => TangentCone.shrink_pos _,
    TangentCone.shrink_tendsto.comp (tendsto_atTop_mono hk hsnd), hf, ?_⟩
  intro p q
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hsmall := ((tendsto_nhds_of_tendsto_nhdsWithin TangentCone.shrink_tendsto).comp
    hsnd).eventually (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop (({p, q}, 0) : I), hsmall] with i hi he
  exact (hdist i p (hi.1 (by simp)) q (hi.1 (by simp))).trans he

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PriceLimit
section
/-!
# Joint limits of placement prices in a pointed rescaling

The transport bound for the price of a placed tensor controls its rescaled
value by the sum of the rescaled distances of the indices to a single site.
Thus one ultrafilter can be used for every placement and every tensor. The
transport bound and the zero price of a collapsed placement pass to the limit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Topology HyperbolicObstruction

/-- The limit along a common ultrafilter of the price of a placed tensor. -/
noncomputable def blowupPrice {I X Y A : Type*} (u : Ultrafilter I) (scale : I → ℝ)
    (point : I → Y → X) (price : (A → X) → ℝ) (x : A → Y) : ℝ :=
  limUnder (u : Filter I) (fun i => price (point i ∘ x) / scale i)

/-- The limit along a common ultrafilter of the price of a placed tensor. -/
noncomputable def blowupPriceFamily {I Y A : Type*} {X : I → Type*} (u : Ultrafilter I) (scale : I → ℝ)
    (point : ∀ i, Y → X i) (price : ∀ i, (A → X i) → ℝ) (x : A → Y) : ℝ :=
  limUnder (u : Filter I) (fun i => price i (point i ∘ x) / scale i)

/-- A price obeying the finite weighted transport bound has a limit at every
placement in a pointed blowup. In the spectral-space application the weight of
an index is the base-two logarithm of its local dimension. -/
theorem blowupPriceFamily_spec {I Y A : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] [PseudoMetricSpace Y]
    [Fintype A] (u : Ultrafilter I) (scale : I → ℝ) (hs : ∀ i, 0 < scale i)
    (point : ∀ i, Y → X i) (y₀ : Y)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter I) (𝓝 (dist p q)))
    (w : A → ℝ) (price : ∀ i, (A → X i) → ℝ)
    (hzero : ∀ i (p : X i), price i (fun _ => p) = 0)
    (htransport : ∀ i x y, dist (price i x) (price i y) ≤ ∑ a, dist (x a) (y a) * w a) :
    (∀ x : A → Y, Tendsto (fun i => price i (point i ∘ x) / scale i)
      (u : Filter I) (𝓝 (blowupPriceFamily u scale point price x))) ∧
    (∀ y : Y, blowupPriceFamily u scale point price (fun _ => y) = 0) ∧
    ∀ x y : A → Y, dist (blowupPriceFamily u scale point price x) (blowupPriceFamily u scale point price y)
      ≤ ∑ a, dist (x a) (y a) * w a := by
  let v (x : A → Y) (i : I) := price i (point i ∘ x) / scale i
  let cost (x y : A → Y) (i : I) := ∑ a, (dist (point i (x a)) (point i (y a)) / scale i) * w a
  have hcost (x y : A → Y) : Tendsto (cost x y) (u : Filter I) (𝓝 (∑ a, dist (x a) (y a) * w a)) :=
    tendsto_finsetSum _ (fun a _ => (hdist (x a) (y a)).mul_const (w a))
  have hle (x y : A → Y) (i : I) : dist (v x i) (v y i) ≤ cost x y i := by
    have hh := div_le_div_of_nonneg_right (htransport i (point i ∘ x) (point i ∘ y)) (hs i).le
    simp only [v, cost, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hs i)]
    simpa only [Real.dist_eq, Finset.sum_div, div_mul_eq_mul_div, Function.comp_apply] using hh
  have hconstant (y : Y) (i : I) : v (fun _ => y) i = 0 := by
    change price i (fun _ => point i y) / scale i = 0
    rw [hzero, zero_div]
  have hlim (x : A → Y) : Tendsto (v x) (u : Filter I) (𝓝 (blowupPriceFamily u scale point price x)) := by
    let c : A → Y := fun _ => y₀
    let B := (∑ a, dist (x a) (c a) * w a) + 1
    have hB : ∀ᶠ i in (u : Filter I), cost x c i < B :=
      (hcost x c).eventually (gt_mem_nhds (lt_add_one _))
    have hmem : Metric.closedBall (0 : ℝ) B ∈ u.map (v x) := by
      apply hB.mono
      intro i hi
      have h := hle x c i
      rw [show v c i = 0 from hconstant y₀ i] at h
      exact h.trans hi.le
    obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0 : ℝ) B).ultrafilter_le_nhds' _ hmem
    exact tendsto_nhds_limUnder ⟨a, ha⟩
  refine ⟨hlim, fun y => tendsto_nhds_unique (hlim _)
    (tendsto_const_nhds.congr fun i => (hconstant y i).symm), ?_⟩
  exact fun x y => le_of_tendsto_of_tendsto ((hlim x).dist (hlim y)) (hcost x y)
    (Eventually.of_forall (hle x y))

/-- A price obeying the finite weighted transport bound has a limit at every
placement in a pointed blowup. In the spectral-space application the weight of
an index is the base-two logarithm of its local dimension. -/
theorem blowupPrice_spec {I X Y A : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Fintype A] (u : Ultrafilter I) (scale : I → ℝ) (hs : ∀ i, 0 < scale i)
    (point : I → Y → X) (y₀ : Y)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter I) (𝓝 (dist p q)))
    (w : A → ℝ) (price : (A → X) → ℝ)
    (hzero : ∀ p : X, price (fun _ => p) = 0)
    (htransport : ∀ x y, dist (price x) (price y) ≤ ∑ a, dist (x a) (y a) * w a) :
    (∀ x : A → Y, Tendsto (fun i => price (point i ∘ x) / scale i)
      (u : Filter I) (𝓝 (blowupPrice u scale point price x))) ∧
    (∀ y : Y, blowupPrice u scale point price (fun _ => y) = 0) ∧
    ∀ x y : A → Y, dist (blowupPrice u scale point price x) (blowupPrice u scale point price y)
      ≤ ∑ a, dist (x a) (y a) * w a :=
  blowupPriceFamily_spec u scale hs point y₀ hdist w (fun _ => price)
    (fun _ => hzero) (fun _ => htransport)

/-- Compatibility of prices with grouping sites or inserting trivial slots
passes through a blowup along the same map of site labels. -/
theorem blowupPriceFamily_reindex {I Y A B : Type*} {X : I → Type*} (u : Ultrafilter I) (scale : I → ℝ)
    (point : ∀ i, Y → X i) (e : A → B) (P : ∀ i, (A → X i) → ℝ) (Q : ∀ i, (B → X i) → ℝ)
    (he : ∀ i (x : B → X i), P i (x ∘ e) = Q i x) (y : B → Y) :
    blowupPriceFamily u scale point P (y ∘ e) = blowupPriceFamily u scale point Q y := by
  unfold blowupPriceFamily
  congr 1
  funext i
  rw [← he i (point i ∘ y)]
  rfl

/-- A wire, whose price is the distance of its two endpoints, retains exactly
the distance of the limiting placement. -/
theorem blowupPriceFamily_wire {I Y : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] [PseudoMetricSpace Y]
    (u : Ultrafilter I) (scale : I → ℝ) (point : ∀ i, Y → X i)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter I) (𝓝 (dist p q))) (x : Fin 2 → Y) :
    blowupPriceFamily u scale point (fun i (z : Fin 2 → X i) => dist (z 0) (z 1)) x = dist (x 0) (x 1) :=
  (hdist (x 0) (x 1)).limUnder_eq

/-- On a fixed set of sites, joint convergence of tensor prices and their
common normalization gives a single spectral point for all the limiting
prices. Only tensors admitting a restriction to the unit need a log-price.
The limiting normalization may vanish. -/
theorem normalizedSpectralPrice_limit {I S R : Type*} [Semiring S]
    (restricts : S → S → Prop) (hrank : ∀ x, ∃ n : ℕ, restricts x n)
    (u : Ultrafilter I) (φ : I → normalizedSpectrum restricts) {c : I → ℝ} {d : ℝ}
    (hc : Tendsto c (u : Filter I) (𝓝 d)) (tensor : R → S) (hunit : ∀ t, restricts 1 (tensor t))
    (price : R → ℝ)
    (hprice : ∀ x, Tendsto (fun i => c i * Real.logb 2 ((φ i).val (tensor x) : ℝ))
      (u : Filter I) (𝓝 (price x))) :
    ∃ ψ : normalizedSpectrum restricts, ∀ x, price x = d * Real.logb 2 (ψ.val (tensor x) : ℝ) := by
  let : CompactSpace (normalizedSpectrum restricts) :=
    isCompact_iff_compactSpace.mp (isCompact_normalizedSpectrum restricts hrank)
  obtain ⟨ψ, _, hψ⟩ := isCompact_univ.ultrafilter_le_nhds' (u.map φ) (show Set.univ ∈ u.map φ from Filter.univ_mem)
  have hφ : Tendsto φ (u : Filter I) (𝓝 ψ) := hψ
  exact ⟨ψ, fun x => tendsto_nhds_unique (hprice x)
    (hc.mul (((continuous_log_price (hunit x)).tendsto ψ).comp hφ))⟩

/-- Finite sets of distinct limiting sites have distinct representatives
eventually, even when the maps approximating the entire cone are not injective. -/
theorem eventually_injOn_of_rescaled_dist {I Y : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] [MetricSpace Y]
    (l : Filter I) (scale : I → ℝ) (point : ∀ i, Y → X i)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      l (𝓝 (dist p q))) (s : Finset Y) :
    ∀ᶠ i in l, Set.InjOn (point i) s := by
  have hev (p q : Y) : ∀ᶠ i in l, point i p = point i q → p = q := by
    by_cases hpq : p = q
    · exact Eventually.of_forall fun _ _ => hpq
    · filter_upwards [(hdist p q).eventually (lt_mem_nhds (dist_pos.mpr hpq))] with i hi he
      simp [he] at hi
  filter_upwards [(s.eventually_all).2 fun p _ => (s.eventually_all).2 fun q _ => hev p q]
    with i hi
  exact fun p hp q hq => hi p hp q hq

/-- If the original prices on each placement of distinct sites admit a common
spectral point normalized by the binary full diagonal, the same is true after
rescaling and passing to the tangent limit. All tensors on the finite set of
sites use the same limiting spectral point. -/
theorem blowupPriceFamily_spectral {I Y A S R : Type*} {X : I → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MetricSpace Y] [Fintype A] [Semiring S]
    (restricts : S → S → Prop) (hrank : ∀ x, ∃ n : ℕ, restricts x n)
    (u : Ultrafilter I) (scale : I → ℝ) (point : ∀ i, Y → X i)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter I) (𝓝 (dist p q)))
    (tensor : R → S) (hunit : ∀ t, restricts 1 (tensor t))
    (δ : ∀ i, (A → X i) → ℝ) (price : R → ∀ i, (A → X i) → ℝ)
    (hnormal : ∀ i (x : A → X i), Function.Injective x → ∃ φ : normalizedSpectrum restricts,
      ∀ t, price t i x = δ i x * Real.logb 2 (φ.val (tensor t) : ℝ))
    (p : A → Y) (hp : Function.Injective p)
    (hδ : Tendsto (fun i => δ i (point i ∘ p) / scale i) (u : Filter I)
      (𝓝 (blowupPriceFamily u scale point δ p)))
    (hprice : ∀ t, Tendsto (fun i => price t i (point i ∘ p) / scale i)
      (u : Filter I) (𝓝 (blowupPriceFamily u scale point (price t) p))) :
    ∃ ψ : normalizedSpectrum restricts, ∀ t,
      blowupPriceFamily u scale point (price t) p = blowupPriceFamily u scale point δ p * Real.logb 2 (ψ.val (tensor t) : ℝ) := by
  classical
  let valid (i : I) (φ : normalizedSpectrum restricts) :=
    ∀ t, price t i (point i ∘ p) = δ i (point i ∘ p) * Real.logb 2 (φ.val (tensor t) : ℝ)
  have hvalid : ∀ᶠ i in (u : Filter I), ∃ φ, valid i φ := by
    filter_upwards [eventually_injOn_of_rescaled_dist (u : Filter I) scale point hdist
      (Finset.univ.image p)] with i hi
    apply hnormal
    intro a b he
    exact hp (hi (Finset.mem_image_of_mem p (Finset.mem_univ a))
      (Finset.mem_image_of_mem p (Finset.mem_univ b)) he)
  obtain ⟨_, φ₀, _⟩ := hvalid.exists
  let φ (i : I) := if h : ∃ φ, valid i φ then h.choose else φ₀
  have he : ∀ᶠ i in (u : Filter I), valid i (φ i) := hvalid.mono fun i hi => by
    simpa only [φ, dite_eq_left hi] using hi.choose_spec
  apply normalizedSpectralPrice_limit restricts hrank u φ hδ tensor hunit
  intro t
  apply (hprice t).congr'
  filter_upwards [he] with i hi
  rw [hi t]
  ring

/-- The scales and maps can be chosen once for all tensor prices on all finite
placements. The ultrafilter may be any refinement of the directed filter of
finite sets and precision indices. -/
theorem tangentCone_joint_price_limits {X : Type*} [MetricSpace X] (h : CATZero X) (o : X)
    (u : Ultrafilter (Finset (TangentCone h o) × ℕ)) (hu : (u : Filter (Finset (TangentCone h o) × ℕ)) ≤ atTop) :
    ∃ (scale : Finset (TangentCone h o) × ℕ → ℝ)
      (point : Finset (TangentCone h o) × ℕ → TangentCone h o → X),
      (∀ i, 0 < scale i) ∧ Tendsto scale (u : Filter (Finset (TangentCone h o) × ℕ)) (𝓝[>] 0) ∧
      (∀ i, point i (TangentCone.vertex h o) = o) ∧
      (∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
        (u : Filter (Finset (TangentCone h o) × ℕ)) (𝓝 (dist p q))) ∧
      ∀ (n : ℕ) (w : Fin n → ℝ) (price : (Fin n → X) → ℝ),
        (∀ p : X, price (fun _ => p) = 0) →
        (∀ x y, dist (price x) (price y) ≤ ∑ a, dist (x a) (y a) * w a) →
        ∀ x : Fin n → TangentCone h o, Tendsto (fun i => price (point i ∘ x) / scale i)
          (u : Filter (Finset (TangentCone h o) × ℕ)) (𝓝 (blowupPrice u scale point price x)) := by
  obtain ⟨scale, point, hs, hshrink, hv, hd⟩ := tangentCone_pointed_approx h o
  have hdist (p q) := (hd p q).mono_left hu
  refine ⟨scale, point, hs, hshrink.mono_left hu, hv, hdist, ?_⟩
  intro n w price hz ht
  exact (blowupPrice_spec u scale hs point (TangentCone.vertex h o) hdist w price hz ht).1

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PriceBlowup
section
/-!
# Spectral prices on metric blowups

All placed tensors on all finite site sets use one ultrafilter. A finite
placement of distinct sites stays injective eventually, so compactness of the
normalized spectrum in its original tensor semiring supplies its limiting
spectral point. The completed CAT(0) tangent cone is such a blowup.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SpectralPlacementPrices

open Filter Topology HyperbolicObstruction SiteTensor

variable {K X Y L : Type*} [Field K] [PseudoMetricSpace X] [MetricSpace Y]

/-- Spectral placement prices on a space whose distances are ultralimits of
rescaled distances in a family of spectral spaces. -/
def blowupFamily {Z : L → Type*} [∀ i, PseudoMetricSpace (Z i)]
    (H : ∀ i, SpectralPlacementPrices K (Z i))
    (u : Ultrafilter L) (scale : L → ℝ) (hs : ∀ i, 0 < scale i)
    (point : ∀ i, Y → Z i) (y₀ : Y)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter L) (𝓝 (dist p q))) :
    SpectralPlacementPrices K Y := by
  have spec {I : Type} [Fintype I] (T : Raw.{0} I K) :=
    blowupPriceFamily_spec u scale hs point y₀ hdist _ (fun i => (H i).price T)
      (fun i => (H i).collapsed T) (fun i => (H i).transport T)
  refine {
    price := fun T => blowupPriceFamily u scale point (fun i => (H i).price T)
    zero_tensor := ?_
    collapsed := fun T => (spec T).2.1
    group := fun T σ => blowupPriceFamily_reindex u scale point σ _ _ (fun i => (H i).group T σ)
    wire := ?_
    transport := fun T => (spec T).2.2
    dist_le_diagonal := ?_
    normalized := ?_ }
  · intro I _ T h x
    apply tendsto_nhds_unique ((spec T).1 x)
    simpa only [fun i => (H i).zero_tensor T h, zero_div] using
      (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto _ (u : Filter L) _)
  · intro x
    rw [show (fun i => (H i).price (Raw.diagonal (Fin 2) K (Fin 2))) =
        (fun i (y : Fin 2 → Z i) => dist (y 0) (y 1)) from
      funext fun i => funext (H i).wire]
    exact blowupPriceFamily_wire u scale point hdist x
  · intro I _ x a b
    apply le_of_tendsto_of_tendsto (hdist (x a) (x b)) ((spec _).1 x)
    exact Eventually.of_forall fun i => div_le_div_of_nonneg_right
      ((H i).dist_le_diagonal (point i ∘ x) a b) (hs i).le
  · intro I _ _ x
    let R := {T : Raw.{0} I K // T.coeff ≠ 0}
    obtain ⟨ψ, hψ⟩ := blowupPriceFamily_spectral (fun a b : TensorClass.{0} I K => a ≤ b) exists_le_natCast
      u scale point hdist (fun T : R => ofRaw T.val)
      (fun T => ofRaw_one_le_of_nonzero T.val T.prop)
      (fun i => (H i).price (Raw.diagonal I K (Fin 2))) (fun (T : R) i => (H i).price T.val)
      (fun i x hx => by
        obtain ⟨φ, hφ⟩ := (H i).normalized ⟨x, hx⟩
        exact ⟨φ, fun T => hφ T.val T.prop⟩)
      x x.injective ((spec _).1 x) (fun T => (spec T.val).1 x)
    exact ⟨ψ, fun T hT => hψ ⟨T, hT⟩⟩

/-- Representatives of a placement compute the price of its tensor in the
resulting spectral space, jointly along the given ultrafilter. -/
theorem tendsto_blowupFamily_price {Z : L → Type*} [∀ i, PseudoMetricSpace (Z i)]
    (H : ∀ i, SpectralPlacementPrices K (Z i)) (u : Ultrafilter L)
    (scale : L → ℝ) (hs : ∀ i, 0 < scale i) (point : ∀ i, Y → Z i) (y₀ : Y)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter L) (𝓝 (dist p q)))
    {A : Type} [Fintype A] (T : Raw.{0} A K) (p : A → Y) :
    Tendsto (fun i => (H i).price T (point i ∘ p) / scale i) (u : Filter L)
      (𝓝 ((blowupFamily H u scale hs point y₀ hdist).price T p)) :=
  (blowupPriceFamily_spec u scale hs point y₀ hdist _ (fun i => (H i).price T)
    (fun i => (H i).collapsed T) (fun i => (H i).transport T)).1 p

/-- Spectral placement prices on a space whose distances are ultralimits of
rescaled distances in a spectral space. -/
def blowup (H : SpectralPlacementPrices K X)
    (u : Ultrafilter L) (scale : L → ℝ) (hs : ∀ i, 0 < scale i)
    (point : L → Y → X) (y₀ : Y)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter L) (𝓝 (dist p q))) :
    SpectralPlacementPrices K Y :=
  blowupFamily (fun _ => H) u scale hs point y₀ hdist

/-- The completed metric tangent cone carries spectral prices over the original
field. Representatives are chosen jointly for all its points and independently
of the local tensor formats. -/
def tangentCone {Z : Type*} [MetricSpace Z] (H : SpectralPlacementPrices K Z)
    (h : CATZero Z) (o : Z) : SpectralPlacementPrices K (TangentCone h o) := by
  classical
  apply Classical.choice
  obtain ⟨s, f, hs, _, _, hd⟩ := tangentCone_pointed_approx h o
  let u := Ultrafilter.of (atTop : Filter (Finset (TangentCone h o) × ℕ))
  exact ⟨H.blowup u s hs f (TangentCone.vertex h o)
    (fun p q => (hd p q).mono_left (Ultrafilter.of_le _))⟩

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralUltralimit.GeodesicExtensionFilter
section
/-! # Spectral ultralimits over an arbitrary index set

To extend an infinite spectral space we index all finite sets of old sites,
so the index set of the pointed ultralimit need not be countable. A bounded
section represents a point; all distances and prices have the corresponding
ultrafilter limits. Exact midpoints pass to the limit coordinatewise.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SpectralUltralimit

open Filter Topology SiteTensor

variable {L : Type*} {K : Type*} [Field K]

/-- Uniformly bounded choices of a point in each pointed factor space. -/
structure Section (Z : L → Type*) [∀ i, MetricSpace (Z i)] (o : ∀ i, Z i) where
  val : ∀ i, Z i
  bound : ∃ R : ℝ, ∀ i, dist (o i) (val i) ≤ R

variable {Z : L → Type*} [∀ i, MetricSpace (Z i)] {o : ∀ i, Z i}

private theorem bound_dist (s t : Section Z o) :
    ∃ R : ℝ, ∀ i, dist (s.val i) (t.val i) ∈ Set.Icc 0 R := by
  obtain ⟨a, ha⟩ := s.bound
  obtain ⟨b, hb⟩ := t.bound
  exact ⟨a+b, fun i ↦ ⟨dist_nonneg, (dist_triangle _ (o i) _).trans
    (by rw [dist_comm (s.val i)]; exact add_le_add (ha i) (hb i))⟩⟩

theorem dist_limit (U : Ultrafilter L) (s t : Section Z o) :
    Tendsto (fun i ↦ dist (s.val i) (t.val i)) (U : Filter L)
      (𝓝 (limUnder (U : Filter L) (fun i ↦ dist (s.val i) (t.val i)))) := by
  obtain ⟨R,hR⟩ := bound_dist s t
  obtain ⟨_, _, h⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (fun i ↦ dist (s.val i) (t.val i)))
    (show Set.Icc (0 : ℝ) R ∈ U.map (fun i ↦ dist (s.val i) (t.val i)) from by
      change ∀ᶠ i in (U : Filter L), dist (s.val i) (t.val i) ∈ Set.Icc 0 R
      exact Eventually.of_forall hR)
  exact tendsto_nhds_limUnder ⟨_, h⟩

structure Germ (U : Ultrafilter L) (Z : L → Type*) [∀ i, MetricSpace (Z i)]
    (o : ∀ i, Z i) extends Section Z o

instance (U : Ultrafilter L) : PseudoMetricSpace (Germ U Z o) where
  dist s t := limUnder (U : Filter L) (fun i ↦ dist (s.val i) (t.val i))
  dist_self s := tendsto_nhds_unique (dist_limit U s.toSection s.toSection) (by simp)
  dist_comm s t := by simp only [dist_comm]
  dist_triangle s t z := le_of_tendsto_of_tendsto' (dist_limit U s.toSection z.toSection)
    ((dist_limit U s.toSection t.toSection).add (dist_limit U t.toSection z.toSection))
    (fun i ↦ dist_triangle _ _ _)

/-- The pointed metric ultralimit identifies bounded sections at zero
ultralimit distance. -/
def Space (U : Ultrafilter L) (Z : L → Type*) [∀ i, MetricSpace (Z i)] (o : ∀ i, Z i) : Type _ :=
  SeparationQuotient (Germ U Z o)

instance (U : Ultrafilter L) : MetricSpace (Space U Z o) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (Germ U Z o)))

/-- Canonical map from a bounded section to its metric ultralimit point. -/
def point (U : Ultrafilter L) (s : Section Z o) : Space U Z o :=
  SeparationQuotient.mk (⟨s⟩ : Germ U Z o)

theorem surj_point (U : Ultrafilter L) : Function.Surjective (point U (Z := Z) (o := o)) := by
  intro x
  obtain ⟨s, hs⟩ := SeparationQuotient.surjective_mk (X := Germ U Z o) x
  exact ⟨s.toSection, hs⟩

/-- Distances converge for every pair of representatives. -/
theorem tendsto_dist (U : Ultrafilter L) (s t : Section Z o) :
    Tendsto (fun i ↦ dist (s.val i) (t.val i)) (U : Filter L)
      (𝓝 (dist (point U s) (point U t))) :=
  dist_limit U s t

def rep (U : Ultrafilter L) (x : Space U Z o) : Section Z o := (surj_point U x).choose

private theorem point_rep (U : Ultrafilter L) (x : Space U Z o) : point U (rep U x) = x :=
  (surj_point U x).choose_spec

theorem rep_dist (U : Ultrafilter L) (x y : Space U Z o) :
    Tendsto (fun i ↦ dist ((rep U x).val i) ((rep U y).val i) / 1) (U : Filter L)
      (𝓝 (dist x y)) := by
  simpa only [div_one, point_rep] using tendsto_dist U (rep U x) (rep U y)

/-- The limiting spectral placement prices, over the original field. -/
def prices (U : Ultrafilter L) (H : ∀ i, SpectralPlacementPrices K (Z i)) (o : ∀ i, Z i) :
    SpectralPlacementPrices K (Space U Z o) :=
  SpectralPlacementPrices.blowupFamily H U (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    (fun i x ↦ (rep U x).val i) (point U ⟨o, 0, fun _ ↦ (dist_self _).le⟩) (rep_dist U)

/-- Every finite placed price converges, independently of the chosen representatives. -/
theorem tendsto_price (U : Ultrafilter L) (H : ∀ i, SpectralPlacementPrices K (Z i))
    {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → Section Z o) :
    Tendsto (fun i ↦ (H i).price T (fun j ↦ (p j).val i)) (U : Filter L)
      (𝓝 ((prices U H o).price T (point U ∘ p))) := by
  let v := point U ∘ p
  have hv := SpectralPlacementPrices.tendsto_blowupFamily_price H U (fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) (fun i x ↦ (rep U x).val i)
    (point U ⟨o, 0, fun _ ↦ (dist_self _).le⟩) (rep_dist U) T v
  simp only [div_one] at hv
  have d (j : I) : Tendsto (fun i ↦ dist ((p j).val i) ((rep U (v j)).val i)) (U : Filter L)
      (𝓝 0) := by
    simpa only [point_rep, v, Function.comp_apply, dist_self] using
      tendsto_dist U (p j) (rep U (v j))
  have hcost := tendsto_finsetSum Finset.univ (fun j _ ↦ (d j).mul_const
    (Real.logb 2 (Fintype.card (T.Leg j))))
  simp only [zero_mul, Finset.sum_const_zero] at hcost
  apply hv.congr_dist
  simp only [dist_comm ((H _).price T ((fun x ↦ (rep U x).val _) ∘ v))]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    (Eventually.of_forall fun i ↦ (H i).transport T (fun j ↦ (p j).val i)
      (fun j ↦ (rep U (v j)).val i)) hcost

/-- A coordinatewise choice of exact midpoints gives an exact midpoint in the limit. -/
theorem exists_midpoints (U : Ultrafilter L) (o : ∀ i, Z i)
    (hm : ∀ i (a b : Z i), ∃ m, IsWireMidpoint a b m) :
    ∀ a b : Space U Z o, ∃ m, IsWireMidpoint a b m := by
  rintro a b
  obtain ⟨s, rfl⟩ := surj_point U a
  obtain ⟨t, rfl⟩ := surj_point U b
  choose mid hmid using fun i ↦ hm i (s.val i) (t.val i)
  obtain ⟨R,hR⟩ := s.bound
  obtain ⟨D,hD⟩ := bound_dist s t
  let m : Section Z o := ⟨mid, R + D / 2, fun i ↦ by
    have h := dist_triangle (o i) (s.val i) (mid i)
    rw [(hmid i).1] at h
    linarith [hR i, (hD i).2]⟩
  exact ⟨point U m, tendsto_nhds_unique (tendsto_dist U s m)
    (((tendsto_dist U s t).div_const 2).congr (fun i ↦ (hmid i).1.symm)),
    tendsto_nhds_unique (tendsto_dist U t m)
      (((tendsto_dist U s t).div_const 2).congr (fun i ↦ (hmid i).2.symm))⟩

end SpectralUltralimit

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0120
section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

-- SOURCE OAI.LinearAlgebra.SpectralBooks.Circuit
section
/-! # From formal scalar circuits to tensor rank

At a product gate only two new products of linear forms enter the bidegree
`(1,1)` component. We maintain one shared list of these products across *all*
registers, so fan-out and multiple matrix entries incur no additional cost.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Foundation MvPolynomial
open scoped BigOperators
noncomputable section

variable {F A B I R : Type*} [Field F]

/-- Number of scalar multiplication gates. Register loads, additions and
subtractions contribute zero. -/
def multiplicationCount : {r : ℕ} → Program F I r → ℕ
  | _, .nil => 0
  | _, .step p (.mul _ _) => multiplicationCount p + 1
  | _, .step p _ => multiplicationCount p

omit [Field F] in
theorem multiplicationCount_le_cost {r : ℕ} (p : Program F I r) :
    multiplicationCount p ≤ p.cost := by
  induction p with
  | nil => rfl
  | step p g ih => cases g <;> simp [multiplicationCount, Gate.cost] <;> omega

abbrev InputPoly (F A B : Type*) [Field F] := MvPolynomial (A ⊕ B) F

/-- The coefficient of the squarefree monomial indexed by a left and a right input. -/
def mixedPart (p : InputPoly F A B) (x : A) (y : B) : F :=
  constantCoeff (pderiv (Sum.inr y) (pderiv (Sum.inl x) p))

private def leftPart (p : InputPoly F A B) (x : A) : F :=
  constantCoeff (pderiv (Sum.inl x) p)

private def rightPart (p : InputPoly F A B) (y : B) : F :=
  constantCoeff (pderiv (Sum.inr y) p)

private theorem mixedPart_mul (p q : InputPoly F A B) (x : A) (y : B) :
    mixedPart (p * q) x y =
      constantCoeff q * mixedPart p x y + constantCoeff p * mixedPart q x y +
        leftPart p x * rightPart q y + leftPart q x * rightPart p y := by
  simp only [mixedPart, leftPart, rightPart, pderiv_mul, map_add, map_mul]
  ring

private theorem mixedPart_X (s : A ⊕ B) (x : A) (y : B) :
    mixedPart (X s : InputPoly F A B) x y = 0 := by
  classical
  by_cases h : s = Sum.inl x
  · subst s
    simp [mixedPart]
  · simp [mixedPart, pderiv_X_of_ne h]

/-- A common collection of products can be linearly recombined to give this register. -/
private def InProductSpan {r : ℕ} (a : Fin r → A → F) (b : Fin r → B → F)
    (p : InputPoly F A B) : Prop :=
  ∃ c : Fin r → F, ∀ x y, mixedPart p x y = ∑ t, a t x * b t y * c t

private theorem inProductSpan_add {r : ℕ} {a : Fin r → A → F} {b : Fin r → B → F}
    {p q : InputPoly F A B} (hp : InProductSpan a b p) (hq : InProductSpan a b q) :
    InProductSpan a b (p + q) := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨d, hd⟩ := hq
  refine ⟨c + d, fun x y => ?_⟩
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ← hc, ← hd, mixedPart, map_add]

private theorem inProductSpan_sub {r : ℕ} {a : Fin r → A → F} {b : Fin r → B → F}
    {p q : InputPoly F A B} (hp : InProductSpan a b p) (hq : InProductSpan a b q) :
    InProductSpan a b (p - q) := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨d, hd⟩ := hq
  refine ⟨c - d, fun x y => ?_⟩
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← hc, ← hd, mixedPart, map_sub]

private theorem inProductSpan_insert {r : ℕ} {a : Fin r → A → F} {b : Fin r → B → F}
    {p : InputPoly F A B} (hp : InProductSpan a b p) (u : A → F) (v : B → F) :
    InProductSpan (Fin.cons u a) (Fin.cons v b) p := by
  obtain ⟨c, hc⟩ := hp
  refine ⟨Fin.cons 0 c, fun x y => ?_⟩
  simp [Fin.sum_univ_succ, hc]

private theorem inProductSpan_mul {r : ℕ} {a : Fin r → A → F} {b : Fin r → B → F}
    {p q : InputPoly F A B} (hp : InProductSpan a b p) (hq : InProductSpan a b q) :
    InProductSpan (Fin.cons (leftPart p) (Fin.cons (leftPart q) a))
      (Fin.cons (rightPart q) (Fin.cons (rightPart p) b)) (p * q) := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨d, hd⟩ := hq
  refine ⟨Fin.cons 1 (Fin.cons 1 (fun t => constantCoeff q * c t + constantCoeff p * d t)),
    fun x y => ?_⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_one, mixedPart_mul,
    hc, hd, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  ring_nf

private theorem registerProducts {r : ℕ} (p : Program F (A ⊕ B) r) :
    ∃ (a : Fin (2 * multiplicationCount p) → A → F) (b : Fin (2 * multiplicationCount p) → B → F),
      ∀ i, InProductSpan a b (registerPolynomial p i) := by
  induction p with
  | nil => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0⟩
  | step p g ih =>
    obtain ⟨a, b, hab⟩ := ih
    cases g with
    | constant z =>
      refine ⟨a, b, Fin.cases ?_ hab⟩
      refine ⟨0, fun x y => ?_⟩
      simp [gatePolynomial, mixedPart]
    | input s =>
      refine ⟨a, b, Fin.cases ?_ hab⟩
      refine ⟨0, fun x y => ?_⟩
      simp [gatePolynomial, mixedPart_X]
    | add i j => exact ⟨a, b, Fin.cases (inProductSpan_add (hab i) (hab j)) hab⟩
    | sub i j => exact ⟨a, b, Fin.cases (inProductSpan_sub (hab i) (hab j)) hab⟩
    | mul i j =>
      simp only [multiplicationCount]
      refine ⟨_, _, Fin.cases (inProductSpan_mul (hab i) (hab j)) (fun k => ?_)⟩
      exact inProductSpan_insert (inProductSpan_insert (hab k) _ _) _ _

private theorem matrixEntry_mixedPart {a b c : ℕ} (i : Fin a) (k : Fin c)
    (x : Fin a × Fin b) (y : Fin b × Fin c) :
    mixedPart (∑ j : Fin b, X (Sum.inl (i,j)) * X (Sum.inr (j,k)) : InputPoly F _ _) x y =
      matrixTensor F b c a x y (k, i) := by
  classical
  rcases x with ⟨u, v⟩
  rcases y with ⟨w, z⟩
  simp [mixedPart, map_sum, pderiv_X, Pi.single_apply, apply_ite,
    Tensor.matrixCoefficients, Prod.ext_iff, ite_and, eq_comm]
  split_ifs <;> simp_all

/-- A formal division-free rectangular matrix multiplication circuit with `s`
products gives an exact rank decomposition with at most `2s` simple tensors. -/
theorem matrixTensor_rank_le_twice_multiplicationCount {a b c : ℕ} {P : MatrixAlgorithm F a b c}
    (h : FormalCorrect P) : tensorRank (matrixTensor F b c a) ≤ 2 * multiplicationCount P.program := by
  classical
  obtain ⟨u, v, huv⟩ := registerProducts P.program
  choose w hw using huv
  apply tensorRank_le_of_rankAtMost
  refine ⟨u, v, fun t z => w (P.output z.2 z.1) t, ?_⟩
  funext x y z
  rw [← matrixEntry_mixedPart, ← h z.2 z.1]
  exact hw _ _ _

/-- The total number of operations also bounds the rank, with the same factor two. -/
theorem matrixTensor_rank_le_twice_cost {a b c : ℕ} {P : MatrixAlgorithm F a b c}
    (h : FormalCorrect P) : tensorRank (matrixTensor F b c a) ≤ 2 * P.cost :=
  (matrixTensor_rank_le_twice_multiplicationCount h).trans
    (Nat.mul_le_mul_left 2 (multiplicationCount_le_cost _))

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ArithmeticExponent
section
/-! # Rectangular arithmetic exponents over a field

The wire order is (12,23,31), so the product has dimensions
`(n31 × n12) × (n12 × n23)`. Correctness means polynomial identity over
the ground field, including when that field is finite.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Arithmetic

noncomputable section

/-- Admissible exponents for the rounded rectangular formats, with positive slack. -/
def FormalAdmissibleExponent (F : Type*) [Field F] (w12 w23 w31 τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ P : MatrixAlgorithm F (wireDimension N w31) (wireDimension N w12) (wireDimension N w23),
      FormalCorrect P ∧ (P.cost : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)

/-- The arithmetic exponent in base size `N` at three prescribed wire weights. -/
def formalOmega (F : Type*) [Field F] (w12 w23 w31 : ℝ) : ℝ :=
  sInf {τ : ℝ | FormalAdmissibleExponent F w12 w23 w31 τ}

/-- The entrywise algorithm gives an admissible exponent in every weighted format. -/
theorem formalAdmissibleExponent_naive (F : Type*) [Field F] {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) :
    FormalAdmissibleExponent F w12 w23 w31 (w12 + w23 + w31) := by
  intro ε hε
  refine ⟨16, by norm_num, ?_⟩
  intro N hN
  refine ⟨Arithmetic.naiveAlgorithm _ _ _, formalCorrect_naiveAlgorithm F _ _ _, ?_⟩
  rw [Arithmetic.naiveAlgorithm_cost]
  push_cast
  have h : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  calc
    _ ≤ 2 * (2 * (N : ℝ) ^ w31) * (2 * (N : ℝ) ^ w12) * (2 * (N : ℝ) ^ w23) := by
      gcongr <;> apply wireDimension_le hN <;> assumption
    _ = 16 * (N : ℝ) ^ (w12 + w23 + w31) := by
      rw [Real.rpow_add (zero_lt_one.trans_le h), Real.rpow_add (zero_lt_one.trans_le h)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h (le_add_of_nonneg_right hε.le)) (by norm_num)

/-- Positive slack allows the infimum itself as an admissible exponent. -/
theorem formalOmega_admissible (F : Type*) [Field F] {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) :
    FormalAdmissibleExponent F w12 w23 w31 (formalOmega F w12 w23 w31) := by
  intro ε hε
  let S := {τ : ℝ | FormalAdmissibleExponent F w12 w23 w31 τ}
  have hS : S.Nonempty := ⟨_, formalAdmissibleExponent_naive F h12 h23 h31⟩
  obtain ⟨τ, hτ, hclose⟩ := exists_lt_of_csInf_lt hS
    (lt_add_of_pos_right (sInf S) (half_pos hε))
  obtain ⟨C, hC, hbound⟩ := hτ (ε / 2) (half_pos hε)
  refine ⟨C, hC, fun N hN => ?_⟩
  obtain ⟨P, hP, hcost⟩ := hbound N hN
  refine ⟨P, hP, hcost.trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
  change τ + ε / 2 ≤ sInf S + ε
  linarith

/-- A formal arithmetic cost bound also controls ordinary rank in each rounded format. -/
theorem FormalAdmissibleExponent.rank_growth {F : Type*} [Field F] {w12 w23 w31 τ : ℝ}
    (hτ : FormalAdmissibleExponent F w12 w23 w31 τ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (tensorRank (matrixTensor F (wireDimension N w12) (wireDimension N w23)
        (wireDimension N w31)) : ℝ) ≤ C * (N : ℝ) ^ (τ + ε) := by
  obtain ⟨C, hC, hc⟩ := hτ ε hε
  refine ⟨2 * C, by positivity, ?_⟩
  intro N hN
  obtain ⟨P, hP, hcost⟩ := hc N hN
  calc
    _ ≤ (2 : ℝ) * P.cost := by exact_mod_cast matrixTensor_rank_le_twice_cost hP
    _ ≤ 2 * (C * (N : ℝ) ^ (τ + ε)) := by linarith only [hcost]
    _ = _ := by ring

theorem matrixTensor_rank_pos (F : Type*) [Field F] {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 0 < tensorRank (matrixTensor F x y z) :=
  (Nat.mul_pos hz hx).trans_le ((le_max_left _ _).trans (matrix_flattening_le_tensorRank F hx hy hz))

/-- Each logarithmic site load is a lower bound on the ordinary log-rank. -/
theorem matrix_load_le_log_tensorRank (F : Type*) [Field F] {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (i : Fin 3) :
    loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z) i ≤
      Real.logb 2 (tensorRank (matrixTensor F x y z)) := by
  let r := tensorRank (matrixTensor F x y z)
  have hlog {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hprod : a * b ≤ r) :
      Real.logb 2 a + Real.logb 2 b ≤ Real.logb 2 r := by
    rw [← Real.logb_mul (by positivity : (a : ℝ) ≠ 0) (by positivity : (b : ℝ) ≠ 0)]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast hprod
  obtain ⟨h₁, h₂, h₃⟩ := (max_le_iff.mp (matrix_flattening_le_tensorRank F hx hy hz)).imp_right
    max_le_iff.mp
  fin_cases i
  · exact hlog hz hx h₁
  · exact hlog hx hy h₂
  · exact hlog hy hz h₃

/-- Every formal rectangular arithmetic exponent dominates each local dimension exponent. -/
theorem FormalAdmissibleExponent.load_le {F : Type*} [Field F] {w12 w23 w31 τ : ℝ}
    (hτ : FormalAdmissibleExponent F w12 w23 w31 τ) (i : Fin 3) : loads w12 w23 w31 i ≤ τ := by
  apply le_of_dyadic_log_bound
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hτ.rank_growth ε hε
  refine ⟨C, hC, fun k => ?_⟩
  have hdim (w : ℝ) := wireDimension_pos (N := 2 ^ k) (by positivity) w
  apply (dyadic_load_le k _ _ _ i).trans
  apply (matrix_load_le_log_tensorRank F (hdim w12) (hdim w23) (hdim w31) i).trans
  exact Real.logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast matrixTensor_rank_pos F (hdim w12) (hdim w23) (hdim w31))
    (hbound _ (Nat.one_le_pow _ _ (by decide)))

theorem load_le_formalOmega (F : Type*) [Field F] {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) (i : Fin 3) :
    loads w12 w23 w31 i ≤ formalOmega F w12 w23 w31 :=
  (formalOmega_admissible F h12 h23 h31).load_le i

@[simp] theorem unit_weight_loads : loads 1 1 1 = fun _ => 2 := by
  funext i
  fin_cases i <;> norm_num [loads]

private theorem loads_nonnegative {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ∀ i, 0 ≤ loads u v w i := by
  intro i
  fin_cases i <;> dsimp [loads] <;> positivity

section RankBound

variable {F : Type*} [Field F]
variable (hfinite : ∀ (x y z : ℕ), 0 < x → 0 < y → 0 < z →
  RadicalTest (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
    (Real.logb 2 (tensorRank (matrixTensor F x y z))))

include hfinite

private theorem heightTest_of_matrix_rank_growth {w12 w23 w31 τ : ℝ}
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (tensorRank (matrixTensor F (wireDimension N w12) (wireDimension N w23)
        (wireDimension N w31)) : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)) :
    HeightTest (loads w12 w23 w31) τ := by
  apply heightTest_of_polynomial_bound
  intro ε hε
  obtain ⟨C, hC, hc⟩ := hgrowth ε hε
  refine ⟨C, hC, ?_⟩
  intro N hN
  have hdim (w : ℝ) := wireDimension_pos (N := N) (by omega) w
  have hlog (w : ℝ) : 0 ≤ Real.logb 2 (wireDimension N w) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hdim w)
  have htest := (hfinite _ _ _ (hdim w12) (hdim w23) (hdim w31)).heightTest
    (loads_nonnegative (hlog _) (hlog _) (hlog _))
  apply htest.mono
  exact Real.logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast matrixTensor_rank_pos F (hdim w12) (hdim w23) (hdim w31)) (hc N hN)

/-- Take the infimum over all polynomial growth bounds supplied by a circuit model.
The rank may be measured over a common extension of its field of constants. -/
theorem radicalTest_sInf_of_matrix_rank_growth {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) {S : Set ℝ} (hS : S.Nonempty)
    (hgrowth : ∀ τ ∈ S, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (tensorRank (matrixTensor F (wireDimension N w12) (wireDimension N w23)
        (wireDimension N w31)) : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)) :
    RadicalTest (loads w12 w23 w31) (sInf S) :=
  (heightTest_sInf hS fun τ hτ => heightTest_of_matrix_rank_growth hfinite (hgrowth τ hτ)).radicalTest
    (loads_nonnegative h12 h23 h31)

/-- The finite ordinary-rank inequality gives the rectangular arithmetic exponent inequality. -/
theorem formalOmega_radicalTest_of_rank_bound {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) :
    RadicalTest (loads w12 w23 w31) (formalOmega F w12 w23 w31) := by
  apply radicalTest_sInf_of_matrix_rank_growth hfinite h12 h23 h31
    (S := {τ | FormalAdmissibleExponent F w12 w23 w31 τ}) ⟨_, formalAdmissibleExponent_naive F h12 h23 h31⟩
  exact fun _ hτ => hτ.rank_growth

/-- The square exponent consequence of the finite ordinary-rank inequality. -/
theorem formalOmega_square_lower_bound_of_rank_bound :
    3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 := by
  apply square_lower_bound
  simpa only [unit_weight_loads] using formalOmega_radicalTest_of_rank_bound hfinite
    (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)

end RankBound
end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.RationalDerivative
section
/-! # Formal partial derivatives at the generic input

The dual-number substitution sending a polynomial to its value and one formal
partial derivative extends to the rational function field. Every nonzero
polynomial has invertible constant component there. This lets us extract the two
cross products of a quotient gate simultaneously for all input coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open MvPolynomial
open scoped nonZeroDivisors BigOperators

variable {F I A B : Type*} [Field F]

abbrev K (F I : Type*) [Field F] := FractionRing (MvPolynomial I F)

def polynomialPerturb (i : I) :
    MvPolynomial I F →+* TrivSqZeroExt (K F I) (K F I) where
  toFun p := (algebraMap _ _ p, algebraMap _ _ (pderiv i p))
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by simp)
  map_one' := TrivSqZeroExt.ext (map_one _) (by simp)
  map_add' p q := by
    apply Prod.ext (map_add _ _ _)
    change algebraMap _ _ (pderiv i (p + q)) = algebraMap _ _ (pderiv i p) + algebraMap _ _ (pderiv i q)
    simp
  map_mul' p q := by
    apply Prod.ext (map_mul _ _ _)
    change algebraMap _ _ (pderiv i (p * q)) =
      algebraMap _ _ p * algebraMap _ _ (pderiv i q) +
        algebraMap _ _ (pderiv i p) * algebraMap _ _ q
    simp only [pderiv_mul, map_add, map_mul]
    ring

theorem polynomialPerturb_isUnit (i : I) (p : (MvPolynomial I F)⁰) :
    IsUnit (polynomialPerturb i p : TrivSqZeroExt (K F I) (K F I)) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  change IsUnit (algebraMap _ (K F I) (p : MvPolynomial I F))
  exact IsLocalization.map_units (K F I) p

def rationalPerturb (i : I) : K F I →+* TrivSqZeroExt (K F I) (K F I) :=
  IsLocalization.lift (polynomialPerturb_isUnit i)

theorem rationalPerturb_polynomial (i : I) (p : MvPolynomial I F) :
    rationalPerturb i (algebraMap _ _ p) = polynomialPerturb i p :=
  IsLocalization.lift_eq _ _

theorem rationalPerturb_fst (i : I) (p : K F I) : (rationalPerturb i p).fst = p := by
  let proj := (TrivSqZeroExt.fstHom (K F I) (K F I) (K F I)).toRingHom
  have h : proj.comp (rationalPerturb i) = RingHom.id (K F I) := by
    apply IsFractionRing.ringHom_ext (A := MvPolynomial I F)
    intro q
    change (rationalPerturb i (algebraMap _ _ q)).fst = _
    rw [rationalPerturb_polynomial]
    rfl
  exact DFunLike.congr_fun h p

/-- Formal partial differentiation on the rational function field in the input entries. -/
def ratPartial (i : I) (p : FractionRing (MvPolynomial I F)) : FractionRing (MvPolynomial I F) :=
  (rationalPerturb i p).snd

@[simp] theorem ratPartial_polynomial (i : I) (p : MvPolynomial I F) :
    ratPartial i (algebraMap _ (K F I) p) = algebraMap _ _ (pderiv i p) := by
  rw [ratPartial, rationalPerturb_polynomial]
  rfl

@[simp] theorem ratPartial_zero (i : I) : ratPartial i (0 : K F I) = 0 := by
  simp [ratPartial]

@[simp] theorem ratPartial_one (i : I) : ratPartial i (1 : K F I) = 0 := by
  simp [ratPartial]

@[simp] theorem ratPartial_add (i : I) (p q : K F I) :
    ratPartial i (p + q) = ratPartial i p + ratPartial i q := by simp [ratPartial]

@[simp] theorem ratPartial_sub (i : I) (p q : K F I) :
    ratPartial i (p - q) = ratPartial i p - ratPartial i q := by simp [ratPartial]

@[simp] theorem ratPartial_mul (i : I) (p q : K F I) :
    ratPartial i (p * q) = ratPartial i p * q + p * ratPartial i q := by
  simp only [ratPartial, map_mul, TrivSqZeroExt.snd_mul, rationalPerturb_fst]
  change p * _ + _ * q = _
  exact add_comm _ _

/-- The formal mixed derivative with respect to one left and one right entry. -/
def ratMixed (p : FractionRing (MvPolynomial (A ⊕ B) F)) (x : A) (y : B) :=
  ratPartial (.inr y) (ratPartial (.inl x) p)

@[simp] theorem ratMixed_C (c : F) (x : A) (y : B) :
    ratMixed (algebraMap (MvPolynomial (A ⊕ B) F) (K F (A ⊕ B)) (C c)) x y = 0 := by
  simp [ratMixed]

@[simp] theorem ratMixed_X (s : A ⊕ B) (x : A) (y : B) :
    ratMixed (algebraMap _ (K F (A ⊕ B)) (X s : MvPolynomial (A ⊕ B) F)) x y = 0 := by
  by_cases h : s = Sum.inl x
  · subst s
    simp [ratMixed]
  · rw [ratMixed, ratPartial_polynomial, ratPartial_polynomial, pderiv_X_of_ne h]
    simp

@[simp] theorem ratMixed_add (p q : K F (A ⊕ B)) (x : A) (y : B) :
    ratMixed (p + q) x y = ratMixed p x y + ratMixed q x y := by simp [ratMixed]

@[simp] theorem ratMixed_sub (p q : K F (A ⊕ B)) (x : A) (y : B) :
    ratMixed (p - q) x y = ratMixed p x y - ratMixed q x y := by simp [ratMixed]

theorem ratMixed_mul (p q : K F (A ⊕ B)) (x : A) (y : B) :
    ratMixed (p * q) x y = q * ratMixed p x y + p * ratMixed q x y +
      ratPartial (.inl x) p * ratPartial (.inr y) q +
      ratPartial (.inl x) q * ratPartial (.inr y) p := by
  simp only [ratMixed, ratPartial_mul, ratPartial_add]
  ring

theorem ratMixed_matrixEntry {a b c : ℕ} (i : Fin a) (k : Fin c)
    (x : Fin a × Fin b) (y : Fin b × Fin c) :
    ratMixed (∑ j : Fin b, algebraMap _ _ (X (.inl (i,j)) : MvPolynomial (Arithmetic.MatrixInput a b c) F) *
      algebraMap _ _ (X (.inr (j,k)) : MvPolynomial (Arithmetic.MatrixInput a b c) F)) x y =
        matrixTensor (K F (Arithmetic.MatrixInput a b c)) b c a x y (k,i) := by
  classical
  simp_rw [← map_mul]
  rw [← map_sum, ratMixed, ratPartial_polynomial, ratPartial_polynomial]
  rcases x with ⟨u, v⟩
  rcases y with ⟨w, z⟩
  simp [pderiv_X, Pi.single_apply, apply_ite, Foundation.Tensor.matrixCoefficients, Prod.ext_iff,
    ite_and, eq_comm]
  split_ifs <;> simp_all

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.QuotientCircuit
section
/-! # Tensor rank from straight-line circuits with division

Formal mixed partial derivatives of all registers lie in one shared span of products
of first derivatives. For a quotient register `h = p / q`, we differentiate `h * q = p`.
Since the divisor is nonzero as a rational function, we can solve for the mixed partial
of `h` over the fraction field, adding two products.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Foundation MvPolynomial
open scoped BigOperators

noncomputable section

variable {K A B : Type*} [Field K]

/-- All coefficients of a mixed derivative are obtained by recombining a common
family of products indexed by the nonlinear gates seen so far. -/
private def HasExpansion {n : ℕ} (u : Fin n → A → K) (v : Fin n → B → K)
    (H : A → B → K) : Prop :=
  ∃ c : Fin n → K, ∀ x y, H x y = ∑ t, u t x * v t y * c t

private theorem hasExpansion_zero {n : ℕ} (u : Fin n → A → K) (v : Fin n → B → K) :
    HasExpansion u v 0 :=
  ⟨0, by simp⟩

private theorem hasExpansion_add {n : ℕ} {u : Fin n → A → K} {v : Fin n → B → K}
    {H G : A → B → K} (hH : HasExpansion u v H) (hG : HasExpansion u v G) :
    HasExpansion u v (H + G) := by
  obtain ⟨c, hc⟩ := hH
  obtain ⟨d, hd⟩ := hG
  exact ⟨c + d, by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib, hc, hd]⟩

private theorem hasExpansion_sub {n : ℕ} {u : Fin n → A → K} {v : Fin n → B → K}
    {H G : A → B → K} (hH : HasExpansion u v H) (hG : HasExpansion u v G) :
    HasExpansion u v (H - G) := by
  obtain ⟨c, hc⟩ := hH
  obtain ⟨d, hd⟩ := hG
  exact ⟨c - d, by simp [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hc, hd]⟩

private theorem hasExpansion_insert {n : ℕ} {u : Fin n → A → K} {v : Fin n → B → K}
    {H : A → B → K} (hH : HasExpansion u v H) (a : A → K) (b : B → K) :
    HasExpansion (Fin.cons a u) (Fin.cons b v) H := by
  obtain ⟨c, hc⟩ := hH
  exact ⟨Fin.cons 0 c, by simp [Fin.sum_univ_succ, hc]⟩

private theorem hasExpansion_twoProducts {n : ℕ} {u : Fin n → A → K} {v : Fin n → B → K}
    {H G T : A → B → K} (hH : HasExpansion u v H) (hG : HasExpansion u v G)
    (a a' : A → K) (b b' : B → K) (s t w : K)
    (h : ∀ x y, T x y = s * H x y + t * G x y + w * (a x * b y + a' x * b' y)) :
    HasExpansion (Fin.cons a (Fin.cons a' u)) (Fin.cons b (Fin.cons b' v)) T := by
  obtain ⟨c, hc⟩ := hH
  obtain ⟨d, hd⟩ := hG
  refine ⟨Fin.cons w (Fin.cons w (fun j => s * c j + t * d j)), fun x y => ?_⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, h, hc, hd, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf

variable {F : Type*} [Field F]

private abbrev RatInputs (F A B : Type*) [Field F] := FractionRing (MvPolynomial (A ⊕ B) F)

private def leftDerivative (p : RatInputs F A B) (x : A) := ratPartial (.inl x) p

private def rightDerivative (p : RatInputs F A B) (y : B) := ratPartial (.inr y) p

private theorem expansion_mul {n : ℕ} {u : Fin n → A → RatInputs F A B}
    {v : Fin n → B → RatInputs F A B} {p q : RatInputs F A B}
    (hp : HasExpansion u v (ratMixed p)) (hq : HasExpansion u v (ratMixed q)) :
    HasExpansion (Fin.cons (leftDerivative p) (Fin.cons (leftDerivative q) u))
      (Fin.cons (rightDerivative q) (Fin.cons (rightDerivative p) v)) (ratMixed (p * q)) := by
  apply hasExpansion_twoProducts hp hq _ _ _ _ q p 1
  intro x y
  rw [ratMixed_mul]
  simp only [leftDerivative, rightDerivative, one_mul]
  abel

private theorem expansion_quot {n : ℕ} {u : Fin n → A → RatInputs F A B}
    {v : Fin n → B → RatInputs F A B} {p q : RatInputs F A B}
    (hp : HasExpansion u v (ratMixed p)) (hq : HasExpansion u v (ratMixed q)) (hne : q ≠ 0) :
    HasExpansion (Fin.cons (leftDerivative (p / q)) (Fin.cons (leftDerivative q) u))
      (Fin.cons (rightDerivative q) (Fin.cons (rightDerivative (p / q)) v)) (ratMixed (p / q)) := by
  apply hasExpansion_twoProducts hp hq _ _ _ _ q⁻¹ (-(q⁻¹ * (p / q))) (-q⁻¹)
  intro x y
  have h := ratMixed_mul (p / q) q x y
  rw [div_mul_cancel₀ _ hne] at h
  rw [h]
  simp only [leftDerivative, rightDerivative]
  field_simp
  ring

private theorem rationalRegisterProducts {r : ℕ} (p : RationalProgram F (A ⊕ B) r)
    (h : p.Valid) :
    ∃ (u : Fin (2 * p.productQuotientCount) → A → RatInputs F A B)
      (v : Fin (2 * p.productQuotientCount) → B → RatInputs F A B),
      ∀ i, HasExpansion u v (ratMixed (p.value i)) := by
  induction p with
  | nil => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0⟩
  | step p g ih =>
    obtain ⟨u, v, huv⟩ := ih h
    cases g with
    | constant z =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨u, v, Fin.cases ?_ huv⟩
      simpa [HasExpansion, RationalProgram.value, RationalProgram.gateValue] using hasExpansion_zero u v
    | input i =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨u, v, Fin.cases ?_ huv⟩
      simpa [HasExpansion, RationalProgram.value, RationalProgram.gateValue] using hasExpansion_zero u v
    | add i j =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨u, v, Fin.cases ?_ huv⟩
      simpa [HasExpansion, RationalProgram.value, RationalProgram.gateValue] using hasExpansion_add (huv i) (huv j)
    | sub i j =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨u, v, Fin.cases ?_ huv⟩
      simpa [HasExpansion, RationalProgram.value, RationalProgram.gateValue] using hasExpansion_sub (huv i) (huv j)
    | mul i j =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨_, _, Fin.cases (expansion_mul (huv i) (huv j)) (fun k => ?_)⟩
      exact hasExpansion_insert (hasExpansion_insert (huv k) _ _) _ _
  | quot p i j ih =>
    obtain ⟨u, v, huv⟩ := ih h.1
    simp only [RationalProgram.productQuotientCount]
    refine ⟨_, _, Fin.cases (expansion_quot (huv i) (huv j) h.2) (fun k => ?_)⟩
    exact hasExpansion_insert (hasExpansion_insert (huv k) _ _) _ _

/-- The generic-input rank is at most twice the total number of products and
quotients in a correct straight-line algorithm over any ground field. -/
theorem matrixTensor_rank_le_twice_productQuotientCount {a b c : ℕ}
    {P : RationalMatrixAlgorithm F a b c} (h : P.Correct) :
    tensorRank (matrixTensor (FractionRing (MvPolynomial (MatrixInput a b c) F)) b c a) ≤
      2 * P.program.productQuotientCount := by
  classical
  obtain ⟨u, v, huv⟩ := rationalRegisterProducts P.program h.1
  choose w hw using huv
  apply tensorRank_le_of_rankAtMost
  refine ⟨u, v, fun t z => w (P.output z.2 z.1) t, ?_⟩
  funext x y z
  have hout := hw (P.output z.2 z.1) x y
  rw [h.2, map_sum] at hout
  simp only [map_mul, ratMixed_matrixEntry] at hout
  exact hout

/-- A total arithmetic operation bound also controls the generic-input tensor rank. -/
theorem matrixTensor_rank_le_twice_rationalCost {a b c : ℕ} {P : RationalMatrixAlgorithm F a b c}
    (h : P.Correct) :
    tensorRank (matrixTensor (FractionRing (MvPolynomial (MatrixInput a b c) F)) b c a) ≤
      2 * P.cost :=
  (matrixTensor_rank_le_twice_productQuotientCount h).trans
    (Nat.mul_le_mul_left 2 (P.program.productQuotientCount_le_cost))

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.DualExponent
section
/-! # The dual exponent of formal arithmetic matrix multiplication -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

/-- The supremum of `t ∈ [0, 1]` such that the formal arithmetic exponent of
the rectangular weights `(1,1,t)` is two. -/
noncomputable def formalAlpha (F : Type*) [Field F] : ℝ := dualExponent (formalOmega F 1 1)

theorem formalOmega_one_one_zero (F : Type*) [Field F] : formalOmega F 1 1 0 = 2 := by
  let S := {τ : ℝ | FormalAdmissibleExponent F 1 1 0 τ}
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  have h1 : (0 : ℝ) ≤ 1 := zero_le_one
  have hmem := formalAdmissibleExponent_naive F h1 h1 h0
  norm_num at hmem
  have hbound : ∀ τ ∈ S, (2 : ℝ) ≤ τ := by
    intro τ hτ
    have h := FormalAdmissibleExponent.load_le (F := F) (w12 := 1) (w23 := 1) (w31 := 0) hτ 1
    norm_num [loads] at h
    exact h
  exact le_antisymm (csInf_le (s := S) ⟨2, hbound⟩ hmem) (le_csInf ⟨2, hmem⟩ hbound)

/-- The exponent-two rectangular weights contain zero. An upper bound for
each admissible weight therefore bounds their supremum. -/
theorem formalAlpha_le {F : Type*} [Field F] {b : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, formalOmega F 1 1 t = 2 → t ≤ b) :
    formalAlpha F ≤ b := by
  apply csSup_le (s := {t : ℝ | t ∈ Set.Icc 0 1 ∧ formalOmega F 1 1 t = 2})
    ⟨0, ⟨le_rfl, zero_le_one⟩, formalOmega_one_one_zero F⟩
  rintro t ⟨ht, hω⟩
  exact h t ht hω

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GaussianExponent
section
/-! # The Gaussian rectangular bound on arithmetic exponents -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Filter
open scoped Topology

section

/-- Pass the finite Gaussian tests to a polynomial exponent by applying them
at powers of two. The log of the multiplicative constant vanishes after
division by the dyadic scale. -/
theorem gaussianBound_of_polynomial_bound {w12 w23 w31 τ : ℝ}
    (hτ : ∀ i, loads w12 w23 w31 i ≤ τ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      GaussianBound (scaledLoads N w12 w23 w31) (Real.logb 2 (C * (N : ℝ) ^ (τ + ε)))) :
    GaussianBound (loads w12 w23 w31) τ := by
  by_cases hpos : ∃ i, 0 < loads w12 w23 w31 i
  swap
  · push Not at hpos
    simp [GaussianBound, hpos, not_lt.mpr]
  obtain ⟨i, hi⟩ := hpos
  have hτpos := hi.trans_le (hτ i)
  apply gaussianBound_of_tendsto hτpos.ne' (f := 𝓝[>] (0 : ℝ))
    (v := fun ε => τ + ε) (by simpa using (continuousWithinAt_id (s := Set.Ioi 0)
      (x := (0 : ℝ))).tendsto.const_add τ)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  obtain ⟨C, hC, hN⟩ := h ε hε'
  have hCpos := zero_lt_one.trans_le hC
  have hlog : 0 ≤ Real.logb 2 C := Real.logb_nonneg (by norm_num) hC
  have hu : 0 < τ + ε := add_pos hτpos hε'
  let p (k : ℕ) := Real.logb 2 C / k + (τ + ε)
  have hp : Tendsto p atTop (𝓝 (τ + ε)) := by
    have h0 := (tendsto_const_div_atTop_nhds_zero_nat (Real.logb 2 C)).add_const (τ + ε)
    simpa [p] using h0
  apply gaussianBound_of_tendsto hu.ne' hp
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ht := hN (2 ^ k) (Nat.one_le_pow _ _ (by decide))
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_mul hCpos.ne' (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at ht
  have hp' : (k : ℝ) * p k = Real.logb 2 C + (τ + ε) * k := by dsimp [p]; field
  apply (gaussianBound_smul_iff (c := (k : ℝ)) hk').mp
  rw [hp']
  exact ht.lowerLoads (by positivity) (dyadic_load_le k w12 w23 w31)

section

variable {F : Type*} [Field F]
variable (hfinite : ∀ (x y z : ℕ), 0 < x → 0 < y → 0 < z →
  GaussianBound (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
    (Real.logb 2 (asymptoticRank (matrixTensor F x y z))))

include hfinite

/-- The Gaussian finite-format test implies the same test for the formal
arithmetic exponent at every triple of nonnegative real wire weights. -/
theorem formalOmega_gaussianBound {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) :
    GaussianBound (loads w12 w23 w31) (formalOmega F w12 w23 w31) := by
  apply gaussianBound_of_polynomial_bound (load_le_formalOmega F h12 h23 h31)
  intro ε hε
  obtain ⟨C, _, hC⟩ := (formalOmega_admissible F h12 h23 h31).rank_growth ε hε
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro N hN
  have hw (w : ℝ) := wireDimension_pos (N := N) (by omega) w
  let x := wireDimension N w12
  let y := wireDimension N w23
  let z := wireDimension N w31
  have hrank : 1 ≤ asymptoticRank (matrixTensor F x y z) := by
    refine le_trans ?_ (matrix_flattening_le_asymptoticRank F (hw w12) (hw w23) (hw w31))
    exact_mod_cast (Nat.succ_le_iff.mpr
      ((Nat.mul_pos (hw w31) (hw w12)).trans_le (le_max_left _ _)))
  apply (hfinite x y z (hw w12) (hw w23) (hw w31)).mono (Real.logb_nonneg (by norm_num) hrank)
  apply Real.logb_le_logb_of_le (by norm_num) (zero_lt_one.trans_le hrank)
  apply (asymptoticRank_le_tensorRank _).trans
  apply (hC N hN).trans
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-- In particular the actual square multiplication exponent obeys the normal
quantile lower bound when the finite Gaussian branch holds. -/
theorem formalOmega_gaussian_square_lower_bound :
    2 * Real.exp (stdNormalQuantile (2 / 3) ^ 2 / 2) ≤ formalOmega F 1 1 1 := by
  have h1 : (0 : ℝ) ≤ 1 := zero_le_one
  apply gaussian_square_lower_bound
  · have he := load_le_formalOmega F h1 h1 h1 0
    norm_num [loads] at he
    exact he
  · have hs : loads 1 1 1 = fun _ : Fin 3 => (2 : ℝ) := by
      ext i
      fin_cases i <;> norm_num [loads]
    simpa only [hs] using formalOmega_gaussianBound hfinite h1 h1 h1

/-- Every admissible dual shape satisfies the smaller quantile upper bound. -/
theorem formalOmega_gaussian_dual_weight_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (htwo : formalOmega F 1 1 t = 2) :
    t ≤ 2 * Real.exp (-(stdNormalQuantile (3 / 4) ^ 2) / 2) - 1 := by
  apply gaussian_dual_weight_bound ht ht'
  have hs : loads 1 1 t = ![1 + t, 2, 1 + t] := by
    ext i
    fin_cases i <;> norm_num [loads, add_comm]
  simpa only [hs, htwo] using formalOmega_gaussianBound hfinite zero_le_one zero_le_one ht

/-- The full dual-exponent consequence in the Gaussian corollary. -/
theorem formalAlpha_gaussian_upper_bound :
    formalAlpha F ≤ 2 * Real.exp (-(stdNormalQuantile (3 / 4) ^ 2) / 2) - 1 :=
  formalAlpha_le fun _ ht => formalOmega_gaussian_dual_weight_bound hfinite ht.1 ht.2

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FormalBlockStep
section
/-! # Formal correctness of one rank-based block recursion -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock Foundation MvPolynomial
open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] {n₁ n₂ n₃ r m₁ m₂ m₃ : ℕ}

private theorem polynomial_block_identity {I : Type*}
    (a : Fin r → Fin n₁ × Fin n₂ → F) (b : Fin r → Fin n₂ × Fin n₃ → F)
    (c : Fin r → Fin n₃ × Fin n₁ → F)
    (h : Tensor.matrixCoefficients (K := F) (Fin n₁) (Fin n₂) (Fin n₃) =
      fun x y z => ∑ q, Tensor.rankOne (a q) (b q) (c q) x y z)
    (A : Matrix (Fin (n₁ * m₁)) (Fin (n₂ * m₂)) (MvPolynomial I F))
    (B : Matrix (Fin (n₂ * m₂)) (Fin (n₃ * m₃)) (MvPolynomial I F))
    (i : Fin n₁) (k : Fin n₃) (s : Fin m₁) (u : Fin m₃) :
    (∑ q, C (c q (k,i)) * ∑ t : Fin m₂,
      (∑ x, C (a q x) * A (join x.1 s) (join x.2 t)) *
      (∑ y, C (b q y) * B (join y.1 t) (join y.2 u))) =
      ∑ j, A (join i s) j * B j (join k u) := by
  let K := FractionRing (MvPolynomial I F)
  let ι := algebraMap (MvPolynomial I F) K
  let φ : F →+* K := ι.comp C
  have hK : Tensor.matrixCoefficients (K := K) (Fin n₁) (Fin n₂) (Fin n₃) =
      fun x y z => ∑ q, Tensor.rankOne (φ ∘ a q) (φ ∘ b q) (φ ∘ c q) x y z := by
    funext x y z
    have he := congrArg φ (congrFun (congrFun (congrFun h x) y) z)
    simpa [Tensor.matrixCoefficients, Tensor.rankOne, apply_ite] using he
  apply IsFractionRing.injective (MvPolynomial I F) K
  simp only [map_sum, map_mul]
  exact block_identity (fun q => φ ∘ a q) (fun q => φ ∘ b q) (fun q => φ ∘ c q) hK
    (fun x y => ι (A x y)) (fun x y => ι (B x y)) i k s u

/-- Composing the three block linear maps with a correct smaller multiplication
algorithm preserves correctness as a polynomial identity over the ground field. -/
theorem formalCorrect_blockAlgorithm (a : Fin r → Fin n₁ × Fin n₂ → F)
    (b : Fin r → Fin n₂ × Fin n₃ → F) (c : Fin r → Fin n₃ × Fin n₁ → F)
    (h : Tensor.matrixCoefficients (K := F) (Fin n₁) (Fin n₂) (Fin n₃) =
      fun x y z => ∑ q, Tensor.rankOne (a q) (b q) (c q) x y z)
    (P : MatrixAlgorithm F m₁ m₂ m₃) (hP : FormalCorrect P) :
    FormalCorrect (algorithm a b c P) := by
  intro i k
  obtain ⟨⟨i,s⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨k,u⟩,rfl⟩ := finProdFinEquiv.surjective k
  change familyPolynomial ((recursiveProducts a b P).compose (outputFamily c)) (join i s, join k u) = _
  rw [familyPolynomial_compose, bind₁_outputFamily]
  simp_rw [familyPolynomial_recursiveProducts a b P hP]
  exact polynomial_block_identity (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
    (I := MatrixInput (n₁*m₁) (n₂*m₂) (n₃*m₃)) a b c h
    (fun x y => X (.inl (x,y))) (fun x y => X (.inr (x,y))) i k s u

/-- A square rank formula produces a formally correct recursion step with linear
combination overhead proportional to the smaller matrices' area. -/
theorem square_formal_block_step {n m r : ℕ}
    (hr : Tensor.RankAtMost (matrixTensor F n n n) r) (P : MatrixAlgorithm F m m m)
    (hP : FormalCorrect P) : ∃ Q : MatrixAlgorithm F (n*m) (n*m) (n*m),
    FormalCorrect Q ∧ Q.cost ≤ r * P.cost + 6 * r * n ^ 2 * m ^ 2 := by
  obtain ⟨a,b,c,h⟩ := hr
  refine ⟨algorithm a b c P, formalCorrect_blockAlgorithm a b c h P hP, ?_⟩
  rw [algorithm_cost]
  exact le_of_eq (by ring)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FormalRecursion
section
/-! # Formal circuit cost of powering a square rank decomposition -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Foundation
noncomputable section

variable {F : Type*} [Field F]

private theorem formalCorrect_scalar : FormalCorrect (scalarAlgorithm F) := by
  intro i k
  fin_cases i
  fin_cases k
  change MvPolynomial.X (Sum.inl (0,0)) * MvPolynomial.X (Sum.inr (0,0)) = _
  simp

/-- Pad a program at each power to cover every positive size, retaining formal correctness. -/
private theorem squareAdmissible_of_power_costs {a : ℕ} (ha : 2 ≤ a) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ,
      ∃ P : MatrixAlgorithm F (a ^ t) (a ^ t) (a ^ t),
        FormalCorrect P ∧ (P.cost : ℝ) ≤ C * ((a : ℝ) ^ (τ + ε)) ^ t) :
    FormalAdmissibleExponent F 1 1 1 τ := by
  intro ε hε
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  obtain ⟨C, hC, hbound⟩ := h ε hε
  refine ⟨C * (a : ℝ) ^ (τ + ε), by positivity, ?_⟩
  intro N hN
  have hd : wireDimension N 1 = N := by simp [wireDimension]
  rw [hd]
  obtain ⟨t, hlow, hhigh⟩ := Foundation.Arithmetic.exists_power_cover ha hN
  obtain ⟨P, hP, hcost⟩ := hbound t
  refine ⟨P.pad hlow hlow hlow, hP.pad hlow hlow hlow, ?_⟩
  rw [MatrixAlgorithm.pad_cost_eq]
  apply hcost.trans
  calc
    _ = C * ((a ^ t : ℕ) : ℝ) ^ (τ + ε) := by rw [Nat.cast_pow, Real.rpow_pow_comm ha'.le]
    _ ≤ C * ((a : ℝ) * N) ^ (τ + ε) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hhigh) (by linarith)) hC.le
    _ = _ := by rw [Real.mul_rpow ha'.le (Nat.cast_nonneg _)]; ring

private theorem rpow_formalOmega_le_of_block_step {n R : ℕ} (hn : 2 ≤ n)
    (hR : n * n ≤ R)
    (hstep : ∀ (m : ℕ) (P : MatrixAlgorithm F m m m), FormalCorrect P →
      ∃ Q : MatrixAlgorithm F (n*m) (n*m) (n*m), FormalCorrect Q ∧
        Q.cost ≤ R * P.cost + 6 * R * n ^ 2 * m ^ 2) :
    (n : ℝ) ^ formalOmega F 1 1 1 ≤ R := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hR' : (0 : ℝ) < R := by
    exact_mod_cast (Nat.mul_pos (by omega : 0 < n) (by omega : 0 < n)).trans_le hR
  let τ := Real.logb (n : ℝ) R
  have hrate : (n : ℝ) ^ τ = R := Real.rpow_logb (by linarith) hn'.ne' hR'
  have hτ : 0 ≤ τ := Real.logb_nonneg hn' (by exact_mod_cast (show 1 ≤ R by nlinarith))
  let K := 6 * R * n ^ 2
  have powers (t : ℕ) :
      ∃ P : MatrixAlgorithm F (n ^ t) (n ^ t) (n ^ t),
        FormalCorrect P ∧ P.cost ≤ rectangularBlockCost n n R K t := by
    induction t with
    | zero =>
      simpa using (show ∃ P : MatrixAlgorithm F 1 1 1, FormalCorrect P ∧ P.cost ≤ 1 from
        ⟨scalarAlgorithm F, formalCorrect_scalar, (scalarAlgorithm_cost F).le⟩)
    | succ t ih =>
      obtain ⟨P, hP, hcost⟩ := ih
      obtain ⟨Q, hQ, hrec⟩ := hstep (n^t) P hP
      rw [pow_succ']
      refine ⟨Q, hQ, hrec.trans ?_⟩
      apply Nat.add_le_add (Nat.mul_le_mul_left R hcost)
      change K * (n ^ t) ^ 2 ≤ K * ((n*n)^t + (n^2)^t)
      rw [← pow_mul, Nat.mul_comm t 2, pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hadm : FormalAdmissibleExponent F 1 1 1 τ := by
    apply squareAdmissible_of_power_costs hn hτ
    intro ε hε
    have hsize : ((n * n : ℕ) : ℝ) ≤ (n : ℝ) ^ τ := by rw [hrate]; exact_mod_cast hR
    obtain ⟨C, hC, hCbound⟩ := rectangularBlockCost_bound (b := n) (R := R) (K := K) hn hε
      hrate.ge hsize (by simpa [pow_two] using hsize)
    refine ⟨C, hC, fun t => ?_⟩
    obtain ⟨P, hP, hc⟩ := powers t
    exact ⟨P, hP, (Nat.cast_le.mpr hc).trans (hCbound t)⟩
  rw [← hrate]
  apply Real.rpow_le_rpow_of_exponent_le hn'.le
  exact csInf_le (s := {σ : ℝ | FormalAdmissibleExponent F 1 1 1 σ})
    ⟨loads 1 1 1 0, fun _ h => h.load_le 0⟩ hadm

/-- A fixed square rank decomposition bounds the formal arithmetic exponent
over an arbitrary field, including finite fields. -/
theorem rpow_formalOmega_le_tensorRank (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ formalOmega F 1 1 1 ≤ tensorRank (matrixTensor F n n n) := by
  apply rpow_formalOmega_le_of_block_step hn
  · exact (le_max_left _ _).trans (matrix_flattening_le_tensorRank F (by omega) (by omega) (by omega))
  · exact fun _ P hP => square_formal_block_step (rankAtMost_tensorRank _) P hP

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.HomogeneousCircuit
section
/-! # Extracting homogeneous components with shared registers

At every gate the circuit retains one register per degree through `D`.
The Cauchy product at a multiplication gate costs at most `2*(D+1)^2`
operations for all its components together.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial

noncomputable section

variable {F σ : Type*} [Field F]

private abbrev ComponentState (σ : Type*) (r D : ℕ) := σ ⊕ Fin r × Fin (D + 1)

private def componentGate {r D : ℕ} (g : Gate F σ (Fin r)) (k : Fin (D+1)) :
    Expression F (ComponentState σ r D) :=
  match g with
  | .constant c => .constant (if k.val = 0 then c else 0)
  | .input i => if k.val = 1 then .input (.inl i) else .constant 0
  | .add i j => .add (.input (.inr (i,k))) (.input (.inr (j,k)))
  | .sub i j => .sub (.input (.inr (i,k))) (.input (.inr (j,k)))
  | .mul i j => LinearExpression.sumFin (k.val+1) fun t =>
      .mul (.input (.inr (i, ⟨t.val, by omega⟩)))
        (.input (.inr (j, ⟨k.val-t.val, by omega⟩)))

private def componentStep {r D : ℕ} (g : Gate F σ (Fin r)) :
    ComponentState σ (r+1) D → Expression F (ComponentState σ r D)
  | .inl i => .input (.inl i)
  | .inr (i,k) => Fin.cases (componentGate g k) (fun j => .input (.inr (j,k))) i

private def statePolynomial {r D : ℕ} (p : Program F σ r) :
    ComponentState σ r D → MvPolynomial σ F
  | .inl i => X i
  | .inr (i,k) => homogeneousComponent k.val (registerPolynomial p i)

private theorem poly_sumFin {I : Type*} (n : ℕ) (f : Fin n → Expression F I) :
    expressionPolynomial (LinearExpression.sumFin n f) = ∑ t, expressionPolynomial (f t) := by
  induction n with
  | zero => simp [LinearExpression.sumFin, expressionPolynomial]
  | succ n ih => simp only [LinearExpression.sumFin, expressionPolynomial, ih, Fin.sum_univ_succ]

private theorem componentGate_correct {r D : ℕ} (p : Program F σ r)
    (g : Gate F σ (Fin r)) (k : Fin (D+1)) :
    bind₁ (statePolynomial p) (expressionPolynomial (componentGate g k)) =
      homogeneousComponent k.val (gatePolynomial g (registerPolynomial p)) := by
  cases g with
  | constant c =>
    by_cases hk : k.val = 0 <;> simp [componentGate, expressionPolynomial, gatePolynomial,
      homogeneousComponent_of_mem (isHomogeneous_C σ c), hk]
  | input i =>
    by_cases hk : k.val = 1 <;> simp [componentGate, expressionPolynomial, gatePolynomial,
      homogeneousComponent_of_mem (isHomogeneous_X F i), hk, statePolynomial]
  | add i j => simp [componentGate, expressionPolynomial, gatePolynomial, statePolynomial]
  | sub i j => simp [componentGate, expressionPolynomial, gatePolynomial, statePolynomial]
  | mul i j =>
    simp only [componentGate, poly_sumFin, map_sum, expressionPolynomial, map_mul, bind₁_X_right,
      statePolynomial, gatePolynomial, homogeneousComponent_product]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]

private theorem componentGate_cost {r D : ℕ} (g : Gate F σ (Fin r)) (k : Fin (D+1)) :
    (componentGate g k).cost ≤ 2*(D+1)*g.cost := by
  cases g with
  | constant c => simp [componentGate, Expression.cost, Gate.cost]
  | input i =>
    by_cases hk : k.val = 1 <;> simp [componentGate, Expression.cost, Gate.cost, hk]
  | add i j => simp [componentGate, Expression.cost, Gate.cost]; omega
  | sub i j => simp [componentGate, Expression.cost, Gate.cost]; omega
  | mul i j =>
    simp [componentGate, LinearExpression.cost_sumFin, Expression.cost, Gate.cost]
    omega

private theorem componentStep_cost [Fintype σ] {r D : ℕ} (g : Gate F σ (Fin r)) :
    (Family.expressions (@componentStep F σ _ r D g)).cost ≤ 2*(D+1)^2*g.cost := by
  classical
  rw [Family.cost_expressions, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [componentStep, Expression.cost, Finset.sum_const_zero, zero_add, Fin.sum_univ_succ,
    Fin.cases_zero, Fin.cases_succ, add_zero]
  rw [← Fin.sum_univ_succ (fun k : Fin (D+1) => (componentGate g k).cost)]
  calc
    _ ≤ ∑ _k : Fin (D+1), 2*(D+1)*g.cost := Finset.sum_le_sum fun k _ => componentGate_cost g k
    _ = 2*(D+1)^2*g.cost := by simp; ring

/-- One division-free program computes all homogeneous components through the
cutoff at all registers of the original program, charging the old gates once. -/
theorem exists_homogeneousComponent_program [Fintype σ] (D : ℕ) {r : ℕ}
    (p : Program F σ r) :
    ∃ (s : ℕ) (q : Program F σ s) (out : Fin r → Fin (D+1) → Fin s),
      (∀ i k, registerPolynomial q (out i k) =
        homogeneousComponent k.val (registerPolynomial p i)) ∧
      q.cost ≤ 2*(D+1)^2*p.cost := by
  classical
  suffices ∃ q : Family F σ (ComponentState σ r D),
      (∀ i, familyPolynomial q i = statePolynomial p i) ∧ q.cost ≤ 2*(D+1)^2*p.cost by
    obtain ⟨q, hq, hc⟩ := this
    exact ⟨q.registers, q.program, fun i k => q.output (.inr (i,k)),
      fun i k => hq (.inr (i,k)), hc⟩
  induction p with
  | nil =>
    let e : ComponentState σ 0 D → Expression F σ := Sum.elim Expression.input (fun j => j.1.elim0)
    refine ⟨Family.expressions e, ?_, ?_⟩
    · rintro (i|⟨i,k⟩)
      · exact familyPolynomial_expressions e (.inl i)
      · exact i.elim0
    · simp [Family.cost_expressions, e, Fintype.sum_sum_type, Expression.cost, Program.cost]
  | @step r p g ih =>
    obtain ⟨q, hq, hc⟩ := ih
    refine ⟨q.compose (Family.expressions (componentStep g)), ?_, ?_⟩
    · intro i
      rw [familyPolynomial_compose, familyPolynomial_expressions, funext hq]
      rcases i with i | ⟨i,k⟩
      · simp [componentStep, expressionPolynomial, statePolynomial]
      · refine Fin.cases ?_ (fun j => ?_) i
        · exact componentGate_correct p g k
        · simp [componentStep, expressionPolynomial, statePolynomial]
    · rw [Family.cost_compose, Program.cost_step, Nat.mul_add]
      exact Nat.add_le_add hc (componentStep_cost g)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BorderCircuitProjection
section
/-! # Polynomial projections in the degree-component border model

Taking a degree component before substituting variables and constants induces
a linear map on coefficient vectors. Homogenizing each exact circuit first
makes this map compatible with the quadratic gate bound, which then passes to
the Zariski closure over the algebraic closure of the ground field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial

noncomputable section

variable {F σ τ : Type*} [Field F]

private theorem homogeneousComponent_expand (D : ℕ) [Fintype (DegreeMonomial σ D)]
    (f : MvPolynomial σ F) :
    homogeneousComponent D f = ∑ m : DegreeMonomial σ D, C (f.coeff m.val) * monomial m.val 1 := by
  classical
  ext1 v
  simp only [coeff_homogeneousComponent, coeff_sum, C_mul_monomial, mul_one, coeff_monomial]
  by_cases hv : v.degree = D
  · let m : DegreeMonomial σ D := ⟨v, hv⟩
    rw [ite_eq_left_iff.mpr (by simp [hv]), Finset.sum_eq_single m]
    · simp [m]
    · intro j _ hj
      simp [show j.val ≠ v from fun he => hj (Subtype.ext he)]
    · simp
  · simp only [hv, reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro m _
    simp [show m.val ≠ v from fun he => hv (he ▸ m.property)]

private def projectionCoordinates (D d : ℕ) [Fintype (DegreeMonomial σ D)]
    (z : σ → MvPolynomial τ F) (t : DegreeMonomial τ d) : MvPolynomial (DegreeMonomial σ D) F :=
  ∑ m : DegreeMonomial σ D, X m * C ((aeval z (monomial m.val (1 : F))).coeff t.val)

private theorem eval_projectionCoordinates (D d : ℕ) [Fintype (DegreeMonomial σ D)]
    (z : σ → MvPolynomial τ F) (f : MvPolynomial σ F) (t : DegreeMonomial τ d) :
    aeval (degreeCoefficientVector D f) (projectionCoordinates D d z t) =
      degreeCoefficientVector d (aeval z (homogeneousComponent D f)) t := by
  rw [homogeneousComponent_expand]
  simp [projectionCoordinates, degreeCoefficientVector, coeff_C_mul, aeval_eq_bind₁]

private theorem closure_projection [Fintype σ] (D d s : ℕ) (p : σ → τ ⊕ F)
    (f : MvPolynomial σ F)
    (hf : degreeCoefficientVector D f ∈ zeroLocus F (vanishingIdeal F (circuitCoefficientVectors F σ D s))) :
    degreeCoefficientVector d (aeval (fun i => Sum.elim X C (p i)) (homogeneousComponent D f)) ∈
      zeroLocus F (vanishingIdeal F (circuitCoefficientVectors F τ d (2*(D+1)^2*s))) := by
  classical
  let : Fintype (DegreeMonomial σ D) := (Finsupp.finite_of_degree_eq (σ := σ) D).fintype
  let z (i : σ) : MvPolynomial τ F := Sum.elim X C (p i)
  let a := projectionCoordinates D d z
  have ha (g : MvPolynomial σ F) :
      (fun t => aeval (degreeCoefficientVector D g) (a t)) =
        degreeCoefficientVector d (aeval z (homogeneousComponent D g)) :=
    funext (eval_projectionCoordinates D d z g)
  intro b hb
  change aeval (degreeCoefficientVector d (aeval z (homogeneousComponent D f))) b = 0
  rw [← ha, ← aeval_bind₁]
  apply hf
  rintro _ ⟨r, q, o, hcost, rfl⟩
  change aeval _ (bind₁ a b) = 0
  rw [aeval_bind₁, ha]
  apply hb
  obtain ⟨r', q', out, hout, hbound⟩ := exists_homogeneousComponent_program D q
  let k : Fin (D+1) := ⟨D, by omega⟩
  refine ⟨r', q'.mapSource p, out o k, ?_, ?_⟩
  · simpa only [Program.cost_mapSource] using hbound.trans (Nat.mul_le_mul_left _ hcost)
  · rw [registerPolynomial_mapSource, hout]

/-- A projection of a degree-`D` homogeneous polynomial, with arbitrary
variables and field constants, costs at most `2*(D+1)^2` times its
degree-`D` border size. The projected degree `d` can be chosen arbitrarily. -/
theorem degreeBorderSize_projection_le [Fintype σ] (D d : ℕ) (p : σ → τ ⊕ F)
    (f : MvPolynomial σ F) (hf : f.IsHomogeneous D) :
    degreeBorderSize d (aeval (fun i => Sum.elim X C (p i)) f) ≤
      2*(D+1)^2*degreeBorderSize D f := by
  let K := AlgebraicClosure F
  let h : F →+* K := algebraMap F K
  let q (i : σ) : τ ⊕ K := (p i).map id h
  have hq (i : σ) :
      map h (Sum.elim X C (p i) : MvPolynomial τ F) = Sum.elim X C (q i) := by
    cases e : p i <;> simp [q, e]
  have hmap : homogeneousComponent D (map h f) = map h f := by
    ext1 m
    have hcoeff := congrArg (fun g : MvPolynomial σ F => h (g.coeff m)) (homogeneousComponent_eq_self hf)
    simpa only [coeff_homogeneousComponent, coeff_map, apply_ite h, map_zero] using hcoeff
  apply (degreeBorderSize_le_iff ..).mpr
  change degreeCoefficientVector d (map h (aeval _ f)) ∈ _
  rw [aeval_eq_bind₁, map_bind₁, funext hq, ← aeval_eq_bind₁, ← hmap]
  exact closure_projection D d _ q (map h f) ((degreeBorderSize_le_iff D _ f).mp le_rfl)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchRootCost
section
/-! # Arithmetic input cost and height of a rooted triangulation

A boundary side multiplies one scalar edge check by one corner entry. A triangle
uses that scalar check whenever its three endpoint pairs agree, and zero otherwise.
The number of polygon sides bounds the height after adding the closing root.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PlanarPatch

variable {F I V : Type*} [Field F] {d : V → ℕ}

namespace CornerTable

/-- Each corner entry is given by an arithmetic formula of weight at most `C`. -/
def FormulaBound {A : Type*} (C : ℕ) : CornerTable (MvPolynomial I F) d A → Prop
  | .scalar f => ∀ a, HasFormula C (f a)
  | .stub _ f => ∀ a c, HasFormula C (f a c)

theorem sideTree_formulaBound {A B : Type*} [Fintype A] [Fintype B] {C : ℕ}
    (U : CornerTable (MvPolynomial I F) d A) (E : A → B → MvPolynomial I F)
    (hU : U.FormulaBound C) (hE : ∀ a b, HasFormula 1 (E a b)) :
    (U.sideTree E).FormulaBound (C+1) := by
  cases U with
  | scalar f =>
    intro k
    exact ((hE _ _).mul (hU _)).mono (by omega)
  | stub v f =>
    intro k c
    exact ((hE _ _).mul (hU _ c)).mono (by omega)

end CornerTable

namespace Triangulation

variable {lo hi q C : ℕ} (T : Triangulation lo hi) (S : ℕ → Type*) [∀ i, Fintype (S i)]

theorem orderedTree_height_lt {K : Type*} [CommSemiring K] (U : ∀ i, CornerTable K d (S i))
    (E : ∀ i j, S i → S j → K) : (T.orderedTree S U E).height < hi-lo := by
  induction T with
  | side i =>
    cases h : U i <;> simp [orderedTree, h, CornerTable.sideTree, OrderedTensorTree.height]
  | split hl hr L R il ir =>
    simp only [orderedTree, OrderedTensorTree.height]
    omega

theorem rootedTree_height_le {K : Type*} [CommSemiring K] (U : ∀ i, CornerTable K d (S i))
    (E : ∀ i j, S i → S j → K) (A : Fin q → S hi → K) :
    (T.rootedTree S U E A).height ≤ hi-lo :=
  T.orderedTree_height_lt S U E

variable (U : ∀ i, CornerTable (MvPolynomial I F) d (S i))
    (E : ∀ i j, S i → S j → MvPolynomial I F)

theorem orderedTree_formulaBound
    (hU : ∀ i, lo ≤ i → i < hi → (U i).FormulaBound C)
    (hE : ∀ i j, (i,j) ∈ T.edges → ∀ a b, HasFormula 1 (E i j a b)) :
    (T.orderedTree S U E).FormulaBound (C+1) := by
  induction T with
  | side i =>
    exact (U i).sideTree_formulaBound _ (hU i le_rfl (by omega)) (hE i (i+1) (root_mem _))
  | @split i m j hl hr L R il ir =>
    refine ⟨?_, il (fun a ha hb ↦ hU a ha (hb.trans hr)) ?_,
      ir (fun a ha hb ↦ hU a (hl.le.trans ha) hb) ?_⟩
    · intro a b c
      unfold pairingTable triangleTable
      split
      · exact (hE i j (root_mem _) _ _).mono (by omega)
      · simpa using (HasFormula.const (I := I) (0 : F)).mono (Nat.succ_le_succ (Nat.zero_le C))
    · exact fun a b he ↦ hE a b (split_hasEdge.mpr (Or.inr (Or.inl he)))
    · exact fun a b he ↦ hE a b (split_hasEdge.mpr (Or.inr (Or.inr he)))

theorem rootedTree_formulaBound (A : Fin q → S hi → MvPolynomial I F)
    (hU : ∀ i, lo ≤ i → i < hi → (U i).FormulaBound C)
    (hE : ∀ i j, (i,j) ∈ T.edges → ∀ a b, HasFormula 1 (E i j a b))
    (hA : ∀ o a, HasFormula C (A o a)) : (T.rootedTree S U E A).FormulaBound (C+1) :=
  ⟨fun o k ↦ (hA o (statePair (S lo) (S hi) k).2).mono (Nat.le_succ _), T.orderedTree_formulaBound S U E hU hE⟩

end Triangulation
end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlaneGridContradiction
section
/-!
# The circuit contradiction on independent-set grids

The Tree lower bound is on degree-component border circuit size. The network
upper bound is on exact circuits for the same grid polynomial. We use the
actual straight-line program and Zariski-closure definitions to pass between
them, and iterate a single-step table compression to obtain the upper bound.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Filter MvPolynomial

noncomputable section

/-- An exact program bounds the degree-component border size over an infinite
field, in particular over the algebraic closure of its prime field. -/
theorem degreeBorderSize_le_program {F σ : Type*} [Field F] [Infinite F]
    (d : ℕ) {r : ℕ} (p : Program F σ r) (o : Fin r) :
    degreeBorderSize d (registerPolynomial p o) ≤ p.cost := by
  apply (degreeBorderSize_le_iff ..).mpr
  apply (circuitClosure_map_iff (K := F) (L := AlgebraicClosure F) d p.cost _).mpr
  exact zeroLocus_vanishingIdeal_le _ ⟨r, p, o, le_rfl, rfl⟩

/-- The remaining local input to the planar upper bound. The cost function
bounds the scalar network contraction after pinning local entries. A step
computes the next collection of tables, whose entries can be reused. -/
structure GridTableCompression (a : ℕ) where
  cost : ℕ → ℕ → ℝ
  pinConstant : ℝ
  gateConstant : ℝ
  widthConstant : ℝ
  pin_nonneg : 0 ≤ pinConstant
  gate_nonneg : 0 ≤ gateConstant
  width_nonneg : 0 ≤ widthConstant
  finalCost : ∀ w : ℕ, 0 < w → cost 1 w ≤ (2:ℝ)^(gateConstant * (w + Real.log 2))
  step : ∀ n w : ℕ, 1 < n → 0 < w → ∃ w' : ℕ, 0 < w' ∧
    (w':ℝ) ≤ 10*w + widthConstant * Real.log (2*n) ∧
    cost n w ≤ (2:ℝ)^(gateConstant * (w + Real.log (2*n))) + cost (max 1 (n/a)) w'

/-- In the Tree phase, compression of the pinned grids and the stretched
exponential border lower bound on their graph polynomials are incompatible.
The two external inputs are the local table compression with circuits on the
grids, and the border lower bound from the circuit dichotomy. -/
theorem independentSetGrid_contradiction {F : Type*} [Field F] [Infinite F]
    (m k : ℕ → ℕ) (E : (n : ℕ) → Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n : ℕ in atTop, m n + k n = n)
    (compress : ∀ a : ℕ, 2 ≤ a → ∃ b : GridTableCompression a,
      ∀ᶠ n : ℕ in atTop, ∃ W : ℕ, 0 < W ∧
        (W:ℝ) ≤ b.widthConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ)) ∧
        ∃ (r : ℕ) (p : Program F ((Fin (m n) ⊕ Fin (k n)) × Bool) r) (o : Fin r),
          registerPolynomial p o = IndependentSetGrid.contraction (E n)
            (fun i s => X (Sum.inl i,s)) (fun _ _ => 1)
            (fun j s => X (Sum.inr j,s)) (fun _ _ => 1) ∧
          (p.cost : ℝ) ≤ (2:ℝ)^(b.pinConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ))) +
            b.cost (m n * k n + 2*n) W)
    {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ᶠ n : ℕ in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^δ))
      (IndependentSetGrid.polynomial (R := F) (E n))) : False := by
  let N (n : ℕ) := m n * k n + 2*n
  let size (n : ℕ) := degreeBorderSize n (IndependentSetGrid.polynomial (R := F) (E n))
  apply grid_circuit_size_bounds_incompatible N size size _ (Eventually.of_forall fun _ => le_rfl) _ hδ lower
  · filter_upwards [order, eventually_ge_atTop 1] with n h hn
    exact ⟨by dsimp [N]; positivity, bipartite_grid_size_le h⟩
  · intro a ha
    obtain ⟨b, hgrid⟩ := compress a ha
    let C := 10 / Real.log 2 + b.gateConstant * (20*b.widthConstant + 1)
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hC : 0 < C := add_pos_of_pos_of_nonneg (div_pos (by norm_num) hlog)
      (mul_nonneg b.gate_nonneg (by linarith [b.width_nonneg]))
    refine ⟨C + b.pinConstant + (Real.log 2)⁻¹,
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hC b.pin_nonneg) (inv_nonneg.mpr hlog.le), ?_⟩
    filter_upwards [hgrid, eventually_ge_atTop 1] with n hg hn
    obtain ⟨W, hWpos, hW, r, p, o, hp, hc⟩ := hg
    rw [IndependentSetGrid.contraction_eq_polynomial] at hp
    have hz : (size n:ℝ) ≤ p.cost := by
      change (degreeBorderSize n _ : ℝ) ≤ p.cost
      rw [← hp]
      exact_mod_cast degreeBorderSize_le_program n p o
    have hN : 1 ≤ N n := by dsimp [N]; omega
    let ℓ := Real.log (2 * N n)
    let P := ((N n : ℝ)^Real.logb a 10) * ℓ
    have hℓ : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by
      have : (1:ℝ) ≤ N n := by exact_mod_cast hN
      linarith)
    have hP : ℓ ≤ P := le_mul_of_one_le_left (hlog.le.trans hℓ)
      (Real.one_le_rpow (by exact_mod_cast hN) (Real.logb_nonneg (by exact_mod_cast (show 1 < a from ha)) (by norm_num)))
    have ne : 0 ≤ P := (hlog.le.trans hℓ).trans hP
    have hbnd : b.cost (N n) W ≤ (2:ℝ)^(C*P) :=
      planar_size_of_compression_step ha hN hWpos b.gate_nonneg b.width_nonneg b.cost hW b.finalCost b.step
    have hpin : b.pinConstant * ℓ ≤ (C + b.pinConstant)*P := by
      linarith only [mul_le_mul_of_nonneg_left hP b.pin_nonneg, mul_nonneg hC.le ne]
    have htab : C*P ≤ (C+b.pinConstant)*P := by linarith only [mul_nonneg b.pin_nonneg ne]
    have h1 : 1 ≤ (Real.log 2)⁻¹ * P := by
      rw [← div_eq_inv_mul, le_div_iff₀ hlog, one_mul]
      exact hℓ.trans hP
    calc
      (size n : ℝ) ≤ (2:ℝ)^(b.pinConstant*ℓ) + b.cost (N n) W := hz.trans hc
      _ ≤ 2 ^ ((C + b.pinConstant)*P) + 2 ^ ((C + b.pinConstant)*P) := add_le_add
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpin)
        (hbnd.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) htab))
      _ = 2 ^ ((C + b.pinConstant)*P + 1) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
        ring
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [mul_assoc]
        change _ ≤ (C + b.pinConstant + (Real.log 2)⁻¹)*P
        linarith only [h1]

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridRecurrence
section
/-! # Composing planar map table circuits

The cost at `(N,w)` is the minimum size of a straight-line program for the
universal map polynomial in independent width-`w` table entries. Substitution
places a previously computed table entry in one register, shared by every
subsequent occurrence. This gives addition of costs when the map identity is
iterated.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial
open scoped Classical

variable {F I J : Type*} [Field F]

/-- The actual least (division-free) straight-line program cost of a polynomial. -/
def polynomialProgramCost (f : MvPolynomial I F) : ℕ :=
  Nat.find (show ∃ s, ∃ (r : ℕ) (p : Program F I r) (o : Fin r),
      registerPolynomial p o = f ∧ p.cost = s from by
    obtain ⟨r,p,o,h⟩ := exists_registerPolynomial f
    exact ⟨p.cost,r,p,o,h,rfl⟩)

theorem exists_program_of_cost (f : MvPolynomial I F) :
    ∃ (r : ℕ) (p : Program F I r) (o : Fin r),
      registerPolynomial p o = f ∧ p.cost = polynomialProgramCost f := by
  unfold polynomialProgramCost
  exact Nat.find_spec (p := fun s => ∃ (r : ℕ) (p : Program F I r) (o : Fin r),
    registerPolynomial p o = f ∧ p.cost = s) _

theorem polynomialProgramCost_le {r : ℕ} (p : Program F I r) (o : Fin r) :
    polynomialProgramCost (registerPolynomial p o) ≤ p.cost :=
  Nat.find_min' (p := fun s => ∃ (r : ℕ) (q : Program F I r) (j : Fin r),
    registerPolynomial q j = registerPolynomial p o ∧ q.cost = s) _ ⟨_, p, o, rfl, rfl⟩

/-- Compute the table entries once and feed their registers into the circuit
for the smaller universal map polynomial. -/
theorem polynomialProgramCost_bind_le (p : Family F I J) (f : MvPolynomial J F) :
    polynomialProgramCost (bind₁ (familyPolynomial p) f) ≤ p.cost + polynomialProgramCost f := by
  obtain ⟨r, q, o, hq, hc⟩ := exists_program_of_cost f
  let Q : Family F J Unit := ⟨r, q, fun _ => o⟩
  have he := familyPolynomial_compose p Q ()
  change familyPolynomial (p.compose Q) () = bind₁ (familyPolynomial p) (registerPolynomial q o) at he
  rw [hq] at he
  rw [← he]
  exact (polynomialProgramCost_le (p.compose Q).program _).trans_eq
    ((Family.cost_compose p Q).trans (congrArg (p.cost + ·) hc))

/-- A fixed multiple of `log(2N)` bounds the number of bits needed for `2N` symbols. -/
theorem clog_two_mul_le {n : ℕ} (hn : 0 < n) :
    (Nat.clog 2 (2*n) : ℝ) ≤ (2 / Real.log 2) * Real.log (2*n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ Real.log (2 * n) :=
    Real.log_le_log (by norm_num) (by linarith)
  have htwo : (1:ℝ) ≤ (2 * n : ℕ) := by simp only [Nat.cast_mul, Nat.cast_ofNat]; linarith
  have h := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) htwo)
  rw [← Real.natCeil_logb_natCast 2 (2*n)]
  simp only [Nat.cast_ofNat, Nat.cast_mul] at h ⊢
  unfold Real.logb at h
  have ht := (lt_div_iff₀ hl).mp (show (⌈Real.log (2 * n) / Real.log 2⌉₊ : ℝ) - 1 <
    Real.log (2*n) / Real.log 2 by linarith)
  unfold Real.logb
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  linarith

/-- Concrete polynomial programs and exact formal map identities give the
one-round cost recurrence used in the independent-set contradiction. The
integer `C` is uniform over the vertex bound and the old table width. -/
def gridTableCompressionOfCircuits
    {Addr : ℕ → Type*} (Z : (n w : ℕ) → MvPolynomial (Addr w) F)
    (a C : ℕ)
    (base : ∀ w : ℕ, 0 < w → polynomialProgramCost (Z 1 w) ≤ 2^(C*(w+1)))
    (round : ∀ n w : ℕ, 1 < n → 0 < w → ∃ w' : ℕ, 0 < w' ∧
      w' ≤ 10*w + C*Nat.clog 2 (2*n) ∧ ∃ p : Family F (Addr w) (Addr w'),
      p.cost ≤ 2^(C*(w + Nat.clog 2 (2*n))) ∧
      Z n w = bind₁ (familyPolynomial p) (Z (max 1 (n/a)) w')) :
    GridTableCompression a where
  cost n w := polynomialProgramCost (Z n w)
  pinConstant := C * max 1 (2 / Real.log 2)
  gateConstant := C * max 1 (2 / Real.log 2)
  widthConstant := C * max 1 (2 / Real.log 2)
  pin_nonneg := by positivity
  gate_nonneg := by positivity
  width_nonneg := by positivity
  finalCost w hw := by
    have h : 1 ≤ (2 / Real.log 2) * Real.log 2 := by
      rw [div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2)))]; norm_num
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hbit := le_trans h (mul_le_mul_of_nonneg_right (le_max_right 1 _) hl)
    have hb := (Nat.cast_le (α := ℝ)).mpr (base w hw)
    rw [Nat.cast_pow, ← Real.rpow_natCast] at hb
    push_cast at hb
    apply hb.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _)) hbit
  step n w hn hw := by
    obtain ⟨w', hw', hsize, p, hcost, he⟩ := round n w hn hw
    let m := max 1 (n/a)
    let L := Real.log (2*n)
    let k : ℝ := max 1 (2 / Real.log 2)
    have hL : 0 ≤ L := Real.log_nonneg (by
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn.le
      linarith)
    have hbits : (Nat.clog 2 (2*n) : ℝ) ≤ k*L :=
      (clog_two_mul_le (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL)
    refine ⟨w', hw', ?_, ?_⟩
    · have h := (Nat.cast_le (α := ℝ)).mpr hsize
      push_cast at h
      apply h.trans
      rw [mul_assoc]
      gcongr
    · have hc : (p.cost : ℝ) ≤ (2:ℝ)^((C:ℝ)*k*(w+L)) := calc
        (p.cost : ℝ) ≤ ((2^(C*(w + Nat.clog 2 (2*n))) : ℕ) : ℝ) := by exact_mod_cast hcost
        _ = (2:ℝ)^((C:ℝ)*((w:ℝ)+Nat.clog 2 (2*n))) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast]; push_cast; rfl
        _ ≤ _ := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [mul_add]
          exact add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _)) hbits
      rw [he]
      have h := (Nat.cast_le (α := ℝ)).mpr (polynomialProgramCost_bind_le p (Z m w'))
      rw [Nat.cast_add] at h
      exact h.trans (add_le_add_left hc _)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGrid.GridPinEdgeless
section
/-! # The edgeless case in the independent-set grid lower bound

For an edgeless graph all occupancy bits are independent. Its polynomial
therefore has a linear-size exact formula. A family satisfying the Tree border
lower bound eventually has an edge, so both classes of its grid are nonempty.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped BigOperators Classical
namespace IndependentSetGrid

open PlanarPatch MvPolynomial Filter

variable {m n : ℕ}

/-- For an edgeless bipartite graph the polynomial is a product of linear forms,
one factor for every vertex, including isolated vertices. -/
theorem polynomial_edgeless {R : Type*} [CommSemiring R] {E : Fin m → Fin n → Prop}
    (h : ∀ i j, ¬E i j) :
    polynomial (R := R) E = ∏ v : Fin m ⊕ Fin n, (X (v,false) + X (v,true)) := by
  have hi (b : Bits m n) : Independent E b := fun i j he => (h i j he).elim
  rw [polynomial, generatingSum, Fintype.prod_sum_type]
  simp only [hi, ite_true, Fintype.sum_prod_type]
  calc
    _ = (∑ b : Fin m → Bool, ∏ i, X (R := R) (Sum.inl i,b i)) *
        ∑ b : Fin n → Bool, ∏ j, X (R := R) (Sum.inr j,b j) :=
      (Fintype.sum_mul_sum _ _).symm
    _ = _ := by
      rw [← Fintype.prod_sum (fun (i : Fin m) (b : Bool) => X (R := R) (Sum.inl (β := Fin n) i,b)),
        ← Fintype.prod_sum (fun (j : Fin n) (b : Bool) => X (R := R) (Sum.inr (α := Fin m) j,b))]
      simp [add_comm]

variable {F : Type*} [Field F]

private theorem pairProduct_formula {I : Type*} (r : ℕ) (v : Fin r → I) :
    HasFormula (2*r+1)
      (∏ i, (X (R := F) (v i,false) + X (v i,true))) := by
  induction r with
  | zero => simpa using HasFormula.const (I := I × Bool) (1 : F)
  | succ r ih =>
    rw [Fin.prod_univ_succ]
    exact (((HasFormula.input (F := F) (v 0,false)).add
      (HasFormula.input (v 0,true))).mul (ih (fun i => v i.succ))).mono (by omega)

/-- One addition and at most one multiplication per graph vertex suffice. -/
theorem programCost_edgeless {E : Fin m → Fin n → Prop} (h : ∀ i j, ¬E i j) :
    polynomialProgramCost (polynomial (R := F) E) ≤ 2*(m+n) := by
  rw [polynomial_edgeless h]
  let L := Fin m ⊕ Fin n
  let e := (Fintype.equivFin L).symm
  have hprod := pairProduct_formula (F := F) (Fintype.card L) e
  rw [Equiv.prod_comp e (fun v => X (R := F) (v,false) + X (v,true))] at hprod
  obtain ⟨P,hP,hC⟩ := hprod
  have bound := polynomialProgramCost_le P.compile.program P.compile.output
  rw [registerPolynomial_compile, hP, P.compile.cost_eq] at bound
  have hc : Fintype.card L = m+n := by simp [L]
  rw [hc] at hC
  exact bound.trans (by omega)

/-- A stretched-exponential degree-component border lower bound forces an edge
for all sufficiently large graph orders. -/
theorem eventually_exists_edge [Infinite F] (m k : ℕ → ℕ)
    (E : (n : ℕ) → Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n in atTop, m n + k n = n)
    {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ᶠ n in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^δ))
      (polynomial (R := F) (E n))) :
    ∀ᶠ n in atTop, ∃ i j, E n i j := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have gap := eventually_grid_exponent_lt (N := id) (p := 0) (δ := δ) (by norm_num) (by simpa using hδ)
    (inv_pos.mpr hlog) (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      change 0 < n ∧ (n:ℝ) ≤ (n:ℝ)^2/4 + 2*n
      exact ⟨hn, by nlinarith [sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]⟩)
  filter_upwards [gap, order, lower, eventually_gt_atTop (0 : ℕ)] with n hgap hn hl hpos
  by_contra! hedges
  obtain ⟨r,P,o,hP,hC⟩ := exists_program_of_cost (polynomial (R := F) (E n))
  have hc := programCost_edgeless (F := F) hedges
  rw [hn, ← hC] at hc
  have hborder := (degreeBorderSize_le_program n P o).trans hc
  rw [hP] at hborder
  have hlower : (2:ℝ)^((n:ℝ)^δ) ≤ 2*n := by
    change _ ≤ (degreeBorderSize n _ : ℝ) at hl
    exact hl.trans (by exact_mod_cast hborder)
  have hlogb : Real.logb 2 (2*(n:ℝ)) < (n:ℝ)^δ := by
    simpa [Real.logb, div_eq_inv_mul, id] using hgap
  exact ((Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) (by positivity)).mp hlogb).not_ge hlower

/-- Both dimensions of the rectangular grid are eventually positive. -/
theorem eventually_positive_classes [Infinite F] (m k : ℕ → ℕ)
    (E : (n : ℕ) → Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n in atTop, m n + k n = n)
    {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ᶠ n in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^δ))
      (polynomial (R := F) (E n))) :
    ∀ᶠ n in atTop, 0 < m n ∧ 0 < k n := by
  filter_upwards [eventually_exists_edge m k E order hδ lower] with n ⟨i,j,_⟩
  exact ⟨Nat.zero_lt_of_lt i.isLt, Nat.zero_lt_of_lt j.isLt⟩

end IndependentSetGrid

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedWitnessBorder
section
/-! # The circuit-size bound throughout one characteristic

These results specialize the degree-component border model to the signed universal
polynomial. They transport a lower bound from one field to all fields of its
characteristic with the same exponent and the same threshold length.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

/-- In a fixed characteristic the signed witness has the same geometric border complexity
in each degree, independently of the coefficient field. -/
theorem signedWitnessBorderSize_eq_of_charP (F G : Type*) [Field F] [Field G] (p n : ℕ)
    [CharP F p] [CharP G p] :
    degreeBorderSize n (signedWitnessPolynomial F n) =
      degreeBorderSize n (signedWitnessPolynomial G n) := by
  simpa only [map_signedWitnessPolynomial] using
    (degreeBorderSize_eq_of_charP F G p n (signedWitnessPolynomial ℤ n))

/-- The degree-component stretched-exponential estimate over one field. -/
def SignedWitnessHardness (F : Type*) [Field F] (ε : ℝ) : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, DegreeBorderSizeAtLeast n ((2 : ℝ) ^ ((n : ℝ) ^ ε))
    (signedWitnessPolynomial F n)

/-- The field change preserves every single length that satisfies the lower bound. -/
theorem signedWitnessHardness_iff_of_charP (F G : Type*) [Field F] [Field G] (p : ℕ)
    [CharP F p] [CharP G p] (ε : ℝ) :
    SignedWitnessHardness F ε ↔ SignedWitnessHardness G ε :=
  Filter.eventually_congr (Filter.Eventually.of_forall fun n ↦ by
    unfold DegreeBorderSizeAtLeast
    rw [signedWitnessBorderSize_eq_of_charP F G p n])

end SpectralBooks
end LinearAlgebra
end OAI
end
end
end

-- PART OAI.SpectralParts.P26
section


-- MODULE OAI.Fused.B0156x0
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.CompanionPaidFromProfile
section
/-! Convert the original crossing's explicit selectors and shared wire strings to
the companion's paid identity at the original block width. -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace CompanionBridge

open scoped BigOperators Classical
open Crossing
noncomputable section
variable {D m A b : ℕ} {K : Type*} [Field K] {budget : ℝ}

private def external (x : OAI.Computability.BorderVNP.Crossing.Ports (fun _ : Fin D × Bool => m)) :
    (v : AxisSite D) → AxisLeg m v
  | none => ()
  | some p => x p

private def portValue (v : AxisSite D) :
    ((p : {p : Fin D × Bool // some p = v}) → BitString m) → AxisLeg m v :=
  match v with
  | none => fun _ => ()
  | some p => fun x => x ⟨p,rfl⟩

def net {n : ℕ} (w : Fin n → Wire (AxisSite D)) :
    OAI.Computability.BorderVNP.Crossing.Network D (Fin D × Bool) (fun _ => m) where
  Site := AxisSite D
  Edge := Fin n
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := (w e).left
  dst e := (w e).right
  width e := (w e).width
  attach := some
  position v := -axisPoint v
  in_ball v := by
    simpa only [norm_neg, Metric.mem_closedBall, dist_zero_right] using axisPoint_in_ball v

theorem placed {n : ℕ} (w : Fin n → Wire (AxisSite D)) :
    (net (m:=m) w).PlacedAt OAI.Computability.BorderVNP.Crossing.antipodalPosition := by
  rintro ⟨i,b⟩
  cases b <;> simp [net, axisPoint, OAI.Computability.BorderVNP.Crossing.antipodalPosition, EuclideanSpace.single, PiLp.single_neg]

private def tables {n : ℕ} (w : Fin n → Wire (AxisSite D)) (T : LocalTables (B:=AxisLeg m) w K) :
    (net (m:=m) w).Tables K :=
  fun v internal ports => T v (portValue v ports) (fun e t =>
    internal ⟨e,t.property.imp Eq.symm Eq.symm⟩ t.val)

private theorem net_value {n : ℕ} (w : Fin n → Wire (AxisSite D)) (T : LocalTables (B:=AxisLeg m) w K)
    (x : OAI.Computability.BorderVNP.Crossing.Ports (fun _ : Fin D × Bool => m)) :
    (net w).value (tables w T) x = network w T (external x) := by
  classical
  unfold OAI.Computability.BorderVNP.Crossing.Network.value network
  let E : (net (m:=m) w).Assignment ≃ ((e : Fin n) → BitString (w e).width) := Equiv.refl _
  refine Fintype.sum_equiv E _ _ fun s => ?_
  let sites : (net (m:=m) w).Site ≃ AxisSite D := Equiv.refl _
  refine Fintype.prod_equiv sites _ _ fun v => ?_
  change AxisSite D at v
  cases v <;> rfl

private theorem tensor_eq (x : OAI.Computability.BorderVNP.Crossing.Ports (fun _ : Fin D × Bool => m)) :
    OAI.Computability.BorderVNP.Crossing.antipodalTensor K D m x = crossingTensor K D m (external x) := by
  simp only [OAI.Computability.BorderVNP.Crossing.antipodalTensor, crossingTensor, crossingEntry_eq_indicator, funext_iff, external]

private theorem cost_eq {n : ℕ} (w : Fin n → Wire (AxisSite D)) :
    (net (m:=m) w).cost = ∑ e, wireCost (fun s t => dist (axisPoint s) (axisPoint t)) (w e) := by
  unfold OAI.Computability.BorderVNP.Crossing.Network.cost
  let edges : (net (m:=m) w).Edge ≃ Fin n := Equiv.refl _
  refine Fintype.sum_equiv edges _ _ fun i => ?_
  simp [net, edges, wireCost]
  rfl

/-- The selector budget on each one-letter profile already pays the full one-copy selector. -/
private theorem oneHot (S : CrossingNetworkSum K D m A budget) (a : Fin A) :
    profileWireCost S.count S.wires (fun i => if i = a then 1 else 0) 1 b =
      (net (m:=m) (S.wires a)).cost + 2*D*b := by
  have unitDist (v : Fin D × Bool) : dist (axisPoint none) (axisPoint (some v)) = 1 := by
    rcases v with ⟨i,t⟩
    cases t <;> simp [axisPoint]
  rw [cost_eq, profileWireCost]
  congr 1
  · rw [Finset.sum_eq_single a]
    · simp [wireCost]
    · intro i _ h
      simp [h]
    · simp
  · simp only [Nat.one_mul, unitDist, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- A one-copy paid identity over exactly the same scalar field at exactly the certified width. -/
theorem paidIdentity_of_profile (hD : 2 ≤ D) (h : HasProfileShortening K D) :
    ∃ m > 0, Nonempty (OAI.Computability.BorderVNP.Crossing.PaidIdentity K D m) := by
  classical
  obtain ⟨m,A,b,B,ν,S,code,hm,_hA,hν,_hν',save⟩ := h
  have logWidth : Nat.clog 2 A ≤ b := by
    apply Nat.clog_le_of_le_pow
    simpa [BitString] using Fintype.card_le_of_injective _ code.injective
  let cap : ℝ := (1-ν)*2*D*m - 2*D*b
  refine ⟨m,hm,⟨{
    count := A
    net := fun a => net (m:=m) (S.wires a)
    table := fun a => tables (S.wires a) (S.tables a)
    placed := fun a => placed (S.wires a)
    identity := ?_
    cap := cap
    cost_le := ?_
    strict := ?_ }⟩⟩
  · intro x
    rw [tensor_eq, S.realizes]
    exact Finset.sum_congr rfl fun a _ => (net_value (S.wires a) (S.tables a) x).symm
  · intro a
    have step := (save 1 (fun i => if i = a then 1 else 0) (by simp)).1
    rw [oneHot, Nat.cast_one, mul_one] at step
    dsimp [cap]
    linarith
  · have scale : 0 < 2*(D : ℝ)*m := by
      have : 0 < D := by omega
      positivity
    have round : 2*(D:ℝ)*(Nat.clog 2 A : ℝ) ≤ 2*D*b := by gcongr
    dsimp [cap]
    nlinarith [mul_pos hν scale]

theorem companionProfile (hD : 2 ≤ D) (h : HasProfileShortening K D) :
    OAI.Computability.BorderVNP.Crossing.HasProfileShortening K := by
  obtain ⟨m,hm,⟨e⟩⟩ := paidIdentity_of_profile hD h
  exact ⟨D,hD,m,hm,e.profileShortening (by omega) hm⟩

end
end CompanionBridge

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CompanionProfileScalarExtension
section
/-! Transport the certified one-copy decomposition to the field where the companion
measures its image closure. Every table entry is mapped by the supplied ring homomorphism. -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace CompanionBridge

open scoped BigOperators Classical
open OAI.Computability.BorderVNP.Crossing
noncomputable section
variable {K L : Type*} [Field K] [Field L] {D m : ℕ}

def mapPaid (φ : K →+* L) (e : PaidIdentity K D m) : PaidIdentity L D m where
  count := e.count
  net := e.net
  table := fun a v s x => φ (e.table a v s x)
  placed := e.placed
  identity x := by
    calc
      antipodalTensor L D m x = φ (antipodalTensor K D m x) := by simp [antipodalTensor, apply_ite]
      _ = φ (∑ a, (e.net a).value (e.table a) x) := congrArg φ (e.identity x)
      _ = ∑ a, (e.net a).value (fun v s u => φ (e.table a v s u)) x := by
        simp [Network.value, Network.read, map_sum, map_prod]
  cap := e.cap
  cost_le := e.cost_le
  strict := e.strict

theorem companionProfile_map (φ : K →+* L) (hD : 2 ≤ D) (h : Crossing.HasProfileShortening K D) :
    OAI.Computability.BorderVNP.Crossing.HasProfileShortening L := by
  obtain ⟨m,hm,⟨e⟩⟩ := paidIdentity_of_profile hD h
  exact ⟨D,hD,m,hm,(mapPaid φ e).profileShortening (by omega) hm⟩

theorem companionProfile_algebraicClosure (hD : 2 ≤ D) (h : Crossing.HasProfileShortening K D) :
    OAI.Computability.BorderVNP.Crossing.HasProfileShortening (AlgebraicClosure K) :=
  companionProfile_map (algebraMap K (AlgebraicClosure K)) hD h

end
end CompanionBridge

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.RawPriceTransport
section
/-! # Transport and collapse for an actual spectral point

A move of one index uses one wire of the appropriate dimension. Adding such
moves gives the transport inequality for any two placements in the finite
site set. Moving indices across wires of price zero preserves the price.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section
open scoped NNReal

variable {I J : Type} {K : Type*} [Fintype I] [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)

/-- Binary wire distance in the placement supplied by a scaled spectral point. -/
def rawWireDistance (s t : J) : ℝ :=
  rawLogPrice φ c ((Raw.diagonal (Fin 2) K (Fin 2)).group ![s, t])

theorem rawWireDistance_symm (s t : J) : rawWireDistance φ c s t = rawWireDistance φ c t s := by
  unfold rawWireDistance rawLogPrice
  rw [ofRaw_eq_iff.mpr (Raw.grouped_wire_symm K (Fin 2) s t)]

private theorem diagonal_pair_ne_zero (D : Type) [Fintype D] [Nonempty D] :
    (Raw.diagonal (Fin 2) K D).coeff ≠ 0 := by
  classical
  let d := Classical.arbitrary D
  intro hzero
  have h := congrFun hzero (fun _ => d)
  have he (a : D) : (fun _ : Fin 2 => d) = (fun _ => a) ↔ d = a :=
    ⟨fun h => congrFun h 0, by rintro rfl; rfl⟩
  change (Raw.diagonal (Fin 2) K D).coeff (fun _ => d) = (0 : K) at h
  simp [Raw.diagonal, he] at h

omit [Nonempty J] in
/-- At a single occupied site the tensor is an ordinary vector, supplied by a
local map from the one-dimensional unit. -/
theorem Raw.group_const_restricts_one (T : Raw.{0} I K) (s : J) :
    (T.group (fun _ => s)).Restricts (Raw.one J K) := by
  classical
  let M (j : J) (b : (T.group (fun _ => s)).Leg j) (_ : (Raw.one J K).Leg j) : K :=
    if h : s = j then T.coeff (fun i => b ⟨i, h⟩) else 1
  refine ⟨M, fun x => ?_⟩
  let (j : J) : Unique ((Raw.one J K).Leg j) := inferInstanceAs (Unique PUnit)
  rw [Fintype.sum_unique]
  change T.coeff (fun i => x s ⟨i, rfl⟩) = 1 * ∏ j, M j (x j) PUnit.unit
  rw [one_mul, Finset.prod_eq_single s]
  · simp [M]
  · intro j _ hj
    simp [M, Ne.symm hj]
  · simp

/-- A placement with all indices at one point has price zero. -/
theorem rawLogPrice_const (hc : 0 ≤ c) (T : Raw.{0} I K) (s : J) :
    rawLogPrice φ c (T.group (fun _ => s)) = 0 := by
  apply le_antisymm _ (rawLogPrice_nonneg φ hc _)
  have h := rawLogPrice_mono φ hc (T.group_const_restricts_one s)
  simpa [rawLogPrice, φ.property.2.1] using h

@[simp] theorem rawWireDistance_self (hc : 0 ≤ c) (s : J) : rawWireDistance φ c s s = 0 := by
  have h : (![s, s] : Fin 2 → J) = fun _ => s := by funext i; fin_cases i <;> rfl
  simpa only [rawWireDistance, h] using rawLogPrice_const φ c hc (Raw.diagonal (Fin 2) K (Fin 2)) s

/-- The price increase under one move is bounded by the binary wire distance
times the base-two logarithm of the transported local dimension. -/
theorem rawLogPrice_move_le (hc : 0 ≤ c) (T : Raw.{0} I K) (hT : T.coeff ≠ 0)
    (a b : I → J) (i : I) (hagree : ∀ j, j ≠ i → a j = b j) :
    rawLogPrice φ c (T.group b) ≤ rawLogPrice φ c (T.group a) +
      rawWireDistance φ c (a i) (b i) * Real.logb 2 (Fintype.card (T.Leg i)) := by
  classical
  obtain ⟨x, _⟩ : ∃ x, T.coeff x ≠ 0 := by
    by_contra! h
    exact hT (funext h)
  let : Nonempty (T.Leg i) := ⟨x i⟩
  let f := ![a i, b i]
  have hd := ((Raw.diagonal (Fin 2) K (T.Leg i)).group_ne_zero_iff f).mpr
    (diagonal_pair_ne_zero (K := K) (T.Leg i))
  have h := rawLogPrice_mono φ hc (Raw.move_restricts_with_wire T a b i hagree)
  rw [rawLogPrice_mul φ c _ _ ((T.group_ne_zero_iff a).mpr hT) hd,
    rawLogPrice_group_diagonal] at h
  exact h

/-- Transporting one end of a binary wire through a third site gives the
triangle inequality for its price. -/
theorem rawWireDistance_triangle (hc : 0 ≤ c) (s t u : J) :
    rawWireDistance φ c s u ≤ rawWireDistance φ c s t + rawWireDistance φ c t u := by
  let W := Raw.diagonal (Fin 2) K (Fin 2)
  have h := rawLogPrice_move_le φ c hc W (diagonal_pair_ne_zero (Fin 2))
    ![s, t] ![s, u] 1 (by intro i hi; fin_cases i <;> simp_all)
  simpa [W, rawWireDistance, Raw.diagonal, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    using h

/-- The transport inequality from the preliminaries, derived from local linear maps. -/
theorem rawLogPrice_transport (hc : 0 ≤ c) (T : Raw.{0} I K) (x y : I → J) :
    |rawLogPrice φ c (T.group x) - rawLogPrice φ c (T.group y)| ≤
      ∑ i, rawWireDistance φ c (x i) (y i) * Real.logb 2 (Fintype.card (T.Leg i)) := by
  by_cases hT : T.coeff = 0
  · have h (a : I → J) : (T.group a).coeff = 0 := funext fun y => congrFun hT _
    rw [rawLogPrice_zero φ c _ (h x), rawLogPrice_zero φ c _ (h y), sub_self, abs_zero]
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (rawLogPrice_nonneg φ hc _)
    rcases (Fintype.card (T.Leg i)).eq_zero_or_pos with hi | hi
    · simp [hi]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hi)
  · exact abs_price_sub_le_transport _ _ _ (rawWireDistance_symm φ c)
      (rawLogPrice_move_le φ c hc T hT) x y

/-- Regrouping any number of indices over zero-distance pairs preserves their price. -/
theorem rawLogPrice_eq_of_collapsed (hc : 0 ≤ c) (T : Raw.{0} I K) (x y : I → J)
    (h : ∀ i, rawWireDistance φ c (x i) (y i) = 0) :
    rawLogPrice φ c (T.group x) = rawLogPrice φ c (T.group y) := by
  have ht := rawLogPrice_transport φ c hc T x y
  simpa [h, sub_eq_zero] using ht

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SiteTensor.WireProduct
section
/-! # The identity term of an exterior split

Separating the two exterior labels into a wire identifies the grouped identity
term with the product of the original marked tensor and the placed diagonal.
The local coordinate identifications allow all three sites to coincide.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

variable {I J Q : Type} {K : Type*} {A : I → Type}
variable [Fintype I] [Fintype J] [Fintype Q] [∀ i, Fintype (A i)] [CommSemiring K]

/-- Grouping a marked coefficient array tensored with an identity factors
sitewise into the marked array and its independent wire. -/
theorem grouped_split_eq_mul (T : (∀ i, A i) → Q → K) (H : Type) [Fintype H] [DecidableEq H]
    (σ : I → J) (c a b : J) :
    ofRaw ((split A Q H (fun x i α β => T x i * if α = β then 1 else 0)).group
      (placeSplit σ c a b)) =
      ofRaw ((marked A Q T).group (placeMark σ c)) * ofRaw (wire K H a b) := by
  let S := (split A Q H (fun x i α β => T x i * if α = β then 1 else 0)).group
    (placeSplit σ c a b)
  let U := (marked A Q T).group (placeMark σ c)
  let W := wire K H a b
  let mark (j : J) (x : S.Leg j) : U.Leg j := fun t => match t with
    | ⟨.inl i,h⟩ => x ⟨.inl i,h⟩
    | ⟨.inr (),h⟩ => x ⟨.inr 0,h⟩
  let ends (j : J) (x : S.Leg j) : W.Leg j := fun ⟨t,h⟩ =>
    match t,h with
    | 0,h => x ⟨.inr 1,h⟩
    | 1,h => x ⟨.inr 2,h⟩
  let join (j : J) (y : U.Leg j × W.Leg j) : S.Leg j := fun t => match t with
    | ⟨.inl i,h⟩ => y.1 ⟨.inl i,h⟩
    | ⟨.inr 0,h⟩ => y.1 ⟨.inr (),h⟩
    | ⟨.inr 1,h⟩ => y.2 ⟨0,h⟩
    | ⟨.inr 2,h⟩ => y.2 ⟨1,h⟩
  let e (j : J) : S.Leg j ≃ (U.mul W).Leg j := {
    toFun := fun x => (mark j x, ends j x)
    invFun := join j
    left_inv := by
      intro x
      funext ⟨k,h⟩
      rcases k with i | i
      · rfl
      · fin_cases i <;> rfl
    right_inv := by
      intro y
      apply Prod.ext
      · funext ⟨k,h⟩
        rcases k with i | ⟨⟩ <;> rfl
      · funext ⟨i,h⟩
        fin_cases i <;> rfl }
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  let labels (t : Fin 2) : H := (ends _ (x (![a,b] t))) ⟨t,rfl⟩
  change _ * (if labels 0 = labels 1 then (1 : K) else 0) =
    _ * (Raw.diagonal (Fin 2) K H).coeff labels
  congr 1
  rw [Raw.diagonal_coeff_at (K := K) (1 : Fin 2) labels]
  congr 1
  exact propext ⟨fun h i => by fin_cases i <;> first | exact h | rfl, fun h => h 0⟩

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.TensorRestrictionSpecialize
section
/-! # Finite fields of definition of tensor restrictions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators

namespace SiteTensor.Raw

universe v
variable {I F L : Type*} [Fintype I] [Field F] [Field L] [Algebra F L]

/-- The matrices witnessing a tensor restriction over a field extension can be
chosen over a finite extension inside the algebraic closure of the ground field. -/
theorem exists_finite_restriction_of_mapScalars {X Y : Raw.{v} I F}
    (h : (X.mapScalars (algebraMap F L)).Restricts (Y.mapScalars (algebraMap F L))) :
    ∃ S : IntermediateField F (AlgebraicClosure F), FiniteDimensional F S ∧
      (X.mapScalars (algebraMap F S)).Restricts (Y.mapScalars (algebraMap F S)) := by
  classical
  obtain ⟨M, hM⟩ := h
  let V := Σ i, X.Leg i × Y.Leg i
  let a : V → L := fun ⟨i, x, y⟩ => M i x y
  obtain ⟨b, hb⟩ := exists_specialization (F := F) (AlgebraicClosure F) a
  let S := IntermediateField.adjoin F (Set.range b)
  refine ⟨S, IntermediateField.finiteDimensional_adjoin
    (fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral), ?_⟩
  let B (v : V) : S := ⟨b v, IntermediateField.subset_adjoin F _ ⟨v, rfl⟩⟩
  refine ⟨fun i x y => B ⟨i, x, y⟩, fun x => ?_⟩
  let p : MvPolynomial V F := MvPolynomial.C (X.coeff x) -
    ∑ y, MvPolynomial.C (Y.coeff y) * ∏ i, MvPolynomial.X ⟨i, x i, y i⟩
  have hp : MvPolynomial.aeval a p = 0 := by
    simp [p, a, sub_eq_zero]
    exact hM x
  apply Subtype.ext
  have hx := hb p hp
  simp [p, sub_eq_zero] at hx
  simp [B, Raw.mapScalars]
  exact hx

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.Fused.B0114x0
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.TangentAxes
section
/-!
# Orthogonal axes in the tangent cone

The logarithms of endpoints of unit diameters through a common center give
opposite pairs in the tangent cone. If distinct diameters have all four endpoint
distances at most `√2`, their cone pairings vanish.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction

/-- The four cross-distance bounds between each two diameters yield orthogonal
axes of the prescribed radius based at the common midpoint. -/
theorem axisLogs_orthogonal_of_radius {X : Type*} [MetricSpace X] {D : ℕ}
    (h : CATZero X) (o : X) (x : Fin D → Bool → X)
    {r : ℝ} (hr : 0 ≤ r) (hrad : ∀ i a, dist o (x i a) = r)
    (hdiam : ∀ i, dist (x i false) (x i true) = 2 * r)
    (hcross : ∀ i j, i ≠ j → ∀ a b, dist (x i a) (x j b) ≤ r * Real.sqrt 2) :
    (∀ i a, (TangentCone.coneData h o).normSq (TangentCone.log h o (x i a)) = r ^ 2) ∧
    (∀ i, (TangentCone.coneData h o).Opposite
      (TangentCone.log h o (x i false)) (TangentCone.log h o (x i true))) ∧
    (∀ i j, i ≠ j → ∀ a b, (TangentCone.coneData h o).pairing
      (TangentCone.log h o (x i a)) (TangentCone.log h o (x j b)) = 0) := by
  have hop (i) : (TangentCone.coneData h o).Opposite
      (TangentCone.log h o (x i false)) (TangentCone.log h o (x i true)) := by
    have hm : o = CATZero.mid h (x i false) (x i true) := by
      apply CATZero.eq_segment_of_dist h (by norm_num : 1 / 2 ∈ Set.Icc (0 : ℝ) 1)
      · rw [dist_comm, hrad, hdiam]
        ring
      · rw [hrad, hdiam]
        ring
    rw [hm]
    exact TangentCone.opposite_mid_logs h _ _
  refine ⟨fun i a => by rw [TangentCone.normSq_log, hrad], hop, ?_⟩
  intro i j hij a b
  have hnonneg (s : Bool) : 0 ≤ (TangentCone.coneData h o).pairing
      (TangentCone.log h o (x i s)) (TangentCone.log h o (x j b)) := by
    have hp := TangentCone.pairing_log_ge h o (x i s) (x j b)
    rw [hrad, hrad] at hp
    have hd := (sq_le_sq₀ dist_nonneg (mul_nonneg hr (Real.sqrt_nonneg 2))).2 (hcross i j hij s b)
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hd
    linarith
  have hsum := (TangentCone.coneData h o).opposite_pairing (TangentCone.catZero h o)
    (hop i) (TangentCone.log h o (x j b))
  cases a <;> linarith [hnonneg false, hnonneg true]

/-- Unit-normalized endpoint data give orthogonal unit logarithms. -/
theorem axisLogs_orthogonal {X : Type*} [MetricSpace X] {D : ℕ}
    (h : CATZero X) (o : X) (x : Fin D → Bool → X)
    (hrad : ∀ i a, dist o (x i a) = 1)
    (hdiam : ∀ i, dist (x i false) (x i true) = 2)
    (hcross : ∀ i j, i ≠ j → ∀ a b, dist (x i a) (x j b) ≤ Real.sqrt 2) :
    (∀ i a, (TangentCone.coneData h o).normSq (TangentCone.log h o (x i a)) = 1) ∧
    (∀ i, (TangentCone.coneData h o).Opposite
      (TangentCone.log h o (x i false)) (TangentCone.log h o (x i true))) ∧
    (∀ i j, i ≠ j → ∀ a b, (TangentCone.coneData h o).pairing
      (TangentCone.log h o (x i a)) (TangentCone.log h o (x j b)) = 0) := by
  simpa using axisLogs_orthogonal_of_radius h o x zero_le_one hrad
    (by simpa using hdiam) (by simpa using hcross)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TangentFlat
section
/-!
# The Euclidean flat forced by the marked-site inequality

The marked sites are the origin and the signed standard basis vectors.
When the maximal stretch of a nonconstant placement is bounded by the
average stretch of its diameters, the completed CAT(0) tangent cone at its
origin contains an isometric Euclidean space of the prescribed dimension.
This is the metric conclusion in Lemma `axis-rigidity`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Crossing

/-- The sum of the wire distances of the `D` diameters, i.e. the price
of the crossing tensor with one bit on each wire. -/
def diameterSum {D : ℕ} {X : Type*} [MetricSpace X] (y : AxisSite D → X) : ℝ :=
  ∑ i, dist (y (some (i, false))) (y (some (i, true)))

private theorem origin_dist_axisPoint {D : ℕ} (i : Fin D) (b : Bool) :
    dist (axisPoint none) (axisPoint (some (i, b))) = 1 := by
  cases b <;> simp [axisPoint]

private theorem dist_axisPoint_of_ne {D : ℕ} {i j : Fin D} (hij : i ≠ j) (a b : Bool) :
    dist (axisPoint (some (i, a))) (axisPoint (some (j, b))) = Real.sqrt 2 := by
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num), dist_eq_norm, norm_sub_sq_real]
  cases a <;> cases b <;> norm_num [axisPoint, EuclideanSpace.inner_single_left, hij]

/-- Rigidity with the original diameter-average factor. The nonconstant
placement hypothesis follows in a normalized spectral space from the tree
bound and the positive price of the full diagonal. -/
theorem exists_tangent_flat_of_diameter_average {X : Type*} [MetricSpace X] (h : CATZero X)
    {D : ℕ} (hD : 0 < D) (y : AxisSite D → X)
    (hpos : ∃ p q, 0 < dist (y p) (y q))
    (hcontract : ∀ p q, dist (y p) (y q) ≤
      diameterSum y / (2 * D) * dist (axisPoint p) (axisPoint q)) :
    ∃ f : EuclideanSpace ℝ (Fin D) → TangentCone h (y none), Isometry f := by
  let r := diameterSum y / (2 * D)
  obtain ⟨p, q, hpq⟩ := hpos
  have hr : 0 < r := by
    by_contra! hr
    exact (not_le_of_gt hpq) ((hcontract p q).trans (mul_nonpos_of_nonpos_of_nonneg hr dist_nonneg))
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  let x (i : Fin D) (a : Bool) := y (some (i, a))
  have hradius (i : Fin D) (a : Bool) : dist (y none) (x i a) ≤ r := by
    simpa only [origin_dist_axisPoint, mul_one, x, r] using hcontract none (some (i, a))
  have hsum : ∑ i, dist (x i false) (x i true) = 2 * r * D := by
    change diameterSum y = 2 * (diameterSum y / (2 * D)) * D
    field_simp
  obtain ⟨hd, hrad⟩ := axis_diameters_and_radii_of_sum (y none) x hradius hsum
  have hc (i j : Fin D) (hij : i ≠ j) (a b : Bool) : dist (x i a) (x j b) ≤ r * Real.sqrt 2 := by
    simpa only [dist_axisPoint_of_ne hij, x, r] using hcontract (some (i, a)) (some (j, b))
  obtain ⟨hn, hop, horth⟩ := axisLogs_orthogonal_of_radius h (y none) x hr.le hrad hd hc
  let T := TangentCone.coneData h (y none)
  let v (i : Fin D) (b : Bool) := TangentCone.log h (y none) (x i b)
  let u (i : Fin D) (b : Bool) := T.scale r⁻¹ (v i b)
  have hrinv : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  have hu (i : Fin D) (b : Bool) : T.normSq (u i b) = 1 := by
    change T.normSq (T.scale r⁻¹ (v i b)) = 1
    rw [T.normSq_scale hrinv, show T.normSq (v i b) = r ^ 2 from hn i b]
    field_simp
  apply exists_isometry_of_orthogonal_axes T (TangentCone.catZero h (y none)) u hu
  · intro i
    refine ⟨(hu i false).trans (hu i true).symm, ?_⟩
    change T.pairing (T.scale r⁻¹ (v i false)) (T.scale r⁻¹ (v i true)) = -T.normSq (u i false)
    rw [T.pairing_scale hrinv hrinv, (hop i).2, hu, hn]
    field_simp
  · intro i j hij a b
    change T.pairing (T.scale r⁻¹ (v i a)) (T.scale r⁻¹ (v j b)) = 0
    rw [T.pairing_scale hrinv hrinv, show T.pairing (v i a) (v j b) = 0 from horth i j hij a b]
    ring

/-- The strict pairwise witness used before the compactness step of the
characteristic-wise alternative. -/
private theorem exists_endpoints_of_no_tangent_flat {X : Type*} [MetricSpace X] (h : CATZero X)
    {D : ℕ} (hD : 0 < D) (y : AxisSite D → X)
    (hpos : ∃ p q, 0 < dist (y p) (y q))
    (hmissing : ¬ ∃ f : EuclideanSpace ℝ (Fin D) → TangentCone h (y none), Isometry f) :
    ∃ p q : AxisSite D, p ≠ q ∧ diameterSum y <
      (2 * D / dist (axisPoint p) (axisPoint q)) * dist (y p) (y q) := by
  classical
  by_contra! hnone
  apply hmissing
  apply exists_tangent_flat_of_diameter_average h hD y hpos
  intro p q
  by_cases he : p = q
  · simp [he]
  have hsep : 0 < dist (axisPoint p) (axisPoint q) :=
    dist_pos.mpr fun heq => he (axisPoint_injective D heq)
  have hd : 0 < 2 * (D : ℝ) := by positivity
  have hp := hnone p q he
  rw [div_mul_eq_mul_div, div_le_iff₀ hsep, mul_comm (2 * (D : ℝ))] at hp
  rwa [div_mul_eq_mul_div, le_div_iff₀ hd]

/-- At least one unordered candidate wire has greater spectral price per unit
length than the average on the diameters, when the tangent flat is missing. -/
theorem exists_pair_of_no_tangent_flat {X : Type*} [MetricSpace X] (h : CATZero X)
    {D : ℕ} (hD : 0 < D) (y : AxisSite D → X)
    (hpos : ∃ p q, 0 < dist (y p) (y q))
    (hmissing : ¬ ∃ f : EuclideanSpace ℝ (Fin D) → TangentCone h (y none), Isometry f) :
    ∃ e : AxisPair D, diameterSum y < (2 * D / axisLength e) *
      dist (y e.val.out.1) (y e.val.out.2) := by
  obtain ⟨p, q, hpq, hlt⟩ := exists_endpoints_of_no_tangent_flat h hD y hpos hmissing
  let e : AxisPair D := ⟨Sym2.mk p q, by simpa using hpq⟩
  have he : Sym2.mk e.val.out.1 e.val.out.2 = Sym2.mk p q := by
    rw [Sym2.mk, Prod.mk.eta, e.val.out_eq]
  have hp := (Sym2.mk_eq_mk_iff (p := e.val.out) (q := (p, q))).1 he
  refine ⟨e, ?_⟩
  rcases hp with hp | hp
  · simpa only [axisLength, hp] using hlt
  · simpa only [axisLength, hp, Prod.swap, dist_comm (axisPoint q) (axisPoint p),
      dist_comm (y q) (y p)] using hlt

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralFlatRigidity
section
/-!
# Spectral axis rigidity in a CAT(0) extension

Restricting placement prices to an isometrically embedded space preserves each
of the spectral price laws. Thus the tangent flat furnished by the marked-site
inequality is a spectral Euclidean flat over the same field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SiteTensor HyperbolicObstruction Crossing

namespace SpectralPlacementPrices

variable {K X : Type*} [Field K]

/-- A marked placement with positive diagonal price cannot consist of
copies of one point. -/
theorem exists_dist_pos_of_diagonal_pos [MetricSpace X] (P : SpectralPlacementPrices K X)
    {I : Type} [Fintype I] [Nonempty I] (y : I → X)
    (hpos : 0 < P.price (Raw.diagonal I K (Fin 2)) y) : ∃ p q, 0 < dist (y p) (y q) := by
  classical
  by_contra! hzero
  let c : I := Classical.choice inferInstance
  have hc : y = fun _ => y c := funext fun i => dist_eq_zero.mp ((hzero i c).antisymm dist_nonneg)
  rw [hc, P.collapsed] at hpos
  exact hpos.false

end SpectralPlacementPrices

/-- The conclusion of Lemma `axis-rigidity` after extending the finite
spectral placement into a CAT(0) spectral space. Its crossing price is the
sum of the prices of the binary diameter wires. -/
theorem spectral_flat_of_diameter_average {K X : Type*} [Field K] [MetricSpace X]
    (P : SpectralPlacementPrices K X) (h : CATZero X) {D : ℕ} (hD : 0 < D)
    (y : AxisSite D → X) (hdiag : 0 < P.price (Raw.diagonal _ K (Fin 2)) y)
    (hcontract : ∀ p q, dist (y p) (y q) ≤
      diameterSum y / (2 * D) * dist (axisPoint p) (axisPoint q)) :
    Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin D))) := by
  obtain ⟨f, hf⟩ := exists_tangent_flat_of_diameter_average h hD y
    (P.exists_dist_pos_of_diagonal_pos y hdiag) hcontract
  exact ⟨(P.tangentCone h (y none)).pullback f hf⟩

/-- A missing spectral flat forces a strict excess in price per Euclidean
length on some unordered pair, even if the winning pair depends on the
initial spectral placement. -/
theorem exists_pair_of_no_spectral_flat {K X : Type*} [Field K] [MetricSpace X]
    (P : SpectralPlacementPrices K X) (h : CATZero X) {D : ℕ} (hD : 0 < D)
    (y : AxisSite D → X) (hdiag : 0 < P.price (Raw.diagonal _ K (Fin 2)) y)
    (hmissing : ¬ Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin D)))) :
    ∃ e : AxisPair D, diameterSum y < (2 * D / axisLength e) *
      dist (y e.val.out.1) (y e.val.out.2) := by
  apply exists_pair_of_no_tangent_flat h hD y (P.exists_dist_pos_of_diagonal_pos y hdiag)
  rintro ⟨f, hf⟩
  exact hmissing ⟨(P.tangentCone h (y none)).pullback f hf⟩

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0148
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetHardness
section
/-! # Stretched-exponential hardness of subcubic bipartite independent-set grids

A polynomial-size projection at every larger order transfers a border-size
exponent to the corresponding homogeneous graph polynomials. The source order
for target order `N` is the integer part of the inverse polynomial growth law.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section
open Filter
open scoped Classical

structure SubcubicGrid (N : ℕ) where
  m : ℕ
  k : ℕ
  order : m + k = N
  edge : Fin m → Fin k → Prop
  row_degree : ∀ i, Fintype.card {j // edge i j} ≤ 3
  col_degree : ∀ j, Fintype.card {i // edge i j} ≤ 3

/-- In each sufficiently large order the degree component of the graph polynomial
has the stated border-size lower bound. -/
def HardSubcubicGrids (F : Type*) [Field F] (δ : ℝ) : Prop :=
  ∃ G : (N : ℕ) → SubcubicGrid N, ∀ᶠ N : ℕ in atTop,
    DegreeBorderSizeAtLeast N ((2:ℝ)^((N:ℝ)^δ)) (IndependentSetGrid.polynomial (R := F) (G N).edge)

namespace IndependentSetGraph

theorem GridProjection.borderSize_le {F σ : Type*} [Field F] {N : ℕ} {f : MvPolynomial σ F}
    (G : GridProjection F σ f N) (d : ℕ) :
    degreeBorderSize d f ≤ 2*(N+1)^2*degreeBorderSize N (IndependentSetGrid.polynomial (R := F) G.edge) := by
  have hh := IndependentSetGrid.polynomial_isHomogeneous (R := F) G.edge
  rw [G.size_eq] at hh
  have h := degreeBorderSize_projection_le N d G.pin _ hh
  change degreeBorderSize d (IndependentSetGraph.project G.pin _) ≤ _ at h
  simpa only [G.identity] using h

private def GridProjection.grid {R σ : Type*} [CommRing R] {N : ℕ} {f : MvPolynomial σ R}
    (G : GridProjection R σ f N) : SubcubicGrid N :=
  ⟨G.m, G.k, G.size_eq, G.edge, G.row_degree, G.col_degree⟩

private def fallbackGrid (N : ℕ) : SubcubicGrid N :=
  ⟨N, 0, Nat.add_zero _, fun _ _ => False, by simp, by simp⟩

/-- Projecting a stretched-exponentially hard family from the grids at each
larger order gives the graph lower bound at all sufficiently large orders. -/
theorem hardSubcubicGrids_of_polynomial_projections {F : Type*} [Field F] {σ : ℕ → Type*}
    (f : (n : ℕ) → MvPolynomial (σ n) F) {A b : ℕ} (hA : 0 < A) (hb : 0 < b)
    (projected : ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, A*n^b ≤ N → Nonempty (GridProjection F (σ n) (f n) N))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hgap : δ < ε / b)
    (hlower : ∀ᶠ n : ℕ in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^ε)) (f n)) :
    HardSubcubicGrids F δ := by
  classical
  have hAr : 0 < (A:ℝ) := by exact_mod_cast hA
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
  let n := paddingIndex (A := (A:ℝ)) (b := (b:ℝ))
  let good (N : ℕ) := Nonempty (GridProjection F (σ (n N)) (f (n N)) N)
  have eventually_good : ∀ᶠ N : ℕ in atTop, good N := by
    filter_upwards [(paddingIndex_tendsto hAr hbr).eventually projected] with N hp
    apply hp
    have bound := paddingIndex_bound hAr hbr N
    rw [Real.rpow_natCast] at bound
    exact_mod_cast bound
  let G (N : ℕ) : SubcubicGrid N := if hp : good N then hp.some.grid else fallbackGrid N
  refine ⟨G, ?_⟩
  let source (i : ℕ) := degreeBorderSize i (f i)
  let target (N : ℕ) := degreeBorderSize N (IndependentSetGrid.polynomial (R := F) (G N).edge)
  apply borderSize_lower_of_indexed_padding (source := source) (target := target) hAr hbr
    (C := 2) (by norm_num) hε hδ hgap hlower
  filter_upwards [eventually_good] with N hp
  have hbnd := (hp.some.borderSize_le (n N))
  change (degreeBorderSize (n N) (f (n N)) : ℝ) ≤ 2 * ((N:ℝ)+1)^2 *
    (1+(degreeBorderSize N (IndependentSetGrid.polynomial (R := F) (G N).edge) : ℝ))
  dsimp only [G]
  rw [dite_eq_left hp]
  exact_mod_cast hbnd.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ 1))

end IndependentSetGraph
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.HamiltonianProjectionHardness
section
/-! # Hard families obtained by projections of directed Hamiltonian cycles -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace IndependentSetGraph
open Filter
open scoped Classical BigOperators

/-- At positive order the subtype of Hamiltonian permutations equals the filtered
permutation sum using the nonempty spanning-cycle convention. -/
theorem hamiltonianCyclePolynomial_eq_spanning (R : Type*) [CommSemiring R] {m : ℕ} (hm : 0 < m) :
    hamiltonianCyclePolynomial R m =
      ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin m) => 0 < m ∧ p.IsCycleOn Set.univ),
        ∏ i : Fin m, MvPolynomial.X (i,p i) := by
  exact (Finset.sum_subtype (p:=fun p : Equiv.Perm (Fin m) => p.IsCycleOn Set.univ)
    (Finset.univ.filter (fun p : Equiv.Perm (Fin m) => 0 < m ∧ p.IsCycleOn Set.univ))
    (fun _ => by simp [hm])
    (fun p : Equiv.Perm (Fin m) => ∏ i : Fin m, MvPolynomial.X (R:=R) (i,p i))).symm

/-- Composing any polynomially bounded family of Hamiltonian projections with
the signed independent-set gadgets supplies grids of every sufficiently large order. -/
theorem gridProjections_of_hamiltonian {F : Type*} [Field F] {σ : ℕ → Type*}
    (f : (n : ℕ) → MvPolynomial (σ n) F) (j : ℕ → ℕ) (hj : ∀ n, 2 ≤ j n)
    {A b : ℕ} (size : ∀ᶠ n : ℕ in atTop, j n ^ 3 + j n + 25 * (j n ^ 6 + j n ^ 3) ≤ A*n^b)
    (projection : ∀ n, ∃ p : (Fin (j n) × Fin (j n)) → ProjectionAtom F (σ n),
      project p (hamiltonianCyclePolynomial F (j n)) = f n) :
    ∃ C d : ℕ, 0 < C ∧ 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      ∀ N : ℕ, C*n^d ≤ N → Nonempty (GridProjection F (σ n) (f n) N) := by
  refine ⟨A+1,b+1,Nat.succ_pos _,Nat.succ_pos _,?_⟩
  filter_upwards [size,eventually_ge_atTop 1] with n hn hpos
  intro N hN
  have hbound : A*n^b ≤ (A+1)*n^(b+1) :=
    Nat.mul_le_mul (Nat.le_succ A) (Nat.pow_le_pow_right hpos (Nat.le_succ b))
  obtain ⟨grid⟩ := exists_gridProjection_of_hamiltonian F (hj n) (hn.trans (hbound.trans hN))
  obtain ⟨p,hp⟩ := projection n
  rw [← hp]
  exact ⟨grid.project p⟩

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end
end

-- PART OAI.SpectralParts.P27
section


-- MODULE OAI.Fused.B0053
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralDiagonal
section
/-! # The binary diagonal price on occupied sites

A finite site set is enumerated by `Fin S.card` to allow arbitrary ambient
universes. Grouping repeated labels onto their occupied sites preserves its
binary diagonal class because surjective grouping is a semiring homomorphism.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace SpectralPlacementPrices

open SiteTensor

variable {K X : Type*} [Field K] [PseudoMetricSpace X] (P : SpectralPlacementPrices K X)

/-- The binary diagonal price of the finite set of occupied sites, extended by zero
on the empty set. -/
def diagonal (S : Finset X) : ℝ :=
  if S.Nonempty then P.price (Raw.diagonal (Fin S.card) K (Fin 2))
    (fun i ↦ (S.equivFin.symm i).val) else 0

@[simp] theorem diagonal_empty : P.diagonal ∅ = 0 := by simp [diagonal]

/-- On an injective placement equivalent nonzero tensors have equal prices. -/
theorem price_eq_of_class_eq {I : Type} [Fintype I] [Nonempty I] (p : I ↪ X)
    {T V : Raw.{0} I K} (he : ofRaw T = ofRaw V) : P.price T p = P.price V p := by
  cases subsingleton_or_nontrivial I with
  | inl hs =>
    let i : I := Classical.choice inferInstance
    have e : (p : I → X) = fun _ ↦ p i := funext (fun j ↦ congrArg p (Subsingleton.elim j i))
    rw [e, P.collapsed, P.collapsed]
  | inr ht =>
    by_cases hT : T.coeff = 0
    · have hV := (ofRaw_eq_zero_iff V).mp (he.symm.trans ((ofRaw_eq_zero_iff T).mpr hT))
      rw [P.zero_tensor T hT, P.zero_tensor V hV]
    · have hV : V.coeff ≠ 0 := fun h ↦ hT ((ofRaw_eq_zero_iff T).mp
        (he.trans ((ofRaw_eq_zero_iff V).mpr h)))
      obtain ⟨φ, hφ⟩ := P.normalized p
      rw [hφ T hT, hφ V hV, he]

/-- The price of the binary full diagonal on any nonempty list of labels
depends only on the occupied set. This includes all collisions. -/
theorem price_binaryDiagonal_eq {I : Type} [Fintype I] [Nonempty I] (p : I → X) :
    P.price (Raw.diagonal I K (Fin 2)) p = P.diagonal (Finset.univ.image p) := by
  let S := Finset.univ.image p
  have hS : S.Nonempty := Finset.univ_nonempty.image p
  let x : Fin S.card ↪ X := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let σ (i : I) := S.equivFin ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩
  have hσ : Function.Surjective σ := by
    intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (S.equivFin.symm j).property
    refine ⟨i, S.equivFin.symm.injective ?_⟩
    exact Subtype.ext (by simpa only [σ, Equiv.symm_apply_apply] using hi)
  have hp : p = x ∘ σ := funext (fun i ↦ by simp [x, σ])
  have : Nonempty (Fin S.card) := ⟨σ (Classical.choice inferInstance)⟩
  change P.price _ p = P.diagonal S
  rw [diagonal, ite_eq_left hS, hp, P.group]
  apply P.price_eq_of_class_eq x
  change groupClass σ (ofRaw (Raw.diagonal I K (Fin 2))) = _
  rw [ofRaw_diagonal_fin_eq_natCast, ofRaw_diagonal_fin_eq_natCast]
  exact map_natCast (groupRingHom σ hσ) 2

@[simp] theorem diagonal_singleton (x : X) : P.diagonal {x} = 0 := by
  have h := P.price_binaryDiagonal_eq (fun _ : Unit ↦ x)
  rw [P.collapsed, Finset.image_const Finset.univ_nonempty] at h
  exact h.symm

theorem diagonal_pair (x y : X) : P.diagonal {x, y} = dist x y := by
  have h := P.price_binaryDiagonal_eq ![x, y]
  rw [P.wire] at h
  simpa [Finset.univ_fin2] using h.symm

/-- The binary diagonal pays at most one unit of price per unit displacement
of each index, including collisions at either endpoint. -/
theorem diagonal_transport {I : Type} [Fintype I] (p q : I → X) :
    dist (P.diagonal (Finset.univ.image p)) (P.diagonal (Finset.univ.image q)) ≤
      ∑ i, dist (p i) (q i) := by
  cases isEmpty_or_nonempty I with
  | inl => simp
  | inr =>
    rw [← P.price_binaryDiagonal_eq, ← P.price_binaryDiagonal_eq]
    have h := P.transport (Raw.diagonal I K (Fin 2)) p q
    simpa [Raw.diagonal, Real.logb_self_eq_one (by norm_num : 1 < (2 : ℝ))] using h

/-- Restricting tensor prices along an isometry restricts their finite-set
diagonal to the isometric image. -/
theorem diagonal_pullback {Y : Type*} [MetricSpace Y] (f : Y → X) (hf : Isometry f) (S : Finset Y) :
    (P.pullback f hf).diagonal S = P.diagonal (S.image f) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  let z (i : Fin S.card) := (S.equivFin.symm i).val
  have : Nonempty (Fin S.card) := Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr hS)
  have himage : Finset.univ.image (f ∘ z) = S.image f := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, (S.equivFin.symm i).prop, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨S.equivFin ⟨y,hy⟩, by simp [z]⟩
  rw [← himage, ← P.price_binaryDiagonal_eq, diagonal, ite_eq_left hS]
  rfl

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionPower
section
/-! # Powers of placed diagonals

A diagonal whose common label consists of an `n`-tuple of symbols is a
product of `n` single-symbol diagonals, at every placement of its slots.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

variable {A I : Type} [Fintype A] [Nonempty A] [Fintype I] [Nonempty I]
variable (K : Type*) [CommSemiring K] (σ : A → I)

/-- A common label with `b ^ n` possible values yields the `n`th power of the
placed `b`-symbol diagonal. -/
theorem ofRaw_group_diagonal_fin_pow (b n : ℕ) :
    ofRaw ((Raw.diagonal A K (Fin (b ^ n))).group σ) =
      ofRaw ((Raw.diagonal A K (Fin b)).group σ) ^ n := by
  change groupMulHom σ (ofRaw (Raw.diagonal A K (Fin (b ^ n)))) =
    groupMulHom σ (ofRaw (Raw.diagonal A K (Fin b))) ^ n
  rw [ofRaw_diagonal_fin_eq_natCast, ofRaw_diagonal_fin_eq_natCast, Nat.cast_pow, map_pow]

/-- The same power identity with the symbols presented as a word of length `n`. -/
theorem ofRaw_group_diagonal_fun_fin (D : Type) [Fintype D] (n : ℕ) :
    ofRaw ((Raw.diagonal A K (Fin n → D)).group σ) =
      ofRaw ((Raw.diagonal A K D).group σ) ^ n := by
  change groupMulHom σ (ofRaw (Raw.diagonal A K (Fin n → D))) =
    groupMulHom σ (ofRaw (Raw.diagonal A K D)) ^ n
  rw [ofRaw_diagonal_eq_natCast, ofRaw_diagonal_eq_natCast, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, map_pow]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FinitePlacementDiameter
section
/-! # Wire distance is bounded by the price of a diagonal

A grouped diagonal distributes one common basis label to every recipient.
Projecting, or copying, the local basis indices restricts this tensor to any
list of recipients selected from the original placement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped Classical

variable {H I J : Type} {K : Type*} [Fintype H] [Fintype I] [Fintype J]

omit [Fintype J] in
private theorem grouped_diagonal_coeff [CommSemiring K] (σ : I → J) (D : Type) [Fintype D] :
    ((Raw.diagonal I K D).group σ).coeff =
      pushCoeff (fun d (j : J) (_ : {i // σ i = j}) ↦ d) (fun _ : D ↦ (1 : K)) := by
  funext x
  apply Finset.sum_congr rfl
  intro d _
  change (if (fun i ↦ x (σ i) ⟨i, rfl⟩) = (fun _ ↦ d) then 1 else 0) =
    (if (fun _ _ ↦ d) = x then 1 else 0)
  congr 1
  apply propext
  constructor
  · intro hx
    funext j p
    obtain ⟨i, rfl⟩ := p
    exact (congrFun hx i).symm
  · intro hx
    funext i
    exact (congrFun (congrFun hx (σ i)) ⟨i, rfl⟩).symm

/-- A list of recipients, with repetitions allowed, receives a common label
by selecting basis indices independently at each occupied site. -/
theorem Raw.group_diagonal_restricts_of_comp [CommSemiring K] (σ : I → J) (f : H → I)
    (D : Type) [Fintype D] :
    ((diagonal H K D).group (σ ∘ f)).Restricts ((diagonal I K D).group σ) := by
  let crop (j : J) (a : {i // σ i = j} → D) (p : {h // (σ ∘ f) h = j}) : D :=
    a ⟨f p.val, p.property⟩
  have h := pushCoeff_restricts crop ((diagonal I K D).group σ).coeff
  change Crossing.IsRestriction _ _
  have he : ((diagonal H K D).group (σ ∘ f)).coeff =
      pushCoeff (fun x j ↦ crop j (x j)) ((diagonal I K D).group σ).coeff := by
    rw [grouped_diagonal_coeff, grouped_diagonal_coeff]
    erw [pushCoeff_comp]
    rfl
  rw [he]
  exact h

/-- The binary diagonal of an entire placement dominates the wire between
any two of its sites. -/
theorem rawWireDistance_le_group_diagonal [Field K] [Nonempty J]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    {c : ℝ} (hc : 0 ≤ c) (x : I → J) (i j : I) :
    rawWireDistance φ c (x i) (x j) ≤ rawLogPrice φ c ((Raw.diagonal I K (Fin 2)).group x) := by
  have hf : x ∘ ![i, j] = ![x i, x j] := by funext k; fin_cases k <;> rfl
  simpa only [rawWireDistance, hf] using
    rawLogPrice_mono φ hc (Raw.group_diagonal_restricts_of_comp x ![i, j] (Fin 2))

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal
section
/-! # Partial diagonals at a finite placement

Grouping a diagonal along an injection assigns a single label at each site
of its image and a trivial slot elsewhere. Hence the prices of all subsets of
one finite placement can be read from its single normalized spectral point.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

section

open SiteTensor

namespace SiteTensor.Raw

/-- Grouping by an injection produces the common diagonal on its image. -/
theorem ofRaw_group_diagonal_eq_mask {J I : Type} {K : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Field K] (σ : J ↪ I) (S : Finset I)
    (hS : ∀ i, i ∈ S ↔ ∃ j, σ j = i) (α : Type) [Fintype α] :
    ofRaw ((diagonal J K α).group σ) = ofRaw (maskDiagonal K S α) := by
  classical
  let fiber (i : I) (h : i ∈ S) : {j : J // σ j = i} :=
    ⟨((hS i).mp h).choose, ((hS i).mp h).choose_spec⟩
  have unique (i : I) (a b : {j : J // σ j = i}) : a = b :=
    Subtype.ext (σ.injective (a.property.trans b.property.symm))
  let e (i : I) : ((j : {j : J // σ j = i}) → α) ≃ (i ∈ S → α) :=
    { toFun := fun x h ↦ x (fiber i h)
      invFun := fun x j ↦ x ((hS i).mpr ⟨j, j.property⟩)
      left_inv := fun x ↦ funext fun j ↦ congrArg x (unique i _ j)
      right_inv := fun _ ↦ rfl }
  apply ofRaw_eq_iff.mpr (reindex_equivalent e ?_)
  intro x
  simp only [Raw.group, Raw.diagonal, Raw.maskDiagonal, Crossing.basisTensor]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply propext
  constructor
  · intro hx
    funext i hi
    change x i (fiber i hi) = a
    obtain ⟨j, hj⟩ := fiber i hi
    subst i
    exact congrFun hx j
  · intro hx
    funext j
    have hj : σ j ∈ S := (hS _).mpr ⟨j,rfl⟩
    exact (congrArg (x _) (unique _ _ (fiber _ hj))).trans (congrFun (congrFun hx _) hj)

end SiteTensor.Raw

namespace SpectralPlacementPrices

variable {K X : Type*} [Field K] [PseudoMetricSpace X]

theorem diagonal_nonneg (P : SpectralPlacementPrices K X) (S : Finset X) : 0 ≤ P.diagonal S := by
  classical
  by_cases h : S.Nonempty
  · simp only [diagonal, h, ite_true]
    let i : Fin S.card := ⟨0, Finset.card_pos.mpr h⟩
    simpa only [dist_self] using P.dist_le_diagonal
      (fun j : Fin S.card ↦ (S.equivFin.symm j).val) i i
  · simp [diagonal, h]

/-- At an injective placement one point evaluates the prices of all of its
nonempty subsets. -/
theorem exists_point_diagonal_map (P : SpectralPlacementPrices K X) {I : Type}
    [Fintype I] [Nontrivial I] (x : I ↪ X) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop),
      ∃ c : ℝ, 0 ≤ c ∧ ∀ (S : Finset I), S.Nonempty →
        P.diagonal (S.map x) =
          c * Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K S (Fin 2))) : ℝ) := by
  classical
  obtain ⟨φ, hφ⟩ := P.normalized x
  let c := P.price (Raw.diagonal I K (Fin 2)) x
  have hc : 0 ≤ c := by
    let i := Classical.arbitrary I
    simpa only [dist_self] using P.dist_le_diagonal x i i
  refine ⟨φ, c, hc, ?_⟩
  intro S hS
  let σ : S ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have hs (i : I) : i ∈ S ↔ ∃ j, σ j = i := by
    constructor
    · intro hi
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.property
  have hocc : Finset.univ.image (x ∘ σ) = S.map x := by
    ext y
    simp [σ, Function.comp_def]
  let _ : Nonempty S := hS.to_subtype
  have hd : (Raw.diagonal S K (Fin 2)).coeff ≠ 0 := by
    obtain ⟨s,hs'⟩ := hS
    intro hz
    have he (a : Fin 2) : ((fun _ : S ↦ (0 : Fin 2)) = fun _ ↦ a) ↔ a = 0 :=
      ⟨fun h ↦ (congrFun h ⟨s,hs'⟩).symm, by rintro rfl; rfl⟩
    have h : (Raw.diagonal S K (Fin 2)).coeff (fun _ ↦ (0 : Fin 2)) = 0 :=
      congrFun hz _
    simp [Raw.diagonal, he] at h
  rw [← hocc, ← P.price_binaryDiagonal_eq, P.group, hφ _ ((Raw.group_ne_zero_iff _ _).mpr hd),
    Raw.ofRaw_group_diagonal_eq_mask σ S hs]

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.Nodes
section
/-! # Placed tensors in the two-endpoint coupling proof

A wire split keeps the first mark free and appends an exterior column and row
at fixed sites. Keeping the other free index among the background legs allows
one tensor to be evaluated at all four choices of the two endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

/-- A nonzero node of the binary-wire splitting argument. Both marks can
be moved independently. The offset is the cost of exterior wires added by
earlier splits. -/
structure WireNode (K : Type*) [Field K] (J : Type) (Q : ℕ) where
  I : Type
  [finiteI : Fintype I]
  A : I → Type
  [finiteA : ∀ i, Fintype (A i)]
  other : I
  site : I → J
  T : (∀ i, A i) → Fin Q → K
  nonzero : (marked A (Fin Q) T).coeff ≠ 0
  offset : ℝ

attribute [instance] WireNode.finiteI WireNode.finiteA

namespace WireNode

variable {K : Type*} [Field K] {J : Type} [Fintype J] [Nonempty J] {Q : ℕ}

def cost (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)
    (N : WireNode K J Q) (p v : J) : ℝ :=
  rawLogPrice φ c ((marked N.A (Fin Q) N.T).group
    (placeMark (Function.update N.site N.other v) p)) - N.offset

end WireNode
end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.Collocation
section
/-! # Collocated exterior operators in the endpoint-coupling recursion

A single exterior wire supplies the row or column at the other endpoint,
regardless of the dimension of the intermediate operator level.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace SiteTensor.Relocation

variable {I J Q H M : Type} {K : Type*} {A : I → Type}
variable [Fintype I] [Fintype J] [∀ i, Fintype (A i)]
variable [Fintype Q] [Fintype H] [Fintype M] [CommSemiring K]

private theorem copy_entry (f : H → K) (z : H) (w : K) :
    w * f z = ∑ m, (w * if m = z then 1 else 0) * f m := by
  simp [mul_ite, ite_mul]

/-- At the column endpoint, compute the entire marked matrix locally and
use one wire to supply its row to the other endpoint. -/
theorem split_restricts_at_column (T : (∀ i, A i) → Q → K)
    (S : (∀ i, A i) → Q → H → H → K) (f : Q → Q → H → H → K)
    (hS : ∀ x i α β, S x i α β = ∑ j, T x j * f i j α β)
    (σ : I → J) (a b : J) :
    ((split A Q H S).group (placeSplit σ a a b)).Restricts
      (((marked A Q T).group (placeMark σ a)).mul (wire K H b a)) := by
  refine restricts_contraction T σ b a _ (fun i x => x ⟨.inl i, rfl⟩)
    (fun x m => if m = x ⟨.inr 2,rfl⟩ then 1 else 0)
    (fun x j m => f (x ⟨.inr 0,rfl⟩) j (x ⟨.inr 1,rfl⟩) m) ?_
  intro x
  refine (hS _ _ _ _).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  exact copy_entry (K := K) (H := H) (fun m => f (x a ⟨.inr 0,rfl⟩) j (x a ⟨.inr 1,rfl⟩) m) _ _

/-- At the row endpoint, the same computation uses the wire for the column. -/
theorem split_restricts_at_row (T : (∀ i, A i) → Q → K)
    (S : (∀ i, A i) → Q → H → H → K) (f : Q → Q → H → H → K)
    (hS : ∀ x i α β, S x i α β = ∑ j, T x j * f i j α β)
    (σ : I → J) (a b : J) :
    ((split A Q H S).group (placeSplit σ b a b)).Restricts
      (((marked A Q T).group (placeMark σ b)).mul (wire K H a b)) := by
  refine restricts_contraction T σ a b _ (fun i x => x ⟨.inl i, rfl⟩)
    (fun x m => if m = x ⟨.inr 1,rfl⟩ then 1 else 0)
    (fun x j m => f (x ⟨.inr 0,rfl⟩) j m (x ⟨.inr 2,rfl⟩)) ?_
  intro x
  refine (hS _ _ _ _).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  exact copy_entry (K := K) (H := H) (fun m => f (x b ⟨.inr 0,rfl⟩) j m (x b ⟨.inr 2,rfl⟩)) _ _

omit [Fintype I] [∀ i, Fintype (A i)] [Fintype H] in
theorem plusCoeff_eq (T : (∀ i, A i) → Q → K) (L : Q → M → H → K) (D : Q → H → M → K)
    (x : ∀ i, A i) (i : Q) (α β : H) :
    plusCoeff T L D x i α β = ∑ j, T x j * ∑ m, L i m α * D j β m := by
  simp only [plusCoeff, Finset.mul_sum, mul_assoc]

omit [Fintype I] [∀ i, Fintype (A i)] [Fintype H] in
theorem minusCoeff_eq (T : (∀ i, A i) → Q → K) (D : Q → M → H → K) (L : Q → H → M → K)
    (x : ∀ i, A i) (i : Q) (α β : H) :
    minusCoeff T D L x i α β = ∑ j, T x j * ∑ m, D j m α * L i β m := by
  simp only [minusCoeff, Finset.mul_sum, mul_assoc]

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.EndpointPrices
section
/-! # Endpoint costs for one exterior split

For each child both unchanged-mark costs are bounded by the price of the
middle exterior level. Moving the mark to the other endpoint instead costs
the upper level for DL or the lower level for LD. These statements include
vanishing children and coincident endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

variable {J : Type} {K : Type*} [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) {c : ℝ}

/-- The product log-price upper bound extends to zero tensors under the
convention that the price of the zero tensor is zero. -/
theorem rawLogPrice_mul_le (hc : 0 ≤ c) (X Y : Raw.{0} J K) :
    rawLogPrice φ c (X.mul Y) ≤ rawLogPrice φ c X + rawLogPrice φ c Y := by
  by_cases hx : X.coeff = 0
  · have h : (X.mul Y).coeff = 0 := funext fun x => by
      change X.coeff _ * Y.coeff _ = 0
      rw [hx]; exact zero_mul _
    rw [rawLogPrice_zero φ c _ h, rawLogPrice_zero φ c _ hx, zero_add]
    exact rawLogPrice_nonneg φ hc _
  by_cases hy : Y.coeff = 0
  · have h : (X.mul Y).coeff = 0 := funext fun x => by
      change X.coeff _ * Y.coeff _ = 0
      rw [hy]; exact mul_zero _
    rw [rawLogPrice_zero φ c _ h, rawLogPrice_zero φ c _ hy, add_zero]
    exact rawLogPrice_nonneg φ hc _
  exact (rawLogPrice_mul φ c X Y hx hy).le

namespace Relocation

variable {I Q H M : Type} {A : I → Type}
variable [Fintype I] [∀ i, Fintype (A i)] [Fintype Q] [Fintype H] [Fintype M]
variable [Nonempty H] [Nonempty M]

private theorem price_le_add_wire {D : Type} [Fintype D] [Nonempty D] (hc : 0 ≤ c)
    {X Y : Raw.{0} J K} (p q : J) (h : X.Restricts (Y.mul (wire K D p q))) :
    rawLogPrice φ c X ≤ rawLogPrice φ c Y +
      rawWireDistance φ c p q * Real.logb 2 (Fintype.card D) := by
  have hw : rawLogPrice φ c (wire K D p q) =
      rawWireDistance φ c p q * Real.logb 2 (Fintype.card D) :=
    rawLogPrice_group_diagonal φ ![p,q] c
  exact (rawLogPrice_mono φ hc h).trans ((rawLogPrice_mul_le φ hc Y _).trans_eq (by rw [hw]))

/-- Same-endpoint prices for an arbitrary single matrix acting on the mark. -/
theorem collocated_prices (hc : 0 ≤ c)
    (T : (∀ i, A i) → Q → K) (S : (∀ i, A i) → Q → H → H → K) (f : Q → Q → H → H → K)
    (hS : ∀ x i α β, S x i α β = ∑ j, T x j * f i j α β) (σ : I → J) (a b : J) :
    let child (p : J) := rawLogPrice φ c ((split A Q H S).group (placeSplit σ p a b))
    let parent (p : J) := rawLogPrice φ c ((marked A Q T).group (placeMark σ p))
    let t := rawWireDistance φ c a b
    child a ≤ parent a + t * Real.logb 2 (Fintype.card H) ∧
    child b ≤ parent b + t * Real.logb 2 (Fintype.card H) := by
  refine ⟨?_, price_le_add_wire φ hc a b (split_restricts_at_row T S f hS σ a b)⟩
  have h := price_le_add_wire φ hc b a (split_restricts_at_column T S f hS σ a b)
  rwa [rawWireDistance_symm φ c b a] at h

/-- All three endpoint bounds for the DL child. -/
theorem plus_endpoint_prices (hc : 0 ≤ c) (T : (∀ i, A i) → Q → K)
    (L : Q → M → H → K) (D : Q → H → M → K) (σ : I → J) (a b : J) :
    let child (p : J) := rawLogPrice φ c ((split A Q H (plusCoeff T L D)).group (placeSplit σ p a b))
    let parent (p : J) := rawLogPrice φ c ((marked A Q T).group (placeMark σ p))
    let t := rawWireDistance φ c a b
    child a ≤ parent a + t * Real.logb 2 (Fintype.card H) ∧
    child b ≤ parent b + t * Real.logb 2 (Fintype.card H) ∧
    child a ≤ parent b + t * Real.logb 2 (Fintype.card M) := by
  have h := collocated_prices φ hc T _ _ (plusCoeff_eq T L D) σ a b
  exact ⟨h.1, h.2, price_le_add_wire φ hc a b (plus_restricts_opposite T L D σ a b)⟩

/-- All three endpoint bounds for the LD child. -/
theorem minus_endpoint_prices (hc : 0 ≤ c) (T : (∀ i, A i) → Q → K)
    (D : Q → M → H → K) (L : Q → H → M → K) (σ : I → J) (a b : J) :
    let child (p : J) := rawLogPrice φ c ((split A Q H (minusCoeff T D L)).group (placeSplit σ p a b))
    let parent (p : J) := rawLogPrice φ c ((marked A Q T).group (placeMark σ p))
    let t := rawWireDistance φ c a b
    child a ≤ parent a + t * Real.logb 2 (Fintype.card H) ∧
    child b ≤ parent b + t * Real.logb 2 (Fintype.card H) ∧
    child b ≤ parent a + t * Real.logb 2 (Fintype.card M) := by
  have h := collocated_prices φ hc T _ _ (minusCoeff_eq T D L) σ a b
  refine ⟨h.1, h.2, ?_⟩
  have h' := price_le_add_wire φ hc b a (minus_restricts_opposite T D L σ b a)
  rwa [rawWireDistance_symm φ c b a] at h'

end Relocation
end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.MaskDiagonalPrice
section
/-! # Prices of partial diagonals on a fixed set of sites

The same spectral point evaluates all the partial diagonals. Their positive
label dimensions form a monotone multiplicative family, so its entire
logarithmic price law is determined by the binary label.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped Classical NNReal

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

/-- A partial diagonal coefficient tests consistency with any specified occupied site. -/
theorem Raw.maskDiagonal_coeff_at (S : Finset I) {i₀ : I} (hi₀ : i₀ ∈ S)
    {α : Type} [Fintype α] (x : ∀ i, MaskLeg S α i) :
    (Raw.maskDiagonal K S α).coeff x = if ∀ (i : I) (hi : i ∈ S), x i hi = x i₀ hi₀ then 1 else 0 := by
  unfold Raw.maskDiagonal Crossing.basisTensor
  dsimp only
  rw [Finset.sum_eq_single (x i₀ hi₀)]
  · simp only [funext_iff]
  · intro a _ hne
    exact ite_eq_right fun ha ↦ hne (congrFun (congrFun ha i₀) hi₀).symm
  · simp

omit [DecidableEq I] in
/-- Selecting one input coefficient at each output basis index is a local restriction. -/
theorem Raw.restrict_by_read {X Y : Raw.{0} I K} (g : ∀ i, X.Leg i → Y.Leg i)
    (hcoeff : ∀ x, X.coeff x = Y.coeff (fun i ↦ g i (x i))) : X.Restricts Y := by
  classical
  refine ⟨fun i x y ↦ if y = g i x then 1 else 0, fun x ↦ ?_⟩
  rw [hcoeff x]
  simp_rw [Fintype.prod_boole]
  have heq (y : ∀ i, Y.Leg i) : (∀ i, y i = g i (x i)) ↔ y = fun i ↦ g i (x i) :=
    funext_iff.symm
  simp [heq, mul_ite]

/-- Projecting the labels at all occupied sites realizes embeddings of label sets. -/
theorem Raw.maskDiagonal_restricts_of_embedding (S : Finset I) (hS : S.Nonempty)
    {α β : Type} [Fintype α] [Fintype β] (e : α ↪ β) :
    (Raw.maskDiagonal K S α).Restricts (Raw.maskDiagonal K S β) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hS
  let g (i : I) (x : MaskLeg S α i) : MaskLeg S β i := fun hi ↦ e (x hi)
  apply Raw.restrict_by_read (X := Raw.maskDiagonal K S α) (Y := Raw.maskDiagonal K S β) g
  intro x
  calc
    _ = _ := Raw.maskDiagonal_coeff_at (K := K) S hi₀ x
    _ = _ := ?_
    _ = _ := (Raw.maskDiagonal_coeff_at (K := K) S hi₀ (fun i ↦ g i (x i))).symm
  simp [g]


theorem ofRaw_maskDiagonal_equiv (S : Finset I) (hS : S.Nonempty)
    {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) :
    ofRaw (Raw.maskDiagonal K S α) = ofRaw (Raw.maskDiagonal K S β) :=
  ofRaw_eq_iff.mpr ⟨Raw.maskDiagonal_restricts_of_embedding S hS e.toEmbedding,
    Raw.maskDiagonal_restricts_of_embedding S hS e.symm.toEmbedding⟩

omit [DecidableEq I] in
/-- Multiplicativity in the dimension, using independent pairs of labels. -/
theorem ofRaw_maskDiagonal_prod (S : Finset I) (α β : Type) [Fintype α] [Fintype β] :
    ofRaw (Raw.maskDiagonal K S (α × β)) =
      ofRaw (Raw.maskDiagonal K S α) * ofRaw (Raw.maskDiagonal K S β) := by
  let a (x : α) (i : I) (_ : i ∈ S) := x
  let b (x : β) (i : I) (_ : i ∈ S) := x
  let c (x : α × β) (i : I) (_ : i ∈ S) := x
  let e (i : I) : MaskLeg S (α × β) i ≃ MaskLeg S α i × MaskLeg S β i :=
    { toFun := fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2)
      invFun := fun f j ↦ (f.1 j, f.2 j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let : ∀ i, Fintype (MaskLeg S α i) := (Raw.maskDiagonal K S α).finiteLeg
  let : ∀ i, Fintype (MaskLeg S β i) := (Raw.maskDiagonal K S β).finiteLeg
  let : ∀ i, Fintype (MaskLeg S (α × β) i) := (Raw.maskDiagonal K S (α × β)).finiteLeg
  exact basisTensor_paired_eq_mul (K := K) (A := MaskLeg S α) (B := MaskLeg S β)
    (C := MaskLeg S (α × β)) a b c e (fun _ _ _ ↦ rfl)

variable [Nonempty I]

/-- The natural label dimensions as a monoid homomorphism into tensor classes. -/
def maskDiagonalHom (K : Type*) [Field K] (S : Finset I) (hS : S.Nonempty) :
    ℕ →* TensorClass.{0} I K where
  toFun n := ofRaw (Raw.maskDiagonal K S (Fin n))
  map_one' := by
    obtain ⟨i, hi⟩ := hS
    apply ofRaw_eq_iff.mpr
    apply Raw.reindex_equivalent (X := Raw.maskDiagonal K S (Fin 1)) (Y := Raw.one I K)
      (fun j ↦ Equiv.ofUnique (MaskLeg S (Fin 1) j) PUnit)
    intro x
    calc
      _ = _ := Raw.maskDiagonal_coeff_at (K := K) S hi x
      _ = _ := ite_eq_left (fun _ _ ↦ Subsingleton.elim (α := Fin 1) _ _)
  map_mul' n m := (ofRaw_maskDiagonal_equiv S hS finProdFinEquiv.symm).trans
    (ofRaw_maskDiagonal_prod S (Fin n) (Fin m))

/-- Increasing dimension gives a restriction comparison inside the fixed ambient format. -/
theorem maskDiagonalHom_mono (S : Finset I) (hS : S.Nonempty) : Monotone (maskDiagonalHom K S hS) :=
  fun _ _ h ↦ Raw.maskDiagonal_restricts_of_embedding S hS (Fin.castLEEmb h)

/-- Exact base-two price of a common label on a nonempty support. -/
theorem maskDiagonal_log_price
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))
    (S : Finset I) (hS : S.Nonempty) {q : ℕ} (hq : 0 < q) :
    Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K S (Fin q))) : ℝ) =
      Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K S (Fin 2))) : ℝ) * Real.logb 2 q := by
  let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (maskDiagonalHom K S hS)
  apply spectral_natCast_logb (A := ℕ) (v := v) _ q hq
  intro a b _ hab
  exact φ.property.2.2.2.2 _ _ (maskDiagonalHom_mono S hS hab)

omit [Nonempty I] in
/-- A partial diagonal on a nonempty support with at least one label is nonzero. -/
theorem Raw.maskDiagonal_ne_zero (S : Finset I) (hS : S.Nonempty)
    (α : Type) [Fintype α] [Nonempty α] : (Raw.maskDiagonal K S α).coeff ≠ 0 := by
  obtain ⟨i, hi⟩ := hS
  let a : α := Classical.choice inferInstance
  intro hzero
  have h := congrFun hzero (fun _ _ ↦ a)
  change (Raw.maskDiagonal K S α).coeff (fun _ _ ↦ a) = 0 at h
  exact one_ne_zero (by simpa only [Raw.maskDiagonal_coeff_at (K := K) S hi (fun _ _ ↦ a),
    implies_true, ite_true] using h)

omit [Nonempty I] in
/-- Deleting occurrences of the common label is a local restriction. -/
theorem Raw.maskDiagonal_restricts_of_subset {S T : Finset I} (h : S ⊆ T)
    (α : Type) [Fintype α] :
    (Raw.maskDiagonal K S α).Restricts (Raw.maskDiagonal K T α) := by
  let c (a : α) (i : I) (_ : i ∈ T) := a
  let : ∀ i, Fintype (MaskLeg T α i) := (Raw.maskDiagonal K T α).finiteLeg
  apply (Crossing.restriction_basisTensor_iff (F := K) (A := MaskLeg T α) (B := MaskLeg S α)
    c (Raw.maskDiagonal K S α).coeff).mpr
  refine ⟨fun i x y ↦ if x = (fun hi ↦ y (h hi)) then 1 else 0, fun x ↦ ?_⟩
  simp only [Raw.maskDiagonal, Crossing.basisTensor, Fintype.prod_boole, c, funext_iff]

/-- One site's diagonal is the tensor class of the scalar unit. -/
theorem ofRaw_maskDiagonal_singleton (i : I) (α : Type) [Fintype α] [Nonempty α] :
    ofRaw (Raw.maskDiagonal K {i} α) = 1 := by
  apply ofRaw_eq_iff.mpr
  refine ⟨Raw.restrict_by_read (Y := Raw.one I K) (fun _ _ ↦ PUnit.unit) ?_,
    Raw.one_restricts_of_nonzero _ (Raw.maskDiagonal_ne_zero _ (Finset.singleton_nonempty i) α)⟩
  intro x
  calc
    _ = _ := Raw.maskDiagonal_coeff_at (K := K) {i} (Finset.mem_singleton_self i) x
    _ = _ := ite_eq_left (fun j hj ↦ by obtain rfl := Finset.mem_singleton.mp hj; rfl)

omit [Nonempty I] in
/-- Equating the common labels where two nonempty diagonals overlap supplies
the diagonal on their union. -/
theorem Raw.maskDiagonal_union_restricts_mul (A B : Finset I) (hI : (A ∩ B).Nonempty)
    (α : Type) [Fintype α] :
    (Raw.maskDiagonal K (A ∪ B) α).Restricts
      ((Raw.maskDiagonal K A α).mul (Raw.maskDiagonal K B α)) := by
  obtain ⟨i₀, hi₀⟩ := hI
  obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hi₀
  let g₁ (i : I) (x : MaskLeg (A ∪ B) α i) (hi : i ∈ A) := x (Finset.mem_union_left _ hi)
  let g₂ (i : I) (x : MaskLeg (A ∪ B) α i) (hi : i ∈ B) := x (Finset.mem_union_right _ hi)
  apply Raw.restrict_by_read (fun i x ↦ (g₁ i x, g₂ i x))
  intro x
  change (maskDiagonal K (A ∪ B) α).coeff x =
    (maskDiagonal K A α).coeff (fun i ↦ g₁ i (x i)) *
      (maskDiagonal K B α).coeff (fun i ↦ g₂ i (x i))
  rw [Raw.maskDiagonal_coeff_at (K := K) (A ∪ B) (Finset.mem_union_left _ ha) x,
    Raw.maskDiagonal_coeff_at (K := K) A ha (fun i ↦ g₁ i (x i)),
    Raw.maskDiagonal_coeff_at (K := K) B hb (fun i ↦ g₂ i (x i))]
  let v := x i₀ (Finset.mem_union_left B ha)
  have heq : (∀ (i : I) (hi : i ∈ A ∪ B), x i hi = v) ↔
      (∀ (i : I) (hi : i ∈ A), g₁ i (x i) hi = v) ∧
      ∀ (i : I) (hi : i ∈ B), g₂ i (x i) hi = v := by
    constructor
    · intro H
      exact ⟨fun _ _ ↦ H _ _, fun _ _ ↦ H _ _⟩
    · rintro ⟨H₁, H₂⟩ i hi
      rcases Finset.mem_union.mp hi with h | h
      · exact H₁ i h
      · exact H₂ i h
  change (if ∀ (i : I) (hi : i ∈ A ∪ B), x i hi = v then (1 : K) else 0) =
    (if ∀ (i : I) (hi : i ∈ A), g₁ i (x i) hi = v then 1 else 0) *
      (if ∀ (i : I) (hi : i ∈ B), g₂ i (x i) hi = v then 1 else 0)
  split_ifs <;> simp_all

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))

/-- The common binary label price at the chosen sites, evaluated at a single
ambient spectral point and scale. -/
def maskDiagonalPrice (c : ℝ) (S : Finset I) : ℝ := rawLogPrice φ c (Raw.maskDiagonal K S (Fin 2))

theorem rawLogPrice_maskDiagonal (c : ℝ) (S : Finset I) (hS : S.Nonempty) {q : ℕ} (hq : 0 < q) :
    rawLogPrice φ c (Raw.maskDiagonal K S (Fin q)) = maskDiagonalPrice φ c S * Real.logb 2 q := by
  unfold maskDiagonalPrice rawLogPrice
  rw [maskDiagonal_log_price φ S hS hq, mul_assoc]

theorem maskDiagonalPrice_mono {c : ℝ} (hc : 0 ≤ c) : Monotone (maskDiagonalPrice φ c) :=
  fun _ _ h ↦ rawLogPrice_mono φ hc (Raw.maskDiagonal_restricts_of_subset h (Fin 2))

omit [DecidableEq I] in
theorem maskDiagonalPrice_nonneg {c : ℝ} (hc : 0 ≤ c) (S : Finset I) :
    0 ≤ maskDiagonalPrice φ c S := rawLogPrice_nonneg φ hc _

theorem maskDiagonalPrice_singleton (c : ℝ) (i : I) : maskDiagonalPrice φ c {i} = 0 := by
  simp [maskDiagonalPrice, rawLogPrice, ofRaw_maskDiagonal_singleton, φ.property.2.1]

/-- Sending the independent labels on overlapping sets can supply one common
label on their union. -/
theorem maskDiagonalPrice_union_le {c : ℝ} (hc : 0 ≤ c) (A B : Finset I) (hAB : (A ∩ B).Nonempty) :
    maskDiagonalPrice φ c (A ∪ B) ≤ maskDiagonalPrice φ c A + maskDiagonalPrice φ c B := by
  have hm := rawLogPrice_mono φ hc (Raw.maskDiagonal_union_restricts_mul A B hAB (Fin 2))
  rwa [rawLogPrice_mul φ c _ _
    (Raw.maskDiagonal_ne_zero A (hAB.mono Finset.inter_subset_left) (Fin 2))
    (Raw.maskDiagonal_ne_zero B (hAB.mono Finset.inter_subset_right) (Fin 2))] at hm

/-- A wire from any occupied site suffices to append a common label at another site. -/
theorem maskDiagonalPrice_insert_le_wire {c : ℝ} (hc : 0 ≤ c) (A : Finset I) {x : I}
    (hx : x ∈ A) (z : I) :
    maskDiagonalPrice φ c (insert z A) ≤ maskDiagonalPrice φ c A + maskDiagonalPrice φ c {x, z} := by
  have hunion : A ∪ {x,z} = insert z A := by ext w; simp; grind
  rw [← hunion]
  apply maskDiagonalPrice_union_le φ hc
  exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_insert_self _ _⟩⟩

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.DiagonalMonotonicity
section
/-! # Monotonicity under adjoining sites

To forget some recipients of a common label, locally forget the corresponding
basis indices. The restriction inequality at a point on the larger site set then
compares the two diagonal prices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped Classical

section

open SiteTensor

namespace SpectralPlacementPrices

variable {K : Type*} {X : Type} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)

/-- The price of a binary diagonal is monotone in its finite set of recipients. -/
theorem diagonal_mono : Monotone P.diagonal := by
  intro S T hST
  by_cases he : S = ∅
  · subst S
    rw [P.diagonal_empty]
    exact P.diagonal_nonneg T
  have hS := Finset.nonempty_iff_ne_empty.mpr he
  have hT := hS.mono hST
  cases subsingleton_or_nontrivial T with
  | inl hs =>
    obtain ⟨s, hsS⟩ := hS
    have hTS : T ⊆ S := fun t ht ↦ by
      have hts : t = s := congrArg Subtype.val (Subsingleton.elim (⟨t, ht⟩ : T) ⟨s,hST hsS⟩)
      exact hts.symm ▸ hsS
    rw [Finset.Subset.antisymm hST hTS]
  | inr hnt =>
    let e : T ↪ X := Function.Embedding.subtype _
    let U : Finset T := Finset.univ.filter (fun i ↦ i.val ∈ S)
    have hU : U.Nonempty := by
      obtain ⟨x,hx⟩ := hS
      exact ⟨⟨x,hST hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
    have hUS : U.map e = S := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
        exact (Finset.mem_filter.mp hi).2
      · exact fun hx ↦ Finset.mem_map.mpr ⟨⟨x,hST hx⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,hx⟩, rfl⟩
    have hUT : (Finset.univ : Finset T).map e = T := by ext; simp [e]
    obtain ⟨φ, c, hc, hm⟩ := P.exists_point_diagonal_map e
    have hle := rawLogPrice_mono φ hc
      (Raw.maskDiagonal_restricts_of_subset (K := K) (Finset.subset_univ U) (Fin 2))
    change c * Real.logb 2 _ ≤ c * Real.logb 2 _ at hle
    rw [← hm U hU, ← hm Finset.univ Finset.univ_nonempty, hUS, hUT] at hle
    exact hle

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0059
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.ClassComparison
section
/-!
# Strict comparison on the nonzero tensor classes

The ground-field comparison theorem is isolated as `StrictSpectralComparison`.
From a restriction to a sum of classes we extract local images in the target's
own format. Distributing powers over the direct sum and retaining its nonzero
images gives the expanded comparison used by the doubling argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped BigOperators NNReal Classical

universe v u w

variable (I : Type u) (K : Type w) [Fintype I] [Nonempty I] [Field K]

/-- Nonzero tensors are closed under tensor product. -/
def nonzeroClasses : Submonoid (TensorClass.{v} I K) where
  carrier := {t | t ≠ 0}
  one_mem' := one_ne_zero
  mul_mem' := mul_ne_zero

/-- Addition denotes tensor product, for taking logarithms of multiplicative prices. -/
abbrev NonzeroProduct := Additive (nonzeroClasses.{v} I K)

variable {I K}

/-- Forget the proof that a tensor class is nonzero. -/
abbrev classOfProduct (x : NonzeroProduct.{v} I K) : TensorClass.{v} I K := x.toMul.val

theorem unit_le_nonzeroClass (x : nonzeroClasses.{v} I K) : 1 ≤ x.val :=
  one_le_of_ne_zero x.property

/-- The normalized base-two log price of an actual ground-field spectral point. -/
abbrev logPoint (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop)) :
    NonzeroProduct.{v} I K →+ ℝ := spectralLogHom unit_le_nonzeroClass f

/-- Representatives for an ordinary sum all have the target's local coordinates. -/
def ClassOrdinarySum (X : NonzeroProduct.{v} I K) (L : ℕ) (Z : Fin L → NonzeroProduct.{v} I K) :
    Prop :=
  ∃ (R : Raw.{v} I K) (z : Fin L → (∀ i, R.Leg i) → K),
    ofRaw R = classOfProduct X ∧ R.coeff = ∑ l, z l ∧
    ∀ l, ofRaw { R with coeff := z l } = classOfProduct (Z l)

/-- Move the summands to the local format of a chosen representative of the target.
Each transported summand is a local restriction of its original class. -/
theorem ClassOrdinarySum.in_format {X : NonzeroProduct.{v} I K} {L : ℕ} {Z : Fin L → _}
    (hs : ClassOrdinarySum X L Z) (R : Raw.{v} I K) (hR : ofRaw R = classOfProduct X) :
    ∃ t : Fin L → (∀ i, R.Leg i) → K, R.coeff = ∑ l, t l ∧
      ∀ l, ofRaw { R with coeff := t l } ≤ classOfProduct (Z l) := by
  obtain ⟨U, z, hU, hz, hclass⟩ := hs
  obtain ⟨M, hM⟩ := (ofRaw_le_iff.mp (hR.trans hU.symm).le)
  let t (l : Fin L) (x : ∀ i, R.Leg i) := ∑ a, z l a * ∏ i, M i (x i) (a i)
  refine ⟨t, ?_, fun l => ?_⟩
  · funext x
    rw [hM, hz, Finset.sum_apply]
    simp only [Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  · rw [← hclass l]
    exact ⟨M, fun _ => rfl⟩

/-- Transfer a class ordinary sum into a prescribed format and drop precisely
its zero images. This permits the stretch estimate to be applied to its stated
diagonal-times-private-products representative. -/
theorem ClassOrdinarySum.nonzero_in_format {X : NonzeroProduct.{v} I K} {L : ℕ} {Z : Fin L → _}
    (hs : ClassOrdinarySum X L Z) (R : Raw.{v} I K) (hR : ofRaw R = classOfProduct X) :
    ∃ N : ℕ, 0 < N ∧ N ≤ L ∧ ∃ t : Fin N → (∀ i, R.Leg i) → K,
      R.coeff = ∑ j, t j ∧
      ∀ j, t j ≠ 0 ∧ ∃ l, ofRaw { R with coeff := t j } ≤ classOfProduct (Z l) := by
  obtain ⟨z, hsum, hle⟩ := hs.in_format R hR
  have hn : R.coeff ≠ 0 := fun h => X.toMul.property (hR.symm.trans ((ofRaw_eq_zero_iff _).mpr h))
  obtain ⟨N, hN, hcount, idx, hnz, heq⟩ := ComparisonExpansion.nonzero_terms_of_sum hn z hsum
  exact ⟨N, hN, hcount.trans_eq (Fintype.card_fin L), z ∘ idx, heq,
    fun j => ⟨hnz j, idx j, hle _⟩⟩

/-- The strict comparison assertion of Proposition 2.1, without any expansion
or finite-family cost information built into it. -/
def StrictSpectralComparison (I : Type u) (K : Type w) [Fintype I] [Nonempty I] [Field K] : Prop :=
  ∀ X Y : TensorClass.{v} I K, X ≠ 0 → Y ≠ 0 →
    (∀ f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop), f.val X < f.val Y) →
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → X ^ n ≤ C • (Y ^ n)

omit [Nonempty I] in
private theorem split_add (R : Raw.{v} I K) (Y V : TensorClass.{v} I K)
    (h : ofRaw R ≤ Y + V) :
    ∃ A B : (∀ i, R.Leg i) → K, R.coeff = A + B ∧
      ofRaw { R with coeff := A } ≤ Y ∧ ofRaw { R with coeff := B } ≤ V := by
  induction Y using Quotient.inductionOn with | h Y =>
  induction V using Quotient.inductionOn with | h V =>
  obtain ⟨M, hM⟩ := h
  let image {B : I → Type v} [∀ i, Fintype (B i)] (T : (∀ i, B i) → K)
      (N : ∀ i, R.Leg i → B i → K) (x : ∀ i, R.Leg i) := ∑ a, T a * ∏ i, N i (x i) (a i)
  let left := fun i x a => M i x (Sum.inl a)
  let right := fun i x a => M i x (Sum.inr a)
  refine ⟨image Y.coeff left, image V.coeff right, ?_, ⟨left, fun _ => rfl⟩, ⟨right, fun _ => rfl⟩⟩
  funext x
  have hh := hM x
  change R.coeff x = ∑ a, sumCoeff Y.coeff V.coeff a * ∏ i, M i (x i) (a i) at hh
  simpa [sumCoeff, add_mul, Finset.sum_add_distrib, sum_pushCoeff_mul, image, left, right] using hh

/-- A restriction to a finite direct sum gives an ordinary sum in *any given*
representative of the target, with one local image for each source class. -/
theorem images_of_le_sum {J : Type*} [Fintype J] (R : Raw.{v} I K)
    (Y : J → TensorClass.{v} I K) (h : ofRaw R ≤ ∑ j, Y j) :
    ∃ Z : J → (∀ i, R.Leg i) → K, R.coeff = ∑ j, Z j ∧
      ∀ j, ofRaw { R with coeff := Z j } ≤ Y j := by
  have aux (s : Finset J) (x : (∀ i, R.Leg i) → K)
      (hx : ofRaw { R with coeff := x } ≤ ∑ j ∈ s, Y j) :
      ∃ Z : J → (∀ i, R.Leg i) → K, x = ∑ j ∈ s, Z j ∧
        ∀ j ∈ s, ofRaw { R with coeff := Z j } ≤ Y j := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      have hx' : ofRaw { R with coeff := x } = 0 :=
        le_antisymm (by simpa using hx) (zero_le_tensor _)
      exact ⟨0, by simpa using (ofRaw_eq_zero_iff _).mp hx', by simp⟩
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj] at hx
      obtain ⟨a, b, heq, ha, hb⟩ := split_add {R with coeff := x} _ _ hx
      obtain ⟨Z, hZ, hle⟩ := ih b hb
      refine ⟨Function.update Z j a, ?_, ?_⟩
      · rw [Finset.sum_insert hj, Function.update_self]
        rw [show ∑ l ∈ s, Function.update Z j a l = ∑ l ∈ s, Z l from
          Finset.sum_congr rfl fun l hl => Function.update_of_ne (show l ≠ j from fun h => hj (h ▸ hl)) ..]
        exact heq.trans (congrArg (a + ·) hZ)
      · intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hs
        · simpa using ha
        · simpa [Function.update_of_ne (show l ≠ j from fun e => hj (e ▸ hs))] using hle l hs
  obtain ⟨Z, hsum, hle⟩ := aux Finset.univ R.coeff h
  exact ⟨Z, hsum, fun j => hle j (Finset.mem_univ _)⟩

/-- On the concrete tensor semiring, strict comparison for two classes suffices
for the expansion with a bounded number of nonzero ordinary summands. -/
theorem expandedStrictComparison_of_strict (strict : StrictSpectralComparison.{v} I K) :
    ExpandedStrictComparison (Set.range (logPoint.{v} (I := I) (K := K)))
      (fun x y => classOfProduct x ≤ classOfProduct y) ClassOrdinarySum := by
  intro J X Y hJ hlog
  let y := fun i => classOfProduct (Y i)
  have summand_le (j : Fin J) : y j ≤ ∑ i, y i := by
    rw [← Finset.sum_erase_add Finset.univ y (Finset.mem_univ j)]
    simpa using add_mono (zero_le_tensor (∑ i ∈ Finset.univ.erase j, y i)) (le_refl (y j))
  have hnonzero : ∑ i, y i ≠ 0 := by
    let j : Fin J := ⟨0, hJ⟩
    intro hz
    exact (Y j).toMul.property (le_antisymm ((summand_le j).trans_eq hz) (zero_le_tensor _))
  have greater (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop)) :
      f.val (classOfProduct X) < f.val (∑ i, y i) := by
    obtain ⟨i, hi⟩ := hlog (logPoint f) ⟨f, rfl⟩
    apply lt_of_lt_of_le _ (f.property.2.2.2.2 _ _ (summand_le i))
    by_contra! hh
    apply hi.not_ge
    apply Real.logb_le_logb_of_le (by norm_num)
    · exact_mod_cast zero_lt_one.trans_le (one_le_spectral_value f (unit_le_nonzeroClass (Y i).toMul))
    · exact_mod_cast hh
  obtain ⟨C, hC, hx⟩ := strict _ _ X.toMul.property hnonzero greater
  refine ⟨C, hC, fun n hn => ?_⟩
  let P := Fin C × (Fin n → Fin J)
  let W (p : P) := ∑ t, Y (p.2 t)
  have prod (w : Fin n → Fin J) : classOfProduct (∑ t, Y (w t)) = ∏ t, y (w t) := by
    simp [classOfProduct, toMul_sum, y]
  have distrib : C • (∑ j, y j)^n = ∑ p : P, classOfProduct (W p) := by
    change _ = ∑ p : Fin C × (Fin n → Fin J), classOfProduct (∑ t, Y (p.2 t))
    rw [Fintype.sum_prod_type]
    simp only [prod, ← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_const]
  obtain ⟨R, hR⟩ := Quotient.exists_rep (classOfProduct (n • X))
  change ofRaw R = classOfProduct (n • X) at hR
  have hr : ofRaw R ≤ ∑ p : P, classOfProduct (W p) := by
    rw [hR, ← distrib]
    simpa [classOfProduct, y] using hx n hn
  obtain ⟨z, hsum, hle⟩ := images_of_le_sum R _ hr
  have hnz : R.coeff ≠ 0 := fun heq => (n • X).toMul.property
    (hR.symm.trans ((ofRaw_eq_zero_iff _).mpr heq))
  obtain ⟨L, hL, hcount, idx, hnz', heq⟩ := ComparisonExpansion.nonzero_terms_of_sum hnz z hsum
  let images (l : Fin L) : NonzeroProduct.{v} I K :=
    Additive.ofMul ⟨ofRaw { R with coeff := z (idx l) },
      fun h => hnz' l ((ofRaw_eq_zero_iff _).mp h)⟩
  exact ⟨L, hL, hcount.trans_eq (by simp [P]), images,
    ⟨R, z ∘ idx, hR, heq, fun _ => rfl⟩, fun l => ⟨(idx l).2, hle _⟩⟩

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ContractionPrice
section
/-!
# Old tensor prices after contracting a new party

A covector on the extra party contracts an enlarged tensor to the old sites.
Taking the supremum of the old prices over all covectors gives a monotone
cost on restriction classes, including for covectors on grouped wire copies.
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

/-- Contract the party indexed by `none` against a covector. -/
def contractNew (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) : Raw.{v} I K where
  Leg i := T.Leg (some i)
  finiteLeg _ := inferInstance
  coeff a := ∑ b, ξ b * T.coeff (Equiv.piOptionEquivProd.symm (b,a))

omit [Nonempty I] in
/-- A restriction on the enlarged site set pulls the new covector back by the
transpose of the new site's local map. The old sites keep their local maps. -/
theorem contractNew_restricts {X Y : Raw.{v} (Option I) K} (h : X.Restricts Y)
    (ξ : X.Leg none → K) : ∃ η : Y.Leg none → K, (X.contractNew ξ).Restricts (Y.contractNew η) := by
  classical
  let : DecidableEq (Option I) := fun _ _ ↦ Classical.propDecidable _
  obtain ⟨M, hm⟩ := h
  let η (b : Y.Leg none) := ∑ c, ξ c * M none c b
  refine ⟨η, fun i ↦ M (some i), ?_⟩
  intro (x : ∀ i, X.Leg (some i))
  change (∑ c, ξ c * X.coeff (Equiv.piOptionEquivProd.symm (c,x))) =
    ∑ a, (∑ b, η b * Y.coeff (Equiv.piOptionEquivProd.symm (b,a))) * _
  have he (c : X.Leg none) (x : ∀ i, X.Leg (some i)) :
      X.coeff (Equiv.piOptionEquivProd.symm (c,x)) =
        ∑ b, ∑ a, Y.coeff (Equiv.piOptionEquivProd.symm (b,a)) *
          (M none c b * ∏ i, M (some i) (x i) (a i)) := by
    rw [hm, ← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (Equiv.piOptionEquivProd (β := Y.Leg))
    intro y
    rw [Equiv.symm_apply_apply, Fintype.prod_option]
    rfl
  simp_rw [he]
  simp only [η, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ ?_
  dsimp [Equiv.piOptionEquivProd]
  ring

end Raw

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

/-- The old log price of the most expensive contraction, as a supremum. -/
def contractionPrice (T : Raw.{v} (Option I) K) : ℝ :=
  ⨆ ξ : T.Leg none → K, rawLogPrice φ 1 (T.contractNew ξ)

private theorem contraction_bdd (T : Raw.{v} (Option I) K) :
    BddAbove (Set.range fun ξ : T.Leg none → K ↦ rawLogPrice φ 1 (T.contractNew ξ)) := by
  classical
  let d := Fintype.card (∀ i, T.Leg (some i))
  refine ⟨rawLogPrice φ 1 (Raw.diagonal I K (ULift.{v} (Fin d))), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact rawLogPrice_mono φ zero_le_one ((T.contractNew ξ).restricts_diagonal I)

theorem le_contractionPrice (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) :
    rawLogPrice φ 1 (T.contractNew ξ) ≤ contractionPrice φ T := le_ciSup (contraction_bdd φ T) ξ

theorem contractionPrice_mono {X Y : Raw.{v} (Option I) K} (h : X.Restricts Y) :
    contractionPrice φ X ≤ contractionPrice φ Y := by
  apply ciSup_le
  intro ξ
  obtain ⟨η, hη⟩ := Raw.contractNew_restricts h ξ
  exact (rawLogPrice_mono φ zero_le_one hη).trans (le_contractionPrice φ Y η)

theorem contractionPrice_nonneg (T : Raw.{v} (Option I) K) : 0 ≤ contractionPrice φ T :=
  (rawLogPrice_nonneg φ zero_le_one _).trans (le_contractionPrice φ T 0)

omit [Fintype I] [Nonempty I] in
@[simp] theorem contractNew_coeff_sum {T : Raw.{v} (Option I) K} {L : ℕ}
    (ξ : T.Leg none → K) (Z : Fin L → (∀ i, T.Leg i) → K)
    (hs : T.coeff = ∑ l, Z l) :
    (T.contractNew ξ).coeff = ∑ l, (({T with coeff := Z l} : Raw _ K).contractNew ξ).coeff := by
  funext (a : ∀ i, T.Leg (some i))
  change (∑ b, ξ b * T.coeff (Equiv.piOptionEquivProd.symm (b,a))) = _
  simp only [hs, Finset.sum_apply, Finset.mul_sum, Raw.contractNew]
  rw [Finset.sum_comm]
  exact (Finset.sum_apply a Finset.univ (fun l : Fin L ↦ fun y : (∀ i, T.Leg (some i)) ↦ ∑ b, ξ b * Z l (Equiv.piOptionEquivProd.symm (b,y)))).symm

/-- The contraction estimate is independent of the tensor representative. -/
def classContractionPrice (X : TensorClass.{v} (Option I) K) : ℝ :=
  Quotient.liftOn X (contractionPrice φ) fun _ _ h ↦
    le_antisymm (contractionPrice_mono φ h.1) (contractionPrice_mono φ h.2)

theorem classContractionPrice_mono {X Y : TensorClass.{v} (Option I) K} (h : X ≤ Y) :
    classContractionPrice φ X ≤ classContractionPrice φ Y := by
  induction X, Y using Quotient.inductionOn₂ with | _ X Y =>
    exact contractionPrice_mono φ h

/-- One already-chosen summand realizes the largest contraction supremum.
Every covector bounds the price of the contracted sum by that supremum and
the cost of the summand tag, so the same holds after maximizing in the covector. -/
theorem classContractionPrice_ordinary_sum
    (X : NonzeroProduct.{v} (Option I) K) (L : ℕ) (Z : Fin L → NonzeroProduct.{v} (Option I) K)
    (h : ClassOrdinarySum X L Z) :
    ∃ l, classContractionPrice φ (classOfProduct X) ≤
      classContractionPrice φ (classOfProduct (Z l)) + Real.logb 2 L := by
  classical
  obtain ⟨T, z, hT, hsum, hz⟩ := h
  have hL : 0 < L := by
    by_contra! hL
    obtain rfl : L = 0 := Nat.eq_zero_of_le_zero hL
    exact X.toMul.property (hT.symm.trans ((ofRaw_eq_zero_iff T).mpr (by simpa using hsum)))
  have : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_max (fun l ↦ classContractionPrice φ (classOfProduct (Z l)))
  refine ⟨j, ?_⟩
  rw [← hT]
  change contractionPrice φ T ≤ _
  apply ciSup_le
  intro ξ
  have hh := contractNew_coeff_sum ξ z hsum
  by_cases he : (T.contractNew ξ).coeff = 0
  · rw [rawLogPrice_zero φ 1 _ he, ← hz j]
    exact add_nonneg (contractionPrice_nonneg φ _) (Real.logb_nonneg (by norm_num)
      (by exact_mod_cast hL : (1 : ℝ) ≤ L))
  let zz (l : Fin L) := ({T with coeff := z l} : Raw _ K).contractNew ξ
  let C (l : Fin L) : (∀ i, T.Leg (some i)) → K := (zz l).coeff
  change (T.contractNew ξ).coeff = ∑ l, C l at hh
  obtain ⟨l, _, hp⟩ := ordinary_sum_logb_le φ C (hh ▸ he) zero_le_one
  have hprice : rawLogPrice φ 1 (T.contractNew ξ) ≤ rawLogPrice φ 1 (zz l) + Real.logb 2 L := by
    have heq := congrArg (coeffValue φ (A := fun i => T.Leg (some i))) hh
    simp only [← heq, Fintype.card_fin, one_mul] at hp
    simpa [rawLogPrice, coeffValue, ofCoeffs, C, zz, Raw.contractNew] using hp
  refine hprice.trans (add_le_add_left (?_ : rawLogPrice φ 1 (zz l) ≤ _) _)
  exact (le_contractionPrice φ {T with coeff := z l} ξ).trans (by
    change classContractionPrice φ (ofRaw _) ≤ _
    rw [hz]
    exact hj l)

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.WireClassComparison
section
/-!
# Strict spectral comparison with a varying preferred wire

A spectral point may prefer a different pair at each point. The direct sum over
all pairs gives a single source class for strict comparison, before the power
and copy count are chosen.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Classical

namespace SiteTensor

noncomputable section

universe v
variable {I F : Type*} [Fintype I] [Nonempty I] [Field F]
  {E : Type*} [Fintype E] [Nonempty E]

/-- If each normalized point prices one amplified candidate above the amplified target,
strict comparison produces a common copy count, uniform in every subsequent power. -/
theorem strict_comparison_of_log_power_cover
    (strict : StrictSpectralComparison.{v} I F)
    {X : TensorClass.{v} I F} (Y : E → TensorClass.{v} I F)
    (hX : X ≠ 0) (hY : ∀ e, Y e ≠ 0) (m : ℕ) (b : E → ℕ)
    (cover : ∀ φ : normalizedSpectrum (S := TensorClass.{v} I F) (· ≤ ·), ∃ e,
      (m : ℝ) * Real.logb 2 (φ.val X : ℝ) < b e * Real.logb 2 (φ.val (Y e) : ℝ)) :
    ∃ K : ℕ, 0 < K ∧ ∀ j : ℕ, 0 < j →
      (X ^ m) ^ j ≤ K • ((∑ e, Y e ^ b e) ^ j) := by
  classical
  have part (e : E) : Y e ^ b e ≤ ∑ t, Y t ^ b t := by
    rw [← Finset.sum_erase_add Finset.univ (fun t => Y t ^ b t) (Finset.mem_univ e)]
    simpa only [zero_add] using add_mono (zero_le_tensor _) (le_refl (Y e ^ b e))
  have hy : ∑ e, Y e ^ b e ≠ 0 := by
    let e := Classical.arbitrary E
    intro h
    exact (pow_ne_zero (b e) (hY e)) (le_antisymm ((part e).trans_eq h) (zero_le_tensor _))
  apply strict _ _ (pow_ne_zero _ hX) hy
  intro φ
  obtain ⟨e, he⟩ := cover φ
  apply lt_of_lt_of_le _ (φ.property.2.2.2.2 _ _ (part e))
  change (normalizedSpectrum.toRingHom φ) (X ^ m) < (normalizedSpectrum.toRingHom φ) (Y e ^ b e)
  rw [map_pow, map_pow]
  have hxpos : 0 < (φ.val X : ℝ) := by exact_mod_cast spectral_value_pos φ hX
  have hypos : 0 < (φ.val (Y e) : ℝ) := by exact_mod_cast spectral_value_pos φ (hY e)
  rw [← Real.logb_pow, ← Real.logb_pow] at he
  exact_mod_cast (Real.logb_lt_logb_iff (by norm_num : 1 < (2 : ℝ))
    (pow_pos hxpos m) (pow_pos hypos (b e))).mp he

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ContractSum
section
/-! # Contraction of a block direct sum -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

universe v
variable {I : Type*}

private abbrev extendIndex {L : Option I → Type v} (b : L none) (a : ∀ i, L (some i)) :
    ∀ j, L j := Equiv.piOptionEquivProd.symm (b, a)

private theorem extendIndex_inl {A B : Option I → Type v} (b : A none) (a : ∀ i, A (some i)) :
    extendIndex (L := fun j => A j ⊕ B j) (Sum.inl b) (fun i => Sum.inl (a i)) =
      (fun j => Sum.inl (extendIndex b a j)) := by
  funext j
  cases j <;> rfl

private theorem extendIndex_inr {A B : Option I → Type v} (b : B none) (a : ∀ i, B (some i)) :
    extendIndex (L := fun j => A j ⊕ B j) (Sum.inr b) (fun i => Sum.inr (a i)) =
      (fun j => Sum.inr (extendIndex b a j)) := by
  funext j
  cases j <;> rfl

variable {K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- Contracting the new site of a direct sum contracts each of its two blocks
against the corresponding part of the covector. -/
theorem ofRaw_contractNew_add (X Y : Raw.{v} (Option I) K) (ξ : X.Leg none ⊕ Y.Leg none → K) :
    ofRaw ((X.add Y).contractNew ξ) =
      ofRaw (X.contractNew (ξ ∘ Sum.inl)) + ofRaw (Y.contractNew (ξ ∘ Sum.inr)) := by
  classical
  rw [← ofRaw_add, ofRaw_eq_iff]
  apply Raw.reindex_equivalent (X := (X.add Y).contractNew ξ)
    (Y := (X.contractNew (ξ ∘ Sum.inl)).add (Y.contractNew (ξ ∘ Sum.inr)))
    (fun _ => Equiv.refl _)
  intro (a : ∀ i, X.Leg (some i) ⊕ Y.Leg (some i))
  change (∑ z : X.Leg none ⊕ Y.Leg none, ξ z * sumCoeff X.coeff Y.coeff
    (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) z a)) =
      sumCoeff (fun x => ∑ b, ξ (Sum.inl b) * X.coeff (extendIndex b x))
        (fun y => ∑ b, ξ (Sum.inr b) * Y.coeff (extendIndex b y)) a
  rw [Fintype.sum_sum_type]
  by_cases hl : ∃ x : ∀ i, X.Leg (some i), (fun i => Sum.inl (x i)) = a
  · obtain ⟨x, rfl⟩ := hl
    rw [sumCoeff_inl]
    simp_rw [extendIndex_inl, sumCoeff_inl]
    have hm (b : Y.Leg none) : sumCoeff X.coeff Y.coeff
        (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) (Sum.inr b) (fun i => Sum.inl (x i))) = 0 := by
      apply sumCoeff_mixed
      · intro z hz
        cases congrFun hz none
      · intro z hz
        cases congrFun hz (some (Classical.arbitrary I))
    simp [hm]
  by_cases hr : ∃ y : ∀ i, Y.Leg (some i), (fun i => Sum.inr (y i)) = a
  · obtain ⟨y, rfl⟩ := hr
    rw [sumCoeff_inr]
    simp_rw [extendIndex_inr, sumCoeff_inr]
    have hm (b : X.Leg none) : sumCoeff X.coeff Y.coeff
        (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) (Sum.inl b) (fun i => Sum.inr (y i))) = 0 := by
      apply sumCoeff_mixed
      · intro z hz
        cases congrFun hz (some (Classical.arbitrary I))
      · intro z hz
        cases congrFun hz none
    simp [hm]
  have hm (b : X.Leg none ⊕ Y.Leg none) : sumCoeff X.coeff Y.coeff
      (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) b a) = 0 := by
    apply sumCoeff_mixed
    · intro z hz
      exact hl ⟨fun i => z (some i), funext fun i => congrFun hz (some i)⟩
    · intro z hz
      exact hr ⟨fun i => z (some i), funext fun i => congrFun hz (some i)⟩
  rw [sumCoeff_mixed _ _ a (not_exists.mp hl) (not_exists.mp hr)]
  simp [hm]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ContractNonzero
section
/-! # Detecting a nonzero tensor by contraction at the new party -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

namespace SiteTensor.Raw

universe v
variable {I K : Type*} [Fintype I] [Field K]

/-- Contracting against a coordinate covector recovers a nonzero slice of
any nonzero enlarged tensor. -/
theorem exists_contractNew_ne_zero (T : Raw.{v} (Option I) K) (h : T.coeff ≠ 0) :
    ∃ ξ : T.Leg none → K, (T.contractNew ξ).coeff ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, T.coeff a ≠ 0 := by
    by_contra! hz
    exact h (funext hz)
  let e := Equiv.piOptionEquivProd (β := T.Leg)
  refine ⟨fun b ↦ if (e a).1 = b then 1 else 0, fun hz ↦ ha ?_⟩
  have hs := congrFun hz (e a).2
  change (∑ b, (if (e a).1 = b then 1 else 0) * T.coeff (e.symm (b, (e a).2))) = 0 at hs
  simpa [ite_mul] using hs

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionStar
section
/-! # A pair of wires meeting at one new party

A covector at the new party has one entry for each pair of endpoint labels.
Contracting the two wires reads that entry at the two old endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

namespace SiteTensor.Raw

variable {I : Type*} (K : Type*) [Field K]

/-- The new party holds both labels, and each old endpoint holds its own label. -/
def newStar (a b : I) (A B : Type) [Fintype A] [Fintype B] : Raw.{0} (Option I) K where
  Leg := Option.rec (A × B) (fun i ↦ (i = a → A) × (i = b → B))
  finiteLeg := Option.rec (inferInstanceAs (Fintype (A × B))) (fun i ↦
    Fintype.ofFinite ((i = a → A) × (i = b → B)))
  coeff x := (if (x none).1 = (x (some a)).1 rfl then 1 else 0) *
    (if (x none).2 = (x (some b)).2 rfl then 1 else 0)

/-- Contracting the common end of the two wires gives the matrix of the covector. -/
theorem contractNew_newStar_coeff [Fintype I] (a b : I) (A B : Type) [Fintype A] [Fintype B]
    (ξ : A × B → K) (x : ∀ i, (i = a → A) × (i = b → B)) :
    ((newStar K a b A B).contractNew ξ).coeff x = ξ ((x a).1 rfl, (x b).2 rfl) := by
  change (∑ s : A × B, ξ s * ((if s.1 = (x a).1 rfl then 1 else 0) *
    (if s.2 = (x b).2 rfl then 1 else 0))) = _
  rw [Fintype.sum_prod_type]
  simp [mul_ite]

end SiteTensor.Raw

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionGenerator
section
/-! # Factoring the two wires incident to a new party -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace SiteTensor

variable {I : Type*} (K : Type*) [Field K]

private abbrev wireFiber (a : I) (s : Option I) :=
  {j : Fin 2 // ![none, some a] j = s}

private theorem wireFiber_ext (a : I) (s : Option I) (u v : wireFiber a s) : u = v := by
  apply Subtype.ext
  have h := u.property.trans v.property.symm
  rcases u with ⟨u, _⟩
  rcases v with ⟨v, _⟩
  fin_cases u <;> fin_cases v <;> simp_all

private theorem wireFiber_eq {a i : I} (j : wireFiber a (some i)) : i = a := by
  obtain ⟨j, h⟩ := j
  fin_cases j <;> simp_all

private def newLegEquiv (a : I) (A : Type) (s : Option I) :
    Option.rec A (fun i ↦ i = a → A) s ≃ (wireFiber a s → A) :=
  match s with
  | none =>
    { toFun := fun x _ ↦ x
      invFun := fun f ↦ f ⟨0, rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun j ↦ congrArg f (wireFiber_ext _ _ _ j) }
  | some i =>
    { toFun := fun f j ↦ f (wireFiber_eq j)
      invFun := fun g hi ↦ g ⟨1, by subst i; rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun j ↦ congrArg f (wireFiber_ext _ _ _ j) }

private theorem twoDiagonal_coeff (A : Type) [Fintype A] (x : Fin 2 → A) :
    (Raw.diagonal (Fin 2) K A).coeff x = if x 0 = x 1 then 1 else 0 := by
  rw [Raw.diagonal_coeff_at (1 : Fin 2)]
  simp [Fin.forall_fin_two]

/-- Pairing the labels at the common new party and at each old party gives
the product of the independently grouped endpoint wires. -/
theorem ofRaw_newStar [Fintype I] (a b : I) (A B : Type) [Fintype A] [Fintype B] :
    ofRaw (Raw.newStar K a b A B) =
      ofRaw ((Raw.diagonal (Fin 2) K A).group ![none, some a]) *
      ofRaw ((Raw.diagonal (Fin 2) K B).group ![none, some b]) := by
  let W (i : I) (D : Type) [Fintype D] := (Raw.diagonal (Fin 2) K D).group ![none, some i]
  let e (s : Option I) : (Raw.newStar K a b A B).Leg s ≃ ((W a A).mul (W b B)).Leg s :=
    match s with
    | none => (newLegEquiv a A none).prodCongr (newLegEquiv b B none)
    | some i => (newLegEquiv a A (some i)).prodCongr (newLegEquiv b B (some i))
  rw [← ofRaw_mul]
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  let u (j : Fin 2) : A := (e (![none, some a] j) (x _)).1 ⟨j, rfl⟩
  let v (j : Fin 2) : B := (e (![none, some b] j) (x _)).2 ⟨j, rfl⟩
  change _ = (Raw.diagonal (Fin 2) K A).coeff u * (Raw.diagonal (Fin 2) K B).coeff v
  rw [twoDiagonal_coeff K A u, twoDiagonal_coeff K B v]
  rfl

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.DiagonalContraction
section
/-! # Contraction prices of repeated tensors

In a block direct sum, a covector is a pair of independent covectors on its
summands. Thus the supremum of the ordinary spectral values is additive.
Taking logarithms gives the exact price increase for a positive number of
copies of a nonzero tensor.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Classical

noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

def contractedValue (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) : ℝ :=
  φ.val (ofRaw (T.contractNew ξ))

def rawContractionValue (T : Raw.{v} (Option I) K) : ℝ :=
  ⨆ ξ, contractedValue φ T ξ

private theorem rawContractionValue_bdd (T : Raw.{v} (Option I) K) :
    BddAbove (Set.range (contractedValue φ T)) := by
  let d := Fintype.card (∀ i, T.Leg (some i))
  refine ⟨(φ.val (ofRaw (Raw.diagonal I K (ULift.{v} (Fin d)))) : ℝ), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact_mod_cast φ.property.2.2.2.2 _ _ (ofRaw_le_iff.mpr ((T.contractNew ξ).restricts_diagonal I))

private theorem le_rawContractionValue (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) :
    contractedValue φ T ξ ≤ rawContractionValue φ T :=
  le_ciSup (rawContractionValue_bdd φ T) ξ

theorem rawContractionValue_mono {X Y : Raw.{v} (Option I) K} (h : X.Restricts Y) :
    rawContractionValue φ X ≤ rawContractionValue φ Y := by
  apply ciSup_le
  intro ξ
  obtain ⟨η, hη⟩ := Raw.contractNew_restricts h ξ
  apply le_trans _ (le_rawContractionValue φ Y η)
  exact_mod_cast φ.property.2.2.2.2 _ _ (ofRaw_le_iff.mpr hη)

/-- The supremum of the ordinary values of all contractions at the extra site. -/
def classContractionValue (X : TensorClass.{v} (Option I) K) : ℝ :=
  Quotient.liftOn X (rawContractionValue φ) fun _ _ h ↦
    le_antisymm (rawContractionValue_mono φ h.1) (rawContractionValue_mono φ h.2)

theorem classContractionPrice_eq_logb {X : TensorClass.{v} (Option I) K}
    (h : 1 ≤ classContractionValue φ X) :
    classContractionPrice φ X = Real.logb 2 (classContractionValue φ X) := by
  induction X using Quotient.inductionOn with | _ T =>
    change 1 ≤ rawContractionValue φ T at h
    change contractionPrice φ T = Real.logb 2 (rawContractionValue φ T)
    apply le_antisymm
    · apply ciSup_le
      intro ξ
      change 1 * Real.logb 2 (contractedValue φ T ξ) ≤ _
      rw [one_mul]
      by_cases hz : contractedValue φ T ξ = 0
      · simpa [hz] using Real.logb_nonneg (b := 2) (by norm_num) h
      · have hp : 0 ≤ contractedValue φ T ξ := NNReal.coe_nonneg _
        exact Real.logb_le_logb_of_le (by norm_num) (lt_of_le_of_ne hp (Ne.symm hz))
          (le_rawContractionValue φ T ξ)
    · apply (Real.logb_le_iff_le_rpow (by norm_num) (zero_lt_one.trans_le h)).mpr
      apply ciSup_le
      intro ξ
      by_cases hz : contractedValue φ T ξ = 0
      · rw [hz]
        positivity
      · have hp : 0 ≤ contractedValue φ T ξ := NNReal.coe_nonneg _
        apply (Real.logb_le_iff_le_rpow (by norm_num) (lt_of_le_of_ne hp (Ne.symm hz))).mp
        simpa only [rawLogPrice, one_mul, contractedValue] using le_contractionPrice φ T ξ

theorem one_le_classContractionValue {X : TensorClass.{v} (Option I) K} (hX : X ≠ 0) :
    1 ≤ classContractionValue φ X := by
  induction X using Quotient.inductionOn with | _ T =>
    obtain ⟨ξ, hξ⟩ := T.exists_contractNew_ne_zero (fun h ↦ hX ((ofRaw_eq_zero_iff T).mpr h))
    apply le_trans _ (le_rawContractionValue φ T ξ)
    exact_mod_cast one_le_raw_spectralValue φ (T.contractNew ξ) hξ

/-- The old spectral values of the blocks add, and their covectors can be
chosen independently. -/
theorem classContractionValue_add (X Y : TensorClass.{v} (Option I) K) :
    classContractionValue φ (X + Y) = classContractionValue φ X + classContractionValue φ Y := by
  induction X, Y using Quotient.inductionOn₂ with | _ X Y =>
    change rawContractionValue φ (X.add Y) = rawContractionValue φ X + rawContractionValue φ Y
    have hv (ζ : X.Leg none ⊕ Y.Leg none → K) :
        contractedValue φ (X.add Y) ζ =
          contractedValue φ X (ζ ∘ Sum.inl) + contractedValue φ Y (ζ ∘ Sum.inr) := by
      simp only [contractedValue, ofRaw_contractNew_add, φ.property.2.2.1, NNReal.coe_add]
    apply le_antisymm
    · apply ciSup_le
      intro ζ
      apply (hv ζ).le.trans
      exact add_le_add (le_rawContractionValue φ X _) (le_rawContractionValue φ Y _)
    · apply le_sub_iff_add_le.mp
      apply ciSup_le
      intro ξ
      apply le_sub_iff_add_le.mpr
      apply le_sub_iff_add_le'.mp
      apply ciSup_le
      intro η
      apply le_sub_iff_add_le'.mpr
      exact (hv (Sum.elim ξ η)).symm.le.trans (le_rawContractionValue φ (X.add Y) _)

theorem classContractionValue_natCast_mul (k : ℕ) (X : TensorClass.{v} (Option I) K) :
    classContractionValue φ (k * X) = k * classContractionValue φ X := by
  induction k with
  | zero =>
    have h := classContractionValue_add φ (0 : TensorClass.{v} (Option I) K) 0
    simp only [add_zero] at h
    simpa using (show classContractionValue φ (0 : TensorClass.{v} (Option I) K) = 0 by linarith)
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, classContractionValue_add, ih,
      Nat.cast_succ, add_mul, one_mul]

/-- A positive full diagonal at all sites raises the contraction price of a
nonzero enlarged tensor by the logarithm of its number of labels. -/
theorem classContractionPrice_natCast_mul {k : ℕ} (hk : 0 < k)
    {X : TensorClass.{v} (Option I) K} (hX : X ≠ 0) :
    classContractionPrice φ (k * X) = Real.logb 2 k + classContractionPrice φ X := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hval := one_le_classContractionValue φ hX
  have hmul : 1 ≤ classContractionValue φ (k * X) := by
    rw [classContractionValue_natCast_mul]
    exact one_le_mul_of_one_le_of_one_le hk' hval
  rw [classContractionPrice_eq_logb φ hmul, classContractionPrice_eq_logb φ hval,
    classContractionValue_natCast_mul, Real.logb_mul (by positivity) (zero_lt_one.trans_le hval).ne']

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.Identity
section
/-! # The ordinary sum identity for an exterior split

The marked coefficient tensor multiplied by the diagonal on an exterior
level is the ordinary sum of the two orders of exterior contraction. Grouping
any of the labels preserves this coefficient identity, giving the restriction
bound on the sum of their classes even when the placement has collisions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor.Relocation

open Exterior
open scoped BigOperators Classical

variable {I J : Type} {K : Type*} {A : I → Type} [CommRing K] {Q b : ℕ}

/-- The two orders of contraction produce a diagonal on the exterior labels,
with the original marked tensor as coefficient. -/
theorem plus_add_minus_eq (T : (∀ i, A i) → Fin Q → K)
    (x : ∀ i, A i) (i : Fin Q) (α β : Level Q (b + 1)) :
    plusCoeff T (create K) (contract K) x i α β +
      minusCoeff T (contract K) (create K) x i α β =
        T x i * (if α = β then 1 else 0) := by
  have h := split_coeff K (T x) i β α
  simp only [Matrix.mul_apply, Finset.sum_mul] at h
  simpa only [plusCoeff, minusCoeff, mul_assoc, mul_comm, mul_left_comm, eq_comm] using h

/-- In any placement, the restriction class of an ordinary sum is at most the
direct sum of its classes. All three local formats agree definitionally. -/
theorem grouped_split_le_of_add {U H : Type} [Fintype U] [Fintype H]
    [Fintype I] [Fintype J] [Nonempty J] [∀ i, Fintype (A i)]
    (σ : I → J) (c a d : J) (P S R : (∀ i, A i) → U → H → H → K)
    (hsum : ∀ x i α β, P x i α β = S x i α β + R x i α β) :
    ofRaw ((split A U H P).group (placeSplit σ c a d)) ≤
      ofRaw ((split A U H S).group (placeSplit σ c a d)) +
        ofRaw ((split A U H R).group (placeSplit σ c a d)) := by
  let V (f : (∀ i, A i) → U → H → H → K) := (split A U H f).group (placeSplit σ c a d)
  let s : (∀ j, (V P).Leg j) → K := (V S).coeff
  let t : (∀ j, (V P).Leg j) → K := (V R).coeff
  have he : (V P).coeff = s + t := funext fun _ => hsum _ _ _ _
  apply ofRaw_le_iff.mpr
  change Crossing.IsRestriction (V P).coeff (sumCoeff s t)
  rw [he]
  exact ordinary_add_restricts _ _

/-- The class inequality at every node of the exterior splitting tree. -/
theorem grouped_split_le [Fintype I] [Fintype J] [Nonempty J] [∀ i, Fintype (A i)]
    (T : (∀ i, A i) → Fin Q → K) (σ : I → J) (c a d : J) :
    ofRaw ((split A (Fin Q) (Level Q (b + 1))
      (fun x i α β => T x i * (if α = β then 1 else 0))).group (placeSplit σ c a d)) ≤
      ofRaw ((split A (Fin Q) (Level Q (b + 1)) (plusCoeff T (create K) (contract K))).group
        (placeSplit σ c a d)) +
      ofRaw ((split A (Fin Q) (Level Q (b + 1)) (minusCoeff T (contract K) (create K))).group
        (placeSplit σ c a d)) :=
  grouped_split_le_of_add σ c a d _ _ _ fun x i α β => (plus_add_minus_eq T x i α β).symm

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.FiniteBound
section
/-! # Prices of the two exterior restrictions

The restriction in the tensor semiring yields an ordinary two-branch price
bound. Subtracting the wire cost from both branches leaves the differences
of the logarithms of adjacent exterior dimensions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical NNReal
open Real

namespace SiteTensor

variable {J : Type} {K : Type*} [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))

private theorem logprice_le_of_sum (X Y Z : Raw.{0} J K) (c : ℝ) (hc : 0 ≤ c)
    (hX : X.coeff ≠ 0) (hs : ofRaw X ≤ ofRaw Y + ofRaw Z) :
    rawLogPrice φ c X ≤ c + max (rawLogPrice φ c Y) (rawLogPrice φ c Z) := by
  let f (T : Raw.{0} J K) : ℝ := φ.val (ofRaw T)
  have hx : 0 < f X := by exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ X hX)
  have hnn := φ.property.2.2.2.2 _ _ hs
  rw [φ.property.2.2.1] at hnn
  have h : f X ≤ f Y + f Z := by exact_mod_cast hnn
  have branch {U : Raw.{0} J K} (hU : f X ≤ 2 * f U) : rawLogPrice φ c X ≤ c + rawLogPrice φ c U := by
    have hu : 0 < f U := by linarith
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hx hU
    rw [Real.logb_mul (by norm_num) hu.ne', Real.logb_self_eq_one (by norm_num)] at hl
    change c * logb 2 (f X) ≤ c + c * logb 2 (f U)
    linarith [mul_le_mul_of_nonneg_left hl hc]
  rcases le_total (f Y) (f Z) with h' | h'
  · exact (branch (U := Z) (by linarith)).trans (by gcongr; exact le_max_right _ _)
  · exact (branch (U := Y) (by linarith)).trans (by gcongr; exact le_max_left _ _)

omit [Fintype J] [Nonempty J] in
private theorem wire_coeff_nonzero (M : Type) [Fintype M] [Nonempty M] (p q : J) :
    (Relocation.wire K M p q).coeff ≠ 0 := by
  unfold Relocation.wire
  apply (Raw.group_ne_zero_iff ..).mpr
  intro h
  have H := congrFun h (fun _ => Classical.arbitrary M)
  change (Raw.diagonal (Fin 2) K M).coeff (fun _ => Classical.arbitrary M) = 0 at H
  simp [Raw.diagonal_coeff_at (0 : Fin 2)] at H

/-- The finite two-branch bound, for a marked tensor at three sites. The
input is the class inequality obtained by summing the two exterior restrictions. -/
theorem relocation_finite_price_bound (A B C : Raw.{0} J K)
    (hA : A.coeff ≠ 0) (hB : B.coeff ≠ 0) (hC : C.coeff ≠ 0)
    (H P M : Type) [Fintype H] [Fintype P] [Fintype M] [Nonempty H] [Nonempty P] [Nonempty M]
    (a b z : J) (u d c : ℝ) (hc : 0 ≤ c)
    (hd : rawWireDistance φ c a b = d) (hza : rawWireDistance φ c z a = u * d)
    (hzb : rawWireDistance φ c z b = (1 - u) * d)
    (h : ofRaw C * ofRaw (Relocation.wire K H a b) ≤
      (ofRaw B * ofRaw (Relocation.wire K P z b)) * ofRaw (Relocation.wire K H z a) +
      (ofRaw A * ofRaw (Relocation.wire K M z a)) * ofRaw (Relocation.wire K H z b)) :
    rawLogPrice φ c C ≤ c +
      max (rawLogPrice φ c B + ((1 - u) * d) * (logb 2 (Fintype.card P) - logb 2 (Fintype.card H)))
        (rawLogPrice φ c A + (u * d) * (logb 2 (Fintype.card M) - logb 2 (Fintype.card H))) := by
  have mul_ne (X Y : Raw.{0} J K) (hx : X.coeff ≠ 0) (hy : Y.coeff ≠ 0) : (X.mul Y).coeff ≠ 0 := by
    intro hzero
    have H := (ofRaw_eq_zero_iff (X.mul Y)).mpr hzero
    rw [ofRaw_mul] at H
    exact (mul_ne_zero ((ofRaw_eq_zero_iff X).not.mpr hx) ((ofRaw_eq_zero_iff Y).not.mpr hy)) H
  have hw (D : Type) [Fintype D] [Nonempty D] (p q : J) :
      rawLogPrice φ c (Relocation.wire K D p q) = rawWireDistance φ c p q * logb 2 (Fintype.card D) :=
    rawLogPrice_group_diagonal φ ![p,q] c
  have addwire (X : Raw.{0} J K) (hx : X.coeff ≠ 0) (D : Type) [Fintype D] [Nonempty D] (p q : J) :
      rawLogPrice φ c (X.mul (Relocation.wire K D p q)) =
        rawLogPrice φ c X + rawWireDistance φ c p q * logb 2 (Fintype.card D) := by
    rw [rawLogPrice_mul φ c _ _ hx (wire_coeff_nonzero D p q), hw]
  have hs := logprice_le_of_sum φ (C.mul (Relocation.wire K H a b))
    ((B.mul (Relocation.wire K P z b)).mul (Relocation.wire K H z a))
    ((A.mul (Relocation.wire K M z a)).mul (Relocation.wire K H z b)) c hc
    (mul_ne _ _ hC (wire_coeff_nonzero H a b)) h
  rw [addwire C hC, addwire _ (mul_ne _ _ hB (wire_coeff_nonzero P z b)),
    addwire _ (mul_ne _ _ hA (wire_coeff_nonzero M z a)), addwire B hB, addwire A hA,
    hd, hza, hzb] at hs
  rw [← sub_le_iff_le_add']
  apply le_trans (b := max _ _ - d * logb 2 (Fintype.card H))
  · linarith only [hs]
  rw [sub_eq_add_neg, ← max_add_add_right]
  apply max_le_max <;> apply le_of_eq <;> ring

namespace Relocation

open Exterior

/-- The two exterior-algebra factorizations give the finite price inequality
for every valid level `b + 1`, allowing coincident sites and zero summands. -/
theorem marked_finite_price_bound {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
    {Q b : ℕ} (hb : b + 2 ≤ Q) (T : (∀ i, A i) → Fin Q → K)
    (hT : (marked A (Fin Q) T).coeff ≠ 0) (σ : I → J) (a z e : J)
    (u d c : ℝ) (hc : 0 ≤ c) (hd : rawWireDistance φ c a e = d)
    (hza : rawWireDistance φ c z a = u * d) (hze : rawWireDistance φ c z e = (1 - u) * d) :
    rawLogPrice φ c ((marked A (Fin Q) T).group (placeMark σ z)) ≤ c +
      max (rawLogPrice φ c ((marked A (Fin Q) T).group (placeMark σ e)) +
            ((1 - u) * d) * (logb 2 (Q.choose (b+2)) - logb 2 (Q.choose (b+1))))
          (rawLogPrice φ c ((marked A (Fin Q) T).group (placeMark σ a)) +
            (u * d) * (logb 2 (Q.choose b) - logb 2 (Q.choose (b+1)))) := by
  have nz (k : ℕ) (hk : k ≤ Q) : Nonempty (Level Q k) :=
    Fintype.card_pos_iff.mp (by rw [card_level]; exact Nat.choose_pos hk)
  have := nz b (by omega)
  have := nz (b+1) (by omega)
  have := nz (b+2) hb
  have hsplit := grouped_split_le (b := b) T σ z a e
  have hprod := grouped_split_eq_mul T (Level Q (b+1)) σ z a e
  have hclass := hprod.symm.le.trans <| hsplit.trans (add_mono
    (ofRaw_le_iff.mpr (plus_restricts T (create K) (contract K) σ z a e))
    (ofRaw_le_iff.mpr (minus_restricts T (contract K) (create K) σ z a e)))
  have nth (p : J) := ((marked A (Fin Q) T).group_ne_zero_iff (placeMark σ p)).mpr hT
  simpa only [card_level] using relocation_finite_price_bound φ _ _ _ (nth a) (nth e) (nth z)
    (Level Q (b+1)) (Level Q (b+2)) (Level Q b) a e z u d c hc hd hza hze hclass

end Relocation
end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ManyRelocationDepth
section
/-! # Cycling the marked indices in a relocation tree

In each round of the many-index relocation argument all marked coordinates are
split once. The ideal table and its threshold at a node depend on its finite
branch history. Thus the finitely many wire-ratio estimates needed for a fixed
schedule can be made simultaneous before selecting an actual branch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter

namespace ManyRelocation

/-- A fixed order of marks, repeated once per round. -/
def rounds (r : ℕ) : ℕ → List (Fin r)
  | 0 => []
  | n + 1 => List.finRange r ++ rounds r n

@[simp] theorem count_rounds {r : ℕ} (j : Fin r) (n : ℕ) : (rounds r n).count j = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rounds, ih, Nat.add_comm]

@[simp] theorem length_rounds (r n : ℕ) : (rounds r n).length = r * n := by
  induction n with
  | zero => simp [rounds]
  | succ n ih => simp [rounds, ih, Nat.mul_succ, Nat.add_comm]

variable {ι T : Type*} (child : T → ι → Bool → T)

/-- The leaf tables reached after splitting a specified list of coordinates. -/
def Reaches : List ι → T → T → Prop
  | [], N, M => N = M
  | i :: rest, N, M => ∃ b, Reaches rest (child N i b) M

/-- A side condition holds at every internal node of the prescribed finite tree. -/
def AtEveryNode (ok : T → ι → Prop) : List ι → T → Prop
  | [], _ => True
  | i :: rest, N => ok N i ∧ ∀ b, AtEveryNode ok rest (child N i b)

/-- All internal nodes can use the same sufficiently large tensor power, even
when their individual dimension thresholds depend on the history of splits. -/
theorem eventually_atEveryNode {I : Type*} {l : Filter I} (ok : I → T → ι → Prop)
    (inv : T → Prop) (pres : ∀ N i b, inv N → inv (child N i b))
    (h : ∀ N i, inv N → ∀ᶠ n in l, ok n N i) (sites : List ι) (N : T) (hN : inv N) :
    ∀ᶠ n in l, AtEveryNode child (ok n) sites N := by
  induction sites generalizing N with
  | nil => exact .of_forall fun _ => trivial
  | cons i rest ih =>
    filter_upwards [h N i hN, ih (child N i false) (pres N i false hN),
        ih (child N i true) (pres N i true hN)] with n hroot hleft hright
    exact ⟨hroot, fun b => by cases b <;> assumption⟩

/-- Each split halves the range on its own coordinate and never increases the
range along other coordinates. -/
theorem width_at_leaf [DecidableEq ι] (width : T → ι → ℝ)
    (hsplit : ∀ N i b, width (child N i b) i ≤ width N i / 2)
    (hother : ∀ N i j b, j ≠ i → width (child N i b) j ≤ width N j)
    {sites : List ι} {N M : T} (h : Reaches child sites N M) (j : ι) :
    width M j ≤ width N j / 2 ^ sites.count j := by
  induction sites generalizing N with
  | nil => cases h; simp
  | cons i rest ih =>
    obtain ⟨b, h⟩ := h
    refine (ih h).trans ?_
    by_cases hij : j = i
    · subst j
      simp only [List.count_cons_self, pow_succ]
      rw [mul_comm ((2 : ℝ) ^ _), ← div_div]
      exact div_le_div_of_nonneg_right (hsplit N i b) (by positivity)
    · simp only [List.count_cons_of_ne (Ne.symm hij)]
      exact div_le_div_of_nonneg_right (hother N i j b hij) (by positivity)

theorem le_of_reaches [Preorder T] (parent : ∀ N i b, child N i b ≤ N)
    {sites : List ι} {N M : T} (h : Reaches child sites N M) : M ≤ N := by
  induction sites generalizing N with
  | nil => cases h; rfl
  | cons i rest ih =>
    obtain ⟨b, hb⟩ := h
    exact (ih hb).trans (parent N i b)

/-- Select a surviving actual tensor at every split. The error in the lower
bound on the interior value and the upper bound on endpoint values both grow
by at most one step tolerance per level. -/
theorem selectedLeaf {X : Type*} (inside : X → ℝ) (bounded : X → T → ℝ → Prop)
    (ok : T → ι → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (step : ∀ x N i σ, ok N i → 0 ≤ σ → bounded x N σ →
      ∃ y b, inside x ≤ inside y + ε ∧ bounded y (child N i b) (σ + ε))
    (sites : List ι) (N : T) (x : X) {σ : ℝ} (hσ : 0 ≤ σ) (hx : bounded x N σ)
    (hcheck : AtEveryNode child ok sites N) :
    ∃ y M, Reaches child sites N M ∧ inside x ≤ inside y + sites.length * ε ∧
      bounded y M (σ + sites.length * ε) := by
  induction sites generalizing N x σ with
  | nil => exact ⟨x, N, rfl, by simp, by simpa using hx⟩
  | cons i rest ih =>
    obtain ⟨y, b, hxy, hy⟩ := step x N i σ hcheck.1 hσ hx
    obtain ⟨z, M, hpath, hyz, hz⟩ := ih (child N i b) y (add_nonneg hσ hε) hy (hcheck.2 b)
    refine ⟨z, M, ⟨b, hpath⟩, ?_, ?_⟩
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    · convert hz using 1
      simp [add_mul]
      ring

end ManyRelocation

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CubeTable.ManyRelocationPricing
section
/-! # From finite exterior splits to a coupled relocation inequality

The number of rounds is fixed before taking large tensor powers. At each
coordinate its original transport bound controls every midpoint in the finite
tree. A selected path accumulates at most one slack per level, independently
for the interior and endpoint estimates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology
namespace CubeTable

variable {r : ℕ}

/-- Gap ranges contained in the prescribed wire-price bounds for every mark. -/
def AdmissibleGaps (g : Fin r → ℝ) (N : CubeTable r) : Prop :=
  ∀ i, -g i ≤ lower N i ∧ upper N i ≤ g i

theorem admissibleGaps_of_transport {g : Fin r → ℝ} {N : CubeTable r}
    (h : ∀ i x, |gap N i x| ≤ g i) : AdmissibleGaps g N :=
  fun i => ⟨lower_ge_of_forall _ _ (fun x => (abs_le.mp (h i x)).1),
    upper_le_of_forall _ _ (fun x => (abs_le.mp (h i x)).2)⟩

theorem AdmissibleGaps.child {g : Fin r → ℝ} {N : CubeTable r} (h : AdmissibleGaps g N)
    (i : Fin r) (b : Bool) : AdmissibleGaps g (child N i b) :=
  fun j => ⟨(h j).1.trans (lower_le_child N i j b), (upper_child_le N i j b).trans (h j).2⟩

theorem AdmissibleGaps.abs_midpoint_le {g : Fin r → ℝ} {N : CubeTable r}
    (h : AdmissibleGaps g N) (i : Fin r) : |midpoint N i| ≤ g i :=
  abs_le.mpr ⟨(h i).1.trans (midpoint_mem N i).1, (midpoint_mem N i).2.trans (h i).2⟩

/-- One-sided endpoint comparison of an actual node and its ideal table. -/
def EndpointBound (actual table : CubeTable r) (slack : ℝ) : Prop :=
  ∀ x, actual x ≤ table x + slack

/-- One geometric split selects a child whose interior price pays at most the
split error, including the cost of summing, and whose endpoint bounds pay at
most that error on top of their existing slack. -/
def SelectedSplit {X : Type*} (endpoint : X → CubeTable r) (inside : X → ℝ)
    (ε : ℝ) (N : CubeTable r) (i : Fin r) : Prop :=
  ∀ x σ, 0 ≤ σ → EndpointBound (endpoint x) N σ →
    ∃ y b, inside x ≤ inside y + ε ∧ EndpointBound (endpoint y) (child N i b) (σ + ε)

/-- Eliminate fixed-depth and power-normalization errors. The leaf functional
may be any endpoint estimate whose excess over `B` is bounded by the maximal
coordinate variation times `K`. In the coupling application `K = 2r`. -/
theorem root_le_of_selected_splits {X : ℕ → Type*} (endpoint : ∀ n, X n → CubeTable r)
    (inside : ∀ n, X n → ℝ) (root : ∀ n, X n) (M : CubeTable r) (g : Fin r → ℝ)
    {d B K : ℝ} (hM : AdmissibleGaps g M)
    (hroot : ∀ᶠ n : ℕ in atTop, d ≤ inside n (root n) ∧ endpoint n (root n) ≤ M)
    (step : ∀ ε > 0, ∀ N i, |midpoint N i| ≤ g i →
      ∀ᶠ n : ℕ in atTop, SelectedSplit (endpoint n) (inside n) ε N i)
    (leaf : ∀ᶠ n : ℕ in atTop, ∀ (y : X n) (N : CubeTable r) (σ ω : ℝ),
      N ≤ M → 0 ≤ ω → (∀ i, width N i ≤ ω) → EndpointBound (endpoint n y) N σ →
        inside n y ≤ B + K * ω + σ) : d ≤ B := by
  let W := ∑ i : Fin r, |width M i|
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hw (i : Fin r) : width M i ≤ W :=
    (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (width M j)) (Finset.mem_univ i))
  apply relocation_width_limit (w := K * W)
  intro a
  let sites := ManyRelocation.rounds r a
  have he (ε : ℝ) (hε : 0 < ε) :
      d ≤ (B + K * W / 2 ^ a) + (2 * sites.length) * ε := by
    have hcheck := ManyRelocation.eventually_atEveryNode child
      (fun n => SelectedSplit (endpoint n) (inside n) ε) (AdmissibleGaps g)
      (fun _ i b h => h.child i b) (fun N i h => step ε hε N i (h.abs_midpoint_le i)) sites M hM
    obtain ⟨n, ⟨⟨hd, hR⟩, htree⟩, hleaf⟩ := ((hroot.and hcheck).and leaf).exists
    have hentry : EndpointBound (endpoint n (root n)) M 0 := fun x => by simpa using hR x
    obtain ⟨y, N, path, interior, bound⟩ := ManyRelocation.selectedLeaf child (inside n)
      (fun x => EndpointBound (endpoint n x)) _ hε.le
      (fun x N i σ ok hs hx => ok x σ hs hx) sites M (root n) le_rfl hentry htree
    have hNM := ManyRelocation.le_of_reaches child child_le path
    have hsmall (i : Fin r) : width N i ≤ W / 2 ^ a := by
      have h := ManyRelocation.width_at_leaf child width width_child
        (fun N j k b _ => width_child_le N j k b) path i
      simp only [sites, ManyRelocation.count_rounds] at h
      exact h.trans (div_le_div_of_nonneg_right (hw i) (by positivity))
    have hprice := hleaf y N _ (W / 2 ^ a) hNM (by positivity) hsmall bound
    simp only [zero_add] at interior bound hprice
    rw [← mul_div_assoc] at hprice
    linarith
  have hzero : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := (hzero.const_mul (2 * (sites.length : ℝ))).const_add (B + K * W / 2 ^ a)
  apply ge_of_tendsto' (by simpa using hlim)
  exact fun k => he _ (by positivity)

theorem IsCoupling.cost_le_of_endpointBound {π N M : CubeTable r} {t : Fin r → ℝ} {σ : ℝ}
    (hπ : IsCoupling π t) (h : EndpointBound N M σ) : cost π N ≤ cost π M + σ := by
  calc
    _ ≤ ∑ x, π x * (M x + σ) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hπ.nonneg x)
    _ = _ := by simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ.total, cost]

/-- Independent relocation at each actual node, together with the exterior split
at every admissible midpoint, gives the root bound for every coupling of the
prescribed marginals. -/
theorem manySiteCoupledRelocation {X : ℕ → Type*} (endpoint : ∀ n, X n → CubeTable r)
    (inside : ∀ n, X n → ℝ) (root : ∀ n, X n) (M : CubeTable r) (g : Fin r → ℝ)
    {d : ℝ} (hM : AdmissibleGaps g M) {t : Fin r → ℝ} (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hroot : ∀ᶠ n : ℕ in atTop, d ≤ inside n (root n) ∧ endpoint n (root n) ≤ M)
    (step : ∀ ε > 0, ∀ N i, |midpoint N i| ≤ g i →
      ∀ᶠ n : ℕ in atTop, SelectedSplit (endpoint n) (inside n) ε N i)
    (hind : ∀ᶠ n : ℕ in atTop, ∀ y, inside n y ≤ cost (independent t) (endpoint n y))
    (π : CubeTable r) (hπ : IsCoupling π t) : d ≤ cost π M := by
  apply root_le_of_selected_splits endpoint inside root M g (K := 2 * r) hM hroot step
  filter_upwards [hind] with n hn
  intro y N σ ω hN hω hw hB
  have hprod := independent_isCoupling ht
  linarith [hn y, hprod.cost_le_of_endpointBound hB,
    cost_le_cost_of_width hprod hπ N hω hw, cost_mono hπ hN]

/-- All coordinates use the same Bernoulli outcome, including the case of no marks. -/
noncomputable def synchronized (r : ℕ) (t : ℝ) : CubeTable r := fun x =>
  (if (fun _ => false) = x then 1-t else 0) + (if (fun _ => true) = x then t else 0)

theorem synchronized_isCoupling {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    IsCoupling (synchronized r t) (fun _ => t) := by
  constructor
  · intro x
    unfold synchronized
    split_ifs <;> linarith [ht.1, ht.2]
  · simp [synchronized, Finset.sum_add_distrib]
  · intro i
    have hm (x : Fin r → Bool) : (if x i then synchronized r t x else 0) =
        if (fun _ => true) = x then t else 0 := by
      by_cases h0 : (fun _ => false) = x
      · subst x
        have hne : (fun _ : Fin r => true) ≠ (fun _ => false) :=
          fun h => Bool.noConfusion (congrFun h i)
        simp [hne]
      by_cases h1 : (fun _ => true) = x
      · subst x
        simp [synchronized, h0]
      simp [synchronized, h0, h1]
    simp [hm]

theorem cost_synchronized (t : ℝ) (M : CubeTable r) :
    cost (synchronized r t) M = (1-t) * M (fun _ => false) + t * M (fun _ => true) := by
  simp [cost, synchronized, add_mul, Finset.sum_add_distrib, ite_mul]

/-- The corresponding bound along synchronized geodesics. -/
theorem synchronized_of_forall_couplings {d t : ℝ} {M : CubeTable r}
    (ht : t ∈ Set.Icc 0 1)
    (h : ∀ π : CubeTable r, IsCoupling π (fun _ => t) → d ≤ cost π M) :
    d ≤ (1-t) * M (fun _ => false) + t * M (fun _ => true) := by
  simpa only [cost_synchronized] using h _ (synchronized_isCoupling ht)

end CubeTable

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.EndpointTable.Recursion
section
/-! # Passing from exterior splits of finite wires to a coupled distance bound

At wire dimension `2^n` the root exponents have size `n`. The cost of
choosing a summand and the error in the two adjacent exterior dimensions
are bounded independently of `n`. Their total cost at a fixed depth thus
vanishes after division by `n`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace EndpointTable

open Filter
open scoped Topology

/-- Four endpoint distances of the two intervals. -/
def distances {X : Type*} [PseudoMetricSpace X] (A B : Fin 2 → X) : EndpointTable :=
  fun i j ↦ dist (A i) (B j)

theorem gapBound_distances {X : Type*} [PseudoMetricSpace X] (A B : Fin 2 → X) :
    GapBound (dist (A 0) (A 1)) (distances A B) := by
  intro j
  change |dist (A 0) (B j) - dist (A 1) (B j)| ≤ dist (A 0) (A 1)
  exact abs_dist_sub_le _ _ _

/-- The same gap bound applies directly to a spectral wire pseudodistance
before passing to its metric quotient. -/
theorem gapBound_of_triangle {X : Type*} (d : X → X → ℝ)
    (symm : ∀ x y, d x y = d y x) (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (A B : Fin 2 → X) : GapBound (d (A 0) (A 1)) (fun i j ↦ d (A i) (B j)) := by
  intro j
  change |d (A 0) (B j) - d (A 1) (B j)| ≤ d (A 0) (A 1)
  exact abs_le.mpr ⟨by linarith [triangle (A 1) (A 0) (B j), symm (A 0) (A 1)],
    by linarith [triangle (A 0) (A 1) (B j)]⟩

private theorem gap_smul (k : ℝ) (M : EndpointTable) (j : Fin 2) :
    gap (k • M) j = k * gap M j := by simp [gap, mul_sub]

private theorem width_smul {k : ℝ} (hk : 0 ≤ k) (M : EndpointTable) :
    width (k • M) = k * width M := by simp [width, gap_smul, ← mul_sub, abs_mul, abs_of_nonneg hk]

private theorem cost_smul (w M : EndpointTable) (k : ℝ) : cost w (k • M) = k * cost w M := by
  simp only [cost, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr! 2 with i _ j
  ring

private theorem gapBound_smul {t k : ℝ} {M : EndpointTable} (h : GapBound t M) (hk : 0 ≤ k) :
    GapBound (k*t) (k • M) := by
  intro j
  rw [gap_smul, abs_mul, abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left (h j) hk

/-- The concrete finite split estimates for the two possible orderings of
the exterior operators. All exponents include the ancestor wire normalization. -/
def HasSplit {X : Type*} (endpoint : X → EndpointTable) (interior : X → ℝ) (t e : ℝ) : Prop :=
  ∀ x c, |c| ≤ t → ∃ y, interior x ≤ interior y + e ∧ endpoint y ≤ endpoint x ∧
    ((∀ j, endpoint y 0 j ≤ endpoint x 1 j + c + e) ∨
     (∀ j, endpoint y 1 j ≤ endpoint x 0 j - c + e))

/-- Finite-dimensional estimate obtained by following a largest-price
child at each step and keeping the exact ideal exponent table. -/
theorem HasSplit.finite_coupling_bound {X : Type*} {endpoint : X → EndpointTable} {interior : X → ℝ}
    {t e u v : ℝ} (split : HasSplit endpoint interior t e) (he : 0 ≤ e)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) {π : EndpointTable} (hπ : IsCoupling π u v)
    (hind : ∀ x, interior x ≤ cost (independent u v) (endpoint x))
    (root : X) (M : EndpointTable) (hM : GapBound t M) (hroot : endpoint root ≤ M) (a : ℕ) :
    interior root ≤ cost π M + width M / 2^a + 2*a*e := by
  apply selectedPath_coupling_bound endpoint interior he hu hv π hπ hind _ root M hM hroot a
  intro x N σ hN _ hactual
  obtain ⟨y, hy, hweak, hstrong⟩ := split x N.midpoint hN.midpoint_le
  have hs (i j) : endpoint y i j ≤ endpoint x i j + e :=
    (hweak i j).trans (le_add_of_nonneg_right he)
  rcases hstrong with hp | hm
  · exact ⟨y, N.plus, Or.inl rfl, hy, boundedBy_plus hactual hs hp⟩
  · exact ⟨y, N.minus, Or.inr rfl, hy, boundedBy_minus hactual hs hm⟩

/-- Exact coupling from finite exterior splittings with dimension-independent
error. The index `n` is the base-two logarithm of wire dimension. -/
theorem coupling_of_exterior_splits {X : ℕ → Type*} (endpoint : ∀ n, X n → EndpointTable)
    (interior : ∀ n, X n → ℝ) {t e u v d : ℝ} (he : 0 ≤ e)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) {π : EndpointTable} (hπ : IsCoupling π u v)
    (M : EndpointTable) (hM : GapBound t M)
    (split : ∀ n : ℕ, 1 ≤ n → HasSplit (endpoint n) (interior n) (n*t) e)
    (hind : ∀ n : ℕ, 1 ≤ n → ∀ x, interior n x ≤ cost (independent u v) (endpoint n x))
    (hroot : ∀ n : ℕ, 1 ≤ n → ∃ x, n*d ≤ interior n x ∧ endpoint n x ≤ (n : ℝ) • M) :
    d ≤ cost π M := by
  apply relocation_width_limit (w := width M)
  intro a
  have herr : Tendsto (fun n : ℕ ↦ 2*(a:ℝ)*e/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply ge_of_tendsto (by simpa using herr.const_add (cost π M + width M / 2^a))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨x, hx, htab⟩ := hroot n hn
  have h := hx.trans ((split n hn).finite_coupling_bound he hu hv hπ (hind n hn) x _
    (gapBound_smul hM hn'.le) htab a)
  rw [cost_smul, width_smul hn'.le] at h
  have h' : (n:ℝ) * (d - (cost π M + width M / 2^a)) ≤ 2*a*e := by
    rw [mul_sub, mul_add, ← mul_div_assoc]
    linarith only [h]
  have h'' : d - (cost π M + width M / 2^a) ≤ 2*(a:ℝ)*e/n :=
    (le_div_iff₀ hn').mpr (by simpa [mul_comm] using h')
  linarith only [h'']

/-- Synchronized endpoint transport is the diagonal choice of coupling. -/
theorem synchronized_of_exterior_splits {X : ℕ → Type*} (endpoint : ∀ n, X n → EndpointTable)
    (interior : ∀ n, X n → ℝ) {t e u d : ℝ} (he : 0 ≤ e)
    (hu : u ∈ Set.Icc 0 1) (M : EndpointTable) (hM : GapBound t M)
    (split : ∀ n : ℕ, 1 ≤ n → HasSplit (endpoint n) (interior n) (n*t) e)
    (hind : ∀ n : ℕ, 1 ≤ n → ∀ x, interior n x ≤ cost (independent u u) (endpoint n x))
    (hroot : ∀ n : ℕ, 1 ≤ n → ∃ x, n*d ≤ interior n x ∧ endpoint n x ≤ (n : ℝ) • M) :
    d ≤ (1-u) * M 0 0 + u * M 1 1 := by
  simpa only [cost_synchronized] using coupling_of_exterior_splits endpoint interior he hu hu
    (synchronized_isCoupling hu) M hM split hind hroot

end EndpointTable

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.Fock
section
/-! # Finite fermion creation and annihilation matrices

The basis vectors are ordered subsets of the modes below a finite cutoff.
Inserting or erasing a mode has the sign of sorting it past the smaller occupied modes.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset
open scoped BigOperators

abbrev FockState (N : ℕ) := ↥((range N).powerset)

def FockState.erase {N : ℕ} (S : FockState N) (r : ℕ) : FockState N :=
  ⟨S.val.erase r, mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp S.property))⟩

def FockState.insert {N : ℕ} (S : FockState N) (r : Fin N) : FockState N :=
  ⟨Insert.insert r.val S.val, mem_powerset.mpr <|
    insert_subset (mem_range.mpr r.isLt) (mem_powerset.mp S.property)⟩

variable (K : Type*) [CommRing K] {N : ℕ}

/-- Exterior multiplication by the basis vector at mode `r`. -/
def creation (r : Fin N) : Matrix (FockState N) (FockState N) K := Matrix.of fun α β ↦
  if r.val ∈ α.val then if α.erase r = β then (wedgeSign r α.val : K) else 0 else 0

/-- Contraction against the basis vector at mode `r`. -/
def annihilation (r : Fin N) : Matrix (FockState N) (FockState N) K := (creation K r).transpose

theorem creation_apply (r : Fin N) (α β : FockState N) :
    creation K r α β =
      if r.val ∈ α.val then if α.erase r = β then (wedgeSign r α.val : K) else 0 else 0 := rfl

theorem annihilation_apply (r : Fin N) (α β : FockState N) :
    annihilation K r α β =
      if r.val ∈ α.val then 0 else if α.insert r = β then (wedgeSign r α.val : K) else 0 := by
  change creation K r β α = _
  rw [creation_apply]
  by_cases hβ : r.val ∈ β.val
  · by_cases h : β.erase r = α
    · subst α
      have he : (β.erase r).insert r = β := Subtype.ext (insert_erase hβ)
      simp [hβ, he, show (β.erase r).val = β.val.erase r.val from rfl, wedgeSign_erase _ hβ]
    · by_cases ha : r.val ∈ α.val
      · simp [hβ, h, ha]
      · have hi : α.insert r ≠ β := by
          intro he
          apply h
          apply Subtype.ext
          have he' := congrArg Subtype.val he
          change insert r.val α.val = β.val at he'
          change β.val.erase r.val = α.val
          rw [← he', erase_insert ha]
        simp [hβ, h, ha, hi]
  · have hi : α.insert r ≠ β := by
      intro he
      apply hβ
      rw [← he]
      exact mem_insert_self _ _
    simp [hβ, hi]

theorem creation_mul_apply (r : Fin N) (B : Matrix (FockState N) (FockState N) K)
    (α β : FockState N) :
    (creation K r * B) α β =
      if r.val ∈ α.val then (wedgeSign r α.val : K) * B (α.erase r) β else 0 := by
  classical
  by_cases h : r.val ∈ α.val <;> simp [Matrix.mul_apply, creation_apply, h, ite_mul]

theorem mul_annihilation_apply (r : Fin N) (B : Matrix (FockState N) (FockState N) K)
    (α β : FockState N) :
    (B * annihilation K r) α β =
      if r.val ∈ β.val then B α (β.erase r) * (wedgeSign r β.val : K) else 0 := by
  classical
  by_cases h : r.val ∈ β.val <;>
    simp [Matrix.mul_apply, annihilation, creation_apply, h, mul_ite]

theorem annihilation_mul_apply (r : Fin N) (B : Matrix (FockState N) (FockState N) K)
    (α β : FockState N) :
    (annihilation K r * B) α β =
      if r.val ∈ α.val then 0 else (wedgeSign r α.val : K) * B (α.insert r) β := by
  classical
  by_cases h : r.val ∈ α.val <;> simp [Matrix.mul_apply, annihilation_apply, h, ite_mul]

/-- Two creations anticommute, including the repeated-mode case. -/
theorem creation_mul_creation (i j : Fin N) :
    creation K i * creation K j + creation K j * creation K i = 0 := by
  ext α β
  change (creation K i * creation K j) α β + (creation K j * creation K i) α β = 0
  simp only [creation_mul_apply, creation_apply]
  have herase (r s : ℕ) : (α.erase r).erase s = (α.erase s).erase r :=
    Subtype.ext erase_right_comm
  have hval (r : ℕ) : (α.erase r).val = α.val.erase r := rfl
  by_cases hij : i.val = j.val
  · have h : i = j := Fin.ext hij
    subst j
    simp [hval]
  · have hji := Ne.symm hij
    by_cases hi : i.val ∈ α.val <;> by_cases hj : j.val ∈ α.val <;>
      simp [hi, hj, hval, hij, hji, herase i j]
    split
    · rw [wedgeSign_erase _ hi, wedgeSign_erase _ hj]
      rcases lt_or_gt_of_ne hij with h | h <;> simp [h, not_lt.mpr h.le] <;> ring
    · simp

/-- Two annihilations anticommute. -/
theorem annihilation_mul_annihilation (i j : Fin N) :
    annihilation K i * annihilation K j + annihilation K j * annihilation K i = 0 := by
  simpa only [annihilation, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_zero]
    using congrArg Matrix.transpose (creation_mul_creation K j i)


/-- Creating a mode and contracting a mode have anticommutator equal to the
identity for coincident modes and zero for distinct modes. -/
theorem annihilation_mul_creation (r s : Fin N) :
    annihilation K r * creation K s + creation K s * annihilation K r =
      if r = s then 1 else 0 := by
  classical
  ext α β
  rw [Matrix.add_apply, annihilation_mul_apply, creation_mul_apply]
  by_cases hrs : r = s
  · subst s
    rw [ite_eq_left (rfl : r = r), Matrix.one_apply]
    have hsq : (wedgeSign r α.val : K) * (wedgeSign r α.val : K) = 1 := by
      rw [← Int.cast_mul, wedgeSign_mul_self, Int.cast_one]
    by_cases h : r.val ∈ α.val
    · have he : (α.erase r).insert r = α := Subtype.ext (insert_erase h)
      simp [h, annihilation_apply, show (α.erase r).val = α.val.erase r.val from rfl,
        he, wedgeSign_erase _ h, mul_ite, hsq]
    · have he : (α.insert r).erase r = α := Subtype.ext (erase_insert h)
      simp [h, creation_apply, show (α.insert r).val = insert r.val α.val from rfl,
        he, wedgeSign_insert _ h, mul_ite, hsq]
  · have hn : r.val ≠ s.val := fun h ↦ hrs (Fin.ext h)
    have hins : (α.insert r).val = insert r.val α.val := rfl
    have hera : (α.erase s).val = α.val.erase s.val := rfl
    have hcomm : (α.insert r).erase s = (α.erase s).insert r := Subtype.ext (erase_insert_of_ne hn)
    rw [ite_eq_right hrs, Matrix.zero_apply]
    by_cases hr : r.val ∈ α.val <;> by_cases hs : s.val ∈ α.val <;>
      simp [hr, hs, creation_apply, annihilation_apply, hins, hera, hn, hn.symm, hcomm]
    by_cases hb : (α.erase s).insert r = β
    · rw [ite_eq_left hb, ite_eq_left hb, wedgeSign_insert _ hr, wedgeSign_erase _ hs]
      rcases lt_or_gt_of_ne hn with h | h
      · simp [h, not_lt_of_gt h, mul_comm]
      · simp [h, not_lt_of_gt h, mul_comm]
    · simp [hb]

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickHomogeneous
section
/-! # The degree of a monochromatic normal product -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open LaurentPolynomial

private theorem weight_erase_cast {α : State} {r : ℕ} (hr : r ∈ α) :
    (weight (α.erase r) : ℤ) + (2 * r + 1) = weight α := by
  exact_mod_cast (Finset.sum_erase_add α (fun i : ℕ ↦ 2*i+1) hr)

private theorem modeDegree_create (l : List ℕ) (j : ℕ) (α β : State) {r : ℕ} (hr : r ∈ α) :
    modeDegree l (α.erase r) β = modeDegree (j :: l) α β - r + j := by
  unfold modeDegree
  rw [show listWeight (j :: l) = 2*j+1 + listWeight l from rfl]
  push_cast
  have hw := weight_erase_cast hr
  omega

private theorem modeDegree_annihilate (l : List ℕ) (j : ℕ) (α β : State) {r : ℕ} (hr : r ∈ β) :
    modeDegree l α (β.erase r) = modeDegree (j :: l) α β + r + 1 + j := by
  unfold modeDegree
  rw [show listWeight (j :: l) = 2*j+1 + listWeight l from rfl]
  push_cast
  have hw := weight_erase_cast hr
  omega

private theorem combine_modes (x s y d e : ℤ) :
    (C x * T d : LaurentPolynomial ℤ) * C s * (C y * T e) = C (x*s*y) * T (d+e) := by
  rw [T_add, map_mul, map_mul]
  ring

/-- A word evaluated in one variable has a single possible monomial. Its coefficient is
the integral field mode, even when the degree parity forces that coefficient to vanish. -/
theorem mixedNormal_one_variable (side : Bool) (l : List ℕ) (α β : State) :
    mixedNormal (l.map (Prod.mk side)) α β =
      C (listMode l (modeDegree l α β) α β) * T (fieldExponent side (modeDegree l α β)) := by
  induction l generalizing α β with
  | nil =>
    by_cases he : α = β
    · subst β
      simp [modeDegree, listWeight, fieldExponent, mixedNormal, listMode]
    · simp [mixedNormal, listMode, he]
  | cons j l ih =>
    rw [List.map_cons, mixedNormal, listMode, map_add, add_mul]
    simp only [List.length_map, map_mul, map_pow, map_neg, map_one, map_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ih, creationCoeff, combine_modes, modeDegree_create l j α β hr]
      rw [← map_mul, ← map_mul]
      congr 2
      cases side <;> simp [fieldExponent]
    · rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ih, annihilationCoeff, combine_modes, modeDegree_annihilate l j α β hr]
      rw [← map_mul, ← map_mul]
      congr 2
      cases side <;> simp [fieldExponent]

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickContraction
section
/-! # Scalar contractions between finite fermionic fields -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

/-- The scalar obtained when the annihilation part of one field crosses the
creation part of the other, with the modes truncated at `N`. -/
noncomputable def contractionPolynomial (N : ℕ) (f g : FieldLabel) : LaurentPolynomial ℤ :=
  ∑ r : Fin N, annihilationCoeff f r.val * creationCoeff g r.val

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.CompanionPstarGrid
section
/-! # Subcubic independent-set projections onto the companion's signed polynomial -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace IndependentSetGraph
open Filter
open scoped Classical
universe u

/-- The integral Hamiltonian reduction and the signed independent-set gadgets
project to the same paired polynomial over every field, including characteristic two. -/
theorem companionPstar_gridProjections (F : Type u) [Field F] :
    ∃ A b : ℕ, 0 < A ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ N : ℕ, A*n^b ≤ N → Nonempty (GridProjection F (Fin n × Bool)
        (MvPolynomial.map (Int.castRingHom F) (OAI.Computability.BorderVNP.Pstar n)) N) := by
  obtain ⟨j,_,poly,_,order,projected,_⟩ := OAI.Computability.BorderVNP.uniform_matrix_projections_with_order.{u}
  have bound := ((poly.pow 3).add poly).add
    ((OAI.Computability.VPVNP.PolynomiallyBounded.const 25).mul ((poly.pow 6).add (poly.pow 3)))
  obtain ⟨A,b,start,hbound⟩ := bound
  apply gridProjections_of_hamiltonian _ j (fun n => (order n).1) (A:=A) (b:=b)
  · exact eventually_atTop.mpr ⟨start,hbound⟩
  · intro n
    obtain ⟨p,hp⟩ := projected n F
    refine ⟨p,?_⟩
    rw [hamiltonianCyclePolynomial_eq_spanning F (m:=j n) (by have := (order n).1; omega)]
    exact hp

/-- A degree-component lower bound for the companion's explicit polynomial
at positive stretched exponent supplies the subcubic grids used by the Tree theorem. -/
theorem hardSubcubicGrids_of_companionPstar {F : Type*} [Field F] {ε : ℝ} (hε : 0 < ε)
    (hard : ∀ᶠ n : ℕ in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^ε))
      (MvPolynomial.map (Int.castRingHom F) (OAI.Computability.BorderVNP.Pstar n))) :
    ∃ δ : ℝ, 0 < δ ∧ HardSubcubicGrids F δ := by
  obtain ⟨A,b,hA,hb,projected⟩ := companionPstar_gridProjections F
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have pos : 0 < ε / b := div_pos hε hb'
  refine ⟨(ε/b)/2,by positivity,?_⟩
  exact hardSubcubicGrids_of_polynomial_projections _ hA hb projected hε (by positivity) (by linarith) hard

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

