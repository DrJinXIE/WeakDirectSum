module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Modified for the MO-444412 build. Imports and compatibility changes are recorded in audit/.
public import OAI.Fused.W0273
public import OAI.SpectralParts.Batch08
public import OAI.SpectralParts.Batch09
public import OAI.SpectralParts.Batch07

@[expose] public section


/-! # Spectral placement on the plane over every field

A profiled shortening gives a paid identity after scalar extension. The companion
border-stretch theorem applies to its integral signed polynomial. The Hamiltonian-cycle
projection transfers this lower bound to the same subcubic grids that tree compression
evaluates. The resulting non-tree witness supplies the spectral plane.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Filter
open scoped BigOperators
universe u

/-- Stretch for the companion's integral signed polynomial, with one exponent for all
coefficient fields of the characteristic. Both bounds use its degree-`n` component. -/
theorem companion_signed_border_stretch (K : Type) [Field K] (p : ℕ) [CharP K p]
    {D : ℕ} (hD : 2 ≤ D) (short : Crossing.HasProfileShortening K D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (F : Type u) [Field F] [CharP F p], ∀ᶠ n : ℕ in atTop,
      let f := MvPolynomial.map (Int.castRingHom F) (OAI.Computability.BorderVNP.Pstar n)
      (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ (OAI.Computability.BorderVNP.borderSize n f : ℝ) ∧
        DegreeBorderSizeAtLeast n ((2 : ℝ) ^ ((n : ℝ) ^ ε)) f := by
  obtain ⟨ε, pos, hard⟩ := OAI.Computability.BorderVNP.ProvedStretch.profile K p
    (CompanionBridge.companionProfile_algebraicClosure hD short)
  refine ⟨ε, pos, ?_⟩
  intro F _ _
  filter_upwards [hard] with n hn
  dsimp only
  refine ⟨?_, degreeBorderSizeAtLeast_intCast_of_companion p n _ _ hn⟩
  rw [OAI.Computability.BorderVNP.borderSize_intCast_eq (K := F) (F := AlgebraicClosure K) p,
    OAI.Computability.BorderVNP.borderSize_eq_groundBorderSize]
  exact hn

/-- Sharp's tree compression is incompatible with the companion's signed-polynomial
lower bound on the projected subcubic grids. -/
theorem nonTreeWireMetric_every_field (F : Type*) [Field F] : HasNonTreeWireMetric F := by
  obtain ⟨K, _, closed, hp⟩ := exists_algebraicallyClosed_reference
    (CharP.char_is_prime_or_zero F (ringChar F))
  let : IsAlgClosed K := closed
  let : CharP K (ringChar F) := hp
  have witness : HasNonTreeWireMetric K := by
    apply hasNonTreeWireMetric_of_profile_grid_stretch
    intro shortening
    obtain ⟨ε, pos, hard⟩ := companion_signed_border_stretch.{0} K (ringChar F) (D := 2) le_rfl shortening
    exact IndependentSetGraph.hardSubcubicGrids_of_companionPstar pos ((hard K).mono fun _ hn => hn.2)
  have heq : ringChar K = ringChar F := ringChar.eq_iff.mpr hp
  exact (hasNonTreeWireMetric_iff_of_ringChar_eq heq).mp witness

/-- A single spectral placement on the Euclidean plane makes every finite tensor price jointly convex. -/
theorem matrix_spectral_plane (F : Type*) [Field F] :
    ∃ P : SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2)),
      ∀ {I : Type} [Fintype I] (T : SiteTensor.Raw.{0} I F), ConvexOn ℝ Set.univ (P.price T) :=
  exists_jointly_convex_spectral_plane (nonTreeWireMetric_every_field F)

end SpectralBooks
end LinearAlgebra
end OAI
