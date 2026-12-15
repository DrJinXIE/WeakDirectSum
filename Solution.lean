module

public import TensorReduction
public import PlanarBound

@[expose] public section

/-
Jin Xie (@DrJinXIE), 2026. Developed with OpenAI Codex (GPT-6).
Original contributions under the Apache License 2.0.
-/

open OMA.S_mo_444412 in
/-- No uniform positive improvement over the factor 1/2 holds for the
ordinary rank of the direct sum of two complex three-tensors. -/
theorem OMA.disproof :
    ¬ (∃ ε : ℝ, 0 < ε ∧ ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (T₁ : Tensor3 a₁ b₁ c₁)
    (T₂ : Tensor3 a₂ b₂ c₂), (1 / 2 + ε) * ((rank T₁ : ℝ) + rank T₂) ≤ rank (dsum T₁ T₂)) :=
  Geo.negative_of_crossing Geo.proven_crossing
