module

public import Mathlib

@[expose] public section

/-!
# A weak form of Strassen’s direct sum conjecture fails for complex three-tensors

Jin Xie (@DrJinXIE), 2026. Developed with OpenAI Codex (GPT-6).
Original contributions under the Apache License 2.0.

Adapted from the formulation by @MBMMurad of Nick Chen's question
https://mathoverflow.net/questions/444412. The original definitions of
ordinary tensor rank and block direct sum are unchanged. We state the
negation explicitly, without importing the conjecture as a theorem.
-/

namespace OMA.S_mo_444412

/-- A complex 3-tensor of format `a × b × c`. -/
abbrev Tensor3 (a b c : ℕ) : Type := Fin a → Fin b → Fin c → ℂ

/-- The tensor rank: the least `r` with `T = ∑_{l < r} u_l ⊗ v_l ⊗ w_l`. -/
noncomputable def rank {a b c : ℕ} (T : Tensor3 a b c) : ℕ :=
  sInf {r | ∃ (u : Fin r → Fin a → ℂ) (v : Fin r → Fin b → ℂ) (w : Fin r → Fin c → ℂ),
    ∀ i j k, T i j k = ∑ l, u l i * v l j * w l k}

/-- The direct sum `T₁ ⊕ T₂`, block diagonal in all three modes. -/
def dsum {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} (T₁ : Tensor3 a₁ b₁ c₁) (T₂ : Tensor3 a₂ b₂ c₂) :
    Tensor3 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := fun i j k =>
  Fin.addCases (motive := fun _ => ℂ)
    (fun i₁ => Fin.addCases (motive := fun _ => ℂ)
      (fun j₁ => Fin.addCases (motive := fun _ => ℂ) (fun k₁ => T₁ i₁ j₁ k₁) (fun _ => 0) k)
      (fun _ => 0) j)
    (fun i₂ => Fin.addCases (motive := fun _ => ℂ) (fun _ => 0)
      (fun j₂ => Fin.addCases (motive := fun _ => ℂ) (fun _ => 0) (fun k₂ => T₂ i₂ j₂ k₂) k) j) i

end OMA.S_mo_444412

open OMA.S_mo_444412 in
/-- No uniform positive improvement over the factor 1/2 holds for the
ordinary rank of the direct sum of two complex three-tensors. -/
theorem OMA.disproof :
    ¬ (∃ ε : ℝ, 0 < ε ∧ ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (T₁ : Tensor3 a₁ b₁ c₁)
    (T₂ : Tensor3 a₂ b₂ c₂), (1 / 2 + ε) * ((rank T₁ : ℝ) + rank T₂) ≤ rank (dsum T₁ T₂)) := by
  sorry
