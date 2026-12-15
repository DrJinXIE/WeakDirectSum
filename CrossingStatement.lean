module

public import Mathlib

@[expose] public section

/-
Jin Xie (@DrJinXIE), 2026. Developed with OpenAI Codex (GPT-6).
Original contributions under the Apache License 2.0.
-/

namespace Geo

/-- A rectangular crossing with at most r products on each of the two cuts. -/
def Crossing (t w r : ℕ) : Prop :=
  ∃ (E F : Fin r → Fin t → Fin w → ℂ) (P Q : Fin w → Fin r → Fin t → ℂ),
    ∀ (i : Fin w) (a b : Fin t) (c : Fin w),
    (if i = c ∧ a = b then (1:ℂ) else 0) =
      (∑ l, P i l a * E l b c) + ∑ l, Q i l b * F l a c

def CrossingBound : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ r : ℕ, 0 < r → Crossing (k^80) (k^39) r → k^84 < r

end Geo
