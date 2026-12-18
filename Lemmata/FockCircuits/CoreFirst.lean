module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Module
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Data.List.InsertIdx
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Logic.Equiv.Nat
public import Mathlib.Order.Sum.Order
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Data.Finset.Sum

@[expose] public section

-- ORIGINAL MODULE Lemmata.FockCircuits.Laplace
section


set_option autoImplicit false

namespace Lemmata.FockCircuits

noncomputable def finiteLaplace (S : Finset ℕ) (q : ℕ → ℝ) (t : ℝ) : ℝ :=
  S.sum fun e => q e * Real.exp (-t * (e : ℝ))

noncomputable def finiteCumulative (S : Finset ℕ) (q : ℕ → ℝ) (H : ℝ) : ℝ :=
  S.sum fun e => if (e : ℝ) ≤ H then q e else 0

private theorem weighted_exp_le_three
    (x q s t u L H : ℝ) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hst : s ≤ t) (htu : t ≤ u) :
    q * Real.exp (-t * x) ≤
      Real.exp ((u - t) * L) * (q * Real.exp (-u * x)) +
      Real.exp (-t * L) * (if x ≤ H then q else 0) +
      Real.exp (-(t - s) * H) * (q * Real.exp (-s * x)) := by
  have hlow : 0 ≤ Real.exp ((u - t) * L) * (q * Real.exp (-u * x)) :=
    mul_nonneg (Real.exp_nonneg _) (mul_nonneg hq (Real.exp_nonneg _))
  have hcut : 0 ≤ (if x ≤ H then q else 0) := by
    by_cases hx : x ≤ H
    · simpa [hx] using hq
    · simp [hx]
  have hmiddle : 0 ≤ Real.exp (-t * L) * (if x ≤ H then q else 0) :=
    mul_nonneg (Real.exp_nonneg _) hcut
  have hhigh : 0 ≤ Real.exp (-(t - s) * H) * (q * Real.exp (-s * x)) :=
    mul_nonneg (Real.exp_nonneg _) (mul_nonneg hq (Real.exp_nonneg _))
  by_cases hxL : x ≤ L
  · have hexp : -t * x ≤ (u - t) * L + -u * x := by
      nlinarith [mul_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr hxL)]
    have hbound :
        q * Real.exp (-t * x) ≤
          Real.exp ((u - t) * L) * (q * Real.exp (-u * x)) := by
      calc
        q * Real.exp (-t * x) ≤ q * Real.exp ((u - t) * L + -u * x) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hq
        _ = Real.exp ((u - t) * L) * (q * Real.exp (-u * x)) := by
          rw [Real.exp_add]
          ring
    linarith
  · by_cases hxH : x ≤ H
    · have hexp : -t * x ≤ -t * L := by
        nlinarith [mul_nonneg ht (sub_nonneg.mpr (le_of_not_ge hxL))]
      have hbound :
          q * Real.exp (-t * x) ≤
            Real.exp (-t * L) * (if x ≤ H then q else 0) := by
        rw [ite_eq_left hxH]
        calc
          q * Real.exp (-t * x) ≤ q * Real.exp (-t * L) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hq
          _ = Real.exp (-t * L) * q := mul_comm _ _
      linarith
    · have hexp : -t * x ≤ -(t - s) * H + -s * x := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hst)
          (sub_nonneg.mpr (le_of_not_ge hxH))]
      have hbound :
          q * Real.exp (-t * x) ≤
            Real.exp (-(t - s) * H) * (q * Real.exp (-s * x)) := by
        calc
          q * Real.exp (-t * x) ≤ q * Real.exp (-(t - s) * H + -s * x) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hq
          _ = Real.exp (-(t - s) * H) * (q * Real.exp (-s * x)) := by
            rw [Real.exp_add]
            ring
      linarith

theorem finiteLaplace_three_evaluations
    (S : Finset ℕ) (q : ℕ → ℝ) (s t u L H : ℝ)
    (hq : ∀ e ∈ S, 0 ≤ q e) (ht : 0 ≤ t)
    (hst : s ≤ t) (htu : t ≤ u) :
    finiteLaplace S q t -
        Real.exp ((u - t) * L) * finiteLaplace S q u -
        Real.exp (-(t - s) * H) * finiteLaplace S q s ≤
      Real.exp (-t * L) * finiteCumulative S q H := by
  have hsum := Finset.sum_le_sum fun (e : ℕ) (he : e ∈ S) =>
    weighted_exp_le_three (e : ℝ) (q e) s t u L H (hq e he) ht hst htu
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  dsimp [finiteLaplace, finiteCumulative]
  linarith

noncomputable def laplaceSeries (q : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' e : ℕ, q e * Real.exp (-t * (e : ℝ))

noncomputable def cumulativeWeight (q : ℕ → ℝ) (H : ℕ) : ℝ :=
  (Finset.range (H + 1)).sum q

theorem laplaceSeries_three_evaluations
    (q : ℕ → ℝ) (H : ℕ) (s t u L : ℝ)
    (hq : ∀ e, 0 ≤ q e) (ht : 0 ≤ t)
    (hst : s ≤ t) (htu : t ≤ u)
    (hsum_s : Summable fun e : ℕ => q e * Real.exp (-s * (e : ℝ)))
    (hsum_t : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ)))
    (hsum_u : Summable fun e : ℕ => q e * Real.exp (-u * (e : ℝ))) :
    laplaceSeries q t -
        Real.exp ((u - t) * L) * laplaceSeries q u -
        Real.exp (-(t - s) * (H : ℝ)) * laplaceSeries q s ≤
      Real.exp (-t * L) * cumulativeWeight q H := by
  let qH : ℕ → ℝ := fun e => if e ≤ H then q e else 0
  have hzero : ∀ e ∉ Finset.range (H + 1), qH e = 0 := by
    intro e he
    have hnot : ¬e ≤ H := fun hle =>
      he (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    simp only [qH, ite_eq_right hnot]
  have hsum_qH : Summable qH := summable_of_ne_finset_zero hzero
  have hqH_sum : (∑' e : ℕ, qH e) = cumulativeWeight q H := by
    rw [tsum_eq_sum (s := Finset.range (H + 1)) hzero]
    unfold cumulativeWeight
    apply Finset.sum_congr rfl
    intro e he
    simp only [qH, ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp he))]
  have hpoint (e : ℕ) :
      q e * Real.exp (-t * (e : ℝ)) ≤
        Real.exp ((u - t) * L) * (q e * Real.exp (-u * (e : ℝ))) +
        Real.exp (-t * L) * qH e +
        Real.exp (-(t - s) * (H : ℝ)) * (q e * Real.exp (-s * (e : ℝ))) := by
    simpa only [qH, Nat.cast_le] using
      weighted_exp_le_three (e : ℝ) (q e) s t u L (H : ℝ) (hq e) ht hst htu
  have hright :
      HasSum
        (fun e : ℕ =>
          Real.exp ((u - t) * L) * (q e * Real.exp (-u * (e : ℝ))) +
          Real.exp (-t * L) * qH e +
          Real.exp (-(t - s) * (H : ℝ)) * (q e * Real.exp (-s * (e : ℝ))))
        (Real.exp ((u - t) * L) * laplaceSeries q u +
          Real.exp (-t * L) * (∑' e : ℕ, qH e) +
          Real.exp (-(t - s) * (H : ℝ)) * laplaceSeries q s) := by
    exact ((hsum_u.hasSum.mul_left _).add (hsum_qH.hasSum.mul_left _)).add
      (hsum_s.hasSum.mul_left _)
  have hbound := hasSum_le hpoint hsum_t.hasSum hright
  rw [hqH_sum] at hbound
  change laplaceSeries q t ≤
    Real.exp ((u - t) * L) * laplaceSeries q u +
      Real.exp (-t * L) * cumulativeWeight q H +
      Real.exp (-(t - s) * (H : ℝ)) * laplaceSeries q s at hbound
  linarith

end Lemmata.FockCircuits
end

-- ORIGINAL MODULE Lemmata.FockCircuits.Exterior
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits

abbrev OneParticle (R : Type*) [Zero R] := ℕ →₀ R

abbrev Fock (R : Type*) [CommRing R] := ExteriorAlgebra R (OneParticle R)

def doubledEnergy (I : Finset ℕ) : ℕ := ∑ i ∈ I, (2 * i + 1)

theorem doubledEnergy_eq (I : Finset ℕ) :
    doubledEnergy I = 2 * (∑ i ∈ I, i) + I.card := by
  simp [doubledEnergy, Finset.sum_add_distrib, Finset.mul_sum]

theorem doubledEnergy_mod_two (I : Finset ℕ) :
    doubledEnergy I % 2 = I.card % 2 := by
  simp [doubledEnergy_eq, Nat.add_mod]

theorem even_doubledEnergy_iff (I : Finset ℕ) :
    Even (doubledEnergy I) ↔ Even I.card := by
  simp only [Nat.even_iff, doubledEnergy_mod_two]

theorem mem_lt_of_doubledEnergy_eq {I : Finset ℕ} {e i : ℕ}
    (hI : doubledEnergy I = 2 * e) (hi : i ∈ I) : i < e := by
  have h := Finset.single_le_sum (f := fun j : ℕ => 2 * j + 1)
    (fun j _ => Nat.zero_le _) hi
  change 2 * i + 1 ≤ doubledEnergy I at h
  omega

namespace Fock

variable (R : Type*) [CommRing R]

noncomputable def basis : Module.Basis (Finset ℕ) R (Fock R) :=
  (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ExteriorAlgebra

noncomputable def generator (i : ℕ) : Fock R :=
  ExteriorAlgebra.ι R (Finsupp.single i 1)

noncomputable def create (i : ℕ) : Fock R →ₗ[R] Fock R :=
  LinearMap.mulLeft R (generator R i)

noncomputable def contract (i : ℕ) : Fock R →ₗ[R] Fock R :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))
    (Finsupp.lapply i)

@[simp] theorem create_apply (i : ℕ) (x : Fock R) :
    create R i x = generator R i * x := rfl

@[simp] theorem contract_one (i : ℕ) : contract R i 1 = 0 :=
  CliffordAlgebra.contractLeft_one _ _

@[simp] theorem generator_sq (i : ℕ) :
    generator R i * generator R i = 0 :=
  ExteriorAlgebra.ι_sq_zero _

theorem generator_anticommute (i j : ℕ) :
    generator R i * generator R j + generator R j * generator R i = 0 :=
  ExteriorAlgebra.ι_add_mul_swap _ _

@[simp] theorem create_create_self (i : ℕ) (x : Fock R) :
    create R i (create R i x) = 0 := by
  simp only [create_apply, ← mul_assoc, generator_sq, zero_mul]

@[simp] theorem contract_contract_self (i : ℕ) (x : Fock R) :
    contract R i (contract R i x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft _ _

theorem create_anticommute (i j : ℕ) (x : Fock R) :
    create R i (create R j x) + create R j (create R i x) = 0 := by
  simp only [create_apply, ← mul_assoc, ← add_mul, generator_anticommute, zero_mul]

theorem contract_anticommute (i j : ℕ) (x : Fock R) :
    contract R i (contract R j x) + contract R j (contract R i x) = 0 := by
  have h := CliffordAlgebra.contractLeft_comm
    (Q := (0 : QuadraticForm R (OneParticle R)))
    (Finsupp.lapply i) (Finsupp.lapply j) x
  exact eq_neg_iff_add_eq_zero.mp h

theorem contract_create (i j : ℕ) (x : Fock R) :
    contract R i (create R j x) =
      (if i = j then x else 0) - create R j (contract R i x) := by
  change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))
    (Finsupp.lapply i) (ExteriorAlgebra.ι R (Finsupp.single j 1) * x) = _
  rw [CliffordAlgebra.contractLeft_ι_mul]
  by_cases hij : i = j
  · subst j
    simp [Finsupp.lapply, create, generator, contract]
  · simp [Finsupp.lapply, hij, create, generator, contract]

theorem contract_create_add_create_contract (i j : ℕ) (x : Fock R) :
    contract R i (create R j x) + create R j (contract R i x) =
      if i = j then x else 0 := by
  rw [contract_create, sub_add_cancel]

@[simp] theorem contract_generator (i j : ℕ) :
    contract R i (generator R j) = if i = j then 1 else 0 := by
  simpa only [create_apply, mul_one, contract_one, mul_zero, sub_zero] using
    contract_create R i j (1 : Fock R)

end Fock

end Lemmata.FockCircuits
end

-- ORIGINAL MODULE Lemmata.FockCircuits.Circuit
section


set_option autoImplicit false

namespace Lemmata.FockCircuits

universe u v w

inductive Gate (R : Type u) (X : Type v) (n : ℕ) where
  | scalar : R → Gate R X n
  | input : X → Gate R X n
  | copy : Fin n → Gate R X n
  | add : Fin n → Fin n → Gate R X n
  | mul : Fin n → Fin n → Gate R X n

namespace Gate

variable {R : Type u} {X : Type v} {A : Type w} {n : ℕ}

def cost : Gate R X n → ℕ
  | scalar _ => 0
  | input _ => 0
  | copy _ => 0
  | add _ _ => 1
  | mul _ _ => 1

def eval [Add A] [Mul A] (scalarValue : R → A) (inputValue : X → A)
    (values : Fin n → A) : Gate R X n → A
  | scalar r => scalarValue r
  | input x => inputValue x
  | copy i => values i
  | add i j => values i + values j
  | mul i j => values i * values j

def mapInputs {Y : Type*} (f : X → Y) : Gate R X n → Gate R Y n
  | scalar r => scalar r
  | input x => input (f x)
  | copy i => copy i
  | add i j => add i j
  | mul i j => mul i j

def mapScalars {S : Type*} (f : R → S) : Gate R X n → Gate S X n
  | scalar r => scalar (f r)
  | input x => input x
  | copy i => copy i
  | add i j => add i j
  | mul i j => mul i j

@[simp] theorem cost_mapScalars {S : Type*} (f : R → S) (g : Gate R X n) :
    (g.mapScalars f).cost = g.cost := by
  cases g <;> rfl

@[simp] theorem eval_mapScalars [Add A] [Mul A] {S : Type*} (f : R → S)
    (s : S → A) (x : X → A) (values : Fin n → A) (g : Gate R X n) :
    (g.mapScalars f).eval s x values = g.eval (s ∘ f) x values := by
  cases g <;> rfl

def reindex {m : ℕ} (f : Fin n → Fin m) : Gate R X n → Gate R X m
  | scalar r => scalar r
  | input x => input x
  | copy i => copy (f i)
  | add i j => add (f i) (f j)
  | mul i j => mul (f i) (f j)

@[simp] theorem cost_reindex {m : ℕ} (f : Fin n → Fin m) (g : Gate R X n) :
    (g.reindex f).cost = g.cost := by
  cases g <;> rfl

@[simp] theorem eval_reindex [Add A] [Mul A] {m : ℕ} (f : Fin n → Fin m)
    (s : R → A) (x : X → A) (values : Fin m → A) (g : Gate R X n) :
    (g.reindex f).eval s x values = g.eval s x (values ∘ f) := by
  cases g <;> rfl

/-- A wire alias is free; only addition and multiplication count as arithmetic gates. -/
def substitute {Y : Type*} {m : ℕ} (inputs : X → Fin m) (refs : Fin n → Fin m) :
    Gate R X n → Gate R Y m
  | scalar r => scalar r
  | input x => copy (inputs x)
  | copy i => copy (refs i)
  | add i j => add (refs i) (refs j)
  | mul i j => mul (refs i) (refs j)

@[simp] theorem cost_substitute {Y : Type*} {m : ℕ} (inputs : X → Fin m)
    (refs : Fin n → Fin m) (g : Gate R X n) :
    (g.substitute (Y := Y) inputs refs).cost = g.cost := by
  cases g <;> rfl

@[simp] theorem eval_substitute [Add A] [Mul A] {Y : Type*} {m : ℕ}
    (inputs : X → Fin m) (refs : Fin n → Fin m) (s : R → A)
    (y : Y → A) (values : Fin m → A) (g : Gate R X n) :
    (g.substitute inputs refs).eval s y values =
      g.eval s (values ∘ inputs) (values ∘ refs) := by
  cases g <;> rfl

def CopyFree : Gate R X n → Prop
  | copy _ => False
  | _ => True

@[simp] theorem copyFree_reindex {m : ℕ} (f : Fin n → Fin m) (g : Gate R X n) :
    (g.reindex f).CopyFree = g.CopyFree := by
  cases g <;> rfl

@[simp] theorem cost_mapInputs {Y : Type*} (f : X → Y) (g : Gate R X n) :
    (g.mapInputs f).cost = g.cost := by
  cases g <;> rfl

@[simp] theorem eval_mapInputs [Add A] [Mul A] {Y : Type*} (f : X → Y)
    (s : R → A) (x : Y → A) (values : Fin n → A) (g : Gate R X n) :
    (g.mapInputs f).eval s x values = g.eval s (x ∘ f) values := by
  cases g <;> rfl

end Gate

/-- Each gate refers only to earlier nodes; an output may be reused arbitrarily. -/
inductive Circuit (R : Type u) (X : Type v) : ℕ → Type (max u v) where
  | nil : Circuit R X 0
  | snoc {n : ℕ} : Circuit R X n → Gate R X n → Circuit R X (n + 1)

namespace Circuit

variable {R : Type u} {X : Type v} {A : Type w}

def size : {n : ℕ} → Circuit R X n → ℕ
  | _, nil => 0
  | _, snoc c g => c.size + g.cost

def eval [Add A] [Mul A] (s : R → A) (x : X → A) :
    {n : ℕ} → Circuit R X n → Fin n → A
  | _, nil => Fin.elim0
  | _, snoc c g => Fin.snoc (c.eval s x) (g.eval s x (c.eval s x))

@[simp] theorem size_nil : (nil : Circuit R X 0).size = 0 := rfl

@[simp] theorem size_snoc {n : ℕ} (c : Circuit R X n) (g : Gate R X n) :
    (c.snoc g).size = c.size + g.cost := rfl

@[simp] theorem eval_snoc_castSucc [Add A] [Mul A] {n : ℕ} (s : R → A)
    (x : X → A) (c : Circuit R X n) (g : Gate R X n) (i : Fin n) :
    (c.snoc g).eval s x i.castSucc = c.eval s x i := by
  exact Fin.snoc_castSucc _ _ _

@[simp] theorem eval_snoc_last [Add A] [Mul A] {n : ℕ} (s : R → A)
    (x : X → A) (c : Circuit R X n) (g : Gate R X n) :
    (c.snoc g).eval s x (Fin.last n) = g.eval s x (c.eval s x) := by
  exact Fin.snoc_last _ _

def mapInputs {Y : Type*} (f : X → Y) :
    {n : ℕ} → Circuit R X n → Circuit R Y n
  | _, nil => nil
  | _, snoc c g => (c.mapInputs f).snoc (g.mapInputs f)

def mapScalars {S : Type*} (f : R → S) :
    {n : ℕ} → Circuit R X n → Circuit S X n
  | _, nil => nil
  | _, snoc c g => (c.mapScalars f).snoc (g.mapScalars f)

@[simp] theorem size_mapScalars {S : Type*} (f : R → S) {n : ℕ}
    (c : Circuit R X n) : (c.mapScalars f).size = c.size := by
  induction c with
  | nil => rfl
  | snoc c g ih => simp only [mapScalars, size_snoc, ih, Gate.cost_mapScalars]

@[simp] theorem eval_mapScalars [Add A] [Mul A] {S : Type*} (f : R → S)
    (s : S → A) (x : X → A) {n : ℕ} (c : Circuit R X n) :
    (c.mapScalars f).eval s x = c.eval (s ∘ f) x := by
  induction c with
  | nil => rfl
  | snoc c g ih => simp only [mapScalars, eval, ih, Gate.eval_mapScalars]

@[simp] theorem size_mapInputs {Y : Type*} (f : X → Y) {n : ℕ}
    (c : Circuit R X n) : (c.mapInputs f).size = c.size := by
  induction c with
  | nil => rfl
  | snoc c g ih => simp only [mapInputs, size_snoc, ih, Gate.cost_mapInputs]

@[simp] theorem eval_mapInputs [Add A] [Mul A] {Y : Type*} (f : X → Y)
    (s : R → A) (x : Y → A) {n : ℕ} (c : Circuit R X n) :
    (c.mapInputs f).eval s x = c.eval s (x ∘ f) := by
  induction c with
  | nil => rfl
  | snoc c g ih =>
      simp only [mapInputs, eval, ih, Gate.eval_mapInputs]

theorem size_le_nodes {n : ℕ} (c : Circuit R X n) : c.size ≤ n := by
  induction c with
  | nil => exact Nat.le_refl 0
  | @snoc n c g ih =>
      have hg : g.cost ≤ 1 := by cases g <;> simp [Gate.cost]
      exact Nat.add_le_add ih hg

def append {n : ℕ} (c : Circuit R X n) :
    {m : ℕ} → Circuit R X m → Circuit R X (n + m)
  | _, nil => c
  | _, snoc d g => (c.append d).snoc (g.reindex (Fin.natAdd n))

@[simp] theorem size_append {n m : ℕ} (c : Circuit R X n) (d : Circuit R X m) :
    (c.append d).size = c.size + d.size := by
  induction d with
  | nil => simp [append]
  | snoc d g ih => simp [append, ih, Nat.add_assoc]

theorem eval_append_left [Add A] [Mul A] (s : R → A) (x : X → A)
    {n m : ℕ} (c : Circuit R X n) (d : Circuit R X m) (i : Fin n) :
    (c.append d).eval s x (Fin.castAdd m i) = c.eval s x i := by
  induction d with
  | nil => rfl
  | snoc d g ih =>
      simpa only [append, eval, Fin.snoc_castAdd] using ih

theorem eval_append_right [Add A] [Mul A] (s : R → A) (x : X → A)
    {n m : ℕ} (c : Circuit R X n) (d : Circuit R X m) :
    (c.append d).eval s x ∘ Fin.natAdd n = d.eval s x := by
  induction d with
  | nil => funext i; exact Fin.elim0 i
  | snoc d g ih =>
      simp only [append, eval, Fin.snoc_comp_natAdd, Gate.eval_reindex, ih]

theorem eval_hom {B : Type*} [Semiring A] [Semiring B] (f : A →+* B)
    (s : R → A) (x : X → A) {n : ℕ} (c : Circuit R X n) :
    c.eval (f ∘ s) (f ∘ x) = f ∘ c.eval s x := by
  induction c with
  | nil => funext i; exact Fin.elim0 i
  | snoc c g ih =>
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [eval_snoc_last]
        cases g <;> simp [Gate.eval, ih, Function.comp_apply]
      · simp only [eval_snoc_castSucc, ih, Function.comp_apply]

def substitute {Y : Type*} {n : ℕ} (c : Circuit R Y n) (inputs : X → Fin n) :
    {m : ℕ} → Circuit R X m → Circuit R Y (n + m)
  | _, nil => c
  | m + 1, snoc d g =>
      (c.substitute inputs d).snoc
        (g.substitute (Fin.castAdd m ∘ inputs) (Fin.natAdd n))

@[simp] theorem size_substitute {Y : Type*} {n m : ℕ}
    (c : Circuit R Y n) (inputs : X → Fin n) (d : Circuit R X m) :
    (c.substitute inputs d).size = c.size + d.size := by
  induction d with
  | nil => simp [substitute]
  | snoc d g ih => simp [substitute, ih, Nat.add_assoc]

theorem eval_substitute_left [Add A] [Mul A] {Y : Type*} (s : R → A) (y : Y → A)
    {n m : ℕ} (c : Circuit R Y n) (inputs : X → Fin n)
    (d : Circuit R X m) (i : Fin n) :
    (c.substitute inputs d).eval s y (Fin.castAdd m i) = c.eval s y i := by
  induction d with
  | nil => rfl
  | snoc d g ih =>
      simpa only [substitute, eval, Fin.snoc_castAdd] using ih

theorem eval_substitute_right [Add A] [Mul A] {Y : Type*} (s : R → A) (y : Y → A)
    {n m : ℕ} (c : Circuit R Y n) (inputs : X → Fin n) (d : Circuit R X m) :
    (c.substitute inputs d).eval s y ∘ Fin.natAdd n =
      d.eval s (c.eval s y ∘ inputs) := by
  induction d with
  | nil => funext i; exact Fin.elim0 i
  | @snoc m d g ih =>
      have hin :
          (c.substitute inputs d).eval s y ∘ (Fin.castAdd m ∘ inputs) =
            c.eval s y ∘ inputs := by
        funext x
        exact c.eval_substitute_left s y inputs d (inputs x)
      simp only [substitute, eval, Fin.snoc_comp_natAdd, Gate.eval_substitute, ih, hin]

def CopyFree : {n : ℕ} → Circuit R X n → Prop
  | _, nil => True
  | _, snoc c g => c.CopyFree ∧ g.CopyFree

theorem eraseCopies [Add A] [Mul A] (s : R → A) (x : X → A)
    {n : ℕ} (c : Circuit R X n) :
    ∃ (m : ℕ) (d : Circuit R X m) (refs : Fin n → Fin m),
      d.CopyFree ∧ d.size = c.size ∧ d.eval s x ∘ refs = c.eval s x := by
  induction c with
  | nil => exact ⟨0, nil, Fin.elim0, trivial, rfl, rfl⟩
  | @snoc n c g ih =>
      obtain ⟨m, d, refs, hd, hs, he⟩ := ih
      cases g with
      | copy i =>
          refine ⟨m, d, Fin.snoc refs (refs i), hd, ?_, ?_⟩
          · simp only [size_snoc, Gate.cost, Nat.add_zero]
            exact hs
          · funext j
            refine Fin.lastCases ?_ (fun k => ?_) j
            · simpa only [Function.comp_apply, Fin.snoc_last, eval_snoc_last,
                Gate.eval] using congrFun he i
            · simpa only [Function.comp_apply, Fin.snoc_castSucc, eval_snoc_castSucc] using
                congrFun he k
      | scalar r =>
          refine ⟨m + 1, d.snoc (.scalar r),
            Fin.snoc (Fin.castSucc ∘ refs) (Fin.last m), ⟨hd, trivial⟩, ?_, ?_⟩
          · simp only [size_snoc, Gate.cost, Nat.add_zero]
            exact hs
          · funext j
            refine Fin.lastCases ?_ (fun k => ?_) j
            · simp only [Function.comp_apply, Fin.snoc_last, eval_snoc_last,
                Gate.eval]
            · simpa only [Function.comp_apply, Fin.snoc_castSucc, eval_snoc_castSucc] using
                congrFun he k
      | input a =>
          refine ⟨m + 1, d.snoc (.input a),
            Fin.snoc (Fin.castSucc ∘ refs) (Fin.last m), ⟨hd, trivial⟩, ?_, ?_⟩
          · simp only [size_snoc, Gate.cost, Nat.add_zero]
            exact hs
          · funext j
            refine Fin.lastCases ?_ (fun k => ?_) j
            · simp only [Function.comp_apply, Fin.snoc_last, eval_snoc_last,
                Gate.eval]
            · simpa only [Function.comp_apply, Fin.snoc_castSucc, eval_snoc_castSucc] using
                congrFun he k
      | add i j =>
          refine ⟨m + 1, d.snoc (.add (refs i) (refs j)),
            Fin.snoc (Fin.castSucc ∘ refs) (Fin.last m), ⟨hd, trivial⟩, ?_, ?_⟩
          · simp only [size_snoc, Gate.cost, hs]
          · funext z
            refine Fin.lastCases ?_ (fun k => ?_) z
            · simp only [Function.comp_apply, Fin.snoc_last, eval_snoc_last,
                Gate.eval]
              exact congrArg₂ (· + ·) (congrFun he i) (congrFun he j)
            · simpa only [Function.comp_apply, Fin.snoc_castSucc, eval_snoc_castSucc] using
                congrFun he k
      | mul i j =>
          refine ⟨m + 1, d.snoc (.mul (refs i) (refs j)),
            Fin.snoc (Fin.castSucc ∘ refs) (Fin.last m), ⟨hd, trivial⟩, ?_, ?_⟩
          · simp only [size_snoc, Gate.cost, hs]
          · funext z
            refine Fin.lastCases ?_ (fun k => ?_) z
            · simp only [Function.comp_apply, Fin.snoc_last, eval_snoc_last,
                Gate.eval]
              exact congrArg₂ (· * ·) (congrFun he i) (congrFun he j)
            · simpa only [Function.comp_apply, Fin.snoc_castSucc, eval_snoc_castSucc] using
                congrFun he k

section Polynomials

variable [CommSemiring R]

noncomputable def polynomial {n : ℕ} (c : Circuit R X n) :
    Fin n → FreeAlgebra R X :=
  c.eval (algebraMap R (FreeAlgebra R X)) (FreeAlgebra.ι R)

@[simp] theorem polynomial_append_left {n m : ℕ} (c : Circuit R X n)
    (d : Circuit R X m) (i : Fin n) :
    (c.append d).polynomial (Fin.castAdd m i) = c.polynomial i :=
  c.eval_append_left _ _ d i

@[simp] theorem polynomial_append_right {n m : ℕ} (c : Circuit R X n)
    (d : Circuit R X m) (i : Fin m) :
    (c.append d).polynomial (Fin.natAdd n i) = d.polynomial i :=
  congrFun (c.eval_append_right _ _ d) i

@[simp] theorem polynomial_snoc_last {n : ℕ} (c : Circuit R X n)
    (g : Gate R X n) :
    (c.snoc g).polynomial (Fin.last n) =
      g.eval (algebraMap R (FreeAlgebra R X)) (FreeAlgebra.ι R) c.polynomial :=
  c.eval_snoc_last _ _ g

theorem polynomial_lift {B : Type*} [Semiring B] [Algebra R B]
    (x : X → B) {n : ℕ} (c : Circuit R X n) (i : Fin n) :
    FreeAlgebra.lift R x (c.polynomial i) = c.eval (algebraMap R B) x i := by
  have h := c.eval_hom (FreeAlgebra.lift R x).toRingHom
    (algebraMap R (FreeAlgebra R X)) (FreeAlgebra.ι R)
  have hi := congrFun h i
  simpa [polynomial, Function.comp_def] using hi.symm

end Polynomials

end Circuit

structure CircuitFamily (R : Type u) (X : Type v) (O : Type w) where
  nodeCount : ℕ
  circuit : Circuit R X nodeCount
  output : O → Fin nodeCount

namespace CircuitFamily

variable {R : Type u} {X : Type v} {O : Type w}

def size (c : CircuitFamily R X O) : ℕ := c.circuit.size

def eval {A : Type*} [Add A] [Mul A] (c : CircuitFamily R X O)
    (s : R → A) (x : X → A) : O → A :=
  c.circuit.eval s x ∘ c.output

noncomputable def polynomial [CommSemiring R] (c : CircuitFamily R X O) :
    O → FreeAlgebra R X :=
  c.eval (algebraMap R (FreeAlgebra R X)) (FreeAlgebra.ι R)

theorem polynomial_lift [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]
    (c : CircuitFamily R X O) (x : X → A) (o : O) :
    FreeAlgebra.lift R x (c.polynomial o) = c.eval (algebraMap R A) x o :=
  c.circuit.polynomial_lift x (c.output o)

def reindexOutputs {P : Type*} (c : CircuitFamily R X O) (f : P → O) :
    CircuitFamily R X P where
  nodeCount := c.nodeCount
  circuit := c.circuit
  output := c.output ∘ f

@[simp] theorem size_reindexOutputs {P : Type*} (c : CircuitFamily R X O) (f : P → O) :
    (c.reindexOutputs f).size = c.size := rfl

@[simp] theorem eval_reindexOutputs {A P : Type*} [Add A] [Mul A]
    (c : CircuitFamily R X O) (f : P → O) (s : R → A) (x : X → A) (p : P) :
    (c.reindexOutputs f).eval s x p = c.eval s x (f p) := rfl

@[simp] theorem polynomial_reindexOutputs [CommSemiring R] {P : Type*}
    (c : CircuitFamily R X O) (f : P → O) (p : P) :
    (c.reindexOutputs f).polynomial p = c.polynomial (f p) := rfl

def mapScalars {S : Type*} (c : CircuitFamily R X O) (f : R → S) :
    CircuitFamily S X O where
  nodeCount := c.nodeCount
  circuit := c.circuit.mapScalars f
  output := c.output

@[simp] theorem size_mapScalars {S : Type*} (c : CircuitFamily R X O) (f : R → S) :
    (c.mapScalars f).size = c.size := by
  simp only [size, mapScalars, Circuit.size_mapScalars]

@[simp] theorem eval_mapScalars {A S : Type*} [Add A] [Mul A]
    (c : CircuitFamily R X O) (f : R → S) (s : S → A) (x : X → A) :
    (c.mapScalars f).eval s x = c.eval (s ∘ f) x := by
  simp only [eval, mapScalars, Circuit.eval_mapScalars]

def mapInputs {Y : Type*} (c : CircuitFamily R X O) (f : X → Y) :
    CircuitFamily R Y O where
  nodeCount := c.nodeCount
  circuit := c.circuit.mapInputs f
  output := c.output

@[simp] theorem size_mapInputs {Y : Type*} (c : CircuitFamily R X O) (f : X → Y) :
    (c.mapInputs f).size = c.size := by
  simp only [size, mapInputs, Circuit.size_mapInputs]

@[simp] theorem eval_mapInputs {A Y : Type*} [Add A] [Mul A]
    (c : CircuitFamily R X O) (f : X → Y) (s : R → A) (x : Y → A) :
    (c.mapInputs f).eval s x = c.eval s (x ∘ f) := by
  simp only [eval, mapInputs, Circuit.eval_mapInputs]

def combine {P : Type*} (c : CircuitFamily R X O) (d : CircuitFamily R X P) :
    CircuitFamily R X (O ⊕ P) where
  nodeCount := c.nodeCount + d.nodeCount
  circuit := c.circuit.append d.circuit
  output := Sum.elim (Fin.castAdd d.nodeCount ∘ c.output)
    (Fin.natAdd c.nodeCount ∘ d.output)

@[simp] theorem size_combine {P : Type*} (c : CircuitFamily R X O)
    (d : CircuitFamily R X P) :
    (c.combine d).size = c.size + d.size := by
  simp only [size, combine, Circuit.size_append]

@[simp] theorem eval_combine_inl {A P : Type*} [Add A] [Mul A]
    (c : CircuitFamily R X O) (d : CircuitFamily R X P) (s : R → A)
    (x : X → A) (o : O) :
    (c.combine d).eval s x (Sum.inl o) = c.eval s x o := by
  simp only [eval, combine, Function.comp_apply, Sum.elim_inl,
    Circuit.eval_append_left]

@[simp] theorem eval_combine_inr {A P : Type*} [Add A] [Mul A]
    (c : CircuitFamily R X O) (d : CircuitFamily R X P) (s : R → A)
    (x : X → A) (p : P) :
    (c.combine d).eval s x (Sum.inr p) = d.eval s x p := by
  exact congrFun (c.circuit.eval_append_right s x d.circuit) (d.output p)

def substitute {Y : Type*} (c : CircuitFamily R Y X) (d : CircuitFamily R X O) :
    CircuitFamily R Y O where
  nodeCount := c.nodeCount + d.nodeCount
  circuit := c.circuit.substitute c.output d.circuit
  output := Fin.natAdd c.nodeCount ∘ d.output

@[simp] theorem size_substitute {Y : Type*} (c : CircuitFamily R Y X)
    (d : CircuitFamily R X O) :
    (c.substitute d).size = c.size + d.size := by
  simp only [size, substitute, Circuit.size_substitute]

@[simp] theorem eval_substitute {A Y : Type*} [Add A] [Mul A]
    (c : CircuitFamily R Y X) (d : CircuitFamily R X O) (s : R → A) (y : Y → A) :
    (c.substitute d).eval s y = d.eval s (c.eval s y) := by
  funext o
  exact congrFun (c.circuit.eval_substitute_right s y c.output d.circuit) (d.output o)

theorem polynomial_substitute [CommSemiring R] {Y : Type*}
    (c : CircuitFamily R Y X) (d : CircuitFamily R X O) (o : O) :
    (c.substitute d).polynomial o =
      FreeAlgebra.lift R c.polynomial (d.polynomial o) := by
  change (c.substitute d).eval (algebraMap R (FreeAlgebra R Y)) (FreeAlgebra.ι R) o = _
  rw [eval_substitute]
  exact (d.polynomial_lift c.polynomial o).symm

/-- Append a shared subroutine while keeping every old output available. -/
def extendUsing {Y I P : Type*} (c : CircuitFamily R Y O)
    (inputs : I → O) (d : CircuitFamily R I P) : CircuitFamily R Y (O ⊕ P) where
  nodeCount := c.nodeCount + d.nodeCount
  circuit := c.circuit.substitute (c.output ∘ inputs) d.circuit
  output := Sum.elim (Fin.castAdd d.nodeCount ∘ c.output)
    (Fin.natAdd c.nodeCount ∘ d.output)

@[simp] theorem size_extendUsing {Y I P : Type*} (c : CircuitFamily R Y O)
    (inputs : I → O) (d : CircuitFamily R I P) :
    (c.extendUsing inputs d).size = c.size + d.size := by
  exact Circuit.size_substitute c.circuit (c.output ∘ inputs) d.circuit

@[simp] theorem eval_extendUsing_inl {A Y I P : Type*} [Add A] [Mul A]
    (c : CircuitFamily R Y O) (inputs : I → O) (d : CircuitFamily R I P)
    (s : R → A) (y : Y → A) (o : O) :
    (c.extendUsing inputs d).eval s y (Sum.inl o) = c.eval s y o := by
  exact c.circuit.eval_substitute_left s y (c.output ∘ inputs) d.circuit (c.output o)

@[simp] theorem eval_extendUsing_inr {A Y I P : Type*} [Add A] [Mul A]
    (c : CircuitFamily R Y O) (inputs : I → O) (d : CircuitFamily R I P)
    (s : R → A) (y : Y → A) (p : P) :
    (c.extendUsing inputs d).eval s y (Sum.inr p) =
      d.eval s (c.eval s y ∘ inputs) p := by
  exact congrFun
    (c.circuit.eval_substitute_right s y (c.output ∘ inputs) d.circuit) (d.output p)

@[simp] theorem polynomial_extendUsing_inl [CommSemiring R] {Y I P : Type*}
    (c : CircuitFamily R Y O) (inputs : I → O) (d : CircuitFamily R I P) (o : O) :
    (c.extendUsing inputs d).polynomial (Sum.inl o) = c.polynomial o :=
  eval_extendUsing_inl c inputs d _ _ o

@[simp] theorem polynomial_extendUsing_inr [CommSemiring R] {Y I P : Type*}
    (c : CircuitFamily R Y O) (inputs : I → O) (d : CircuitFamily R I P) (p : P) :
    (c.extendUsing inputs d).polynomial (Sum.inr p) =
      FreeAlgebra.lift R (c.polynomial ∘ inputs) (d.polynomial p) := by
  change (c.extendUsing inputs d).eval _ _ (Sum.inr p) = _
  rw [eval_extendUsing_inr]
  exact (d.polynomial_lift (c.polynomial ∘ inputs) p).symm

end CircuitFamily

section CircuitBounds

variable {R : Type u} [CommSemiring R] {X : Type v}

def HasCircuit (p : FreeAlgebra R X) (s : ℕ) : Prop :=
  ∃ (n : ℕ) (c : Circuit R X n) (i : Fin n), c.polynomial i = p ∧ c.size ≤ s

namespace HasCircuit

theorem scalar (r : R) : HasCircuit (algebraMap R (FreeAlgebra R X) r) 0 := by
  refine ⟨1, Circuit.nil.snoc (.scalar r), Fin.last 0, ?_, ?_⟩
  · simp only [Circuit.polynomial_snoc_last, Gate.eval]
  · exact Nat.le_refl 0

theorem input (x : X) : HasCircuit (FreeAlgebra.ι R x) 0 := by
  refine ⟨1, Circuit.nil.snoc (.input x), Fin.last 0, ?_, ?_⟩
  · simp only [Circuit.polynomial_snoc_last, Gate.eval]
  · exact Nat.le_refl 0

theorem mono {p : FreeAlgebra R X} {s t : ℕ} (h : HasCircuit p s) (hst : s ≤ t) :
    HasCircuit p t := by
  obtain ⟨n, c, i, hp, hc⟩ := h
  exact ⟨n, c, i, hp, hc.trans hst⟩

theorem exists_copyFree {p : FreeAlgebra R X} {s : ℕ} (h : HasCircuit p s) :
    ∃ (n : ℕ) (c : Circuit R X n) (i : Fin n),
      c.CopyFree ∧ c.polynomial i = p ∧ c.size ≤ s := by
  obtain ⟨n, c, i, hp, hc⟩ := h
  obtain ⟨m, d, refs, hd, hs, he⟩ :=
    c.eraseCopies (algebraMap R (FreeAlgebra R X)) (FreeAlgebra.ι R)
  refine ⟨m, d, refs i, hd, ?_, ?_⟩
  · exact (congrFun he i).trans hp
  · simpa only [hs] using hc

theorem add {p q : FreeAlgebra R X} {s t : ℕ}
    (hp : HasCircuit p s) (hq : HasCircuit q t) :
    HasCircuit (p + q) (s + t + 1) := by
  obtain ⟨n, c, i, hi, hc⟩ := hp
  obtain ⟨m, d, j, hj, hd⟩ := hq
  refine ⟨n + m + 1,
    (c.append d).snoc (.add (Fin.castAdd m i) (Fin.natAdd n j)),
    Fin.last (n + m), ?_, ?_⟩
  · simp only [Circuit.polynomial_snoc_last, Gate.eval,
      Circuit.polynomial_append_left, Circuit.polynomial_append_right, hi, hj]
  · simpa only [Circuit.size_snoc, Circuit.size_append, Gate.cost] using
      Nat.add_le_add_right (Nat.add_le_add hc hd) 1

theorem mul {p q : FreeAlgebra R X} {s t : ℕ}
    (hp : HasCircuit p s) (hq : HasCircuit q t) :
    HasCircuit (p * q) (s + t + 1) := by
  obtain ⟨n, c, i, hi, hc⟩ := hp
  obtain ⟨m, d, j, hj, hd⟩ := hq
  refine ⟨n + m + 1,
    (c.append d).snoc (.mul (Fin.castAdd m i) (Fin.natAdd n j)),
    Fin.last (n + m), ?_, ?_⟩
  · simp only [Circuit.polynomial_snoc_last, Gate.eval,
      Circuit.polynomial_append_left, Circuit.polynomial_append_right, hi, hj]
  · simpa only [Circuit.size_snoc, Circuit.size_append, Gate.cost] using
      Nat.add_le_add_right (Nat.add_le_add hc hd) 1

end HasCircuit

theorem exists_circuit (p : FreeAlgebra R X) : ∃ s, HasCircuit p s := by
  induction p using FreeAlgebra.induction with
  | grade0 r => exact ⟨0, HasCircuit.scalar r⟩
  | grade1 x => exact ⟨0, HasCircuit.input x⟩
  | mul p q hp hq =>
      obtain ⟨s, hs⟩ := hp
      obtain ⟨t, ht⟩ := hq
      exact ⟨s + t + 1, hs.mul ht⟩
  | add p q hp hq =>
      obtain ⟨s, hs⟩ := hp
      obtain ⟨t, ht⟩ := hq
      exact ⟨s + t + 1, hs.add ht⟩

end CircuitBounds

end Lemmata.FockCircuits
end

-- ORIGINAL MODULE Lemmata.FockCircuits.Asymptotics
section


set_option autoImplicit false

namespace Lemmata.FockCircuits

open Filter
open scoped Topology

theorem cumulativeWeight_pos (q : ℕ → ℝ) (H : ℕ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) :
    0 < cumulativeWeight q H := by
  apply hq0.trans_le
  exact Finset.single_le_sum (fun e _ => hq e) (by simp)

theorem laplaceSeries_pos (q : ℕ → ℝ) (t : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0)
    (hsum : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ))) :
    0 < laplaceSeries q t := by
  have h := hsum.le_tsum 0 fun e _ =>
    mul_nonneg (hq e) (Real.exp_nonneg _)
  apply hq0.trans_le
  simpa only [laplaceSeries, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    using h

theorem cumulativeWeight_le_exp_mul_laplaceSeries
    (q : ℕ → ℝ) (H : ℕ) (t : ℝ)
    (hq : ∀ e, 0 ≤ q e) (ht : 0 ≤ t)
    (hsum : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ))) :
    cumulativeWeight q H ≤ Real.exp (t * (H : ℝ)) * laplaceSeries q t := by
  have hpoint (e : ℕ) (he : e ∈ Finset.range (H + 1)) :
      q e ≤ Real.exp (t * (H : ℝ)) * (q e * Real.exp (-t * (e : ℝ))) := by
    have heH : (e : ℝ) ≤ H := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp he)
    have heq : Real.exp (t * (H : ℝ)) * (q e * Real.exp (-t * (e : ℝ))) =
        q e * Real.exp (t * ((H : ℝ) - e)) := by
      rw [show t * ((H : ℝ) - e) = t * (H : ℝ) + -t * (e : ℝ) by ring,
        Real.exp_add]
      ring
    rw [heq]
    have hexp : 1 ≤ Real.exp (t * ((H : ℝ) - e)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg ht (sub_nonneg.mpr heH))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (hq e)
  calc
    cumulativeWeight q H ≤ (Finset.range (H + 1)).sum
        (fun e => Real.exp (t * (H : ℝ)) * (q e * Real.exp (-t * (e : ℝ)))) :=
      Finset.sum_le_sum hpoint
    _ = Real.exp (t * (H : ℝ)) * (Finset.range (H + 1)).sum
        (fun e => q e * Real.exp (-t * (e : ℝ))) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (t * (H : ℝ)) * laplaceSeries q t := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact hsum.sum_le_tsum _ fun e _ => mul_nonneg (hq e) (Real.exp_nonneg _)

theorem log_cumulativeWeight_le (q : ℕ → ℝ) (H : ℕ) (t : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) (ht : 0 ≤ t)
    (hsum : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ))) :
    Real.log (cumulativeWeight q H) ≤ t * (H : ℝ) + Real.log (laplaceSeries q t) := by
  have h := Real.log_le_log (cumulativeWeight_pos q H hq hq0)
    (cumulativeWeight_le_exp_mul_laplaceSeries q H t hq ht hsum)
  rwa [Real.log_mul (Real.exp_ne_zero _) (laplaceSeries_pos q t hq hq0 hsum).ne',
    Real.log_exp] at h

theorem exp_difference_tendsto_zero {α : Type*} {l : Filter α}
    {scale f g : α → ℝ} {A B : ℝ}
    (hscale : Tendsto scale l atTop)
    (hf : Tendsto (fun n => f n / scale n) l (𝓝 A))
    (hg : Tendsto (fun n => g n / scale n) l (𝓝 B)) (hBA : B < A) :
    Tendsto (fun n => Real.exp (g n - f n)) l (𝓝 0) := by
  have hdiff := (hg.sub hf).neg_mul_atTop (sub_neg.mpr hBA) hscale
  have hd : Tendsto (fun n => g n - f n) l atBot := by
    refine hdiff.congr' ?_
    filter_upwards [hscale.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  exact Real.tendsto_exp_atBot.comp hd

theorem eventually_half_exp_le_of_three_evaluations
    {α : Type*} {l : Filter α} {scale f g h D : α → ℝ} {A B C : ℝ}
    (hscale : Tendsto scale l atTop)
    (hf : Tendsto (fun n => f n / scale n) l (𝓝 A))
    (hg : Tendsto (fun n => g n / scale n) l (𝓝 B))
    (hh : Tendsto (fun n => h n / scale n) l (𝓝 C))
    (hBA : B < A) (hCA : C < A)
    (hD : ∀ᶠ n in l, Real.exp (f n) - Real.exp (g n) - Real.exp (h n) ≤ D n) :
    ∀ᶠ n in l, Real.exp (f n) / 2 ≤ D n := by
  have hg0 := exp_difference_tendsto_zero hscale hf hg hBA
  have hh0 := exp_difference_tendsto_zero hscale hf hh hCA
  have hsmall : ∀ᶠ n in l,
      Real.exp (g n - f n) + Real.exp (h n - f n) < 1 / 2 := by
    exact (hg0.add hh0).eventually_lt_const (by norm_num)
  filter_upwards [hD, hsmall] with n hn hsmall
  have hprod (x : ℝ) : Real.exp x = Real.exp (f n) * Real.exp (x - f n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmul := mul_lt_mul_of_pos_left hsmall (Real.exp_pos (f n))
  rw [mul_add, ← hprod (g n), ← hprod (h n)] at hmul
  linarith

theorem eventually_log_lower_of_three_evaluations
    {α : Type*} {l : Filter α} {scale f g h D : α → ℝ} {A B C : ℝ}
    (hscale : Tendsto scale l atTop)
    (hf : Tendsto (fun n => f n / scale n) l (𝓝 A))
    (hg : Tendsto (fun n => g n / scale n) l (𝓝 B))
    (hh : Tendsto (fun n => h n / scale n) l (𝓝 C))
    (hBA : B < A) (hCA : C < A)
    (hD : ∀ᶠ n in l, Real.exp (f n) - Real.exp (g n) - Real.exp (h n) ≤ D n)
    {a : ℝ} (ha : a < A) :
    ∀ᶠ n in l, a < Real.log (D n) / scale n := by
  have hhalf := eventually_half_exp_le_of_three_evaluations hscale hf hg hh hBA hCA hD
  have hlogscale : Tendsto (fun n => Real.log 2 / scale n) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hscale
  have hnorm : Tendsto (fun n => (f n - Real.log 2) / scale n) l (𝓝 A) := by
    simpa only [sub_div, sub_zero] using hf.sub hlogscale
  filter_upwards [hhalf, hnorm.eventually_const_lt ha, hscale.eventually_gt_atTop 0]
    with n hn hnorm hnpos
  have hp : 0 < Real.exp (f n) / 2 := div_pos (Real.exp_pos _) (by norm_num)
  have hlog := Real.log_le_log hp hn
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp] at hlog
  exact hnorm.trans_le (div_le_div_of_nonneg_right hlog hnpos.le)

theorem scaled_laplace_log_tendsto {α : Type*} {l : Filter α}
    (q : ℕ → ℝ) {scale : α → ℝ} {I c : ℝ}
    (hscale : Tendsto scale l atTop) (hc : 0 < c)
    (hZ : Tendsto (fun t : ℝ => t * Real.log (laplaceSeries q t))
      (𝓝[>] 0) (𝓝 I)) :
    Tendsto (fun n => Real.log (laplaceSeries q (c / scale n)) / scale n)
      l (𝓝 (I / c)) := by
  have ht : Tendsto (fun n => c / scale n) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop hscale, ?_⟩
    filter_upwards [hscale.eventually_gt_atTop 0] with n hn
    exact div_pos hc hn
  have h := (hZ.comp ht).div_const c
  refine h.congr' ?_
  filter_upwards [hscale.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply]
  field_simp [hc.ne', hn.ne']

theorem exp_laplaceSeries_three_evaluations
    (q : ℕ → ℝ) (H : ℕ) (s t u L : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) (ht : 0 ≤ t)
    (hst : s ≤ t) (htu : t ≤ u)
    (hsum_s : Summable fun e : ℕ => q e * Real.exp (-s * (e : ℝ)))
    (hsum_t : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ)))
    (hsum_u : Summable fun e : ℕ => q e * Real.exp (-u * (e : ℝ))) :
    Real.exp (t * L + Real.log (laplaceSeries q t)) -
        Real.exp (u * L + Real.log (laplaceSeries q u)) -
        Real.exp (t * L - (t - s) * (H : ℝ) + Real.log (laplaceSeries q s)) ≤
      cumulativeWeight q H := by
  have h := laplaceSeries_three_evaluations q H s t u L hq ht hst htu
    hsum_s hsum_t hsum_u
  have hs := laplaceSeries_pos q s hq hq0 hsum_s
  have htpos := laplaceSeries_pos q t hq hq0 hsum_t
  have hu := laplaceSeries_pos q u hq hq0 hsum_u
  calc
    _ = Real.exp (t * L) *
        (laplaceSeries q t - Real.exp ((u - t) * L) * laplaceSeries q u -
          Real.exp (-(t - s) * (H : ℝ)) * laplaceSeries q s) := by
      rw [Real.exp_add, Real.exp_log htpos,
        Real.exp_add, Real.exp_log hu,
        Real.exp_add, Real.exp_log hs]
      rw [show u * L = t * L + (u - t) * L by ring,
        show t * L - (t - s) * (H : ℝ) = t * L + -(t - s) * (H : ℝ) by ring,
        Real.exp_add, Real.exp_add]
      ring
    _ ≤ Real.exp (t * L) * (Real.exp (-t * L) * cumulativeWeight q H) :=
      mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    _ = cumulativeWeight q H := by
      rw [← mul_assoc, ← Real.exp_add]
      simp only [show t * L + -t * L = 0 by ring, Real.exp_zero, one_mul]

private theorem normalized_energy_term (H : ℕ) (hH : 0 < H) (a : ℝ) :
    ((a / Real.sqrt (H : ℝ)) * (H : ℝ)) / Real.sqrt (H : ℝ) = a := by
  have hHR : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  calc
    _ = a * (H : ℝ) /
        (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ)) := by ring
    _ = a := by rw [Real.mul_self_sqrt (Nat.cast_nonneg H)]; field_simp [hHR]

private theorem energy_laplace_log_tendsto
    (q : ℕ → ℝ) (a b I : ℝ) (hb : 0 < b)
    (hZ : Tendsto (fun t : ℝ => t * Real.log (laplaceSeries q t))
      (𝓝[>] 0) (𝓝 I)) :
    Tendsto (fun H : ℕ =>
      ((a / Real.sqrt (H : ℝ)) * (H : ℝ) +
        Real.log (laplaceSeries q (b / Real.sqrt (H : ℝ)))) / Real.sqrt (H : ℝ))
      atTop (𝓝 (a + I / b)) := by
  have hscale : Tendsto (fun H : ℕ => Real.sqrt (H : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hterm : Tendsto (fun H : ℕ =>
      ((a / Real.sqrt (H : ℝ)) * (H : ℝ)) / Real.sqrt (H : ℝ)) atTop (𝓝 a) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with H hH
    exact (normalized_energy_term H hH a).symm
  simpa only [add_div] using hterm.add (scaled_laplace_log_tendsto q hscale hb hZ)

theorem eventually_log_cumulativeWeight_lower
    (q : ℕ → ℝ) (c r : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) (hc : 0 < c) (hr : 1 < r)
    (hsum : ∀ t : ℝ, 0 < t →
      Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ)))
    (hZ : Tendsto (fun t : ℝ => t * Real.log (laplaceSeries q t))
      (𝓝[>] 0) (𝓝 (c ^ 2)))
    {a : ℝ} (ha : a < c / r ^ 3 + c / r) :
    ∀ᶠ H : ℕ in atTop,
      a < Real.log (cumulativeWeight q H) / Real.sqrt (H : ℝ) := by
  let f : ℕ → ℝ := fun H =>
    ((c / r ^ 3) / Real.sqrt (H : ℝ)) * (H : ℝ) +
      Real.log (laplaceSeries q ((r * c) / Real.sqrt (H : ℝ)))
  let g : ℕ → ℝ := fun H =>
    ((c / r ^ 2) / Real.sqrt (H : ℝ)) * (H : ℝ) +
      Real.log (laplaceSeries q ((r ^ 2 * c) / Real.sqrt (H : ℝ)))
  let h : ℕ → ℝ := fun H =>
    ((c / r ^ 3 - r * c + c) / Real.sqrt (H : ℝ)) * (H : ℝ) +
      Real.log (laplaceSeries q (c / Real.sqrt (H : ℝ)))
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hrc : 0 < r * c := mul_pos hrpos hc
  have hr2c : 0 < r ^ 2 * c := mul_pos (pow_pos hrpos 2) hc
  have hf : Tendsto (fun H => f H / Real.sqrt (H : ℝ))
      atTop (𝓝 (c / r ^ 3 + c / r)) := by
    have hi : c ^ 2 / (r * c) = c / r := by field_simp [hrpos.ne', hc.ne']
    simpa only [f, hi] using energy_laplace_log_tendsto q (c / r ^ 3) (r * c)
      (c ^ 2) hrc hZ
  have hg : Tendsto (fun H => g H / Real.sqrt (H : ℝ))
      atTop (𝓝 (2 * c / r ^ 2)) := by
    have hi : c / r ^ 2 + c ^ 2 / (r ^ 2 * c) = 2 * c / r ^ 2 := by
      field_simp [hrpos.ne', hc.ne']
      ring
    rw [← hi]
    exact energy_laplace_log_tendsto q (c / r ^ 2) (r ^ 2 * c) (c ^ 2) hr2c hZ
  have hh : Tendsto (fun H => h H / Real.sqrt (H : ℝ))
      atTop (𝓝 (c / r ^ 3 + 2 * c - r * c)) := by
    have hi : c / r ^ 3 - r * c + c + c ^ 2 / c =
        c / r ^ 3 + 2 * c - r * c := by
      field_simp [hrpos.ne', hc.ne']
      ring
    rw [← hi]
    exact energy_laplace_log_tendsto q (c / r ^ 3 - r * c + c) c (c ^ 2) hc hZ
  have hgap1 : 2 * c / r ^ 2 < c / r ^ 3 + c / r := by
    have hid : c / r ^ 3 + c / r - 2 * c / r ^ 2 = c * (r - 1) ^ 2 / r ^ 3 := by
      field_simp [hrpos.ne']
      ring
    have hpos : 0 < c * (r - 1) ^ 2 / r ^ 3 :=
      div_pos (mul_pos hc (pow_pos (sub_pos.mpr hr) 2)) (pow_pos hrpos 3)
    linarith
  have hgap2 : c / r ^ 3 + 2 * c - r * c < c / r ^ 3 + c / r := by
    have hid : c / r ^ 3 + c / r - (c / r ^ 3 + 2 * c - r * c) =
        c * (r - 1) ^ 2 / r := by
      field_simp [hrpos.ne']
      ring
    have hpos : 0 < c * (r - 1) ^ 2 / r :=
      div_pos (mul_pos hc (pow_pos (sub_pos.mpr hr) 2)) hrpos
    linarith
  have hD : ∀ᶠ H : ℕ in atTop,
      Real.exp (f H) - Real.exp (g H) - Real.exp (h H) ≤ cumulativeWeight q H := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with H hH
    have hroot : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hH)
    let s := c / Real.sqrt (H : ℝ)
    let t := (r * c) / Real.sqrt (H : ℝ)
    let u := (r ^ 2 * c) / Real.sqrt (H : ℝ)
    let L := (H : ℝ) / r ^ 4
    have hspos : 0 < s := div_pos hc hroot
    have htpos : 0 < t := div_pos hrc hroot
    have hupos : 0 < u := div_pos hr2c hroot
    have hst : s ≤ t := div_le_div_of_nonneg_right (by nlinarith) hroot.le
    have htu : t ≤ u := div_le_div_of_nonneg_right (by nlinarith) hroot.le
    have hfEq : f H = t * L + Real.log (laplaceSeries q t) := by
      dsimp [f, t, L]
      congr 1
      field_simp [hrpos.ne', hroot.ne']
    have hgEq : g H = u * L + Real.log (laplaceSeries q u) := by
      dsimp [g, u, L]
      congr 1
      field_simp [hrpos.ne', hroot.ne']
    have hhEq : h H = t * L - (t - s) * (H : ℝ) + Real.log (laplaceSeries q s) := by
      dsimp [h, t, s, L]
      congr 1
      field_simp [hrpos.ne', hroot.ne']
      ring
    rw [hfEq, hgEq, hhEq]
    exact exp_laplaceSeries_three_evaluations q H s t u L hq hq0 htpos.le hst htu
      (hsum s hspos) (hsum t htpos) (hsum u hupos)
  exact eventually_log_lower_of_three_evaluations
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    hf hg hh hgap1 hgap2 hD ha

theorem log_cumulativeWeight_tendsto
    (q : ℕ → ℝ) (c : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) (hc : 0 < c)
    (hsum : ∀ t : ℝ, 0 < t →
      Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ)))
    (hZ : Tendsto (fun t : ℝ => t * Real.log (laplaceSeries q t))
      (𝓝[>] 0) (𝓝 (c ^ 2))) :
    Tendsto (fun H : ℕ =>
      Real.log (cumulativeWeight q H) / Real.sqrt (H : ℝ)) atTop (𝓝 (2 * c)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
      nhdsWithin_le_nhds
    have hlim : Tendsto (fun r : ℝ => c / r ^ 3 + c / r)
        (𝓝[>] (1 : ℝ)) (𝓝 (2 * c)) := by
      simpa only [Pi.add_apply, Pi.div_apply, Pi.pow_apply, Function.comp_apply,
        one_pow, div_one, two_mul] using
        (tendsto_const_nhds.div (hid.pow 3) (by norm_num)).add
          (tendsto_const_nhds.div hid (by norm_num))
    have hrpos : ∀ᶠ r : ℝ in 𝓝[>] (1 : ℝ), 1 < r := self_mem_nhdsWithin
    obtain ⟨r, hr, har⟩ := (hrpos.and (hlim.eventually_const_lt ha)).exists
    exact eventually_log_cumulativeWeight_lower q c r hq hq0 hc hr hsum hZ har
  · intro b hb
    have hi : c + c ^ 2 / c = 2 * c := by field_simp [hc.ne']; ring
    have hlim := energy_laplace_log_tendsto q c c (c ^ 2) hc hZ
    rw [hi] at hlim
    filter_upwards [hlim.eventually_lt_const hb, eventually_gt_atTop (0 : ℕ)]
      with H hlim hH
    have hroot : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hH)
    have ht : 0 < c / Real.sqrt (H : ℝ) := div_pos hc hroot
    have hle := log_cumulativeWeight_le q H (c / Real.sqrt (H : ℝ)) hq hq0 ht.le
      (hsum _ ht)
    exact (div_le_div_of_nonneg_right hle hroot.le).trans_lt hlim

noncomputable def ceilLogEnergy (c b : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (((b / c) * Real.log (n : ℝ)) ^ 2)

noncomputable def floorLogEnergy (c b : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (((b / c) * Real.log (n : ℝ)) ^ 2)

theorem energy_sqrt_ratio_tendsto (energy : ℕ → ℕ) (K : ℝ)
    (h : Tendsto (fun n : ℕ => (energy n : ℝ) / Real.log (n : ℝ) ^ 2)
      atTop (𝓝 K)) :
    Tendsto (fun n : ℕ => Real.sqrt (energy n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 (Real.sqrt K)) := by
  have hs := h.sqrt
  refine hs.congr' ?_
  filter_upwards [(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_gt_atTop 0]
    with n hn
  simp only [Function.comp_apply] at hn
  rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos hn]

private theorem rounded_log_energy_scale
    (rounding : ℝ → ℕ)
    (hrtop : Tendsto rounding atTop atTop)
    (hrratio : Tendsto (fun x : ℝ => (rounding x : ℝ) / x) atTop (𝓝 1))
    (c b : ℝ) (hc : 0 < c) (hb : 0 < b) :
    Tendsto (fun n : ℕ => rounding (((b / c) * Real.log (n : ℝ)) ^ 2)) atTop atTop ∧
      Tendsto (fun n : ℕ =>
        (rounding (((b / c) * Real.log (n : ℝ)) ^ 2) : ℝ) / Real.log (n : ℝ) ^ 2)
        atTop (𝓝 ((b / c) ^ 2)) ∧
      Tendsto (fun n : ℕ =>
        Real.sqrt (rounding (((b / c) * Real.log (n : ℝ)) ^ 2) : ℝ) /
          Real.log (n : ℝ)) atTop (𝓝 (b / c)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbc : 0 < b / c := div_pos hb hc
  have hx : Tendsto (fun n : ℕ => (b / c) * Real.log (n : ℝ)) atTop atTop :=
    hlog.const_mul_atTop hbc
  have harg : Tendsto (fun n : ℕ => ((b / c) * Real.log (n : ℝ)) ^ 2)
      atTop atTop := by
    simpa only [pow_two] using hx.atTop_mul_atTop₀ hx
  have hnorm : Tendsto (fun n : ℕ =>
      (rounding (((b / c) * Real.log (n : ℝ)) ^ 2) : ℝ) / Real.log (n : ℝ) ^ 2)
        atTop (𝓝 ((b / c) ^ 2)) := by
    have hlim := (hrratio.comp harg).mul_const ((b / c) ^ 2)
    simp only [one_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply]
    field_simp [hc.ne', hb.ne', hn.ne']
  refine ⟨hrtop.comp harg, hnorm, ?_⟩
  have hs := energy_sqrt_ratio_tendsto
    (fun n : ℕ => rounding (((b / c) * Real.log (n : ℝ)) ^ 2)) ((b / c) ^ 2) hnorm
  rwa [Real.sqrt_sq hbc.le] at hs

theorem ceilLogEnergy_scale (c b : ℝ) (hc : 0 < c) (hb : 0 < b) :
    Tendsto (ceilLogEnergy c b) atTop atTop ∧
      Tendsto (fun n : ℕ => (ceilLogEnergy c b n : ℝ) / Real.log (n : ℝ) ^ 2)
        atTop (𝓝 ((b / c) ^ 2)) ∧
      Tendsto (fun n : ℕ => Real.sqrt (ceilLogEnergy c b n : ℝ) / Real.log (n : ℝ))
        atTop (𝓝 (b / c)) := by
  exact rounded_log_energy_scale Nat.ceil tendsto_nat_ceil_atTop tendsto_nat_ceil_div_atTop c b hc hb

theorem floorLogEnergy_scale (c b : ℝ) (hc : 0 < c) (hb : 0 < b) :
    Tendsto (floorLogEnergy c b) atTop atTop ∧
      Tendsto (fun n : ℕ => (floorLogEnergy c b n : ℝ) / Real.log (n : ℝ) ^ 2)
        atTop (𝓝 ((b / c) ^ 2)) ∧
      Tendsto (fun n : ℕ => Real.sqrt (floorLogEnergy c b n : ℝ) / Real.log (n : ℝ))
        atTop (𝓝 (b / c)) := by
  exact rounded_log_energy_scale Nat.floor tendsto_nat_floor_atTop tendsto_nat_floor_div_atTop c b hc hb

end Lemmata.FockCircuits
end

-- ORIGINAL MODULE Lemmata.FockCircuits.BasisAction
section


set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

@[simp] theorem basis_empty : basis R ∅ = 1 := by
  change (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ExteriorAlgebra ∅ = 1
  rw [ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_empty)]
  simp [ExteriorAlgebra.ιMulti_family]

@[simp] theorem basis_singleton (i : ℕ) : basis R {i} = generator R i := by
  change (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ExteriorAlgebra {i} = _
  rw [ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_singleton i)]
  simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, generator]

theorem exteriorBasis_eq_sorted_prod {M ι : Type*} [AddCommGroup M] [Module R M]
    [LinearOrder ι] (b : Module.Basis ι R M) (I : Finset ι) :
    b.ExteriorAlgebra I =
      (I.sort.map fun i => ExteriorAlgebra.ι R (b i)).prod := by
  rw [ExteriorAlgebra.basis_apply]
  change ExteriorAlgebra.ιMulti R I.card (fun j => b (I.orderEmbOfFin rfl j)) = _
  rw [ExteriorAlgebra.ιMulti_apply,
    List.ofFn_comp' (I.orderEmbOfFin rfl) (fun i => ExteriorAlgebra.ι R (b i))]
  have hsort : List.ofFn (I.orderEmbOfFin rfl) = I.sort := by
    rw [List.ofFn_eq_map]
    exact Finset.listMap_orderEmbOfFin_finRange I rfl
  rw [hsort]

theorem basis_eq_sorted_prod (I : Finset ℕ) :
    basis R I = (I.sort.map (generator R)).prod := by
  change (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ExteriorAlgebra I =
    (I.sort.map fun i => ExteriorAlgebra.ι R (Finsupp.single i 1)).prod
  simpa only [Finsupp.coe_basisSingleOne] using
    exteriorBasis_eq_sorted_prod R
      (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)) I

theorem basis_mul_of_not_disjoint {I J : Finset ℕ} (h : ¬Disjoint I J) :
    basis R I * basis R J = 0 := by
  exact ExteriorAlgebra.basis_mul_of_not_disjoint
    (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R))
    (Set.powersetCard.ofCard (s := I) rfl) (Set.powersetCard.ofCard (s := J) rfl) h

theorem basis_mul_of_disjoint {I J : Finset ℕ} (h : Disjoint I J) :
    ∃ ε : ℤˣ, basis R I * basis R J = ε • basis R (I ∪ J) := by
  have hd : Disjoint
      (Set.powersetCard.ofCard (s := I) rfl).val
      (Set.powersetCard.ofCard (s := J) rfl).val := h
  refine ⟨(Set.powersetCard.permOfDisjoint hd).sign, ?_⟩
  simpa only [basis, Set.powersetCard.coe_disjUnion, Finset.disjUnion_eq_union,
    Set.powersetCard.val_ofCard] using
    ExteriorAlgebra.basis_mul_of_disjoint
      (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R))
      (Set.powersetCard.ofCard (s := I) rfl)
      (Set.powersetCard.ofCard (s := J) rfl) hd

theorem create_basis_of_mem {i : ℕ} {I : Finset ℕ} (hi : i ∈ I) :
    create R i (basis R I) = 0 := by
  rw [create_apply, ← basis_singleton]
  exact basis_mul_of_not_disjoint R (by simpa using hi)

theorem create_basis_of_not_mem {i : ℕ} {I : Finset ℕ} (hi : i ∉ I) :
    ∃ ε : ℤˣ, create R i (basis R I) = ε • basis R (insert i I) := by
  obtain ⟨ε, hε⟩ := basis_mul_of_disjoint R
    (I := {i}) (J := I) (by simpa using hi)
  exact ⟨ε, by simpa only [basis_singleton, create_apply, Finset.singleton_union] using hε⟩

theorem contract_basis_of_not_mem {i : ℕ} {I : Finset ℕ} (hi : i ∉ I) :
    contract R i (basis R I) = 0 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j I hj ih =>
    have hiI : i ∉ I := fun h => hi (Finset.mem_insert_of_mem h)
    have hij : i ≠ j := by
      intro h
      apply hi
      simp [h]
    obtain ⟨ε, hε⟩ := create_basis_of_not_mem R hj
    have hb : basis R (insert j I) = ε⁻¹ • create R j (basis R I) := by
      rw [hε]
      exact (inv_smul_smul ε (basis R (insert j I))).symm
    rw [hb, Units.smul_def, map_zsmul, contract_create, ite_eq_right hij, ih hiI]
    simp

theorem contract_basis_of_mem {i : ℕ} {I : Finset ℕ} (hi : i ∈ I) :
    ∃ ε : ℤˣ, contract R i (basis R I) = ε • basis R (I.erase i) := by
  obtain ⟨ε, hε⟩ := create_basis_of_not_mem R (Finset.notMem_erase i I)
  have hb : basis R I = ε⁻¹ • create R i (basis R (I.erase i)) := by
    rw [hε, Finset.insert_erase hi]
    exact (inv_smul_smul ε (basis R I)).symm
  refine ⟨ε⁻¹, ?_⟩
  rw [hb, Units.smul_def, map_zsmul, contract_create]
  simp [contract_basis_of_not_mem R (Finset.notMem_erase i I), Units.smul_def]

end Lemmata.FockCircuits.Fock
end

-- ORIGINAL MODULE Lemmata.FockCircuits.Partition
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits

def fullCutoff (H : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (H + 1)).powerset.filter fun I => doubledEnergy I ≤ 2 * H

@[simp] theorem mem_fullCutoff {H : ℕ} {I : Finset ℕ} :
    I ∈ fullCutoff H ↔ doubledEnergy I ≤ 2 * H := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, h⟩
    intro i hi
    have hb := Finset.single_le_sum (f := fun j : ℕ => 2 * j + 1)
      (fun j _ => Nat.zero_le _) hi
    change 2 * i + 1 ≤ doubledEnergy I at hb
    exact Finset.mem_range.mpr (by omega)


def partitionSlice (k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range k).powerset.filter fun I => doubledEnergy I = k

def partitionDimension (k : ℕ) : ℕ := (partitionSlice k).card

def stateCount (H : ℕ) : ℕ := (fullCutoff H).card

theorem stateCount_mono : Monotone stateCount := by
  intro H K hHK
  apply Finset.card_le_card
  intro I hI
  apply mem_fullCutoff.mpr
  have h := mem_fullCutoff.mp hI
  omega

@[simp] theorem partitionDimension_zero : partitionDimension 0 = 1 := by
  rfl

@[simp] theorem mem_partitionSlice {k : ℕ} {I : Finset ℕ} :
    I ∈ partitionSlice k ↔ doubledEnergy I = k := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, h⟩
    intro i hi
    have hb := Finset.single_le_sum (f := fun j : ℕ => 2 * j + 1)
      (fun j _ => Nat.zero_le _) hi
    change 2 * i + 1 ≤ doubledEnergy I at hb
    exact Finset.mem_range.mpr (by omega)

noncomputable def partitionProduct (M : ℕ) (t : ℝ) : ℝ :=
  ∏ i ∈ Finset.range M, (1 + Real.exp (-t * (2 * i + 1 : ℕ)))

theorem partitionProduct_expansion (M : ℕ) (t : ℝ) :
    partitionProduct M t =
      ∑ I ∈ (Finset.range M).powerset, Real.exp (-t * doubledEnergy I) := by
  unfold partitionProduct
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro I hI
  rw [← Real.exp_sum]
  congr 1
  simp [doubledEnergy, Finset.mul_sum]

theorem card_fullCutoff_eq_sum (H : ℕ) :
    (fullCutoff H).card = ∑ k ∈ Finset.range (2 * H + 1), partitionDimension k := by
  have heq : fullCutoff H =
      (Finset.range (2 * H + 1)).biUnion partitionSlice := by
    ext I
    simp only [mem_fullCutoff, Finset.mem_biUnion, Finset.mem_range,
      mem_partitionSlice]
    constructor
    · intro hI
      exact ⟨doubledEnergy I, by omega, rfl⟩
    · rintro ⟨k, hk, hI⟩
      omega
  rw [heq]
  apply Finset.card_biUnion
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro I hIa hIb
  exact hab ((mem_partitionSlice.mp hIa).symm.trans (mem_partitionSlice.mp hIb))

theorem exists_large_partitionSlice (H n : ℕ) (hH : 0 < H)
    (hcapacity : 2 * H * n ≤ stateCount H - 1) :
    ∃ W ∈ Finset.Icc 1 (2 * H), n ≤ partitionDimension W := by
  let s := (fullCutoff H).erase ∅
  let t := Finset.Icc 1 (2 * H)
  have hmap : ∀ I ∈ s, doubledEnergy I ∈ t := by
    intro I hI
    obtain ⟨hne, hI⟩ := Finset.mem_erase.mp hI
    have hbound := mem_fullCutoff.mp hI
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hpos := Finset.single_le_sum (f := fun j : ℕ => 2 * j + 1)
      (fun j _ => Nat.zero_le _) hi
    change 2 * i + 1 ≤ doubledEnergy I at hpos
    exact Finset.mem_Icc.mpr ⟨by omega, hbound⟩
  have ht : t.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hempty : ∅ ∈ fullCutoff H := by simp [doubledEnergy]
  have hcard : t.card * n ≤ s.card := by
    simpa only [t, s, Nat.card_Icc, Nat.add_sub_cancel,
      Finset.card_erase_of_mem hempty, stateCount] using hcapacity
  obtain ⟨W, hW, hn⟩ :=
    Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmap ht hcard
  refine ⟨W, hW, hn.trans ?_⟩
  apply Finset.card_le_card
  intro I hI
  exact mem_partitionSlice.mpr (Finset.mem_filter.mp hI).2

theorem exists_homogeneous_family (H n : ℕ) (hH : 0 < H)
    (hcapacity : 2 * H * n ≤ stateCount H - 1) :
    ∃ (W : ℕ) (S : Finset (Finset ℕ)),
      0 < W ∧ W ≤ 2 * H ∧ S.card = n ∧ ∀ I ∈ S, doubledEnergy I = W := by
  obtain ⟨W, hW, hn⟩ := exists_large_partitionSlice H n hH hcapacity
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hn
  refine ⟨W, S, (Finset.mem_Icc.mp hW).1, (Finset.mem_Icc.mp hW).2,
    hcard, ?_⟩
  intro I hI
  exact mem_partitionSlice.mp (hS hI)

end Lemmata.FockCircuits
end

-- ORIGINAL MODULE Lemmata.FockCircuits.Pascal
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits

theorem choose_convolution (m k : ℕ) :
    (∑ j ∈ Finset.range (m + 1), m.choose j * k.choose j) =
      (m + k).choose m := by
  symm
  calc
    (m + k).choose m = (k + m).choose m := by rw [Nat.add_comm m k]
    _ = ∑ j ∈ Finset.range (m + 1), k.choose j * m.choose (m - j) := by
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    _ = ∑ j ∈ Finset.range (m + 1), m.choose j * k.choose j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [Nat.choose_symm hjm, Nat.mul_comm]

def positiveCoefficient (m k : ℕ) : ℤ := k.choose m

def negativeCoefficient (m k : ℕ) : ℤ :=
  (-1 : ℤ) ^ m * ((k + m).choose m : ℤ)

def pascalCoefficient (m j : ℕ) : ℤ :=
  (-1 : ℤ) ^ m * (m.choose j : ℤ)

theorem pascal_convolution (m k : ℕ) :
    (∑ j ∈ Finset.range (m + 1),
      pascalCoefficient m j * positiveCoefficient j k) =
        negativeCoefficient m k := by
  have hc :
      (∑ j ∈ Finset.range (m + 1), (m.choose j : ℤ) * (k.choose j : ℤ)) =
        ((m + k).choose m : ℤ) := by
    exact_mod_cast choose_convolution m k
  unfold pascalCoefficient positiveCoefficient negativeCoefficient
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, hc, Nat.add_comm m k]

namespace Fock

variable (R : Type*) [CommRing R]

noncomputable def polynomialReflection : Polynomial R ≃ₐ[R] Polynomial R :=
  Polynomial.algEquivOfCompEqX (-(Polynomial.X + 1)) (-(Polynomial.X + 1))
    (by simp) (by simp)

@[simp] theorem polynomialReflection_pow (m : ℕ) :
    polynomialReflection R (Polynomial.X ^ m) = (-(Polynomial.X + 1)) ^ m := by
  simp [polynomialReflection]

theorem polynomialReflection_coeff (m j : ℕ) :
    (polynomialReflection R (Polynomial.X ^ m)).coeff j =
      (-1 : R) ^ m * (m.choose j : R) := by
  rw [polynomialReflection_pow, neg_eq_neg_one_mul, mul_pow]
  have hc : (-1 : Polynomial R) ^ m = Polynomial.C ((-1 : R) ^ m) := by simp
  rw [hc, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_one_pow]

noncomputable def polynomialCoordinates : OneParticle R ≃ₗ[R] Polynomial R :=
  (Polynomial.basisMonomials R).repr.symm

noncomputable def pascal : OneParticle R ≃ₗ[R] OneParticle R :=
  (polynomialCoordinates R).trans
    ((polynomialReflection R).toLinearEquiv.trans (polynomialCoordinates R).symm)

@[simp] theorem pascal_symm : (pascal R).symm = pascal R := by
  ext v
  rfl

@[simp] theorem polynomialCoordinates_single (m : ℕ) :
    polynomialCoordinates R (Finsupp.single m 1) = Polynomial.X ^ m := by
  simp [polynomialCoordinates, Polynomial.coe_basisMonomials,
    Polynomial.monomial_one_right_eq_X_pow]

@[simp] theorem polynomialCoordinates_coeff (v : OneParticle R) (j : ℕ) :
    (polynomialCoordinates R v).coeff j = v j := by
  rfl

theorem pascal_single_coordinates (m j : ℕ) :
    (polynomialCoordinates R (pascal R (Finsupp.single m 1))).coeff j =
      (-1 : R) ^ m * (m.choose j : R) := by
  simp only [pascal, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    AlgEquiv.toLinearEquiv_apply, polynomialCoordinates_single]
  exact polynomialReflection_coeff R m j

theorem pascal_single_apply (m j : ℕ) :
    pascal R (Finsupp.single m 1) j =
      (-1 : R) ^ m * (m.choose j : R) := by
  simpa only [polynomialCoordinates_coeff] using pascal_single_coordinates R m j

theorem pascal_single_eq_zero_of_lt {m j : ℕ} (hmj : m < j) :
    pascal R (Finsupp.single m 1) j = 0 := by
  rw [pascal_single_apply, Nat.choose_eq_zero_of_lt hmj, Nat.cast_zero, mul_zero]

theorem pascal_single_sum (m : ℕ) :
    pascal R (Finsupp.single m 1) =
      ∑ j ∈ Finset.range (m + 1), (pascalCoefficient m j : R) • Finsupp.single j 1 := by
  ext k
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hk : k < m + 1
  · simp [Finset.mem_range.mpr hk, pascal_single_apply, pascalCoefficient]
  · have hmk : m < k := by omega
    rw [pascal_single_eq_zero_of_lt R hmk]
    simp [hk]

noncomputable def pascalExterior : Fock R →ₐ[R] Fock R :=
  ExteriorAlgebra.map (pascal R).toLinearMap

noncomputable def pascalExteriorInverse : Fock R →ₐ[R] Fock R :=
  ExteriorAlgebra.map (pascal R).symm.toLinearMap

@[simp] theorem pascalExteriorInverse_eq : pascalExteriorInverse R = pascalExterior R := by
  rw [pascalExteriorInverse, pascal_symm]
  rfl

@[simp] theorem pascalExterior_inverse (x : Fock R) :
    pascalExterior R (pascalExteriorInverse R x) = x := by
  have h : (pascalExterior R).comp (pascalExteriorInverse R) = AlgHom.id R (Fock R) := by
    rw [pascalExterior, pascalExteriorInverse, ExteriorAlgebra.map_comp_map]
    have hi : (pascal R).toLinearMap.comp (pascal R).symm.toLinearMap =
        LinearMap.id := by
      apply LinearMap.ext
      intro v
      exact (pascal R).apply_symm_apply v
    rw [hi, ExteriorAlgebra.map_id]
  exact AlgHom.congr_fun h x

@[simp] theorem pascalExteriorInverse_apply (x : Fock R) :
    pascalExteriorInverse R (pascalExterior R x) = x := by
  have h : (pascalExteriorInverse R).comp (pascalExterior R) = AlgHom.id R (Fock R) := by
    rw [pascalExterior, pascalExteriorInverse, ExteriorAlgebra.map_comp_map]
    have hi : (pascal R).symm.toLinearMap.comp (pascal R).toLinearMap =
        LinearMap.id := by
      apply LinearMap.ext
      intro v
      exact (pascal R).symm_apply_apply v
    rw [hi, ExteriorAlgebra.map_id]
  exact AlgHom.congr_fun h x

theorem exterior_orientation
    (A B : OneParticle R →ₗ[R] OneParticle R) (v : Fock R) :
    ExteriorAlgebra.map (A + B.comp (pascal R).toLinearMap) v =
      ExteriorAlgebra.map (A.comp (pascal R).symm.toLinearMap + B)
        (pascalExterior R v) := by
  have h : (A.comp (pascal R).symm.toLinearMap + B).comp
        (pascal R).toLinearMap = A + B.comp (pascal R).toLinearMap := by
    ext x i
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  rw [pascalExterior, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, h]

end Fock

end Lemmata.FockCircuits
end

-- ORIGINAL MODULE Lemmata.FockCircuits.Compiler
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits

universe u v

section OrderedProducts

variable {A : Type u} [Semiring A]
variable {ρ : Type*} {ι : Type*} {κ : Type*}
variable [Fintype ρ] [Fintype ι] [Fintype κ]

def orderedAssembly (a b c d : Matrix ρ ι A) (y u : Matrix ι κ A) : A :=
  ∑ l, ∑ q,
    ((((a * y).transpose * b) q l +
      (c.transpose * (y.transpose * d.transpose).transpose) l q) * u l q)

omit [Fintype κ] in
theorem firstProduct_expansion (a b : Matrix ρ ι A) (y : Matrix ι κ A)
    (q : κ) (l : ι) :
    ((a * y).transpose * b) q l =
      ∑ r, ∑ j, a r j * y j q * b r l := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]

omit [Fintype κ] in
theorem secondProduct_expansion (c d : Matrix ρ ι A) (y : Matrix ι κ A)
    (l : ι) (q : κ) :
    (c.transpose * (y.transpose * d.transpose).transpose) l q =
      ∑ r, ∑ j, c r l * y j q * d r j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]

theorem orderedAssembly_expansion (a b c d : Matrix ρ ι A)
    (y u : Matrix ι κ A) :
    orderedAssembly a b c d y u =
      ∑ l, ∑ q,
        ((∑ r, ∑ j, a r j * y j q * b r l * u l q) +
         (∑ r, ∑ j, c r l * y j q * d r j * u l q)) := by
  simp only [orderedAssembly, firstProduct_expansion, secondProduct_expansion,
    add_mul, Finset.sum_mul]

end OrderedProducts

section Coefficients

variable {R : Type u} [CommSemiring R] {A : Type v} [Semiring A] [Algebra R A]
variable {I : Type*} {J : Type*} [Fintype I] [Fintype J]

def colouredCrossing (x v : I → A) (y u : J → A) : A :=
  ∑ i, ∑ j, x i * y j * v i * u j

theorem contract_crossing_coefficients [DecidableEq I] [DecidableEq J]
    (coeff : I → J → I → J → R)
    (h : ∀ i j k l, coeff i j k l = if i = k then (if j = l then 1 else 0) else 0)
    (x v : I → A) (y u : J → A) :
    (∑ i, ∑ j, ∑ k, ∑ l,
      coeff i j k l • (x i * y j * v k * u l)) =
        colouredCrossing x v y u := by
  simp [h, colouredCrossing]

def coefficientRows {ρ : Type*} (a : ρ → I → J → R) (x : I → A) :
    Matrix ρ J A :=
  fun r j => ∑ i, a r i j • x i

omit [Fintype J] in
theorem coefficientRows_middle {ρ : Type*} (a b : ρ → I → J → R)
    (x v : I → A) (y : A) (r : ρ) (j l : J) :
    coefficientRows a x r j * y * coefficientRows b v r l =
      ∑ i, ∑ k, (a r i j * b r k l) • (x i * y * v k) := by
  simp only [coefficientRows, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_comm]

private theorem sum_move_first {ρ B C D : Type*}
    [Fintype ρ] [Fintype B] [Fintype C] [Fintype D]
    (f : ρ → B → C → D → A) :
    (∑ r, ∑ b, ∑ c, ∑ d, f r b c d) =
      ∑ b, ∑ c, ∑ d, ∑ r, f r b c d := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.sum_comm]

theorem directAssembly_coefficient_expansion {ρ K : Type*}
    [Fintype ρ] [Fintype K]
    (a b c d : ρ → I → J → R) (x v : I → A) (y : Matrix J K A)
    (l : J) (q : K) :
    (((coefficientRows a x * y).transpose * coefficientRows b v) q l +
      ((coefficientRows c x).transpose *
        (y.transpose * (coefficientRows d v).transpose).transpose) l q) =
      ∑ i, ∑ j, ∑ k,
        ((∑ r, a r i j * b r k l) + (∑ r, c r i l * d r k j)) •
          (x i * y j q * v k) := by
  simp only [firstProduct_expansion, secondProduct_expansion,
    coefficientRows_middle]
  have hab :
      (∑ r, ∑ j, ∑ i, ∑ k,
        (a r i j * b r k l) • (x i * y j q * v k)) =
        ∑ i, ∑ j, ∑ k, ∑ r,
          (a r i j * b r k l) • (x i * y j q * v k) := by
    rw [sum_move_first]
    exact Finset.sum_comm
  have hcd :
      (∑ r, ∑ j, ∑ i, ∑ k,
        (c r i l * d r k j) • (x i * y j q * v k)) =
        ∑ i, ∑ j, ∑ k, ∑ r,
          (c r i l * d r k j) • (x i * y j q * v k) := by
    rw [sum_move_first]
    exact Finset.sum_comm
  rw [hab, hcd]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_smul, ← add_smul]

def batchedCrossing {K : Type*} [Fintype K] (x v : I → A)
    (y u : Matrix J K A) : A :=
  ∑ i, ∑ j, ∑ q, x i * y j q * v i * u j q

theorem directAssembly_eq_crossing {ρ K : Type*}
    [Fintype ρ] [Fintype K] [DecidableEq I] [DecidableEq J]
    (a b c d : ρ → I → J → R)
    (h : ∀ i j k l,
      (∑ r, a r i j * b r k l) + (∑ r, c r i l * d r k j) =
        if i = k then (if j = l then 1 else 0) else 0)
    (x v : I → A) (y u : Matrix J K A) :
    orderedAssembly (coefficientRows a x) (coefficientRows b v)
      (coefficientRows c x) (coefficientRows d v) y u =
        batchedCrossing x v y u := by
  have hz (l : J) (q : K) :
      (((coefficientRows a x * y).transpose * coefficientRows b v) q l +
        ((coefficientRows c x).transpose *
          (y.transpose * (coefficientRows d v).transpose).transpose) l q) =
        ∑ i, x i * y l q * v i := by
    rw [directAssembly_coefficient_expansion]
    simp [h]
  simp only [orderedAssembly, hz, Finset.sum_mul]
  change (∑ l, ∑ q, ∑ i, x i * y l q * v i * u l q) =
    ∑ i, ∑ l, ∑ q, x i * y l q * v i * u l q
  calc
    _ = ∑ l, ∑ i, ∑ q, x i * y l q * v i * u l q := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

end Coefficients

/-- An exact shared DAG certificate for an ordered generic matrix product. -/
structure OrderedMatrixAlgorithm (R : Type*) [CommSemiring R]
    (L : Type*) (M : Type*) (N : Type*) [Fintype M] where
  circuit : CircuitFamily R ((L × M) ⊕ (M × N)) (L × N)
  correct : ∀ l n, circuit.polynomial (l, n) =
    ∑ m, FreeAlgebra.ι R (Sum.inl (l, m)) * FreeAlgebra.ι R (Sum.inr (m, n))

namespace OrderedMatrixAlgorithm

variable {R : Type*} [CommSemiring R]
variable {L : Type*} {M : Type*} {N : Type*} [Fintype M]

def size (a : OrderedMatrixAlgorithm R L M N) : ℕ := a.circuit.size

theorem eval_correct (a : OrderedMatrixAlgorithm R L M N)
    {A : Type*} [Semiring A] [Algebra R A] (left : Matrix L M A)
    (right : Matrix M N A) (l : L) (n : N) :
    a.circuit.eval (algebraMap R A)
      (Sum.elim (fun p => left p.1 p.2) (fun p => right p.1 p.2)) (l, n) =
        (left * right) l n := by
  rw [← CircuitFamily.polynomial_lift, a.correct]
  simp [Matrix.mul_apply]

def run {X : Type*} (a : OrderedMatrixAlgorithm R L M N)
    (bank : CircuitFamily R X ((L × M) ⊕ (M × N))) :
    CircuitFamily R X (L × N) :=
  bank.substitute a.circuit

@[simp] theorem size_run {X : Type*} (a : OrderedMatrixAlgorithm R L M N)
    (bank : CircuitFamily R X ((L × M) ⊕ (M × N))) :
    (a.run bank).size = bank.size + a.size :=
  CircuitFamily.size_substitute bank a.circuit

theorem polynomial_run {X : Type*} (a : OrderedMatrixAlgorithm R L M N)
    (bank : CircuitFamily R X ((L × M) ⊕ (M × N))) (l : L) (n : N) :
    (a.run bank).polynomial (l, n) =
      ∑ m, bank.polynomial (Sum.inl (l, m)) * bank.polynomial (Sum.inr (m, n)) := by
  rw [run, CircuitFamily.polynomial_substitute, a.correct]
  simp

theorem polynomial_run_eq_mul {X : Type*} (a : OrderedMatrixAlgorithm R L M N)
    (bank : CircuitFamily R X ((L × M) ⊕ (M × N))) (l : L) (n : N) :
    (a.run bank).polynomial (l, n) =
      (Matrix.of (fun l m => bank.polynomial (Sum.inl (l, m))) *
        Matrix.of (fun m n => bank.polynomial (Sum.inr (m, n)))) l n := by
  exact a.polynomial_run bank l n

def appendUsing {X O : Type*} (a : OrderedMatrixAlgorithm R L M N)
    (bank : CircuitFamily R X O) (inputs : ((L × M) ⊕ (M × N)) → O) :
    CircuitFamily R X (O ⊕ (L × N)) :=
  bank.extendUsing inputs a.circuit

@[simp] theorem size_appendUsing {X O : Type*} (a : OrderedMatrixAlgorithm R L M N)
    (bank : CircuitFamily R X O) (inputs : ((L × M) ⊕ (M × N)) → O) :
    (a.appendUsing bank inputs).size = bank.size + a.size :=
  CircuitFamily.size_extendUsing bank inputs a.circuit

@[simp] theorem polynomial_appendUsing_old {X O : Type*}
    (a : OrderedMatrixAlgorithm R L M N) (bank : CircuitFamily R X O)
    (inputs : ((L × M) ⊕ (M × N)) → O) (o : O) :
    (a.appendUsing bank inputs).polynomial (Sum.inl o) = bank.polynomial o :=
  CircuitFamily.polynomial_extendUsing_inl bank inputs a.circuit o

theorem polynomial_appendUsing_new {X O : Type*}
    (a : OrderedMatrixAlgorithm R L M N) (bank : CircuitFamily R X O)
    (inputs : ((L × M) ⊕ (M × N)) → O) (l : L) (n : N) :
    (a.appendUsing bank inputs).polynomial (Sum.inr (l, n)) =
      ∑ m, bank.polynomial (inputs (Sum.inl (l, m))) *
        bank.polynomial (inputs (Sum.inr (m, n))) := by
  rw [appendUsing, CircuitFamily.polynomial_extendUsing_inr, a.correct]
  simp

end OrderedMatrixAlgorithm

namespace FourProducts

variable {R X O ρ J K : Type*} [CommSemiring R]
variable [Fintype ρ] [Fintype J]

def build (bank : CircuitFamily R X O)
    (sa sb sc sd : ρ × J → O) (sy : J × K → O)
    (p : OrderedMatrixAlgorithm R ρ J K)
    (q : OrderedMatrixAlgorithm R K J ρ)
    (zp : OrderedMatrixAlgorithm R K ρ J)
    (zm : OrderedMatrixAlgorithm R J ρ K) :
    CircuitFamily R X (Bool × (J × K)) :=
  let c1 := p.appendUsing bank (Sum.elim sa sy)
  let c2 := q.appendUsing c1 (Sum.elim
    (fun v => Sum.inl (sy (v.2, v.1)))
    (fun v => Sum.inl (sd (v.2, v.1))))
  let c3 := zp.appendUsing c2 (Sum.elim
    (fun v => Sum.inl (Sum.inr (v.2, v.1)))
    (fun v => Sum.inl (Sum.inl (sb v))))
  let c4 := zm.appendUsing c3 (Sum.elim
    (fun v => Sum.inl (Sum.inl (Sum.inl (sc (v.2, v.1)))))
    (fun v => Sum.inl (Sum.inr (v.2, v.1))))
  c4.reindexOutputs (fun v =>
    if v.1 then Sum.inl (Sum.inr (v.2.2, v.2.1)) else Sum.inr v.2)

theorem size_build (bank : CircuitFamily R X O)
    (sa sb sc sd : ρ × J → O) (sy : J × K → O)
    (p : OrderedMatrixAlgorithm R ρ J K)
    (q : OrderedMatrixAlgorithm R K J ρ)
    (zp : OrderedMatrixAlgorithm R K ρ J)
    (zm : OrderedMatrixAlgorithm R J ρ K) :
    (build bank sa sb sc sd sy p q zp zm).size =
      bank.size + p.size + q.size + zp.size + zm.size := by
  simp only [build, CircuitFamily.size_reindexOutputs,
    OrderedMatrixAlgorithm.size_appendUsing]

theorem polynomial_build_true (bank : CircuitFamily R X O)
    (sa sb sc sd : ρ × J → O) (sy : J × K → O)
    (p : OrderedMatrixAlgorithm R ρ J K)
    (q : OrderedMatrixAlgorithm R K J ρ)
    (zp : OrderedMatrixAlgorithm R K ρ J)
    (zm : OrderedMatrixAlgorithm R J ρ K) (l : J) (t : K) :
    (build bank sa sb sc sd sy p q zp zm).polynomial (true, (l, t)) =
      ∑ r, (∑ j, bank.polynomial (sa (r, j)) * bank.polynomial (sy (j, t))) *
        bank.polynomial (sb (r, l)) := by
  simp [build, OrderedMatrixAlgorithm.polynomial_appendUsing_new]

theorem polynomial_build_false (bank : CircuitFamily R X O)
    (sa sb sc sd : ρ × J → O) (sy : J × K → O)
    (p : OrderedMatrixAlgorithm R ρ J K)
    (q : OrderedMatrixAlgorithm R K J ρ)
    (zp : OrderedMatrixAlgorithm R K ρ J)
    (zm : OrderedMatrixAlgorithm R J ρ K) (l : J) (t : K) :
    (build bank sa sb sc sd sy p q zp zm).polynomial (false, (l, t)) =
      ∑ r, bank.polynomial (sc (r, l)) *
        (∑ j, bank.polynomial (sy (j, t)) * bank.polynomial (sd (r, j))) := by
  simp [build, OrderedMatrixAlgorithm.polynomial_appendUsing_new]

end FourProducts

namespace Assembly

variable {R X O : Type*}

structure State (R X O : Type*) where
  nodes : ℕ
  circuit : Circuit R X nodes
  bank : Bool → O → Fin nodes
  total : Fin nodes

def initial [Zero R] (c : CircuitFamily R X (Bool × O)) : State R X O where
  nodes := c.nodeCount + 1
  circuit := c.circuit.snoc (.scalar 0)
  bank := fun b o => (c.output (b, o)).castSucc
  total := Fin.last c.nodeCount

def step (s : State R X O) (u : O → X) (o : O) : State R X O where
  nodes := s.nodes + 4
  circuit :=
    (((s.circuit.snoc (.add (s.bank true o) (s.bank false o))).snoc (.input (u o))).snoc
      (.mul (Fin.last s.nodes).castSucc (Fin.last (s.nodes + 1)))).snoc
      (.add (Fin.castAdd 3 s.total) (Fin.last (s.nodes + 2)))
  bank := fun b p => Fin.castAdd 4 (s.bank b p)
  total := Fin.last (s.nodes + 3)

def bankValue {A : Type*} [Add A] [Mul A] (s : State R X O)
    (r : R → A) (x : X → A) (b : Bool) (o : O) : A :=
  s.circuit.eval r x (s.bank b o)

def totalValue {A : Type*} [Add A] [Mul A] (s : State R X O)
    (r : R → A) (x : X → A) : A :=
  s.circuit.eval r x s.total

private theorem castAdd_one {n : ℕ} (i : Fin n) :
    Fin.castAdd 1 i = i.castSucc := rfl

private theorem bankValue_step {A : Type*} [Add A] [Mul A]
    (s : State R X O) (u : O → X) (o p : O) (r : R → A) (x : X → A) (b : Bool) :
    bankValue (step s u o) r x b p = bankValue s r x b p := by
  simp [bankValue, step, Circuit.eval, Fin.snoc_castAdd, castAdd_one]

private theorem totalValue_step {A : Type*} [Add A] [Mul A]
    (s : State R X O) (u : O → X) (o : O) (r : R → A) (x : X → A) :
    totalValue (step s u o) r x =
      totalValue s r x + (bankValue s r x true o + bankValue s r x false o) * x (u o) := by
  simp [totalValue, bankValue, step, Circuit.eval, Gate.eval, Fin.snoc_castAdd, castAdd_one]

private theorem size_step (s : State R X O) (u : O → X) (o : O) :
    (step s u o).circuit.size = s.circuit.size + 3 := by
  simp [step, Circuit.size_snoc, Gate.cost, Nat.add_assoc]

def fold (s : State R X O) (u : O → X) : List O → State R X O
  | [] => s
  | o :: os => fold (step s u o) u os

private theorem bankValue_fold {A : Type*} [Add A] [Mul A]
    (s : State R X O) (u : O → X) (os : List O)
    (r : R → A) (x : X → A) (b : Bool) (o : O) :
    bankValue (fold s u os) r x b o = bankValue s r x b o := by
  induction os generalizing s with
  | nil => rfl
  | cons p ps ih => simp only [fold, ih, bankValue_step]

private theorem size_fold (s : State R X O) (u : O → X) (os : List O) :
    (fold s u os).circuit.size = s.circuit.size + 3 * os.length := by
  induction os generalizing s with
  | nil => simp [fold]
  | cons o os ih =>
      simp [fold, ih, size_step, Nat.mul_succ, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm]

private theorem totalValue_fold {A : Type*} [Semiring A]
    (s : State R X O) (u : O → X) (os : List O) (r : R → A) (x : X → A) :
    totalValue (fold s u os) r x =
      totalValue s r x +
        (os.map fun o => (bankValue s r x true o + bankValue s r x false o) * x (u o)).sum := by
  induction os generalizing s with
  | nil => simp [fold]
  | cons o os ih =>
      simp only [fold, ih, totalValue_step, bankValue_step, List.map_cons, List.sum_cons]
      rw [add_assoc]

noncomputable def finish [Zero R] [Fintype O]
    (c : CircuitFamily R X (Bool × O)) (u : O → X) : CircuitFamily R X PUnit := by
  classical
  let s := fold (initial c) u (Finset.univ.toList)
  exact ⟨s.nodes, s.circuit, fun _ => s.total⟩

theorem size_finish [Zero R] [Fintype O]
    (c : CircuitFamily R X (Bool × O)) (u : O → X) :
    (finish c u).size = c.size + 3 * Fintype.card O := by
  classical
  simp [finish, CircuitFamily.size, size_fold, initial, Circuit.size_snoc, Gate.cost]

theorem eval_finish [CommSemiring R] {A : Type*} [Semiring A] [Fintype O]
    (c : CircuitFamily R X (Bool × O)) (u : O → X) (r : R →+* A) (x : X → A) :
    (finish c u).eval r x PUnit.unit =
      ∑ o, (c.eval r x (true, o) + c.eval r x (false, o)) * x (u o) := by
  classical
  change totalValue (fold (initial c) u Finset.univ.toList) r x = _
  rw [totalValue_fold]
  simp [totalValue, bankValue, initial, Gate.eval,
    CircuitFamily.eval, Finset.sum_map_toList]

theorem polynomial_finish [CommSemiring R] [Fintype O]
    (c : CircuitFamily R X (Bool × O)) (u : O → X) :
    (finish c u).polynomial PUnit.unit =
      ∑ o, (c.polynomial (true, o) + c.polynomial (false, o)) *
        FreeAlgebra.ι R (u o) :=
  eval_finish c u (algebraMap R (FreeAlgebra R X)) (FreeAlgebra.ι R)

theorem polynomial_finish_eq_orderedAssembly [CommSemiring R]
    {ρ : Type*} {J : Type*} {K : Type*} [Fintype ρ] [Fintype J] [Fintype K]
    (g : CircuitFamily R X (Bool × (J × K)))
    (a b c d : Matrix ρ J (FreeAlgebra R X)) (y u : Matrix J K X)
    (hplus : ∀ l q, g.polynomial (true, (l, q)) =
      ((a * Matrix.of (fun j q => FreeAlgebra.ι R (y j q))).transpose * b) q l)
    (hminus : ∀ l q, g.polynomial (false, (l, q)) =
      (c.transpose *
        ((Matrix.of (fun j q => FreeAlgebra.ι R (y j q))).transpose * d.transpose).transpose) l q) :
    (finish g (fun p => u p.1 p.2)).polynomial PUnit.unit =
      orderedAssembly a b c d
        (Matrix.of (fun j q => FreeAlgebra.ι R (y j q)))
        (Matrix.of (fun j q => FreeAlgebra.ι R (u j q))) := by
  rw [polynomial_finish]
  simp only [Fintype.sum_prod_type, hplus, hminus, orderedAssembly, Matrix.of_apply]

theorem size_finish_matrix [Zero R]
    {J : Type*} {K : Type*} [Fintype J] [Fintype K]
    (g : CircuitFamily R X (Bool × (J × K))) (u : Matrix J K X) :
    (finish g (fun p => u p.1 p.2)).size =
      g.size + 3 * (Fintype.card J * Fintype.card K) := by
  rw [size_finish, Fintype.card_prod]

noncomputable def compile [CommSemiring R]
    {ρ J K : Type*} [Fintype ρ] [Fintype J] [Fintype K]
    (bank : CircuitFamily R X O)
    (sa sb sc sd : ρ × J → O) (sy : J × K → O) (u : J × K → X)
    (p : OrderedMatrixAlgorithm R ρ J K)
    (q : OrderedMatrixAlgorithm R K J ρ)
    (zp : OrderedMatrixAlgorithm R K ρ J)
    (zm : OrderedMatrixAlgorithm R J ρ K) : CircuitFamily R X PUnit :=
  finish (FourProducts.build bank sa sb sc sd sy p q zp zm) u

theorem size_compile [CommSemiring R]
    {ρ J K : Type*} [Fintype ρ] [Fintype J] [Fintype K]
    (bank : CircuitFamily R X O)
    (sa sb sc sd : ρ × J → O) (sy : J × K → O) (u : J × K → X)
    (p : OrderedMatrixAlgorithm R ρ J K)
    (q : OrderedMatrixAlgorithm R K J ρ)
    (zp : OrderedMatrixAlgorithm R K ρ J)
    (zm : OrderedMatrixAlgorithm R J ρ K) :
    (compile bank sa sb sc sd sy u p q zp zm).size =
      bank.size + p.size + q.size + zp.size + zm.size +
        3 * (Fintype.card J * Fintype.card K) := by
  simp only [compile, size_finish, FourProducts.size_build, Fintype.card_prod]

theorem polynomial_compile_eq_orderedAssembly [CommSemiring R]
    {ρ J K : Type*} [Fintype ρ] [Fintype J] [Fintype K]
    (bank : CircuitFamily R X O)
    (sa sb sc sd : ρ × J → O) (sy : J × K → O) (y u : Matrix J K X)
    (hy : ∀ j t, bank.polynomial (sy (j, t)) = FreeAlgebra.ι R (y j t))
    (p : OrderedMatrixAlgorithm R ρ J K)
    (q : OrderedMatrixAlgorithm R K J ρ)
    (zp : OrderedMatrixAlgorithm R K ρ J)
    (zm : OrderedMatrixAlgorithm R J ρ K) :
    (compile bank sa sb sc sd sy (fun v => u v.1 v.2) p q zp zm).polynomial PUnit.unit =
      orderedAssembly
        (Matrix.of (fun r j => bank.polynomial (sa (r, j))))
        (Matrix.of (fun r j => bank.polynomial (sb (r, j))))
        (Matrix.of (fun r j => bank.polynomial (sc (r, j))))
        (Matrix.of (fun r j => bank.polynomial (sd (r, j))))
        (Matrix.of (fun j t => FreeAlgebra.ι R (y j t)))
        (Matrix.of (fun j t => FreeAlgebra.ι R (u j t))) := by
  apply polynomial_finish_eq_orderedAssembly
  · intro l t
    rw [FourProducts.polynomial_build_true]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hy]
  · intro l t
    rw [FourProducts.polynomial_build_false]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hy]

end Assembly

end Lemmata.FockCircuits
end

-- ORIGINAL MODULE Lemmata.FockCircuits.Matrix.CircuitBuilders
section


set_option autoImplicit false

namespace Lemmata.FockCircuits.Matrix.CircuitBuilders

open scoped BigOperators

variable {R X O : Type*}

def scalar (r : R) : CircuitFamily R X Unit :=
  ⟨1, .snoc .nil (.scalar r), fun _ => 0⟩

def input (x : X) : CircuitFamily R X Unit :=
  ⟨1, .snoc .nil (.input x), fun _ => 0⟩

def add (a b : CircuitFamily R X Unit) : CircuitFamily R X Unit :=
  let bank := a.combine b
  ⟨bank.nodeCount + 1,
    bank.circuit.snoc (.add (bank.output (.inl ())) (bank.output (.inr ()))),
    fun _ => Fin.last bank.nodeCount⟩

def mul (a b : CircuitFamily R X Unit) : CircuitFamily R X Unit :=
  let bank := a.combine b
  ⟨bank.nodeCount + 1,
    bank.circuit.snoc (.mul (bank.output (.inl ())) (bank.output (.inr ()))),
    fun _ => Fin.last bank.nodeCount⟩

@[simp] theorem size_scalar (r : R) : (scalar (X := X) r).size = 0 := rfl
@[simp] theorem size_input (x : X) : (input (R := R) x).size = 0 := rfl

@[simp] theorem size_add (a b : CircuitFamily R X Unit) :
    (add a b).size = a.size + b.size + 1 := by
  simp only [add, CircuitFamily.size, Circuit.size_snoc, Gate.cost,
    CircuitFamily.combine, Circuit.size_append]

@[simp] theorem size_mul (a b : CircuitFamily R X Unit) :
    (mul a b).size = a.size + b.size + 1 := by
  simp only [mul, CircuitFamily.size, Circuit.size_snoc, Gate.cost,
    CircuitFamily.combine, Circuit.size_append]

@[simp] theorem eval_scalar {A : Type*} [Add A] [Mul A]
    (s : R → A) (x : X → A) (r : R) : (scalar r).eval s x () = s r := rfl

@[simp] theorem eval_input {A : Type*} [Add A] [Mul A]
    (s : R → A) (x : X → A) (i : X) : (input i).eval s x () = x i := rfl

@[simp] theorem eval_add {A : Type*} [Add A] [Mul A]
    (s : R → A) (x : X → A) (a b : CircuitFamily R X Unit) :
    (add a b).eval s x () = a.eval s x () + b.eval s x () := by
  simp only [add, CircuitFamily.eval, Function.comp_apply,
    Circuit.eval_snoc_last, Gate.eval]
  exact congrArg₂ (· + ·) (CircuitFamily.eval_combine_inl a b s x ())
    (CircuitFamily.eval_combine_inr a b s x ())

@[simp] theorem eval_mul {A : Type*} [Add A] [Mul A]
    (s : R → A) (x : X → A) (a b : CircuitFamily R X Unit) :
    (mul a b).eval s x () = a.eval s x () * b.eval s x () := by
  simp only [mul, CircuitFamily.eval, Function.comp_apply,
    Circuit.eval_snoc_last, Gate.eval]
  exact congrArg₂ (· * ·) (CircuitFamily.eval_combine_inl a b s x ())
    (CircuitFamily.eval_combine_inr a b s x ())

def parallelFin : (n : ℕ) → (Fin n → CircuitFamily R X O) →
    CircuitFamily R X (Fin n × O)
  | 0, _ => ⟨0, .nil, fun p => Fin.elim0 p.1⟩
  | n + 1, f => ((f 0).combine (parallelFin n (fun i => f i.succ))).reindexOutputs
      (fun p => Fin.cases (.inl p.2) (fun i => .inr (i, p.2)) p.1)

@[simp] theorem size_parallelFin (n : ℕ) (f : Fin n → CircuitFamily R X O) :
    (parallelFin n f).size = ∑ i, (f i).size := by
  induction n with
  | zero => simp only [parallelFin, CircuitFamily.size, Circuit.size, Fin.sum_univ_zero]
  | succ n ih =>
      simp only [parallelFin, CircuitFamily.size_reindexOutputs, CircuitFamily.size_combine,
        ih, Fin.sum_univ_succ]

@[simp] theorem eval_parallelFin {A : Type*} [Add A] [Mul A]
    (s : R → A) (x : X → A) (n : ℕ) (f : Fin n → CircuitFamily R X O)
    (i : Fin n) (o : O) : (parallelFin n f).eval s x (i, o) = (f i).eval s x o := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [parallelFin]
      · simp [parallelFin, ih]

def linearFin [Zero R] : (n : ℕ) → (Fin n → R) → (Fin n → X) →
    CircuitFamily R X Unit
  | 0, _, _ => scalar 0
  | n + 1, a, wire => add (mul (scalar (a 0)) (input (wire 0)))
      (linearFin n (fun i => a i.succ) (fun i => wire i.succ))

@[simp] theorem size_linearFin [Zero R] (n : ℕ) (a : Fin n → R) (wire : Fin n → X) :
    (linearFin n a wire).size = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [linearFin, size_add, size_mul, size_scalar, size_input, ih]
      omega

theorem eval_linearFin [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]
    (x : X → A) (n : ℕ) (a : Fin n → R) (wire : Fin n → X) :
    (linearFin n a wire).eval (algebraMap R A) x () = ∑ i, a i • x (wire i) := by
  induction n with
  | zero => simp [linearFin]
  | succ n ih => simp [linearFin, ih, Fin.sum_univ_succ, Algebra.smul_def]

noncomputable def linear [Zero R] {J : Type*} [Fintype J]
    (a : J → R) (wire : J → X) : CircuitFamily R X Unit :=
  linearFin (Fintype.card J) (a ∘ (Fintype.equivFin J).symm)
    (wire ∘ (Fintype.equivFin J).symm)

@[simp] theorem size_linear [Zero R] {J : Type*} [Fintype J]
    (a : J → R) (wire : J → X) : (linear a wire).size = 2 * Fintype.card J :=
  size_linearFin _ _ _

theorem eval_linear [CommSemiring R] {A J : Type*} [Semiring A] [Algebra R A]
    [Fintype J] (x : X → A) (a : J → R) (wire : J → X) :
    (linear a wire).eval (algebraMap R A) x () = ∑ i, a i • x (wire i) := by
  rw [linear, eval_linearFin]
  exact (Fintype.equivFin J).symm.sum_comp (fun i => a i • x (wire i))

noncomputable def family [Fintype O] (f : O → CircuitFamily R X Unit) :
    CircuitFamily R X O :=
  (parallelFin (Fintype.card O) (f ∘ (Fintype.equivFin O).symm)).reindexOutputs
    (fun o => (Fintype.equivFin O o, ()))

@[simp] theorem size_family [Fintype O] (f : O → CircuitFamily R X Unit) :
    (family f).size = ∑ o, (f o).size := by
  rw [family, CircuitFamily.size_reindexOutputs, size_parallelFin]
  exact (Fintype.equivFin O).symm.sum_comp (fun o => (f o).size)

@[simp] theorem eval_family {A : Type*} [Add A] [Mul A] [Fintype O]
    (s : R → A) (x : X → A) (f : O → CircuitFamily R X Unit) (o : O) :
    (family f).eval s x o = (f o).eval s x () := by
  simp [family]

noncomputable def linearFamily [Zero R] {J : Type*} [Fintype J] [Fintype O]
    (a : O → J → R) (wire : O → J → X) : CircuitFamily R X O :=
  family (fun o => linear (a o) (wire o))

@[simp] theorem size_linearFamily [Zero R] {J : Type*} [Fintype J] [Fintype O]
    (a : O → J → R) (wire : O → J → X) :
    (linearFamily a wire).size = 2 * Fintype.card J * Fintype.card O := by
  simp only [linearFamily, size_family, size_linear, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  ring

theorem eval_linearFamily [CommSemiring R] {A J : Type*}
    [Semiring A] [Algebra R A] [Fintype J] [Fintype O]
    (x : X → A) (a : O → J → R) (wire : O → J → X) (o : O) :
    (linearFamily a wire).eval (algebraMap R A) x o = ∑ j, a o j • x (wire o j) := by
  rw [linearFamily, eval_family, eval_linear]

def copies (r : ℕ) (p : CircuitFamily R X O) : CircuitFamily R (Fin r × X) (Fin r × O) :=
  parallelFin r (fun q => p.mapInputs (fun x => (q, x)))

@[simp] theorem size_copies (r : ℕ) (p : CircuitFamily R X O) :
    (copies r p).size = r * p.size := by
  simp [copies]

@[simp] theorem eval_copies {A : Type*} [Add A] [Mul A]
    (r : ℕ) (s : R → A) (x : Fin r × X → A) (p : CircuitFamily R X O)
    (q : Fin r) (o : O) :
    (copies r p).eval s x (q, o) = p.eval s (fun i => x (q, i)) o := by
  simp [copies, Function.comp_def]

end Lemmata.FockCircuits.Matrix.CircuitBuilders
end

-- ORIGINAL MODULE Lemmata.FockCircuits.SparseCircuit
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.SparseCircuit

variable {R X D : Type*}

def addScaled (i j : D) (a : R) : CircuitFamily R D PUnit.{1} where
  nodeCount := 5
  circuit := (((((Circuit.nil.snoc (.input i)).snoc (.input j)).snoc (.scalar a)).snoc
    (.mul 1 2)).snoc (.add 0 3))
  output := fun _ => 4

@[simp] theorem size_addScaled (i j : D) (a : R) : (addScaled i j a).size = 2 := rfl

@[simp] theorem eval_addScaled {A : Type*} [Add A] [Mul A]
    (i j : D) (a : R) (r : R → A) (x : D → A) :
    (addScaled i j a).eval r x PUnit.unit = x i + x j * r a := rfl

def step [DecidableEq D] (bank : CircuitFamily R X (D ⊕ D))
    (source target : D) (a : R) : CircuitFamily R X (D ⊕ D) :=
  (bank.extendUsing (fun b : Bool => if b then Sum.inl source else Sum.inr target)
    (addScaled false true a)).reindexOutputs (Sum.elim
      (fun i => Sum.inl (Sum.inl i))
      (fun i => if i = target then Sum.inr PUnit.unit else Sum.inl (Sum.inr i)))

@[simp] theorem size_step [DecidableEq D] (bank : CircuitFamily R X (D ⊕ D))
    (source target : D) (a : R) :
    (step bank source target a).size = bank.size + 2 := by
  simp [step]

@[simp] theorem eval_step_input [DecidableEq D] {A : Type*} [Add A] [Mul A]
    (bank : CircuitFamily R X (D ⊕ D)) (source target : D) (a : R)
    (r : R → A) (x : X → A) (i : D) :
    (step bank source target a).eval r x (Sum.inl i) = bank.eval r x (Sum.inl i) := by
  simp [step]

theorem eval_step_output [DecidableEq D] {A : Type*} [Add A] [Mul A]
    (bank : CircuitFamily R X (D ⊕ D)) (source target : D) (a : R)
    (r : R → A) (x : X → A) (i : D) :
    (step bank source target a).eval r x (Sum.inr i) =
      if i = target then bank.eval r x (Sum.inr i) + bank.eval r x (Sum.inl source) * r a
      else bank.eval r x (Sum.inr i) := by
  by_cases hi : i = target <;> simp [step, hi]

def run [DecidableEq D] (bank : CircuitFamily R X (D ⊕ D)) :
    List (D × D × R) → CircuitFamily R X (D ⊕ D)
  | [] => bank
  | a :: rest => run (step bank a.1 a.2.1 a.2.2) rest

theorem size_run [DecidableEq D] (bank : CircuitFamily R X (D ⊕ D))
    (steps : List (D × D × R)) :
    (run bank steps).size = bank.size + 2 * steps.length := by
  induction steps generalizing bank with
  | nil => simp [run]
  | cons a rest ih => rw [run, ih, size_step]; simp [List.length_cons]; omega

@[simp] theorem eval_run_input [DecidableEq D] {A : Type*} [Add A] [Mul A]
    (bank : CircuitFamily R X (D ⊕ D)) (steps : List (D × D × R))
    (r : R → A) (x : X → A) (i : D) :
    (run bank steps).eval r x (Sum.inl i) = bank.eval r x (Sum.inl i) := by
  induction steps generalizing bank with
  | nil => rfl
  | cons a rest ih => rw [run, ih, eval_step_input]

theorem eval_run_output [DecidableEq D] {A : Type*} [Semiring A]
    (bank : CircuitFamily R X (D ⊕ D)) (steps : List (D × D × R))
    (r : R → A) (x : X → A) (i : D) :
    (run bank steps).eval r x (Sum.inr i) = bank.eval r x (Sum.inr i) +
      (steps.map fun a => if i = a.2.1 then bank.eval r x (Sum.inl a.1) * r a.2.2 else 0).sum := by
  induction steps generalizing bank with
  | nil => simp [run]
  | cons a rest ih =>
    rw [run, ih, eval_step_output]
    simp only [eval_step_input, List.map_cons, List.sum_cons]
    by_cases hi : i = a.2.1 <;> simp [hi, add_assoc]

noncomputable def scatter [Fintype D] [DecidableEq D]
    (bank : CircuitFamily R X D) (target : D → D) (a : D → R) : CircuitFamily R X D :=
  (run (bank.reindexOutputs (Sum.elim id id))
    (Finset.univ.toList.map fun i => (i, target i, a i))).reindexOutputs Sum.inr

@[simp] theorem size_scatter [Fintype D] [DecidableEq D]
    (bank : CircuitFamily R X D) (target : D → D) (a : D → R) :
    (scatter bank target a).size = bank.size + 2 * Fintype.card D := by
  simp [scatter, size_run]

theorem eval_scatter [Fintype D] [DecidableEq D] {A : Type*} [Semiring A]
    (bank : CircuitFamily R X D) (target : D → D) (a : D → R)
    (r : R → A) (x : X → A) (i : D) :
    (scatter bank target a).eval r x i = bank.eval r x i +
      ∑ j, if i = target j then bank.eval r x j * r (a j) else 0 := by
  simp [scatter, eval_run_output, List.map_map, Function.comp_def,
    Finset.sum_map_toList]

theorem scatter_realizes_linearMap [CommRing R] [Fintype D] [DecidableEq D]
    {M : Type*} [AddCommGroup M] [Module R M]
    (bank : CircuitFamily R X D) (target : D → D) (a : D → R)
    (x : X → R) (b : D → M) (T : M →ₗ[R] M)
    (hT : ∀ j, T (b j) = b j + a j • b (target j)) :
    (∑ i, (scatter bank target a).eval id x i • b i) =
      T (∑ j, bank.eval id x j • b j) := by
  simp only [map_sum, map_smul, hT, smul_add, smul_smul,
    Finset.sum_add_distrib, eval_scatter, id_eq, add_smul, Finset.sum_smul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp [ite_smul]

theorem scatter_matrix [CommSemiring R] [Fintype D] [DecidableEq D]
    {A : Type*} [Semiring A] [Algebra R A]
    (bank : CircuitFamily R X D) (target : D → D) (a : D → R)
    (x : X → A) (T : D → D → R)
    (hT : ∀ i j, T i j =
      (if j = i then 1 else 0) + if i = target j then a j else 0) (i : D) :
    (scatter bank target a).eval (algebraMap R A) x i =
      ∑ j, bank.eval (algebraMap R A) x j * algebraMap R A (T i j) := by
  have ht (j : D) :
      bank.eval (algebraMap R A) x j * algebraMap R A (T i j) =
        (if j = i then bank.eval (algebraMap R A) x j else 0) +
        if i = target j then bank.eval (algebraMap R A) x j * algebraMap R A (a j)
        else 0 := by
    rw [hT, map_add, mul_add]
    by_cases hji : j = i
    · by_cases hit : i = target j
      · simp only [ite_eq_left hji, ite_eq_left hit, map_one, mul_one]
      · simp only [ite_eq_left hji, ite_eq_right hit, map_one, map_zero,
          mul_one, mul_zero, add_zero]
    · by_cases hit : i = target j
      · simp only [ite_eq_right hji, ite_eq_left hit, map_zero,
          mul_zero, zero_add]
      · simp only [ite_eq_right hji, ite_eq_right hit, map_zero, mul_zero, add_zero]
  simp_rw [ht]
  rw [Finset.sum_add_distrib, eval_scatter]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

set_option backward.isDefEq.respectTransparency false in
theorem scatter_basis_matrix [CommRing R] [Fintype D] [DecidableEq D]
    {E M A : Type*} [AddCommGroup M] [Module R M] [Semiring A] [Algebra R A]
    (b : Module.Basis E R M) (index : D → E) (hindex : Function.Injective index)
    (T : M →ₗ[R] M) (bank : CircuitFamily R X D) (target : D → D) (a : D → R)
    (hT : ∀ j, T (b (index j)) = b (index j) + a j • b (index (target j)))
    (x : X → A) (i : D) :
    (scatter bank target a).eval (algebraMap R A) x i =
      ∑ j, bank.eval (algebraMap R A) x j * algebraMap R A (b.repr (T (b (index j))) (index i)) := by
  classical
  apply scatter_matrix
  intro k j
  simp [hT, Finsupp.single_apply, hindex.eq_iff, eq_comm]

noncomputable def gather [Fintype D] [DecidableEq D]
    (bank : CircuitFamily R X D) (target : D → D) (a : D → R) : CircuitFamily R X D :=
  (run (bank.reindexOutputs (Sum.elim id id))
    (Finset.univ.toList.map fun j => (target j, j, a j))).reindexOutputs Sum.inr

@[simp] theorem size_gather [Fintype D] [DecidableEq D]
    (bank : CircuitFamily R X D) (target : D → D) (a : D → R) :
    (gather bank target a).size = bank.size + 2 * Fintype.card D := by
  simp [gather, size_run]

theorem eval_gather [Fintype D] [DecidableEq D] {A : Type*} [Semiring A]
    (bank : CircuitFamily R X D) (target : D → D) (a : D → R)
    (r : R → A) (x : X → A) (j : D) :
    (gather bank target a).eval r x j = bank.eval r x j +
      bank.eval r x (target j) * r (a j) := by
  simp [gather, eval_run_output, List.map_map, Function.comp_def,
    Finset.sum_map_toList]

theorem scatter_gather_adjoint [CommSemiring R] [Fintype D] [DecidableEq D]
    {Y A : Type*} [Semiring A] [Algebra R A]
    (left : CircuitFamily R X D) (right : CircuitFamily R Y D)
    (target : D → D) (a : D → R) (x : X → A) (y : Y → A) :
    (∑ i, (scatter left target a).eval (algebraMap R A) x i *
      right.eval (algebraMap R A) y i) =
      ∑ j, left.eval (algebraMap R A) x j *
        (gather right target a).eval (algebraMap R A) y j := by
  simp only [eval_scatter, eval_gather, add_mul, mul_add, Finset.sum_mul,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_assoc, Algebra.commutes (a j) (right.eval (algebraMap R A) y (target j))]

end Lemmata.FockCircuits.SparseCircuit
end

-- ORIGINAL MODULE Lemmata.FockCircuits.Shear
section


set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

noncomputable def shearLinear (a : R) (i j : ℕ) : OneParticle R →ₗ[R] OneParticle R :=
  LinearMap.id + a • ((Finsupp.lsingle j).comp (Finsupp.lapply i))

theorem shearLinear_apply (a : R) (i j : ℕ) (v : OneParticle R) :
    shearLinear R a i j v = v + (a * v i) • Finsupp.single j 1 := by
  ext k
  by_cases hj : j = k <;>
    simp [shearLinear, Finsupp.lsingle_apply, Finsupp.lapply_apply,
      hj, smul_eq_mul]

noncomputable def shear (a : R) (i j : ℕ) : Fock R →ₐ[R] Fock R :=
  ExteriorAlgebra.map (shearLinear R a i j)

theorem shear_ι (a : R) (i j : ℕ) (v : OneParticle R) :
    shear R a i j (ExteriorAlgebra.ι R v) =
      ExteriorAlgebra.ι R v + (a * v i) • generator R j := by
  simp only [shear, ExteriorAlgebra.map_apply_ι, shearLinear_apply, map_add,
    map_smul, generator]

theorem shear_apply (a : R) (i j : ℕ) (x : Fock R) :
    shear R a i j x = x + a • (generator R j * contract R i x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp [contract, CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy =>
    simp only [map_add, hx, hy, mul_add, smul_add]
    abel
  | ι_mul x v ih =>
    have hd : contract R i (ExteriorAlgebra.ι R v * x) =
        v i • x - ExteriorAlgebra.ι R v * contract R i x := by
      simpa only [contract, Finsupp.lapply_apply] using
        (CliffordAlgebra.contractLeft_ι_mul
          (Q := (0 : QuadraticForm R (OneParticle R))) (Finsupp.lapply i) v x)
    have hc : generator R j * ExteriorAlgebra.ι R v =
        -(ExteriorAlgebra.ι R v * generator R j) := by
      apply eq_neg_iff_add_eq_zero.mpr
      exact ExteriorAlgebra.ι_add_mul_swap (R := R) (Finsupp.single j 1) v
    rw [map_mul, shear_ι, ih, hd]
    simp only [add_mul, mul_add, mul_sub, smul_sub,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc,
      generator_sq, smul_zero, add_zero, hc, neg_mul, smul_neg]
    module

theorem doubledEnergy_replace {i j : ℕ} {I : Finset ℕ}
    (hi : i ∈ I) (hj : j ∉ I.erase i) :
    doubledEnergy (insert j (I.erase i)) + 2 * i =
      doubledEnergy I + 2 * j := by
  have he : doubledEnergy (I.erase i) + (2 * i + 1) = doubledEnergy I := by
    exact Finset.sum_erase_add _ _ hi
  have hin : doubledEnergy (insert j (I.erase i)) =
      (2 * j + 1) + doubledEnergy (I.erase i) := by
    exact Finset.sum_insert hj
  omega

theorem shear_basis_sparse_energy (a : R) (i j : ℕ) (I : Finset ℕ) :
    ∃ (J : Finset ℕ) (c : R),
      shear R a i j (basis R I) = basis R I + c • basis R J ∧
      (c = 0 ∨ doubledEnergy J + 2 * i = doubledEnergy I + 2 * j) := by
  rw [shear_apply]
  by_cases hi : i ∈ I
  · obtain ⟨ε, hε⟩ := contract_basis_of_mem R hi
    rw [hε, mul_smul_comm]
    by_cases hj : j ∈ I.erase i
    · refine ⟨I, 0, ?_, Or.inl rfl⟩
      have hz := create_basis_of_mem R hj
      simp only [create_apply] at hz
      rw [hz]
      simp
    · obtain ⟨η, hη⟩ := create_basis_of_not_mem R hj
      simp only [create_apply] at hη
      rw [hη]
      refine ⟨insert j (I.erase i), a * (ε : ℤ) * (η : ℤ), ?_,
        Or.inr (doubledEnergy_replace hi hj)⟩
      simp [Units.smul_def, ← Int.cast_smul_eq_zsmul R, smul_smul, mul_assoc]
  · refine ⟨I, 0, ?_, Or.inl rfl⟩
    rw [contract_basis_of_not_mem R hi]
    simp

theorem shear_basis_lowering (a : R) {i j : ℕ} (hji : j ≤ i) (I : Finset ℕ) :
    ∃ (J : Finset ℕ) (c : R),
      shear R a i j (basis R I) = basis R I + c • basis R J ∧
      doubledEnergy J ≤ doubledEnergy I := by
  obtain ⟨J, c, h, hc⟩ := shear_basis_sparse_energy R a i j I
  rcases hc with rfl | hc
  · exact ⟨I, 0, by simpa using h, le_rfl⟩
  · exact ⟨J, c, h, by omega⟩

theorem shear_basis_raising (a : R) {i j : ℕ} (hij : i ≤ j) (I : Finset ℕ) :
    ∃ (J : Finset ℕ) (c : R),
      shear R a i j (basis R I) = basis R I + c • basis R J ∧
      doubledEnergy I ≤ doubledEnergy J := by
  obtain ⟨J, c, h, hc⟩ := shear_basis_sparse_energy R a i j I
  rcases hc with rfl | hc
  · exact ⟨I, 0, by simpa using h, le_rfl⟩
  · exact ⟨J, c, h, by omega⟩

end Lemmata.FockCircuits.Fock
end

-- ORIGINAL MODULE Lemmata.FockCircuits.PartitionAnalysis
section


set_option autoImplicit false

open scoped BigOperators Topology

namespace Lemmata.FockCircuits

open Filter MeasureTheory Set

noncomputable def fermionLog (x : ℝ) : ℝ := Real.log (1 + Real.exp (-x))

theorem fermionLog_pos (x : ℝ) : 0 < fermionLog x := by
  apply Real.log_pos
  linarith [Real.exp_pos (-x)]

theorem fermionLog_nonneg (x : ℝ) : 0 ≤ fermionLog x := (fermionLog_pos x).le

theorem fermionLog_le_exp (x : ℝ) : fermionLog x ≤ Real.exp (-x) := by
  have h := Real.log_le_sub_one_of_pos
    (by linarith [Real.exp_pos (-x)] : 0 < 1 + Real.exp (-x))
  dsimp [fermionLog]
  linarith

theorem fermionLog_antitone : Antitone fermionLog := by
  intro x y hxy
  apply Real.log_le_log (by linarith [Real.exp_pos (-y)])
  linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]

theorem continuous_fermionLog : Continuous fermionLog := by
  unfold fermionLog
  exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).log
    (fun x => by
      simp only [Pi.add_apply, Function.comp_apply]
      linarith [Real.exp_pos (-x)])

private theorem summable_odd_exp (t : ℝ) (ht : 0 < t) :
    Summable fun i : ℕ => Real.exp (-t * (2 * i + 1 : ℕ)) := by
  have hg := summable_geometric_of_lt_one (Real.exp_nonneg (-2 * t))
    (Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0))
  apply (hg.mul_left (Real.exp (-t))).congr
  intro i
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

private theorem finite_exp_product (t : ℝ) (I : Finset ℕ) :
    (∏ i ∈ I, Real.exp (-t * (2 * i + 1 : ℕ))) =
      Real.exp (-t * doubledEnergy I) := by
  rw [← Real.exp_sum]
  congr 1
  simp [doubledEnergy, Finset.mul_sum]

theorem summable_partition_states (t : ℝ) (ht : 0 < t) :
    Summable fun I : Finset ℕ => Real.exp (-t * doubledEnergy I) := by
  apply (summable_finsetProd_of_summable_nonneg
    (fun i : ℕ => Real.exp_nonneg (-t * (2 * i + 1 : ℕ)))
    (summable_odd_exp t ht)).congr
  exact finite_exp_product t

private theorem partition_energy_fiber_sum (k : ℕ) (t : ℝ) :
    (∑' I : doubledEnergy ⁻¹' {k}, Real.exp (-t * doubledEnergy I.val)) =
      (partitionDimension k : ℝ) * Real.exp (-t * (k : ℝ)) := by
  have hset : doubledEnergy ⁻¹' {k} = (partitionSlice k : Set (Finset ℕ)) := by
    ext I
    simp only [mem_preimage, mem_singleton_iff, Finset.mem_coe, mem_partitionSlice]
  rw [hset]
  calc
    (∑' I : (partitionSlice k : Set (Finset ℕ)), Real.exp (-t * doubledEnergy I.val)) =
        ∑ I ∈ partitionSlice k, Real.exp (-t * doubledEnergy I) :=
      Finset.tsum_subtype' (partitionSlice k)
        (fun I : Finset ℕ => Real.exp (-t * doubledEnergy I))
    _ = ∑ _I ∈ partitionSlice k, Real.exp (-t * (k : ℝ)) := by
      apply Finset.sum_congr rfl
      intro I hI
      rw [mem_partitionSlice.mp hI]
    _ = (partitionDimension k : ℝ) * Real.exp (-t * (k : ℝ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul, partitionDimension]

theorem summable_partition_laplace (t : ℝ) (ht : 0 < t) :
    Summable fun k : ℕ => (partitionDimension k : ℝ) * Real.exp (-t * (k : ℝ)) := by
  have h := (summable_partition_states t ht).hasSum.tsum_fiberwise doubledEnergy
  exact (h.congr_fun (fun k => (partition_energy_fiber_sum k t).symm)).summable

theorem log_partition_laplace (t : ℝ) (ht : 0 < t) :
    Real.log (laplaceSeries (fun k => (partitionDimension k : ℝ)) t) =
      ∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ)) := by
  have hprod := summable_finsetProd_of_summable_nonneg
    (fun i : ℕ => Real.exp_nonneg (-t * (2 * i + 1 : ℕ))) (summable_odd_exp t ht)
  have hgroup := (summable_partition_states t ht).hasSum.tsum_fiberwise doubledEnergy
  have hgroup' := hgroup.congr_fun (fun k => (partition_energy_fiber_sum k t).symm)
  have heuler : (∏' i : ℕ, (1 + Real.exp (-t * (2 * i + 1 : ℕ)))) =
      ∑' I : Finset ℕ, Real.exp (-t * doubledEnergy I) := by
    rw [tprod_one_add hprod]
    exact tsum_congr (finite_exp_product t)
  have hlogs := Real.summable_log_one_add_of_summable (summable_odd_exp t ht)
  have hlogproduct := Real.rexp_tsum_eq_tprod
    (fun i : ℕ => by linarith [Real.exp_pos (-t * (2 * i + 1 : ℕ))]) hlogs
  have hseries : laplaceSeries (fun k => (partitionDimension k : ℝ)) t =
      Real.exp (∑' i : ℕ, Real.log (1 + Real.exp (-t * (2 * i + 1 : ℕ)))) := by
    exact hgroup'.tsum_eq.trans (heuler.symm.trans hlogproduct.symm)
  rw [hseries, Real.log_exp]
  apply tsum_congr
  intro i
  simp only [fermionLog, neg_mul]

theorem integrableOn_fermionLog : IntegrableOn fermionLog (Ioi 0) := by
  apply (integrableOn_exp_neg_Ioi 0).mono'
    continuous_fermionLog.aestronglyMeasurable.restrict
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (fermionLog_nonneg x)]
    exact fermionLog_le_exp x

noncomputable def fermionIntegral : ℝ := ∫ x in Ioi (0 : ℝ), fermionLog x

theorem fermionIntegral_pos : 0 < fermionIntegral := by
  apply (integral_pos_iff_support_of_nonneg fermionLog_nonneg integrableOn_fermionLog).mpr
  have hs : Function.support fermionLog = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    change fermionLog x ≠ 0
    exact (fermionLog_pos x).ne'
  rw [hs]
  simp

theorem fermionLog_sum_bounds (t : ℝ) (ht : 0 < t) :
    fermionIntegral / (2 * t) - fermionLog 0 ≤
        ∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ)) ∧
      (∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ))) ≤
        fermionIntegral / (2 * t) + fermionLog 0 := by
  let f : ℝ → ℝ := fun x => fermionLog ((2 * t) * x)
  have h2t : 0 < 2 * t := by positivity
  have hanti : AntitoneOn f (Ici 0) := by
    intro x hx y hy hxy
    exact fermionLog_antitone (mul_le_mul_of_nonneg_left hxy h2t.le)
  have hint : IntegrableOn f (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff fermionLog 0 h2t).mpr
    simpa only [mul_zero] using integrableOn_fermionLog
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x := fun x _ => fermionLog_nonneg _
  have hsum : Summable fun i : ℕ => f (i : ℝ) :=
    hanti.summable_of_integrableOn_Ioi_zero hint hnonneg
  have hsum_shift : Summable fun i : ℕ => f ((i + 1 : ℕ) : ℝ) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum_odd : Summable fun i : ℕ => fermionLog (t * (2 * i + 1 : ℕ)) := by
    simpa only [fermionLog, neg_mul] using
      Real.summable_log_one_add_of_summable (summable_odd_exp t ht)
  have hInt : (∫ x in Ioi (0 : ℝ), f x) = fermionIntegral / (2 * t) := by
    simpa only [f, mul_zero, zero_mul, smul_eq_mul, fermionIntegral, div_eq_mul_inv, mul_comm]
      using integral_comp_mul_left_Ioi fermionLog 0 h2t
  have hupper := hanti.tsum_le_integral hint hnonneg
  have hlower := hanti.integral_le_tsum hsum hnonneg
  rw [hInt] at hupper hlower
  have hOddUpper : (∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ))) ≤
      ∑' i : ℕ, f (i : ℝ) := by
    apply hsum_odd.tsum_le_tsum _ hsum
    intro i
    apply fermionLog_antitone
    push_cast
    nlinarith
  have hOddLower : (∑' i : ℕ, f ((i + 1 : ℕ) : ℝ)) ≤
      ∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ)) := by
    apply hsum_shift.tsum_le_tsum _ hsum_odd
    intro i
    apply fermionLog_antitone
    push_cast
    nlinarith
  have hshift := hsum.tsum_eq_zero_add
  have hf0 : f 0 = fermionLog 0 := by simp only [f, mul_zero]
  rw [hf0] at hupper
  simp only [Nat.cast_zero, hf0] at hshift
  constructor <;> linarith

theorem partition_laplace_log_error (t : ℝ) (ht : 0 < t) :
    |t * Real.log (laplaceSeries (fun k => (partitionDimension k : ℝ)) t) -
      fermionIntegral / 2| ≤ t * Real.log 2 := by
  obtain ⟨hlower, hupper⟩ := fermionLog_sum_bounds t ht
  have hlog : fermionLog 0 = Real.log 2 := by norm_num [fermionLog]
  rw [hlog] at hlower hupper
  have hlo := mul_le_mul_of_nonneg_left hlower ht.le
  have hhi := mul_le_mul_of_nonneg_left hupper ht.le
  have hInt : t * (fermionIntegral / (2 * t)) = fermionIntegral / 2 := by
    field_simp [ht.ne']
  rw [mul_sub, hInt] at hlo
  rw [mul_add, hInt] at hhi
  rw [log_partition_laplace t ht]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem partition_laplace_log_tendsto :
    Tendsto (fun t : ℝ =>
      t * Real.log (laplaceSeries (fun k => (partitionDimension k : ℝ)) t))
      (𝓝[>] 0) (𝓝 (fermionIntegral / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun t : ℝ => t * Real.log 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).mul_const (Real.log 2)
  apply squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) _ hzero
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [Real.norm_eq_abs] using partition_laplace_log_error t ht

theorem partition_cumulative_log_tendsto :
    Tendsto (fun H : ℕ =>
      Real.log (cumulativeWeight (fun k => (partitionDimension k : ℝ)) H) /
        Real.sqrt (H : ℝ)) atTop (𝓝 (2 * Real.sqrt (fermionIntegral / 2))) := by
  have hI : 0 < fermionIntegral / 2 := div_pos fermionIntegral_pos (by norm_num)
  apply log_cumulativeWeight_tendsto (fun k => (partitionDimension k : ℝ))
    (Real.sqrt (fermionIntegral / 2)) (fun k => Nat.cast_nonneg _) (by simp)
    (Real.sqrt_pos.mpr hI) summable_partition_laplace
  simpa only [Real.sq_sqrt hI.le] using partition_laplace_log_tendsto

theorem partition_cumulativeWeight_fullCutoff (H : ℕ) :
    cumulativeWeight (fun k => (partitionDimension k : ℝ)) (2 * H) =
      ((fullCutoff H).card : ℝ) := by
  simp only [cumulativeWeight, card_fullCutoff_eq_sum, Nat.cast_sum]

theorem fullCutoff_log_tendsto :
    Tendsto (fun H : ℕ =>
      Real.log ((fullCutoff H).card : ℝ) / Real.sqrt (H : ℝ))
      atTop (𝓝 (2 * Real.sqrt fermionIntegral)) := by
  have h2 : Tendsto (fun H : ℕ => 2 * H) atTop atTop :=
    tendsto_atTop_mono (fun H : ℕ => by simp only [id_eq]; omega) tendsto_id
  have h := (partition_cumulative_log_tendsto.comp h2).mul_const (Real.sqrt 2)
  have hI2 : 0 ≤ fermionIntegral / 2 :=
    div_nonneg fermionIntegral_pos.le (by norm_num)
  have hconstant : (2 * Real.sqrt (fermionIntegral / 2)) * Real.sqrt 2 =
      2 * Real.sqrt fermionIntegral := by
    rw [mul_assoc, ← Real.sqrt_mul hI2]
    congr 1
    congr 1
    ring
  rw [hconstant] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with H hH
  have hroot : Real.sqrt (H : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast hH)).ne'
  have hroot2 : Real.sqrt (2 : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [Function.comp_apply]
  rw [partition_cumulativeWeight_fullCutoff]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [hroot, hroot2]

end Lemmata.FockCircuits
end

-- ORIGINAL MODULE Lemmata.FockCircuits.Modes
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

noncomputable def coordinateDual :
    OneParticle R →ₗ[R] Module.Dual R (OneParticle R) :=
  Finsupp.linearCombination R fun i : ℕ => Finsupp.lapply i

theorem coordinateDual_apply (v w : OneParticle R) :
    coordinateDual R v w = ∑ i ∈ v.support, v i * w i := by
  simp only [coordinateDual, Finsupp.linearCombination_apply, Finsupp.sum,
    LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lapply_apply, smul_eq_mul]

@[simp] theorem coordinateDual_single (i : ℕ) (r : R) (v : OneParticle R) :
    coordinateDual R (Finsupp.single i r) v = r * v i := by
  simp [coordinateDual, Finsupp.lapply_apply, smul_eq_mul]

noncomputable def createVector (v : OneParticle R) : Fock R →ₗ[R] Fock R :=
  LinearMap.mulLeft R (ExteriorAlgebra.ι R v)

noncomputable def contractVector (v : OneParticle R) : Fock R →ₗ[R] Fock R :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))
    (coordinateDual R v)

@[simp] theorem createVector_apply (v : OneParticle R) (x : Fock R) :
    createVector R v x = ExteriorAlgebra.ι R v * x := rfl

@[simp] theorem createVector_single (i : ℕ) (x : Fock R) :
    createVector R (Finsupp.single i 1) x = create R i x := rfl

@[simp] theorem contractVector_single (i : ℕ) :
    contractVector R (Finsupp.single i 1) = contract R i := by
  simp [contractVector, coordinateDual, contract]

@[simp] theorem contractVector_one (v : OneParticle R) :
    contractVector R v 1 = 0 :=
  CliffordAlgebra.contractLeft_one _ _

@[simp] theorem createVector_createVector_self (v : OneParticle R) (x : Fock R) :
    createVector R v (createVector R v x) = 0 := by
  simp only [createVector_apply, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]

@[simp] theorem contractVector_contractVector_self (v : OneParticle R) (x : Fock R) :
    contractVector R v (contractVector R v x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft _ _

theorem createVector_anticommute (v w : OneParticle R) (x : Fock R) :
    createVector R v (createVector R w x) +
      createVector R w (createVector R v x) = 0 := by
  simp only [createVector_apply, ← mul_assoc, ← add_mul,
    ExteriorAlgebra.ι_add_mul_swap, zero_mul]

theorem contractVector_anticommute (v w : OneParticle R) (x : Fock R) :
    contractVector R v (contractVector R w x) +
      contractVector R w (contractVector R v x) = 0 := by
  have h := CliffordAlgebra.contractLeft_comm
    (Q := (0 : QuadraticForm R (OneParticle R)))
    (coordinateDual R v) (coordinateDual R w) x
  exact eq_neg_iff_add_eq_zero.mp h

theorem contractVector_createVector (v w : OneParticle R) (x : Fock R) :
    contractVector R v (createVector R w x) =
      coordinateDual R v w • x -
        createVector R w (contractVector R v x) := by
  exact CliffordAlgebra.contractLeft_ι_mul
    (coordinateDual R v) w x

theorem contractVector_createVector_add (v w : OneParticle R) (x : Fock R) :
    contractVector R v (createVector R w x) +
      createVector R w (contractVector R v x) =
        (∑ i ∈ v.support, v i * w i) • x := by
  rw [contractVector_createVector, sub_add_cancel, coordinateDual_apply]

noncomputable def field (u v : OneParticle R) : Fock R →ₗ[R] Fock R :=
  createVector R u + contractVector R v

noncomputable def normalTwo (u v p q : OneParticle R) : Fock R →ₗ[R] Fock R :=
  (createVector R u).comp (createVector R p) +
    (createVector R u).comp (contractVector R q) -
    (createVector R p).comp (contractVector R v) +
    (contractVector R v).comp (contractVector R q)

theorem field_field (u v p q : OneParticle R) (x : Fock R) :
    field R u v (field R p q x) =
      normalTwo R u v p q x + coordinateDual R v p • x := by
  change
    createVector R u (createVector R p x + contractVector R q x) +
      contractVector R v (createVector R p x + contractVector R q x) =
    (createVector R u (createVector R p x) +
      createVector R u (contractVector R q x) -
      createVector R p (contractVector R v x) +
      contractVector R v (contractVector R q x)) + coordinateDual R v p • x
  rw [map_add, map_add, contractVector_createVector]
  abel

@[simp] theorem normalTwo_self (u v : OneParticle R) :
    normalTwo R u v u v = 0 := by
  apply LinearMap.ext
  intro x
  change
    createVector R u (createVector R u x) +
      createVector R u (contractVector R v x) -
      createVector R u (contractVector R v x) +
      contractVector R v (contractVector R v x) = 0
  rw [createVector_createVector_self, contractVector_contractVector_self]
  abel

theorem normalTwo_anticommute (u v p q : OneParticle R) (x : Fock R) :
    normalTwo R u v p q x + normalTwo R p q u v x = 0 := by
  have hc := createVector_anticommute R u p x
  have hd := contractVector_anticommute R v q x
  change
    (createVector R u (createVector R p x) +
      createVector R u (contractVector R q x) -
      createVector R p (contractVector R v x) +
      contractVector R v (contractVector R q x)) +
    (createVector R p (createVector R u x) +
      createVector R p (contractVector R v x) -
      createVector R u (contractVector R q x) +
      contractVector R q (contractVector R v x)) = 0
  calc
    _ = (createVector R u (createVector R p x) +
          createVector R p (createVector R u x)) +
        (contractVector R v (contractVector R q x) +
          contractVector R q (contractVector R v x)) := by abel
    _ = 0 := by rw [hc, hd, zero_add]

noncomputable def cutoffVector (N : ℕ) (a : ℕ → R) : OneParticle R :=
  ∑ k ∈ Finset.range N, Finsupp.single k (a k)

@[simp] theorem cutoffVector_apply (N : ℕ) (a : ℕ → R) (k : ℕ) :
    cutoffVector R N a k = if k < N then a k else 0 := by
  classical
  simp [cutoffVector, Finsupp.single_apply, eq_comm]

theorem coordinateDual_cutoffVector (N : ℕ) (a : ℕ → R) (v : OneParticle R) :
    coordinateDual R (cutoffVector R N a) v =
      ∑ k ∈ Finset.range N, a k * v k := by
  classical
  simp [cutoffVector, coordinateDual_single]

theorem coordinateDual_cutoffVector_cutoffVector
    (N : ℕ) (a b : ℕ → R) :
    coordinateDual R (cutoffVector R N a) (cutoffVector R N b) =
      ∑ k ∈ Finset.range N, a k * b k := by
  rw [coordinateDual_cutoffVector]
  apply Finset.sum_congr rfl
  intro k hk
  rw [cutoffVector_apply, ite_eq_left (Finset.mem_range.mp hk)]

def contractionCoefficient (m n : ℕ) : ℤ :=
  (-1 : ℤ) ^ m * ((m + n).choose m : ℤ)

theorem negative_mul_positive (m n k : ℕ) :
    negativeCoefficient m k * positiveCoefficient n k =
      contractionCoefficient m n * ((k + m).choose (m + n) : ℤ) := by
  have hc : (k + m).choose m * k.choose n =
      (m + n).choose m * (k + m).choose (m + n) := by
    simpa only [Nat.add_sub_cancel_right, Nat.add_sub_cancel_left, Nat.mul_comm] using
      (Nat.choose_mul (n := k + m) (k := m + n) (s := m) (Nat.le_add_right m n)).symm
  unfold negativeCoefficient positiveCoefficient contractionCoefficient
  simp only [mul_assoc]
  congr 1
  exact_mod_cast hc

noncomputable def positiveVector (N m : ℕ) : OneParticle R :=
  cutoffVector R N fun k => (positiveCoefficient m k : R)

noncomputable def negativeVector (N m : ℕ) : OneParticle R :=
  cutoffVector R N fun k => (negativeCoefficient m k : R)

theorem coordinateDual_negative_positive (N m n : ℕ) :
    coordinateDual R (negativeVector R N m) (positiveVector R N n) =
      (contractionCoefficient m n : R) *
        ∑ k ∈ Finset.range N, (((k + m).choose (m + n) : ℤ) : R) := by
  rw [negativeVector, positiveVector, coordinateDual_cutoffVector_cutoffVector,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simpa only [Int.coe_castRingHom, Int.cast_mul] using
    congrArg (Int.castRingHom R) (negative_mul_positive m n k)

theorem finite_contraction (N m n : ℕ) (x : Fock R) :
    contractVector R (negativeVector R N m)
        (createVector R (positiveVector R N n) x) +
      createVector R (positiveVector R N n)
        (contractVector R (negativeVector R N m) x) =
      ((contractionCoefficient m n : R) *
        ∑ k ∈ Finset.range N, (((k + m).choose (m + n) : ℤ) : R)) • x := by
  rw [contractVector_createVector, sub_add_cancel, coordinateDual_negative_positive]

end Lemmata.FockCircuits.Fock
end

-- ORIGINAL MODULE Lemmata.FockCircuits.EnergyProjection
section


set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

noncomputable def energyProjection (E : ℕ) : Fock R →ₗ[R] Fock R :=
  (basis R).constr R fun I => if doubledEnergy I ≤ E then basis R I else 0

@[simp] theorem energyProjection_basis (E : ℕ) (I : Finset ℕ) :
    energyProjection R E (basis R I) =
      if doubledEnergy I ≤ E then basis R I else 0 := by
  simp [energyProjection]

theorem energyProjection_idempotent (E : ℕ) :
    (energyProjection R E).comp (energyProjection R E) = energyProjection R E := by
  apply (basis R).ext
  intro I
  by_cases hI : doubledEnergy I ≤ E <;> simp [hI]

theorem lowering_preserves_projection (a : R) {i j : ℕ} (hji : j ≤ i) (E : ℕ) :
    (energyProjection R E).comp
        ((shear R a i j).toLinearMap.comp (energyProjection R E)) =
      (shear R a i j).toLinearMap.comp (energyProjection R E) := by
  apply (basis R).ext
  intro I
  obtain ⟨J, c, hc, hJ⟩ := shear_basis_lowering R a hji I
  by_cases hI : doubledEnergy I ≤ E
  · have hJE := hJ.trans hI
    simp only [LinearMap.comp_apply, energyProjection_basis, ite_eq_left hI,
      AlgHom.toLinearMap_apply, hc, map_add, map_smul, ite_eq_left hJE]
  · simp [hI]

theorem raising_cannot_return (a : R) {i j : ℕ} (hij : i ≤ j) (E : ℕ) :
    (energyProjection R E).comp
        ((shear R a i j).toLinearMap.comp (energyProjection R E)) =
      (energyProjection R E).comp (shear R a i j).toLinearMap := by
  apply (basis R).ext
  intro I
  obtain ⟨J, c, hc, hJ⟩ := shear_basis_raising R a hij I
  by_cases hI : doubledEnergy I ≤ E
  · simp only [LinearMap.comp_apply, energyProjection_basis, ite_eq_left hI]
  · have hJE : ¬ doubledEnergy J ≤ E := fun h => hI (hJ.trans h)
    simp [hI, hc, hJE]

theorem raising_homogeneous_diagonal (a : R) {i j : ℕ} (hij : i < j)
    (I : Finset ℕ) :
    energyProjection R (doubledEnergy I) (shear R a i j (basis R I)) = basis R I := by
  obtain ⟨J, c, hc, he⟩ := shear_basis_sparse_energy R a i j I
  rw [hc]
  rcases he with rfl | he
  · simp
  · have hJ : ¬ doubledEnergy J ≤ doubledEnergy I := by omega
    simp [hJ]

noncomputable def parityProjection (p : ℕ) : Fock R →ₗ[R] Fock R :=
  (basis R).constr R fun I => if doubledEnergy I % 2 = p then basis R I else 0

@[simp] theorem parityProjection_basis (p : ℕ) (I : Finset ℕ) :
    parityProjection R p (basis R I) =
      if doubledEnergy I % 2 = p then basis R I else 0 := by
  simp [parityProjection]

set_option backward.isDefEq.respectTransparency false in
private theorem selected_basis_coefficient (P : Finset ℕ → Prop) [DecidablePred P]
    (x : Fock R) (J : Finset ℕ) :
    (basis R).repr ((basis R).constr R (fun I => if P I then basis R I else 0) x) J =
      if P J then (basis R).repr x J else 0 := by
  classical
  let F : Fock R →ₗ[R] R :=
    (Finsupp.lapply J).comp ((basis R).repr.toLinearMap.comp
      ((basis R).constr R (fun I => if P I then basis R I else 0)))
  let G : Fock R →ₗ[R] R :=
    if P J then (Finsupp.lapply J).comp (basis R).repr.toLinearMap else 0
  have h : F = G := by
    apply (basis R).ext
    intro I
    by_cases hJ : P J <;>
      by_cases hI : P I <;>
      by_cases hIJ : I = J <;> simp_all [F, G]
  by_cases hJ : P J <;>
    simpa [F, G, hJ] using LinearMap.congr_fun h x

theorem energyProjection_coefficient (E : ℕ) (x : Fock R) (J : Finset ℕ) :
    (basis R).repr (energyProjection R E x) J =
      if doubledEnergy J ≤ E then (basis R).repr x J else 0 :=
  selected_basis_coefficient R (fun I => doubledEnergy I ≤ E) x J

theorem parityProjection_coefficient (p : ℕ) (x : Fock R) (J : Finset ℕ) :
    (basis R).repr (parityProjection R p x) J =
      if doubledEnergy J % 2 = p then (basis R).repr x J else 0 :=
  selected_basis_coefficient R (fun I => doubledEnergy I % 2 = p) x J

theorem shear_parityProjection (a : R) (i j p : ℕ) :
    (parityProjection R p).comp (shear R a i j).toLinearMap =
      (shear R a i j).toLinearMap.comp (parityProjection R p) := by
  apply (basis R).ext
  intro I
  obtain ⟨J, c, hc, he⟩ := shear_basis_sparse_energy R a i j I
  rcases he with rfl | he
  · by_cases hI : doubledEnergy I % 2 = p <;> simp [hc, hI]
  · have hJ : doubledEnergy J % 2 = doubledEnergy I % 2 := by omega
    by_cases hI : doubledEnergy I % 2 = p <;> simp [hc, hI, hJ]

end Lemmata.FockCircuits.Fock
end

-- ORIGINAL MODULE Lemmata.FockCircuits.PascalShears
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

noncomputable def linearShears : List (ℕ × ℕ × R) → OneParticle R →ₗ[R] OneParticle R
  | [] => LinearMap.id
  | s :: rest => (shearLinear R s.2.2 s.1 s.2.1).comp (linearShears rest)

theorem linearShears_append (A B : List (ℕ × ℕ × R)) :
    linearShears R (A ++ B) = (linearShears R A).comp (linearShears R B) := by
  induction A with
  | nil => rfl
  | cons a A ih => simp only [List.cons_append, linearShears, ih, LinearMap.comp_assoc]

theorem linearShears_same_target (t : ℕ) (S : List (ℕ × R))
    (ht : ∀ s ∈ S, s.1 ≠ t) (v : OneParticle R) :
    linearShears R (S.map fun s => (s.1, t, s.2)) v =
      v + (S.map fun s => s.2 * v s.1).sum • Finsupp.single t 1 := by
  induction S with
  | nil => simp [linearShears]
  | cons s S ih =>
    have hst : t ≠ s.1 := (ht s (by simp)).symm
    have hS : ∀ a ∈ S, a.1 ≠ t := fun a ha => ht a (by simp [ha])
    simp only [List.map_cons, linearShears, LinearMap.comp_apply, ih hS,
      shearLinear_apply, List.sum_cons, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, ite_eq_right hst, smul_eq_mul, mul_zero, add_zero,
      add_smul]
    abel

noncomputable def raisingStage (L : ℕ) : List (ℕ × ℕ × R) :=
  (Finset.range L).toList.map fun i => (i, L, (L.choose i : R))

theorem raisingStage_apply (L : ℕ) (v : OneParticle R) :
    linearShears R (raisingStage R L) v =
      v + (∑ i ∈ Finset.range L, (L.choose i : R) * v i) • Finsupp.single L 1 := by
  have h := linearShears_same_target R L
    ((Finset.range L).toList.map fun i => (i, (L.choose i : R)))
    (by
      intro s hs
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
      have hi' := Finset.mem_range.mp (Finset.mem_toList.mp hi)
      omega) v
  simpa only [raisingStage, List.map_map, Function.comp_def,
    Finset.sum_map_toList] using h

theorem raisingStage_single (L m : ℕ) :
    linearShears R (raisingStage R L) (Finsupp.single m 1) =
      Finsupp.single m 1 +
        (if m < L then (L.choose m : R) else 0) • Finsupp.single L 1 := by
  rw [raisingStage_apply]
  congr 2
  simp [Finsupp.single_apply]

noncomputable def finitePascal (L : ℕ) : OneParticle R →ₗ[R] OneParticle R :=
  Finsupp.linearCombination R fun m =>
    if m < L then ∑ k ∈ Finset.range L, (k.choose m : R) • Finsupp.single k 1
    else Finsupp.single m 1

theorem finitePascal_single (L m : ℕ) :
    finitePascal R L (Finsupp.single m 1) =
      if m < L then ∑ k ∈ Finset.range L, (k.choose m : R) • Finsupp.single k 1
      else Finsupp.single m 1 := by
  simp [finitePascal]

theorem finitePascal_single_apply (L m k : ℕ) :
    finitePascal R L (Finsupp.single m 1) k =
      if m < L then (if k < L then (k.choose m : R) else 0)
      else if m = k then 1 else 0 := by
  rw [finitePascal_single]
  split_ifs <;> simp_all [Finsupp.finsetSum_apply, 
    Finsupp.single_apply, smul_eq_mul, eq_comm]

theorem finitePascal_succ (L : ℕ) :
    finitePascal R (L + 1) =
      (finitePascal R L).comp (linearShears R (raisingStage R L)) := by
  apply (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ext
  intro m
  simp only [Finsupp.coe_basisSingleOne, LinearMap.comp_apply,
    raisingStage_single, map_add, map_smul]
  apply Finsupp.ext
  intro k
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    finitePascal_single_apply]
  by_cases hm : m < L
  · by_cases hk : k < L
    · simp [hm, hk, show m < L + 1 by omega, show L ≠ k by omega]; omega
    · by_cases hkl : k = L
      · subst k
        simp [hm]; omega
      · simp [hm, hk, show ¬ k < L + 1 by omega, Ne.symm hkl]; omega
  · by_cases hml : m = L
    · subst m
      by_cases hk : k < L
      · simp [Nat.choose_eq_zero_of_lt hk, show L ≠ k by omega]
      · by_cases hkl : k = L
        · subst k; simp
        · simp [Ne.symm hkl, show ¬ k < L + 1 by omega]
    · simp [hm, show ¬ m < L + 1 by omega]

noncomputable def raisingSteps : ℕ → List (ℕ × ℕ × R)
  | 0 => []
  | L + 1 => raisingSteps L ++ raisingStage R L

theorem raisingSteps_factorization (L : ℕ) :
    linearShears R (raisingSteps R L) = finitePascal R L := by
  induction L with
  | zero =>
    apply (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ext
    intro m
    simp [raisingSteps, linearShears, finitePascal_single]
  | succ L ih =>
    rw [raisingSteps, linearShears_append, ih, ← finitePascal_succ]

theorem length_raisingSteps (L : ℕ) :
    2 * (raisingSteps R L).length = L * (L - 1) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [raisingSteps, List.length_append, raisingStage,
      List.length_map, Finset.length_toList, Finset.card_range]
    cases L with
    | zero => simp_all
    | succ L =>
      simp only [Nat.succ_sub_one] at ih ⊢
      nlinarith

theorem raisingSteps_oriented (L : ℕ) :
    ∀ s ∈ raisingSteps R L, s.1 < s.2.1 := by
  induction L with
  | zero => simp [raisingSteps]
  | succ L ih =>
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact ih s hs
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
      exact Finset.mem_range.mp (Finset.mem_toList.mp hi)

theorem coordinateDual_single_right (v : OneParticle R) (i : ℕ) :
    coordinateDual R v (Finsupp.single i 1) = v i := by
  rw [coordinateDual_apply]
  by_cases hi : i ∈ v.support
  · simp [Finsupp.single_apply, hi]
  · have hvi : v i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [Finsupp.single_apply, hi, hvi]

theorem shearLinear_adjoint (a : R) (i j : ℕ) (v w : OneParticle R) :
    coordinateDual R (shearLinear R a i j v) w =
      coordinateDual R v (shearLinear R a j i w) := by
  simp only [shearLinear_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, coordinateDual_single, coordinateDual_single_right,
    one_mul, smul_eq_mul]
  ring

def transposedSteps (S : List (ℕ × ℕ × R)) : List (ℕ × ℕ × R) :=
  S.reverse.map fun s => (s.2.1, s.1, s.2.2)

theorem linearShears_adjoint (S : List (ℕ × ℕ × R)) (v w : OneParticle R) :
    coordinateDual R (linearShears R S v) w =
      coordinateDual R v (linearShears R (transposedSteps R S) w) := by
  induction S generalizing w with
  | nil => rfl
  | cons s S ih =>
    rw [linearShears, LinearMap.comp_apply, shearLinear_adjoint, ih]
    simp only [transposedSteps, List.reverse_cons, List.map_append,
      List.map_singleton, linearShears_append, linearShears, LinearMap.comp_apply,
      LinearMap.id_apply]

theorem loweringSteps_pascal_single {L m : ℕ} (hm : m < L) :
    pascal R (Finsupp.single m 1) =
      (-1 : R) ^ m •
        linearShears R (transposedSteps R (raisingSteps R L)) (Finsupp.single m 1) := by
  apply Finsupp.ext
  intro k
  have h := linearShears_adjoint R (raisingSteps R L)
    (Finsupp.single k 1) (Finsupp.single m 1)
  rw [raisingSteps_factorization, coordinateDual_single_right,
    coordinateDual_single, one_mul, finitePascal_single_apply] at h
  rw [pascal_single_apply, Finsupp.smul_apply, smul_eq_mul, ← h]
  by_cases hk : k < L
  · simp [hm, hk]
  · have hmk : m < k := by omega
    simp [hk, Nat.choose_eq_zero_of_lt hmk, show k ≠ m by omega]

theorem transposed_raisingSteps_oriented (L : ℕ) :
    ∀ s ∈ transposedSteps R (raisingSteps R L), s.2.1 < s.1 := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  exact raisingSteps_oriented R L t (List.mem_reverse.mp ht)

noncomputable def signDiagonal : OneParticle R →ₗ[R] OneParticle R :=
  Finsupp.linearCombination R fun i : ℕ => (-1 : R) ^ i • Finsupp.single i 1

@[simp] theorem signDiagonal_single (m : ℕ) :
    signDiagonal R (Finsupp.single m 1) = (-1 : R) ^ m • Finsupp.single m 1 := by
  simp [signDiagonal]

theorem sign_word (I : List ℕ) :
    (I.map fun i => (-1 : R) ^ i • generator R i).prod =
      (I.map fun i => (-1 : R) ^ i).prod • (I.map (generator R)).prod := by
  induction I with
  | nil => simp
  | cons i I ih =>
    simp only [List.map_cons, List.prod_cons, ih, smul_mul_assoc,
      mul_smul_comm, smul_smul, mul_comm]

theorem signDiagonal_basis (I : Finset ℕ) :
    ExteriorAlgebra.map (signDiagonal R) (basis R I) =
      (I.sort.map fun i => (-1 : R) ^ i).prod • basis R I := by
  rw [basis_eq_sorted_prod, map_list_prod, List.map_map]
  have hg (i : ℕ) : ExteriorAlgebra.map (signDiagonal R) (generator R i) =
      (-1 : R) ^ i • generator R i := by
    simp only [generator, ExteriorAlgebra.map_apply_ι, signDiagonal_single, map_smul]
  simpa only [Function.comp_def, hg] using sign_word R I.sort

theorem pascalExterior_basis_factor {L : ℕ} (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < L) :
    pascalExterior R (basis R I) =
      ExteriorAlgebra.map (linearShears R (transposedSteps R (raisingSteps R L)))
        (ExteriorAlgebra.map (signDiagonal R) (basis R I)) := by
  simp only [pascalExterior, basis_eq_sorted_prod, map_list_prod, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  have h := loweringSteps_pascal_single R (hI i (by simpa only [Finset.mem_sort] using hi))
  simpa only [Function.comp_def, generator, ExteriorAlgebra.map_apply_ι,
    signDiagonal_single, map_smul, LinearEquiv.coe_coe] using
      congrArg (ExteriorAlgebra.ι R) h

end Lemmata.FockCircuits.Fock
end

-- ORIGINAL MODULE Lemmata.FockCircuits.Wick
section


set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

open scoped BigOperators

variable (R : Type*) [CommRing R]

noncomputable def normalList (L : List (OneParticle R × OneParticle R)) :
    Fock R →ₗ[R] Fock R :=
  L.rec LinearMap.id fun a l n =>
    (createVector R a.1).comp n +
      (-1 : R) ^ l.length • n.comp (contractVector R a.2)

@[simp] theorem normalList_nil : normalList R [] = LinearMap.id := rfl

@[simp] theorem normalList_cons (a : OneParticle R × OneParticle R)
    (L : List (OneParticle R × OneParticle R)) (x : Fock R) :
    normalList R (a :: L) x = createVector R a.1 (normalList R L x) +
      (-1 : R) ^ L.length • normalList R L (contractVector R a.2 x) := rfl

noncomputable def wickDerivative (v : OneParticle R)
    (L : List (OneParticle R × OneParticle R)) : Fock R →ₗ[R] Fock R :=
  L.rec 0 fun a l d =>
    coordinateDual R v a.1 • normalList R l -
      (createVector R a.1).comp d +
      (-1 : R) ^ l.length • d.comp (contractVector R a.2)

@[simp] theorem wickDerivative_nil (v : OneParticle R) :
    wickDerivative R v [] = 0 := rfl

@[simp] theorem wickDerivative_cons (v : OneParticle R)
    (a : OneParticle R × OneParticle R)
    (L : List (OneParticle R × OneParticle R)) (x : Fock R) :
    wickDerivative R v (a :: L) x =
      coordinateDual R v a.1 • normalList R L x -
        createVector R a.1 (wickDerivative R v L x) +
        (-1 : R) ^ L.length • wickDerivative R v L (contractVector R a.2 x) := rfl

theorem contractVector_normalList (v : OneParticle R)
    (L : List (OneParticle R × OneParticle R)) (x : Fock R) :
    contractVector R v (normalList R L x) = wickDerivative R v L x +
      (-1 : R) ^ L.length • normalList R L (contractVector R v x) := by
  induction L generalizing x with
  | nil => simp
  | cons a L ih =>
    have hs : (-1 : R) ^ L.length * (-1 : R) ^ L.length = 1 := by
      rw [← mul_pow]
      simp
    have hdd : contractVector R v (contractVector R a.2 x) =
        -contractVector R a.2 (contractVector R v x) :=
      eq_neg_iff_add_eq_zero.mpr (contractVector_anticommute R v a.2 x)
    simp only [normalList_cons, wickDerivative_cons, List.length_cons]
    rw [map_add, map_smul, contractVector_createVector, ih, ih, hdd]
    simp only [map_add, map_smul, map_neg, smul_add,
      smul_neg, smul_smul, pow_succ, mul_neg, mul_one, neg_mul, neg_smul,
      hs, one_smul]
    module

theorem field_normalList (a : OneParticle R × OneParticle R)
    (L : List (OneParticle R × OneParticle R)) (x : Fock R) :
    field R a.1 a.2 (normalList R L x) =
      normalList R (a :: L) x + wickDerivative R a.2 L x := by
  change createVector R a.1 (normalList R L x) +
    contractVector R a.2 (normalList R L x) = _
  rw [contractVector_normalList, normalList_cons]
  abel

theorem wickDerivative_eq_sum (v : OneParticle R)
    (L : List (OneParticle R × OneParticle R)) (x : Fock R) :
    wickDerivative R v L x =
      ∑ j : Fin L.length, ((-1 : R) ^ (j : ℕ) * coordinateDual R v L[j].1) •
        normalList R (L.eraseIdx j) x := by
  classical
  induction L generalizing x with
  | nil => simp
  | cons a L ih =>
    rw [wickDerivative_cons, ih, ih]
    simp only [List.length_cons]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero,
      List.eraseIdx_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      List.eraseIdx_cons_succ]
    calc
      _ = coordinateDual R v a.1 • normalList R L x +
          ∑ j : Fin L.length,
            (-createVector R a.1
              (((-1 : R) ^ (j : ℕ) * coordinateDual R v L[j].1) •
                normalList R (L.eraseIdx j) x) +
            (-1 : R) ^ L.length •
              (((-1 : R) ^ (j : ℕ) * coordinateDual R v L[j].1) •
                normalList R (L.eraseIdx j) (contractVector R a.2 x))) := by
        simp only [map_sum, Finset.smul_sum, Finset.sum_add_distrib,
          Finset.sum_neg_distrib]
        abel
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hlen := List.length_eraseIdx_add_one j.isLt
        have hs : (-1 : R) ^ L.length =
            -(-1 : R) ^ (L.eraseIdx j).length := by
          calc
            _ = (-1 : R) ^ ((L.eraseIdx j).length + 1) :=
              congrArg (fun n : ℕ => (-1 : R) ^ n) hlen.symm
            _ = _ := by rw [pow_succ]; simp
        rw [hs, normalList_cons]
        simp only [Fin.getElem_fin, 
          map_smul, smul_add, smul_smul, pow_succ]
        module

theorem field_normalList_eq_sum (a : OneParticle R × OneParticle R)
    (L : List (OneParticle R × OneParticle R)) (x : Fock R) :
    field R a.1 a.2 (normalList R L x) = normalList R (a :: L) x +
      ∑ j : Fin L.length,
        ((-1 : R) ^ (j : ℕ) * coordinateDual R a.2 L[j].1) •
          normalList R (L.eraseIdx j) x := by
  rw [field_normalList, wickDerivative_eq_sum]

theorem normalList_repeat (a : OneParticle R × OneParticle R)
    (L : List (OneParticle R × OneParticle R)) (x : Fock R) :
    normalList R (a :: a :: L) x = 0 := by
  have hs : (-1 : R) ^ L.length * (-1 : R) ^ L.length = 1 := by
    rw [← mul_pow]
    simp
  simp only [normalList_cons, List.length_cons, map_add, map_smul, smul_add,
    smul_smul, pow_succ, mul_neg, mul_one, neg_mul, neg_smul, hs, one_smul,
    createVector_createVector_self, contractVector_contractVector_self, map_zero]
  module

theorem normalList_swap (a b : OneParticle R × OneParticle R)
    (L : List (OneParticle R × OneParticle R)) (x : Fock R) :
    normalList R (a :: b :: L) x + normalList R (b :: a :: L) x = 0 := by
  have hs : (-1 : R) ^ L.length * (-1 : R) ^ L.length = 1 := by
    rw [← mul_pow]
    simp
  have hc := createVector_anticommute R a.1 b.1 (normalList R L x)
  have hd := contractVector_anticommute R b.2 a.2 x
  simp only [normalList_cons, List.length_cons, map_add, map_smul, smul_add,
    smul_smul, pow_succ, mul_neg, mul_one, neg_mul, neg_smul, hs, one_smul]
  calc
    _ = (createVector R a.1 (createVector R b.1 (normalList R L x)) +
          createVector R b.1 (createVector R a.1 (normalList R L x))) -
        normalList R L (contractVector R b.2 (contractVector R a.2 x) +
          contractVector R a.2 (contractVector R b.2 x)) := by
      simp only [map_add]
      module
    _ = 0 := by rw [hc, hd, map_zero, sub_self]

end Lemmata.FockCircuits.Fock
end

-- ORIGINAL MODULE Lemmata.FockCircuits.FiniteShearCircuit
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

theorem exists_projected_shear_circuit {X : Type*} (H : ℕ) (a : R)
    (i j : ℕ) (bank : CircuitFamily R X ↥(fullCutoff H)) :
    ∃ p : CircuitFamily R X ↥(fullCutoff H),
      p.size = bank.size + 2 * stateCount H ∧
      ∀ x : X → R,
        (∑ I, p.eval id x I • basis R I.val) =
          energyProjection R (2 * H)
            (shear R a i j (∑ I, bank.eval id x I • basis R I.val)) := by
  classical
  let T := (energyProjection R (2 * H)).comp (shear R a i j).toLinearMap
  have hcol : ∀ I : ↥(fullCutoff H), ∃ J : ↥(fullCutoff H), ∃ c : R,
      T (basis R I.val) = basis R I.val + c • basis R J.val := by
    intro I
    obtain ⟨J, c, hc, _⟩ := shear_basis_sparse_energy R a i j I.val
    have hI := mem_fullCutoff.mp I.property
    by_cases hJ : doubledEnergy J ≤ 2 * H
    · refine ⟨⟨J, mem_fullCutoff.mpr hJ⟩, c, ?_⟩
      simp [T, hc, hI, hJ]
    · refine ⟨I, 0, ?_⟩
      simp [T, hc, hI, hJ]
  choose target c hc using hcol
  refine ⟨SparseCircuit.scatter bank target c, ?_, ?_⟩
  · simp [stateCount]
  · intro x
    exact SparseCircuit.scatter_realizes_linearMap bank target c x
      (fun I => basis R I.val) T hc

theorem exists_lowering_circuit {X : Type*} (H : ℕ) (a : R)
    {i j : ℕ} (hji : j ≤ i) (bank : CircuitFamily R X ↥(fullCutoff H)) :
    ∃ p : CircuitFamily R X ↥(fullCutoff H),
      p.size = bank.size + 2 * stateCount H ∧
      ∀ x : X → R,
        (∑ I, p.eval id x I • basis R I.val) =
          shear R a i j (∑ I, bank.eval id x I • basis R I.val) := by
  classical
  choose J c hc hJ using fun I : ↥(fullCutoff H) =>
    shear_basis_lowering R a hji I.val
  let target : ↥(fullCutoff H) → ↥(fullCutoff H) := fun I =>
    ⟨J I, mem_fullCutoff.mpr ((hJ I).trans (mem_fullCutoff.mp I.property))⟩
  refine ⟨SparseCircuit.scatter bank target c, ?_, ?_⟩
  · simp [stateCount]
  · intro x
    exact SparseCircuit.scatter_realizes_linearMap bank target c x
      (fun I => basis R I.val) (shear R a i j).toLinearMap hc

theorem projection_realize_cutoff (H : ℕ) (v : ↥(fullCutoff H) → R) :
    energyProjection R (2 * H) (∑ I, v I • basis R I.val) =
      ∑ I, v I • basis R I.val := by
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro I hI
  rw [energyProjection_basis, ite_eq_left (mem_fullCutoff.mp I.property)]

theorem exists_raising_circuit {X : Type*} (H : ℕ)
    (steps : List (ℕ × ℕ × R))
    (horient : ∀ s ∈ steps, s.1 ≤ s.2.1)
    (bank : CircuitFamily R X ↥(fullCutoff H)) :
    ∃ p : CircuitFamily R X ↥(fullCutoff H),
      p.size = bank.size + 2 * stateCount H * steps.length ∧
      ∀ x : X → R,
        (∑ I, p.eval id x I • basis R I.val) =
          energyProjection R (2 * H)
            (ExteriorAlgebra.map (linearShears R steps)
              (∑ I, bank.eval id x I • basis R I.val)) := by
  induction steps with
  | nil =>
    refine ⟨bank, by simp, ?_⟩
    intro x
    simp only [linearShears, ExteriorAlgebra.map_id, AlgHom.id_apply]
    exact (projection_realize_cutoff R H (bank.eval id x)).symm
  | cons s rest ih =>
    have hs : s.1 ≤ s.2.1 := horient s (by simp)
    obtain ⟨q, hq, hqx⟩ := ih (fun t ht => horient t (by simp [ht]))
    obtain ⟨p, hp, hpx⟩ := exists_projected_shear_circuit R H s.2.2 s.1 s.2.1 q
    refine ⟨p, ?_, ?_⟩
    · rw [hp, hq, List.length_cons]
      ring
    · intro x
      rw [hpx, hqx]
      have he := LinearMap.congr_fun (raising_cannot_return R s.2.2 hs (2 * H))
        (ExteriorAlgebra.map (linearShears R rest)
          (∑ I, bank.eval id x I • basis R I.val))
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at he
      rw [he]
      congr 1
      rw [linearShears, ← ExteriorAlgebra.map_comp_map]
      rfl

theorem exists_finitePascal_circuit {X : Type*} (H L : ℕ)
    (bank : CircuitFamily R X ↥(fullCutoff H)) :
    ∃ p : CircuitFamily R X ↥(fullCutoff H),
      p.size = bank.size + stateCount H * (L * (L - 1)) ∧
      ∀ x : X → R,
        (∑ I, p.eval id x I • basis R I.val) =
          energyProjection R (2 * H)
            (ExteriorAlgebra.map (finitePascal R L)
              (∑ I, bank.eval id x I • basis R I.val)) := by
  obtain ⟨p, hp, hpx⟩ := exists_raising_circuit R H (raisingSteps R L)
    (fun s hs => (raisingSteps_oriented R L s hs).le) bank
  refine ⟨p, ?_, ?_⟩
  · rw [hp, show 2 * stateCount H * (raisingSteps R L).length =
        stateCount H * (2 * (raisingSteps R L).length) by ring,
      length_raisingSteps]
  · intro x
    simpa only [raisingSteps_factorization] using hpx x

theorem raisingSteps_homogeneous_diagonal (steps : List (ℕ × ℕ × R))
    (horient : ∀ s ∈ steps, s.1 < s.2.1) (I : Finset ℕ) :
    energyProjection R (doubledEnergy I)
      (ExteriorAlgebra.map (linearShears R steps) (basis R I)) = basis R I := by
  induction steps with
  | nil => simp [linearShears, ExteriorAlgebra.map_id]
  | cons s rest ih =>
    have hs := horient s (by simp)
    have hi := ih (fun t ht => horient t (by simp [ht]))
    have he := LinearMap.congr_fun
      (raising_cannot_return R s.2.2 hs.le (doubledEnergy I))
      (ExteriorAlgebra.map (linearShears R rest) (basis R I))
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at he
    rw [linearShears, ← ExteriorAlgebra.map_comp_map]
    change energyProjection R (doubledEnergy I)
      (shear R s.2.2 s.1 s.2.1 (ExteriorAlgebra.map (linearShears R rest) (basis R I))) = _
    rw [← he, hi]
    exact raising_homogeneous_diagonal R s.2.2 hs I

theorem finitePascal_homogeneous_diagonal (L : ℕ) (I : Finset ℕ) :
    energyProjection R (doubledEnergy I)
      (ExteriorAlgebra.map (finitePascal R L) (basis R I)) = basis R I := by
  rw [← raisingSteps_factorization]
  exact raisingSteps_homogeneous_diagonal R (raisingSteps R L)
    (raisingSteps_oriented R L) I

theorem loweringSteps_preserves_projection (steps : List (ℕ × ℕ × R))
    (horient : ∀ s ∈ steps, s.2.1 ≤ s.1) (E : ℕ) (x : Fock R)
    (hx : energyProjection R E x = x) :
    energyProjection R E (ExteriorAlgebra.map (linearShears R steps) x) =
      ExteriorAlgebra.map (linearShears R steps) x := by
  induction steps with
  | nil => simpa [linearShears, ExteriorAlgebra.map_id] using hx
  | cons s rest ih =>
    have hs := horient s (by simp)
    have hi := ih (fun t ht => horient t (by simp [ht]))
    have he := LinearMap.congr_fun
      (lowering_preserves_projection R s.2.2 hs E)
      (ExteriorAlgebra.map (linearShears R rest) x)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at he
    rw [hi] at he
    rw [linearShears, ← ExteriorAlgebra.map_comp_map]
    simpa only [AlgHom.comp_apply, shear] using he

theorem pascalExterior_basis_energy (I : Finset ℕ) :
    energyProjection R (doubledEnergy I) (pascalExterior R (basis R I)) =
      pascalExterior R (basis R I) := by
  let L := doubledEnergy I + 1
  have hI : ∀ i ∈ I, i < L := by
    intro i hi
    have h := Finset.single_le_sum (f := fun j : ℕ => 2 * j + 1)
      (fun j _ => Nat.zero_le _) hi
    change 2 * i + 1 ≤ doubledEnergy I at h
    dsimp [L]
    omega
  rw [pascalExterior_basis_factor R I hI, signDiagonal_basis, map_smul, map_smul]
  congr 1
  exact loweringSteps_preserves_projection R (transposedSteps R (raisingSteps R L))
    (fun s hs => (transposed_raisingSteps_oriented R L s hs).le)
    (doubledEnergy I) (basis R I) (by simp)

theorem pascalExteriorInverse_basis_energy (I : Finset ℕ) :
    energyProjection R (doubledEnergy I) (pascalExteriorInverse R (basis R I)) =
      pascalExteriorInverse R (basis R I) := by
  simpa only [pascalExteriorInverse_eq] using pascalExterior_basis_energy R I

theorem linearShears_parityProjection (steps : List (ℕ × ℕ × R)) (p : ℕ) (x : Fock R) :
    parityProjection R p (ExteriorAlgebra.map (linearShears R steps) x) =
      ExteriorAlgebra.map (linearShears R steps) (parityProjection R p x) := by
  induction steps generalizing x with
  | nil => simp [linearShears, ExteriorAlgebra.map_id]
  | cons s rest ih =>
    have he := LinearMap.congr_fun (shear_parityProjection R s.2.2 s.1 s.2.1 p)
      (ExteriorAlgebra.map (linearShears R rest) x)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at he
    rw [linearShears, ← ExteriorAlgebra.map_comp_map]
    change parityProjection R p
        (shear R s.2.2 s.1 s.2.1 (ExteriorAlgebra.map (linearShears R rest) x)) =
      shear R s.2.2 s.1 s.2.1
        (ExteriorAlgebra.map (linearShears R rest) (parityProjection R p x))
    rw [he, ih]

theorem pascalExterior_basis_parity {L : ℕ} (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < L) :
    parityProjection R (doubledEnergy I % 2) (pascalExterior R (basis R I)) =
      pascalExterior R (basis R I) := by
  rw [pascalExterior_basis_factor R I hI, signDiagonal_basis, map_smul, map_smul,
    linearShears_parityProjection, parityProjection_basis, ite_eq_left rfl]

theorem pascalExteriorInverse_basis_parity {L : ℕ} (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < L) :
    parityProjection R (doubledEnergy I % 2) (pascalExteriorInverse R (basis R I)) =
      pascalExteriorInverse R (basis R I) := by
  simpa only [pascalExteriorInverse_eq] using pascalExterior_basis_parity R I hI

end Lemmata.FockCircuits.Fock
end

-- ORIGINAL MODULE Lemmata.FockCircuits.Kernel
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.TwoColour

variable (R : Type*) [CommRing R]

noncomputable def left (i : ℕ) : Fock R := Fock.generator R (2 * i)

noncomputable def right (i : ℕ) : Fock R := Fock.generator R (2 * i + 1)

noncomputable def factor (i : ℕ) : Fock R := 1 + left R i * right R i

noncomputable def kernel : ℕ → Fock R
  | 0 => 1
  | N + 1 => factor R N * kernel N

@[simp] theorem kernel_zero : kernel R 0 = 1 := rfl

@[simp] theorem kernel_succ (N : ℕ) :
    kernel R (N + 1) = factor R N * kernel R N := rfl

private theorem generator_swap (i j : ℕ) :
    Fock.generator R i * Fock.generator R j =
      -(Fock.generator R j * Fock.generator R i) :=
  eq_neg_iff_add_eq_zero.mpr (Fock.generator_anticommute R i j)

theorem factor_commutes_generator (i j : ℕ) :
    factor R i * Fock.generator R j = Fock.generator R j * factor R i := by
  have h : (left R i * right R i) * Fock.generator R j =
      Fock.generator R j * (left R i * right R i) := by
    calc
      _ = left R i * (right R i * Fock.generator R j) := mul_assoc _ _ _
      _ = left R i * -(Fock.generator R j * right R i) := by
        rw [right, generator_swap]
      _ = -((left R i * Fock.generator R j) * right R i) := by
        simp only [mul_neg, mul_assoc]
      _ = Fock.generator R j * (left R i * right R i) := by
        rw [left, generator_swap]
        simp only [neg_mul, neg_neg, mul_assoc]
  simp only [factor, add_mul, mul_add, one_mul, mul_one, h]

theorem factor_commutes_right (i j : ℕ) :
    factor R i * right R j = right R j * factor R i :=
  factor_commutes_generator R i (2 * j + 1)

@[simp] theorem right_mul_factor (i : ℕ) : right R i * factor R i = right R i := by
  have h : right R i * (left R i * right R i) = 0 := by
    rw [← mul_assoc, right, left, generator_swap]
    simp only [neg_mul, mul_assoc, Fock.generator_sq, mul_zero, neg_zero]
  simp only [factor, mul_add, mul_one, h, add_zero]

theorem contract_left_right (i j : ℕ) (x : Fock R) :
    Fock.contract R (2 * i) (right R j * x) =
      -(right R j * Fock.contract R (2 * i) x) := by
  have h : 2 * i ≠ 2 * j + 1 := by omega
  simpa only [Fock.create_apply, right, h, ite_false, zero_sub] using
    Fock.contract_create R (2 * i) (2 * j + 1) x

theorem contract_factor (i j : ℕ) (x : Fock R) :
    Fock.contract R (2 * i) (factor R j * x) =
      (if i = j then right R j * x else 0) +
        factor R j * Fock.contract R (2 * i) x := by
  have heq : 2 * i = 2 * j ↔ i = j := by omega
  have h := Fock.contract_create R (2 * i) (2 * j)
    (right R j * x)
  simp only [Fock.create_apply, heq, contract_left_right, mul_neg] at h
  simp only [factor, add_mul, one_mul, map_add, mul_assoc, left]
  rw [h]
  by_cases hij : i = j <;> simp only [hij, ite_true, ite_false] <;> noncomm_ring

theorem contract_kernel_of_le (N i : ℕ) (hNi : N ≤ i) :
    Fock.contract R (2 * i) (kernel R N) = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [kernel_succ, contract_factor]
    have hne : i ≠ N := by omega
    simp only [hne, ite_false, ih (by omega), mul_zero, add_zero]

theorem contract_kernel (N i : ℕ) (hiN : i < N) :
    Fock.contract R (2 * i) (kernel R N) = right R i * kernel R N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [kernel_succ, contract_factor]
    by_cases hi : i = N
    · subst i
      rw [ite_eq_left rfl, contract_kernel_of_le R N N le_rfl]
      simp only [mul_zero, add_zero, ← mul_assoc, right_mul_factor]
    · have hiN' : i < N := by omega
      rw [ite_eq_right hi, zero_add, ih hiN', ← mul_assoc,
        factor_commutes_right, mul_assoc]

noncomputable def leftVector (N : ℕ) (a : Fin N → R) : OneParticle R :=
  ∑ i, a i • Finsupp.single (2 * (i : ℕ)) 1

noncomputable def rightVector (N : ℕ) (a : Fin N → R) : OneParticle R :=
  ∑ i, a i • Finsupp.single (2 * (i : ℕ) + 1) 1

theorem rightVector_even (N : ℕ) (a : Fin N → R) (i : ℕ) :
    rightVector R N a (2 * i) = 0 := by
  simp only [rightVector, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro j hj
  have h : 2 * (j : ℕ) + 1 ≠ 2 * i := by omega
  simp only [Finsupp.single_apply, h, ite_false, mul_zero]

theorem coordinateDual_left_right (N : ℕ) (a b : Fin N → R) :
    Fock.coordinateDual R (leftVector R N a) (rightVector R N b) = 0 := by
  simp only [leftVector, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, Fock.coordinateDual_single, one_mul,
    rightVector_even, smul_zero, Finset.sum_const_zero]

theorem createVector_left (N : ℕ) (a : Fin N → R) :
    ExteriorAlgebra.ι R (leftVector R N a) = ∑ i, a i • left R i := by
  simp only [leftVector, map_sum, map_smul, left, Fock.generator]

theorem createVector_right (N : ℕ) (a : Fin N → R) :
    ExteriorAlgebra.ι R (rightVector R N a) = ∑ i, a i • right R i := by
  simp only [rightVector, map_sum, map_smul, right, Fock.generator]

theorem contractVector_left (N : ℕ) (a : Fin N → R) (x : Fock R) :
    Fock.contractVector R (leftVector R N a) x =
      ∑ i, a i • Fock.contract R (2 * (i : ℕ)) x := by
  let d : OneParticle R →ₗ[R] Fock R →ₗ[R] Fock R :=
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))).comp
      (Fock.coordinateDual R)
  change d (∑ i, a i • Finsupp.single (2 * (i : ℕ)) 1) x = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change a i • Fock.contractVector R (Finsupp.single (2 * (i : ℕ)) 1) x = _
  rw [Fock.contractVector_single]

theorem contractVector_kernel (N : ℕ) (a : Fin N → R) :
    Fock.contractVector R (leftVector R N a) (kernel R N) =
      ExteriorAlgebra.ι R (rightVector R N a) * kernel R N := by
  rw [contractVector_left, createVector_right, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [contract_kernel R N i i.isLt, smul_mul_assoc]

theorem normalList_create_of_orthogonal
    (L : List (OneParticle R × OneParticle R)) (y : OneParticle R) (x : Fock R)
    (h : ∀ a ∈ L, Fock.coordinateDual R a.2 y = 0) :
    Fock.normalList R L (Fock.createVector R y x) =
      (-1 : R) ^ L.length • Fock.createVector R y (Fock.normalList R L x) := by
  induction L generalizing x with
  | nil => simp
  | cons a L ih =>
    have ha : Fock.coordinateDual R a.2 y = 0 := h a (by simp)
    have hL : ∀ b ∈ L, Fock.coordinateDual R b.2 y = 0 :=
      fun b hb => h b (List.mem_cons_of_mem a hb)
    have hcc (z : Fock R) :
        Fock.createVector R a.1 (Fock.createVector R y z) =
          -Fock.createVector R y (Fock.createVector R a.1 z) :=
      eq_neg_iff_add_eq_zero.mpr (Fock.createVector_anticommute R a.1 y z)
    have hdc : Fock.contractVector R a.2 (Fock.createVector R y x) =
        -Fock.createVector R y (Fock.contractVector R a.2 x) := by
      rw [Fock.contractVector_createVector, ha, zero_smul, zero_sub]
    have hs : (-1 : R) ^ L.length * (-1 : R) ^ L.length = 1 := by
      rw [← mul_pow]
      simp
    simp only [Fock.normalList_cons, List.length_cons]
    rw [ih _ hL, hdc, map_neg, ih _ hL]
    simp only [map_smul, hcc, pow_succ, mul_neg, mul_one, neg_smul,
      smul_neg, smul_add, smul_smul, hs, one_smul, map_add]
    match_scalars <;>
      rcases neg_one_pow_eq_or R L.length with hsign | hsign <;>
      simp [hsign]

noncomputable def colouredList (N : ℕ) (L : List ((Fin N → R) × (Fin N → R))) :
    List (OneParticle R × OneParticle R) :=
  L.map fun a => (leftVector R N a.1, leftVector R N a.2)

noncomputable def colouredProduct (N : ℕ) (L : List ((Fin N → R) × (Fin N → R))) :
    Fock R :=
  (L.map fun a => ExteriorAlgebra.ι R (leftVector R N a.1) +
    ExteriorAlgebra.ι R (rightVector R N a.2)).prod

theorem normalList_kernel (N : ℕ) (L : List ((Fin N → R) × (Fin N → R))) :
    Fock.normalList R (colouredList R N L) (kernel R N) =
      colouredProduct R N L * kernel R N := by
  induction L with
  | nil => simp [colouredList, colouredProduct]
  | cons a L ih =>
    have horth : ∀ b ∈ colouredList R N L,
        Fock.coordinateDual R b.2 (rightVector R N a.2) = 0 := by
      intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      exact coordinateDual_left_right R N c.2 a.2
    have hmove := normalList_create_of_orthogonal R (colouredList R N L)
      (rightVector R N a.2) (kernel R N) horth
    have hs : (-1 : R) ^ L.length * (-1 : R) ^ L.length = 1 := by
      rw [← mul_pow]
      simp
    simp only [colouredList, List.map_cons, Fock.normalList_cons, List.length_map]
    rw [contractVector_kernel]
    change ExteriorAlgebra.ι R (leftVector R N a.1) *
        Fock.normalList R (colouredList R N L) (kernel R N) +
      (-1 : R) ^ L.length • Fock.normalList R (colouredList R N L)
        (Fock.createVector R (rightVector R N a.2) (kernel R N)) = _
    rw [hmove]
    simp only [colouredList, List.length_map] at hs ⊢
    rw [smul_smul, hs, one_smul]
    simp only [Fock.createVector_apply]
    simp only [colouredList] at ih
    rw [← add_mul, ih]
    simp only [colouredProduct, List.map_cons, List.prod_cons, mul_assoc]

end Lemmata.FockCircuits.TwoColour
end

-- ORIGINAL MODULE Lemmata.FockCircuits.Matching
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Matching

structure Term (α : Type*) where
  sign : ℤ
  pairs : List (α × α)
  remaining : List α

variable {α : Type*}

def unmatched (a : α) (t : Term α) : Term α :=
  ⟨t.sign, t.pairs, a :: t.remaining⟩

@[simp] theorem unmatched_remaining (a : α) (t : Term α) :
    (unmatched a t).remaining = a :: t.remaining := rfl

def paired (a b : α) (s : ℕ) (t : Term α) : Term α :=
  ⟨(-1) ^ s * t.sign, (a, b) :: t.pairs, t.remaining⟩

@[simp] theorem paired_remaining (a b : α) (s : ℕ) (t : Term α) :
    (paired a b s t).remaining = t.remaining := rfl

def terms : List α → List α → List (Term α)
  | [], B => [⟨1, [], B⟩]
  | a :: A, B =>
    (terms A B).map (unmatched a) ++
      (List.ofFn fun j : Fin B.length =>
        (terms A (B.eraseIdx j)).map (paired a B[j] (A.length + (j : ℕ)))).flatten

theorem term_length {A B : List α} {t : Term α} (ht : t ∈ terms A B) :
    t.remaining.length + 2 * t.pairs.length = A.length + B.length := by
  induction A generalizing B t with
  | nil =>
    simp only [terms, List.mem_singleton] at ht
    subst t
    simp
  | cons a A ih =>
    simp only [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      simp only [unmatched, List.length_cons]
      omega
    · obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      have he := List.length_eraseIdx_add_one j.isLt
      simp only [paired, List.length_cons]
      omega

def weight (ν : α → ℕ) (A : List α) : ℕ := (A.map fun a => 2 * ν a + 1).sum

def pole (ν : α → ℕ) (t : Term α) : ℕ :=
  (t.pairs.map fun p => ν p.1 + ν p.2 + 1).sum

@[simp] theorem pole_unmatched (ν : α → ℕ) (a : α) (t : Term α) :
    pole ν (unmatched a t) = pole ν t := rfl

@[simp] theorem pole_paired (ν : α → ℕ) (a b : α) (s : ℕ) (t : Term α) :
    pole ν (paired a b s t) = ν a + ν b + 1 + pole ν t := rfl

@[simp] theorem weight_nil (ν : α → ℕ) : weight ν [] = 0 := rfl

@[simp] theorem weight_cons (ν : α → ℕ) (a : α) (A : List α) :
    weight ν (a :: A) = 2 * ν a + 1 + weight ν A := rfl

theorem weight_eraseIdx (ν : α → ℕ) (B : List α) (j : Fin B.length) :
    weight ν (B.eraseIdx j) + (2 * ν B[j] + 1) = weight ν B := by
  induction B with
  | nil => exact Fin.elim0 j
  | cons b B ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Nat.add_comm]
    · simpa only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ,
        List.eraseIdx_cons_succ, weight_cons, Nat.add_assoc] using
        congrArg (fun n : ℕ => 2 * ν b + 1 + n) (ih j)

theorem term_energy (ν : α → ℕ) {A B : List α} {t : Term α}
    (ht : t ∈ terms A B) :
    2 * pole ν t + weight ν t.remaining = weight ν A + weight ν B := by
  induction A generalizing B t with
  | nil =>
    simp only [terms, List.mem_singleton] at ht
    subst t
    simp [pole]
  | cons a A ih =>
    simp only [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      simp only [pole_unmatched, unmatched_remaining, weight_cons]
      omega
    · obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      have he := weight_eraseIdx ν B j
      simp only [pole_paired, paired_remaining, weight_cons]
      omega

theorem sum_map_eraseIdx (w : α → ℕ) (A : List α) (j : Fin A.length) :
    ((A.eraseIdx j).map w).sum + w A[j] = (A.map w).sum := by
  induction A with
  | nil => exact Fin.elim0 j
  | cons a A ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Nat.add_comm]
    · simpa only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ,
        List.eraseIdx_cons_succ, List.map_cons, List.sum_cons, Nat.add_assoc] using
        congrArg (fun n : ℕ => w a + n) (ih j)

theorem term_weight_conservation (w : α → ℕ) {A B : List α} {t : Term α}
    (ht : t ∈ terms A B) :
    (t.remaining.map w).sum + (t.pairs.map fun p => w p.1 + w p.2).sum =
      (A.map w).sum + (B.map w).sum := by
  induction A generalizing B t with
  | nil =>
    simp only [terms, List.mem_singleton] at ht
    subst t
    simp
  | cons a A ih =>
    simp only [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      simp only [unmatched, List.map_cons, List.sum_cons]
      omega
    · obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      have he := sum_map_eraseIdx w B j
      simp only [paired, List.map_cons, List.sum_cons]
      omega

theorem pair_mem_sources {A B : List α} {t : Term α}
    (ht : t ∈ terms A B) {p : α × α} (hp : p ∈ t.pairs) : p.1 ∈ A ∧ p.2 ∈ B := by
  induction A generalizing B t with
  | nil =>
    simp only [terms, List.mem_singleton] at ht
    subst t
    simp at hp
  | cons a A ih =>
    simp only [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs hp
      exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩
    · obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      change p ∈ (a, B[j]) :: s.pairs at hp
      rcases List.mem_cons.mp hp with he | hp
      · subst p
        exact ⟨by simp, List.getElem_mem j.isLt⟩
      · have h := ih hs hp
        exact ⟨List.mem_cons_of_mem _ h.1, List.eraseIdx_subset h.2⟩

theorem length_le_weight (ν : α → ℕ) (A : List α) : A.length ≤ weight ν A := by
  induction A with
  | nil => simp
  | cons a A ih => simp only [List.length_cons, weight_cons]; omega

theorem incomplete_pole_bound (ν : α → ℕ) {A B : List α} {t : Term α}
    (ht : t ∈ terms A B) (hparity : Even (A.length + B.length))
    (hne : t.remaining ≠ []) :
    pole ν t ≤ (weight ν A + weight ν B) / 2 - 1 := by
  have hc := term_length ht
  have he := term_energy ν ht
  have hw := length_le_weight ν t.remaining
  have hn := List.length_pos_iff.mpr hne
  rw [Nat.even_iff] at hparity
  omega

variable (R : Type*) [CommRing R]

theorem term_parity {A B : List α} {t : Term α} (ht : t ∈ terms A B) :
    (-1 : R) ^ t.remaining.length = (-1 : R) ^ (A.length + B.length) := by
  have h := term_length ht
  calc
    _ = (-1 : R) ^ t.remaining.length * ((-1 : R) ^ 2) ^ t.pairs.length := by simp
    _ = (-1 : R) ^ (t.remaining.length + 2 * t.pairs.length) := by
      rw [← pow_mul, ← pow_add]
    _ = _ := by rw [h]

def coefficient (κ : α → α → R) (t : Term α) : R :=
  (t.sign : R) * (t.pairs.map fun p => κ p.1 p.2).prod

@[simp] theorem coefficient_unmatched (κ : α → α → R) (a : α) (t : Term α) :
    coefficient R κ (unmatched a t) = coefficient R κ t := rfl

@[simp] theorem coefficient_paired (κ : α → α → R) (a b : α) (s : ℕ) (t : Term α) :
    coefficient R κ (paired a b s t) =
      ((-1 : R) ^ s * κ a b) * coefficient R κ t := by
  simp [coefficient, paired, mul_assoc, mul_comm, mul_left_comm]

noncomputable def evaluate (κ : α → α → R) (u v : α → OneParticle R)
    (T : List (Term α)) (x : Fock R) : Fock R :=
  (T.map fun t => coefficient R κ t •
    Fock.normalList R (t.remaining.map fun a => (u a, v a)) x).sum

@[simp] theorem evaluate_nil (κ : α → α → R) (u v : α → OneParticle R) (x : Fock R) :
    evaluate R κ u v [] x = 0 := rfl

@[simp] theorem evaluate_cons (κ : α → α → R) (u v : α → OneParticle R)
    (t : Term α) (T : List (Term α)) (x : Fock R) :
    evaluate R κ u v (t :: T) x = coefficient R κ t •
      Fock.normalList R (t.remaining.map fun a => (u a, v a)) x +
        evaluate R κ u v T x := rfl

theorem evaluate_append (κ : α → α → R) (u v : α → OneParticle R)
    (T U : List (Term α)) (x : Fock R) :
    evaluate R κ u v (T ++ U) x =
      evaluate R κ u v T x + evaluate R κ u v U x := by
  simp [evaluate]

theorem evaluate_paired (κ : α → α → R) (u v : α → OneParticle R)
    (a b : α) (s : ℕ) (T : List (Term α)) (x : Fock R) :
    evaluate R κ u v (T.map (paired a b s)) x =
      ((-1 : R) ^ s * κ a b) • evaluate R κ u v T x := by
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons, evaluate_cons, coefficient_paired, paired_remaining,
      smul_add, smul_smul, ih]

theorem evaluate_unmatched (κ : α → α → R) (u v : α → OneParticle R)
    (a : α) (T : List (Term α)) (s : R)
    (h : ∀ t ∈ T, (-1 : R) ^ t.remaining.length = s) (x : Fock R) :
    evaluate R κ u v (T.map (unmatched a)) x =
      Fock.createVector R (u a) (evaluate R κ u v T x) +
        s • evaluate R κ u v T (Fock.contractVector R (v a) x) := by
  induction T with
  | nil => simp
  | cons t T ih =>
    have ht := h t (by simp)
    have hT : ∀ t ∈ T, (-1 : R) ^ t.remaining.length = s :=
      fun t ht => h t (List.mem_cons_of_mem _ ht)
    simp only [List.map_cons, evaluate_cons, coefficient_unmatched, unmatched_remaining,
      Fock.normalList_cons, List.length_map, ht]
    rw [ih hT]
    simp only [map_add, map_smul, smul_add, smul_smul]
    module

theorem evaluate_flatten (κ : α → α → R) (u v : α → OneParticle R)
    (T : List (List (Term α))) (x : Fock R) :
    evaluate R κ u v T.flatten x =
      (T.map fun t => evaluate R κ u v t x).sum := by
  induction T with
  | nil => simp
  | cons t T ih => simp [evaluate_append, ih]

theorem evaluate_terms_cons (κ : α → α → R) (u v : α → OneParticle R)
    (a : α) (A B : List α) (x : Fock R) :
    evaluate R κ u v (terms (a :: A) B) x =
      Fock.createVector R (u a) (evaluate R κ u v (terms A B) x) +
        (-1 : R) ^ (A.length + B.length) •
          evaluate R κ u v (terms A B) (Fock.contractVector R (v a) x) +
      ∑ j : Fin B.length, ((-1 : R) ^ (A.length + (j : ℕ)) * κ a B[j]) •
        evaluate R κ u v (terms A (B.eraseIdx j)) x := by
  classical
  rw [terms, evaluate_append, evaluate_unmatched R κ u v a _ _
    (fun t ht => term_parity R ht), evaluate_flatten]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, evaluate_paired]

theorem contract_normalList_map (u v : α → OneParticle R) (d : OneParticle R)
    (B : List α) (x : Fock R) :
    Fock.contractVector R d (Fock.normalList R (B.map fun a => (u a, v a)) x) =
      (∑ j : Fin B.length,
        ((-1 : R) ^ (j : ℕ) * Fock.coordinateDual R d (u B[j])) •
          Fock.normalList R ((B.eraseIdx j).map fun a => (u a, v a)) x) +
      (-1 : R) ^ B.length •
        Fock.normalList R (B.map fun a => (u a, v a)) (Fock.contractVector R d x) := by
  have h := Fock.contractVector_normalList R d (B.map fun a => (u a, v a)) x
  rw [Fock.wickDerivative_eq_sum] at h
  have hs :
      (∑ j : Fin (B.map fun a => (u a, v a)).length,
        ((-1 : R) ^ (j : ℕ) *
          Fock.coordinateDual R d (B.map fun a => (u a, v a))[j].1) •
          Fock.normalList R ((B.map fun a => (u a, v a)).eraseIdx j) x) =
      ∑ j : Fin B.length,
        ((-1 : R) ^ (j : ℕ) * Fock.coordinateDual R d (u B[j])) •
          Fock.normalList R ((B.eraseIdx j).map fun a => (u a, v a)) x := by
    apply Fintype.sum_equiv (finCongr (show
      (B.map fun a => (u a, v a)).length = B.length by simp))
    intro j
    simp [Fin.getElem_fin, List.getElem_map, List.eraseIdx_map]
  rw [hs] at h
  simpa only [List.length_map] using h

theorem normalList_product (u v : α → OneParticle R) (A B : List α) (x : Fock R) :
    Fock.normalList R (A.map fun a => (u a, v a))
        (Fock.normalList R (B.map fun a => (u a, v a)) x) =
      evaluate R (fun a b => Fock.coordinateDual R (v a) (u b)) u v (terms A B) x := by
  classical
  induction A generalizing B x with
  | nil => simp [terms, evaluate, coefficient]
  | cons a A ih =>
    rw [evaluate_terms_cons]
    simp only [List.map_cons, Fock.normalList_cons, List.length_map]
    rw [contract_normalList_map]
    simp only [map_add, map_sum, map_smul, Finset.smul_sum, smul_add, smul_smul]
    simp only [ih]
    simp only [pow_add, mul_assoc]
    module

section ChangeForm

variable {M : Type*} [AddCommGroup M] [Module R M]

def alternatingPart (B : LinearMap.BilinForm R M) : LinearMap.BilinForm R M :=
  B - B.flip

@[simp] theorem alternatingPart_apply (B : LinearMap.BilinForm R M) (x y : M) :
    alternatingPart R B x y = B x y - B y x := rfl

theorem alternatingPart_isAlt (B : LinearMap.BilinForm R M) :
    (alternatingPart R B).IsAlt := by
  intro x
  exact sub_self (B x x)

variable {N : Type*} [AddCommGroup N] [Module R N]

def forwardForm (γ : M →ₗ[R] N →ₗ[R] R) : LinearMap.BilinForm R (M × N) :=
  LinearMap.mk₂ R (fun x y => γ x.1 y.2)
    (by intro x x' y; simp)
    (by intro c x y; simp)
    (by intro x y y'; simp)
    (by intro c x y; simp)

def crossForm (γ : M →ₗ[R] N →ₗ[R] R) : LinearMap.BilinForm R (M × N) :=
  alternatingPart R (forwardForm R γ)

@[simp] theorem crossForm_apply (γ : M →ₗ[R] N →ₗ[R] R) (x y : M × N) :
    crossForm R γ x y = γ x.1 y.2 - γ y.1 x.2 := rfl

theorem crossForm_isAlt (γ : M →ₗ[R] N →ₗ[R] R) : (crossForm R γ).IsAlt :=
  alternatingPart_isAlt R _

@[simp] theorem crossForm_left_right (γ : M →ₗ[R] N →ₗ[R] R) (x : M) (y : N) :
    crossForm R γ (x, 0) (0, y) = γ x y := by simp

@[simp] theorem crossForm_right_left (γ : M →ₗ[R] N →ₗ[R] R) (x : M) (y : N) :
    crossForm R γ (0, y) (x, 0) = -γ x y := by simp

@[simp] theorem crossForm_left_left (γ : M →ₗ[R] N →ₗ[R] R) (x y : M) :
    crossForm R γ (x, 0) (y, 0) = 0 := by simp

@[simp] theorem crossForm_right_right (γ : M →ₗ[R] N →ₗ[R] R) (x y : N) :
    crossForm R γ (0, x) (0, y) = 0 := by simp

theorem negative_form_zero (B : LinearMap.BilinForm R M) (hB : B.IsAlt) :
    (-B).toQuadraticMap = (0 : QuadraticForm R M) - 0 := by
  rw [sub_self]
  apply LinearMap.BilinMap.toQuadraticMap_eq_zero.mpr
  intro x
  change -(B x x) = 0
  rw [hB x, neg_zero]

noncomputable def twist (B : LinearMap.BilinForm R M) (hB : B.IsAlt) :
    ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  CliffordAlgebra.changeForm (negative_form_zero R B hB)

@[simp] theorem twist_one (B : LinearMap.BilinForm R M) (hB : B.IsAlt) :
    twist R B hB 1 = 1 := by
  unfold twist
  exact CliffordAlgebra.changeForm_one _

@[simp] theorem twist_ι (B : LinearMap.BilinForm R M) (hB : B.IsAlt) (m : M) :
    twist R B hB (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι R m := by
  unfold twist
  exact CliffordAlgebra.changeForm_ι _ _

theorem twist_ι_mul (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (m : M) (x : ExteriorAlgebra R M) :
    twist R B hB (ExteriorAlgebra.ι R m * x) =
      ExteriorAlgebra.ι R m * twist R B hB x +
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B m)
          (twist R B hB x) := by
  simp only [twist, CliffordAlgebra.changeForm_ι_mul, LinearMap.neg_apply,
    map_neg, sub_neg_eq_add]

theorem twist_two (B : LinearMap.BilinForm R M) (hB : B.IsAlt) (m n : M) :
    twist R B hB (ExteriorAlgebra.ι R m * ExteriorAlgebra.ι R n) =
      ExteriorAlgebra.ι R m * ExteriorAlgebra.ι R n +
        algebraMap R (ExteriorAlgebra R M) (B m n) := by
  rw [twist_ι_mul, twist_ι, CliffordAlgebra.contractLeft_ι]

theorem twist_block_exchange (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (m n : ℕ) (a : Fin m → M) (b : Fin n → M) :
    twist R B hB (ExteriorAlgebra.ιMulti R m a * ExteriorAlgebra.ιMulti R n b) =
      ((-1 : ℤˣ) ^ (m * n)) •
        twist R B hB (ExteriorAlgebra.ιMulti R n b * ExteriorAlgebra.ιMulti R m a) := by
  simpa only [Units.smul_def, map_zsmul, Nat.mul_comm] using
    congrArg (twist R B hB) (ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm R a b)

end ChangeForm

end Lemmata.FockCircuits.Matching
end

-- ORIGINAL MODULE Lemmata.FockCircuits.FiniteIdentity
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

abbrev Index (L : ℕ) := ↥((Finset.range L).powerset)

abbrev State (R : Type*) (L : ℕ) := Index L → R

def colourIndex (I J : Finset ℕ) : Finset (ℕ ⊕ₗ ℕ) :=
  I.image (fun i => toLex (Sum.inl i)) ∪ J.image (fun j => toLex (Sum.inr j))

def dualSign (I : Finset ℕ) : ℤ := (-1) ^ (I.card * (I.card - 1) / 2)

theorem dualSign_mul_self (I : Finset ℕ) : dualSign I * dualSign I = 1 := by
  simp only [dualSign, ← mul_pow]
  simp

theorem dualSign_insert {i : ℕ} {I : Finset ℕ} (hi : i ∉ I) :
    dualSign (insert i I) = (-1 : ℤ) ^ I.card * dualSign I := by
  simp only [dualSign, Finset.card_insert_of_notMem hi, ← Nat.choose_two_right]
  rw [Nat.choose_succ_succ, Nat.choose_one_right, pow_add]

def sigma (W : ℕ) : ℤ := (-1) ^ W

def shift (W : ℕ) (k : Fin W) : ℤ := 2 * (k : ℕ) + 2 - W

def markCoefficient (W w : ℕ) (k : Fin W) : ℤ :=
  (-1) ^ (W + (k : ℕ) + 1) * (((W + w) / 2 - 1).choose k : ℤ)

def weightCoefficient (W w : ℕ) (k : Fin W) : ℤ :=
  (-1) ^ (k : ℕ) * (((W + w) / 2 - 1).choose k : ℤ)

theorem shift_bounds (W : ℕ) (k : Fin W) :
    2 - (W : ℤ) ≤ shift W k ∧ shift W k ≤ W := by
  have hk := k.isLt
  simp only [shift]
  omega

theorem shift_parity (W : ℕ) (k : Fin W) : (shift W k + W) % 2 = 0 := by
  simp only [shift]
  omega

theorem sigma_mul_self (W : ℕ) : sigma W * sigma W = 1 := by
  simp only [sigma, ← mul_pow]
  simp

theorem markCoefficient_eq_neg_sigma (W w : ℕ) (k : Fin W) :
    markCoefficient W w k =
      -sigma W * ((-1 : ℤ) ^ (k : ℕ) * (((W + w) / 2 - 1).choose k : ℤ)) := by
  simp [markCoefficient, sigma, pow_add, mul_assoc]

theorem marked_supercommutator (W w : ℕ) (k : Fin W) (x y : ℤ) :
    markCoefficient W w k * (y - sigma W * x) =
      ((-1 : ℤ) ^ (k : ℕ) * (((W + w) / 2 - 1).choose k : ℤ)) *
        (x - sigma W * y) := by
  rw [markCoefficient_eq_neg_sigma]
  calc
    _ = (sigma W * sigma W) *
          ((-1 : ℤ) ^ (k : ℕ) * (((W + w) / 2 - 1).choose k : ℤ)) * x -
        sigma W *
          ((-1 : ℤ) ^ (k : ℕ) * (((W + w) / 2 - 1).choose k : ℤ)) * y := by ring
    _ = _ := by rw [sigma_mul_self]; ring

theorem source_sum_two_le {W w : ℕ} (hW : 0 < W)
    (hparity : w % 2 = W % 2) : 2 ≤ W + w := by omega

theorem binomial_upper_lt {W w : ℕ} (hW : 0 < W) (hw : w ≤ W) :
    (W + w) / 2 - 1 < W := by omega

theorem forward_tail_negative (L e W otherB : ℕ)
    (hcut : e + W ≤ 2 * L) :
    (e : ℤ) + W - 2 * L - 3 - otherB < 0 := by omega

theorem reverse_tail_positive (L e W w : ℕ)
    (hcut : e + W ≤ 2 * L) (hw : w ≤ W) :
    0 < 2 * (L : ℤ) + 1 - e - w := by omega

theorem contraction_reversal_sign (m n : ℕ) :
    Fock.contractionCoefficient n m * (-1 : ℤ) ^ (m + n + 1) =
      -Fock.contractionCoefficient m n := by
  have hc : (n + m).choose n = (m + n).choose m := by
    rw [Nat.choose_symm_add (a := n) (b := m), Nat.add_comm n m]
  have hs : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
    rw [← mul_pow]
    simp
  unfold Fock.contractionCoefficient
  rw [hc]
  simp only [pow_add, pow_one]
  calc
    _ = -(((-1 : ℤ) ^ n * (-1 : ℤ) ^ n) *
          ((-1 : ℤ) ^ m * ((m + n).choose m : ℤ))) := by ring
    _ = _ := by rw [hs]; ring

variable (R : Type*) [CommRing R]

noncomputable def colourBasis :
    Module.Basis (Finset (ℕ ⊕ₗ ℕ)) R (Fock R) :=
  ((Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).reindex
    (Equiv.natSumNatEquivNat.symm.trans toLex)).ExteriorAlgebra

noncomputable def substitution (L : ℕ) : OneParticle R →ₗ[R] OneParticle R :=
  Finsupp.linearCombination R fun m : ℕ =>
    TwoColour.leftVector R L (fun k => (positiveCoefficient m k : R)) +
      TwoColour.rightVector R L (fun k => (negativeCoefficient m k : R))

@[simp] theorem substitution_single (L m : ℕ) :
    substitution R L (Finsupp.single m 1) =
      TwoColour.leftVector R L (fun k => (positiveCoefficient m k : R)) +
        TwoColour.rightVector R L (fun k => (negativeCoefficient m k : R)) := by
  simp [substitution]

noncomputable def sourceWord (L : ℕ) (I : Index L) :
    List ((Fin L → R) × (Fin L → R)) :=
  I.val.sort.map fun m =>
    ((fun k => (positiveCoefficient m k : R)), (fun k => (negativeCoefficient m k : R)))

theorem substitution_basis (L : ℕ) (I : Index L) :
    ExteriorAlgebra.map (substitution R L) (Fock.basis R I.val) =
      TwoColour.colouredProduct R L (sourceWord R L I) := by
  rw [Fock.basis_eq_sorted_prod, map_list_prod]
  unfold sourceWord TwoColour.colouredProduct
  rw [List.map_map, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro m hm
  simp [Fock.generator, substitution_single]

noncomputable def realize (L : ℕ) : State R L →ₗ[R] Fock R where
  toFun v := ∑ I, v I • Fock.basis R I.val
  map_add' v w := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply]

@[simp] theorem realize_single (L : ℕ) (I : Index L) (c : R) :
    realize R L (Pi.single I c) = c • Fock.basis R I.val := by
  classical
  simp [realize, Pi.single_apply, eq_comm]

noncomputable def kernel (L : ℕ) (v : State R L) : Fock R :=
  ExteriorAlgebra.map (substitution R L) (realize R L v) * TwoColour.kernel R L

theorem kernel_single (L : ℕ) (I : Index L) (c : R) :
    kernel R L (Pi.single I c) = c •
      Fock.normalList R (TwoColour.colouredList R L (sourceWord R L I))
        (TwoColour.kernel R L) := by
  rw [kernel, realize_single, map_smul, smul_mul_assoc, substitution_basis]
  rw [TwoColour.normalList_kernel]

noncomputable def matrix (L : ℕ) (v : State R L) : Matrix (Index L) (Index L) R :=
  fun I J => (dualSign J.val : R) *
    (colourBasis R).repr (kernel R L v) (colourIndex I.val J.val)

noncomputable def diagonal (L : ℕ) (r : ℤ) (v : State R L) :
    Matrix (Index L) (Index L) R :=
  fun I J => if (doubledEnergy I.val : ℤ) - doubledEnergy J.val = r then
    matrix R L v I J else 0

noncomputable def mark (L W : ℕ) (k : Fin W) : State R L →ₗ[R] State R L where
  toFun v I := (markCoefficient W (doubledEnergy I.val) k : R) * v I
  map_add' v w := by ext I; simp [mul_add]
  map_smul' c v := by ext I; simp [smul_eq_mul, mul_left_comm]

@[simp] theorem mark_apply (L W : ℕ) (k : Fin W) (v : State R L) (I : Index L) :
    mark R L W k v I = (markCoefficient W (doubledEnergy I.val) k : R) * v I := rfl

@[simp] theorem kernel_add (L : ℕ) (v w : State R L) :
    kernel R L (v + w) = kernel R L v + kernel R L w := by
  simp [kernel, add_mul]

@[simp] theorem matrix_add (L : ℕ) (v w : State R L) :
    matrix R L (v + w) = matrix R L v + matrix R L w := by
  ext I J
  simp [matrix, mul_add]

noncomputable def weightPolynomial (W w : ℕ) : LaurentPolynomial R :=
  ∑ k : Fin W,
    LaurentPolynomial.C (weightCoefficient W w k : R) *
      LaurentPolynomial.T ((W : ℤ) + w - 2 - 2 * (k : ℕ))

theorem weightPolynomial_constantTerm (W w : ℕ) (r : ℤ) (c : R) :
    (weightPolynomial R W w *
        (LaurentPolynomial.C c * LaurentPolynomial.T (r - w))).coeff 0 =
      ∑ k : Fin W, if r = shift W k then (weightCoefficient W w k : R) * c else 0 := by
  classical
  rw [weightPolynomial, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  have he : ((W : ℤ) + w - 2 - 2 * (k : ℕ)) + (r - w) = 0 ↔ r = shift W k := by
    simp only [shift]
    omega
  simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, he]

theorem binomial_sum_padded (d W : ℕ) (hdW : d < W) (x y : LaurentPolynomial R) :
    (x + y) ^ d = ∑ k : Fin W, x ^ (k : ℕ) * y ^ (d - (k : ℕ)) * (d.choose k : ℕ) := by
  classical
  rw [← Finset.sum_range (fun k : ℕ => x ^ k * y ^ (d - k) * (d.choose k : ℕ)), add_pow]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hkW hk
  have hk' : d + 1 ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
  have hdk : d < k := by omega
  simp [Nat.choose_eq_zero_of_lt hdk]

theorem weightPolynomial_eq_power (W w : ℕ) (hW : 0 < W) (hw : w ≤ W)
    (hparity : w % 2 = W % 2) :
    weightPolynomial R W w =
      (LaurentPolynomial.T 2 - 1) ^ ((W + w) / 2 - 1) := by
  classical
  let d := (W + w) / 2 - 1
  have hsum := source_sum_two_le hW hparity
  have hd : 2 * d + 2 = W + w := by dsimp [d]; omega
  have hdW : d < W := binomial_upper_lt hW hw
  have hbin := binomial_sum_padded R d W hdW (-1) (LaurentPolynomial.T 2)
  have hbase : (-1 : LaurentPolynomial R) + LaurentPolynomial.T 2 =
      LaurentPolynomial.T 2 - 1 := by ring
  rw [hbase] at hbin
  rw [hbin]
  unfold weightPolynomial
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hkd : (k : ℕ) ≤ d
  · have hexp : (W : ℤ) + w - 2 - 2 * (k : ℕ) = ((d - (k : ℕ) : ℕ) : ℤ) * 2 := by omega
    rw [hexp]
    simp only [weightCoefficient, map_mul, map_pow, map_neg, map_one,
      map_natCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, LaurentPolynomial.T_pow]
    ring
  · have hdk : d < (k : ℕ) := by omega
    have hz : ((W + w) / 2 - 1).choose k = 0 := Nat.choose_eq_zero_of_lt hdk
    simp [weightCoefficient, hz, Nat.choose_eq_zero_of_lt hdk]

noncomputable def inversePrefix (d M : ℕ) : Polynomial R :=
  ∑ j ∈ Finset.range M, Polynomial.monomial j (((d + j).choose d : ℕ) : R)

@[simp] theorem inversePrefix_coeff (d M n : ℕ) :
    (inversePrefix R d M).coeff n = if n < M then ((d + n).choose d : R) else 0 := by
  classical
  simp [inversePrefix, Finsupp.single_apply, eq_comm]

theorem inversePrefix_eq_trunc (d M : ℕ) :
    inversePrefix R d M =
      PowerSeries.trunc M (PowerSeries.mk fun j => ((d + j).choose d : R)) := by
  ext n
  simp [inversePrefix_coeff, PowerSeries.coeff_trunc]

theorem inversePrefix_mul_coeff (d M n : ℕ) (hn : n < M) :
    (inversePrefix R d M * (1 - Polynomial.X) ^ (d + 1)).coeff n =
      if n = 0 then 1 else 0 := by
  let f : PowerSeries R := PowerSeries.mk fun j => ((d + j).choose d : R)
  have h := congrArg (fun p : Polynomial R => p.coeff n)
    (PowerSeries.trunc_trunc_mul (n := M) f ((1 - PowerSeries.X) ^ (d + 1)))
  simp only [PowerSeries.coeff_trunc, hn, ite_true] at h
  have hf : f * (1 - PowerSeries.X) ^ (d + 1) = 1 :=
    PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one R d
  rw [hf] at h
  rw [← Polynomial.coeff_coe]
  simpa only [f, inversePrefix_eq_trunc, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, PowerSeries.coeff_one] using h

theorem inversePrefix_boundary_dvd (d M : ℕ) :
    Polynomial.X ^ M ∣ inversePrefix R d M * (1 - Polynomial.X) ^ (d + 1) - 1 := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro n hn
  rw [Polynomial.coeff_sub, inversePrefix_mul_coeff R d M n hn, Polynomial.coeff_one]
  simp

def UpperBound (p : LaurentPolynomial R) (a : ℤ) : Prop :=
  ∀ i ∈ p.coeff.support, i ≤ a

def LowerBound (p : LaurentPolynomial R) (a : ℤ) : Prop :=
  ∀ i ∈ p.coeff.support, a ≤ i

theorem constantTerm_eq_zero_of_upperBound {p : LaurentPolynomial R} {a : ℤ}
    (hp : UpperBound R p a) (ha : a < 0) : p.coeff 0 = 0 := by
  by_contra h
  have := hp 0 (Finsupp.mem_support_iff.mpr h)
  omega

theorem constantTerm_eq_zero_of_lowerBound {p : LaurentPolynomial R} {a : ℤ}
    (hp : LowerBound R p a) (ha : 0 < a) : p.coeff 0 = 0 := by
  by_contra h
  have := hp 0 (Finsupp.mem_support_iff.mpr h)
  omega

theorem upperBound_mul {p q : LaurentPolynomial R} {a b : ℤ}
    (hp : UpperBound R p a) (hq : UpperBound R q b) :
    UpperBound R (p * q) (a + b) := by
  classical
  intro n hn
  by_contra h
  have hz : (p * q).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have hi' := hp i hi
    have hj' := hq j hj
    have hij : i + j ≠ n := by omega
    simp [hij]
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem lowerBound_mul {p q : LaurentPolynomial R} {a b : ℤ}
    (hp : LowerBound R p a) (hq : LowerBound R q b) :
    LowerBound R (p * q) (a + b) := by
  classical
  intro n hn
  by_contra h
  have hz : (p * q).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have hi' := hp i hi
    have hj' := hq j hj
    have hij : i + j ≠ n := by omega
    simp [hij]
  exact (Finsupp.mem_support_iff.mp hn) hz

@[simp] theorem upperBound_zero (a : ℤ) : UpperBound R 0 a := by
  simp [UpperBound]

@[simp] theorem lowerBound_zero (a : ℤ) : LowerBound R 0 a := by
  simp [LowerBound]

theorem upperBound_monomial (c : R) (n a : ℤ) (hn : n ≤ a) :
    UpperBound R (LaurentPolynomial.C c * LaurentPolynomial.T n) a := by
  intro i hi
  have hi' : i = n := Finset.mem_singleton.mp (LaurentPolynomial.support_C_mul_T c n hi)
  omega

theorem lowerBound_monomial (c : R) (n a : ℤ) (hn : a ≤ n) :
    LowerBound R (LaurentPolynomial.C c * LaurentPolynomial.T n) a := by
  intro i hi
  have hi' : i = n := Finset.mem_singleton.mp (LaurentPolynomial.support_C_mul_T c n hi)
  omega

theorem upperBound_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial R) (a : ℤ)
    (hf : ∀ i ∈ s, UpperBound R (f i) a) : UpperBound R (∑ i ∈ s, f i) a := by
  classical
  intro n hn
  by_contra h
  have hz : (∑ i ∈ s, f i).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hni
    have := hf i hi n (Finsupp.mem_support_iff.mpr hni)
    omega
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem lowerBound_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial R) (a : ℤ)
    (hf : ∀ i ∈ s, LowerBound R (f i) a) : LowerBound R (∑ i ∈ s, f i) a := by
  classical
  intro n hn
  by_contra h
  have hz : (∑ i ∈ s, f i).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hni
    have := hf i hi n (Finsupp.mem_support_iff.mpr hni)
    omega
  exact (Finsupp.mem_support_iff.mp hn) hz

noncomputable def forwardMonomial (m n k : ℕ) : LaurentPolynomial R :=
  LaurentPolynomial.C ((negativeCoefficient m k * positiveCoefficient n k : ℤ) : R) *
    LaurentPolynomial.T (-2 * ((k : ℤ) + m + 1))

noncomputable def reverseMonomial (m n k : ℕ) : LaurentPolynomial R :=
  LaurentPolynomial.C ((negativeCoefficient n k * positiveCoefficient m k : ℤ) : R) *
    LaurentPolynomial.T (2 * ((k : ℤ) - m))

noncomputable def forwardTail (L M m n : ℕ) : LaurentPolynomial R :=
  ∑ k ∈ Finset.Ico L M, forwardMonomial R m n k

noncomputable def reverseTail (L M m n : ℕ) : LaurentPolynomial R :=
  ∑ k ∈ Finset.Ico L M, reverseMonomial R m n k

theorem forwardTail_upperBound (L M m n : ℕ) :
    UpperBound R (forwardTail R L M m n) (-2 * ((L : ℤ) + m + 1)) := by
  apply upperBound_sum
  intro k hk
  have hLk := (Finset.mem_Ico.mp hk).1
  apply upperBound_monomial
  omega

theorem reverseTail_lowerBound (L M m n : ℕ) :
    LowerBound R (reverseTail R L M m n) (2 * ((L : ℤ) - m)) := by
  apply lowerBound_sum
  intro k hk
  have hLk := (Finset.mem_Ico.mp hk).1
  apply lowerBound_monomial
  omega

theorem forwardContraction_upperBound (L m n : ℕ) :
    UpperBound R (forwardTail R 0 L m n) (-2 * ((m : ℤ) + n + 1)) := by
  apply upperBound_sum
  intro k hk
  by_cases hnk : n ≤ k
  · apply upperBound_monomial
    omega
  · have hkn : k < n := by omega
    have hz : forwardMonomial R m n k = 0 := by
      simp [forwardMonomial, positiveCoefficient, Nat.choose_eq_zero_of_lt hkn]
    rw [hz]
    exact upperBound_zero R _

theorem reverseContraction_lowerBound (L m n : ℕ) :
    LowerBound R (reverseTail R 0 L m n) 0 := by
  apply lowerBound_sum
  intro k hk
  by_cases hmk : m ≤ k
  · apply lowerBound_monomial
    omega
  · have hkm : k < m := by omega
    have hz : reverseMonomial R m n k = 0 := by
      simp [reverseMonomial, positiveCoefficient, Nat.choose_eq_zero_of_lt hkm]
    rw [hz]
    exact lowerBound_zero R _

theorem sum_range_shift (f : ℕ → LaurentPolynomial R) (n L : ℕ) (hnL : n ≤ L)
    (hf : ∀ k < n, f k = 0) :
    (∑ k ∈ Finset.range L, f k) = ∑ j ∈ Finset.range (L - n), f (n + j) := by
  have hz : ∑ k ∈ Finset.range n, f k = 0 :=
    Finset.sum_eq_zero fun k hk => hf k (Finset.mem_range.mp hk)
  have hL : n + (L - n) = L := Nat.add_sub_of_le hnL
  calc
    _ = ∑ k ∈ Finset.range (n + (L - n)), f k := by rw [hL]
    _ = (∑ k ∈ Finset.range n, f k) +
        ∑ j ∈ Finset.range (L - n), f (n + j) := by rw [Finset.sum_range_add]
    _ = _ := by rw [hz, zero_add]

theorem forwardContraction_prefix (L m n : ℕ) (hnL : n ≤ L) :
    forwardTail R 0 L m n =
      LaurentPolynomial.C (Fock.contractionCoefficient m n : R) *
        LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1)) *
          (inversePrefix R (m + n) (L - n)).eval₂
            LaurentPolynomial.C (LaurentPolynomial.T (-2)) := by
  classical
  simp only [forwardTail, Nat.Ico_zero_eq_range]
  rw [sum_range_shift R _ n L hnL (by
    intro k hk
    simp [forwardMonomial, positiveCoefficient, Nat.choose_eq_zero_of_lt hk])]
  simp only [inversePrefix, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
    LaurentPolynomial.T_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hN : n + j + m = (m + n) + j := by omega
  have he : -2 * (((n + j : ℕ) : ℤ) + m + 1) =
      -2 * ((m : ℤ) + n + 1) + (j : ℤ) * (-2) := by push_cast; ring
  simp only [forwardMonomial, Fock.negative_mul_positive, hN, Int.cast_mul,
    Int.cast_natCast, map_mul]
  rw [he, LaurentPolynomial.T_add]
  ring

theorem reverseContraction_prefix (L m n : ℕ) (hmL : m ≤ L) :
    reverseTail R 0 L m n =
      LaurentPolynomial.C (Fock.contractionCoefficient n m : R) *
        (inversePrefix R (m + n) (L - m)).eval₂
          LaurentPolynomial.C (LaurentPolynomial.T 2) := by
  classical
  simp only [reverseTail, Nat.Ico_zero_eq_range]
  rw [sum_range_shift R _ m L hmL (by
    intro k hk
    simp [reverseMonomial, positiveCoefficient, Nat.choose_eq_zero_of_lt hk])]
  simp only [inversePrefix, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
    LaurentPolynomial.T_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hN : m + j + n = (m + n) + j := by omega
  have hD : n + m = m + n := by omega
  have he : 2 * (((m + j : ℕ) : ℤ) - m) = (j : ℤ) * 2 := by push_cast; ring
  simp only [reverseMonomial, Fock.negative_mul_positive, hN, hD, Int.cast_mul,
    Int.cast_natCast, map_mul]
  rw [he]
  ring

theorem forwardTail_constantTerm (L M m n : ℕ) (p : LaurentPolynomial R) (a : ℤ)
    (hp : UpperBound R p a) (ha : -2 * ((L : ℤ) + m + 1) + a < 0) :
    (forwardTail R L M m n * p).coeff 0 = 0 :=
  constantTerm_eq_zero_of_upperBound R
    (upperBound_mul R (forwardTail_upperBound R L M m n) hp) ha

theorem reverseTail_constantTerm (L M m n : ℕ) (p : LaurentPolynomial R) (a : ℤ)
    (hp : LowerBound R p a) (ha : 0 < 2 * ((L : ℤ) - m) + a) :
    (reverseTail R L M m n * p).coeff 0 = 0 :=
  constantTerm_eq_zero_of_lowerBound R
    (lowerBound_mul R (reverseTail_lowerBound R L M m n) hp) ha

theorem polynomial_eval_upperBound (p : Polynomial R) (a : ℤ) (ha : a ≤ 0) :
    UpperBound R (p.eval₂ LaurentPolynomial.C (LaurentPolynomial.T a)) 0 := by
  classical
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  apply upperBound_sum
  intro k hk
  rw [LaurentPolynomial.T_pow]
  apply upperBound_monomial
  exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) ha

theorem polynomial_eval_lowerBound (p : Polynomial R) (a : ℤ) (ha : 0 ≤ a) :
    LowerBound R (p.eval₂ LaurentPolynomial.C (LaurentPolynomial.T a)) 0 := by
  classical
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  apply lowerBound_sum
  intro k hk
  rw [LaurentPolynomial.T_pow]
  apply lowerBound_monomial
  exact mul_nonneg (Int.natCast_nonneg k) ha

theorem polynomial_eval_upperBound_of_dvd (p : Polynomial R) (M : ℕ)
    (hp : Polynomial.X ^ M ∣ p) (a : ℤ) (ha : a ≤ 0) :
    UpperBound R (p.eval₂ LaurentPolynomial.C (LaurentPolynomial.T a)) ((M : ℤ) * a) := by
  obtain ⟨q, rfl⟩ := hp
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    LaurentPolynomial.T_pow]
  have hT : UpperBound R (LaurentPolynomial.T ((M : ℤ) * a)) ((M : ℤ) * a) := by
    simpa using upperBound_monomial R 1 ((M : ℤ) * a) ((M : ℤ) * a) le_rfl
  simpa only [add_zero] using upperBound_mul R hT (polynomial_eval_upperBound R q a ha)

theorem polynomial_eval_lowerBound_of_dvd (p : Polynomial R) (M : ℕ)
    (hp : Polynomial.X ^ M ∣ p) (a : ℤ) (ha : 0 ≤ a) :
    LowerBound R (p.eval₂ LaurentPolynomial.C (LaurentPolynomial.T a)) ((M : ℤ) * a) := by
  obtain ⟨q, rfl⟩ := hp
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    LaurentPolynomial.T_pow]
  have hT : LowerBound R (LaurentPolynomial.T ((M : ℤ) * a)) ((M : ℤ) * a) := by
    simpa using lowerBound_monomial R 1 ((M : ℤ) * a) ((M : ℤ) * a) le_rfl
  simpa only [add_zero] using lowerBound_mul R hT (polynomial_eval_lowerBound R q a ha)

theorem inversePrefix_cleared_upperBound (d M : ℕ) :
    UpperBound R
      ((inversePrefix R d M).eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-2)) *
        (1 - LaurentPolynomial.T (-2)) ^ (d + 1) - 1) (-2 * (M : ℤ)) := by
  simpa [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, mul_comm] using
    polynomial_eval_upperBound_of_dvd R _ M (inversePrefix_boundary_dvd R d M) (-2) (by omega)

theorem inversePrefix_cleared_lowerBound (d M : ℕ) :
    LowerBound R
      ((inversePrefix R d M).eval₂ LaurentPolynomial.C (LaurentPolynomial.T 2) *
        (1 - LaurentPolynomial.T 2) ^ (d + 1) - 1) (2 * (M : ℤ)) := by
  simpa [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, mul_comm] using
    polynomial_eval_lowerBound_of_dvd R _ M (inversePrefix_boundary_dvd R d M) 2 (by omega)

theorem forwardContraction_cleared (L m n : ℕ) (hnL : n ≤ L) :
    UpperBound R
      ((LaurentPolynomial.T 2 - 1) ^ (m + n + 1) * forwardTail R 0 L m n -
        LaurentPolynomial.C (Fock.contractionCoefficient m n : R))
      (-2 * ((L - n : ℕ) : ℤ)) := by
  rw [forwardContraction_prefix R L m n hnL]
  let γ : LaurentPolynomial R := LaurentPolynomial.C (Fock.contractionCoefficient m n : R)
  let P := (inversePrefix R (m + n) (L - n)).eval₂
    LaurentPolynomial.C (LaurentPolynomial.T (-2))
  have hs : (LaurentPolynomial.T 2 - 1) *
      (LaurentPolynomial.T (-2) : LaurentPolynomial R) =
        1 - LaurentPolynomial.T (-2) := by
    rw [sub_mul, ← LaurentPolynomial.T_add]
    norm_num
  have hT : (LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1)) : LaurentPolynomial R) =
      LaurentPolynomial.T (-2) ^ (m + n + 1) := by
    rw [LaurentPolynomial.T_pow]
    congr 1
    push_cast
    ring
  have hp : (LaurentPolynomial.T 2 - 1) ^ (m + n + 1) *
      (LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1)) : LaurentPolynomial R) =
        (1 - LaurentPolynomial.T (-2)) ^ (m + n + 1) := by
    rw [hT, ← mul_pow, hs]
  have he : (LaurentPolynomial.T 2 - 1) ^ (m + n + 1) *
        (γ * LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1)) * P) - γ =
      γ * (P * (1 - LaurentPolynomial.T (-2)) ^ (m + n + 1) - 1) := by
    calc
      _ = γ * (((LaurentPolynomial.T 2 - 1) ^ (m + n + 1) *
          LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1))) * P - 1) := by ring
      _ = _ := by rw [hp]; ring
  rw [he]
  have hγ : UpperBound R γ 0 := by
    simpa [γ] using upperBound_monomial R (Fock.contractionCoefficient m n : R) 0 0 le_rfl
  simpa only [zero_add] using
    upperBound_mul R hγ (inversePrefix_cleared_upperBound R (m + n) (L - n))

theorem reverseContraction_cleared (L m n : ℕ) (hmL : m ≤ L) :
    LowerBound R
      ((LaurentPolynomial.T 2 - 1) ^ (m + n + 1) * reverseTail R 0 L m n +
        LaurentPolynomial.C (Fock.contractionCoefficient m n : R))
      (2 * ((L - m : ℕ) : ℤ)) := by
  rw [reverseContraction_prefix R L m n hmL]
  let γ : LaurentPolynomial R := LaurentPolynomial.C (Fock.contractionCoefficient n m : R)
  let P := (inversePrefix R (m + n) (L - m)).eval₂
    LaurentPolynomial.C (LaurentPolynomial.T 2)
  have hsign : γ * (-1 : LaurentPolynomial R) ^ (m + n + 1) =
      -LaurentPolynomial.C (Fock.contractionCoefficient m n : R) := by
    simpa only [γ, map_intCast, Int.coe_castRingHom, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one] using
      congrArg (Int.castRingHom (LaurentPolynomial R)) (contraction_reversal_sign m n)
  have hγ : LowerBound R (γ * (-1 : LaurentPolynomial R) ^ (m + n + 1)) 0 := by
    rw [hsign]
    simpa using lowerBound_monomial R (-(Fock.contractionCoefficient m n : R)) 0 0 le_rfl
  have hs : (LaurentPolynomial.T 2 - 1 : LaurentPolynomial R) =
      (-1) * (1 - LaurentPolynomial.T 2) := by ring
  have hΓ : (LaurentPolynomial.C (Fock.contractionCoefficient m n : R) : LaurentPolynomial R) =
      -(γ * (-1) ^ (m + n + 1)) := by rw [hsign]; simp
  have he : (LaurentPolynomial.T 2 - 1) ^ (m + n + 1) * (γ * P) +
        LaurentPolynomial.C (Fock.contractionCoefficient m n : R) =
      (γ * (-1) ^ (m + n + 1)) * (P * (1 - LaurentPolynomial.T 2) ^ (m + n + 1) - 1) := by
    rw [hΓ, hs, mul_pow]
    ring
  rw [he]
  simpa only [zero_add] using
    lowerBound_mul R hγ (inversePrefix_cleared_lowerBound R (m + n) (L - m))

end Lemmata.FockCircuits.FiniteIdentity
end

