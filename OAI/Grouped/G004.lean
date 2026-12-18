module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic
public import OAI.Computability.VPVNP.CircuitComposition
public import OAI.Compact.P013
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Algebra.Order.Ring.Int
public import OAI.Compact.P004
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.Compact.P009
public import OAI.Compact.P017
public import OAI.Fused.B0076x4
public import OAI.Compact.P005
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import OAI.Compact.P002
public import OAI.Grouped.G002
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Finiteness.Cardinality
public import OAI.Fused.B0012
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.Finset.Card
public import OAI.Fused.B0022
public import OAI.Fused.B0021
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.MeasureTheory.Measure.Prod
public import OAI.Fused.B0104
public import OAI.Compact.P007
public import OAI.Grouped.G003
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Order.Sigma

@[expose] public section

-- CLEAN MODULE OAI.Compact.P008
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.TransferRate
section


/-!
# Quantitative transfer through projections and padding

Section 12 selects a source length fitting into every sufficiently large matrix order.
Both the reduction dimension and the cost of degree extraction are polynomial. The
lemma below absorbs these losses into a smaller absolute constant in the exponent.
It also allows polynomial dependence on the candidate size, as needed for
determinantal complexity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

/-- The quantitative lower bound of Theorem 1.1, with base-two logarithms. -/
noncomputable def rate (c : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (c * (Real.logb 2 n) ^ (5 / 4 : ℝ))

/-- Every fixed positive rate eventually strictly dominates every fixed polynomial power. -/
theorem eventually_pow_lt_rate {c : ℝ} (hc : 0 < c) (d : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, n ≥ N → (n : ℝ) ^ d < rate c n := by
  have grows : Filter.Tendsto (fun n : ℕ => (Real.logb 2 n) ^ (1 / 4 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (grows.eventually (Filter.eventually_gt_atTop ((d : ℝ) / c)))
  refine ⟨max M 2, ?_⟩
  intro n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2)
    ((le_max_right M 2).trans hn))
  have hx := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hn'
  have hroot := (div_lt_iff₀ hc).mp (hM n ((le_max_left M 2).trans hn))
  have exp_lt : (d : ℝ) * Real.logb 2 n < c * (Real.logb 2 n) ^ (5 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add_one hx.ne']
    linarith only [mul_lt_mul_of_pos_right hroot hx]
  calc
    (n : ℝ) ^ d = (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 n) := by
      rw [mul_comm, Real.rpow_mul_natCast (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
    _ < rate c n := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) exp_lt

private theorem one_le_rate {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ rate c n := by
  have hx := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  exact Real.one_le_rpow (by norm_num) (mul_nonneg hc (Real.rpow_nonneg hx _))

private theorem rate_add (a b : ℝ) (n : ℕ) : rate (a + b) n = rate a n * rate b n := by
  simp only [rate, add_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

private theorem rate_pow {c : ℝ} {n : ℕ} (f : ℕ) : rate c n ^ f = rate (c * f) n := by
  unfold rate
  rw [← Real.rpow_mul_natCast (by norm_num)]
  ring_nf

private theorem rate_mono_coeff {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    rate a n ≤ rate b n := by
  have hx := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg hx _))

/-- For any polynomial reindexing bound, all sufficiently large target orders admit a
fitting source order, with the target order also polynomially bounded in the source. -/
theorem exists_fitting_order (A b n₀ : ℕ) :
    ∃ N₀, ∀ N ≥ N₀, ∃ n ≥ max n₀ 2, A * (n + 1) ^ b ≤ N ∧ N ≤ n ^ (2 * (b + 1) + 1) := by
  let length (n : ℕ) := (A + 1) * (n + 1) ^ (b + 1)
  have growth (n : ℕ) : n < length n := by
    refine (Nat.lt_succ_self n).trans_le ?_
    exact (Nat.le_self_pow (Nat.succ_ne_zero b) _).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos A))
  let H := max (max n₀ 2) (A + 1)
  refine ⟨length H, ?_⟩
  intro N hN
  have hHN := (growth H).le.trans hN
  let n := Nat.findGreatest (fun j => length j ≤ N) N
  have hn : H ≤ n := Nat.le_findGreatest hHN hN
  have fits : length n ≤ N := Nat.findGreatest_spec (P := fun j => length j ≤ N) hHN hN
  have succ_large : N < length (n + 1) :=
    lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun j => length j ≤ N)
      (Nat.lt_succ_self n) ((growth n).trans_le fits))
  have hn2 : max n₀ 2 ≤ n := (le_max_left _ _).trans hn
  have ha : A + 1 ≤ n := (le_max_right _ _).trans hn
  refine ⟨n, hn2, ?_, ?_⟩
  · exact (Nat.mul_le_mul (Nat.le_succ A)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ b))).trans fits
  · have htwo : 2 ≤ n := (le_max_right n₀ 2).trans hn2
    have hsq : n + 1 + 1 ≤ n ^ 2 := by nlinarith [Nat.mul_le_mul htwo htwo]
    calc
      N ≤ length (n + 1) := succ_large.le
      _ ≤ n * (n ^ 2) ^ (b + 1) := Nat.mul_le_mul ha (Nat.pow_le_pow_left hsq _)
      _ = n ^ (2 * (b + 1) + 1) := by rw [pow_succ n (2 * (b + 1)), pow_mul, mul_comm]

/-- Reindexing through a fixed power rescales the coefficient by its exact five-fourths power. -/
theorem rate_reindex {c : ℝ} (hc : 0 ≤ c) {n N k : ℕ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) (hk : 0 < k) (h : N ≤ n ^ k) :
    rate (c / (k : ℝ) ^ (5 / 4 : ℝ)) N ≤ rate c n := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hx := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show (1 : ℝ) ≤ N by exact_mod_cast hN)
  have hy := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have hlog : Real.logb 2 N ≤ (k : ℝ) * Real.logb 2 n := by
    rw [← Real.logb_pow]
    apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast Nat.zero_lt_of_lt hN)
    exact_mod_cast h
  have hp := Real.rpow_le_rpow hx hlog (by norm_num : (0 : ℝ) ≤ 5 / 4)
  rw [Real.mul_rpow hkr.le hy] at hp
  have hd := Real.rpow_pos_of_pos hkr (5 / 4 : ℝ)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  calc
    c / (k : ℝ) ^ (5 / 4 : ℝ) * (Real.logb 2 N) ^ (5 / 4 : ℝ)
        ≤ c / (k : ℝ) ^ (5 / 4 : ℝ) * ((k : ℝ) ^ (5 / 4 : ℝ) * (Real.logb 2 n) ^ (5 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hp (div_nonneg hc hd.le)
    _ = _ := by field_simp

/-- A polynomial overhead in dimension and candidate size preserves a positive
rate coefficient. This form applies to the simulation of affine determinants. -/
theorem absorb_polynomial_cost {a : ℝ} (ha : 0 < a) (f : ℕ) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ D e : ℕ, ∃ M : ℕ, ∀ N ≥ M, ∀ s : ℕ,
      rate a N ≤ (D * (N + 1) ^ e * (s + 1) ^ f : ℕ) → rate c' N ≤ s := by
  let c' := (a / 2) / (f + 1 : ℝ)
  have hc' : 0 < c' := div_pos (by linarith) (by positivity)
  refine ⟨c', hc', ?_⟩
  intro D e
  obtain ⟨M, hM⟩ := eventually_pow_lt_rate (show 0 < a / 2 by linarith) (1 + 2 * e + f)
  refine ⟨max M (max D 2), ?_⟩
  intro N hN s hs
  have hM' := (le_max_left M (max D 2)).trans hN
  have hD := ((le_max_left D 2).trans (le_max_right M (max D 2))).trans hN
  have htwo := ((le_max_right D 2).trans (le_max_right M (max D 2))).trans hN
  by_contra! small
  have hrate := one_le_rate hc'.le (show 1 ≤ N by omega)
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast htwo
  have hDreal : (D : ℝ) ≤ N := by exact_mod_cast hD
  have hsize : (s : ℝ) + 1 ≤ (N : ℝ) * rate c' N := by nlinarith
  have hsquare : (N : ℝ) + 1 ≤ (N : ℝ) ^ 2 := by nlinarith
  have hf : c' * f ≤ a / 2 := by
    have hpos : (0 : ℝ) < f + 1 := by positivity
    dsimp only [c']
    calc
      (a / 2) / (f + 1) * f ≤ (a / 2) / (f + 1) * (f + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hc'.le
      _ = a / 2 := div_mul_cancel₀ _ hpos.ne'
  have hf' : rate c' N ^ f ≤ rate (a / 2) N := by
    rw [rate_pow]
    exact rate_mono_coeff hf (by omega)
  have bound := hs
  push_cast at bound
  have cost :
      (D : ℝ) * ((N : ℝ) + 1) ^ e * ((s : ℝ) + 1) ^ f
        ≤ (N : ℝ) ^ (1 + 2 * e + f) * rate c' N ^ f := by
    calc
      _ ≤ (N : ℝ) * ((N : ℝ) ^ 2) ^ e * ((N : ℝ) * rate c' N) ^ f := by
        gcongr
      _ = _ := by rw [pow_add, pow_add, pow_one, pow_mul, mul_pow]; ring
  have final_lt := mul_lt_mul_of_pos_right (hM N hM') (show 0 < rate c' N ^ f by positivity)
  have : rate a N < rate a N := calc
    rate a N ≤ _ := bound.trans cost
    _ < _ := final_lt
    _ ≤ rate (a / 2) N * rate (a / 2) N := by
      apply mul_le_mul_of_nonneg_left hf'
      exact (one_le_rate (by linarith : 0 ≤ a / 2) (show 1 ≤ N by omega)).trans' (by norm_num)
    _ = rate a N := by rw [← rate_add]; congr 1; ring
  exact (lt_irrefl _ this)
/-- A polynomial reindexing and polynomial costs in both the target dimension and its
candidate size preserve the paper's quantitative lower bound. The new positive constant
is fixed before the input threshold, so it is uniform across characteristics whenever
the reduction bounds and the original constant are uniform. -/
theorem quantitative_all_orders {c : ℝ} (hc : 0 < c) (A b D e f : ℕ) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ n₀ : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ n ≥ max n₀ 2,
      A * (n + 1) ^ b ≤ N ∧ ∀ s : ℕ,
        rate c n ≤ (D * (N + 1) ^ e * (s + 1) ^ f : ℕ) → rate c' N ≤ s := by
  let k := 2 * (b + 1) + 1
  let a := c / (k : ℝ) ^ (5 / 4 : ℝ)
  have hk : 0 < k := Nat.succ_pos _
  have ha : 0 < a := div_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)
  obtain ⟨c', hc', hcost⟩ := absorb_polynomial_cost ha f
  refine ⟨c', hc', ?_⟩
  intro n₀
  obtain ⟨L, hL⟩ := exists_fitting_order A b n₀
  obtain ⟨M, hM⟩ := hcost D e
  refine ⟨max L (max M 1), ?_⟩
  intro N hN
  have hL' := (le_max_left L (max M 1)).trans hN
  have hM' := ((le_max_left M 1).trans (le_max_right L (max M 1))).trans hN
  have hN' := ((le_max_right M 1).trans (le_max_right L (max M 1))).trans hN
  obtain ⟨n, hn, fits, hdim⟩ := hL N hL'
  have hcomp : rate a N ≤ rate c n := rate_reindex hc.le (by omega) hN' hk hdim
  exact ⟨n, hn, fits, fun s hs => hM N hM' s (hcomp.trans hs)⟩

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ModelInterpretedGate
section


/-! # Retaining shared operands in arbitrary target rings -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Interpreted

open VPVNP

variable {R σ A : Type*} [Ring A] {n m : ℕ} (s : R → A) (x : σ → A)

/-- A value in the target ring is available as an input, scalar, or gate output. -/
def HasWire (p : Program R σ n) (f : A) : Prop :=
  ∃ r : Ref R σ n, r.read s x (p.run s x) = f

/-- Every operand of the first program can be reused in the second. -/
def Preserves (p : Program R σ n) (q : Program R σ m) : Prop :=
  ∀ f, HasWire s x p f → HasWire s x q f

/-- Scalars are free circuit inputs. -/
theorem hasWire_const (p : Program R σ n) (a : R) : HasWire s x p (s a) :=
  ⟨.const a, rfl⟩

/-- Variables are free circuit inputs. -/
theorem hasWire_var (p : Program R σ n) (a : σ) : HasWire s x p (x a) :=
  ⟨.var a, rfl⟩

/-- Appending a binary operation retains all old operands and produces its result. -/
theorem append_binary (p : Program R σ n) (op : BinOp) {a b : A}
    (ha : HasWire s x p a) (hb : HasWire s x p b) :
    ∃ q : Program R σ (n+1), Preserves s x p q ∧ HasWire s x q (op.apply a b) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  refine ⟨p.snoc op u v, ?_, .gate (Fin.last _), ?_⟩
  · rintro _ ⟨r, rfl⟩
    refine ⟨r.reindex Fin.castSucc, ?_⟩
    cases r <;> simp [Ref.reindex, Ref.read, Program.run]
  · simp [Ref.read, Program.run]

/-- Produce a finite sequence of operands at bounded cost per operand. Every operand is
available for all subsequent steps. -/
theorem extend_fin (p : Program R σ n) (k t : ℕ) (f : ℕ → A)
    (step : ∀ {m} (q : Program R σ m), Preserves s x p q → ∀ i < k,
      ∃ l ≤ m+t, ∃ r : Program R σ l, Preserves s x q r ∧ HasWire s x r (f i)) :
    ∃ l ≤ n+k*t, ∃ r : Program R σ l, Preserves s x p r ∧ ∀ i < k, HasWire s x r (f i) := by
  induction k with
  | zero => exact ⟨n, by simp, p, fun _ h => h, by simp⟩
  | succ k ih =>
    obtain ⟨l, hl, q, hpq, hq⟩ := ih (fun r h i hi => step r h i (by omega))
    obtain ⟨l', hl', r, hqr, hr⟩ := step q hpq k (by omega)
    refine ⟨l', ?_, r, fun g h => hqr g (hpq g h), ?_⟩
    · rw [Nat.succ_mul]
      omega
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact hqr _ (hq i h)
      · exact hr

/-- Accumulating a sum of products costs two gates per term and retains the input wires. -/
theorem append_sum_products {ι : Type*} (p : Program R σ n) (T : Finset ι)
    (hz : HasWire s x p 0) (a b : ι → A) (ha : ∀ i ∈ T, HasWire s x p (a i))
    (hb : ∀ i ∈ T, HasWire s x p (b i)) :
    ∃ l ≤ n + 2 * T.card, ∃ q : Program R σ l, Preserves s x p q ∧
      HasWire s x q (∑ i ∈ T, a i * b i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨n, by simp, p, fun _ h => h, by simpa using hz⟩
  | @insert i T hi ih =>
    obtain ⟨l, hl, q, hpq, hsum⟩ := ih
      (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    obtain ⟨r, hqr, hmul⟩ := append_binary s x q .mul
      (hpq _ (ha i (Finset.mem_insert_self ..))) (hpq _ (hb i (Finset.mem_insert_self ..)))
    obtain ⟨r', hrr', hplus⟩ := append_binary s x r .add hmul (hqr _ hsum)
    refine ⟨l + 1 + 1, ?_, r', fun f hf => hrr' f (hqr f (hpq f hf)), ?_⟩
    · rw [Finset.card_insert_of_notMem hi]
      omega
    · rw [Finset.sum_insert hi]
      exact hplus

end Interpreted

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.SignedPaths
section


/-!
# The signed path count in §2.2

We use the self-delimiting two-tape program format of `VPVNP.UniversalMachine`. A halt in
state one returns minus one when the work tape head reads binary one (symbol two), and plus
one otherwise. State zero, malformed inputs and timeouts return zero. A Boolean string has
one slot per tick. At deterministic steps and after a halt, only zero is valid padding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP.UniversalMachine

/-- Signed output observed at the end of a clocked run. -/
def haltOutput {extra : ℕ} (c : Config extra) : ℤ :=
  if c.state.val = 1 then (if c.secondTape.head = 2 then -1 else 1) else 0

/-- Sum of the signed leaves in the binary computation tree, including a halt at time zero. -/
def signedPaths (p : Program) : ℕ → Config p.extra → ℤ
  | 0, c => haltOutput c
  | fuel + 1, c =>
    if c.state.val = 1 then haltOutput c else if c.state.val = 0 then 0 else
      match branches p c with
      | .stop => 0
      | .one a => signedPaths p fuel (advance c a)
      | .two a b => signedPaths p fuel (advance c a) + signedPaths p fuel (advance c b)

private theorem signedPaths_halt (p : Program) (t : ℕ) (c : Config p.extra)
    (h : c.state.val = 1) : signedPaths p t c = haltOutput c := by
  cases t <;> simp [signedPaths, h]

private theorem signedPaths_reject (p : Program) (t : ℕ) (c : Config p.extra)
    (h : c.state.val = 0) : signedPaths p t c = 0 := by
  cases t <;> simp [signedPaths, haltOutput, h]

private theorem signedPaths_succ (p : Program) (t : ℕ) (c : Config p.extra) :
    signedPaths p (t + 1) c =
      signedPaths p t (choiceStep p c false) + signedPaths p t (choiceStep p c true) := by
  have hbad := signedPaths_reject p t (reject c) rfl
  by_cases ha : c.state.val = 1
  · simp [signedPaths, choiceStep, ha, hbad, signedPaths_halt p t c ha]
  by_cases hr : c.state.val = 0
  · simp [signedPaths, choiceStep, hr, signedPaths_reject p t c hr]
  cases h : branches p c <;> simp [signedPaths, choiceStep, ha, hr, h, hbad]

/-- One canonical zero-padded choice string per path, weighted by the output of that path. -/
theorem signedPaths_eq_sum (p : Program) (t : ℕ) (c : Config p.extra) :
    signedPaths p t c =
      ∑ w : Fin t → Bool, haltOutput ((List.ofFn w).foldl (choiceStep p) c) := by
  induction t generalizing c with
  | zero => simp [signedPaths]
  | succ t ih =>
    rw [signedPaths_succ, ih, ih,
      ← (Fin.consEquiv (fun _ : Fin (t + 1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp [Fin.consEquiv]

/-- A single deterministically verified witness for the coefficient of input `x`. -/
def signedWitness {n : ℕ} (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) : ℤ :=
  match decode (List.ofFn x) with
  | none => 0
  | some p => haltOutput ((List.ofFn w).foldl (choiceStep p) (initial p (List.ofFn x)))

/-- The integer coefficient `U*_n(x)` in (2.1) of the border-circuit paper. -/
def signedCount {n : ℕ} (x : Fin n → Bool) : ℤ :=
  match decode (List.ofFn x) with
  | none => 0
  | some p => signedPaths p (n ^ 100) (initial p (List.ofFn x))

/-- The signed path sum is an ordinary finite Boolean witness sum over the integers. -/
theorem signedCount_eq_sum_witnesses {n : ℕ} (x : Fin n → Bool) :
    signedCount x = ∑ w, signedWitness x w := by
  cases h : decode (List.ofFn x) <;> simp [signedCount, signedWitness, h, signedPaths_eq_sum]

/-- A witness is weighted by one of the three allowed signed outputs. -/
theorem abs_signedWitness_le {n : ℕ} (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) :
    |signedWitness x w| ≤ 1 := by
  cases h : decode (List.ofFn x) <;> simp only [signedWitness, h, haltOutput]
  · decide
  · split_ifs <;> decide

/-- The verifier returns exactly one of the three output labels permitted by the manuscript. -/
theorem signedWitness_values {n : ℕ} (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) :
    signedWitness x w = 0 ∨ signedWitness x w = 1 ∨ signedWitness x w = -1 :=
  Int.abs_le_one_iff.mp (abs_signedWitness_le x w)

/-- The coefficient magnitude bound from §2.2, with binary branching and clock `n^100`. -/
theorem abs_signedCount_le {n : ℕ} (x : Fin n → Bool) :
    |signedCount x| ≤ 2 ^ (n ^ 100) := by
  rw [signedCount_eq_sum_witnesses]
  calc
    _ ≤ ∑ w, |signedWitness x w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w : Fin (n ^ 100) → Bool, (1 : ℤ) :=
      Finset.sum_le_sum fun w _ => abs_signedWitness_le x w
    _ = _ := by simp

/-- On a nonempty all-zero input the empty program halts immediately with output plus one. -/
theorem signedCount_allFalse {n : ℕ} (hn : 0 < n) :
    signedCount (fun _ : Fin n => false) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [signedCount, List.ofFn_succ, decode_false_cons]
  rw [signedPaths_halt _ _ _ rfl]
  rfl

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ModelGateExtension
section


/-! # Extending a circuit while retaining its available operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Homogenize

open VPVNP MvPolynomial

variable {R σ : Type*} [CommRing R] {n m : ℕ}

/-- A formal polynomial is already available as an input, scalar, or gate output. -/
def HasWire (p : Program R σ n) (f : MvPolynomial σ R) : Prop :=
  ∃ r : Ref R σ n, r.read C X (p.run C X) = f

/-- Every operand of the first program can be reused in the second. -/
def Preserves (p : Program R σ n) (q : Program R σ m) : Prop :=
  ∀ f, HasWire p f → HasWire q f

/-- Scalars are free circuit inputs. -/
theorem hasWire_const (p : Program R σ n) (a : R) : HasWire p (C a) :=
  ⟨.const a, rfl⟩

/-- Variables are free circuit inputs. -/
theorem hasWire_var (p : Program R σ n) (x : σ) : HasWire p (X x) :=
  ⟨.var x, rfl⟩

/-- Appending a binary operation retains all old operands and produces its result. -/
theorem append_binary (p : Program R σ n) (op : BinOp) {a b : MvPolynomial σ R}
    (ha : HasWire p a) (hb : HasWire p b) :
    ∃ q : Program R σ (n+1), Preserves p q ∧ HasWire q (op.apply a b) :=
  Interpreted.append_binary C X p op ha hb

/-- Produce a finite sequence of operands at bounded cost per operand. Every operand is
available for all subsequent steps. -/
theorem extend_fin (p : Program R σ n) (k t : ℕ) (f : ℕ → MvPolynomial σ R)
    (step : ∀ {m} (q : Program R σ m), Preserves p q → ∀ i < k,
      ∃ l ≤ m+t, ∃ r : Program R σ l, Preserves q r ∧ HasWire r (f i)) :
    ∃ l ≤ n+k*t, ∃ r : Program R σ l, Preserves p r ∧ ∀ i < k, HasWire r (f i) :=
  Interpreted.extend_fin C X p k t f step

end Homogenize

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ModelSubstitute
section


/-!
# Shared circuit substitution

If one arithmetic program supplies all the input polynomials of a second program, the
two gate lists can be concatenated. A wire used several times always selects the same
gate in the first list. The bound is the sum of the two sizes, regardless of fan-out.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP MvPolynomial

variable {R σ τ : Type*} {m n : ℕ}

private def spliceRef (a : σ → Ref R τ m) : Ref R σ n → Ref R τ (m + n)
  | .const r => .const r
  | .var i => (a i).reindex (Fin.castAdd n)
  | .gate i => .gate (Fin.natAdd m i)

private def spliceProgram (P : Program R τ m) (a : σ → Ref R τ m) :
    {n : ℕ} → Program R σ n → Program R τ (m + n)
  | _, .nil => P
  | _, .snoc Q op i j => .snoc (spliceProgram P a Q) op (spliceRef a i) (spliceRef a j)

private theorem splice_left {A : Type*} [Ring A] (P : Program R τ m) (a : σ → Ref R τ m)
    (Q : Program R σ n) (s : R → A) (x : τ → A) :
    (spliceProgram P a Q).run s x ∘ Fin.castAdd n = P.run s x := by
  funext i
  induction Q with
  | nil => rfl
  | snoc Q op l r ih =>
    simp only [Function.comp_apply, spliceProgram, Program.run, ← Fin.castSucc_castAdd,
      Fin.lastCases_castSucc]
    exact ih

private theorem read_splice {A : Type*} (a : σ → Ref R τ m) (r : Ref R σ n)
    (s : R → A) (x : τ → A) (w : Fin (m + n) → A) :
    (spliceRef a r).read s x w =
      r.read s (fun i => (a i).read s x (w ∘ Fin.castAdd n)) (w ∘ Fin.natAdd m) := by
  cases r with
  | var i => cases h : a i <;> simp [spliceRef, Ref.reindex, h, Ref.read]
  | const | gate => rfl

private theorem splice_right {A : Type*} [Ring A] (P : Program R τ m) (a : σ → Ref R τ m)
    (Q : Program R σ n) (s : R → A) (x : τ → A) :
    (spliceProgram P a Q).run s x ∘ Fin.natAdd m =
      Q.run s (fun i => (a i).read s x (P.run s x)) := by
  induction Q with
  | nil => funext i; exact i.elim0
  | snoc Q op l r ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, spliceProgram, Program.run, Fin.natAdd_last,
        Fin.lastCases_last, read_splice, splice_left, ih]
      exact Fin.lastCases_last
    · simpa only [Function.comp_apply, spliceProgram, Program.run, Fin.natAdd_castSucc,
        Fin.lastCases_castSucc] using congrFun ih j

/-- Substituting outputs of one common arithmetic program costs its gate count only once. -/
theorem circuitSize_aeval_shared [CommRing R] (P : Program R τ m) (a : σ → Ref R τ m)
    (p : MvPolynomial σ R) :
    circuitSize (aeval (fun i => (⟨P, a i⟩ : Circuit R τ m).polynomial) p) ≤
      m + circuitSize p := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  let D : Circuit R τ (m + circuitSize p) :=
    ⟨spliceProgram P a c.program, spliceRef a c.output⟩
  have hD : D.polynomial = c.eval C (fun i => (⟨P, a i⟩ : Circuit R τ m).polynomial) := by
    simp only [D, Circuit.polynomial, Circuit.eval, read_splice, splice_left, splice_right]
  have eval_subst (A : σ → MvPolynomial τ R) : aeval A c.polynomial = c.eval C A := by
    change (aeval A).toRingHom (c.eval C X) = _
    rw [Circuit.eval_hom]
    congr 1 <;> funext i <;> simp
  conv_lhs => rw [← hc, eval_subst, ← hD]
  exact circuitSize_le_of_circuit D

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0099x5
section


-- SOURCE OAI.Computability.BorderVNP.Model
section
/-!
# Degree-component border circuits

Section 2.1 takes the Zariski closure over the algebraic closure of the scalar field.
The coordinates of the ambient affine space record only the prescribed degree. Circuit
outputs before this projection may have arbitrary degree. The circuit size counts binary
gates and permits the use of any earlier gate as an operand.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

/-- The exponent vectors indexing the coefficient space of a degree-`d` form. -/
def DegreeMonomial (σ : Type*) (d : ℕ) := {m : σ →₀ ℕ // m.degree = d}

instance {σ : Type*} [Finite σ] (d : ℕ) : Finite (DegreeMonomial σ d) :=
  Finsupp.finite_of_degree_eq d

/-- Projection from arbitrary formal polynomials to their degree-`d` coefficient vectors. -/
def coeffVector {σ K : Type*} [CommSemiring K] (d : ℕ) (p : MvPolynomial σ K) :
    DegreeMonomial σ d → K := fun i => p.coeff i.val

/-- Taking the homogeneous component first gives the same coefficient vector. -/
theorem coeffVector_homogeneousComponent {σ K : Type*} [CommSemiring K] (d : ℕ)
    (p : MvPolynomial σ K) : coeffVector d (homogeneousComponent d p) = coeffVector d p := by
  funext i
  simp only [coeffVector, coeff_homogeneousComponent, i.property, ite_true]

/-- Scalar extension on coefficient vectors is pointwise. -/
theorem coeffVector_map {σ K E : Type*} [CommSemiring K] [CommSemiring E] (d : ℕ)
    (h : K →+* E) (p : MvPolynomial σ K) :
    coeffVector d (map h p) = h ∘ coeffVector d p := by
  funext i
  exact coeff_map h _ _

/-- The affine Zariski closure, expressed as the common zero locus of all equations of a set. -/
def imageClosure {ι K : Type*} [Field K] (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ q : MvPolynomial ι K, (∀ y ∈ S, eval y q = 0) → eval x q = 0}

/-- Agreement with the affine zero locus of the vanishing ideal. -/
theorem imageClosure_eq_zeroLocus {ι K : Type*} [Field K] (S : Set (ι → K)) :
    imageClosure S = zeroLocus K (vanishingIdeal K S) := rfl

/-- The set being approximated lies in its closure. -/
theorem subset_imageClosure {ι K : Type*} [Field K] (S : Set (ι → K)) : S ⊆ imageClosure S :=
  fun _ hx _ hq => hq _ hx

/-- Enlarging the set of attainable outputs enlarges its closure. -/
theorem imageClosure_mono {ι K : Type*} [Field K] {S T : Set (ι → K)} (h : S ⊆ T) :
    imageClosure S ⊆ imageClosure T :=
  fun _ hx q hq => hx q fun y hy => hq y (h hy)

/-- Taking the closure twice has the same equations as taking it once. -/
theorem imageClosure_idem {ι K : Type*} [Field K] (S : Set (ι → K)) :
    imageClosure (imageClosure S) = imageClosure S :=
  Set.Subset.antisymm (fun _ hx q hq => hx q fun _ hy => hy q hq) (subset_imageClosure _)

/-- Polynomial maps send a point of a closure into the closure of the image. -/
theorem imageClosure_polynomial {ι κ K : Type*} [Field K] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ imageClosure S) (f : κ → MvPolynomial ι K) :
    (fun i => eval x (f i)) ∈ imageClosure ((fun y i => eval y (f i)) '' S) := by
  intro q hq
  have pullback (y : ι → K) : eval y (eval₂ C f q) = eval (fun i => eval y (f i)) q := by
    rw [eval_eval₂]
    have h : (eval y).comp C = RingHom.id K := by ext; simp
    rw [h, eval₂_id]
  rw [← pullback]
  exact hx _ fun y hy => (pullback y).trans (hq _ ⟨y, hy, rfl⟩)

/-- The set of degree-`d` vectors attained by circuits over `K` using at most `s` gates. -/
def circuitImage (K σ : Type*) [Field K] (d s : ℕ) : Set (DegreeMonomial σ d → K) :=
  {v | ∃ m ≤ s, ∃ c : VPVNP.Circuit K σ m, coeffVector d c.polynomial = v}

/-- Approximation in a given ambient field. For geometric border size the ambient field is
the algebraic closure of the original scalar field. -/
def geometricApprox {σ K : Type*} [Field K] (d s : ℕ) (p : MvPolynomial σ K) : Prop :=
  coeffVector d p ∈ imageClosure (circuitImage K σ d s)

/-- Section 2.1's approximation predicate over `F`. Both circuit labels and closure equations
are taken over `AlgebraicClosure F`. -/
def BorderApprox {σ F : Type*} [Field F] (d s : ℕ) (p : MvPolynomial σ F) : Prop :=
  geometricApprox d s (map (algebraMap F (AlgebraicClosure F)) p)

/-- More available gates preserve an approximation. -/
theorem geometricApprox_mono {σ K : Type*} [Field K] {d s t : ℕ} {p : MvPolynomial σ K}
    (h : geometricApprox d s p) (hst : s ≤ t) : geometricApprox d t p := by
  apply imageClosure_mono _ h
  rintro v ⟨m, hm, c, hc⟩
  exact ⟨m, hm.trans hst, c, hc⟩

/-- An exact formal output belongs to the geometric image at its circuit size. -/
theorem geometricApprox_circuitSize {σ K : Type*} [Field K] (d : ℕ) (p : MvPolynomial σ K) :
    geometricApprox d (VPVNP.circuitSize p) p := by
  obtain ⟨c, hc⟩ := VPVNP.circuitSize_spec p
  exact subset_imageClosure _ ⟨_, le_rfl, c, congrArg (coeffVector d) hc⟩

/-- An exact circuit over the original field gives a geometric approximation at the same size. -/
theorem borderApprox_circuitSize {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) :
    BorderApprox d (VPVNP.circuitSize p) p :=
  geometricApprox_mono (geometricApprox_circuitSize d _)
    (VPVNP.circuitSize_map_le (algebraMap F (AlgebraicClosure F)) p)

/-- The least gate count in the projected image closure of §2.1. For homogeneous inputs of
degree `d` this is the manuscript's degree-component border size. -/
noncomputable def borderSize {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) : ℕ := by
  classical
  exact Nat.find (show ∃ s, BorderApprox d s p from ⟨_, borderApprox_circuitSize d p⟩)

/-- A gate bound on the minimum is equivalent to the full image-closure condition. -/
theorem borderSize_le_iff {σ F : Type*} [Field F] {d s : ℕ} {p : MvPolynomial σ F} :
    borderSize d p ≤ s ↔ BorderApprox d s p := by
  classical
  rw [borderSize, Nat.find_le_iff]
  exact ⟨fun ⟨_, hm, h⟩ => geometricApprox_mono h hm, fun h => ⟨s, le_rfl, h⟩⟩

/-- The minimum is attained as a closure condition. -/
theorem borderSize_spec {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) :
    BorderApprox d (borderSize d p) p := borderSize_le_iff.mp le_rfl

/-- Degree-component border size is bounded above by exact circuit size. -/
theorem borderSize_le_circuitSize {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) :
    borderSize d p ≤ VPVNP.circuitSize p :=
  borderSize_le_iff.mpr (borderApprox_circuitSize d p)

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ModelExtension
section
/-!
# Extending the scalar field of an image closure

Section 2.1 uses equations with coefficients in the chosen ambient field. At points
whose coordinates belong to the base field, each linear functional on the extension
transforms an extension-field equation into a base-field polynomial equation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {ι K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Taking a linear functional of a polynomial value at ground-field coordinates
is the same as applying the functional to each coefficient before evaluation. -/
private theorem eval_coefficientFunctional (f : E →ₗ[K] K) (p : MvPolynomial ι E)
    (y : ι → K) :
    eval y (∑ d ∈ p.support, monomial d (f (p.coeff d))) =
      f (eval (algebraMap K E ∘ y) p) := by
  classical
  rw [eval_eq (algebraMap K E ∘ y) p]
  simp only [map_sum, eval_monomial, Finsupp.prod, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro d _
  let a := ∏ i ∈ d.support, y i ^ d i
  have ha : algebraMap K E a = ∏ i ∈ d.support, (algebraMap K E (y i)) ^ d i := by
    simp [a]
  rw [← ha, mul_comm (p.coeff d), ← Algebra.smul_def, f.map_smul, smul_eq_mul, mul_comm]

/-- A ground-field point in the polynomial-vanishing closure of a set stays
in the closure after scalar extension. -/
theorem map_mem_imageClosure {S : Set (ι → K)} {T : Set (ι → E)} {x : ι → K}
    (hST : ∀ y ∈ S, algebraMap K E ∘ y ∈ T) (hx : x ∈ imageClosure S) :
    algebraMap K E ∘ x ∈ imageClosure T := by
  intro p hp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  rw [← eval_coefficientFunctional]
  apply hx
  intro y hy
  rw [eval_coefficientFunctional, hp _ (hST y hy), map_zero]

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ModelSpecializationMap
section
/-!
# Linear operations on degree components

A fixed linear operation on formal polynomials induces a polynomial map on the coefficient
space of forms of a given degree. This lets us pass from a construction on actual circuits
to a statement on their image closures, in the order required in §2.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {K σ τ : Type*} [Field K] [Finite σ]

/-- Expand the exact homogeneous component in the basis of degree-`d` monomials. -/
theorem homogeneousComponent_eq_sum_basis (d : ℕ) (p : MvPolynomial σ K) :
    let _ := Fintype.ofFinite (DegreeMonomial σ d)
    homogeneousComponent d p =
      ∑ i : DegreeMonomial σ d, coeffVector d p i • monomial i.val (1 : K) := by
  classical
  let _ := Fintype.ofFinite (DegreeMonomial σ d)
  ext m
  rw [coeff_homogeneousComponent, coeff_sum]
  by_cases hm : m.degree = d
  · simp only [hm, ite_true]
    symm
    trans (coeffVector d p (⟨m, hm⟩ : DegreeMonomial σ d) • monomial m (1 : K)).coeff m
    · apply Finset.sum_eq_single (⟨m, hm⟩ : DegreeMonomial σ d)
      · intro i _ h
        have hi : i.val ≠ m := fun e => h (Subtype.ext e)
        simp [smul_monomial, coeff_monomial, hi]
      · exact fun h => (h (@Finset.mem_univ (DegreeMonomial σ d) (Fintype.ofFinite _) ⟨m, hm⟩)).elim
    · simp [coeffVector, smul_monomial, coeff_monomial]
  · simp only [hm, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hi : i.val ≠ m := fun e => hm (e ▸ i.property)
    simp [smul_monomial, coeff_monomial, hi]

/-- Polynomial giving a target coefficient after a fixed linear operation on homogeneous
degree-`d` inputs. -/
noncomputable def componentCoordinate (d e : ℕ) (f : MvPolynomial σ K →ₗ[K] MvPolynomial τ K)
    (j : DegreeMonomial τ e) : MvPolynomial (DegreeMonomial σ d) K := by
  classical
  let _ := Fintype.ofFinite (DegreeMonomial σ d)
  exact ∑ i : DegreeMonomial σ d, X i * C ((f (monomial i.val 1)).coeff j.val)

/-- Evaluating the coordinate polynomials applies the linear operation to the extracted form. -/
theorem eval_componentCoordinate (d e : ℕ) (f : MvPolynomial σ K →ₗ[K] MvPolynomial τ K)
    (p : MvPolynomial σ K) :
    (fun j => eval (coeffVector d p) (componentCoordinate d e f j)) =
      coeffVector e (f (homogeneousComponent d p)) := by
  classical
  let _ := Fintype.ofFinite (DegreeMonomial σ d)
  funext j
  rw [homogeneousComponent_eq_sum_basis]
  simp [coeffVector, componentCoordinate, map_sum]

/-- To transport an approximation, it suffices to implement the linear operation on actual
degree-`d` circuit outputs and realize their target coefficients with the new gate budget. -/
theorem geometricApprox_componentMap {d e s t : ℕ} {p : MvPolynomial σ K}
    (h : geometricApprox d s p) (f : MvPolynomial σ K →ₗ[K] MvPolynomial τ K)
    (hf : ∀ m ≤ s, ∀ c : VPVNP.Circuit K σ m,
      coeffVector e (f (homogeneousComponent d c.polynomial)) ∈ circuitImage K τ e t) :
    geometricApprox e t (f (homogeneousComponent d p)) := by
  unfold geometricApprox
  rw [← eval_componentCoordinate]
  refine imageClosure_mono ?_ (imageClosure_polynomial h (componentCoordinate d e f))
  rintro _ ⟨_, ⟨m, hm, c, rfl⟩, rfl⟩
  change (fun j => eval (coeffVector d c.polynomial) (componentCoordinate d e f j)) ∈ _
  rw [eval_componentCoordinate]
  exact hf m hm c

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0115
section


-- SOURCE OAI.Computability.BorderVNP.SignedFamily
section
/-!
# The signed polynomial of equation (2.1)

Every monomial chooses one variable at each bit position. Its integer coefficient
counts positive halts minus negative halts under the `n ^ 100` simulated-step clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

/-- The signed universal path-count polynomial on the paired bit variables. -/
noncomputable def Pstar (n : ℕ) : MvPolynomial (Fin n × Bool) ℤ :=
  VPVNP.pairedPolynomial signedCount

/-- Base change sends the integer path sums to their images in the coefficient ring. -/
theorem map_Pstar {R : Type*} [CommRing R] (n : ℕ) :
    MvPolynomial.map (Int.castRingHom R) (Pstar n) =
      VPVNP.pairedPolynomial (fun x => (signedCount x : R)) :=
  VPVNP.map_pairedPolynomial _ _

/-- The coefficient query addressed by a bit word is its signed path sum. -/
@[simp] theorem coeff_Pstar {n : ℕ} (x : Fin n → Bool) :
    (Pstar n).coeff (VPVNP.pairedExponent x) = signedCount x :=
  VPVNP.coeff_pairedPolynomial _ _

/-- Each term has one variable from each pair and hence is homogeneous of degree `n`. -/
theorem Pstar_isHomogeneous (n : ℕ) : (Pstar n).IsHomogeneous n :=
  VPVNP.pairedPolynomial_isHomogeneous _

/-- A single bit-position variable has exponent at most one. -/
theorem Pstar_multilinear (n : ℕ) (z : Fin n × Bool) : (Pstar n).degreeOf z ≤ 1 :=
  VPVNP.pairedPolynomial_multilinear _ _

/-- The all-zero nonempty word starts already halted with value one. Its monomial
survives in every nontrivial coefficient ring, even when signed path counts cancel. -/
theorem totalDegree_map_Pstar {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) :
    (MvPolynomial.map (Int.castRingHom R) (Pstar n)).totalDegree = n := by
  rw [map_Pstar]
  by_cases hn : n = 0
  · subst n
    exact Nat.le_zero.mp (VPVNP.pairedPolynomial_isHomogeneous _).totalDegree_le
  · apply VPVNP.pairedPolynomial_totalDegree _ (fun _ => false)
    simp [signedCount_allFalse (Nat.pos_of_ne_zero hn)]

/-- The structural assertions of Theorem 1.1 hold after arbitrary field specialization. -/
theorem Pstar_structure (F : Type*) [Field F] (n : ℕ) :
    Fintype.card (Fin n × Bool) = 2 * n ∧
    (MvPolynomial.map (Int.castRingHom F) (Pstar n)).IsHomogeneous n ∧
    (MvPolynomial.map (Int.castRingHom F) (Pstar n)).totalDegree = n ∧
    ∀ z, (MvPolynomial.map (Int.castRingHom F) (Pstar n)).degreeOf z ≤ 1 := by
  have h := totalDegree_map_Pstar (R := F) n
  rw [map_Pstar] at h ⊢
  exact ⟨by simp [Nat.mul_comm], VPVNP.pairedPolynomial_isHomogeneous _, h,
    VPVNP.pairedPolynomial_multilinear _⟩

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingSplitSpecialization
section
/-!
# The one-hot specialization of the signed universal polynomial

Section 4.3 fixes the program, data, and padding bits. Each of the remaining
bits belongs to a row and represents one possible value of that row's index.
Specializing the zero-bit variables to one and the one-bit variables to their
index variables recovers the full set-multilinear form of the signed table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial VPVNP
open scoped Classical

variable {n : ℕ} {P I J : Type*}

/-- Physical input with the prescribed fixed bits and exactly the chosen bit in each row. -/
noncomputable def oneHotWord (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool)
    (a : I → J) (v : Fin n) : Bool :=
  (layout v).elim pins (fun ij => decide (a ij.1 = ij.2))

/-- One literal projection of the paired bit variables. All fixed bits use the indicator
of their prescribed value. The free alternatives use `1` and `X (i,j)`. -/
def oneHotProjection {R : Type*} [Zero R] [One R]
    (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool) :
    Projection R (Fin n × Bool) (I × J) := fun (v, b) =>
  (layout v).elim (fun u => .inr (if b = pins u then 1 else 0))
    (fun ij => if b then .inl ij else .inr 1)

private theorem oneHotWord_injective (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool) :
    Function.Injective (oneHotWord layout pins) := by
  intro a b hab
  funext i
  simpa [oneHotWord] using congrFun hab (layout.symm (.inr (i, b i)))

private theorem exists_oneHotWord (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool)
    (x : Fin n → Bool) (fixed : ∀ u, x (layout.symm (.inl u)) = pins u)
    (rows : ∀ i, ∃! j, x (layout.symm (.inr (i,j))) = true) :
    ∃ a : I → J, oneHotWord layout pins a = x := by
  choose a htrue huniq using rows
  refine ⟨a, funext fun v => ?_⟩
  obtain ⟨w, rfl⟩ := layout.symm.surjective v
  rcases w with u | ⟨i,j⟩
  · simpa [oneHotWord] using (fixed u).symm
  · apply Bool.eq_iff_iff.mpr
    simp only [oneHotWord, Equiv.apply_symm_apply, Sum.elim_inr, decide_eq_true_eq]
    exact ⟨fun h => h ▸ htrue i, fun h => (huniq i j h).symm⟩

/-- The formal set-multilinear polynomial of a tensor with one index per row. -/
noncomputable def sidePolynomial {R : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (A : (I → J) → R) : MvPolynomial (I × J) R :=
  ∑ a : I → J, C (A a) * ∏ i, X (i, a i)

private theorem sidePolynomial_monomials {R : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (A : (I → J) → R) : sidePolynomial A =
      ∑ a, monomial (partyExponent Finset.univ a) (A a) := by
  simp only [sidePolynomial, partyExponent, monomial_sum_index, X]

/-- Every monomial in the support has one factor per group. -/
theorem sidePolynomial_isHomogeneous {R : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (A : (I → J) → R) : (sidePolynomial A).IsHomogeneous (Fintype.card I) := by
  rw [sidePolynomial_monomials]
  apply IsHomogeneous.sum
  intro a _
  exact isHomogeneous_monomial _ (by simp)

/-- Reading the coefficient of the monomial selected by all parties recovers the tensor entry. -/
theorem coeff_sidePolynomial {R : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (A : (I → J) → R) (a : I → J) :
    (sidePolynomial A).coeff (partyExponent Finset.univ a) = A a := by
  classical
  have evalExponent (b : I → J) (i : I) (j : J) :
      partyExponent Finset.univ b (i,j) = if b i = j then 1 else 0 := by
    rw [partyExponent, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp [Finsupp.single_apply]
    · intro i' _ hi
      simp [hi]
    · simp
  have inj : Function.Injective (partyExponent (Finset.univ : Finset I) (J := J)) := by
    intro b c h
    funext i
    simpa [evalExponent] using DFunLike.congr_fun h (i, c i)
  simp [sidePolynomial_monomials, coeff_monomial, inj.eq_iff]

/-- The signed path program's one-hot tests and signed output imply the exact
specialization of equation (2.1) claimed in §4.3, over every coefficient ring. -/
theorem oneHotProjection_Pstar (R : Type*) [CommRing R] [Fintype P] [Fintype I] [Fintype J]
    (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool) (A : (I → J) → ℤ)
    (correct : ∀ a, signedCount (oneHotWord layout pins a) = A a)
    (reject : ∀ x : Fin n → Bool, (∀ u, x (layout.symm (.inl u)) = pins u) →
      (¬ ∀ i, ∃! j, x (layout.symm (.inr (i,j))) = true) → signedCount x = 0) :
    (oneHotProjection (R := R) layout pins).hom (map (Int.castRingHom R) (Pstar n)) =
      sidePolynomial (fun a => (A a : R)) := by
  classical
  let factor (x : Fin n → Bool) (v : Fin n) : MvPolynomial (I × J) R :=
    (oneHotProjection (R := R) layout pins (v, x v)).elim X C
  have product (a : I → J) :
      (∏ v, factor (oneHotWord layout pins a) v) = ∏ i, X (i, a i) := by
    rw [← layout.symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp [factor, oneHotProjection, oneHotWord, apply_ite]
  rw [map_Pstar]
  simp only [Projection.hom, pairedPolynomial, map_sum, map_mul, eval₂Hom_C, map_prod,
    eval₂Hom_X']
  change (∑ x, C (signedCount x : R) * ∏ v, factor x v) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (oneHotWord layout pins))),
    Finset.sum_image (oneHotWord_injective layout pins).injOn, sidePolynomial]
  · exact Finset.sum_congr rfl fun a _ => by rw [correct, product]
  · intro x _ hx
    by_cases fixed : ∀ u, x (layout.symm (.inl u)) = pins u
    · have bad : ¬ ∀ i, ∃! j, x (layout.symm (.inr (i,j))) = true := by
        intro good
        obtain ⟨a, ha⟩ := exists_oneHotWord layout pins x fixed good
        exact hx (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
      simp [reject x fixed bad]
    · obtain ⟨u, hu⟩ := not_forall.mp fixed
      rw [Finset.prod_eq_zero (Finset.mem_univ (layout.symm (.inl u))) (by
        simp [factor, oneHotProjection, hu]), mul_zero]

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeMeanClock
section
/-! # Clock and word capacity of the public incident-row label scan

The native table uses a constant number of instructions per incident record and label-bin trial.
Its costs depend on the number of records, while the integers in its comparisons depend on the
sum of their widths. These bounds keep the two dependencies separate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open TeamScales Filter

/-- A simultaneous bound for the initialization, all trial scores and the commit scans.
The alphabet factor allows the three nested loops over a candidate and an ordered bin. -/
def scanEnvelope (K cells degree Z : ℕ) : ℕ := K*(cells+1)*(degree+1)*(Z+1)^6

/-- Under the sparse Section 7.3 descriptor bounds the full label scan is strictly within the
public budget, uniformly for every positive team size. -/
theorem eventually_scanEnvelope {α : ℝ} (hα : 0 < α) (a : ℕ)
    (small : α*a < 1/10^6) (K B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r cells degree : ℕ, 1 ≤ r →
      (cells : ℝ) ≤ B*r*(n : ℝ)^(9/10 : ℝ) → (degree : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) →
      (scanEnvelope K cells degree (labelCount α a n) : ℝ) < r*(n : ℝ)^(95/100 : ℝ) := by
  let e : ℝ := 9/10+1/100+4*α*a*6
  have gap : e < 95/100 := by dsimp [e]; linarith only [small]
  let C := (K:ℝ)*(B+1)*2*2^6
  filter_upwards [eventually_labelCount_power hα a 6, eventually_rpow_gap gap (C+1),
    eventually_ge_atTop 1] with n hZ hC hn
  intro r cells degree hr hv hm
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have npos := zero_lt_one.trans_le hn'
  have rpos := zero_lt_one.trans_le hr'
  have oneV : 1 ≤ r*(n:ℝ)^(9/10 : ℝ) := one_le_mul_of_one_le_of_one_le hr' (Real.one_le_rpow hn' (by norm_num))
  have hcells : (cells:ℝ)+1 ≤ (B+1)*r*(n:ℝ)^(9/10:ℝ) := by
    rw [add_mul,one_mul,add_mul]; exact add_le_add hv oneV
  have hdegree : (degree:ℝ)+1 ≤ 2*(n:ℝ)^(1/100:ℝ) := by
    rw [two_mul]; exact add_le_add hm (Real.one_le_rpow hn' (by norm_num))
  have halph : 0 < alphabet α n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos npos _)
  have hzpos : 1 ≤ labelCount α a n := pow_pos halph a
  have hz : (labelCount α a n:ℝ)+1 ≤ 2*labelCount α a n := by
    have hz' : 1 ≤ (labelCount α a n:ℝ) := by exact_mod_cast hzpos
    linarith only [hz']
  have hz6 := pow_le_pow_left₀ (by positivity : 0 ≤ (labelCount α a n:ℝ)+1) hz 6
  rw [mul_pow] at hz6
  calc
    _ = (K:ℝ)*((cells:ℝ)+1)*((degree:ℝ)+1)*((labelCount α a n:ℝ)+1)^6 := by
      simp [scanEnvelope]
    _ ≤ K*((B+1)*r*(n:ℝ)^(9/10:ℝ))*(2*(n:ℝ)^(1/100:ℝ))*(2^6*(n:ℝ)^(4*α*a*(6:ℕ))) := by
      gcongr
      exact hz6.trans (mul_le_mul_of_nonneg_left hZ (by positivity))
    _ = r*(C*(n:ℝ)^e) := by dsimp [e,C]; rw [Real.rpow_add npos,Real.rpow_add npos]; ring
    _ < r*((C+1)*(n:ℝ)^e) := by gcongr; exact lt_add_one _
    _ ≤ _ := mul_le_mul_of_nonneg_left hC rpos.le

/-- The chosen team word width can hold any fixed polynomial in the address scale,
uniformly over all team sizes. -/
theorem eventually_polynomial_word (d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r w : ℕ, 1 ≤ r →
    logWidth r n ^ 2 ≤ w → (2*n*r)^d < 2^w := by
  filter_upwards [eventually_ge_atTop (2^(d+1))] with n hn
  intro r w hr hw
  have hex : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth; rw [← Real.natCeil_logb_natCast]; norm_cast
  have hm : n ≤ 2*n*r := (by omega : n ≤ 2*n).trans (Nat.le_mul_of_pos_right _ hr)
  have hx : 2*n*r ≤ 2^logWidth r n := by rw [hex]; exact Nat.le_pow_clog (by decide) _
  have hd : d < logWidth r n := by
    have he := (hn.trans hm).trans hx
    exact Nat.lt_of_succ_le ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp he)
  calc
    _ ≤ (2^logWidth r n)^d := Nat.pow_le_pow_left hx _
    _ = 2^(logWidth r n*d) := (pow_mul ..).symm
    _ < 2^(logWidth r n^2) := by rw [sq]; exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left hd (by omega))
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hw

/-- All ordinary natural operands of the label score and any polynomial base address fit a
single permitted team word. The bound includes every directed bin and every data bin. -/
theorem eventually_label_word {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (hξ : 0 ≤ ξ) (K d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r R w base : ℕ, 1 ≤ r → R ≤ n →
    logWidth r n^2 ≤ w → base ≤ (2*n*r)^d →
    let W := exterior ξ r n*R
    let Z := labelCount α a n
    base + K*(W+1)^2*(Z+1)^6 < 2^w := by
  filter_upwards [eventually_labelCount_power hα a 1, eventually_polynomial_word (max d 11 + 1),
    eventually_ge_atTop (max K 1)] with n hZ word hn
  intro r R w base hr hR hw hb W Z
  have hn' : 1 ≤ n := (le_max_right ..).trans hn
  have hone : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hlabel : Z ≤ n := by
    have h := hZ.trans (Real.rpow_le_rpow_of_exponent_le hone (show 4*α*a*(1:ℕ) ≤ 1 by norm_num only [Nat.cast_one,mul_one]; linarith only [small]))
    simpa using h
  have hfloor : width n (1-ξ) ≤ n := by
    apply Nat.floor_le_of_le
    simpa using (Real.rpow_le_rpow_of_exponent_le hone (show 1-ξ ≤ 1 by linarith only [hξ]))
  let x := 2*n*r
  have hrn : 1 ≤ n*r := Nat.mul_pos hn' hr
  have hnr : n ≤ n*r := Nat.le_mul_of_pos_right n hr
  have hx : 2 ≤ x := by dsimp [x]; rw [Nat.mul_assoc]; omega
  have hW : W+1 ≤ x^2 := by
    have h : W ≤ (n*r)*n := by dsimp [W,exterior]; calc
      r*width n (1-ξ)*R ≤ r*n*n := by gcongr
      _ = _ := by ring
    have hh := (Nat.mul_le_mul_left (n*r) hnr)
    dsimp [x]; rw [Nat.mul_assoc 2 n r,sq]; nlinarith only [h,hh,hrn,pow_pos (show 0 < n*r from hrn) 2]
  have hZx : Z+1 ≤ x := by dsimp [x]; rw [Nat.mul_assoc]; omega
  have hk : K ≤ x := by have := (le_max_left K 1).trans hn; dsimp [x]; rw [Nat.mul_assoc]; omega
  have hcalc : K*(W+1)^2*(Z+1)^6 ≤ x^11 := calc
    _ ≤ x*(x^2)^2*x^6 := by gcongr
    _ = _ := by ring
  have hxd := Nat.pow_le_pow_right (by omega : 0 < x) (le_max_left d 11)
  have hxv := Nat.pow_le_pow_right (by omega : 0 < x) (le_max_right d 11)
  calc
    _ ≤ x^(max d 11)+x^(max d 11) := Nat.add_le_add (hb.trans hxd) (hcalc.trans hxv)
    _ ≤ x^(max d 11+1) := by rw [pow_succ,← Nat.mul_two]; exact Nat.mul_le_mul_left _ hx
    _ < _ := word r w hr hw

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingDemand
section
/-!
# Incidence of shared lists and literal deliveries

In §8.3, lists assigned to a single team are read locally and do not need a
physical transmission. Every other list or delivery is routed once. The team
weight of §8.2 pays for both incident ends of shared lists and all incoming
deliveries. Proposition 7.2 pays for outgoing literal data separately.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Filter TeamScales

variable {R : ℕ} {Item : Type*} [Fintype Item]

/-- Total width of descriptors with the given ordered source and destination. -/
def orderedWidth (src dst : Item → Fin R) (bits : Item → ℕ) (u v : Fin R) : ℕ :=
  ∑ i, if src i = u ∧ dst i = v then bits i else 0

/-- The unordered list at each pair concatenates both orientations. -/
def combinedWidth (src dst : Item → Fin R) (bits : Item → ℕ) (u v : Fin R) : ℕ :=
  orderedWidth src dst bits u v + orderedWidth src dst bits v u

/-- Bits paid for at one specified endpoint, restricting to a class of descriptors. -/
def teamBits (endpoint : Item → Fin R) (bits : Item → ℕ) (kind : Item → Bool) (u : Fin R) : ℕ :=
  ∑ i, if kind i ∧ endpoint i = u then bits i else 0

private theorem oneEnd (src dst : Item → Fin R) (bits : Item → ℕ) (u : Fin R) :
    ∑ v, orderedWidth src dst bits u v = ∑ i, if src i = u then bits i else 0 := by
  simp only [orderedWidth]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : src i = u <;> simp [h, eq_comm]

private theorem splitTeamBits (ep : Item → Fin R) (bits : Item → ℕ) (data : Item → Bool)
    (u : Fin R) : (∑ i, if ep i = u then bits i else 0) =
      teamBits ep bits (!data ·) u + teamBits ep bits data u := by
  rw [teamBits, teamBits, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases data i <;> simp

/-- Raw incidence overestimates the actual traffic, since co-located data
and co-located shared lists disappear from the physical blocks. -/
theorem incidence_le (src dst : Item → Fin R) (bits : Item → ℕ) (data : Item → Bool)
    (u : Fin R) :
    ∑ v, demand (combinedWidth src dst bits) u v ≤
      teamBits src bits (!data ·) u + teamBits dst bits (!data ·) u +
        teamBits dst bits data u + teamBits src bits data u := by
  have reverse (v : Fin R) : orderedWidth src dst bits v u = orderedWidth dst src bits u v := by
    simp [orderedWidth, and_comm]
  calc
    _ ≤ ∑ v, (orderedWidth src dst bits u v + orderedWidth dst src bits u v) := by
      apply Finset.sum_le_sum
      intro v _
      rw [← reverse v]
      by_cases hu : u = v
      · simp [demand, hu]
      · rcases le_total u v with huv | hvu
        · simp [demand, hu, min_eq_left huv, max_eq_right huv, combinedWidth]
        · simp [demand, hu, min_eq_right hvu, max_eq_left hvu, combinedWidth, add_comm]
    _ = _ := by
      rw [Finset.sum_add_distrib, oneEnd, oneEnd, splitTeamBits src bits data, splitTeamBits dst bits data]
      omega

/-- Adding the two or three allowed literal fields preserves the incidence
budget required by (8.2), uniformly over all team sizes and descriptor lists. -/
theorem eventually_incidence {ξ α : ℝ} (hlit : ξ < α / 3) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (src dst : Item → Fin R) (bits : Item → ℕ)
      (data : Item → Bool) (u : Fin R),
      256 * (teamBits src bits (!data ·) u + teamBits dst bits (!data ·) u +
        teamBits dst bits data u) ≤ exterior ξ r n →
      teamBits src bits data u ≤ 3 * r * literal α n →
      ∑ v, demand (combinedWidth src dst bits) u v ≤ exterior ξ r n / 64 := by
  filter_upwards [eventually_literals_le hlit 768] with n hn
  intro r src dst bits data u assigned outgoing
  have ho : 256 * teamBits src bits data u ≤ exterior ξ r n := calc
    _ ≤ 256 * (3*r*literal α n) := Nat.mul_le_mul_left _ outgoing
    _ = 768*r*literal α n := by ring
    _ ≤ _ := hn r
  have hi := incidence_le src dst bits data u
  omega

end Routing

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ModelHomogenizeGate
section


/-! # Homogenization of a multiplication gate

For degree `k` there are `k + 1` possible degree splits. Reading already computed
components through their gate references, one multiplication and one addition per
split suffice to accumulate the product component in any characteristic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Homogenize

open VPVNP MvPolynomial

variable {R σ : Type*} [CommRing R] {n : ℕ}

/-- Accumulating a sum of products costs two gates per term and retains the input wires. -/
theorem append_sum_products {ι : Type*} (p : Program R σ n) (s : Finset ι)
    (a b : ι → MvPolynomial σ R) (ha : ∀ i ∈ s, HasWire p (a i))
    (hb : ∀ i ∈ s, HasWire p (b i)) :
    ∃ l ≤ n + 2 * s.card, ∃ q : Program R σ l, Preserves p q ∧
      HasWire q (∑ i ∈ s, a i * b i) :=
  Interpreted.append_sum_products C X p s (by simpa only [map_zero] using Interpreted.hasWire_const C X p 0) a b ha hb

/-- One degree component of a product costs at most two gates per degree split.
Every existing reference survives the extension, including the components of both inputs. -/
theorem append_product_component (p : Program R σ n) (k : ℕ) {a b : MvPolynomial σ R}
    (ha : ∀ i ≤ k, HasWire p (homogeneousComponent i a))
    (hb : ∀ i ≤ k, HasWire p (homogeneousComponent i b)) :
    ∃ l ≤ n + 2 * (k + 1), ∃ q : Program R σ l, Preserves p q ∧
      HasWire q (homogeneousComponent k (a * b)) := by
  rw [homogeneousComponent_mul]
  simpa only [Finset.Nat.card_antidiagonal] using
    append_sum_products p (Finset.HasAntidiagonal.antidiagonal k) (fun ij => homogeneousComponent ij.1 a)
      (fun ij => homogeneousComponent ij.2 b)
      (fun ij hij => ha ij.1 ((Finset.HasAntidiagonal.mem_antidiagonal.mp hij) ▸ Nat.le_add_right ..))
      (fun ij hij => hb ij.2 ((Finset.HasAntidiagonal.mem_antidiagonal.mp hij) ▸ Nat.le_add_left ..))

end Homogenize

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ModelBaseChange
section


/-!
# Extending scalars in the geometric border model

The equations of the degree-component circuit image extend over an infinite field by
specializing a generic scalar at each scalar label. Conversely, an equation with coefficients
in the larger field restricts to equations over the base by taking linear coordinates of its
coefficients. Consequently the geometric gate bound is invariant under every field extension.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {K E σ : Type*} [Field K] [Field E] [Algebra K E]

private theorem specialization {k e a σ : Type*} [Field k] [Field a] {d m : ℕ}
    (g : VPVNP.Circuit (MvPolynomial e k) σ m) (t : MvPolynomial (DegreeMonomial σ d) k)
    (f : MvPolynomial e k →+* a) :
    eval₂ (f.comp C) (coeffVector d (g.mapConstants f).polynomial) t =
      f (eval₂ C (fun j : DegreeMonomial σ d => g.polynomial.coeff j.val) t) := by
  rw [hom_eval₂, VPVNP.Circuit.map_polynomial]
  congr 1

/-- An equation holding on the degree component of every size-bounded circuit over an
infinite base field holds over an arbitrary extension field, at the same gate count. -/
theorem circuitImage_equation_baseChange [Infinite K] {d s : ℕ}
    (t : MvPolynomial (DegreeMonomial σ d) K)
    (ht : ∀ x ∈ circuitImage K σ d s, eval x t = 0) :
    ∀ x ∈ circuitImage E σ d s, eval x (map (algebraMap K E) t) = 0 := by
  rintro _ ⟨m, hm, c, rfl⟩
  let g := c.mapConstants (X : E → MvPolynomial E K)
  let u := eval₂ C (fun j : DegreeMonomial σ d => g.polynomial.coeff j.val) t
  have hu : u = 0 := by
    apply MvPolynomial.funext
    intro a
    rw [map_zero, ← specialization g t (eval a)]
    have ha : (eval a).comp C = RingHom.id K := by ext x; simp
    simpa only [ha, eval₂_id] using ht _ ⟨m, hm, g.mapConstants (eval a), rfl⟩
  let f := (aeval (id : E → E) : MvPolynomial E K →ₐ[K] E).toRingHom
  have hc : g.mapConstants f = c := by
    rw [VPVNP.Circuit.mapConstants_comp]
    apply VPVNP.Circuit.mapConstants_self
    intro x _
    simp [f]
  have hf : f.comp C = algebraMap K E := by ext a; simp [f]
  rw [eval_map, ← hf, ← hc, specialization]
  change f u = 0
  rw [hu, map_zero]

/-- Degree-component border membership over an infinite field descends from the extended
circuit image. This direction extends the equations by specializing generic scalar inputs. -/
theorem geometricApprox_of_baseChange [Infinite K] {d s : ℕ} {p : MvPolynomial σ K}
    (h : geometricApprox d s (map (algebraMap K E) p)) : geometricApprox d s p := by
  intro t ht
  have he := h (map (algebraMap K E) t) (circuitImage_equation_baseChange t ht)
  rw [coeffVector_map, ← map_eval] at he
  exact (algebraMap K E).injective (he.trans (map_zero _).symm)

/-- Ground points have the same degree-component image-closure membership over any extension
of an infinite field. Both the equations and the circuit scalar labels may be extended. -/
theorem geometricApprox_map_iff [Infinite K] (d s : ℕ) (p : MvPolynomial σ K) :
    geometricApprox d s (map (algebraMap K E) p) ↔ geometricApprox d s p := by
  refine ⟨geometricApprox_of_baseChange, fun h => ?_⟩
  unfold geometricApprox
  rw [coeffVector_map]
  apply map_mem_imageClosure _ h
  rintro _ ⟨m, hm, c, rfl⟩
  exact ⟨m, hm, c.mapConstants (algebraMap K E), by rw [c.map_polynomial, coeffVector_map]⟩

/-- For any base field, comparing geometric approximations passes to an embedding of its
algebraic closure into an algebraic closure of the extension. -/
theorem borderApprox_map_iff (d s : ℕ) (p : MvPolynomial σ K) :
    BorderApprox d s (map (algebraMap K E) p) ↔ BorderApprox d s p := by
  let : Algebra K (AlgebraicClosure E) :=
    ((algebraMap E (AlgebraicClosure E)).comp (algebraMap K E)).toAlgebra
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure E := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure E) := i.toRingHom.toAlgebra
  have hcomp : (algebraMap (AlgebraicClosure K) (AlgebraicClosure E)).comp
      (algebraMap K (AlgebraicClosure K)) =
      (algebraMap E (AlgebraicClosure E)).comp (algebraMap K E) := by
    ext x
    exact i.commutes x
  simpa only [BorderApprox, map_map, hcomp] using
    (geometricApprox_map_iff (E := AlgebraicClosure E) d s (map (algebraMap K (AlgebraicClosure K)) p))

/-- The geometric border size of a polynomial is invariant under extension of the scalar
field. -/
theorem borderSize_map (d : ℕ) (p : MvPolynomial σ K) :
    borderSize d (map (algebraMap K E) p) = borderSize d p := by
  apply Nat.le_antisymm
  · exact borderSize_le_iff.mpr ((borderApprox_map_iff _ _ _).mpr (borderSize_spec _ _))
  · exact borderSize_le_iff.mpr ((borderApprox_map_iff _ _ _).mp (borderSize_spec _ _))

/-- The geometric border size of an integer polynomial depends on the characteristic
alone. In positive characteristic it is the value over the prime field, and in characteristic
zero it is the value over the rationals. -/
theorem borderSize_intCast_eq {K F σ : Type*} [Field K] [Field F] (q d : ℕ)
    [CharP K q] [CharP F q] (p : MvPolynomial σ ℤ) :
    borderSize d (map (Int.castRingHom K) p) = borderSize d (map (Int.castRingHom F) p) := by
  have through (k : Type) [Field k] [Algebra k K] [Algebra k F] :
      borderSize d (map (Int.castRingHom K) p) = borderSize d (map (Int.castRingHom F) p) := by
    have hK : (algebraMap k K).comp (Int.castRingHom k) = Int.castRingHom K := Subsingleton.elim ..
    have hF : (algebraMap k F).comp (Int.castRingHom k) = Int.castRingHom F := Subsingleton.elim ..
    simpa only [map_map, hK, hF] using (borderSize_map (E := K) d (map (Int.castRingHom k) p)).trans
      (borderSize_map (E := F) d (map (Int.castRingHom k) p)).symm
  rcases CharP.char_is_prime_or_zero K q with hp | rfl
  · let : Fact q.Prime := ⟨hp⟩
    let := ZMod.algebra K q
    let := ZMod.algebra F q
    exact through (ZMod q)
  · let := CharP.charP_to_charZero K
    let := CharP.charP_to_charZero F
    exact through ℚ

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ModelOrdinary
section


/-!
# Full coefficient closure and the ordinary border class

The degree of a formal output is at most two to the number of binary gates. Thus at each
size the ordinary closure can be taken in the finite space of all coefficients through
that degree, with higher coefficients zero. Projecting this closure to any one degree
gives the weaker approximation condition of §2.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial VPVNP

variable {σ K : Type*} [Field K]

private theorem read_degree_bound {m : ℕ} (r : Ref K σ m)
    (w : Fin m → MvPolynomial σ K) (hw : ∀ i, (w i).totalDegree ≤ 2 ^ m) :
    (r.read C X w).totalDegree ≤ 2 ^ m := by
  cases r with
  | var i => simpa only [Ref.read, totalDegree_X] using Nat.one_le_pow m 2 (by decide)
  | const a => simp [Ref.read]
  | gate j => exact hw j

private theorem gate_degree_bound {m : ℕ} (P : Program K σ m) (i : Fin m) :
    (P.run C X i).totalDegree ≤ 2 ^ m := by
  induction P with
  | nil => exact Fin.elim0 i
  | @snoc n P op l r ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Program.run, Fin.lastCases_last, pow_succ]
      have hl := read_degree_bound l (P.run C X) ih
      have hr := read_degree_bound r (P.run C X) ih
      cases op with
      | add => exact (totalDegree_add ..).trans ((max_le hl hr).trans (by omega))
      | sub => exact (totalDegree_sub ..).trans ((max_le hl hr).trans (by omega))
      | mul => exact (totalDegree_mul ..).trans (by omega)
    · simp only [Program.run, Fin.lastCases_castSucc, pow_succ]
      exact (ih j).trans (by omega)

/-- The total degree of a circuit output is bounded in terms of its number of arithmetic
gates alone, including size-zero outputs. -/
theorem circuit_degree_bound {m : ℕ} (c : Circuit K σ m) : c.polynomial.totalDegree ≤ 2 ^ m :=
  read_degree_bound c.output _ (gate_degree_bound c.program)

/-- All coefficient vectors, with every degree retained, at a given gate bound. -/
def fullCircuitImage (K σ : Type*) [Field K] (s : ℕ) : Set ((σ →₀ ℕ) → K) :=
  {v | ∃ m ≤ s, ∃ c : Circuit K σ m, c.polynomial.coeff = v}

/-- Every high-degree coordinate vanishes on the full size-bounded image. -/
theorem fullCircuitImage_zero_above {s : ℕ} {v : (σ →₀ ℕ) → K} (hv : v ∈ fullCircuitImage K σ s)
    {i : σ →₀ ℕ} (hi : 2 ^ s < i.degree) : v i = 0 := by
  obtain ⟨m, hm, c, rfl⟩ := hv
  by_contra h
  exact hi.not_ge ((le_totalDegree (mem_support_iff.mpr h)).trans
    ((circuit_degree_bound c).trans (Nat.pow_le_pow_right (by decide) hm)))

/-- The ordinary geometric border predicate over the given ambient field. -/
def geometricFullApprox (s : ℕ) (p : MvPolynomial σ K) : Prop :=
  (fun i => p.coeff i) ∈ imageClosure (fullCircuitImage K σ s)

/-- The coordinate subspace containing all full outputs at a fixed size is finite
dimensional when the variable type is finite. -/
abbrev BoundedMonomial (σ : Type*) (D : ℕ) := {m : σ →₀ ℕ // m.degree ≤ D}

instance {σ : Type*} [Finite σ] (D : ℕ) : Finite (BoundedMonomial σ D) :=
  Finsupp.finite_of_degree_le D

/-- Full border approximation is equivalent to taking a finite coefficient closure through
degree `2 ^ s` and imposing vanishing of every higher coefficient of the target. -/
theorem geometricFullApprox_iff_cutoff (s : ℕ) (p : MvPolynomial σ K) :
    geometricFullApprox s p ↔
      (∀ i : σ →₀ ℕ, 2 ^ s < i.degree → p.coeff i = 0) ∧
      (fun i : BoundedMonomial σ (2 ^ s) => p.coeff i.val) ∈
        imageClosure ((fun (v : (σ →₀ ℕ) → K) (i : BoundedMonomial σ (2 ^ s)) => v i.val) ''
          fullCircuitImage K σ s) := by
  classical
  constructor
  · intro h
    constructor
    · intro i hi
      simpa only [eval_X] using h (X i) fun v hv => by
        simpa only [eval_X] using fullCircuitImage_zero_above hv hi
    · simpa only [eval_X] using imageClosure_polynomial h
        (fun i : BoundedMonomial σ (2 ^ s) => X i.val)
  · rintro ⟨hvan, hbounded⟩
    let extend (i : σ →₀ ℕ) : MvPolynomial (BoundedMonomial σ (2 ^ s)) K :=
      if hi : i.degree ≤ 2 ^ s then X ⟨i, hi⟩ else 0
    have recover (v : (σ →₀ ℕ) → K) (hv : ∀ i, 2 ^ s < i.degree → v i = 0) :
        (fun i => eval (fun j : BoundedMonomial σ (2 ^ s) => v j.val) (extend i)) = v := by
      funext i
      by_cases hi : i.degree ≤ 2 ^ s
      · simp only [extend, dite_eq_left hi, eval_X]
      · simp [extend, hi, hv i (Nat.lt_of_not_ge hi)]
    rw [geometricFullApprox, ← recover p.coeff hvan]
    refine imageClosure_mono ?_ (imageClosure_polynomial hbounded extend)
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    change (fun i => eval (fun j : BoundedMonomial σ (2 ^ s) => v j.val) (extend i)) ∈ _
    rw [recover v fun _ hi => fullCircuitImage_zero_above hv hi]
    exact hv

/-- Ordinary border approximation takes the closure of the entire output over the
algebraic closure of the scalar field. -/
def OrdinaryApprox (s : ℕ) (p : MvPolynomial σ K) : Prop :=
  geometricFullApprox s (map (algebraMap K (AlgebraicClosure K)) p)

/-- Projecting the entire output to degree `d` is a coordinate selection. -/
theorem geometricApprox_of_full {s : ℕ} {p : MvPolynomial σ K} (h : geometricFullApprox s p)
    (d : ℕ) : geometricApprox d s p := by
  have hc := imageClosure_polynomial h (fun i : DegreeMonomial σ d => (X i.val))
  simp only [eval_X] at hc
  apply imageClosure_mono _ hc
  rintro _ ⟨_, ⟨m, hm, c, rfl⟩, rfl⟩
  exact ⟨m, hm, c, rfl⟩

/-- Full approximation over the algebraic closure implies the component approximation
with the same gate bound. -/
theorem borderApprox_of_ordinary {s : ℕ} {p : MvPolynomial σ K} (h : OrdinaryApprox s p)
    (d : ℕ) : BorderApprox d s p := geometricApprox_of_full h d

/-- The usual nonuniform border VP class, with polynomially bounded variable count, degree,
and full-output geometric circuit size. -/
def IsBorderVP {X : ℕ → Type} [∀ n, Fintype (X n)] (p : Family K X) : Prop :=
  PFamily p ∧ ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n, OrdinaryApprox (s n) (p n)

/-- A superpolynomial degree-component border lower bound excludes the usual border VP
class, even when a different degree is selected at each family index. -/
theorem not_isBorderVP_of_eventual_size {X : ℕ → Type} [∀ n, Fintype (X n)] {p : Family K X}
    {d : ℕ → ℕ} (h : EventuallySuperpolynomial (fun n => borderSize (d n) (p n))) :
    ¬ IsBorderVP p := by
  rintro ⟨_, s, ⟨A, b, N, hs⟩, hp⟩
  apply h.not_polynomially_bounded
  exact ⟨A, b, N, fun n hn =>
    (borderSize_le_iff.mpr (borderApprox_of_ordinary (hp n) _)).trans (hs n hn)⟩

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0099x9
section


-- SOURCE OAI.Computability.BorderVNP.BranchCurvePlace
section
/-!
# Simultaneous specialization of all output coefficients

For a polynomial table over an infinite field, membership in its affine image
closure is equivalent to simultaneous specialization in one valuation ring of
the field of rational functions in the parameters. The valuation is allowed to
have arbitrary rank. Section 9.2 additionally needs a one-dimensional branch
of bounded degree for the residue algorithm.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- A point satisfying all relations on a subring of a field has a valuation
ring in that field taking its vanishing ideal into the maximal ideal. -/
theorem valuationRing_of_kernel_le {R K L : Type*} [CommRing R] [Field K] [Field L]
    (f : R →+* L) (g : R →+* K) (h : RingHom.ker f ≤ RingHom.ker g) :
    ∃ V : ValuationSubring L, f.range ≤ V.toSubring ∧
      ∀ r : R, g r = 0 → f r ∈ V.nonunits := by
  let specialization : f.range →+* K :=
    (Ideal.Quotient.lift (RingHom.ker f) g (fun r hr => h hr)).comp
      f.quotientKerEquivRange.symm.toRingHom
  have apply_specialization (r : R) : specialization (f.rangeRestrict r) = g r := by
    change (Ideal.Quotient.lift (RingHom.ker f) g (fun _ hr => h hr))
      (f.quotientKerEquivRange.symm (f.rangeRestrict r)) = g r
    have he : f.quotientKerEquivRange (Ideal.Quotient.mk (RingHom.ker f) r) = f.rangeRestrict r :=
      rfl
    rw [← he, RingEquiv.symm_apply_apply]
    rfl
  obtain ⟨V, hV, hm⟩ := Ideal.image_subset_nonunits_valuationSubring
    (RingHom.ker specialization) (RingHom.ker_ne_top specialization)
  refine ⟨V, hV, fun r hr => hm ⟨f.rangeRestrict r, ?_, rfl⟩⟩
  exact (apply_specialization r).trans hr

/-- Generic parameters in their rational function field. -/
abbrev ParameterField (σ K : Type*) [Field K] := FractionRing (MvPolynomial σ K)

/-- Inclusion of the polynomial table entries into the parameter field. -/
noncomputable def genericTable {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K) :
    MvPolynomial ι K →+* ParameterField σ K :=
  (algebraMap _ _).comp (eval₂Hom C Y)

private theorem eval_table {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (a : σ → K) (q : MvPolynomial ι K) :
    eval a (eval₂Hom C Y q) = eval (fun i => eval a (Y i)) q := by
  change eval a (eval₂ C Y q) = _
  rw [eval_eval₂]
  have h : (eval a).comp C = RingHom.id K := by ext; simp
  rw [h, eval₂_id]

/-- The valuative characterization of polynomial image closure. All polynomials
in the outputs are regular at the same place, with the residue given by their
evaluation at the prescribed coefficient vector. -/
theorem mem_imageClosure_iff_valuation {σ ι K : Type*} [Field K] [Infinite K]
    (Y : ι → MvPolynomial σ K) (c : ι → K) :
    c ∈ imageClosure (Set.range (fun a : σ → K => fun i => eval a (Y i))) ↔
      ∃ V : ValuationSubring (ParameterField σ K), (genericTable Y).range ≤ V.toSubring ∧
        ∀ q : MvPolynomial ι K,
          genericTable Y q - genericTable Y (C (eval c q)) ∈ V.nonunits := by
  let inc := algebraMap (MvPolynomial σ K) (ParameterField σ K)
  have hi : Function.Injective inc := IsFractionRing.injective _ _
  constructor
  · intro hc
    have hker : RingHom.ker (genericTable Y) ≤ RingHom.ker (eval c) := by
      intro q hq
      change eval c q = 0
      apply hc q
      rintro _ ⟨a, rfl⟩
      rw [← eval_table]
      change inc (eval₂Hom C Y q) = 0 at hq
      have h : eval₂Hom C Y q = 0 := hi (hq.trans (map_zero inc).symm)
      rw [h, map_zero]
    obtain ⟨V, hV, hres⟩ := valuationRing_of_kernel_le (genericTable Y) (eval c) hker
    refine ⟨V, hV, fun q => ?_⟩
    rw [← map_sub]
    exact hres (q - C (eval c q)) (by simp)
  · rintro ⟨V, _, hres⟩ q hq
    have hz : eval₂Hom C Y q = 0 := MvPolynomial.funext fun a => by
      rw [map_zero, eval_table]
      exact hq _ ⟨a, rfl⟩
    by_contra h
    let u := C (eval c q)⁻¹ * q
    have hu : eval c u = 1 := by simp [u, h]
    have hgu : genericTable Y u = 0 := by
      change inc (eval₂Hom C Y (C (eval c q)⁻¹ * q)) = 0
      rw [map_mul, hz, mul_zero, map_zero]
    have hm := hres u
    rw [hu, map_one, hgu, zero_sub] at hm
    have h1 : (1 : ParameterField σ K) ∈ V.nonunits := by simpa using V.nonunits.neg_mem hm
    simp [ValuationSubring.mem_nonunits_iff] at h1

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingClosure
section
/-!
# Simultaneous border approximations in a crossing

In §4.4 each first side has its own set of attainable splits. Fixing all other
tables specializes a polynomial equation to a polynomial in one side. Successively
using the closures for these independent inputs therefore gives a point in the
closure of the joint attainable sums.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial
open scoped BigOperators

variable {I K : Type*} {κ : I → Type*} [Field K]

/-- A product of independently attainable table sets, with all entries regarded as one
affine coordinate vector. -/
def jointTables (S : ∀ i, Set (κ i → K)) : Set ((i : I) × κ i → K) :=
  {a | ∀ i, (fun j => a ⟨i, j⟩) ∈ S i}

/-- Specializing all but one table preserves polynomiality in the remaining entries. -/
private theorem polynomial_slice [DecidableEq I] (q : MvPolynomial ((i : I) × κ i) K)
    (y : ∀ i, κ i → K) (i : I) :
    ∃ r : MvPolynomial (κ i) K, ∀ z : κ i → K,
      eval z r = eval (Sigma.uncurry (Function.update y i z)) q := by
  let block : ∀ j, κ j → MvPolynomial (κ i) K :=
    Function.update (fun j k => C (y j k)) i X
  refine ⟨eval₂ C (Sigma.uncurry block) q, fun z => ?_⟩
  rw [← eval_assoc]
  apply congrArg (fun v => eval v q)
  funext ⟨j, k⟩
  by_cases hj : j = i
  · subst j
    simp [block, Sigma.uncurry]
  · simp [block, Sigma.uncurry, hj]

variable [Fintype I]

/-- For a finite collection of independent inputs, closing each set of tables separately
gives exactly the Zariski closure of the jointly attainable table vectors. -/
theorem imageClosure_jointTables (S : ∀ i, Set (κ i → K)) :
    imageClosure (jointTables S) = jointTables (fun i => imageClosure (S i)) := by
  classical
  ext a
  constructor
  · intro ha i
    have h := imageClosure_polynomial ha (fun k : κ i => X (R := K) ⟨i, k⟩)
    simp only [eval_X] at h
    apply imageClosure_mono _ h
    rintro _ ⟨y, hy, rfl⟩
    exact hy i
  · intro ha q hq
    have aux (s : Finset I) (y : ∀ i, κ i → K) (hc : ∀ i ∈ s, y i ∈ imageClosure (S i))
        (he : ∀ i ∉ s, y i ∈ S i) : eval (Sigma.uncurry y) q = 0 := by
      induction s using Finset.induction_on generalizing y with
      | empty => exact hq _ (fun i => he i (Finset.notMem_empty i))
      | @insert i s hi ih =>
        obtain ⟨r, hr⟩ := polynomial_slice q y i
        have hzero := hc i (Finset.mem_insert_self ..) r (fun z hz => by
          rw [hr]
          apply ih
          · intro j hj
            have hji : j ≠ i := fun e => hi (e ▸ hj)
            simpa only [Function.update_of_ne hji] using hc j (Finset.mem_insert_of_mem hj)
          · intro j hj
            by_cases hji : j = i
            · subst j
              simpa only [Function.update_self] using hz
            · simpa only [Function.update_of_ne hji] using he j (by simp [hji, hj]))
        simpa only [hr, Function.update_eq_self] using hzero
    exact aux Finset.univ (fun i j => a ⟨i, j⟩) (fun i _ => ha i) (by simp)

/-- A polynomial contraction of independently approximated sides lies in the closure of
the contractions obtained by choosing actual parameters on every side. -/
theorem imageClosure_joint_contraction {O : Type*} {P : I → Type*}
    (side : ∀ i, P i → κ i → K) (a : ∀ i, κ i → K)
    (ha : ∀ i, a i ∈ imageClosure (Set.range (side i)))
    (Q : O → MvPolynomial ((i : I) × κ i) K) :
    (fun o => eval (Sigma.uncurry a) (Q o)) ∈ imageClosure
      (Set.range fun p : ∀ i, P i => fun o => eval (Sigma.uncurry fun i => side i (p i)) (Q o)) := by
  have h : Sigma.uncurry a ∈ imageClosure (jointTables (fun i => Set.range (side i))) := by
    rw [imageClosure_jointTables]
    exact ha
  apply imageClosure_mono _ (imageClosure_polynomial h Q)
  rintro _ ⟨y, hy, rfl⟩
  choose p hp using hy
  refine ⟨p, ?_⟩
  have he : (Sigma.uncurry fun i => side i (p i)) = y := by
    funext ⟨i, j⟩
    exact congrFun (hp i) j
  exact congrArg (fun z o => eval z (Q o)) he

/-- Contract each approximated first-side table against a fixed opposite-side table and sum
over orientations. This is the linear contraction used in the last paragraph of §4.4. -/
theorem imageClosure_sum_contractions {O : Type*} {P : I → Type*} [∀ i, Fintype (κ i)]
    (side : ∀ i, P i → κ i → K) (a : ∀ i, κ i → K)
    (ha : ∀ i, a i ∈ imageClosure (Set.range (side i)))
    (weights : ∀ i, O → κ i → K) :
    (fun o => ∑ i, ∑ j, weights i o j * a i j) ∈ imageClosure
      (Set.range fun p : ∀ i, P i => fun o => ∑ i, ∑ j, weights i o j * side i (p i) j) := by
  let Q (o : O) : MvPolynomial ((i : I) × κ i) K :=
    ∑ i, ∑ j, C (weights i o j) * X ⟨i, j⟩
  have eqv (v : ∀ i, κ i → K) (o : O) :
      eval (Sigma.uncurry v) (Q o) = ∑ i, ∑ j, weights i o j * v i j := by
    simp only [Q, map_sum, map_mul, eval_C, eval_X, Sigma.uncurry]
  simpa only [eqv] using imageClosure_joint_contraction side a ha Q

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingSpan
section
/-!
# Tensor powers at a point in a Zariski closure

Lemma 3.3 expresses a power of a limiting tensor as an exact linear combination of
powers of attainable tensors. The bound on the number of terms counts multisets of
coordinates. It requires neither a division by a factorial nor an infinite base field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial
open scoped BigOperators

variable {ι K : Type*} [Field K]

/-- The coordinates of the ordered tensor power of a vector in a product basis. -/
def coordinatePower (t : ℕ) (x : ι → K) (w : Fin t → ι) : K :=
  ∏ i, x (w i)

/-- Each coordinate of the tensor-power map is a monomial. -/
theorem coordinatePower_eval (t : ℕ) (x : ι → K) (w : Fin t → ι) :
    eval x (∏ i, (X (w i) : MvPolynomial ι K)) = coordinatePower t x w := by
  simp [coordinatePower]

variable [Fintype ι]

/-- A linear functional on a finite coordinate space is represented by a linear polynomial. -/
private theorem polynomial_of_linear (f : (ι → K) →ₗ[K] K) :
    ∃ q : MvPolynomial ι K, ∀ x : ι → K, eval x q = f x := by
  classical
  refine ⟨∑ i, X i * C (f (Pi.single i 1)), fun x => ?_⟩
  simp only [map_sum, map_mul, eval_X, eval_C]
  conv_rhs => rw [← Finset.univ_sum_single x, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul']
  simp

/-- Linear equations cut out the span of any subset of a finite coordinate space. -/
theorem imageClosure_subset_span (S : Set (ι → K)) :
    imageClosure S ⊆ (Submodule.span K S : Set (ι → K)) := by
  intro x hx
  by_contra h
  obtain ⟨f, hfx, hS⟩ := Submodule.exists_le_ker_of_notMem h
  obtain ⟨q, hq⟩ := polynomial_of_linear f
  exact hfx ((hq x).symm.trans (hx q fun y hy =>
    (hq y).trans (hS (Submodule.subset_span hy))))

/-- All powers of a point in the closure lie in the span of actual powers, even in
positive characteristic. -/
theorem coordinatePower_mem_span {S : Set (ι → K)} {x : ι → K}
    (hx : x ∈ imageClosure S) (t : ℕ) :
    coordinatePower t x ∈ Submodule.span K (coordinatePower t '' S) := by
  classical
  apply imageClosure_subset_span
  simpa only [coordinatePower_eval] using
    imageClosure_polynomial hx (fun w : Fin t → ι => ∏ i, X (w i))

/-- The dimension of the span of actual powers is bounded by the number of degree-`t`
monomials in the ambient coordinates. -/
theorem finrank_powerSpan_le (S : Set (ι → K)) (t : ℕ) :
    Module.finrank K (Submodule.span K (coordinatePower t '' S)) ≤
      (Fintype.card ι + t - 1).choose t := by
  classical
  let wordMultiset (w : Fin t → ι) : Sym ι t := ⟨List.ofFn w, by simp⟩
  let lift := LinearMap.funLeft K K wordMultiset
  have h : Submodule.span K (coordinatePower t '' S) ≤ LinearMap.range lift := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, rfl⟩
    refine ⟨fun m : Sym ι t => (m.val.map x).prod, ?_⟩
    funext w
    change ((↑(List.ofFn w) : Multiset ι).map x).prod = ∏ i, x (w i)
    simp [Function.comp_def, Fin.prod_ofFn]
  calc
    _ ≤ Module.finrank K (LinearMap.range lift) := Submodule.finrank_mono h
    _ ≤ Module.finrank K (Sym ι t → K) := lift.finrank_range_le
    _ = _ := (Module.finrank_pi K).trans (Sym.card_sym_eq_choose t)

/-- Choose a basis from the attainable powers, and express the limiting power in that basis. -/
theorem coordinatePower_interpolate {S : Set (ι → K)} {x : ι → K}
    (hx : x ∈ imageClosure S) (t : ℕ) :
    ∃ b ≤ (Fintype.card ι + t - 1).choose t, ∃ a : Fin b → ι → K, ∃ c : Fin b → K,
      (∀ i, a i ∈ S) ∧ coordinatePower t x = ∑ i, c i • coordinatePower t (a i) := by
  classical
  obtain ⟨f, hf, hspan, _⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq K (coordinatePower t '' S)
  choose a ha he using hf
  have h := coordinatePower_mem_span hx t
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun K] at h
  obtain ⟨c, hc⟩ := h
  refine ⟨_, finrank_powerSpan_le S t, a, c, ha, ?_⟩
  simpa only [he] using hc.symm

/-- Expanding the attainable sums in Lemma 3.3 gives at most
`choose(v + t - 1, t) * L ^ t` ordinary product terms. Each outer index selects
an actual parameter assignment and each inner word selects its `t` network factors. -/
theorem interpolate_network_sums {α : Type*} {L : ℕ} (term : α → Fin L → ι → K)
    {x : ι → K} (hx : x ∈ imageClosure (Set.range fun p => ∑ i, term p i)) (t : ℕ) :
    ∃ b ≤ (Fintype.card ι + t - 1).choose t, ∃ p : Fin b → α, ∃ c : Fin b → K,
      ∀ w : Fin t → ι, coordinatePower t x w =
        ∑ i, ∑ word : Fin t → Fin L, c i * ∏ j, term (p i) (word j) (w j) := by
  classical
  obtain ⟨b, hb, a, c, ha, hsum⟩ := coordinatePower_interpolate hx t
  choose p hp using ha
  refine ⟨b, hb, p, c, fun w => ?_⟩
  have hw := congrFun hsum w
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordinatePower, ← hp] at hw
  simpa only [coordinatePower, Finset.sum_apply, Fintype.prod_sum, Finset.mul_sum] using hw

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.OrderedModel
section
/-!
# Ordered circuits and degree-component approximation

The free associative algebra has a basis indexed by words. Section 13 uses ordered binary
multiplication, with arbitrary reuse of previous gates. Approximation in degree `d` uses only
the coordinates of the words of length `d`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Ordered

/-- Noncommutative polynomials in the alphabet `σ`, with their word basis. -/
abbrev WordPoly (K σ : Type*) [CommRing K] := MonoidAlgebra K (FreeMonoid σ)

/-- The word with the given letters in the order of their positions. -/
def word {σ : Type*} {d : ℕ} (a : Fin d → σ) : FreeMonoid σ :=
  FreeMonoid.ofList (List.ofFn a)

/-- The degree-`d` word coefficients. -/
def coefficients {K σ : Type*} [CommRing K] (d : ℕ) (p : WordPoly K σ) :
    (Fin d → σ) → K := fun a => p.coeff (word a)

/-- Interpretation of a shared circuit in the word algebra. -/
noncomputable def output {K σ : Type*} [CommRing K] {s : ℕ} (c : VPVNP.Circuit K σ s) :
    WordPoly K σ :=
  c.eval (MonoidAlgebra.single 1) (fun a => MonoidAlgebra.single (FreeMonoid.of a) 1)

/-- The projected image of all ordered circuit shapes at a fixed binary gate bound. -/
def degreeImage (K σ : Type*) [Field K] (d s : ℕ) : Set ((Fin d → σ) → K) :=
  {v | ∃ m ≤ s, ∃ c : VPVNP.Circuit K σ m, coefficients d (output c) = v}

/-- Geometric border approximation over the algebraic closure of the coefficient field. -/
def approximates {F σ : Type*} [Field F] (d s : ℕ) (p : WordPoly F σ) : Prop :=
  (fun a => algebraMap F (AlgebraicClosure F) (coefficients d p a)) ∈
    imageClosure (degreeImage (AlgebraicClosure F) σ d s)

/-- Any word polynomial is computed by a finite shared ordered circuit. -/
theorem exists_output {K σ : Type*} [CommRing K] (p : WordPoly K σ) :
    ∃ n, ∃ c : VPVNP.Circuit K σ n, output c = p := by
  let P (f : WordPoly K σ) := ∃ n, ∃ c : VPVNP.Circuit K σ n, output c = f
  have combine (op : VPVNP.BinOp) {f g : WordPoly K σ} (hf : P f) (hg : P g) :
      P (op.apply f g) := by
    obtain ⟨_, c, rfl⟩ := hf
    obtain ⟨_, e, rfl⟩ := hg
    exact ⟨_, VPVNP.Circuit.combine op c e, VPVNP.Circuit.eval_combine ..⟩
  have constant (r : K) : P (MonoidAlgebra.single 1 r) :=
    ⟨0, VPVNP.Circuit.constant r, rfl⟩
  refine MonoidAlgebra.induction_on (motive := P) p ?_ (fun _ _ => combine .add) ?_
  · intro w
    induction w using FreeMonoid.mulRecOn with
    | one => exact constant 1
    | of_mul a w ih =>
      rw [map_mul]
      exact combine .mul ⟨0, VPVNP.Circuit.variable a, rfl⟩ ih
  · intro r f hf
    rw [Algebra.smul_def]
    exact combine .mul (constant r) hf

/-- Every word polynomial has some finite border approximation in any specified degree. -/
theorem exists_approximation {F σ : Type*} [Field F] (d : ℕ) (p : WordPoly F σ) :
    ∃ s, approximates d s p := by
  obtain ⟨m, c, hc⟩ := exists_output
    (MonoidAlgebra.mapRingHom (FreeMonoid σ) (algebraMap F (AlgebraicClosure F)) p)
  refine ⟨m, subset_imageClosure _ ⟨m, le_rfl, c, ?_⟩⟩
  rw [hc]
  funext a
  exact MonoidAlgebra.coeff_mapRingHom ..

/-- Least gate count for approximating the specified length of words. -/
noncomputable def borderSize {F σ : Type*} [Field F] (d : ℕ) (p : WordPoly F σ) : ℕ := by
  classical
  exact Nat.find (exists_approximation d p)

/-- The minimum is equivalent to the projected image-closure definition. -/
theorem borderSize_le_iff {F σ : Type*} [Field F] {d s : ℕ} {p : WordPoly F σ} :
    borderSize d p ≤ s ↔ approximates d s p := by
  classical
  rw [borderSize, Nat.find_le_iff]
  refine ⟨?_, fun h => ⟨_, le_rfl, h⟩⟩
  rintro ⟨t, ht, h⟩
  apply imageClosure_mono _ h
  rintro v ⟨m, hm, c, hc⟩
  exact ⟨m, hm.trans ht, c, hc⟩

/-- The permutation word in increasing row order, with its sign in the determinant case. -/
noncomputable def rowPolynomial (F : Type*) [CommRing F] (n : ℕ) (signed : Bool) :
    WordPoly F (Fin n × Fin n) :=
  ∑ π : Equiv.Perm (Fin n), MonoidAlgebra.single (word fun i => (i, π i))
    (if signed then (((Equiv.Perm.sign π : ℤˣ) : ℤ) : F) else 1)

/-- Substitution of arbitrary, possibly noncommuting, elements for the letters. -/
noncomputable def substitute {K σ A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (v : σ → A) : WordPoly K σ →ₐ[K] A :=
  MonoidAlgebra.lift K A (FreeMonoid σ) (FreeMonoid.lift v)

/-- After substitution the matrix entries in each term are still multiplied in row order. -/
theorem substitute_rowPolynomial {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
    (n : ℕ) (signed : Bool) (v : Fin n × Fin n → A) :
    substitute v (rowPolynomial F n signed) =
      ∑ π : Equiv.Perm (Fin n), (if signed then (((Equiv.Perm.sign π : ℤˣ) : ℤ) : F) else 1)
        • (List.ofFn fun i => v (i, π i)).prod := by
  simp only [rowPolynomial, map_sum, substitute, MonoidAlgebra.lift_single, word,
    FreeMonoid.lift_ofList, List.map_ofFn, Function.comp_def]

end Ordered

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ModelHomogenize
section


/-! # Homogenization of shared arithmetic circuits

For every original gate the new program retains its components of degrees zero through
`d`. The multiplication step uses one convolution for each of those degrees.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP MvPolynomial

variable {R σ : Type*} [CommRing R] {n m : ℕ}

namespace Homogenize

private theorem operand (p : Program R σ n) (q : Program R σ m) (d : ℕ)
    (h : ∀ j i, i ≤ d → HasWire q (homogeneousComponent i (p.run C X j)))
    (a : Ref R σ n) (i : ℕ) (hi : i ≤ d) :
    HasWire q (homogeneousComponent i (a.read C X (p.run C X))) := by
  cases a with
  | gate j => exact h j i hi
  | var x =>
    change HasWire q (homogeneousComponent i (X x))
    rw [homogeneousComponent_of_mem (isHomogeneous_X R x)]
    split
    · exact hasWire_var q x
    · simpa using hasWire_const q 0
  | const a =>
    change HasWire q (homogeneousComponent i (C a))
    rw [homogeneousComponent_of_mem (isHomogeneous_C σ a)]
    split
    · exact hasWire_const q a
    · simpa using hasWire_const q 0

/-- Append a gate component by reading already available components of the two operands. -/
theorem append_component (p : Program R σ n) (op : BinOp) (k : ℕ)
    {a b : MvPolynomial σ R}
    (ha : ∀ i ≤ k, HasWire p (homogeneousComponent i a))
    (hb : ∀ i ≤ k, HasWire p (homogeneousComponent i b)) :
    ∃ l ≤ n + 2*(k+1), ∃ q : Program R σ l,
      Preserves p q ∧ HasWire q (homogeneousComponent k (op.apply a b)) := by
  cases op with
  | mul => exact append_product_component p k ha hb
  | add =>
    obtain ⟨q, hq, h⟩ := append_binary p .add (ha k le_rfl) (hb k le_rfl)
    exact ⟨n+1, by omega, q, hq, by simpa [BinOp.apply] using h⟩
  | sub =>
    obtain ⟨q, hq, h⟩ := append_binary p .sub (ha k le_rfl) (hb k le_rfl)
    exact ⟨n+1, by omega, q, hq, by simpa [BinOp.apply] using h⟩

/-- Each gate of a shared program has all its components through degree `d` available in
a single program of size at most `2*(d+1)^2` times the original size. -/
theorem program_components (p : Program R σ n) (d : ℕ) :
    ∃ m ≤ 2 * (d+1)^2 * n, ∃ q : Program R σ m,
      ∀ j i, i ≤ d → HasWire q (homogeneousComponent i (p.run C X j)) := by
  induction p with
  | nil => exact ⟨0, by simp, .nil, fun j => j.elim0⟩
  | @snoc n p op a b ih =>
    obtain ⟨m, hm, q, h⟩ := ih
    let x := a.read C X (p.run C X)
    let y := b.read C X (p.run C X)
    obtain ⟨m', hm', q', hqq', hnew⟩ :=
      extend_fin q (d+1) (2*(d+1)) (fun i => homogeneousComponent i (op.apply x y)) (by
        intro l r hqr i hi
        obtain ⟨l', hl', r', hrr', hr'⟩ := append_component r op i (a := x) (b := y)
          (fun j hj => hqr _ (operand p q d h a j (by omega)))
          (fun j hj => hqr _ (operand p q d h b j (by omega)))
        exact ⟨l', by omega, r', hrr', hr'⟩)
    refine ⟨m', ?_, q', ?_⟩
    · calc
        m' ≤ m + (d+1) * (2*(d+1)) := hm'
        _ ≤ 2*(d+1)^2*n + (d+1)*(2*(d+1)) := Nat.add_le_add_right hm _
        _ = 2*(d+1)^2*(n+1) := by ring
    · intro j
      refine Fin.lastCases ?_ (fun t => ?_) j
      · intro i hi
        simpa only [Program.run, Fin.lastCases_last, x, y] using hnew i (by omega)
      · intro i hi
        simpa only [Program.run, Fin.lastCases_castSucc] using hqq' _ (h t i hi)

/-- Components of the designated output are available at the same bound as those of
the internal wires, including outputs directly selecting a scalar or variable. -/
theorem circuit_component (c : Circuit R σ n) (d : ℕ) :
    ∃ m ≤ 2 * (d+1)^2 * n, ∃ b : Circuit R σ m,
      b.polynomial = homogeneousComponent d c.polynomial := by
  obtain ⟨m, hm, q, h⟩ := program_components c.program d
  obtain ⟨r, hr⟩ := operand c.program q d h c.output d le_rfl
  exact ⟨m, hm, ⟨q, r⟩, hr⟩

end Homogenize

/-- Taking one homogeneous component of a formal polynomial costs at most a quadratic
factor in its degree. Gate sharing and arbitrary scalar inputs are preserved. -/
theorem circuitSize_homogeneousComponent_le (d : ℕ) (p : MvPolynomial σ R) :
    circuitSize (homogeneousComponent d p) ≤ 2 * (d+1)^2 * circuitSize p := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  obtain ⟨m, hm, b, hb⟩ := Homogenize.circuit_component c d
  exact circuitSize_le_iff.mpr ⟨m, hm, b, hb.trans (congrArg _ hc)⟩

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ModelSpecialization
section


/-!
# Specialization at the border

Lemma 2.1 and equation (12.1), in the commutative model. The exact homogeneous
component of each approximant is computed before substitution. The desired target
degree is then read directly from the resulting circuit output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial VPVNP

variable {K F σ τ : Type*} [Field K] [Field F] [Finite σ] {d e s m : ℕ}

private theorem attained_of_circuitSize {k : ℕ} (e : ℕ) {p : MvPolynomial τ K}
    (h : circuitSize p ≤ k) : coeffVector e p ∈ circuitImage K τ e k := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  exact ⟨_, h, c, congrArg (coeffVector e) hc⟩

/-- Substituting the outputs of a single shared input program into the exact degree-`d`
component costs that program's size once, even at a point of the image closure. -/
theorem geometricApprox_aeval_shared (P : Program K τ m) (a : σ → Ref K τ m) (e : ℕ)
    {p : MvPolynomial σ K} (h : geometricApprox d s p) :
    geometricApprox e (m + 2 * (d + 1)^2 * s)
      (aeval (fun i => (⟨P, a i⟩ : Circuit K τ m).polynomial) (homogeneousComponent d p)) := by
  refine geometricApprox_componentMap h
    (aeval (fun i => (⟨P, a i⟩ : Circuit K τ m).polynomial)).toLinearMap ?_
  intro n hn c
  apply attained_of_circuitSize
  exact (circuitSize_aeval_shared P a _).trans (Nat.add_le_add_left
    ((circuitSize_homogeneousComponent_le d c.polynomial).trans (Nat.mul_le_mul_left _
      ((circuitSize_le_of_circuit c).trans hn))) m)

/-- A projection by variables and scalars adds no input-computation gates. It is applied
after extracting the degree-`d` component of the approximant. -/
theorem geometricApprox_projection (φ : Projection K σ τ) (e : ℕ) {p : MvPolynomial σ K}
    (h : geometricApprox d s p) :
    geometricApprox e (2 * (d + 1)^2 * s) (φ.hom (homogeneousComponent d p)) := by
  refine geometricApprox_componentMap h
    (aeval (fun i => (φ i).elim (X : τ → MvPolynomial τ K) C)).toLinearMap ?_
  intro n hn c
  apply attained_of_circuitSize
  exact (circuitSize_projection_le φ _).trans ((circuitSize_homogeneousComponent_le d c.polynomial).trans
    (Nat.mul_le_mul_left _ ((circuitSize_le_of_circuit c).trans hn)))

/-- Lemma 2.1 over the algebraic closure of the original scalar field. The shared
program for the substituted inputs can compute any polynomials, including affine forms. -/
theorem borderSize_aeval_shared_le (P : Program F τ m) (a : σ → Ref F τ m)
    {p : MvPolynomial σ F} (hp : p.IsHomogeneous d) (e : ℕ) :
    borderSize e (aeval (fun i => (⟨P, a i⟩ : Circuit F τ m).polynomial) p) ≤
      m + 2 * (d + 1)^2 * borderSize d p := by
  let hF := algebraMap F (AlgebraicClosure F)
  let P' := P.subst (S := AlgebraicClosure F) Sum.inl hF
  let a' := fun i => (a i).subst (S := AlgebraicClosure F) Sum.inl hF
  have base i : (⟨P', a' i⟩ : Circuit (AlgebraicClosure F) τ m).polynomial =
      map hF (⟨P, a i⟩ : Circuit F τ m).polynomial :=
    (⟨P, a i⟩ : Circuit F τ m).map_polynomial hF
  apply borderSize_le_iff.mpr
  change geometricApprox e _ (map hF (eval₂ C _ p))
  rw [map_eval₂]
  have h := geometricApprox_aeval_shared P' a' e (borderSize_spec d p)
  rw [homogeneousComponent_eq_self (hp.map hF)] at h
  change geometricApprox e _ (aeval (fun i => map hF (⟨P, a i⟩ : Circuit F τ m).polynomial) (map hF p))
  simpa only [base] using h

/-- Equation (12.1), with the explicit absolute constant 2. Source and target degrees may
differ since some variables may be set to scalars. -/
theorem borderSize_projection_le (φ : Projection F σ τ) {p : MvPolynomial σ F}
    (hp : p.IsHomogeneous d) (e : ℕ) :
    borderSize e (φ.hom p) ≤ 2 * (d + 1)^2 * borderSize d p := by
  let a : σ → Ref F τ 0 := fun i => (φ i).elim .var .const
  have inputs i : (⟨.nil, a i⟩ : Circuit F τ 0).polynomial =
      (φ i).elim X C := by
    cases h : φ i <;> simp [a, h, Circuit.polynomial, Circuit.eval, Ref.read]
  have bound := borderSize_aeval_shared_le .nil a hp e
  change borderSize e (aeval (fun i => (φ i).elim X C) p) ≤ _
  simpa only [inputs, Nat.zero_add] using bound

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0130x0
section


-- SOURCE OAI.Computability.BorderVNP.CrossingThreeJunction
section
/-!
# Local tables for the split crossing tensor

Each terminal cable copies its external word. The opposite junction reads the opposite
terminals and every bridge. The two split junctions read only their respective terminals
and bridges, and both read the same rank word. Unused rank words contribute zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped BigOperators Classical
open VPVNP

/-- A fixed labeling of the possible words on one cable. -/
noncomputable def cableLabels (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Extend a rank factor to all words of the minimal integral bit width, assigning zero to
unused words. -/
noncomputable def rankEntry {K : Type*} [Zero K] {r : ℕ} (f : Fin r → K)
    (w : Fin (Nat.clog 2 r) → Bool) : K :=
  if h : (cableLabels _ w).val < r then f ⟨(cableLabels _ w).val, h⟩ else 0

/-- Summing the product of two padded rank factors preserves the original rank contraction. -/
theorem sum_rankEntry_mul {K : Type*} [CommSemiring K] {r : ℕ} (f g : Fin r → K) :
    ∑ w, rankEntry f w * rankEntry g w = ∑ i, f i * g i := by
  classical
  let e := (Fin.castLEEmb (Nat.le_pow_clog (by decide : 1 < 2) r)).trans
    (cableLabels _).symm.toEmbedding
  let t (w : Fin (Nat.clog 2 r) → Bool) := rankEntry f w * rankEntry g w
  change ∑ w, t w = _
  calc
    _ = ∑ w ∈ Finset.univ.map e, t w := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hw
      have h : ¬ (cableLabels _ w).val < r := by
        intro hin
        apply hw
        apply Finset.mem_map.mpr
        refine ⟨⟨(cableLabels _ w).val, hin⟩, Finset.mem_univ _, ?_⟩
        apply (cableLabels _).injective
        simp [e]
      simp [t, rankEntry, h]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      simp [t, rankEntry, e, i.isLt]

/-- The index assigned to each terminal or bridge on a side of the crossing. -/
def sideLabels {D p q : ℕ} (x : Fin D → Fin q) (bridge : Fin p → Fin q) :
    (Fin D ⊕ Fin p) → Fin q := Sum.elim x bridge

variable {D p m r : ℕ} (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1)

local notation "N" => junctionNetwork m r negative I moveLeft z hz
local notation "Word" => Fin m → Bool
local notation "RankWord" => Fin (Nat.clog 2 r) → Bool

abbrev Visible (side : Bool) :=
  ∀ e : {e : (N).Edge // (N).src e = .inr (.inr side) ∨ (N).dst e = .inr (.inr side)},
    Fin ((N).width e.val) → Bool

def cutWord {side : Bool}
    (a : Visible (m := m) (r := r) negative I moveLeft z hz side) :
    (i : Fin D ⊕ Fin p) → decide (i ∈ I) = side → Word
  | .inl j, hj => a ⟨.inl (j, negative j), Or.inr (by simp [junctionNetwork, hj])⟩
  | .inr j, hj => a ⟨.inr (.inl j), Or.inr (by simp [junctionNetwork, hj])⟩

/-- All local tensors in the three-junction representation. A terminal equality table
forces a unique copy on its cable, and the cut uses zero-padded left and right factors. -/
noncomputable def junctionTables {K : Type*} [Field K]
    (F : CutFactors I (Fin r) (Fin (2 ^ m)) K)
    (opposite : ((Fin D ⊕ Fin p) → Fin (2 ^ m)) → K) : (N).Tables K
  | .inl port, a, x => if a ⟨.inl port, Or.inl rfl⟩ = x ⟨port, rfl⟩ then 1 else 0
  | .inr (.inl ()), a, _ => opposite (sideLabels
      (fun i => cableLabels _ (a ⟨.inl (i, !negative i), Or.inr (by cases h : negative i <;> simp [junctionNetwork, h])⟩))
      (fun j => cableLabels _ (a ⟨.inr (.inl j), Or.inl rfl⟩)))
  | .inr (.inr true), a, _ => rankEntry (fun k => F.left (fun i => cableLabels _
      (cutWord negative I moveLeft z hz a i.val (decide_eq_true i.property))) k)
      (a ⟨.inr (.inr ()), Or.inl rfl⟩)
  | .inr (.inr false), a, _ => rankEntry (fun k => F.right k (fun i => cableLabels _
      (cutWord negative I moveLeft z hz a i.val (decide_eq_false (Finset.mem_compl.mp i.property)))))
      (a ⟨.inr (.inr ()), Or.inr rfl⟩)

private def assembleAssignment (x : (Fin D × Bool) → Word) (j : Fin p → Word) (k : RankWord) :
    (N).Assignment
  | .inl t => x t
  | .inr (.inl b) => j b
  | .inr (.inr ()) => k

private def junctionAssignmentEquiv :
    (((Fin D × Bool) → Word) × (Fin p → Word) × RankWord) ≃ (N).Assignment where
  toFun a := assembleAssignment negative I moveLeft z hz a.1 a.2.1 a.2.2
  invFun a := (fun i => a (.inl i), fun b => a (.inr (.inl b)), a (.inr (.inr ())))
  left_inv _ := rfl
  right_inv a := by funext e; rcases e with t | ⟨b | ⟨⟩⟩ <;> rfl

private theorem cutWord_assemble {side : Bool} (x : (Fin D × Bool) → Word) (j : Fin p → Word)
    (k : RankWord) (i : Fin D ⊕ Fin p) (hi : decide (i ∈ I) = side) :
    cutWord negative I moveLeft z hz
      (fun e => assembleAssignment negative I moveLeft z hz x j k e.val) i hi =
      Sum.elim (fun t => x (t, negative t)) j i := by
  cases i <;> rfl

/-- Decode the selected terminals and a bridge assignment into the party labels of a side. -/
noncomputable def junctionLabels (m : ℕ) (negative : Fin D → Bool) (x : Ports (fun _ : Fin D × Bool => m))
    (j : Fin p → Fin (2 ^ m)) : (Fin D ⊕ Fin p) → Fin (2 ^ m) :=
  sideLabels (fun i => cableLabels m (x (i, negative i))) j

set_option backward.isDefEq.respectTransparency false in
private theorem assignment_product {K : Type*} [Field K]
    (F : CutFactors I (Fin r) (Fin (2 ^ m)) K)
    (opposite : ((Fin D ⊕ Fin p) → Fin (2 ^ m)) → K)
    (x x' : (Fin D × Bool) → Word) (j : Fin p → Word) (k : RankWord) :
    ∏ v : (N).Site, (N).read (junctionTables negative I moveLeft z hz F opposite)
      (assembleAssignment negative I moveLeft z hz x' j k) x v =
      (if x' = x then 1 else 0) * (opposite (junctionLabels m (fun i => !negative i) x' (fun b => cableLabels m (j b))) *
        (rankEntry (fun a => F.left (fun i => junctionLabels m negative x' (fun b => cableLabels m (j b)) i.val) a) k *
         rankEntry (fun a => F.right a (fun i => junctionLabels m negative x' (fun b => cableLabels m (j b)) i.val)) k)) := by
  classical
  change (∏ v : (Fin D × Bool) ⊕ (Unit ⊕ Bool), (N).read _ _ x v) = _
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_bool]
  have hcut (i : Fin D ⊕ Fin p) : cableLabels m (Sum.elim (fun t => x' (t, negative t)) j i) =
      junctionLabels m negative x' (fun b => cableLabels m (j b)) i := by cases i <;> rfl
  simp only [Network.read, junctionTables, Fintype.prod_unique]
  simp_rw [cutWord_assemble, hcut]
  have hterm : (∏ t : Fin D × Bool, (if x' t = x t then (1 : K) else 0)) =
      (if x' = x then 1 else 0) := by
    rw [Fintype.prod_boole]
    congr 1
    exact propext funext_iff.symm
  rw [← hterm]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  by_cases ht : x' t = x t <;> simp [assembleAssignment, ht]

set_option backward.isDefEq.respectTransparency false in
/-- Contracting the three junctions first sums over the shared rank label and then
sums over all bridges. Each valid terminal assignment contributes exactly once. -/
theorem junctionNetwork_value {K : Type*} [Field K]
    (F : CutFactors I (Fin r) (Fin (2 ^ m)) K)
    (opposite : ((Fin D ⊕ Fin p) → Fin (2 ^ m)) → K) (x : Ports (fun _ : Fin D × Bool => m)) :
    (N).value (junctionTables negative I moveLeft z hz F opposite) x =
      ∑ j, opposite (junctionLabels m (fun i => !negative i) x j) *
        F.matrix (fun i => junctionLabels m negative x j i.val)
          (fun i => junctionLabels m negative x j i.val) := by
  classical
  unfold Network.value
  rw [← (junctionAssignmentEquiv (m := m) (r := r) negative I moveLeft z hz).sum_comp]
  change (∑ a : (((Fin D × Bool) → Word) × (Fin p → Word) × RankWord), ∏ v : (N).Site, (N).read _ (assembleAssignment negative I moveLeft z hz a.1 a.2.1 a.2.2) x v) = _
  simp only [Fintype.sum_prod_type, assignment_product,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [← Finset.mul_sum, sum_rankEntry_mul]
  let e := Equiv.piCongrRight (fun _ : Fin p => cableLabels m)
  exact e.sum_comp (fun j => opposite (junctionLabels m (fun i => !negative i) x j) *
    F.matrix (fun i => junctionLabels m negative x j i.val) (fun i => junctionLabels m negative x j i.val))

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingSplit
section
/-!
# Balanced cut factorizations at the border

For each balanced subset of the parties, §4.3 uses two local tables coupled by one
rank index. Equation (4.3) puts the target in the Zariski closure of the *sums* of
these contractions. Selecting the set-multilinear coefficients is a polynomial map
on the degree component, so the balanced expansion of actual circuits passes to this
closure even when the tables themselves have no limits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial VPVNP

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Field K]

/-- The attainable coefficient arrays obtained by summing one contraction on each balanced
party cut. The rank wire is padded to the same `r` labels on every cut. -/
def balancedCutSums (I J K : Type*) [Fintype I] [DecidableEq I] [Field K]
    (r : ℕ) : Set ((I → J) → K) :=
  {A | ∃ F : (S : Finset I) → CutFactors S (Fin r) J K,
    ∀ a : I → J, A a = ∑ S : Finset I with
      Fintype.card I ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * Fintype.card I,
        (F S).matrix (fun i ↦ a i.val) (fun i ↦ a i.val)}

/-- Padded rank wires retain the specified rank bound on every flattening. -/
theorem mem_balancedCutSums_rank {r : ℕ} {A : (I → J) → K}
    (h : A ∈ balancedCutSums I J K r) :
    ∃ M : (S : Finset I) → Matrix (S → J) (↥(Sᶜ : Finset I) → J) K,
      (∀ a : I → J, A a = ∑ S : Finset I with
        Fintype.card I ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * Fintype.card I,
          M S (fun i ↦ a i.val) (fun i ↦ a i.val)) ∧ ∀ S, (M S).rank ≤ r := by
  obtain ⟨F, hF⟩ := h
  exact ⟨fun S => (F S).matrix, hF, fun S => by simpa using (F S).rank_le⟩

private noncomputable def pad {B : Type*} [Fintype B] (r : ℕ)
    {S : Finset I} (F : CutFactors S B J K) : CutFactors S (Fin r) J K :=
  ⟨.of fun x z => if hz : z.val < Fintype.card B then
      F.left x ((Fintype.equivFin B).symm ⟨z, hz⟩) else 0,
   .of fun z y => if hz : z.val < Fintype.card B then
      F.right ((Fintype.equivFin B).symm ⟨z, hz⟩) y else 0⟩

omit [Fintype J] in
private theorem pad_matrix {B : Type*} [Fintype B] {r : ℕ} (h : Fintype.card B ≤ r)
    {S : Finset I} (F : CutFactors S B J K) : (pad r F).matrix = F.matrix := by
  classical
  ext x y
  let e : B ↪ Fin r := (Fintype.equivFin B).toEmbedding.trans (Fin.castLEEmb h)
  let f (i : Fin r) := (pad r F).left x i * (pad r F).right i y
  change ∑ i, f i = ∑ b, F.left x b * F.right b y
  calc
    ∑ i, f i = ∑ i ∈ Finset.univ.map e, f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hout : ¬ i.val < Fintype.card B := by
        intro hin
        apply hi
        apply Finset.mem_map.mpr
        refine ⟨(Fintype.equivFin B).symm ⟨i, hin⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        simp [e]
      simp [f, pad, hout]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro b _
      simp [f, e, pad, (Fintype.equivFin B b).isLt]

/-- Exact circuits contribute arrays of the factored form in (4.3). The number of graded
states gives the explicit common bound on all rank wires. -/
theorem circuit_mem_balancedCutSums {s r : ℕ} (c : Circuit K (I × J) s)
    (hI : 3 ≤ Fintype.card I)
    (hr : Fintype.card I * (Fintype.card I * Fintype.card J + s + 1) ≤ r) :
    (fun a : I → J => c.polynomial.coeff (partyExponent Finset.univ a)) ∈
      balancedCutSums I J K r := by
  classical
  obtain ⟨F, hF, hzero⟩ := c.exists_balanced_cutFactors hI
  have h := (Circuit.card_balancedStates_le I J s).trans hr
  refine ⟨fun S => pad r (F S), fun a => ?_⟩
  simp_rw [pad_matrix h]
  rw [hF]
  symm
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro S hS hnot
  rw [hzero S (fun hbal => hnot (Finset.mem_filter.mpr ⟨hS, hbal⟩))]
  rfl

/-- Selecting the set-multilinear coefficients in a degree-component approximation gives
the closure of balanced, rank-bounded contractions, over the very same ambient field. -/
theorem geometricApprox_balancedCutSums {s r : ℕ} {p : MvPolynomial (I × J) K}
    (hI : 3 ≤ Fintype.card I)
    (h : geometricApprox (Fintype.card I) s p)
    (hr : Fintype.card I * (Fintype.card I * Fintype.card J + s + 1) ≤ r) :
    (fun a : I → J => p.coeff (partyExponent Finset.univ a)) ∈
      imageClosure (balancedCutSums I J K r) := by
  classical
  let idx (a : I → J) : DegreeMonomial (I × J) (Fintype.card I) :=
    ⟨partyExponent Finset.univ a, by simp⟩
  have hmap := imageClosure_polynomial h (fun a => X (idx a))
  simp only [eval_X] at hmap
  apply imageClosure_mono _ hmap
  rintro A ⟨v, ⟨m, hm, c, rfl⟩, rfl⟩
  apply circuit_mem_balancedCutSums c hI
  exact le_trans (Nat.mul_le_mul_left _ (by omega)) hr

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingSplitProjection
section
/-!
# Equation (4.3) for the signed source polynomial

The degree-`n` coefficient vector is approximated over the specified ambient field.
The substitution is applied to the exact degree-`n` component. The selected degree-`ℓ`
coefficients then have a balanced factorization in closure with a common rank bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial VPVNP

variable {K I J : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J] {n s : ℕ}

/-- The balanced split of a projected side of the signed polynomial, with explicit
gate and rank overhead. The target is the closure of the sums, prior to any choice
of approximating tables at a boundary point. -/
theorem Pstar_projection_balancedCutSums (A : (I → J) → K)
    (φ : Projection K (Fin n × Bool) (I × J))
    (hφ : φ.hom (map (Int.castRingHom K) (Pstar n)) = sidePolynomial A)
    (hI : 3 ≤ Fintype.card I)
    (approx : geometricApprox n s (map (Int.castRingHom K) (Pstar n))) :
    A ∈ imageClosure (balancedCutSums I J K (splitWidth n (Fintype.card I) (Fintype.card J) s)) := by
  have hh := geometricApprox_projection φ (Fintype.card I) approx
  rw [homogeneousComponent_eq_self ((Pstar_isHomogeneous n).map (Int.castRingHom K)), hφ] at hh
  simpa only [coeff_sidePolynomial] using geometricApprox_balancedCutSums hI hh
    (r := splitWidth n (Fintype.card I) (Fintype.card J) s) le_rfl

/-- Pinning the program and taking its one-hot choices gives the complete splitting
step of §4.3 for a verified signed side program, including rejection of malformed rows. -/
theorem oneHot_balancedCutSums {P : Type*} [Fintype P]
    (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool) (A : (I → J) → ℤ)
    (correct : ∀ a, signedCount (oneHotWord layout pins a) = A a)
    (reject : ∀ x : Fin n → Bool, (∀ u, x (layout.symm (.inl u)) = pins u) →
      (¬ ∀ i, ∃! j, x (layout.symm (.inr (i,j))) = true) → signedCount x = 0)
    (hI : 3 ≤ Fintype.card I)
    (approx : geometricApprox n s (map (Int.castRingHom K) (Pstar n))) :
    (fun a => (A a : K)) ∈
      imageClosure (balancedCutSums I J K (splitWidth n (Fintype.card I) (Fintype.card J) s)) :=
  Pstar_projection_balancedCutSums _ _ (oneHotProjection_Pstar K layout pins A correct reject) hI approx

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingNetworkSplit
section
/-!
# Closure of the three-junction layouts

The parameters of each first-side split vary independently in (4.3). Contracting
against the fixed opposite sides and summing is polynomial in all those parameters.
Each actual split gives genuine local tables on the same fixed layouts, so this
polynomial map puts the full tensor in the closure of sums of these networks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial VPVNP
open scoped BigOperators

/-- The two-side contraction at the external ports. The same bridge label is read on
both sides, while opposite terminals enter the two side tables. -/
noncomputable def sidesContraction {D p m : ℕ} {K : Type*} [CommSemiring K]
    (A opposite : (Fin D → Bool) → ((Fin D ⊕ Fin p) → Fin (2 ^ m)) → K)
    (x : Ports (fun _ : Fin D × Bool => m)) : K :=
  ∑ o, ∑ j, opposite o (junctionLabels m (fun i => !o i) x j) * A o (junctionLabels m o x j)

variable {D p m r : ℕ} {K : Type*} [Field K]

/-- Replacing each approximated side by an actual balanced split gives tables on
these same finite network layouts. Only the tensor entries vary inside the closure. -/
theorem split_contraction_mem_closure
    (A opposite : (Fin D → Bool) → ((Fin D ⊕ Fin p) → Fin (2 ^ m)) → K)
    (hA : ∀ o, A o ∈ imageClosure (balancedCutSums (Fin D ⊕ Fin p) (Fin (2 ^ m)) K r))
    (g : BalancedPlacements D p) :
    sidesContraction A opposite ∈ imageClosure
      (Set.range fun tab : ∀ t, (g.net m r t).Tables K => fun x => ∑ t, (g.net m r t).value (tab t) x) := by
  classical
  let S := balancedCutSums (Fin D ⊕ Fin p) (Fin (2 ^ m)) K r
  have hRange : Set.range (fun u : S => u.val) = S := Set.Subset.antisymm
    (fun _ ⟨u, hu⟩ => hu ▸ u.property) (fun u hu => ⟨⟨u, hu⟩, rfl⟩)
  let Q (x : Ports (fun _ : Fin D × Bool => m)) :
      MvPolynomial ((_ : Fin D → Bool) × ((Fin D ⊕ Fin p) → Fin (2 ^ m))) K :=
    ∑ o, ∑ j, C (opposite o (junctionLabels m (fun i => !o i) x j)) * X ⟨o, junctionLabels m o x j⟩
  have h := imageClosure_joint_contraction (fun (_ : Fin D → Bool) (u : S) => u.val) A
    (fun o => hRange.symm ▸ hA o) Q
  simp only [Q, map_sum, map_mul, eval_C, eval_X, Sigma.uncurry] at h
  apply imageClosure_mono _ h
  rintro y ⟨u, rfl⟩
  have hu (o : Fin D → Bool) := (u o).property
  choose F hF using hu
  refine ⟨fun t : LayoutIndex D p => junctionTables t.1 t.2.val (g.moved t) (g.point t) (g.in_ball t)
    (F t.1 t.2.val) (opposite t.1), ?_⟩
  funext x
  simp only [BalancedPlacements.net, Fintype.sum_prod_type, junctionNetwork_value]
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, hF o (junctionLabels m o x j)]
  congr 1
  simp only [Fintype.card_sum, Fintype.card_fin]
  exact (Finset.sum_coe_sort (balancedCuts D p) (fun I => (F o I).matrix
    (fun i => junctionLabels m o x j i.val) (fun i => junctionLabels m o x j i.val)))

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeneratorGeneric
section
/-!
# Generic truth of Boolean combinations under polynomial maps

For an infinite scalar field, a truth set contains a dense Zariski open set precisely when
it contains the nonvanishing locus of a nonzero polynomial. If the image of a polynomial
map escapes every proper closed set in a finite collection, all their membership tests have
the same generic values before and after substitution. This is the finite-union step of
Corollary 15.6 and places no bound on the number of tests.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Generator

open MvPolynomial Set

/-- Zariski topology on the actual affine points, induced from the prime spectrum. -/
noncomputable abbrev affineTopology (ι K : Type*) [Field K] : TopologicalSpace (ι → K) :=
  TopologicalSpace.induced (pointToPoint (k := K) (K := K)) inferInstance

variable {ι κ K : Type*} [Field K]

/-- Use the affine Zariski topology for the point-set statements in this module. -/
noncomputable local instance pointTopologyGeneric : TopologicalSpace (ι → K) := affineTopology ι K

/-- The coefficient-identity closure used for border circuits is affine topological closure. -/
theorem affine_closure (S : Set (ι → K)) : closure S = imageClosure S := by
  ext x
  rw [closure_induced (f := pointToPoint (k := K) (K := K)), ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    vanishingIdeal_pointToPoint]
  change (∀ q ∈ vanishingIdeal K S, q ∈ vanishingIdeal K {x}) ↔ _
  simp only [mem_vanishingIdeal_iff, forall_mem_singleton]
  rfl

/-- A property holding throughout a dense open subset of affine space. -/
def Generic (S : Set (ι → K)) : Prop := ∃ U : Set (ι → K), IsOpen U ∧ Dense U ∧ U ⊆ S

/-- The basic open set where `p` is nonzero. -/
def principalOpen (p : MvPolynomial ι K) : Set (ι → K) := {x | eval x p ≠ 0}

private theorem principalOpen_isOpen (p : MvPolynomial ι K) : IsOpen (principalOpen p) := by
  apply isClosed_compl_iff.mp
  rw [← closure_subset_iff_isClosed, affine_closure]
  intro x hx
  exact fun hn => hn (hx p (fun _ hy => not_ne_iff.mp hy))

/-- The nonvanishing locus of any nonzero polynomial is Zariski dense. -/
theorem principalOpen_dense [Infinite K] {p : MvPolynomial ι K} (hp : p ≠ 0) :
    Dense (principalOpen p) := by
  rw [dense_iff_closure_eq, affine_closure, eq_univ_iff_forall]
  intro x q hq
  have hprod : q * p = 0 := MvPolynomial.funext fun y => by
    by_cases h : eval y p = 0
    · simp [h]
    · simp [hq y h]
  simp [(mul_eq_zero.mp hprod).resolve_right hp]

/-- Every nonempty affine open contains a nonempty principal open. -/
theorem principalOpen_inside {U : Set (ι → K)} (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ p : MvPolynomial ι K, p ≠ 0 ∧ principalOpen p ⊆ U := by
  obtain ⟨x, hx⟩ := hne
  have hcx : x ∉ imageClosure Uᶜ := by
    rwa [← affine_closure, hu.isClosed_compl.closure_eq, notMem_compl_iff]
  change ¬ ∀ p : MvPolynomial ι K, (∀ y ∈ Uᶜ, eval y p = 0) → eval x p = 0 at hcx
  push Not at hcx
  obtain ⟨p, hpu, hpx⟩ := hcx
  refine ⟨p, fun e => hpx (e ▸ map_zero _), fun y hy => ?_⟩
  by_contra hyn
  exact hy (hpu y hyn)

/-- Over an infinite field, a generic property holds on a nonempty principal open, and conversely. -/
theorem generic_iff [Infinite K] (S : Set (ι → K)) :
    Generic S ↔ ∃ p : MvPolynomial ι K, p ≠ 0 ∧ principalOpen p ⊆ S := by
  constructor
  · rintro ⟨U, hu, hd, hus⟩
    obtain ⟨p, hp, hpu⟩ := principalOpen_inside hu hd.nonempty
    exact ⟨p, hp, hpu.trans hus⟩
  · rintro ⟨p, hp, hsub⟩
    exact ⟨_, principalOpen_isOpen p, principalOpen_dense hp, hsub⟩

private theorem generic_congr_on [Infinite K] {S T U : Set (ι → K)}
    (hu : Generic U) (h : ∀ x ∈ U, (x ∈ S ↔ x ∈ T)) : Generic S ↔ Generic T := by
  obtain ⟨p, hp, hpu⟩ := (generic_iff U).mp hu
  have forward (A B : Set (ι → K)) (e : ∀ x ∈ U, x ∈ A → x ∈ B) :
      Generic A → Generic B := by
    intro ha
    obtain ⟨q, hq, hqa⟩ := (generic_iff A).mp ha
    refine (generic_iff B).mpr ⟨p * q, mul_ne_zero hp hq, fun x hx => ?_⟩
    change eval x (p * q) ≠ 0 at hx
    rw [map_mul, mul_ne_zero_iff] at hx
    exact e x (hpu hx.1) (hqa hx.2)
  exact ⟨forward S T fun x hx => (h x hx).mp, forward T S fun x hx => (h x hx).mpr⟩

/-- A proper algebraic set missed by one image point has a polynomial equation whose
pullback along the map is a nonzero polynomial. -/
theorem exists_pulled_equation {Z : Set (ι → K)} (hz : IsClosed Z)
    (G : ι → MvPolynomial κ K) (hes : ¬ range (fun t i => eval t (G i)) ⊆ Z) :
    ∃ p : MvPolynomial ι K, (∀ x ∈ Z, eval x p = 0) ∧ eval₂ C G p ≠ 0 := by
  rw [Set.not_subset] at hes
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hes
  rw [← hz.closure_eq, affine_closure] at ht
  change ¬ ∀ p : MvPolynomial ι K, (∀ x ∈ Z, eval x p = 0) → eval _ p = 0 at ht
  push Not at ht
  obtain ⟨p, hp, hpt⟩ := ht
  refine ⟨p, hp, fun e => hpt ?_⟩
  have pull : eval t (eval₂ C G p) = eval (fun i => eval t (G i)) p := by
    rw [eval_eval₂]
    have : (eval t).comp C = RingHom.id K := by ext; simp
    rw [this, eval₂_id]
  rw [← pull, e, map_zero]

private theorem generic_constant {α : Type*} (c : Prop) : Generic {_x : α → K | c} ↔ c := by
  constructor
  · rintro ⟨U, _, hd, hU⟩
    obtain ⟨x, hx⟩ := hd.nonempty
    exact hU hx
  · intro hc
    exact ⟨univ, isOpen_univ, dense_univ, fun _ _ => hc⟩

/-- Every finite Boolean combination of closed-set tests preserves its generic truth value
under a polynomial map escaping each proper test set. The Boolean truth table is arbitrary. -/
theorem generic_boolean_pullback [Infinite K] {j : Type*} [Fintype j] (Z : j → Set (ι → K))
    (closed : ∀ i, IsClosed (Z i)) (G : ι → MvPolynomial κ K)
    (escapes : ∀ i, Z i ≠ univ → ¬ range (fun t k => eval t (G k)) ⊆ Z i)
    (test : (j → Prop) → Prop) :
    Generic {x | test (fun i => x ∈ Z i)} ↔
      Generic {t | test (fun i => (fun k => eval t (G k)) ∈ Z i)} := by
  classical
  have hchoose (i : j) : ∃ p : MvPolynomial ι K, eval₂ C G p ≠ 0 ∧
      (Z i ≠ univ → ∀ x ∈ Z i, eval x p = 0) := by
    by_cases hi : Z i = univ
    · exact ⟨1, by simp, fun h => (h hi).elim⟩
    obtain ⟨p, hp, hG⟩ := exists_pulled_equation (closed i) G (escapes i hi)
    exact ⟨p, hG, fun _ => hp⟩
  choose p hGp hz using hchoose
  let q := ∏ i, p i
  have hGq : eval₂ C G q ≠ 0 := by
    change eval₂Hom C G (∏ i, p i) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hGp i
  have hq : q ≠ 0 := fun e => hGq (e ▸ map_zero (eval₂Hom C G))
  have value (x : ι → K) (hx : eval x q ≠ 0) :
      (fun i => x ∈ Z i) = (fun i => Z i = univ) := by
    change eval x (∏ i, p i) ≠ 0 at hx
    rw [map_prod, Finset.prod_ne_zero_iff] at hx
    funext i
    apply propext
    exact ⟨fun hi => by_contra fun h => hx i (Finset.mem_univ i) (hz i h x hi), fun h => h ▸ mem_univ x⟩
  let c := test (fun i => Z i = univ)
  trans c
  · rw [← generic_constant (K := K) (α := ι) c]
    apply generic_congr_on (U := principalOpen q)
      ((generic_iff _).mpr ⟨q, hq, subset_rfl⟩)
    intro x hx
    change test (fun i => x ∈ Z i) ↔ c
    rw [value x hx]
  · symm
    rw [← generic_constant (K := K) (α := κ) c]
    apply generic_congr_on (U := principalOpen (eval₂ C G q))
      ((generic_iff _).mpr ⟨_, hGq, subset_rfl⟩)
    intro t ht
    change eval t (eval₂ C G q) ≠ 0 at ht
    rw [eval_eval₂] at ht
    have : (eval t).comp C = RingHom.id K := by ext; simp
    rw [this, eval₂_id] at ht
    change test (fun i => (fun k => eval t (G k)) ∈ Z i) ↔ c
    rw [value _ ht]

end Generator

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0131x0
section


-- SOURCE OAI.Computability.BorderVNP.TransferIntegerGraph
section
/-!
# Uniform projections from an integer weighted CNF

The graph sizes in §12 depend only on the clauses. We construct the Hamiltonian
projection over the integers and the permanent projection over the localization
of the integers at two. Changing the coefficient ring then preserves the same
source sizes and the same choices of variable labels.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP VPVNP.HardnessCNF MvPolynomial

variable {R S σ τ : Type*} [CommSemiring R] [CommSemiring S] {k : ℕ}

/-- Keep the variable labels of a projection and apply a ring homomorphism to its scalars. -/
def castProjection (f : R →+* S) (w : Projection R σ τ) : Projection S σ τ :=
  fun i => (w i).map id f

private theorem map_label (f : R →+* S) (w : Projection R σ τ) (i : σ) :
    map f ((w i).elim X C) = (castProjection f w i).elim X C := by
  cases h : w i <;> simp [castProjection, h]

/-- Changing coefficients commutes with a literal variable-or-scalar substitution. -/
theorem map_projection_hom (f : R →+* S) (w : Projection R σ τ) (p : MvPolynomial σ R) :
    map f (w.hom p) = (castProjection f w).hom (map f p) := by
  have e : (map f).comp w.hom = (castProjection f w).hom.comp (map f) := by
    apply ringHom_ext
    · intro a
      simp [Projection.hom]
    · intro i
      simpa only [RingHom.comp_apply, Projection.hom, eval₂Hom_X', map_X] using map_label f w i
  exact DFunLike.congr_fun e p

/-- The integer identity for a weighted formula specializes at each scalar assignment. -/
theorem map_weightedCNF (f : R →+* S) (φ : CNF k) (w : Projection R (Fin k) τ) :
    map f (weightedCNF φ (fun i => (w i).elim X C)) =
      weightedCNF φ (fun i => (castProjection f w i).elim X C) := by
  classical
  simp only [weightedCNF, map_sum, apply_ite, map_zero, map_prod, map_one, map_label]

/-- The only coefficient inversion used by the permanent graph is that of two. -/
abbrev DyadicIntegers := Localization.Away (2 : ℤ)

private theorem dyadic_projection (φ : CNF k) (w : Projection DyadicIntegers (Fin k) τ) :
    let m := literalCount φ
    let r := 3 * m + k * (m + 2) + φ.length
    ∃ ψ : Projection DyadicIntegers (Fin r × Fin r) τ,
      ψ.hom (permanentPolynomial DyadicIntegers r) = ExactOne.weightedExactOne φ
        (fun i => (w i).elim X C) := by
  let b : DyadicIntegers := -IsLocalization.Away.invSelf (2 : ℤ)
  have hb : -2 * b = 1 := by
    calc
      -2 * b = algebraMap ℤ DyadicIntegers 2 * IsLocalization.Away.invSelf (2 : ℤ) := by
        simp only [map_ofNat, b]
        ring
      _ = 1 := IsLocalization.Away.mul_invSelf _
  have hbc : -2 * C (σ := τ) b = 1 := by
    simpa only [map_neg, map_ofNat, map_mul, map_one] using congrArg (C (σ := τ)) hb
  obtain ⟨ψ, hψ⟩ := PermanentReduction.weightedLabelsProjection (ExactOne.occurrences φ) w b
  exact ⟨ψ, hψ.trans (PermanentReduction.permanent_graph_eq_weighted φ _ _ hbc)⟩

/-- A family of integer-labelled CNFs has polynomial-size projections from the two
generic graph polynomials over their universal coefficient rings. The sizes are at
least two, as required by the Hamiltonian-cycle padding construction. -/
theorem integral_graph_projections {V : ℕ → Type*} {K : ℕ → ℕ}
    (φ : ∀ n, CNF (K n)) (w : ∀ n, Projection ℤ (Fin (K n)) (V n))
    (hk : PolynomiallyBounded K) (hl : PolynomiallyBounded fun n => literalCount (φ n)) :
    ∃ rH rP : ℕ → ℕ, PolynomiallyBounded rH ∧ PolynomiallyBounded rP ∧
      ∀ n, 2 ≤ rH n ∧ 2 ≤ rP n ∧
        (∃ ψ : Projection ℤ (Fin (rH n) × Fin (rH n)) (V n),
          ψ.hom (hamiltonianCyclePolynomial ℤ (rH n)) =
            weightedCNF (φ n) (fun i => (w n i).elim X C)) ∧
        ∃ ψ : Projection DyadicIntegers (Fin (rP n) × Fin (rP n)) (V n),
          ψ.hom (permanentPolynomial DyadicIntegers (rP n)) =
            map (Int.castRingHom DyadicIntegers) (weightedCNF (φ n) (fun i => (w n i).elim X C)) := by
  let ρ (n : ℕ) : CNF (K n) := normalizeClauses (φ n)
  let κ (n : ℕ) : ℕ := ExactOne.width (ρ n) + 1
  let δ (n : ℕ) : CNF (κ n) := ExactOne.pad (ExactOne.augment (ρ n))
  let m (n : ℕ) : ℕ := literalCount (δ n)
  let c (n : ℕ) : ℕ := (δ n).length
  have he {A : Type} [CommRing A] (n : ℕ) (v : Projection A (Fin (K n)) (V n)) :
      ExactOne.weightedExactOne (δ n) (fun i =>
        (ExactOne.padProjection (ExactOne.augmentProjection (ρ n) v) i).elim X C) =
        weightedCNF (φ n) (fun i => (v i).elim X C) := by
    dsimp only [δ, κ]
    rw [ExactOne.weightedExactOne_padProjection]
    simp_rw [ExactOne.augmentProjection_eval, ExactOne.weightedExactOne_augment, ρ,
      weightedCNF_normalizeClauses]
  obtain ⟨hL, hlen⟩ := normalizeClauses_polynomial_bounds φ hl
  obtain ⟨hwidth, hocc⟩ := ExactOne.polynomial_bounds ρ hk hL
  have hκ : PolynomiallyBounded κ := hwidth.add (.const 1)
  have hm : PolynomiallyBounded m := by
    simpa only [m, δ, ExactOne.literalCount_pad] using hocc.add (.const 1)
  have hc : PolynomiallyBounded c := by
    have hrows := (hlen.add (hL.pow 2)).of_le (fun n => ExactOne.length_augment_le (ρ n))
    simpa only [c, δ, ExactOne.length_pad] using hrows.add (.const 1)
  refine ⟨fun n => κ n * (3 * m n + 4) + c n, fun n => 3 * m n + κ n * (m n + 2) + c n,
    (hκ.mul (((PolynomiallyBounded.const 3).mul hm).add (.const 4))).add hc,
    (((PolynomiallyBounded.const 3).mul hm).add (hκ.mul (hm.add (.const 2)))).add hc, ?_⟩
  intro n
  have hκ₀ : 0 < κ n := Nat.succ_pos _
  have hH : 2 ≤ κ n * (3 * m n + 4) := by
    exact (show 2 ≤ 1 * (3 * m n + 4) by omega).trans (Nat.mul_le_mul_right _ hκ₀)
  have hP : 2 ≤ κ n * (m n + 2) := by
    exact (show 2 ≤ 1 * (m n + 2) by omega).trans (Nat.mul_le_mul_right _ hκ₀)
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
  · obtain ⟨ψ, hψ⟩ := HCGadget.weighted_projection (δ n) hκ₀
      (ExactOne.padProjection (ExactOne.augmentProjection (ρ n) (w n)))
    refine ⟨ψ, ?_⟩
    rw [← he (A := ℤ) n (w n)]
    exact hψ
  · let f := Int.castRingHom DyadicIntegers
    obtain ⟨ψ, hψ⟩ := dyadic_projection (δ n)
      (ExactOne.padProjection (ExactOne.augmentProjection (ρ n) (castProjection f (w n))))
    refine ⟨ψ, ?_⟩
    rw [map_weightedCNF f, ← he (A := DyadicIntegers) n (castProjection f (w n))]
    exact hψ

/-- Specialization of the dyadic scalar labels to any field whose characteristic differs
from two, including characteristic zero. -/
noncomputable def dyadicToField (F : Type*) [Field F] (q : ℕ) [CharP F q] (hq : q ≠ 2) :
    DyadicIntegers →+* F :=
  IsLocalization.Away.lift (2 : ℤ) (g := Int.castRingHom F)
    (by simpa using (Ring.two_ne_zero (by simpa [ringChar.eq F q] using hq) : (2 : F) ≠ 0).isUnit)

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransferIntegerUniform
section
/-!
# Common source matrix orders in every characteristic

The two identities over the integers and the dyadic integers from §12
specialize in a commutative diagram of polynomial substitutions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP VPVNP.HardnessCNF MvPolynomial

universe u

/-- For an integer weighted CNF family, the orders of the Hamiltonian-cycle and
permanent source matrices can both be fixed before specifying the field. -/
theorem uniform_matrix_projections_of_weightedCNF {V : ℕ → Type*}
    (p : ∀ n, MvPolynomial (V n) ℤ) {K : ℕ → ℕ} (φ : ∀ n, CNF (K n))
    (w : ∀ n, Projection ℤ (Fin (K n)) (V n))
    (hk : PolynomiallyBounded K) (hl : PolynomiallyBounded fun n => literalCount (φ n))
    (he : ∀ n, weightedCNF (φ n) (fun i => (w n i).elim X C) = p n) :
    ∃ jHC jPer : ℕ → ℕ, PolynomiallyBounded jHC ∧ PolynomiallyBounded jPer ∧
      (∀ n, 2 ≤ jHC n ∧ 2 ≤ jPer n) ∧
      (∀ n (F : Type u) [Field F], ∃ ρ : Projection F (Fin (jHC n) × Fin (jHC n)) (V n),
        ρ.hom (hamiltonianCyclePolynomial F (jHC n)) = map (Int.castRingHom F) (p n)) ∧
      (∀ n (F : Type u) [Field F] (q : ℕ) [CharP F q], q ≠ 2 →
        ∃ ρ : Projection F (Fin (jPer n) × Fin (jPer n)) (V n),
          ρ.hom (permanentPolynomial F (jPer n)) = map (Int.castRingHom F) (p n)) := by
  obtain ⟨r, t, hr, ht, hg⟩ := integral_graph_projections φ w hk hl
  refine ⟨r, t, hr, ht, fun n => ⟨(hg n).1, (hg n).2.1⟩, ?_, ?_⟩
  · intro n F _
    obtain ⟨ψ, hψ⟩ := (hg n).2.2.1
    let f := Int.castRingHom F
    exact ⟨castProjection f ψ, by
      simpa only [map_projection_hom, map_hamiltonianCyclePolynomial] using
        congrArg (map f) (hψ.trans (he n))⟩
  · intro n F _ q _ hq
    obtain ⟨ψ, hψ⟩ := (hg n).2.2.2
    let f := dyadicToField F q hq
    have h : f.comp (Int.castRingHom DyadicIntegers) = Int.castRingHom F := Subsingleton.elim ..
    exact ⟨castProjection f ψ, by
      simpa only [map_projection_hom, map_permanentPolynomial, he, map_map, h] using
        congrArg (map f) hψ⟩

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.OrderedMatrixComponents
section
/-!
# Marking the source word length in a substitution

Multiplying each substituted letter by a central formal indeterminate lets one recover
the homogeneous part *before* the substitution, even when the substituted letters have
nonzero constant terms or take values in a matrix algebra.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Ordered

variable {K σ A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- Coefficient of a central marker recording the number of source letters. -/
noncomputable def markedComponent (d : ℕ) (v : σ → A) (p : WordPoly K σ) : A :=
  (substitute (fun x => Polynomial.C (v x) * Polynomial.X) p).coeff d

private theorem lift_marked (v : σ → A) (w : FreeMonoid σ) :
    FreeMonoid.lift (fun x => Polynomial.C (v x) * Polynomial.X) w =
      Polynomial.monomial w.toList.length (FreeMonoid.lift v w) := by
  induction w using FreeMonoid.mulRecOn with
  | one => simp
  | of_mul x w ih =>
    rw [map_mul, FreeMonoid.lift_eval_of, ih]
    rw [Polynomial.C_mul_X_eq_monomial, Polynomial.monomial_mul_monomial]
    simp [Nat.add_comm]

/-- Word indices enumerate each word of the specified length exactly once. -/
theorem word_injective {d : ℕ} : Function.Injective (word (σ := σ) (d := d)) :=
  fun _ _ h ↦ List.ofFn_injective (congrArg FreeMonoid.toList h)

/-- On basis words, the marker retains precisely the prescribed source length. -/
theorem markedComponent_single (d : ℕ) (v : σ → A) (w : FreeMonoid σ) (r : K) :
    markedComponent d v (MonoidAlgebra.single w r) =
      if w.toList.length = d then r • FreeMonoid.lift v w else 0 := by
  by_cases h : w.toList.length = d <;> simp [markedComponent, substitute,
    MonoidAlgebra.lift_single, lift_marked, Polynomial.coeff_monomial, h]

/-- After marking, only the length-`d` coefficients of the input polynomial are read. -/
theorem markedComponent_eq_sum [Fintype σ] (d : ℕ) (v : σ → A) (p : WordPoly K σ) :
    markedComponent d v p =
      ∑ a : Fin d → σ, coefficients d p a • FreeMonoid.lift v (word a) := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp [markedComponent, coefficients]
  | add x y hx hy =>
    simp only [markedComponent, map_add, Polynomial.coeff_add] at hx hy ⊢
    rw [hx, hy, ← Finset.sum_add_distrib]
    simp [coefficients, MonoidAlgebra.coeff_add, add_smul]
  | single w r =>
    rw [markedComponent_single]
    by_cases h : w.toList.length = d
    · subst d
      let a := w.toList.get
      have ha : word a = w := by simp [a, word, List.ofFn_get]
      simp only [ite_true]
      symm
      rw [Finset.sum_eq_single a]
      · simp [coefficients, ha]
      · intro b _ hb
        have hne : word b ≠ w := fun e => hb (word_injective (e.trans ha.symm))
        simp [coefficients, hne.symm]
      · simp
    · simp only [h, ite_false]
      symm
      apply Finset.sum_eq_zero
      intro b _
      have hne : w ≠ word b := by
        rintro rfl
        exact h (by simp [word])
      simp [coefficients, hne]

/-- For a polynomial supported in a single source degree, extracting that degree
before substitution has the same value as the unmarked substitution. -/
theorem markedComponent_eq_substitute (d : ℕ) (v : σ → A) (p : WordPoly K σ)
    (hp : ∀ w ∈ p.coeff.support, (FreeMonoid.toList w).length = d) :
    markedComponent d v p = substitute v p := by
  conv_lhs => rw [← p.sum_coeff_single]
  conv_rhs => rw [← p.sum_coeff_single]
  change (substitute (fun x => Polynomial.C (v x) * Polynomial.X) (∑ w ∈ p.coeff.support, MonoidAlgebra.single w (p.coeff w))).coeff d =
    substitute v (∑ w ∈ p.coeff.support, MonoidAlgebra.single w (p.coeff w))
  rw [map_sum, Polynomial.finsetSum_coeff, map_sum]
  apply Finset.sum_congr rfl
  intro w hw
  change markedComponent d v (MonoidAlgebra.single w (p.coeff w)) = _
  rw [markedComponent_single]
  simp [hp w hw, substitute, MonoidAlgebra.lift_single]

end Ordered

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.OrderedIntervalMap
section
/-!
# Degree-coordinate maps for specialization to words

Reading a fixed target word after marking the source degree is a linear function
of the source coefficients. This supplies the map on affine spaces used in the
closure step of Lemma 13.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Ordered

variable {K E σ τ : Type*} [Field K] [Field E]

/-- The coordinate polynomial of one target word after source-degree marking. -/
noncomputable def wordCoordinate [Fintype σ] (d e : ℕ) (v : σ → WordPoly K τ)
    (w : Fin e → τ) : MvPolynomial (Fin d → σ) K :=
  ∑ a : Fin d → σ, MvPolynomial.X a * MvPolynomial.C ((FreeMonoid.lift v (word a)).coeff (word w))

/-- The affine coordinate map agrees with marking the input and reading its output words. -/
theorem eval_wordCoordinate [Fintype σ] (d e : ℕ) (v : σ → WordPoly K τ)
    (p : WordPoly K σ) :
    (fun w => MvPolynomial.eval (coefficients d p) (wordCoordinate d e v w)) =
      coefficients e (markedComponent d v p) := by
  classical
  funext w
  rw [markedComponent_eq_sum]
  simp [wordCoordinate, coefficients, MonoidAlgebra.coeff_smul, Finsupp.finsetSum_apply]

/-- Scalar extension of the row-ordered permanent or determinant is the same family
with coefficients in the extended field. -/
theorem map_rowPolynomial (f : K →+* E) (n : ℕ) (signed : Bool) :
    MonoidAlgebra.mapRingHom (FreeMonoid (Fin n × Fin n)) f (rowPolynomial K n signed) =
      rowPolynomial E n signed := by
  simp [rowPolynomial, map_sum, apply_ite f]

/-- The row-ordered permutation sums have only words of length `n` in their support. -/
theorem rowPolynomial_word_length (n : ℕ) (signed : Bool) (w : FreeMonoid (Fin n × Fin n))
    (hw : w ∈ (rowPolynomial K n signed).coeff.support) : w.toList.length = n := by
  classical
  by_contra hn
  apply Finsupp.mem_support_iff.mp hw
  change (∑ π : Equiv.Perm (Fin n), MonoidAlgebra.single (word fun i => (i, π i))
    (if signed then (((Equiv.Perm.sign π : ℤˣ) : ℤ) : K) else 1)).coeff w = 0
  have hz (π : Equiv.Perm (Fin n)) : word (fun i => (i,π i)) ≠ w :=
    fun h => hn (by rw [← h]; simp [word])
  simp [hz, Finsupp.finsetSum_apply]

/-- Marked substitution of the output is evaluation of the same shared program
in the marker polynomial algebra. -/
theorem marked_word_output {s : ℕ} (c : VPVNP.Circuit K σ s)
    (v : σ → WordPoly K τ) (d : ℕ) :
    markedComponent d v (output c) =
      (c.eval (algebraMap K (Polynomial (WordPoly K τ)))
        (fun x => Polynomial.C (v x) * Polynomial.X)).coeff d := by
  let y := fun x => Polynomial.C (v x) * Polynomial.X
  unfold markedComponent output
  change ((substitute y).toRingHom (c.eval _ _)).coeff d = _
  rw [c.eval_hom]
  apply congrArg (fun g : Polynomial _ => g.coeff d)
  congr 1
  · funext r
    simp [y, substitute, MonoidAlgebra.lift_single, Algebra.smul_def]
  · funext x
    simp [y, substitute, MonoidAlgebra.lift_single]

end Ordered

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.OrderedRankDescent
section


/-!
# Characteristic invariance of ordered border size

The constants of a fixed ordered circuit may be replaced by independent scalar
parameters. An equation for its degree component over an infinite field therefore
continues to hold over every extension. This permits the two-cut dichotomy to be
run over a single algebraic closure for each characteristic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Ordered

open MvPolynomial
open VPVNP

/-- Extending the scalars of a circuit extends each formal word coefficient. -/
theorem coefficients_mapConstants {R S σ : Type*} [CommRing R] [CommRing S] {m : ℕ}
    (d : ℕ) (c : Circuit R σ m) (f : R →+* S) :
    coefficients d (output (c.mapConstants f)) = f ∘ coefficients d (output c) := by
  let h := MonoidAlgebra.mapRingHom (FreeMonoid σ) f
  have he : output (c.mapConstants f) = h (output c) := by
    unfold output Circuit.mapConstants
    rw [Circuit.eval_subst, Circuit.eval_hom]
    congr 1
    · funext r
      simp [h]
    · funext i
      simp [h]
  rw [he]
  funext a
  exact MonoidAlgebra.coeff_mapRingHom f _ _

private theorem eval_generic_word {K T α σ : Type*} [Field K] [CommRing T] {m d : ℕ}
    (c : Circuit (MvPolynomial α K) σ m) (t : MvPolynomial (Fin d → σ) K)
    (f : MvPolynomial α K →+* T) :
    eval₂ (f.comp C) (coefficients d (output (c.mapConstants f))) t =
      f (eval₂ C (coefficients d (output c)) t) := by
  rw [hom_eval₂, coefficients_mapConstants]
  rfl

variable {K E σ : Type*} [Field K] [Field E] [Algebra K E]

/-- Polynomial equations for the finite-gate image over an infinite field remain
valid after extending the scalar labels and coefficients. -/
theorem degreeImage_equation_extend [Infinite K] {d s : ℕ}
    (t : MvPolynomial (Fin d → σ) K)
    (ht : ∀ v ∈ degreeImage K σ d s, eval v t = 0) :
    ∀ v ∈ degreeImage E σ d s, eval v (map (algebraMap K E) t) = 0 := by
  rintro _ ⟨m, hm, c, rfl⟩
  let g := c.mapConstants (X : E → MvPolynomial E K)
  let u := eval₂ C (coefficients d (output g)) t
  have hu : u = 0 := by
    apply MvPolynomial.funext
    intro a
    rw [map_zero, ← eval_generic_word g t (eval a)]
    have ha : (eval a).comp C = RingHom.id K := by ext z; simp
    simpa only [ha, eval₂_id] using ht _ ⟨m, hm, g.mapConstants (eval a), rfl⟩
  let f := (aeval (id : E → E) : MvPolynomial E K →ₐ[K] E).toRingHom
  have hc : g.mapConstants f = c := by
    rw [Circuit.mapConstants_comp]
    apply Circuit.mapConstants_self
    intro x _
    simp [f]
  have hf : f.comp C = algebraMap K E := by ext x; simp [f]
  rw [eval_map, ← hf, ← hc, eval_generic_word]
  change f u = 0
  rw [hu, map_zero]

/-- Closure membership for a word coefficient vector over an infinite ground
field is invariant under extension of the ambient field. -/
theorem degreeImage_closure_extend_iff [Infinite K] {d s : ℕ} (v : (Fin d → σ) → K) :
    (algebraMap K E ∘ v) ∈ imageClosure (degreeImage E σ d s) ↔
    v ∈ imageClosure (degreeImage K σ d s) := by
  constructor
  · intro h t ht
    have he := h (map (algebraMap K E) t) (degreeImage_equation_extend t ht)
    rw [← map_eval] at he
    exact (algebraMap K E).injective (he.trans (map_zero _).symm)
  · apply map_mem_imageClosure
    rintro _ ⟨m, hm, c, rfl⟩
    exact ⟨m, hm, c.mapConstants (algebraMap K E), coefficients_mapConstants ..⟩

private theorem rowImage_extend_iff [Infinite K] (n s : ℕ) (signed : Bool) :
    coefficients n (rowPolynomial E n signed) ∈ imageClosure (degreeImage E _ n s) ↔
      coefficients n (rowPolynomial K n signed) ∈ imageClosure (degreeImage K _ n s) := by
  rw [← map_rowPolynomial (algebraMap K E) n signed]
  have he : coefficients n (MonoidAlgebra.mapRingHom _ (algebraMap K E) (rowPolynomial K n signed)) =
      algebraMap K E ∘ coefficients n (rowPolynomial K n signed) := by
    funext a
    exact MonoidAlgebra.coeff_mapRingHom ..
  rw [he, degreeImage_closure_extend_iff]

private theorem rowSize_le_iff (F : Type*) [Field F] (n s : ℕ) (signed : Bool) :
    borderSize n (rowPolynomial F n signed) ≤ s ↔
      coefficients n (rowPolynomial (AlgebraicClosure F) n signed) ∈
        imageClosure (degreeImage (AlgebraicClosure F) _ n s) := by
  rw [borderSize_le_iff, ← map_rowPolynomial (algebraMap F (AlgebraicClosure F)) n signed]
  have he : coefficients n (MonoidAlgebra.mapRingHom _ (algebraMap F (AlgebraicClosure F))
      (rowPolynomial F n signed)) = fun a =>
        algebraMap F (AlgebraicClosure F) (coefficients n (rowPolynomial F n signed) a) := by
    funext a
    exact MonoidAlgebra.coeff_mapRingHom ..
  rw [he]
  rfl

/-- The ordered border size of either row-permutation family is invariant under field
extensions, with the algebraic closure convention on both sides. -/
theorem row_borderSize_extension (n : ℕ) (signed : Bool) :
    borderSize n (rowPolynomial E n signed) = borderSize n (rowPolynomial K n signed) := by
  let : Algebra K (AlgebraicClosure E) :=
    ((algebraMap E (AlgebraicClosure E)).comp (algebraMap K E)).toAlgebra
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure E := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure E) := i.toRingHom.toAlgebra
  have hi (s : ℕ) : borderSize n (rowPolynomial E n signed) ≤ s ↔
      borderSize n (rowPolynomial K n signed) ≤ s := by
    rw [rowSize_le_iff, rowSize_le_iff]
    exact rowImage_extend_iff (K := AlgebraicClosure K) (E := AlgebraicClosure E) n s signed
  exact Nat.le_antisymm ((hi _).mpr le_rfl) ((hi _).mp le_rfl)

/-- The ordered border circuit size of the row permanent and row determinant depends
only on the characteristic. In characteristic zero it equals its value over the rationals. -/
theorem row_borderSize_characteristic (F E : Type*) [Field F] [Field E] (q n : ℕ)
    [CharP F q] [CharP E q] (signed : Bool) :
    borderSize n (rowPolynomial F n signed) = borderSize n (rowPolynomial E n signed) := by
  have through (k : Type) [Field k] [Algebra k F] [Algebra k E] :
      borderSize n (rowPolynomial F n signed) = borderSize n (rowPolynomial E n signed) :=
    (row_borderSize_extension (K := k) (E := F) n signed).trans
      (row_borderSize_extension (K := k) (E := E) n signed).symm
  rcases CharP.char_is_prime_or_zero F q with hp | rfl
  · let : Fact q.Prime := ⟨hp⟩
    let := ZMod.algebra F q
    let := ZMod.algebra E q
    exact through (ZMod q)
  · let := CharP.charP_to_charZero F
    let := CharP.charP_to_charZero E
    exact through ℚ

end Ordered

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0131x3
section


-- SOURCE OAI.Computability.BorderVNP.Rate
section
/-!
# The rate and characteristic quantifiers in Theorem 1.1

The absolute coefficient comes from the two rounded scales in §4. A single
small circuit at a sufficiently large length supplies a fixed shortening, to
which the stretch lemma can then be applied at *all* sufficiently large lengths.
The field extension argument in §2.1 subsequently transfers a single threshold
to every field in the chosen characteristic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Rate
universe u

open Filter
open BorderVNP.Crossing

/-- The exponent coefficient after allowing for both floors in the §4 construction. -/
noncomputable def crossingConstant (c₀ c₁ c₂ : ℝ) : ℝ :=
  c₂ * (Real.sqrt (c₀ / 2) * (c₁ / 2) ^ (5 / 4 : ℝ))

/-- The rate coefficient depends only on the absolute constants chosen for §4. -/
theorem crossingConstant_pos {c₀ c₁ c₂ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    0 < crossingConstant c₀ c₁ c₂ := by
  unfold crossingConstant
  positivity

/-- The last paragraph of §4.4. The stretch exponent may depend on the shortening
selected at one exceptional length. The final coefficient depends only on the
parameters of the crossing, even if the threshold depends on the characteristic. -/
theorem eventual_rate_of_single_shortening {c₀ c₁ c₂ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁)
    (h₂ : 0 < c₂) (s : ℕ → ℕ) (shortening : Prop)
    (small : ∀ᶠ n : ℕ in atTop,
      (s n : ℝ) ≤ (2 : ℝ) ^ (c₂ * (width c₁ n * Real.sqrt (directions c₀ (width c₁ n)))) →
        shortening)
    (stretch : shortening → ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ s n) :
    ∀ᶠ n : ℕ in atTop, rate (crossingConstant c₀ c₁ c₂) n ≤ s n := by
  apply eventually_large_of_stretch
  intro hbad
  apply stretch
  obtain ⟨n, hn, hc, hw⟩ := (hbad.and_eventually (small.and (width_sqrt_directions h₀ h₁))).exists
  apply hc
  apply hn.le.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [crossingConstant, mul_assoc]
  exact mul_le_mul_of_nonneg_left hw.1 h₂.le

/-- A positive coefficient in the logarithmic rate beats every fixed polynomial
exponent. In particular it also excludes polynomial size with an arbitrary
multiplicative constant and length cutoff. -/
theorem superpolynomial_of_rate {c : ℝ} (hc : 0 < c) {s : ℕ → ℕ}
    (h : ∀ᶠ n : ℕ in atTop, rate c n ≤ s n) : VPVNP.EventuallySuperpolynomial s := by
  intro C _
  apply eventually_atTop.1
  filter_upwards [eventually_atTop.2 (eventually_pow_lt_rate hc C), h] with n hp hs
  exact_mod_cast hp.trans_le hs

/-- An explicit VNP family with the component rate separates VNP from the usual
full-coefficient border VP class on the same variable types. -/
theorem vnp_not_subset_of_rate {F : Type*} [Field F] {X : ℕ → Type} [∀ n, Fintype (X n)]
    (p : VPVNP.Family F X) (d : ℕ → ℕ) (hp : VPVNP.IsVNP p) {c : ℝ} (hc : 0 < c)
    (hsize : ∀ᶠ n : ℕ in atTop, rate c n ≤ borderSize (d n) (p n)) :
    ¬ {g : VPVNP.Family F X | VPVNP.IsVNP g} ⊆ {g | IsBorderVP g} := by
  intro incl
  exact not_isBorderVP_of_eventual_size (superpolynomial_of_rate hc hsize) (incl hp)

/-- Scalar extension gives a threshold for each characteristic before the field
is quantified. Ground estimates suffice over the rationals and the prime fields. -/
theorem uniform_of_prime_fields {σ : ℕ → Type*} (f : ∀ n, MvPolynomial (σ n) ℤ)
    (d : ℕ → ℕ) (c : ℝ)
    (zero : ∀ᶠ n : ℕ in atTop,
      rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom ℚ) (f n)))
    (prime : ∀ q : ℕ, ∀ hq : q.Prime, letI : Fact q.Prime := ⟨hq⟩
      ∀ᶠ n : ℕ in atTop,
        rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom (ZMod q)) (f n))) :
    ∀ q : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ (F : Type u) [Field F] [CharP F q],
      rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom F) (f n)) := by
  intro q
  have lift (K : Type) [Field K] [CharP K q]
      (h : ∀ᶠ n : ℕ in atTop,
        rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom K) (f n))) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ (F : Type u) [Field F] [CharP F q],
        rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom F) (f n)) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    refine ⟨N, fun n hn F _ _ => ?_⟩
    rw [← borderSize_intCast_eq (K := K) (F := F) q (d n) (f n)]
    exact hN n hn
  by_cases hz : q = 0
  · subst q
    exact lift ℚ zero
  by_cases hp : q.Prime
  · let : Fact q.Prime := ⟨hp⟩
    exact lift (ZMod q) (prime q hp)
  · refine ⟨0, fun _ _ F _ _ => ?_⟩
    exact ((CharP.char_is_prime_or_zero F q).elim hp hz).elim

end Rate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ModelGroundImage
section
/-!
# Border size using circuits with constants in the ground field

Section 2.1 takes the circuit image over the algebraic closure of the ground
field. This file compares that image with the Zariski closure of outputs of
circuits whose constants lie in the ground field. A lower bound for the
geometric image gives the same gate-count lower bound for this second model.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {F σ : Type*} [Field F]

/-- Least size using the Zariski closure of the degree components of actual
circuits whose constants are drawn from `F`. -/
noncomputable def groundBorderSize (d : ℕ) (p : MvPolynomial σ F) : ℕ := by
  classical
  exact Nat.find (show ∃ s, geometricApprox d s p from ⟨_, geometricApprox_circuitSize d p⟩)

/-- Any approximation by ground-field circuits is allowed in the geometric model. -/
theorem borderApprox_of_ground {d s : ℕ} {p : MvPolynomial σ F}
    (hp : geometricApprox d s p) : BorderApprox d s p := by
  unfold BorderApprox geometricApprox
  rw [coeffVector_map]
  apply map_mem_imageClosure _ hp
  rintro _ ⟨m, hm, c, rfl⟩
  exact ⟨m, hm, c.mapConstants _, by rw [c.map_polynomial, coeffVector_map]⟩

/-- Transfers a geometric border-size lower bound to the literal ground-field
image at each length and in every characteristic. -/
theorem borderSize_le_groundBorderSize (d : ℕ) (p : MvPolynomial σ F) :
    borderSize d p ≤ groundBorderSize d p := by
  classical
  exact borderSize_le_iff.mpr (borderApprox_of_ground
    (Nat.find_spec (show ∃ s, geometricApprox d s p from ⟨_, geometricApprox_circuitSize d p⟩)))

/-- Over an infinite field the two minima agree. -/
theorem borderSize_eq_groundBorderSize [Infinite F] (d : ℕ) (p : MvPolynomial σ F) :
    borderSize d p = groundBorderSize d p := by
  classical
  refine le_antisymm (borderSize_le_groundBorderSize ..) (Nat.find_min' _ ?_)
  exact geometricApprox_of_baseChange (E := AlgebraicClosure F) (borderSize_spec d p)

namespace Ordered

theorem exists_ground_approximation (d : ℕ) (p : WordPoly F σ) :
    ∃ s, coefficients d p ∈ imageClosure (degreeImage F σ d s) := by
  obtain ⟨m, c, hc⟩ := exists_output p
  exact ⟨m, subset_imageClosure _ ⟨m, le_rfl, c, congrArg (coefficients d) hc⟩⟩

/-- Least size for the closure of actual ground-field word coefficient vectors. -/
noncomputable def groundBorderSize (d : ℕ) (p : WordPoly F σ) : ℕ := by
  classical
  exact Nat.find (exists_ground_approximation d p)

/-- Extending the constants preserves an approximation of a word coefficient
vector on the ground-field image. -/
theorem approximates_of_ground {d s : ℕ} {p : WordPoly F σ}
    (hp : coefficients d p ∈ imageClosure (degreeImage F σ d s)) : approximates d s p := by
  apply map_mem_imageClosure _ hp
  rintro _ ⟨m, hm, c, rfl⟩
  exact ⟨m, hm, c.mapConstants _, coefficients_mapConstants ..⟩

/-- A geometric lower bound for ordered circuits applies to the original field. -/
theorem borderSize_le_groundBorderSize (d : ℕ) (p : WordPoly F σ) :
    borderSize d p ≤ groundBorderSize d p := by
  classical
  exact borderSize_le_iff.mpr (approximates_of_ground (Nat.find_spec (exists_ground_approximation d p)))

/-- The two ordered sizes agree for all infinite ground fields. -/
theorem borderSize_eq_groundBorderSize [Infinite F] (d : ℕ) (p : WordPoly F σ) :
    borderSize d p = groundBorderSize d p := by
  classical
  refine le_antisymm (borderSize_le_groundBorderSize ..) (Nat.find_min' _ ?_)
  exact (degreeImage_closure_extend_iff (E := AlgebraicClosure F) _).mp (borderSize_le_iff.mp le_rfl)

end Ordered

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingShortening
section
/-!
# Turning a border identity into an exact network identity

The interpolation terms in Lemma 3.3 are disjoint unions of genuine networks.
A scalar is inserted at one local tensor. All external terminals retain their
positions, and the strict length comparison includes the cost of broadcasting
one copy of the integral selector to each terminal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter
open scoped BigOperators Classical
variable {D : ℕ} {P : Type} [Fintype P] [Nonempty P] {bits : P → ℕ} {K : Type*} [Field K]

/-- An exact sum of placed networks on the separate slots of a power of a tensor. -/
structure PowerNetworks (f : Ports bits → K) (place : P → EuclideanSpace ℝ (Fin D))
    (t : ℕ) where
  /-- Number of exact summands. -/
  count : ℕ
  /-- Topology, placement and widths of each summand. -/
  net : Fin count → Network D (Fin t × P) (fun ip => bits ip.2)
  /-- Field-valued local tables, including the interpolation scalars. -/
  table : ∀ a, (net a).Tables K
  placed : ∀ a, (net a).PlacedAt (fun ip => place ip.2)
  exact_sum : ∀ x : Ports (fun ip : Fin t × P => bits ip.2),
    (∏ i, f (fun p => x (i,p))) = ∑ a, (net a).value (table a) x

/-- The tensor-power expansion for fixed placed shapes can be implemented by
actual local networks. Every summand uses at most `t * w` wire length. -/
theorem network_power_interpolation {α : Type*} {L t : ℕ} (ht : 0 < t)
    (N : Fin L → Network D P bits) (T : ∀ _ : α, ∀ i, (N i).Tables K)
    {f : Ports bits → K} {place : P → EuclideanSpace ℝ (Fin D)} {w : ℝ}
    (hf : f ∈ imageClosure (Set.range fun z => ∑ i, (N i).value (T z i)))
    (hp : ∀ i, (N i).PlacedAt place) (hw : ∀ i, (N i).cost ≤ w) :
    ∃ e : PowerNetworks f place t, e.count ≤ (t+1) ^ Fintype.card (Ports bits) * L ^ t ∧
      ∀ a, (e.net a).cost ≤ t * w := by
  classical
  let term (z : α) (i : Fin L) := (N i).value (T z i)
  obtain ⟨b, hb, par, c, he⟩ := interpolate_network_sums term hf t
  let W := Fin b × (Fin t → Fin L)
  let idx := (Fintype.equivFin W).symm
  let net (a : W) := Network.parallel (fun j : Fin t => N (a.2 j))
  let T' (a : W) := Network.parallelTables (fun j : Fin t => N (a.2 j))
    (fun j => T (par a.1) (a.2 j))
  let first (a : W) : (net a).Site :=
    (net a).attach (⟨0, ht⟩, Classical.choice ‹Nonempty P›)
  let table (a : W) := (net a).scaleTable (first a) (c a.1) (T' a)
  have hterm (a : W) (x : Ports (fun ip : Fin t × P => bits ip.2)) :
      (net a).value (table a) x = c a.1 * ∏ j, term (par a.1) (a.2 j) (fun p => x (j,p)) := by
    rw [Network.value_scaleTable, Network.parallel_value]
  let e : PowerNetworks f place t := {
    count := Fintype.card W
    net := net ∘ idx
    table := fun a => table (idx a)
    placed := fun a => Network.parallel_placedAt _ (fun j => hp ((idx a).2 j))
    exact_sum := fun x => by
      change _ = ∑ a, (net (idx a)).value (table (idx a)) x
      rw [idx.sum_comp (fun a => (net a).value (table a) x)]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      exact he (fun j p => x (j,p)) }
  refine ⟨e, ?_, ?_⟩
  · change Fintype.card W ≤ _
    simp only [W, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    exact Nat.mul_le_mul_right _ (hb.trans (powersCount_le_polynomial _ _ Fintype.card_pos))
  · intro a
    change (Network.parallel _).cost ≤ _
    rw [Network.parallel_cost]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t)))
      (fun j _ => hw ((idx a).2 j))

/-- If the per-copy budget (3.1) is strict, one positive power of the limiting
tensor has an exact sum whose genuine networks and rounded selector cost fit
strictly below the `2 * D * t * m` direct-wire length. -/
theorem network_power_strict_saving {α : Type*} {m L : ℕ} (hL : 0 < L)
    (N : Fin L → Network D P bits) (T : ∀ _ : α, ∀ i, (N i).Tables K)
    {f : Ports bits → K} {place : P → EuclideanSpace ℝ (Fin D)} {w : ℝ}
    (hf : f ∈ imageClosure (Set.range fun z => ∑ i, (N i).value (T z i)))
    (hp : ∀ i, (N i).PlacedAt place) (hw : ∀ i, (N i).cost ≤ w)
    (hsave : w + 2 * D * Real.logb 2 L < 2 * D * m) :
    ∃ t : ℕ, 0 < t ∧ ∃ e : PowerNetworks f place t,
      (∀ a, (e.net a).cost ≤ t * w) ∧
        (t : ℝ) * w + 2 * D * (Nat.clog 2 e.count : ℝ) < t * (2 * D * m) := by
  classical
  obtain ⟨t, ht, hbudget⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and
      (eventually_selector_strict_saving D m L (Fintype.card (Ports bits)) w hL hsave)).exists
  obtain ⟨e, hc, he⟩ := network_power_interpolation ht N T hf hp hw
  exact ⟨t, ht, e, he, hbudget e.count hc⟩

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingIdentity
section
/-!
# The antipodal identity supplied by border interpolation

All power slots are gathered at their original terminals into a single cable
of width `t*m`. The resulting exact finite identity already pays for a selector
sent to every terminal, as required before using the histogram wiring.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped BigOperators
variable {D m t : ℕ} {K : Type*} [Field K]

/-- Equality of the antipodal words in every coordinate direction. -/
def antipodalTensor (K : Type*) [Field K] (D m : ℕ)
    (x : Ports (fun _ : Fin D × Bool => m)) : K :=
  if ∀ i : Fin D, x (i, false) = x (i, true) then 1 else 0

/-- The bundled antipodal tensor is the product of the equality tests on all its slots. -/
theorem antipodalTensor_bundle (x : Ports (fun _ : Fin D × Bool => t * m)) :
    antipodalTensor K D (t*m) x =
      ∏ j : Fin t, antipodalTensor K D m (fun p => Network.portSlices x (j,p)) := by
  classical
  have hslice : (∀ i : Fin D, x (i, false) = x (i, true)) ↔
      ∀ (j : Fin t) (i : Fin D),
        Network.portSlices x (j, (i,false)) = Network.portSlices x (j, (i,true)) := by
    constructor
    · intro h j i
      funext k
      exact congrFun (h i) _
    · intro h i
      funext k
      obtain ⟨⟨j,l⟩, rfl⟩ := finProdFinEquiv.surjective k
      exact congrFun (h j i) l
  unfold antipodalTensor
  by_cases h : ∀ i : Fin D, x (i,false) = x (i,true)
  · simp [h, hslice.mp h]
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := not_forall.mp (mt hslice.mpr h)
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm

/-- A one-copy antipodal identity with the rounded selector cost charged separately.
The cap is common to all terms, so every histogram has the same strict budget. -/
structure PaidIdentity (K : Type*) [Field K] (D m : ℕ) where
  /-- Exact summands, each encoded by a selector word of fixed width. -/
  count : ℕ
  /-- Actual finite cable layouts of the summands. -/
  net : Fin count → Network D (Fin D × Bool) (fun _ => m)
  /-- All field entries needed to realize the exact identity. -/
  table : ∀ a, (net a).Tables K
  placed : ∀ a, (net a).PlacedAt antipodalPosition
  identity : ∀ x, antipodalTensor K D m x = ∑ a, (net a).value (table a) x
  /-- Uniform wire-length cap for an individual exact term. -/
  cap : ℝ
  cost_le : ∀ a, (net a).cost ≤ cap
  strict : cap + 2 * D * (Nat.clog 2 count : ℝ) < 2 * D * m

/-- Lemma 3.3, including the exact rebundled identity and the full control cost:
a finite list of fixed network topologies approximating the antipodal tensor below
the strict budget yields a paid identity at some positive multiple of the width. -/
theorem paidIdentity_of_border {α : Type*} {L : ℕ} (hD : 0 < D) (hL : 0 < L)
    (N : Fin L → Network D (Fin D × Bool) (fun _ => m))
    (T : ∀ _ : α, ∀ i, (N i).Tables K) {w : ℝ}
    (hf : antipodalTensor K D m ∈ imageClosure (Set.range fun z => ∑ i, (N i).value (T z i)))
    (hp : ∀ i, (N i).PlacedAt antipodalPosition) (hw : ∀ i, (N i).cost ≤ w)
    (hsave : w + 2 * D * Real.logb 2 L < 2 * D * m) :
    ∃ t : ℕ, 0 < t ∧ Nonempty (PaidIdentity K D (t*m)) := by
  classical
  let : NeZero D := ⟨Nat.ne_of_gt hD⟩
  obtain ⟨t, ht, e, hcost, hstrict⟩ := network_power_strict_saving hL N T hf hp hw hsave
  let base : Fin t := ⟨0, ht⟩
  refine ⟨t, ht, ⟨{
    count := e.count
    net := fun a => Network.rebundle (bits := fun _ : Fin D × Bool => m) (e.net a) base
    table := fun a => Network.rebundleTables (bits := fun _ : Fin D × Bool => m) (e.net a) base (e.table a)
    placed := fun a => Network.rebundle_placedAt (bits := fun _ : Fin D × Bool => m) (place := antipodalPosition) (e.net a) base (e.placed a)
    identity := ?_
    cap := t * w
    cost_le := ?_
    strict := ?_ }⟩⟩
  · intro x
    rw [antipodalTensor_bundle]
    simp_rw [Network.rebundle_value (bits := fun _ : Fin D × Bool => m)]
    exact e.exact_sum (Network.portSlices x)
  · intro a
    rw [Network.rebundle_cost (bits := fun _ : Fin D × Bool => m) (e.net a) base (e.placed a)]
    exact hcost a
  · push_cast
    linarith only [hstrict]

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingDescent
section
/-!
# Scalar fields of a finite shortening identity

The local arrays of a fixed shortening use only finitely many constants.
The network identity is a finite collection of integral polynomial relations
in these entries. Thus it descends to their field of definition, and good
reductions of a number-field tuple preserve its original widths and sites.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.PaidIdentity

open MvPolynomial
open scoped Classical BigOperators

variable {D m : ℕ} {K : Type*} [Field K]

/-- A local table address, comprising a term, a site, and the visible bit words. -/
abbrev Entry (e : PaidIdentity K D m) :=
  Σ a : Fin e.count, Σ v : (e.net a).Site,
    (∀ c : {c : (e.net a).Edge // (e.net a).src c = v ∨ (e.net a).dst c = v},
      Fin ((e.net a).width c.val) → Bool) ×
    (∀ _ : {p : Fin D × Bool // (e.net a).attach p = v}, Fin m → Bool)

/-- Look up the old field entry at a local address. -/
def entry (e : PaidIdentity K D m) (i : e.Entry) : K :=
  e.table i.1 i.2.1 i.2.2.1 i.2.2.2

/-- Substitute indeterminates for all local table entries. -/
noncomputable def symbols (e : PaidIdentity K D m) (a : Fin e.count) :
    (e.net a).Tables (MvPolynomial e.Entry ℤ) :=
  fun v y x => X ⟨a, v, y, x⟩

theorem eval_symbols (e : PaidIdentity K D m) {L : Type*} [Field L]
    (y : e.Entry → L) (a : Fin e.count) (x : Ports (fun _ : Fin D × Bool => m)) :
    eval₂Hom (Int.castRingHom L) y ((e.net a).value (e.symbols a) x) =
      (e.net a).value (fun v c p => y ⟨a, v, c, p⟩) x := by
  simp only [Network.value, Network.read, symbols, map_sum, map_prod, eval₂Hom_X']

/-- Any tuple preserving the integral relations of the table entries gives an
exact shortening with the same placements, widths and selector cost. -/
noncomputable def specialize {L : Type*} [Field L] (e : PaidIdentity K D m) (y : e.Entry → L)
    (h : ∀ q : MvPolynomial e.Entry ℤ,
      eval₂Hom (Int.castRingHom K) e.entry q = 0 → eval₂Hom (Int.castRingHom L) y q = 0) :
    PaidIdentity L D m where
  count := e.count
  net := e.net
  table a v c p := y ⟨a, v, c, p⟩
  placed := e.placed
  cap := e.cap
  cost_le := e.cost_le
  strict := e.strict
  identity x := by
    let b : ℤ := if ∀ i : Fin D, x (i, false) = x (i, true) then 1 else 0
    have hbK : (Int.castRingHom K) b = antipodalTensor K D m x := by
      simp [b, antipodalTensor, apply_ite]
    have hbL : (Int.castRingHom L) b = antipodalTensor L D m x := by
      simp [b, antipodalTensor, apply_ite]
    let q := C b - ∑ a, (e.net a).value (e.symbols a) x
    have hq : eval₂Hom (Int.castRingHom K) e.entry q = 0 := by
      rw [show q = _ from rfl, map_sub, eval₂Hom_C, map_sum, hbK]
      simp_rw [e.eval_symbols]
      exact sub_eq_zero.mpr (e.identity x)
    have hr := h q hq
    rw [show q = _ from rfl, map_sub, eval₂Hom_C, map_sum, hbL] at hr
    simp_rw [e.eval_symbols] at hr
    exact sub_eq_zero.mp hr

/-- The field generated over the chosen base by the finitely many table entries. -/
noncomputable def entryField (k : Type*) [Field k] [Algebra k K] (e : PaidIdentity K D m) :
    IntermediateField k K := IntermediateField.adjoin k (Set.range e.entry)

/-- For an algebraic extension, the field of the local tables has finite degree. -/
theorem finite_entryField (k : Type*) [Field k] [Algebra k K] [Algebra.IsAlgebraic k K]
    (e : PaidIdentity K D m) : FiniteDimensional k (e.entryField k) :=
  IntermediateField.finiteDimensional_adjoin
    (fun z _ => Algebra.IsIntegral.isIntegral (R := k) z)

/-- The exact finite identity is already defined over its field of entries. -/
noncomputable def descend (k : Type*) [Field k] [Algebra k K] (e : PaidIdentity K D m) :
    PaidIdentity (e.entryField k) D m := by
  let y (i : e.Entry) : e.entryField k :=
    ⟨e.entry i, IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩
  refine e.specialize y fun q hq => ?_
  apply Subtype.val_injective
  let f := (e.entryField k).subtype
  change f (eval₂Hom (Int.castRingHom _) y q) = f 0
  rw [map_zero, map_eval₂Hom]
  exact hq

/-- In positive characteristic all the shortening entries lie in one finite field. -/
theorem finiteField_identity (k : Type*) [Field k] [Finite k] [Algebra k K]
    [Algebra.IsAlgebraic k K] (e : PaidIdentity K D m) :
    Finite (e.entryField k) ∧ Nonempty (PaidIdentity (e.entryField k) D m) := by
  let := e.finite_entryField k
  exact ⟨Module.finite_of_finite k, ⟨e.descend k⟩⟩

universe u

/-- For a fixed characteristic-zero shortening, all but finitely many rational
primes admit an exact shortening on the same terminal dimensions over a finite
field whose degree is bounded independently of the prime. -/
theorem goodReduction {K : Type u} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (e : PaidIdentity K D m) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ B : ℕ, ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ d →
      ∃ (E : Type u) (_ : Field E) (_ : CharP E p) (_ : Finite E),
        Nat.card E ≤ p ^ B ∧ Nonempty (PaidIdentity E D m) := by
  let F := e.entryField ℚ
  let : FiniteDimensional ℚ F := e.finite_entryField ℚ
  let : NumberField F := {}
  let f := e.descend ℚ
  obtain ⟨d, hd, hr⟩ := Specialization.exists_good_reduction F f.entry ∅ (by simp)
  refine ⟨d, hd, Module.finrank ℚ F, ?_⟩
  intro p hp hpd
  obtain ⟨E, _, _, _, y, hcard, hrel, _⟩ := hr p hp hpd
  exact ⟨E, inferInstance, inferInstance, inferInstance, hcard, ⟨f.specialize y hrel⟩⟩

end Crossing.PaidIdentity

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingProfiles
section
/-!
# The shortening rule at every multiplicity

The single finite identity in Lemma 3.3 generates every profile required in
Definition 3.1. All histograms share the same positive saving fraction. The
underlying site and cable sets are independent of the number of copies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.PaidIdentity

open scoped BigOperators
variable {D m : ℕ} {K : Type*} [Field K]

theorem terminal_ball (port : Fin D × Bool) : ‖antipodalPosition port‖ ≤ 1 := by
  rcases port with ⟨i,b⟩
  cases b <;> simp [antipodalPosition]

/-- The concrete profile wiring rule of a paid identity. The topology has
one selector spoke per physical terminal, independent of the multiplicity. -/
noncomputable def profile (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    Network D (Fin D × Bool) (fun _ => j * m) :=
  Profile.network e.net antipodalPosition terminal_ball j p

/-- Local selector, routing, and original one-copy tables of the profile. -/
noncomputable def profileTables (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ)
    (first : Fin D × Bool) : (e.profile j p).Tables K :=
  Profile.tables e.net antipodalPosition terminal_ball j p first e.table

/-- Every profile is a network on the same physical antipodal terminals. -/
theorem profile_placedAt (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    (e.profile j p).PlacedAt antipodalPosition := Profile.network_placedAt e.net antipodalPosition terminal_ball j p

/-- Only the widths vary across histograms and multiplicities. -/
theorem profile_shape (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    (e.profile j p).Site = (Unit ⊕ (Fin D × Bool) ⊕ Σ a, (e.net a).Site) ∧
    (e.profile j p).Edge = ((Fin D × Bool) ⊕ (Fin e.count × (Fin D × Bool)) ⊕ Σ a, (e.net a).Edge) :=
  ⟨rfl, rfl⟩

/-- Each profile realizes the sum over all ordered words with that histogram. -/
theorem profile_value (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ)
    (first : Fin D × Bool) (x : Ports (fun _ : Fin D × Bool => j*m)) :
    (e.profile j p).value (e.profileTables j p first) x =
      ∑ word : Fin j → Fin e.count with Profile.histogram word = p,
        ∏ i, (e.net (word i)).value (e.table (word i)) (Profile.externalBlock x i) :=
  Profile.network_value e.net antipodalPosition terminal_ball p first e.table x

/-- Summing the profile contractions gives exactly the widened antipodal tensor. -/
theorem profile_sum (e : PaidIdentity K D m) (j : ℕ) (first : Fin D × Bool)
    (x : Ports (fun _ : Fin D × Bool => j*m)) :
    (∑ p ∈ Finset.univ.image (@Profile.histogram e.count j),
      (e.profile j p).value (e.profileTables j p first) x) = antipodalTensor K D (j*m) x := by
  classical
  simp_rw [e.profile_value]
  rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi)]
  rw [antipodalTensor_bundle]
  simp_rw [e.identity, Fintype.prod_sum]
  rfl

/-- Definition 3.1's strict saving fraction is fixed before selecting either the
number of copies or a histogram. All selector and feeder cables are counted. -/
theorem profile_uniform_saving (e : PaidIdentity K D m) (hD : 0 < D) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ j (p : Fin e.count → ℕ), (∑ a, p a) = j →
      (e.profile j p).cost ≤ (1-ν) * (2*D*m*j) := by
  have hd : 0 < 2*(D:ℝ)*m := by positivity
  let ν := 1 - (e.cap + 2*D*(Nat.clog 2 e.count : ℝ)) / (2*D*m)
  refine ⟨ν, sub_pos.mpr ((div_lt_one hd).mpr e.strict), ?_⟩
  intro j p hp
  have h := Profile.network_cost_le e.net antipodalPosition terminal_ball e.placed j p hp e.cap e.cost_le
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat] at h
  calc
    _ ≤ j * (e.cap + (D:ℝ) * 2 * Nat.clog 2 e.count) := h
    _ = _ := by dsimp [ν]; field_simp; ring

end Crossing.PaidIdentity

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingNormalization
section
/-!
# Normalizing the existence of a shortening

Definition 3.1 provides one finite exact identity, a uniform positive saving and
one placed network for every ordered histogram sum. Even if the latter networks
are arbitrary, their number at multiplicity `j` is polynomial in `j`. One sufficiently
large `j` pays for a fresh selector on every terminal. At the new width, the explicit
profile construction realizes the additional fixed-configuration and wiring
requirements of Definition 3.1. In particular, testing existence by a paid identity
is exact in both branches of the dichotomy in §§14–15.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter

variable {K : Type*} [Field K] {D m : ℕ}

/-- The finite one-copy identity and all of its uniformly shorter histogram contractions.
The witnesses here can choose any placed realization of each histogram. The normalization
theorem produces witnesses using the explicit fixed wiring in `PaidIdentity.profile`. -/
structure ProfileShortening (K : Type*) [Field K] (D m : ℕ) where
  /-- Number of terms of the starting identity. -/
  count : ℕ
  /-- One-copy summands. -/
  term : Fin count → Network D (Fin D × Bool) (fun _ => m)
  /-- Field entries at the sites of a one-copy summand. -/
  table : ∀ a, (term a).Tables K
  placed : ∀ a, (term a).PlacedAt antipodalPosition
  identity : ∀ x, antipodalTensor K D m x = ∑ a, (term a).value (table a) x
  /-- Uniform fractional saving. -/
  saving : ℝ
  saving_pos : 0 < saving
  /-- Realization of each attainable histogram on the original terminal positions. -/
  realization : ∀ j, 0 < j → ∀ p ∈ Profile.profiles count j,
    ∃ N : Network D (Fin D × Bool) (fun _ => j*m), ∃ T : N.Tables K,
      N.PlacedAt antipodalPosition ∧ N.cost ≤ (1-saving) * (2*D*m*j) ∧
      ∀ x, N.value T x = ∑ w : Fin j → Fin count with Profile.histogram w = p,
        ∏ i, (term (w i)).value (table (w i)) (Profile.externalBlock x i)

/-- The existential shortening condition, including the positive width and the lower
bound of two on the number of directions. -/
def HasProfileShortening (K : Type*) [Field K] : Prop :=
  ∃ D ≥ 2, ∃ m > 0, Nonempty (ProfileShortening K D m)

/-- The canonical histogram construction gives all the witnesses of Definition 3.1. -/
theorem PaidIdentity.profileShortening (e : PaidIdentity K D m) (hD : 0 < D) (hm : 0 < m) :
    Nonempty (ProfileShortening K D m) := by
  obtain ⟨ν, hν, hcost⟩ := e.profile_uniform_saving hD hm
  let first : Fin D × Bool := (⟨0,hD⟩,false)
  refine ⟨⟨e.count, e.net, e.table, e.placed, e.identity, ν, hν, ?_⟩⟩
  intro j _ p hp
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hp
  have hs : ∑ a, Profile.histogram w a = j := by
    simpa using (Profile.cableWidth w rfl (fun _ => 1)).symm
  exact ⟨e.profile j _, e.profileTables j _ first, e.profile_placedAt j _, hcost j _ hs,
    e.profile_value j _ first⟩

/-- A polynomial number of exact terms with the stated per-copy saving produces a
paid identity at a positive multiple of the width. This uses the rounded binary
selector cost even for terms realized by unrelated configurations. -/
theorem paidIdentity_of_polynomial_sums {A : ℕ} {ν : ℝ} (hD : 0 < D) (hm : 0 < m) (hν : 0 < ν)
    (powers : ∀ j > 0, ∃ B ≤ (j+1)^A,
      ∃ N : Fin B → Network D (Fin D × Bool) (fun _ => j*m), ∃ T : ∀ a, (N a).Tables K,
      (∀ a, (N a).PlacedAt antipodalPosition) ∧
      (∀ a, (N a).cost ≤ (1-ν)*(2*D*m*j)) ∧
      ∀ x, antipodalTensor K D (j*m) x = ∑ a, (N a).value (T a) x) :
    ∃ j > 0, Nonempty (PaidIdentity K D (j*m)) := by
  let w : ℝ := (1-ν)*(2*D*m)
  have hsave : w + 2*D*Real.logb 2 1 < 2*D*m := by
    have hpos : 0 < 2 * (D : ℝ) * m := by positivity
    simp only [Real.logb_one, mul_zero, add_zero, w]
    nlinarith only [mul_pos hν hpos]
  obtain ⟨j,hj,hsel⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (eventually_selector_strict_saving D m 1 A w (by decide) (by simpa using hsave))).exists
  obtain ⟨B,hB,N,T,hp,hc,he⟩ := powers j hj
  refine ⟨j,hj,⟨⟨B,N,T,hp,he,j*w,?_,?_⟩⟩⟩
  · intro a
    exact (hc a).trans_eq (by dsimp [w]; ring)
  · have h := hsel B (by simpa only [one_pow, mul_one] using hB)
    push_cast
    linarith only [h]

/-- The ordered histogram identities sum to a polynomial-size exact network sum.
Reindexing these profiles by a finite ordinal introduces no extra summands. -/
theorem ProfileShortening.paidAtMultiple (s : ProfileShortening K D m) (hD : 0 < D) (hm : 0 < m) :
    ∃ j > 0, Nonempty (PaidIdentity K D (j*m)) := by
  classical
  apply paidIdentity_of_polynomial_sums (A := s.count) hD hm s.saving_pos
  intro j hj
  let P := Profile.profiles s.count j
  choose N T hp hc hv using fun p : ↥P => s.realization j hj p.val p.property
  let e := (Fintype.equivFin ↥P).symm
  refine ⟨Fintype.card ↥P, ?_, N ∘ e, fun i => T (e i), fun i => hp (e i), fun i => hc (e i), ?_⟩
  · simpa only [P, Fintype.card_coe] using Profile.profile_count s.count j
  · intro x
    change antipodalTensor K D (j*m) x = ∑ i, (N (e i)).value (T (e i)) x
    rw [e.sum_comp (fun p => (N p).value (T p) x)]
    simp_rw [hv]
    rw [Finset.sum_coe_sort P (fun p => ∑ w : Fin j → Fin s.count with Profile.histogram w = p,
      ∏ i, (s.term (w i)).value (s.table (w i)) (Profile.externalBlock x i))]
    change _ = ∑ p ∈ Finset.univ.image (@Profile.histogram s.count j),
      ∑ w : Fin j → Fin s.count with Profile.histogram w = p,
        ∏ i, (s.term (w i)).value (s.table (w i)) (Profile.externalBlock x i)
    rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi),
      antipodalTensor_bundle]
    simp_rw [s.identity, Fintype.prod_sum]
    rfl

/-- Existence is unchanged on replacing an arbitrary histogram shortening by a paid
identity and its canonical fixed wiring, with a possible positive rescaling of width. -/
theorem hasProfileShortening_iff_paid (K : Type*) [Field K] :
    HasProfileShortening K ↔ ∃ D ≥ 2, ∃ m > 0, Nonempty (PaidIdentity K D m) := by
  constructor
  · rintro ⟨D,hD,m,hm,⟨s⟩⟩
    obtain ⟨j,hj,h⟩ := s.paidAtMultiple (by omega) hm
    exact ⟨D,hD,j*m,Nat.mul_pos hj hm,h⟩
  · rintro ⟨D,hD,m,hm,⟨e⟩⟩
    exact ⟨D,hD,m,hm,e.profileShortening (by omega) hm⟩

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankBoxLayout
section
/-! # Consecutive incident cable words at a paid-term site

The incident internal cables and terminal feeders each supply a consecutive word
with a fixed one-copy width. Their widths may differ. A single affine port per
one-copy lane reads all copies from this layout. The local staging array follows
the last input bit, including at sites with no copies or no lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBox

open CellSparse Crossing Crossing.CellBox
open scoped Classical

/-- Incident cable bundles of one local tensor, including its terminal feeders. -/
abbrev Bundle {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (v : N.Site) :=
  {u : N.Edge // N.src u = v ∨ N.dst u = v} ⊕ {u : P // N.attach u = v}

def bundleWidth {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (v : N.Site) : Bundle N v → ℕ := Sum.elim (fun u => N.width u.val) (fun u => bits u.val)

/-- Fixed one-copy widths in the public site's cable order. -/
noncomputable def widths {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (v : N.Site) (r : Fin (Fintype.card (Bundle N v))) : ℕ :=
  bundleWidth N v ((Fintype.equivFin (Bundle N v)).symm r)

/-- One-copy lane order in the staged private box. -/
noncomputable def laneOrder {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (v : N.Site) : Lane N v ≃ Fin (∑ r, widths N v r) :=
  ((Equiv.sumSigmaDistrib (fun r : Bundle N v => Fin (bundleWidth N v r))).symm.trans
    (Equiv.sigmaCongrLeft' (Fintype.equivFin (Bundle N v)))).trans finSigmaFinEquiv

variable {n : ℕ} (w : Fin n → ℕ)

/-- Fixed one-copy offset of a bundle, before scaling by the histogram multiplicity. -/
def start (r : Fin n) : ℕ := ∑ t : Fin r.val, w (Fin.castLE r.isLt.le t)

/-- Position of one one-copy lane within the concatenated input cables. -/
def src (copies : ℕ) (k : Fin (∑ r, w r)) : Port :=
  let b := (finSigmaFinEquiv (n := w)).symm k
  ⟨copies * start w b.1 + b.2.val, w b.1, 1⟩

private def inputSlot (copies : ℕ) (i : Fin copies) (k : Fin (∑ r, w r)) :
    Fin (∑ r, copies*w r) :=
  let b := (finSigmaFinEquiv (n := w)).symm k
  finSigmaFinEquiv ⟨b.1,finProdFinEquiv (i,b.2)⟩

private theorem slot_addr {copies : ℕ} (i : Fin copies) (k : Fin (∑ r, w r)) :
    (inputSlot w copies i k).val = (src w copies k).atBit i.val 0 := by
  simp only [inputSlot,finSigmaFinEquiv_apply,src,Port.atBit,start,Finset.mul_sum,
    finProdFinEquiv_apply_val,zero_mul,add_zero]
  ac_rfl

/-- Each source read fits strictly before the start of staging. -/
theorem src_lt {copies : ℕ} (i : Fin copies) (k : Fin (∑ r, w r)) :
    (src w copies k).atBit i.val 0 < copies * ∑ r, w r := by
  simpa only [← slot_addr,Finset.mul_sum] using (inputSlot w copies i k).isLt

/-- Input-cable storage of the stipulated copy and lane data, in cable-major order. -/
def inputBank {copies : ℕ} (data : Fin copies → Fin (∑ r, w r) → Bool) (t : ℕ) : Bool :=
  if h : t < ∑ r, copies*w r then
    let b := (finSigmaFinEquiv (n := fun r => copies*w r)).symm ⟨t,h⟩
    let l := (finProdFinEquiv (m := copies) (n := w b.1)).symm b.2
    data l.1 (finSigmaFinEquiv ⟨b.1,l.2⟩)
  else false

set_option backward.isDefEq.respectTransparency false in
/-- Each public affine source port reads precisely its copy and lane. -/
theorem inputBank_read {copies : ℕ} (data : Fin copies → Fin (∑ r, w r) → Bool)
    (i : Fin copies) (k : Fin (∑ r, w r)) :
    inputBank w data ((src w copies k).atBit i.val 0) = data i k := by
  rw [← slot_addr, inputBank, dite_eq_left (inputSlot w copies i k).isLt]
  let b := (finSigmaFinEquiv (n := w)).symm k
  let x : Σ r, Fin (copies*w r) := ⟨b.1,finProdFinEquiv (i,b.2)⟩
  have hx := (finSigmaFinEquiv (n := fun r => copies*w r)).symm_apply_apply x
  have hi := (finProdFinEquiv (m := copies) (n := w b.1)).symm_apply_apply (i,b.2)
  simp only [Fin.eta]
  change data (finProdFinEquiv.symm ((finSigmaFinEquiv.symm (finSigmaFinEquiv x)).2)).1
    (finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm (finSigmaFinEquiv x)).1,
      (finProdFinEquiv.symm ((finSigmaFinEquiv.symm (finSigmaFinEquiv x)).2)).2⟩) = _
  rw [hx]
  change data (finProdFinEquiv.symm (finProdFinEquiv (i,b.2))).1
    (finSigmaFinEquiv ⟨b.1,(finProdFinEquiv.symm (finProdFinEquiv (i,b.2))).2⟩) = _
  rw [hi]
  exact congrArg (data i) ((finSigmaFinEquiv (n := w)).apply_symm_apply k)

set_option backward.isDefEq.respectTransparency false in
/-- Every bit in the input storage is some source bit, even with zero-width bundles. -/
theorem src_cover {copies t : ℕ} (ht : t < copies * ∑ r, w r) :
    ∃ (i : Fin copies) (k : Fin (∑ r, w r)), (src w copies k).atBit i.val 0 = t := by
  rw [Finset.mul_sum] at ht
  obtain ⟨⟨r,b⟩,hb⟩ := (finSigmaFinEquiv (n := fun r => copies*w r)).surjective (⟨t,ht⟩ : Fin _)
  obtain ⟨⟨i,l⟩,rfl⟩ := finProdFinEquiv.surjective b
  refine ⟨i, finSigmaFinEquiv ⟨r,l⟩, ?_⟩
  rw [← slot_addr]
  unfold inputSlot
  rw [(finSigmaFinEquiv (n := w)).symm_apply_apply ⟨r,l⟩]
  exact congrArg Fin.val hb

end Packing.PaidBox

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingGadgetReduction
section
/-!
# Joint reduction of the shortening and auxiliary gadget tables

The diagonal uses one residue field for both the shortening and the cube
identities. A single tuple of their local entries ensures that every
integral relation involving any of those entries is preserved.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.PaidIdentity

open MvPolynomial
open scoped Classical
variable {D m : ℕ} {K : Type*} [Field K] {ι : Type} [Fintype ι]

/-- Transport the shortening when it occupies a block of a larger tuple whose
integral relations survive specialization. -/
noncomputable def specializeWith {L : Type*} [Field L] (e : PaidIdentity K D m)
    (aux : ι → K) (y : e.Entry ⊕ ι → L)
    (h : ∀ q : MvPolynomial (e.Entry ⊕ ι) ℤ,
      eval₂Hom (Int.castRingHom K) (Sum.elim e.entry aux) q = 0 →
      eval₂Hom (Int.castRingHom L) y q = 0) : PaidIdentity L D m := by
  apply e.specialize (y ∘ Sum.inl)
  intro q hq
  have haux := h (rename (Sum.inl : e.Entry → e.Entry ⊕ ι) q)
  simpa [eval₂Hom_rename, Function.comp_def, hq] using haux

/-- For a fixed prime characteristic all fixed auxiliary constants and the
actual shortening are realized together over a single finite field. -/
theorem finiteFieldWith (e : PaidIdentity K D m) (aux : ι → K)
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : e.Entry ⊕ ι → E),
      Nonempty (PaidIdentity E D m) ∧ ∀ q : MvPolynomial (e.Entry ⊕ ι) ℤ,
        eval₂Hom (Int.castRingHom K) (Sum.elim e.entry aux) q = 0 →
          eval₂Hom (Int.castRingHom E) y q = 0 := by
  obtain ⟨E, _, _, _, y, hy, _⟩ := Specialization.exists_finiteField_realization K p (Fact.out : p.Prime)
    (Sum.elim e.entry aux) ∅ (by simp)
  exact ⟨E, inferInstance, inferInstance, inferInstance, y, ⟨e.specializeWith aux y hy⟩, hy⟩

/-- Outside a single finite set of rational primes, the shortening and all
fixed auxiliary gadgets admit a common good reduction of bounded extension degree. -/
theorem goodReductionWith [CharZero K] (e : PaidIdentity K D m) (aux : ι → K) :
    ∃ (d : ℤ) (B : ℕ), d ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ d →
      ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : e.Entry ⊕ ι → E),
        Nat.card E ≤ p ^ B ∧ Nonempty (PaidIdentity E D m) ∧
          ∀ q : MvPolynomial (e.Entry ⊕ ι) ℤ,
            eval₂Hom (Int.castRingHom K) (Sum.elim e.entry aux) q = 0 →
              eval₂Hom (Int.castRingHom E) y q = 0 := by
  obtain ⟨d, B, hd, h⟩ := Specialization.exists_fixed_constants_reduction K (Sum.elim e.entry aux)
    ∅ (by simp)
  refine ⟨d, B, hd, ?_⟩
  intro p hp hpd
  obtain ⟨E, _, _, _, y, hcard, hy, _⟩ := h p hp hpd
  exact ⟨E, inferInstance, inferInstance, inferInstance, y, hcard, ⟨e.specializeWith aux y hy⟩, hy⟩

end Crossing.PaidIdentity

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenNetworkBundle
section
/-!
# Inserting a paid crossing at a matched group of cable intervals

At every axis, the chosen old cable intervals contain exactly one terminal
word's worth of bits. Their public order is used at both ends. The wiring below
reads these words at the physical histogram network's terminals, then sews
one hook to each retained old slot. The reversal flag can vary per cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}

/-- A matched group, with a common public order for the bits on both ends of each axis. -/
structure Bundle (N : Network D P bits) (S : Finset N.Edge) (w : ℕ) where
  /-- The canonical crossing direction of a matched interval. -/
  axis : ↥S → Fin D
  /-- Whether the source endpoint hooks to the positive terminal. -/
  positive : ↥S → Bool
  /-- Public concatenation order on all matched interval bits of a direction. -/
  order : ∀ d, (Σ e : {e : ↥S // axis e = d}, Fin (N.width e.val.val)) ≃ Fin w

namespace Bundle

variable {S : Finset N.Edge} {w : ℕ} (b : Bundle N S w)

/-- Canonical terminal to which each old slot is connected. -/
def terminal : N.CutPorts S → Fin D × Bool :=
  Sum.elim (fun e => (b.axis e, b.positive e)) (fun e => (b.axis e, !b.positive e))

def locatePart (p : Fin D × Bool) (t : Σ e : {e : ↥S // b.axis e = p.1}, Fin (N.width e.val.val)) :
    Σ q : {q : N.CutPorts S // b.terminal q = p}, Fin (N.cutWidths S q.val) := by
  let e := t.1.val
  have hd : b.axis e = p.1 := t.1.property
  by_cases h : b.positive e = p.2
  · exact ⟨⟨.inl e, Prod.ext hd h⟩, t.2⟩
  · have hn : (!b.positive e) = p.2 := by
      cases he : b.positive e <;> cases hp : p.2 <;> simp_all
    exact ⟨⟨.inr e, Prod.ext hd hn⟩, t.2⟩

/-- Locate a particular bit at a canonical terminal among its incident old slots. -/
def locate (p : Fin D × Bool) (k : Fin w) :
    Σ q : {q : N.CutPorts S // b.terminal q = p}, Fin (N.cutWidths S q.val) :=
  b.locatePart p ((b.order p.1).symm k)

/-- Gather old interval words into the ordered words read by the histogram network. -/
def gather (s : Ports (N.cutWidths S)) (p : Fin D × Bool) (k : Fin w) : Bool :=
  let loc := b.locate p k
  s loc.1.val loc.2

/-- Reading the common ordinal at a terminal retrieves the correctly oriented old slot. -/
theorem gather_order (s : Ports (N.cutWidths S)) (e : ↥S) (k : Fin (N.width e.val))
    (side : Bool) :
    b.gather s (b.axis e, side) (b.order (b.axis e) ⟨⟨e, rfl⟩, k⟩) =
      if b.positive e = side then s (.inl e) k else s (.inr e) k := by
  let t : Σ u : {u : ↥S // b.axis u = b.axis e}, Fin (N.width u.val.val) := ⟨⟨e,rfl⟩, k⟩
  let read := fun z : Σ u : {u : ↥S // b.axis u = b.axis e}, Fin (N.width u.val.val) =>
    let loc := b.locatePart (b.axis e, side) z
    s loc.1.val loc.2
  change read ((b.order (b.axis e)).symm ((b.order (b.axis e)) t)) = _
  refine (congrArg read ((b.order (b.axis e)).symm_apply_apply t)).trans ?_
  let readSlot := fun z : Σ q : {q : N.CutPorts S // b.terminal q = (b.axis e, side)},
        Fin (N.cutWidths S q.val) => s z.1.val z.2
  by_cases hs : b.positive e = side
  · rw [ite_eq_left hs]
    have hloc : b.locatePart (b.axis e, side) t = ⟨⟨.inl e, Prod.ext rfl hs⟩, k⟩ := by
      simp [locatePart, t, hs]
    exact congrArg readSlot hloc
  · rw [ite_eq_right hs]
    have hn : (!b.positive e) = side := by cases he : b.positive e <;> cases side <;> simp_all
    have hloc : b.locatePart (b.axis e, side) t = ⟨⟨.inr e, Prod.ext rfl hn⟩, k⟩ := by
      simp [locatePart, t, hs]
    exact congrArg readSlot hloc

/-- Equality of the gathered antipodal words tests exactly the joint equality
on all cut ends, irrespective of the orientation of their intervals. -/
theorem cutEquality_gather {K : Type*} [Field K] (s : Ports (N.cutWidths S)) :
    N.cutEquality S s = antipodalTensor K D w (b.gather s) := by
  have hiff : ((fun e : ↥S => s (.inl e)) = fun e : ↥S => s (.inr e)) ↔
      ∀ i : Fin D, b.gather s (i, false) = b.gather s (i, true) := by
    constructor
    · intro h i
      funext k
      obtain ⟨⟨⟨e, he⟩, t⟩, rfl⟩ := (b.order i).surjective k
      subst i
      have hbit := congrFun (congrFun h e) t
      simp only [gather_order]
      cases b.positive e
      · simpa using hbit
      · simpa using hbit.symm
    · intro h
      funext e k
      have hbit := congrFun (h (b.axis e)) (b.order (b.axis e) ⟨⟨e,rfl⟩, k⟩)
      have eq := (b.gather_order s e k false).symm.trans
        (hbit.trans (b.gather_order s e k true))
      cases he : b.positive e
      · simpa [he] using eq
      · simpa [he] using eq.symm
  unfold Network.cutEquality antipodalTensor
  by_cases h : ∀ i : Fin D, b.gather s (i, false) = b.gather s (i, true)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Give every selected old slot its own port at the corresponding physical
terminal of the profile network. All its internal edges and tables stay local. -/
def expose (G : Network D (Fin D × Bool) (fun _ => w)) : Network D (N.CutPorts S) (N.cutWidths S) where
  Site := G.Site
  Edge := G.Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := G.src
  dst := G.dst
  width := G.width
  attach := G.attach ∘ b.terminal
  position := G.position
  in_ball := G.in_ball

/-- The terminal table concatenates the words at its attached slots. -/
def exposeTables {K : Type*} (G : Network D (Fin D × Bool) (fun _ => w))
    (table : G.Tables K) : (b.expose G).Tables K := fun v a x =>
  table v a (fun p k =>
    let z := b.locate p.val k
    x ⟨z.1.val, (congrArg G.attach z.1.property).trans p.property⟩ z.2)

/-- Gathering changes only the numbering of the free bits. -/
theorem value_expose {K : Type*} [CommSemiring K] (G : Network D (Fin D × Bool) (fun _ => w))
    (table : G.Tables K) (s : Ports (N.cutWidths S)) :
    (b.expose G).value (b.exposeTables G table) s = G.value table (b.gather s) := rfl

end Bundle

/-- The actual paid identity of Definition 3.1 produces a pack replacement.
Only attained histograms are included, once each. -/
noncomputable def paidReplacement {K : Type*} [Field K] {m j : ℕ} (p : Pack D P bits K)
    (e : PaidIdentity K D m) (first : Fin D × Bool) (S : Finset p.layout.Edge)
    (b : Bundle p.layout S (j*m)) : Replacement p := by
  let H := Finset.univ.image (@Profile.histogram e.count j)
  let index := (Fintype.equivFin ↥H).symm
  exact {
    cables := S
    count := Fintype.card ↥H
    profile := fun i => b.expose (e.profile j (index i).val)
    entry := fun i => b.exposeTables _ (e.profileTables j (index i).val first)
    joint := fun s => by
      rw [b.cutEquality_gather]
      simp only [Bundle.value_expose]
      rw [index.sum_comp (fun h => (e.profile j h.val).value (e.profileTables j h.val first)
        (b.gather s))]
      exact (e.profile_sum j first (b.gather s)).symm.trans (Finset.sum_coe_sort H _).symm }

/-- Every matched group of intervals can be replaced in any pack, with no
algebraic hypothesis beyond the paid crossing identity itself. -/
theorem paidReplacement_sum {K : Type*} [Field K] {m j : ℕ} (p : Pack D P bits K)
    (e : PaidIdentity K D m) (first : Fin D × Bool) (S : Finset p.layout.Edge)
    (b : Bundle p.layout S (j*m)) (x : Ports bits) :
    p.tensor x = ∑ i, ((paidReplacement p e first S b).branch i).tensor x :=
  (paidReplacement p e first S b).sum_branches x

end Shortening

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P014
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.CoverHeckeDensity
section


/-!
# Density of the group generated by the quaternion lattice and the elliptic motion

Conjugating small rotations by growing powers of the diagonal lattice element
gives all upper shears as limits. A quarter-turn gives the lower shears, and
elementary elimination then generates the entire real special linear group.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix Set Filter Real
open scoped Matrix Topology

/-- A determinant-one diagonal matrix. -/
noncomputable def dilation (a : ℝ) (ha : a ≠ 0) : SL :=
  ⟨!![a,0;0,a⁻¹], by simp [det_fin_two, ha]⟩

/-- The upper shear with off-diagonal coefficient `a`. -/
noncomputable def upper (a : ℝ) : SL := ⟨!![1,a;0,1], by simp [det_fin_two]⟩

/-- The lower shear with off-diagonal coefficient `a`. -/
noncomputable def lower (a : ℝ) : SL := ⟨!![1,0;a,1], by simp [det_fin_two]⟩

private theorem dilation_mul (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    dilation (a*b) (mul_ne_zero ha hb) = dilation a ha * dilation b hb := by
  apply Subtype.ext
  change (dilation (a*b) _ : Mat) = (dilation a ha : Mat) * (dilation b hb : Mat)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dilation, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem dilation_pow (a : ℝ) (ha : a ≠ 0) (n : ℕ) :
    (dilation a ha)^n = dilation (a^n) (pow_ne_zero n ha) := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [dilation]
  | succ n ih =>
    rw [pow_succ,ih,← dilation_mul]
    congr 1

private theorem dilation_inv (a : ℝ) (ha : a ≠ 0) :
    (dilation a ha)⁻¹ = dilation a⁻¹ (inv_ne_zero ha) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← dilation_mul]
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [dilation,ha]

/-- The expanding diagonal element `(3+2i)^3 = 99+70i` belongs to the base lattice. -/
theorem dilation_mem_gamma : dilation (99+70*√2) (by positivity) ∈ (gammaSL 1).range := by
  let x : Order := ⟨99,70,0,0⟩
  have hx : norm x = 1 := by norm_num [x,norm]
  let u := normUnit x hx
  have hu : u ∈ gamma 1 :=
    ⟨hx, ⟨14,10,0,0⟩, by change (⟨99,70,0,0⟩ : Order) = atDepth 1 ⟨14,10,0,0⟩; ext <;> decide⟩
  refine ⟨⟨u,hu⟩, ?_⟩
  apply Subtype.ext
  change split x = _
  have h : √(2:ℝ)^2 = 2 := sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;> simp [split,x,dilation]
  · ring
  · apply eq_inv_of_mul_eq_one_left
    nlinarith

private theorem dilation_rotation (a t : ℝ) (ha : a ≠ 0) :
    ((dilation a ha * rotation t * (dilation a ha)⁻¹ : SL) : Mat) =
      !![cos t, a^2 * √3 * sin t; -(a⁻¹)^2 * sin t / √3, cos t] := by
  rw [dilation_inv]
  change (dilation a ha : Mat) * (rotation t : Mat) * (dilation a⁻¹ _ : Mat) = _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dilation, rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp

/-- Conjugates of rotations by powers of any expanding dilation approximate every upper shear. -/
theorem upper_mem_of_dilation {H : Subgroup SL} (hc : IsClosed (H : Set SL))
    (hr : ∀ t, rotation t ∈ H) (a : ℝ) (ha : 1 < a)
    (hA : dilation a (by linarith) ∈ H) (b : ℝ) : upper b ∈ H := by
  have hpos : 0 < a := by linarith
  have hn := hpos.ne'
  let d (n : ℕ) := (a^n)⁻¹
  have hd : Tendsto d atTop (𝓝 0) := by
    simp only [d, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hpos.le) ((inv_lt_one₀ hpos).mpr ha)
  let s (n : ℕ) := b / √3 * (d n)^2
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa [s] using (hd.pow 2).const_mul (b/√3)
  let θ (n : ℕ) := arcsin (s n)
  have ht : Tendsto θ atTop (𝓝 0) := by simpa [θ,Function.comp_def] using continuous_arcsin.continuousAt.tendsto.comp hs
  have hsin : ∀ᶠ n in atTop, sin (θ n) = s n := by
    filter_upwards [hs.eventually (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))] with n h
    exact sin_arcsin h.1.le h.2.le
  let v (n : ℕ) := (dilation a hn)^n * rotation (θ n) * ((dilation a hn)^n)⁻¹
  have hv (n : ℕ) : v n ∈ H := H.mul_mem (H.mul_mem (H.pow_mem hA n) (hr _)) (H.inv_mem (H.pow_mem hA n))
  refine hc.mem_of_tendsto (b := atTop) (f := v) ?_ (Eventually.of_forall hv)
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr; intro i
  apply tendsto_pi_nhds.mpr; intro j
  simp only [v, dilation_pow, dilation_rotation]
  have coslim : Tendsto (fun n => cos (θ n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using continuous_cos.continuousAt.tendsto.comp ht
  have sinlim : Tendsto (fun n => sin (θ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using continuous_sin.continuousAt.tendsto.comp ht
  fin_cases i <;> fin_cases j <;> simp [upper]
  · exact coslim
  · apply (tendsto_const_nhds (x := b)).congr'
    filter_upwards [hsin] with n h
    simp [h,s,d]; field_simp
  · simpa [d] using (((hd.pow 2).neg.mul sinlim).div_const (√3))
  · exact coslim

/-- A quarter-turn converts upper shears into lower ones. -/
theorem lower_mem_of_rotations {H : Subgroup SL} (hr : ∀ t, rotation t ∈ H)
    (hu : ∀ x, upper x ∈ H) (x : ℝ) : lower x ∈ H := by
  have h : √(3:ℝ) ≠ 0 := by positivity
  have he : rotation (π/2) * upper (-3*x) * rotation (-(π/2)) = lower x := by
    apply Subtype.ext
    change (rotation _ : Mat) * (upper _ : Mat) * (rotation _ : Mat) = (lower x : Mat)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotation, upper, lower, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [← he]; exact H.mul_mem (H.mul_mem (hr _) (hu _)) (hr _)

private theorem mem_of_nonzero_entry (H : Subgroup SL) (hu : ∀ x, upper x ∈ H)
    (hl : ∀ x, lower x ∈ H) (A : SL) (hc : A 1 0 ≠ 0) : A ∈ H := by
  have hdet := A.property
  rw [Matrix.det_fin_two] at hdet
  have he : upper ((A 0 0 - 1) / A 1 0) * lower (A 1 0) * upper ((A 1 1 - 1) / A 1 0) = A := by
    apply Subtype.ext
    change (upper _ : Mat) * (lower _ : Mat) * (upper _ : Mat) = (A : Mat)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [upper, lower, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> linarith
  rw [← he]; exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)

/-- The two one-parameter shear families generate every determinant-one real matrix. -/
theorem eq_top_of_shears (H : Subgroup SL) (hu : ∀ x, upper x ∈ H) (hl : ∀ x, lower x ∈ H) :
    H = ⊤ := by
  apply eq_top_iff.mpr; intro A _
  by_cases h : A 1 0 = 0
  · have had := A.property
    rw [Matrix.det_fin_two] at had
    change A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 at had
    rw [h,mul_zero,sub_zero] at had
    have ha : A 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one had
    have hg : (lower 1 * A) 1 0 ≠ 0 := by
      change ((lower 1 : Mat) * (A : Mat)) 1 0 ≠ 0
      simpa [lower,Matrix.mul_apply,Fin.sum_univ_two,h] using ha
    exact (H.mul_mem_cancel_left (hl 1)).mp (mem_of_nonzero_entry H hu hl _ hg)
  · exact mem_of_nonzero_entry H hu hl A h

/-- The subgroup generated by the base congruence lattice and the paper's elliptic
quaternion is dense in the real frame group. -/
theorem dense_generated : Dense (Subgroup.closure (insert elliptic ((gammaSL 1).range : Set SL)) : Set SL) := by
  let H := Subgroup.closure (insert elliptic ((gammaSL 1).range : Set SL))
  let K := H.topologicalClosure
  have hc : IsClosed (K : Set SL) := H.isClosed_topologicalClosure
  have hz : elliptic ∈ K := H.le_topologicalClosure (Subgroup.subset_closure (mem_insert _ _))
  have ha : dilation (99+70*√2) (by positivity) ∈ K :=
    H.le_topologicalClosure (Subgroup.subset_closure (mem_insert_of_mem _ dilation_mem_gamma))
  have hr := all_rotation_mem hc hz
  have hu := upper_mem_of_dilation hc hr _ (by linarith [sqrt_nonneg (2:ℝ)] : (1:ℝ) < 99+70*√2) ha
  have hk := eq_top_of_shears K hu (lower_mem_of_rotations hr hu)
  change Dense (H : Set SL)
  rw [dense_iff_closure_eq]
  change (K : Set SL) = univ
  rw [hk]; rfl

/-- The quaternion and the congruence lattice generate a dense subgroup of the
actual projective frame group `PSL₂(ℝ)`. -/
theorem dense_projective :
    let proj : SL →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ :=
      QuotientGroup.mk' (Subgroup.center SL)
    Dense (Subgroup.closure (insert (proj elliptic) (((gammaSL 1).range.map proj) : Set _)) :
      Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ)) := by
  intro proj
  have hr : Function.Surjective proj := QuotientGroup.mk_surjective
  have hc : Continuous proj := QuotientGroup.continuous_mk
  have hd := hr.denseRange.dense_image hc dense_generated
  change Dense (((Subgroup.closure (insert elliptic ((gammaSL 1).range : Set SL))).map proj) :
    Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ)) at hd
  rwa [MonoidHom.map_closure, image_insert_eq] at hd

end Cover.Frame

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0071x5a
section


-- SOURCE OAI.Computability.BorderVNP.ResidueFourierEntry
section
/-!
# Evaluating the matrix-entry interpolation summands

For the specific product in (10.3), a grid summand only evaluates the input chart
equations, monomials, and powers in a finite field. The extraction includes the
zero case when the requested exponent falls outside the shifted interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open ResidueBox
open scoped BigOperators Classical

variable {σ ι E K : Type*} [Fintype σ] [Fintype ι] [Field E] [Field K]

private def gridCharacter (x : Option σ → Kˣ) : Multiplicative (Exponent σ) →* K where
  toFun a := monomialValue x a.toAdd
  map_one' := by simp [monomialValue]
  map_mul' a b := by
    change (∏ i, (x i : K) ^ (a.toAdd i + b.toAdd i)) = _
    simp only [zpow_add₀ (Units.ne_zero _), Finset.prod_mul_distrib]
    rfl

private noncomputable def gridHom (φ : E →+* K) (x : Option σ → Kˣ) : Laurent σ E →+* K :=
  AddMonoidAlgebra.liftNCRingHom φ (gridCharacter x) fun _ _ => Commute.all _ _

private theorem gridHom_toLaurent (φ : E →+* K) (x : Option σ → Kˣ) :
    (gridHom φ x).comp toLaurent = MvPolynomial.eval₂Hom φ (fun i => (x i : K)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [MvPolynomial.eval₂Hom_C]
    change gridHom φ x (AddMonoidAlgebra.mapDomain (polynomialExponents _) (.single 0 c)) = φ c
    simp [gridHom, gridCharacter, monomialValue]
  · intro k
    rw [MvPolynomial.eval₂Hom_X']
    change gridHom φ x (AddMonoidAlgebra.mapDomain (polynomialExponents _)
      (.single (Finsupp.single k 1) 1)) = (x k : K)
    simp only [AddMonoidAlgebra.mapDomain_single, gridHom, AddMonoidAlgebra.liftNCRingHom_single,
      map_one, one_mul, gridCharacter, MonoidHom.coe_mk, OneHom.coe_mk, monomialValue,
      polynomialExponents, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toAdd_ofAdd]
    rw [Finset.prod_eq_single k]
    · simp
    · intro j _ hj
      simp [Finsupp.single_eq_of_ne hj]
    · simp

/-- Evaluation of the source product by evaluating its chart factors separately. -/
theorem gridValue_source_product (φ : E →+* K) (x : Option σ → Kˣ) (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (e : Exponent σ) (b : E) :
    gridValue φ (AddMonoidAlgebra.single e b * equationProduct q g).coeff x =
      (φ b * monomialValue x e) * ∏ k, (MvPolynomial.eval₂ φ (fun i => (x i : K)) (g k)) ^
        (q - 1) := by
  change gridHom φ x (AddMonoidAlgebra.single e b * toLaurent (∏ k, g k ^ (q - 1))) = _
  rw [map_mul, ← RingHom.comp_apply, gridHom_toLaurent, map_prod]
  simp only [map_pow, gridHom, AddMonoidAlgebra.liftNCRingHom_single, gridCharacter,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rfl

/-- Membership in the exact interval where the unextracted coefficient may be nonzero. -/
def inShiftedBox (e j : Exponent σ) (width : ℕ) : Prop :=
  ∀ i, e i ≤ j i ∧ j i ≤ e i + width

variable [Fintype K]

/-- The actual §10.2 coefficient reader. The tests use the identity as inverse Frobenius
when the extraction power is a power of the coefficient-field cardinality. -/
theorem entry_on_grid (φ : E →+* K) (q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
    (a b : E) (e μ k : Exponent σ)
    (hwidth : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) :
    let j := sourceIndex q (k - μ)
    let width := (q - 1) * ∑ t, (g t).totalDegree
    φ ((rowPolynomial q hq g (RingHom.id E) a b e μ).coeff k) =
      if inShiftedBox e j width then
        φ a * (((Fintype.card Kˣ : K) ^ Fintype.card (Option σ))⁻¹ *
          ∑ x : Option σ → Kˣ, ((φ b * monomialValue x e) *
            ∏ t, (MvPolynomial.eval₂ φ (fun i => (x i : K)) (g t)) ^ (q - 1)) *
            monomialValue x (-j))
      else 0 := by
  classical
  dsimp only
  let V := AddMonoidAlgebra.single e b * equationProduct q g
  let j := sourceIndex q (k - μ)
  let w := (q - 1) * ∑ t, (g t).totalDegree
  have bounds (s : Exponent σ) (hs : s ∈ V.coeff.support) : inShiftedBox e s w := by
    obtain ⟨f, hf, h⟩ := before_extraction_bounds q g (.single e b) hs
    have : f = e := Finset.mem_singleton.mp (Finsupp.support_single_subset hf)
    rw [this] at h
    exact h
  rw [rowPolynomial_coeff, RingHom.id_apply, map_mul]
  change φ a * φ (V.coeff j) = if inShiftedBox e j w then _ else 0
  by_cases hj : inShiftedBox e j w
  · rw [ite_eq_left hj, coefficient_on_box φ V.coeff j e w hwidth hj bounds]
    simp_rw [V, gridValue_source_product]
    congr 2
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro x _
    rfl
  · have hzero : V.coeff j = 0 :=
      Finsupp.notMem_support_iff.mp fun h => hj (bounds j h)
    rw [ite_eq_right hj, hzero, map_zero, mul_zero]

/-- A single interpolation field inside the algebraic closure works for all translated boxes
of width at most the requested width. Its cardinality has a multiplicative upper bound. -/
theorem exists_interpolation_field (E : Type*) [Field E] [Fintype E] (width : ℕ) :
    ∃ K : IntermediateField E (AlgebraicClosure E), Finite K ∧
      width < Nat.card Kˣ ∧ Nat.card K ≤ Fintype.card E * (width + 1) := by
  obtain ⟨K, hfinite, hlarge, hsmall⟩ :=
    Branch.exists_gridExtension E (AlgebraicClosure E) (width + 1)
  refine ⟨K, hfinite, ?_, ?_⟩
  · rw [Nat.card_units]
    omega
  · simpa only [max_eq_left (Nat.le_add_left 1 width)] using hsmall

end ResidueFourier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueFourierCount
section
/-!
# Binary counting of an interpolation entry

Section 10.2 sums over canonical encodings of field elements. Invalid encodings and
zero field elements are rejected. After a prime-field linear coordinate projection,
the final binary guess realizes a prime-field weight by that many accepting paths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open ResidueBox
open scoped BigOperators Classical

variable {ι σ E K : Type*} [Fintype ι] [Fintype σ] [Field E] [Field K] [Fintype K]

/-- The local field expression contributed by a valid tuple to the coefficient reader. -/
noncomputable def pathSummand (φ : E →+* K) (q : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (a b : E) (e μ k : Exponent σ) (x : Option σ → Kˣ) : K :=
  let j := sourceIndex q (k - μ)
  if inShiftedBox e j ((q - 1) * ∑ t, (g t).totalDegree) then
    (φ a * ((Fintype.card Kˣ : K) ^ Fintype.card (Option σ))⁻¹) *
      ((φ b * monomialValue x e * ∏ t, MvPolynomial.eval₂ φ (fun i => (x i : K)) (g t) ^
        (q - 1)) * monomialValue x (-j))
  else 0

/-- The sum of the local field expressions is the embedded row coefficient. -/
theorem entry_eq_pathSum (φ : E →+* K) (q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (a b : E) (e μ k : Exponent σ)
    (hwidth : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) :
    φ ((rowPolynomial q hq g (RingHom.id E) a b e μ).coeff k) =
      ∑ x : Option σ → Kˣ, pathSummand φ q g a b e μ k x := by
  rw [entry_on_grid φ q hq g a b e μ k hwidth]
  by_cases h : inShiftedBox e (sourceIndex q (k - μ)) ((q - 1) * ∑ t, (g t).totalDegree)
  · simp only [pathSummand, h, ite_true, ← Finset.mul_sum, mul_assoc]
  · simp [pathSummand, h]

/-- A binary field word has just enough bits to represent all field elements. -/
abbrev FieldWord (K : Type*) [Fintype K] := Fin (2 ^ Nat.clog 2 (Fintype.card K))

/-- Decode a canonical field word. Out-of-range words decode to zero, which the
multiplicative-grid test rejects. -/
def decodeWord (enc : K ≃ Fin (Fintype.card K)) (w : FieldWord K) : K :=
  if h : w.val < Fintype.card K then enc.symm ⟨w.val, h⟩ else 0

private def encodeUnit (enc : K ≃ Fin (Fintype.card K)) (x : Kˣ) : FieldWord K :=
  (enc x.val).castLE (Nat.le_pow_clog (by decide) _)

private theorem decode_encode (enc : K ≃ Fin (Fintype.card K)) (x : Kˣ) :
    decodeWord enc (encodeUnit enc x) = x.val := by
  simp [decodeWord, encodeUnit]

private theorem encode_decode (enc : K ≃ Fin (Fintype.card K)) (w : FieldWord K)
    (h : decodeWord enc w ≠ 0) : encodeUnit enc (Units.mk0 _ h) = w := by
  have hlt : w.val < Fintype.card K := by
    by_contra hlt
    exact h (by simp [decodeWord, hlt])
  apply Fin.ext
  simp [encodeUnit, decodeWord, hlt]

private def encodeGrid (enc : K ≃ Fin (Fintype.card K)) : (ι → Kˣ) ↪ (ι → FieldWord K) where
  toFun x i := encodeUnit enc (x i)
  inj' := by
    intro x y he
    funext i
    apply Units.ext
    simpa only [decode_encode] using congrArg (decodeWord enc) (congrFun he i)

/-- Extend the grid summand by zero to all tuples of binary words. -/
def wordValue {R : Type*} [Zero R] (enc : K ≃ Fin (Fintype.card K))
    (f : (ι → Kˣ) → R) (w : ι → FieldWord K) : R :=
  let _ : DecidableEq K := enc.decidableEq
  let _ : Decidable (∀ i, decodeWord enc (w i) ≠ 0) := Fintype.decidableForallFintype
  if h : ∀ i, decodeWord enc (w i) ≠ 0 then f (fun i => Units.mk0 _ (h i)) else 0

/-- Rejection of invalid or zero entries leaves each multiplicative-grid tuple exactly once. -/
theorem sum_wordValue {R : Type*} [AddCommMonoid R] (enc : K ≃ Fin (Fintype.card K))
    (f : (ι → Kˣ) → R) :
    ∑ w : ι → FieldWord K, wordValue enc f w = ∑ x : ι → Kˣ, f x := by
  classical
  let c := encodeGrid (ι := ι) enc
  have henc (x : ι → Kˣ) : wordValue enc f (c x) = f x := by
    have h (i : ι) : decodeWord enc (c x i) ≠ 0 := by
      change decodeWord enc (encodeUnit enc (x i)) ≠ 0
      rw [decode_encode]
      exact (x i).ne_zero
    rw [wordValue, dite_eq_left h]
    congr 1
    funext i
    apply Units.ext
    exact decode_encode enc (x i)
  calc
    _ = ∑ w ∈ Finset.univ.map c, wordValue enc f w := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro w _ hw
      have hn : ¬∀ i, decodeWord enc (w i) ≠ 0 := by
        intro h
        apply hw
        refine Finset.mem_map.mpr ⟨fun i => Units.mk0 _ (h i), Finset.mem_univ _, ?_⟩
        funext i
        exact encode_decode enc (w i) (h i)
      simp [wordValue, hn]
    _ = _ := by simp only [Finset.sum_map, henc]

/-- The final word guess realizes an arbitrary prime-field element by Boolean outputs. -/
theorem count_prime_weight (p : ℕ) [Fact p.Prime] (v : ZMod p) :
    (∑ y : Fin (2 ^ Nat.clog 2 p), if y.val < v.val then (1 : ZMod p) else 0) = v := by
  rw [Finset.sum_boole, ← Fintype.card_subtype (fun y : Fin (2 ^ Nat.clog 2 p) => y.val < v.val),
    Fintype.card_fin_lt_of_le ((ZMod.val_lt v).le.trans (Nat.le_pow_clog (by decide) _)),
    ZMod.natCast_zmod_val]

omit [Fintype K] in
/-- Each base-field coordinate extends to a prime-field linear map on the grid field. -/
theorem exists_coordinate_extension (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) E] [Algebra (ZMod p) K] (φ : E →ₐ[ZMod p] K)
    (π : E →ₗ[ZMod p] ZMod p) :
    ∃ π' : K →ₗ[ZMod p] ZMod p, π'.comp φ.toLinearMap = π := by
  obtain ⟨r, hr⟩ := φ.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr φ.injective)
  refine ⟨π.comp r, ?_⟩
  rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]

/-- The specified prime-field coordinate of (10.3) is the sum of the actual zero/one
outputs, using one binary word per field coordinate and one for the final threshold test. -/
theorem entry_binary_count (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]
    (φ : E →ₐ[ZMod p] K) (π : E →ₗ[ZMod p] ZMod p) (enc : K ≃ Fin (Fintype.card K)) :
    ∃ π' : K →ₗ[ZMod p] ZMod p, π'.comp φ.toLinearMap = π ∧
      ∀ (q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
        (a b : E) (e μ k : Exponent σ),
        (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ →
        π ((rowPolynomial q hq g (RingHom.id E) a b e μ).coeff k) =
          ∑ w : Option σ → FieldWord K, ∑ y : Fin (2 ^ Nat.clog 2 p),
            if y.val < (wordValue enc (fun x => π' (pathSummand φ q g a b e μ k x)) w).val
            then 1 else 0 := by
  obtain ⟨π', hπ⟩ := exists_coordinate_extension p φ π
  refine ⟨π', hπ, ?_⟩
  intro q hq g a b e μ k hwidth
  simp_rw [count_prime_weight]
  rw [← hπ, LinearMap.comp_apply]
  change π' (φ.toRingHom _) = _
  rw [entry_eq_pathSum φ.toRingHom q hq g a b e μ k hwidth, map_sum]
  convert! (sum_wordValue enc (fun x => π' (pathSummand φ q g a b e μ k x))).symm using 1 <;>
    apply Finset.sum_congr (Finset.ext fun _ => by simp) <;> intros <;> rfl

end ResidueFourier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResiduePackedGuess
section
/-!
# Power-basis limb encoding of the guessed interpolation points

A processor may guess one fixed-width binary word for each prime-field coordinate of
each grid point. It rejects out-of-range limbs and the all-zero field element. Thus
each tuple of units occurs exactly once in the sum, including when the prime is odd
and the word capacity strictly exceeds the characteristic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open Module ResidueBox
open scoped BigOperators Classical

variable {p d w : ℕ} [Fact p.Prime] {K E ι σ : Type*} [Field K] [Algebra (ZMod p) K]

/-- A fixed-width word per basis coordinate of a grid field element. -/
abbrev LimbWords (d w : ℕ) := Fin d → Fin (2 ^ w)

/-- Decode the prime-field coordinates of a guessed element in the supplied basis. -/
noncomputable def unpackScalar (B : Basis (Fin d) (ZMod p) K) (a : LimbWords d w) : K :=
  B.equivFun.symm fun j => ((a j).val : ZMod p)

/-- A valid nonzero field word has all limbs in range and at least one nonzero limb. -/
def validLimbs (p : ℕ) (a : LimbWords d w) : Prop :=
  (∀ j, (a j).val < p) ∧ ∃ j, (a j).val ≠ 0

private noncomputable def packScalar (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w)
    (a : K) : LimbWords d w :=
  fun j => ⟨(B.equivFun a j).val, (ZMod.val_lt _).trans_le hw⟩

private theorem unpack_pack (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (a : K) :
    unpackScalar B (packScalar B hw a) = a := by
  apply B.equivFun.injective
  simp [unpackScalar, packScalar]

private theorem pack_unpack (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w)
    (a : LimbWords d w) (h : ∀ j, (a j).val < p) :
    packScalar B hw (unpackScalar B a) = a := by
  funext j
  apply Fin.ext
  simp only [packScalar, unpackScalar, LinearEquiv.apply_symm_apply]
  exact ZMod.val_natCast_of_lt (h j)

private theorem valid_pack (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (a : Kˣ) :
    validLimbs p (packScalar B hw a.val) := by
  refine ⟨fun j => ZMod.val_lt _, ?_⟩
  by_contra! h
  apply a.ne_zero
  apply B.equivFun.injective
  funext j
  have := h j
  change (B.equivFun a.val j).val = 0 at this
  simpa using ((ZMod.val_eq_zero _).mp this)

theorem unpack_ne_zero (B : Basis (Fin d) (ZMod p) K) (a : LimbWords d w)
    (h : validLimbs p a) : unpackScalar B a ≠ 0 := by
  obtain ⟨j, hj⟩ := h.2
  intro hzero
  apply hj
  have e := congrFun (congrArg B.equivFun hzero) j
  simp only [unpackScalar, LinearEquiv.apply_symm_apply, map_zero, Pi.zero_apply] at e
  simpa [ZMod.val_natCast_of_lt (h.1 j)] using congrArg ZMod.val e

/-- Evaluate a grid-tuple function on packed words, returning zero on rejected encodings. -/
noncomputable def packedValue [Fintype ι] {R : Type*} [Zero R] (B : Basis (Fin d) (ZMod p) K)
    (f : (ι → Kˣ) → R) (a : ι → LimbWords d w) : R :=
  if h : ∀ i, validLimbs p (a i) then f (fun i => Units.mk0 _ (unpack_ne_zero B _ (h i))) else 0

/-- Summing over all packed word guesses is equivalent to summing over the multiplicative
grid. No bound or table indexed by the number of grid elements is involved. -/
theorem sum_packedValue [Fintype ι] [Fintype K] {R : Type*} [AddCommMonoid R]
    (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (f : (ι → Kˣ) → R) :
    ∑ a : ι → LimbWords d w, packedValue B f a = ∑ x : ι → Kˣ, f x := by
  let c : (ι → Kˣ) ↪ (ι → LimbWords d w) :=
    ⟨fun x i => packScalar B hw (x i), fun x y h => funext fun i => Units.ext <| by
      simpa only [unpack_pack] using congrArg (unpackScalar B) (congrFun h i)⟩
  have henc (x : ι → Kˣ) : packedValue B f (c x) = f x := by
    have h (i : ι) : validLimbs p (c x i) := valid_pack B hw (x i)
    rw [packedValue, dite_eq_left h]
    congr 1
    funext i
    apply Units.ext
    exact unpack_pack B hw (x i)
  calc
    _ = ∑ a ∈ Finset.univ.map c, packedValue B f a := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro a _ ha
      have hn : ¬∀ i, validLimbs p (a i) := by
        intro h
        apply ha
        refine Finset.mem_map.mpr ⟨fun i => Units.mk0 _ (unpack_ne_zero B _ (h i)), Finset.mem_univ _, ?_⟩
        funext i
        exact pack_unpack B hw (a i) (h i).1
      simp [packedValue, hn]
    _ = _ := by simp only [Finset.sum_map, henc]

/-- A concrete prime-field coordinate of a residue row is the count of successful
power-basis limb guesses and final threshold guesses. -/
theorem packed_entry_count [Fintype σ] [Fintype ι] [Field E] [Algebra (ZMod p) E] [Fintype K]
    (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (φ : E →ₐ[ZMod p] K)
    (π : E →ₗ[ZMod p] ZMod p) (π' : K →ₗ[ZMod p] ZMod p) (hπ : π'.comp φ.toLinearMap = π)
    (q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
    (a b : E) (e μ k : Exponent σ) (hwidth : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) :
    π ((rowPolynomial q hq g (RingHom.id E) a b e μ).coeff k) =
      ∑ u : Option σ → LimbWords d w, ∑ y : Fin (2 ^ Nat.clog 2 p),
        if y.val < (packedValue B (fun x => π' (pathSummand φ q g a b e μ k x)) u).val then 1 else 0 := by
  simp_rw [count_prime_weight]
  have hm := entry_eq_pathSum φ.toRingHom q hq g a b e μ k hwidth
  rw [← hπ, LinearMap.comp_apply]
  change π' (φ.toRingHom _) = _
  rw [hm, map_sum]
  convert! (sum_packedValue B hw (fun x => π' (pathSummand φ q g a b e μ k x))).symm using 1 <;>
    apply Finset.sum_congr (Finset.ext fun _ => by simp) <;> intros <;> rfl

end ResidueFourier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEntry
section
/-!
# One residue entry per expanded contraction assignment

The final private guess in §11 produces a zero/one path count in the prime
field, even when the gadget value belongs to a larger finite field. A single
choice of coordinate extensions works for all substituted pins, live pins,
gadget coefficients and parameter exponents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open ResidueBox ResidueFourier ResiduePins Module
open scoped BigOperators Classical

variable {σ β ι E K : Type*} [Fintype σ] [Fintype β] [Fintype ι]
    [Field E] [Field K] [Fintype K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- A parameter monomial carries no power of the distinguished curve coordinate `t`. -/
def parameterShift (μ : σ →₀ ℕ) : Exponent σ := Option.elim' 0 (fun i => (μ i : ℤ))

/-- Additive entry of the actual residue matrix at a chosen substituted row
and live column. Its parameter argument is the formal polynomial exponent. -/
noncomputable def entryWeight (B : Basis β (ZMod p) E) (H q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (μ : σ →₀ ℕ) (i j : Index β σ H) : E →+ ZMod p where
  toFun a := weights B H q hq g (.id E) (parameterShift μ) a i j
  map_zero' := by simp
  map_add' a b := by simp

variable {p}

/-- Binary guesses for the interpolation grid and final prime-residue
threshold, with invalid grid words contributing zero. -/
abbrev EntryChoices (σ K : Type*) [Fintype K] (p : ℕ) :=
  (Option σ → FieldWord K) × Fin (2 ^ Nat.clog 2 p)

/-- The contribution on a single branch of the entry reader, before
reduction modulo the characteristic. -/
noncomputable def entryBranch (B : Basis β (ZMod p) E)
    (φ : E →ₐ[ZMod p] K) (enc : K ≃ Fin (Fintype.card K))
    (projection : β → K →ₗ[ZMod p] ZMod p) {H : ℕ} (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (a : E) (μ : σ →₀ ℕ)
    (i j : Index β σ H) (guess : EntryChoices σ K p) : ℤ :=
  let v := wordValue enc (fun x => projection j.1
    (pathSummand φ.toRingHom q g a (B i.1) i.2.val (parameterShift μ) j.2.val x)) guess.1
  if guess.2.val < v.val then 1 else 0

omit [Fintype β] in
/-- The projected residue matrix entry equals the reduction of the signed
sum of its private entry branches. The coordinate extensions are selected
once, before the program is supplied with the two pin indices. -/
theorem exists_entry_reader (B : Basis β (ZMod p) E) (φ : E →ₐ[ZMod p] K)
    (enc : K ≃ Fin (Fintype.card K)) :
    ∃ projection : β → K →ₗ[ZMod p] ZMod p,
      (∀ j, (projection j).comp φ.toLinearMap = B.coord j) ∧
      ∀ (H q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
        (_ : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ)
        (a : E) (μ : σ →₀ ℕ) (i j : Index β σ H),
        entryWeight p B H q hq g μ i j a =
          ((∑ guess, entryBranch B φ enc projection q g a μ i j guess : ℤ) : ZMod p) := by
  choose projection hproj hcount using fun j => entry_binary_count (ι := ι) (σ := σ) p φ (B.coord j) enc
  refine ⟨projection, hproj, ?_⟩
  intro H q hq g hwidth a μ i j
  change B.coord j.1 ((rowPolynomial q hq g _ a (B i.1) i.2.val (parameterShift μ)).coeff j.2.val) = _
  rw [hcount j.1 q hq g a (B i.1) i.2.val (parameterShift μ) j.2.val hwidth]
  rw [Fintype.sum_prod_type]
  push_cast
  simp only [entryBranch, Int.cast_ite, Int.cast_one, Int.cast_zero]
  rfl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverChartBins
section
/-!
# Pulling finite configuration bins back through tile charts

Ties on seams are assigned exact representatives. The representatives may jump
there. Almost-everywhere continuity is sufficient for the finite-product Hecke
motion estimate on configuration bins, since the seams and the bin boundaries
have zero mass for the ideal law.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverFrameMixing

open MeasureTheory Set Finset Filter
open scoped Topology

/-- A point of continuity outside the preimage of the target frontier is
outside the frontier of the preimage. -/
theorem notMem_preimage_frontier {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {B : Set Y} {x : X} (hc : ContinuousAt f x) (hb : f x ∉ frontier B) :
    x ∉ frontier (f ⁻¹' B) := by
  have h : f x ∈ interior B ∪ interior Bᶜ := by
    rwa [← compl_frontier_eq_union_interior]
  rcases h with h | h
  · have hpre : f ⁻¹' B ∈ 𝓝 x := hc (mem_interior_iff_mem_nhds.mp h)
    exact disjoint_interior_frontier.notMem_of_mem_left (mem_interior_iff_mem_nhds.mpr hpre)
  · have hpre : (f ⁻¹' B)ᶜ ∈ 𝓝 x := hc (mem_interior_iff_mem_nhds.mp h)
    simpa [frontier_compl] using disjoint_interior_frontier.notMem_of_mem_left
      (mem_interior_iff_mem_nhds.mpr hpre)

/-- A bin of null frontier still has null frontier when pulled back through a
measure-preserving chart that is continuous off the seams. -/
theorem chart_frontier_null {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hp : MeasurePreserving f μ ν)
    (hc : ∀ᵐ x ∂μ, ContinuousAt f x) {B : Set Y} (hb : ν (frontier B) = 0) :
    μ (frontier (f ⁻¹' B)) = 0 := by
  have hn : μ (f ⁻¹' frontier B) = 0 :=
    (hp.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet).trans hb
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hc, measure_eq_zero_iff_ae_notMem.mp hn] with x h h'
  exact notMem_preimage_frontier h h'

end CoverFrameMixing

namespace Hecke

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction

variable {G I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype I]
    (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    [MeasurableSpace (Cosets Γ)] [OpensMeasurableSpace (Cosets Γ)] [CompactSpace (Cosets Γ)]
    [SecondCountableTopology (Cosets Γ)] [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

/-- The true finite word distribution approximates configuration-bin probabilities
uniformly in the product starting frame, with a different chart allowed for each
of the finitely many relative segment types. -/
theorem product_chart_bin_estimate {Y J T : Type*} [Finite J] [Finite T] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (chart : T → (I → Cosets Γ) → Y) (ν : T → Measure Y)
    (hp : ∀ t, MeasurePreserving (chart t) (Measure.pi (fun _ : I => μ)) (ν t))
    (hc : ∀ t, ∀ᵐ y ∂Measure.pi (fun _ : I => μ), ContinuousAt (chart t) y)
    (bin : T → J → Set Y) (hB : ∀ t j, MeasurableSet (bin t j))
    (hnull : ∀ t j, ν t (frontier (bin t j)) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t j (x : I → G),
      |(productLaw Γ z n x).toMeasure.real (chart t ⁻¹' bin t j) - (ν t).real (bin t j)| < ε := by
  rw [Filter.eventually_all]
  intro t
  have h := product_bin_estimate Γ z μ hμ hd (fun j => chart t ⁻¹' bin t j)
    (fun j => CoverFrameMixing.chart_frontier_null (hp t) (hc t) (hnull t j)) hε
  filter_upwards [h] with n hn j x
  have he := congrArg ENNReal.toReal ((hp t).measure_preimage (hB t j).nullMeasurableSet)
  change (Measure.pi (fun _ : I => μ)).real (chart t ⁻¹' bin t j) = (ν t).real (bin t j) at he
  rw [← he]
  exact hn j x

end Hecke

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ParseBooleanRows
section


/-! # Local tests for a proposed shared Boolean computation

Every gate is checked on its two operand references (one in the case of negation)
and its proposed output. These tests force the entire gate assignment uniquely.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanRows

open VPVNP.BooleanTranscript

variable {σ : Type*}

/-- The instruction at position `i` can reference exactly the preceding positions. -/
def row : {n : ℕ} → Program σ n → (i : Fin n) → Gate σ i.val
  | _, .nil => fun i => i.elim0
  | _, .snoc p g => Fin.lastCases g (fun i => row p i)

/-- The values of the wires before `i`. -/
def before {n : ℕ} (v : Fin n → Bool) (i : Fin n) (j : Fin i.val) : Bool :=
  v ⟨j.val, j.isLt.trans i.isLt⟩

private theorem before_cast {n : ℕ} (v : Fin (n+1) → Bool) (i : Fin n) :
    before v i.castSucc = before (Fin.init v) i := rfl

private theorem before_last {n : ℕ} (v : Fin (n+1) → Bool) :
    before v (Fin.last n) = Fin.init v := rfl

/-- The product of the local constraints has a single satisfying gate transcript. -/
theorem rows_iff {n : ℕ} (p : Program σ n) (x : σ → Bool) (v : Fin n → Bool) :
    (∀ i, (row p i).eval x (before v i) = v i) ↔ v = p.run x := by
  induction p with
  | nil => simp [Subsingleton.elim v (Program.nil.run x)]
  | @snoc k p g ih =>
    constructor
    · intro h
      have prev : Fin.init v = p.run x := (ih (Fin.init v)).mp fun i => by
        simpa only [row, Fin.lastCases_castSucc, before_cast, Fin.init] using h i.castSucc
      have last : g.eval x (Fin.init v) = v (Fin.last k) := by
        simpa only [row, Fin.lastCases_last, before_last] using h (Fin.last k)
      funext i
      induction i using Fin.lastCases with
      | last => simpa [Program.run, ← prev] using last.symm
      | cast i => simpa only [Program.run, Fin.snoc_castSucc, Fin.init] using congrFun prev i
    · rintro rfl i
      induction i using Fin.lastCases with
      | last => simp [row, before_last, Program.run]
      | cast i =>
        simpa only [row, Fin.lastCases_castSucc, before_cast, Program.run, Fin.init_snoc,
          Fin.snoc_castSucc] using (ih (p.run x)).mpr rfl i

end ParseBatch.BooleanRows

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0103x4
section


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzSurface
section
/-!
# The metric on the congruence surfaces

The distance between two orbits is the smallest hyperbolic distance from a
representative to a translate of the other. Properness gives an attained minimum.
At large depth the quotient projection restricts to an isometric bijection from
each ball onto the ball with the same radius downstairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane
open scoped Pointwise MatrixGroups

/-- Points of the hyperbolic plane identified by the congruence group. -/
def planeRel (l : ℕ) : Setoid ℍ where
  r x y := ∃ u : gamma l, gammaSL l u • x = y
  iseqv := ⟨fun _ => ⟨1,by simp⟩,by
    rintro x _ ⟨u,rfl⟩
    exact ⟨u⁻¹,by rw [map_inv,inv_smul_smul]⟩,by
    rintro x _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨v*u,by rw [map_mul,mul_smul]⟩⟩

/-- The quotient surface at the given level. -/
def Surface (l : ℕ) := Quotient (planeRel l)

/-- The covering projection from the upper half-plane to its congruence quotient. -/
def projectPoint (l : ℕ) (z : ℍ) : Surface l := Quotient.mk (planeRel l) z

theorem closest_exists (l : ℕ) (x y : ℍ) : ∃ g : gamma l, ∀ u : gamma l,
    dist x (gammaSL l g • y) ≤ dist x (gammaSL l u • y) := by
  classical
  have hf := finite_movers l (isCompact_singleton (x := y)) (ProperSpace.isCompact_closedBall x (dist x y))
  let s := hf.toFinset
  have hm (u : gamma l) : u ∈ s ↔ dist x (gammaSL l u • y) ≤ dist x y := by
    rw [hf.mem_toFinset]
    simp [movers,Metric.mem_closedBall,dist_comm x]
  have h1 := (hm 1).mpr (by simp)
  obtain ⟨g,hg,hmin⟩ := s.exists_min_image (fun u => dist x (gammaSL l u • y)) ⟨1,h1⟩
  refine ⟨g,fun u => ?_⟩
  by_cases hu : u ∈ s
  · exact hmin _ hu
  · exact ((hm _).mp hg).trans (le_of_not_ge (fun he => hu ((hm _).mpr he)))

/-- Minimum hyperbolic distance between two congruence orbits. -/
noncomputable def orbitDistance (l : ℕ) (x y : ℍ) :=
  dist x (gammaSL l (closest_exists l x y).choose • y)

/-- A translate attains the orbit distance. -/
theorem orbitDistance_attained (l : ℕ) (x y : ℍ) :
    ∃ u : gamma l, orbitDistance l x y = dist x (gammaSL l u • y) :=
  ⟨(closest_exists l x y).choose,rfl⟩

/-- Every representative distance bounds the quotient distance from above. -/
theorem orbitDistance_le (l : ℕ) (x y : ℍ) (u : gamma l) :
    orbitDistance l x y ≤ dist x (gammaSL l u • y) := (closest_exists l x y).choose_spec u

private theorem orbitDistance_le_reindex (l : ℕ) (x y : ℍ) (a b : gamma l) :
    orbitDistance l x y ≤ orbitDistance l (gammaSL l a • x) (gammaSL l b • y) := by
  obtain ⟨c,hc⟩ := orbitDistance_attained l (gammaSL l a • x) (gammaSL l b • y)
  rw [hc]
  have h := orbitDistance_le l x y (a⁻¹*c*b)
  simpa only [map_mul,map_inv,mul_smul, ← dist_smul (gammaSL l a) x
    ((gammaSL l a)⁻¹ • (gammaSL l c • (gammaSL l b • y))),smul_inv_smul] using h

theorem orbitDistance_invariant {l : ℕ} {x x' y y' : ℍ}
    (hx : (planeRel l).r x x') (hy : (planeRel l).r y y') : orbitDistance l x y = orbitDistance l x' y' := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  apply le_antisymm (orbitDistance_le_reindex _ _ _ a b)
  simpa only [map_inv,inv_smul_smul] using
    orbitDistance_le_reindex l (gammaSL l a • x) (gammaSL l b • y) a⁻¹ b⁻¹

theorem orbitDistance_comm_le (l : ℕ) (x y : ℍ) : orbitDistance l x y ≤ orbitDistance l y x := by
  obtain ⟨a,ha⟩ := orbitDistance_attained l y x
  rw [ha,dist_comm,← dist_smul ((gammaSL l a)⁻¹),inv_smul_smul]
  simpa only [map_inv] using orbitDistance_le l x y a⁻¹

theorem orbitDistance_triangle (l : ℕ) (x y z : ℍ) :
    orbitDistance l x z ≤ orbitDistance l x y + orbitDistance l y z := by
  obtain ⟨a,ha⟩ := orbitDistance_attained l x y
  obtain ⟨b,hb⟩ := orbitDistance_attained l y z
  rw [ha,hb,← dist_smul (gammaSL l a) y (gammaSL l b • z)]
  calc
    _ ≤ dist x (gammaSL l (a*b) • z) := orbitDistance_le _ _ _ _
    _ ≤ _ := by rw [map_mul,mul_smul]; exact dist_triangle _ _ _

/-- The genuine quotient metric, using minimization over integral congruence translates. -/
noncomputable instance surfaceMetric (l : ℕ) : MetricSpace (Surface l) where
  dist x y := Quotient.liftOn₂ (s₁ := planeRel l) (s₂ := planeRel l) x y (orbitDistance l)
    (fun _ _ _ _ hx hy => orbitDistance_invariant hx hy)
  dist_self x := Quotient.inductionOn x fun z => by
    change orbitDistance l z z = 0
    exact le_antisymm (by simpa only [map_one,one_smul,dist_self] using orbitDistance_le l z z 1) dist_nonneg
  dist_comm x y := Quotient.inductionOn₂ x y fun a b =>
    le_antisymm (orbitDistance_comm_le l a b) (orbitDistance_comm_le l b a)
  dist_triangle x y z := Quotient.inductionOn₃ x y z (orbitDistance_triangle l)
  eq_of_dist_eq_zero := by
    rintro ⟨x⟩ ⟨y⟩ h
    obtain ⟨a,ha⟩ := orbitDistance_attained l x y
    have he : x = gammaSL l a • y := dist_eq_zero.mp (ha.symm.trans h)
    exact Quotient.sound ((planeRel l).symm ⟨a,he.symm⟩)

/-- The orbit projection contracts distances. -/
theorem dist_projectPoint_le (l : ℕ) (x y : ℍ) :
    dist (projectPoint l x) (projectPoint l y) ≤ dist x y := by
  change orbitDistance l x y ≤ dist x y
  simpa only [map_one,one_smul] using orbitDistance_le l x y 1

/-- Closed balls downstairs are exactly the images of the corresponding balls upstairs. -/
theorem project_closedBall (l : ℕ) (x : ℍ) (r : ℝ) :
    projectPoint l '' Metric.closedBall x r = Metric.closedBall (projectPoint l x) r := by
  ext y
  induction y using Quotient.inductionOn with
  | _ z =>
    constructor
    · rintro ⟨w,hw,he⟩
      change dist (projectPoint l z) (projectPoint l x) ≤ r
      change projectPoint l w = projectPoint l z at he
      rw [← he]
      exact (dist_projectPoint_le l w x).trans hw
    · intro hz
      obtain ⟨a,ha⟩ := orbitDistance_attained l x z
      refine ⟨gammaSL l a • z,?_,?_⟩
      · change dist (gammaSL l a • z) x ≤ r
        rw [dist_comm,← ha]
        change dist (projectPoint l x) (projectPoint l z) ≤ r
        rwa [dist_comm]
      · exact Quotient.sound ((planeRel l).symm ⟨a,rfl⟩)

/-- At each fixed radius, all sufficiently deep covering projections give isometric bijections
on all closed balls simultaneously. -/
theorem eventually_isometry_closedBall (r : ℝ) : ∃ l, ∀ d ≥ l, ∀ o : ℍ,
    Isometry (fun x : Metric.closedBall o r => projectPoint d x.val) ∧
      projectPoint d '' Metric.closedBall o r = Metric.closedBall (projectPoint d o) r := by
  obtain ⟨l,hl⟩ := eventually_ball_distances r
  refine ⟨l,fun d hd o => ⟨Isometry.of_dist_eq ?_,project_closedBall _ _ _⟩⟩
  intro x y
  obtain ⟨u,hu⟩ := orbitDistance_attained d x.val y.val
  change orbitDistance d x.val y.val = dist x.val y.val
  refine le_antisymm (dist_projectPoint_le _ _ _) ?_
  rw [hu]
  exact hl d hd o x.val y.val x.2 y.2 u

/-- The projection of the universal cover is continuous for the quotient metric. -/
theorem continuous_projectPoint (l : ℕ) : Continuous (projectPoint l) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using dist_projectPoint_le l x y

/-- Each quotient surface is compact for its hyperbolic quotient metric. -/
noncomputable instance surfaceCompact (l : ℕ) : CompactSpace (Surface l) := by
  have he : projectPoint l '' dirichlet l = univ := by
    apply eq_univ_iff_forall.mpr
    rintro ⟨z⟩
    obtain ⟨u,hu⟩ := exists_mem_dirichlet l z
    exact ⟨gammaSL l u • z,hu,Quotient.sound ((planeRel l).symm ⟨u,rfl⟩)⟩
  exact ⟨he ▸ (dirichlet_compact l).image (continuous_projectPoint l)⟩

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzMotion
section
/-!
# The induced motion on quotient surfaces

A norm-one rational quaternion whose denominator clears at depth `a` acts by an
isometry upstairs. Its conjugation sends the input level group into the output
level group with depth loss `2a`. The induced surjection is distance-nonincreasing
and maps every sufficiently small ball isometrically onto the corresponding ball.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane BorderVNP.Cover.Frame
open scoped MatrixGroups

/-- The surface map induced by a motion with denominator cleared by `7^a`. -/
noncomputable def surfaceMotion {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    Surface (d+2*a) → Surface d :=
  Quotient.map (g • ·) (by
    intro x y h
    obtain ⟨u,rfl⟩ := h
    obtain ⟨v,hv⟩ := conjugate_lattice hg d (show gammaSL (d+2*a) u ∈ lattice (d+2*a) from ⟨u,rfl⟩)
    exact ⟨v,by rw [hv,mul_smul,mul_smul,inv_smul_smul]⟩)

/-- Motion of a represented point is the projected isometric translate of its lift. -/
theorem surfaceMotion_project {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) (x : ℍ) :
    surfaceMotion hg d (projectPoint (d+2*a) x) = projectPoint d (g • x) := rfl

/-- Every point on the shallower surface has a preimage. -/
theorem surfaceMotion_surjective {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    Function.Surjective (surfaceMotion hg d) := by
  rintro ⟨x⟩
  exact ⟨projectPoint _ (g⁻¹ • x),by rw [surfaceMotion_project,smul_inv_smul]; rfl⟩

/-- Conjugating a closest representative gives a distance bound on the output surface. -/
theorem surfaceMotion_dist_le {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (x y : Surface (d+2*a)) : dist (surfaceMotion hg d x) (surfaceMotion hg d y) ≤ dist x y := by
  induction x,y using Quotient.inductionOn₂ with
  | _ x y =>
    change orbitDistance d (g • x) (g • y) ≤ orbitDistance (d+2*a) x y
    obtain ⟨u,hu⟩ := orbitDistance_attained (d+2*a) x y
    obtain ⟨v,hv⟩ := conjugate_lattice hg d (show gammaSL (d+2*a) u ∈ lattice (d+2*a) from ⟨u,rfl⟩)
    have h := orbitDistance_le d (g • x) (g • y) v
    rwa [hv,mul_smul,mul_smul,inv_smul_smul,dist_smul,← hu] at h

/-- The image of a closed ball is the closed ball of the same radius. -/
theorem surfaceMotion_closedBall {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (x : Surface (d+2*a)) (r : ℝ) :
    surfaceMotion hg d '' Metric.closedBall x r = Metric.closedBall (surfaceMotion hg d x) r := by
  induction x using Quotient.inductionOn with
  | _ x =>
    change surfaceMotion hg d '' Metric.closedBall (projectPoint _ x) r =
      Metric.closedBall (surfaceMotion hg d (projectPoint _ x)) r
    rw [surfaceMotion_project,← project_closedBall,← project_closedBall, image_image]
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨g • w,by change dist (g • w) (g • x) ≤ r; rwa [dist_smul],rfl⟩
    · rintro ⟨w,hw,rfl⟩
      refine ⟨g⁻¹ • w,?_,?_⟩
      · change dist (g⁻¹ • w) x ≤ r
        rw [← dist_smul g,smul_inv_smul]
        exact hw
      · change surfaceMotion hg d (projectPoint _ (g⁻¹ • w)) = projectPoint _ w
        rw [surfaceMotion_project,smul_inv_smul]

/-- At every prescribed radius, the quotient motion is isometric on each ball at
all sufficiently deep output levels. The threshold is independent of its denominator. -/
theorem eventually_surfaceMotion_isometry (r : ℝ) : ∃ l, ∀ d ≥ l,
    ∀ {g : SL} {a : ℕ} (hg : Clears g a) (o : Surface (d+2*a)),
      Isometry (fun x : Metric.closedBall o r => surfaceMotion hg d x.val) := by
  obtain ⟨l,hl⟩ := eventually_isometry_closedBall r
  refine ⟨l,?_⟩
  intro d hd g a hg o
  induction o using Quotient.inductionOn with
  | _ o =>
    refine Isometry.of_dist_eq ?_
    intro x y
    have hin := (hl (d+2*a) (by omega) o).1
    have hout := (hl d hd (g • o)).1
    have lift (v : Metric.closedBall (projectPoint (d+2*a) o) r) :
        ∃ w ∈ Metric.closedBall o r, projectPoint (d+2*a) w = v.val :=
      (project_closedBall _ o r).ge v.2
    obtain ⟨p,hp,he⟩ := lift x
    obtain ⟨q,hq,hf⟩ := lift y
    change dist (surfaceMotion hg d x.val) (surfaceMotion hg d y.val) = dist x.val y.val
    rw [← he,← hf,surfaceMotion_project,surfaceMotion_project]
    have hp' : g • p ∈ Metric.closedBall (g • o) r := by
      change dist (g • p) (g • o) ≤ r; rwa [dist_smul]
    have hq' : g • q ∈ Metric.closedBall (g • o) r := by
      change dist (g • q) (g • o) ≤ r; rwa [dist_smul]
    exact (hout.dist_eq ⟨_,hp'⟩ ⟨_,hq'⟩).trans ((dist_smul g p q).trans (hin.dist_eq ⟨p,hp⟩ ⟨q,hq⟩).symm)

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzProduct
section
/-!
# Placing wires in products of congruence surfaces

The host has the Riemannian ℓ² product metric, also for the quotient surfaces.
A collection of endpoint slots in a bounded ball admits a common local lift.
Different collections can use different lifts, even when two of their old sites
coincide in the quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open UpperHalfPlane BorderVNP.Cover.Frame BorderVNP.Epoch
open scoped ENNReal

variable {I : Type*} [Fintype I]

/-- The tiled product surface with the ℓ² metric of §6. -/
abbrev SurfaceHost (I : Type*) (l : ℕ) := PiLp 2 (fun _ : I => Surface l)

/-- Coordinatewise projection of the product universal cover. -/
def productProjection (l : ℕ) (x : HyperbolicHost I) : SurfaceHost I l :=
  WithLp.toLp 2 (fun i => projectPoint l (x i))

/-- Squared distances in the tiled host sum across the surface factors. -/
theorem surfaceHost_dist_sq {l : ℕ} (x y : SurfaceHost I l) :
    dist x y ^ 2 = ∑ i, dist (x i) (y i)^2 := by
  rw [PiLp.dist_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [← Real.sqrt_eq_rpow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- Projection to the tiled product host cannot increase any wire length. -/
theorem productProjection_dist_le (l : ℕ) (x y : HyperbolicHost I) :
    dist (productProjection l x) (productProjection l y) ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,surfaceHost_dist_sq,host_dist_sq]
  exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ dist_nonneg (dist_projectPoint_le l (x i) (y i)) 2)

/-- Each quotient point admits a lift realizing exactly its distance to a fixed lifted center. -/
theorem productProjection_closest_lift {l : ℕ} (o : HyperbolicHost I) (x : SurfaceHost I l) :
    ∃ y : HyperbolicHost I, productProjection l y = x ∧ dist o y = dist (productProjection l o) x := by
  have hc (i : I) : ∃ p : ℍ, projectPoint l p = x i ∧ dist (o i) p = dist (projectPoint l (o i)) (x i) := by
    obtain ⟨q,hq⟩ : ∃ q : ℍ, projectPoint l q = x i := Quotient.exists_rep (x i)
    obtain ⟨u,hu⟩ := orbitDistance_attained l (o i) q
    refine ⟨gammaSL l u • q,(Quotient.sound ((planeRel l).symm ⟨u,rfl⟩)).trans hq,?_⟩
    rw [← hq]
    exact hu.symm
  choose p hp he using hc
  let y : HyperbolicHost I := WithLp.toLp 2 p
  refine ⟨y,PiLp.ext hp,?_⟩
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,host_dist_sq,surfaceHost_dist_sq]
  exact Finset.sum_congr rfl (fun i _ => congrArg (·^2) (he i))

/-- The product projection eventually preserves distances throughout every fixed-radius ball. -/
theorem eventually_productProjection_isometry (r : ℝ) : ∃ l, ∀ d ≥ l, ∀ o : HyperbolicHost I,
    Isometry (fun z : Metric.closedBall o r => productProjection d z.val) := by
  obtain ⟨l,hl⟩ := eventually_isometry_closedBall r
  refine ⟨l,?_⟩
  intro d hd o
  apply Isometry.of_dist_eq
  intro x y
  change dist (productProjection d x.val) (productProjection d y.val) = dist x.val y.val
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,surfaceHost_dist_sq,host_dist_sq]
  refine Finset.sum_congr rfl (fun i _ => congrArg (·^2) ?_)
  have hx : x.val i ∈ Metric.closedBall (o i) r := (PiLp.dist_apply_le x.val o i).trans x.2
  have hy : y.val i ∈ Metric.closedBall (o i) r := (PiLp.dist_apply_le y.val o i).trans y.2
  exact ((hl d hd (o i)).1.dist_eq ⟨_,hx⟩ ⟨_,hy⟩)

/-- A whole seed's endpoint slots in one ball have simultaneous lifts preserving all pair
distances. The lift is local to that seed. -/
theorem eventually_lift_slots (r : ℝ) : ∃ l, ∀ d ≥ l, ∀ (o : HyperbolicHost I)
    {P : Type*} (x : P → SurfaceHost I d),
    (∀ i, dist (x i) (productProjection d o) ≤ r) →
    ∃ y : P → HyperbolicHost I, (∀ i, productProjection d (y i) = x i) ∧
      (∀ i, dist (y i) o = dist (x i) (productProjection d o)) ∧
      ∀ i j, dist (y i) (y j) = dist (x i) (x j) := by
  obtain ⟨l,hl⟩ := eventually_productProjection_isometry (I := I) r
  refine ⟨l,?_⟩
  intro d hd o P x hx
  choose y hp he using (fun i => productProjection_closest_lift o (x i))
  have hball (i : P) : y i ∈ Metric.closedBall o r := by
    change dist (y i) o ≤ r
    rw [dist_comm,he,dist_comm]
    exact hx i
  refine ⟨y,hp,fun i => by simpa only [dist_comm (y i) o,dist_comm (x i) (productProjection d o)] using he i,?_⟩
  intro i j
  rw [← hp i,← hp j]
  exact ((hl d hd o).dist_eq ⟨y i,hball i⟩ ⟨y j,hball j⟩).symm

/-- Product motion with a prescribed permutation of the surface factors. -/
noncomputable def productMotion {a : ℕ} (d : ℕ) (e : I ≃ I) {g : I → SL}
    (hg : ∀ i, Clears (g i) a) (x : SurfaceHost I (d+2*a)) : SurfaceHost I d :=
  WithLp.toLp 2 (fun i => surfaceMotion (hg i) d (x (e i)))

/-- Whole-network product motion is globally distance-nonincreasing, including factor permutations. -/
theorem productMotion_dist_le {a : ℕ} (d : ℕ) (e : I ≃ I) {g : I → SL} (hg : ∀ i, Clears (g i) a)
    (x y : SurfaceHost I (d+2*a)) : dist (productMotion d e hg x) (productMotion d e hg y) ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,surfaceHost_dist_sq,surfaceHost_dist_sq]
  calc
    _ ≤ ∑ i, dist (x (e i)) (y (e i))^2 := Finset.sum_le_sum (fun i _ =>
      pow_le_pow_left₀ dist_nonneg (surfaceMotion_dist_le (hg i) d _ _) 2)
    _ = _ := e.sum_comp (fun j => dist (x j) (y j)^2)

/-- Whole-network motions preserve distances on every prescribed ball at sufficiently large
levels, uniformly over motions and permutations. -/
theorem eventually_productMotion_isometry (r : ℝ) : ∃ l, ∀ d ≥ l, ∀ {a : ℕ} (e : I ≃ I) {g : I → SL}
    (hg : ∀ i, Clears (g i) a) (o : SurfaceHost I (d+2*a)),
    Isometry (fun z : Metric.closedBall o r => productMotion d e hg z.val) := by
  obtain ⟨l,hl⟩ := eventually_surfaceMotion_isometry r
  refine ⟨l,?_⟩
  intro d hd a e g hg o
  apply Isometry.of_dist_eq
  intro x y
  change dist (productMotion d e hg x.val) (productMotion d e hg y.val) = dist x.val y.val
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,surfaceHost_dist_sq,surfaceHost_dist_sq]
  rw [← e.sum_comp (fun j => dist (x.val j) (y.val j)^2)]
  refine Finset.sum_congr rfl (fun i _ => congrArg (·^2) ?_)
  have hx : x.val (e i) ∈ Metric.closedBall (o (e i)) r := (PiLp.dist_apply_le x.val o (e i)).trans x.2
  have hy : y.val (e i) ∈ Metric.closedBall (o (e i)) r := (PiLp.dist_apply_le y.val o (e i)).trans y.2
  exact (hl d hd (hg i) (o (e i))).dist_eq ⟨_,hx⟩ ⟨_,hy⟩

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzCovering
section
/-!
# The covering property at every positive output level

A fixed level has a strictly positive local injectivity radius at each point:
only finitely many units move that point a distance at most one, and none of the
nonidentity units fix it. The surjective quaternion motion is locally isometric,
open, and (between compact surfaces) a topological covering map.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Matrix UpperHalfPlane Topology BorderVNP.Cover.Frame

private theorem positive_displacement (l : ℕ) (o : ℍ) :
    ∃ t : ℝ, 0 < t ∧ ∀ u : gamma (l+1), u ≠ 1 → t ≤ dist (gammaSL (l+1) u • o) o := by
  classical
  let f (u : gamma (l+1)) := dist (gammaSL (l+1) u • o) o
  have hf := finite_movers (l+1) (isCompact_singleton (x := o)) (ProperSpace.isCompact_closedBall o 1)
  let s := hf.toFinset.erase 1
  let t := insert (1 : ℝ) (s.image f)
  have h1 : (1 : ℝ) ∈ t := Finset.mem_insert_self _ _
  have hne : t.Nonempty := ⟨1,h1⟩
  have hpos (y : ℝ) (hy : y ∈ t) : 0 < y := by
    rcases Finset.mem_insert.mp hy with rfl|hs
    · norm_num
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
      exact dist_pos.mpr (fun h => (Finset.mem_erase.mp hu).1 (eq_one_of_fix u o h))
  refine ⟨t.min' hne,hpos _ (t.min'_mem hne),?_⟩
  intro u hu
  by_cases h : f u ≤ 1
  · have hmem : u ∈ s := Finset.mem_erase.mpr ⟨hu,hf.mem_toFinset.mpr ⟨gammaSL (l+1) u • o,
        ⟨o,rfl,rfl⟩,h⟩⟩
    exact t.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem))
  · exact (t.min'_le _ h1).trans (le_of_not_ge h)

/-- Each point of each positive level has a ball lifted isometrically from the plane. -/
theorem exists_isometry_projectPoint (l : ℕ) (o : ℍ) : ∃ r : ℝ, 0 < r ∧
    Isometry (fun z : Metric.closedBall o r => projectPoint (l+1) z.val) := by
  obtain ⟨t,ht,hm⟩ := positive_displacement l o
  refine ⟨t/5,by positivity,Isometry.of_dist_eq ?_⟩
  intro x y
  change orbitDistance (l+1) x.val y.val = dist x.val y.val
  refine le_antisymm (dist_projectPoint_le _ _ _) ?_
  obtain ⟨u,hu⟩ := orbitDistance_attained (l+1) x.val y.val
  rw [hu]
  by_cases h : u = 1
  · simp [h]
  · by_contra! hc
    have hx : dist x.val o ≤ t/5 := x.2
    have hy : dist y.val o ≤ t/5 := y.2
    have hxy := dist_triangle x.val o y.val
    rw [dist_comm o y.val] at hxy
    have hmove := dist_triangle (gammaSL (l+1) u • o) (gammaSL (l+1) u • y.val) o
    rw [dist_smul,dist_comm o y.val] at hmove
    have hshort := dist_triangle (gammaSL (l+1) u • y.val) x.val o
    rw [dist_comm (gammaSL (l+1) u • y.val) x.val] at hshort
    linarith [hm _ h]

/-- The induced motion is a local isometry at every positive output level. -/
theorem surfaceMotion_local_isometry {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (o : Surface (d+1+2*a)) : ∃ r : ℝ, 0 < r ∧
    Isometry (fun z : Metric.closedBall o r => surfaceMotion hg (d+1) z.val) := by
  induction o using Quotient.inductionOn with
  | _ o =>
    obtain ⟨r,hr,hiso⟩ := exists_isometry_projectPoint d (g • o)
    refine ⟨r,hr,Isometry.of_dist_eq ?_⟩
    intro x y
    obtain ⟨p,hp,he⟩ := (project_closedBall _ o r).ge x.property
    obtain ⟨q,hq,hf⟩ := (project_closedBall _ o r).ge y.property
    change dist (surfaceMotion hg (d+1) x.val) (surfaceMotion hg (d+1) y.val) = dist x.val y.val
    refine le_antisymm (surfaceMotion_dist_le _ _ _ _) ?_
    rw [← he,← hf,surfaceMotion_project,surfaceMotion_project]
    have hp' : g • p ∈ Metric.closedBall (g • o) r := by change dist (g • p) (g • o) ≤ r; rwa [dist_smul]
    have hq' : g • q ∈ Metric.closedBall (g • o) r := by change dist (g • q) (g • o) ≤ r; rwa [dist_smul]
    exact (dist_projectPoint_le _ _ _).trans_eq ((dist_smul g p q).symm.trans
      (hiso.dist_eq ⟨_,hp'⟩ ⟨_,hq'⟩).symm)

/-- The induced quotient motion is open at every level. -/
theorem surfaceMotion_open {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    IsOpenMap (surfaceMotion hg d) := by
  intro s hs
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,hr,hsr⟩ := Metric.isOpen_iff.mp hs x hx
  refine ⟨r/2,half_pos hr,?_⟩
  intro z hz
  have hm := (surfaceMotion_closedBall hg d x (r/2)).ge (Metric.ball_subset_closedBall hz)
  obtain ⟨w,hw,rfl⟩ := hm
  exact ⟨w,hsr ((Metric.closedBall_subset_ball (half_lt_self hr)) hw),rfl⟩

/-- The local isometries define an actual covering map of compact surfaces. -/
theorem surfaceMotion_covering {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    IsCoveringMap (surfaceMotion hg (d+1)) := by
  have hc : Continuous (surfaceMotion hg (d+1)) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    simpa using surfaceMotion_dist_le hg (d+1)
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨r,hr,hi⟩ := surfaceMotion_local_isometry hg d x
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, .of_continuous_injective_isOpenMap
    (hc.comp continuous_subtype_val) ?_ ((surfaceMotion_open hg (d+1)).domRestrict Metric.isOpen_ball)⟩
  intro u v he
  have h := hi.injective (a₁ := ⟨u.val,Metric.ball_subset_closedBall u.2⟩)
    (a₂ := ⟨v.val,Metric.ball_subset_closedBall v.2⟩) he
  exact Subtype.ext (congrArg (fun w : Metric.closedBall x r => w.val) h)

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverMotionAddress
section
/-!
# Moving a frame with a finite tile-address table

A denominator-`7^a` motion can consult the fixed low residue of an input tile,
move one chosen representative, and multiply the resulting frame by an integral
correction. Its correction at output depth `d` depends only on the input
address at depth `d + 2a`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open BorderVNP.Hecke

/-- Right cosets of a congruence subgroup within the base lattice. -/
abbrev Tile (d : ℕ) := Cosets ((lattice d).subgroupOf (lattice 1))

/-- Tile address of a member of the base lattice. -/
noncomputable abbrev tile (d : ℕ) (x : lattice 1) : Tile d := coset _ x

/-- The right-coset address criterion, evaluated in the real matrix group. -/
theorem tile_eq_iff (d : ℕ) (x y : lattice 1) :
    tile d x = tile d y ↔ (y:SL) * (x:SL)⁻¹ ∈ lattice d := by
  exact Quotient.eq.trans QuotientGroup.rightRel_apply

/-- Congruence levels in the real matrix group are nested. -/
theorem lattice_antitone : Antitone lattice := by
  intro i j hij x hx
  obtain ⟨u,rfl⟩ := hx
  exact ⟨⟨u.val,Cover.gamma_antitone hij u.property⟩,rfl⟩

/-- The representative from the fixed low-level table. -/
noncomputable def lowRepresentative (a : ℕ) (x : lattice 1) : lattice 1 :=
  (tile (1+2*a) x).out

/-- A finite-residue correction before passage to its output address. -/
noncomputable def correction {g : SL} {a : ℕ} (hg : Clears g a) (x : lattice 1) : lattice 1 :=
  ⟨g * ((x:SL) * ((lowRepresentative a x : lattice 1):SL)⁻¹) * g⁻¹,
    conjugate_lattice hg 1 <| (tile_eq_iff _ _ _).mp
      (show tile (1+2*a) (lowRepresentative a x) = tile (1+2*a) x from Quotient.out_eq _)⟩

/-- The low-level motion and the deck correction implement the same motion as the full matrix. -/
theorem correction_formula {g : SL} {a : ℕ} (hg : Clears g a) (x : lattice 1) :
    (correction hg x : SL) * (g * (lowRepresentative a x : SL)) = g * (x:SL) := by
  change g * ((x:SL) * (lowRepresentative a x : SL)⁻¹) * g⁻¹ * (g * (lowRepresentative a x : SL)) = _
  group

/-- The correction at output depth `d` is determined by the input residue at `d+2a`. -/
theorem correction_residue {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (x y : lattice 1) (h : tile (d+2*a) x = tile (d+2*a) y) :
    tile d (correction hg x) = tile d (correction hg y) := by
  have hr := (tile_eq_iff _ _ _).mp h
  have hl : lowRepresentative a x = lowRepresentative a y :=
    congrArg Quotient.out ((tile_eq_iff _ _ _).mpr (lattice_antitone (by omega) hr))
  apply (tile_eq_iff _ _ _).mpr
  change (g*((y:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹) *
      (g*((x:SL)*(lowRepresentative a x : SL)⁻¹)*g⁻¹)⁻¹ ∈ lattice d
  rw [hl, show (g*((y:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹) *
      (g*((x:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹)⁻¹ =
      g*((y:SL)*(x:SL)⁻¹)*g⁻¹ from by group]
  exact conjugate_lattice hg d hr

/-- A motion implemented on addresses alone. The output is the address of the
integral correction, to be composed with the finite precomputed low-residue table. -/
noncomputable def motionAddress {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) :
    Tile (d+2*a) → Tile d :=
  Quotient.lift (fun x => tile d (correction hg x)) (fun x y h =>
    correction_residue hg hd x y (Quotient.sound h))

/-- Computing on the finite address agrees with the full representative. -/
theorem motionAddress_tile {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) (x : lattice 1) :
    motionAddress hg hd (tile (d+2*a) x) = tile d (correction hg x) := rfl

/-- The motion on a whole frame descends to the advertised level. -/
noncomputable def moveFrame {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    Cosets (lattice (d+2*a)) → Cosets (lattice d) :=
  Quotient.lift (fun x => coset _ (g*x)) fun x y h => by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    rw [show g*y*(g*x)⁻¹ = g*(y*x⁻¹)*g⁻¹ from by group]
    exact conjugate_lattice hg d (QuotientGroup.rightRel_apply.mp h)

/-- The lifted frame law transports every point of a network by the very same motion. -/
theorem moveFrame_tile_frame {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (x : lattice 1) (frame : SL) :
    moveFrame hg d (coset _ ((x:SL)*frame)) =
    coset _ ((correction hg x : SL) * ((g*(lowRepresentative a x : SL))*frame)) := by
  change coset _ (g*((x:SL)*frame)) = _
  rw [← mul_assoc (correction hg x : SL), correction_formula, mul_assoc]

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverFiniteMotions
section
/-!
# Finite motions of the arithmetic frame host

The compact quaternion frame quotient carries full-support normalized Haar
probability. For any finite set of continuity bins, one finite rational
distribution of integral-denominator motions approximates all their masses,
uniformly in the input frame. Each sample sends a deeper cover to the stated
shallower cover. Projecting the determinant-one frames to projective frames
identifies the two central-sign representatives of a tangent frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Set Finset Filter BorderVNP.Hecke
open scoped Topology BoundedContinuousFunction

/-- A common, finite rational motion distribution on the actual quaternion frame host. -/
theorem exists_finite_frame_motions :
    ∃ (μ : Measure SL) (D : Set SL), μ.IsHaarMeasure ∧ MeasurableSet D ∧
      ExactTile (lattice 1) D ∧ μ D = 1 ∧
      ∀ {J : Type} [Finite J] (B : J → Set (Cosets (lattice 1))),
        (∀ j, MeasurableSet (B j)) → (∀ j, tileHaar (lattice 1) μ D (frontier (B j)) = 0) →
        ∀ ε > (0 : ℝ), ∃ (a m : ℕ) (w : Fin m → ℚ) (u : Fin m → SL),
          (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, Clears (u i) a) ∧
          ∀ j x, |(∑ i, (w i : ℝ) * (B j).indicator (fun _ => (1:ℝ)) (coset _ (u i*x))) -
            (tileHaar (lattice 1) μ D).real (B j)| < ε := by
  classical
  obtain ⟨μ,D,hm,hD,hd,h1,hprob,hpos⟩ := exists_normalized_frameHaar 1
  refine ⟨μ,D,hm,hD,hd,h1,?_⟩
  intro J _ B hmeas hnull ε hε
  let I := Cosets (intersection (lattice 1) elliptic)
  have : Nonempty I := ⟨coset _ 1⟩
  have : Finite I := finite_elliptic_indices.1
  have : Finite (Cosets (intersection (lattice 1) elliptic⁻¹)) := finite_elliptic_indices.2
  let : Fintype I := Fintype.ofFinite _
  let : Fintype (Cosets (intersection (lattice 1) elliptic⁻¹)) := Fintype.ofFinite _
  let ν := tileHaar (lattice 1) μ D
  have : IsProbabilityMeasure ν := hprob
  have : ν.IsOpenPosMeasure := hpos
  have hstat (f : Cosets (lattice 1) →ᵇ ℝ) : (∫ y, operator (lattice 1) elliptic f y ∂ν) = ∫ y, f y ∂ν :=
    integral_average (lattice 1) μ elliptic hD hd h1 _ f.continuous.measurable
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hden : Dense (Subgroup.closure ((lattice 1 : Set SL) ∪ {elliptic}) : Set SL) := by
    simpa only [Set.union_singleton] using dense_generated
  obtain ⟨n,hn⟩ := (finite_frame_bins (lattice 1) elliptic ν hstat hden B hmeas hnull hε).exists
  let e := Fintype.equivFin (Samples I n)
  let w (i : Fin (Fintype.card (Samples I n))) := weight I n (e.symm i)
  let u (i : Fin (Fintype.card (Samples I n))) := motion (step (lattice 1) elliptic)
    (e.symm i).1.val (e.symm i).2
  refine ⟨n,_,w,u,fun i => weight_pos n _,?_,fun i => (clears_motion _ _).mono
    (Nat.le_of_lt_succ (e.symm i).1.isLt),?_⟩
  · exact (e.symm.sum_comp (weight I n)).trans (sum_weight n)
  · intro j x
    have he := e.symm.sum_comp (fun s : Samples I n => (weight I n s : ℝ) *
      (B j).indicator (fun _ => (1:ℝ)) (coset _ (motion (step (lattice 1) elliptic) s.1 s.2 * x)))
    change |(∑ i, (weight I n (e.symm i) : ℝ) * _) - _| < ε
    rw [he]
    exact hn j x

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckFrames
section
/-!
# Modular labels for geometric tiles and finite motion tables

The congruence quotient by left cosets and the frame construction's right
cosets represent exactly the same tile. Normality is essential here: the
correspondence takes each representative to its matrix image, without
inverting it. Thus the group operation in the modular label is compatible
with the correction table of §5.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

/-- The faithful matrix parametrization of the base lattice. -/
noncomputable def baseFrame : gamma 1 ≃* lattice 1 :=
  MonoidHom.ofInjective (gammaSL_injective 1)

theorem mem_frame_iff (d : ℕ) (x : gamma 1) :
    gammaSL 1 x ∈ lattice d ↔ x.val ∈ gamma d := by
  constructor
  · rintro ⟨y,hy⟩
    have he : y.val = x.val := Units.ext (split_injective (congrArg Subtype.val hy))
    exact he ▸ y.property
  · intro hx
    exact ⟨⟨x.val,hx⟩, rfl⟩

/-- The deck group and the geometric frame tile addresses are in bijection
using the image of each integral quaternion representative. -/
noncomputable def deckTileEquiv (d : ℕ) : Deck d ≃ Tile d :=
  Quotient.congr baseFrame.toEquiv (fun x y => by
    rw [QuotientGroup.leftRel_apply,QuotientGroup.rightRel_apply]
    change x.val⁻¹*y.val ∈ gamma d ↔ gammaSL 1 y * (gammaSL 1 x)⁻¹ ∈ lattice d
    rw [← map_inv, ← map_mul, mem_frame_iff]
    exact ⟨(gammaNormal d).mem_comm, (gammaNormal d).mem_comm⟩)

/-- The correspondence on representatives has the same orientation as the
matrix motion in the manuscript. -/
theorem deckTileEquiv_rep (d : ℕ) (x : gamma 1) :
    deckTileEquiv d (x : Deck d) = tile d (baseFrame x) := rfl

/-- Four congruence coordinates test equality of geometric tile labels. -/
theorem tile_eq_iff_address (d : ℕ) (x y : gamma 1) :
    tile d (baseFrame x) = tile d (baseFrame y) ↔
      (addressHom d x).val = (addressHom d y).val := by
  rw [← deckTileEquiv_rep, ← deckTileEquiv_rep, (deckTileEquiv d).injective.eq_iff,
    ← (deckAddress_injective d).eq_iff, ← Units.val_inj]
  rfl

/-- The finite correction table acts directly on deck labels. -/
noncomputable def motionDeck {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) :
    Deck (d+2*a) → Deck d :=
  (deckTileEquiv d).symm ∘ motionAddress hg hd ∘ deckTileEquiv (d+2*a)

/-- On an integral representative the transported correction has exactly the
geometric output address produced by the full frame formula. -/
theorem motionDeck_rep {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) (x : gamma 1) :
    deckTileEquiv d (motionDeck hg hd (x : Deck (d+2*a))) =
      tile d (correction hg (baseFrame x)) := by
  simp only [motionDeck,Function.comp_apply,Equiv.apply_symm_apply,deckTileEquiv_rep,
    motionAddress_tile]

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenNetworkIntervals
section
/-!
# Splitting charged cables into consecutive intervals

A prefix cut introduces two cables with the same endpoints. The local tables
recover the old bit word in its original order. Such cuts can be iterated
before choosing the groups to match, without changing the tensor or the
charged length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (firstWidth : N.Edge → ℕ)

/-- Keep the prefix and suffix of each cable on separate parallel cables. -/
def intervals : Network D P bits where
  Site := N.Site
  Edge := N.Edge ⊕ N.Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim N.src N.src
  dst := Sum.elim N.dst N.dst
  width := Sum.elim firstWidth fun e => N.width e - firstWidth e
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

def splitBit {a n : ℕ} (h : a ≤ n) : Fin n ≃ Fin a ⊕ Fin (n-a) :=
  (finCongr (Nat.add_sub_of_le h).symm).trans finSumFinEquiv.symm

variable {R : Type*}

/-- The new local tables concatenate the two intervals in their original order. -/
def intervalTables (h : ∀ e, firstWidth e ≤ N.width e) (table : N.Tables R) :
    (N.intervals firstWidth).Tables R := fun v a x =>
  table v (fun e k => Sum.elim (a ⟨.inl e.val, e.property⟩) (a ⟨.inr e.val, e.property⟩)
    (splitBit (h e.val) k)) x

private def intervalEquiv (h : ∀ e, firstWidth e ≤ N.width e) :
    (N.intervals firstWidth).Assignment ≃ N.Assignment where
  toFun a e k := Sum.elim (a (.inl e)) (a (.inr e)) (splitBit (h e) k)
  invFun a := fun
    | .inl e, k => a e ((splitBit (h e)).symm (.inl k))
    | .inr e, k => a e ((splitBit (h e)).symm (.inr k))
  left_inv a := by funext e k; cases e <;> simp only [Equiv.apply_symm_apply] <;> rfl
  right_inv a := by
    funext e k
    let split := splitBit (h e)
    have atPart (i : Fin (firstWidth e) ⊕ Fin (N.width e - firstWidth e)) :
        Sum.elim (fun z => a e (split.symm (.inl z))) (fun z => a e (split.symm (.inr z))) i =
          a e (split.symm i) := by cases i <;> rfl
    exact (atPart (split k)).trans (congrArg (a e) (split.symm_apply_apply k))

/-- The two intervals describe exactly one original cable assignment. -/
theorem value_intervals [CommSemiring R] (h : ∀ e, firstWidth e ≤ N.width e)
    (table : N.Tables R) (x : Ports bits) :
    (N.intervals firstWidth).value (N.intervalTables firstWidth h table) x = N.value table x := by
  unfold value
  exact Fintype.sum_equiv (N.intervalEquiv firstWidth h) _ _ fun _ => rfl

/-- Splitting widths preserves their total width-weighted length. -/
theorem cost_intervals (h : ∀ e, firstWidth e ≤ N.width e) :
    (N.intervals firstWidth).cost = N.cost := by
  unfold cost
  dsimp (config := { instances := true }) only [intervals]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Sum.elim_inl, Sum.elim_inr, Nat.cast_sub (h e)]
  ring

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenNetworkHost
section
/-!
# Charging an actual profile replacement in the product host

Only the selected, charged intervals are removed. The retained exterior
includes all old local and uncharged wires. Every hook and every wire of
the inserted profile (including its selectors) is added to the charge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Crossing
open scoped BigOperators Classical

variable {H : Type*} [PseudoMetricSpace H] {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- Total width-weighted length of the designated charged wires at their host sites. -/
noncomputable def chargedLength (N : Network D P bits) (place : N.Site → H)
    (charged : N.Edge → Bool) : ℝ :=
  ∑ e, if charged e then (N.width e : ℝ) * dist (place (N.src e)) (place (N.dst e)) else 0

/-- Cost of the selected old segments before a joint replacement. -/
noncomputable def selectedLength (N : Network D P bits) (place : N.Site → H)
    (S : Finset N.Edge) : ℝ :=
  ∑ e : ↥S, (N.width e.val : ℝ) * dist (place (N.src e.val)) (place (N.dst e.val))

/-- The actual retained endpoint of a hook. -/
noncomputable def oldEndpoint (N : Network D P bits) (S : Finset N.Edge) (place : N.Site → H)
    (i : N.CutPorts S) := place ((N.cut S).attach (.inr i))

/-- Charge every new hook and profile cable, and inherit the old mask on the exterior. -/
def profileCharges (N : Network D P bits) (S : Finset N.Edge)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (charged : N.Edge → Bool) :
    ((N.cut S).sew G).Edge → Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun e => charged e.val) (fun _ => true))

/-- Exact accounting for the network that computes a profile summand. -/
theorem chargedLength_replace (N : Network D P bits) (place : N.Site → H)
    (charged : N.Edge → Bool) (S : Finset N.Edge) (hc : ∀ e ∈ S, charged e = true)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (sites : G.Site → H) :
    chargedLength ((N.cut S).sew G) (Sum.elim place sites) (profileCharges N S G charged) =
      chargedLength N place charged - selectedLength N place S +
        (placedCost G sites + hookCost G sites (oldEndpoint N S place)) := by
  let old := fun e : N.Edge => if charged e then
    (N.width e : ℝ) * dist (place (N.src e)) (place (N.dst e)) else 0
  let sides : ↥S ⊕ {e : N.Edge // e ∉ S} ≃ N.Edge := Equiv.sumCompl (fun e => e ∈ S)
  have hsplit := sides.sum_comp old
  rw [Fintype.sum_sum_type] at hsplit
  change (∑ e : ↥S, old e.val) + (∑ e : {e : N.Edge // e ∉ S}, old e.val) = ∑ e, old e at hsplit
  have hsel : (∑ e : ↥S, old e.val) = selectedLength N place S := by
    unfold selectedLength
    exact Finset.sum_congr rfl fun e _ => by simp [old, hc e.val e.property]
  rw [hsel] at hsplit
  unfold chargedLength
  change (∑ e : N.CutPorts S ⊕ ({e : N.Edge // e ∉ S} ⊕ G.Edge), _) = _
  rw [Fintype.sum_sum_type]
  conv_lhs => rhs; rw [Fintype.sum_sum_type]
  change hookCost G sites (oldEndpoint N S place) +
    ((∑ e : {e : N.Edge // e ∉ S}, old e.val) + placedCost G sites) =
    (∑ e, old e) - selectedLength N place S + _
  linarith only [hsplit]

/-- A fractional profile saving (including its hooks) subtracts that same
fraction of the selected old length from the total charged length of the pack. -/
theorem chargedLength_replace_le (N : Network D P bits) (place : N.Site → H)
    (charged : N.Edge → Bool) (S : Finset N.Edge) (hc : ∀ e ∈ S, charged e = true)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (sites : G.Site → H)
    {ν : ℝ} (hs : placedCost G sites + hookCost G sites (oldEndpoint N S place) ≤
      (1 - ν) * selectedLength N place S) :
    chargedLength ((N.cut S).sew G) (Sum.elim place sites) (profileCharges N S G charged) ≤
      chargedLength N place charged - ν * selectedLength N place S := by
  rw [chargedLength_replace N place charged S hc]
  linarith only [hs]

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSeedIntervalsNetwork
section
/-!
# Refining the bit intervals of a placed network

Every bit gets one band label. A parallel cable carries the bits of one band,
in their original order. Reassembly works for arbitrary local tables and
preserves width-weighted length for any inherited charge mask.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {J : Type} [Fintype J] (label : ∀ e, Fin (N.width e) → J)

/-- Old bit ordinals carried by a particular piece. -/
abbrev BandBits (e : N.Edge) (j : J) := {k : Fin (N.width e) // label e k = j}

/-- Split every old cable into its labelled pieces, retaining its sites. -/
noncomputable def bands : Network D P bits where
  Site := N.Site
  Edge := N.Edge × J
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := N.src e.1
  dst e := N.dst e.1
  width e := Fintype.card (N.BandBits label e.1 e.2)
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- Increasing numbering of the bits on one new cable. -/
noncomputable def bandOrder (e : N.Edge) (j : J) :
    Fin ((N.bands label).width (e,j)) ≃o N.BandBits label e j :=
  Fintype.orderIsoFinOfCardEq _ rfl

/-- A band's name and its local ordinal identify an old bit uniquely. -/
noncomputable def bandIndex (e : N.Edge) :
    (Σ j, Fin ((N.bands label).width (e,j))) ≃ Fin (N.width e) :=
  (Equiv.sigmaCongrRight fun j => (N.bandOrder label e j).toEquiv).trans
    (Equiv.sigmaFiberEquiv (label e))

/-- The pieces of a cable have its original total width. -/
theorem sum_bands_width (e : N.Edge) : ∑ j, (N.bands label).width (e,j) = N.width e := by
  simpa using Fintype.card_congr (N.bandIndex label e)

/-- Bijective reassembly of the parallel bands, with both ends using the same bit map. -/
noncomputable def bandAssignments : (N.bands label).Assignment ≃ N.Assignment where
  toFun a e k := let q := (N.bandIndex label e).symm k; a (e,q.1) q.2
  invFun a := fun ⟨e,j⟩ k => a e (N.bandIndex label e ⟨j,k⟩)
  left_inv a := by
    funext ⟨e,j⟩ k
    exact congrArg (fun q : Σ i, Fin ((N.bands label).width (e,i)) => a (e,q.1) q.2)
      ((N.bandIndex label e).symm_apply_apply ⟨j,k⟩)
  right_inv a := by
    funext e k
    exact congrArg (a e) ((N.bandIndex label e).apply_symm_apply k)

/-- An old tensor reads the original bits at its own incident cables. -/
noncomputable def bandTables {R : Type*} (table : N.Tables R) : (N.bands label).Tables R :=
  fun v a x => table v (fun e k => let q := (N.bandIndex label e.val).symm k
    a ⟨(e.val,q.1), e.property⟩ q.2) x

/-- Splitting the bands preserves contraction against every external assignment. -/
theorem value_bands {R : Type*} [CommSemiring R] (table : N.Tables R) (x : Ports bits) :
    (N.bands label).value (N.bandTables label table) x = N.value table x := by
  unfold value
  exact Fintype.sum_equiv (N.bandAssignments label) _ _ fun _ => rfl

/-- Every weight depending only on the old cable charges the same total after splitting. -/
theorem weighted_bands (weight : N.Edge → ℝ) :
    ∑ c : (N.bands label).Edge, ((N.bands label).width c : ℝ) * weight c.1 =
      ∑ e, (N.width e : ℝ) * weight e := by
  change (∑ c : N.Edge × J, _) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  change (∑ j, ((N.bands label).width (e,j) : ℝ) * weight e) = _
  exact (Finset.sum_mul _ _ _).symm.trans (congrArg (· * weight e) (by exact_mod_cast N.sum_bands_width label e))

/-- The inherited old charge mask preserves charged length in any metric placement. -/
theorem chargedLength_bands {H : Type*} [PseudoMetricSpace H] (place : N.Site → H)
    (charged : N.Edge → Bool) :
    Epoch.chargedLength (N.bands label) place (fun c => charged c.1) =
      Epoch.chargedLength N place charged := by
  unfold Epoch.chargedLength
  simpa only [bands, mul_ite, mul_zero] using N.weighted_bands label
    (fun e => if charged e then dist (place (N.src e)) (place (N.dst e)) else 0)

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochGeodesic
section
/-!
# Actual oriented geodesic segments in the hyperbolic host

Every endpoint pair determines a geodesic with its midpoint as origin and
oppositely oriented ends. This file proves the assertion in the upper
half-plane using spatial hyperboloid coordinates. Equal radial distances
and equality in the triangle inequality force the two spatial vectors
to be negatives of each other.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Real UpperHalfPlane

/-- Affine orientation-preserving isometry sending the standard point to `c`. -/
noncomputable def shiftFactor (c z : UpperHalfPlane) : UpperHalfPlane :=
  c.re +ᵥ ((⟨c.im, c.im_pos⟩ : {y : ℝ // 0 < y}) • z)

/-- Inverse affine isometry from the local frame at `c` to the standard frame. -/
noncomputable def unshiftFactor (c z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨⟨(z.re - c.re) / c.im, z.im / c.im⟩, div_pos z.im_pos c.im_pos⟩

/-- Translation to the representative center is an isometry in one factor. -/
theorem shiftFactor_isometry (c : UpperHalfPlane) : Isometry (shiftFactor c) :=
  (isometry_real_vadd c.re).comp (isometry_pos_mul ⟨c.im,c.im_pos⟩)

/-- The inverse affine placement recovers every upper-half-plane point. -/
theorem shiftFactor_unshift (c z : UpperHalfPlane) : shiftFactor c (unshiftFactor c z) = z := by
  apply ext_re_im
  · rw [shiftFactor, vadd_re, pos_real_re]
    change c.re + c.im * ((z.re-c.re) / c.im) = z.re
    field_simp; ring
  · rw [shiftFactor, vadd_im, pos_real_im]
    change c.im * (z.im / c.im) = z.im
    field_simp

/-- The shifted hyperboloid origin is the specified center. -/
theorem shiftFactor_chart_origin (c : UpperHalfPlane) : shiftFactor c (tangentChart 0) = c := by
  apply ext_re_im <;> simp [shiftFactor, tangentChart, timeCoord, vadd_re, pos_real_re, vadd_im, pos_real_im]

/-- Recover the spatial coordinates of an arbitrary upper-half-plane point. -/
noncomputable def spatialCoords (z : UpperHalfPlane) : ℂ :=
  ⟨z.re / z.im, (z.re^2 + z.im^2 - 1) / (2*z.im)⟩

/-- The spatial chart covers the full upper half-plane. -/
theorem tangentChart_spatialCoords (z : UpperHalfPlane) : tangentChart (spatialCoords z) = z := by
  let x := z.re
  let y := z.im
  have hy : 0 < y := z.im_pos
  have htime : timeCoord (spatialCoords z) = (x^2+y^2+1)/(2*y) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    change √(1 + (x / y)^2 + ((x^2+y^2-1)/(2*y))^2)^2 = _
    rw [sq_sqrt (by positivity)]
    field_simp; ring
  have hd : timeCoord (spatialCoords z) - (spatialCoords z).im = 1/y := by
    rw [htime]; change _ - (x^2+y^2-1)/(2*y) = _; field_simp; ring
  apply ext_re_im
  · change (x/y) / (timeCoord (spatialCoords z) - (spatialCoords z).im) = x
    rw [hd]; field_simp
  · change 1 / (timeCoord (spatialCoords z) - (spatialCoords z).im) = y
    rw [hd, one_div_one_div]

private theorem tangentChart_radial (v : ℂ) :
    tangentLine (unitDirection v) (arsinh ‖v‖) = tangentChart v := by
  rw [tangentLine, sinh_arsinh, norm_smul_unitDirection]

private theorem factor_dist_radius (v : ℂ) :
    dist (tangentChart 0) (tangentChart v) = arsinh ‖v‖ := by
  have h := dist_tangentLine (unitDirection v) (unitDirection_norm _) 0 (arsinh ‖v‖)
  rw [tangentChart_radial, show tangentLine (unitDirection v) 0 = tangentChart 0 by simp [tangentLine]] at h
  simpa [abs_of_nonneg (arsinh_nonneg_iff.mpr (norm_nonneg v))] using h

private theorem factor_midpoint (a b : UpperHalfPlane) :
    ∃ c, dist c a = dist a b / 2 ∧ dist c b = dist a b / 2 := by
  let v := spatialCoords (unshiftFactor a b)
  let u := unitDirection v
  let r := arsinh ‖v‖
  have hr : 0 ≤ r := arsinh_nonneg_iff.mpr (norm_nonneg _)
  have ha : shiftFactor a (tangentLine u 0) = a := by simpa [tangentLine] using shiftFactor_chart_origin a
  have hb : shiftFactor a (tangentLine u r) = b := by
    rw [show tangentLine u r = tangentChart v from tangentChart_radial v]
    rw [show tangentChart v = unshiftFactor a b from tangentChart_spatialCoords _, shiftFactor_unshift]
  have hi : Isometry (fun t => shiftFactor a (tangentLine u t)) :=
    (shiftFactor_isometry a).comp (Isometry.of_dist_eq (fun x y => dist_tangentLine u (unitDirection_norm v) x y))
  have hd : dist a b = r := by rw [← ha, ← hb, hi.dist_eq 0 r, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hr]
  refine ⟨shiftFactor a (tangentLine u (r/2)), ?_, ?_⟩
  · rw [hd]
    calc
      _ = dist (shiftFactor a (tangentLine u (r/2))) (shiftFactor a (tangentLine u 0)) := by rw [ha]
      _ = _ := by rw [hi.dist_eq (r/2) 0,Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  · rw [hd,← hb,hi.dist_eq (r/2) r,Real.dist_eq,abs_of_nonpos (by linarith)]; ring

private theorem antipodal_of_radial_dist {v w : ℂ} {s : ℝ}
    (hv : dist (tangentChart 0) (tangentChart v) = s)
    (hw : dist (tangentChart 0) (tangentChart w) = s)
    (hvw : dist (tangentChart v) (tangentChart w) = 2*s) : v = -w := by
  have ht (x : ℂ) (h : dist (tangentChart 0) (tangentChart x) = s) : timeCoord x = cosh s := by
    rw [← h, cosh_dist_tangentChart]
    simp [timeCoord]
  have hdot := cosh_dist_tangentChart v w
  rw [hvw, ht v hv, ht w hw, cosh_two_mul, cosh_sq'] at hdot
  have hs (x : ℂ) (h : dist (tangentChart 0) (tangentChart x) = s) :
      x.re ^ 2 + x.im ^ 2 = sinh s ^ 2 := by
    rw [factor_dist_radius] at h
    rw [← h, sinh_arsinh, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsum : (v.re+w.re)^2 + (v.im+w.im)^2 = 0 := by
    nlinarith only [hs v hv, hs w hw, hdot, cosh_sq' s]
  apply Complex.ext <;> simp only [Complex.neg_re,Complex.neg_im]
  · nlinarith only [hsum, sq_nonneg (v.im+w.im)]
  · nlinarith only [hsum, sq_nonneg (v.re+w.re)]

/-- Any oriented factor segment has opposite endpoints on one unit-speed
geodesic through a common midpoint. This includes the zero-length case. -/
theorem exists_factor_midpoint_line (a b : UpperHalfPlane) :
    ∃ (c : UpperHalfPlane) (u : ℂ), ‖u‖ = 1 ∧
      shiftFactor c (tangentLine u (-(dist a b / 2))) = a ∧
      shiftFactor c (tangentLine u (dist a b / 2)) = b := by
  obtain ⟨c,ha,hb⟩ := factor_midpoint a b
  let v := spatialCoords (unshiftFactor c a)
  let w := spatialCoords (unshiftFactor c b)
  have hva : shiftFactor c (tangentChart v) = a := by dsimp only [v]; rw [tangentChart_spatialCoords,shiftFactor_unshift]
  have hwb : shiftFactor c (tangentChart w) = b := by dsimp only [w]; rw [tangentChart_spatialCoords,shiftFactor_unshift]
  have hv : dist (tangentChart 0) (tangentChart v) = dist a b / 2 := by
    rw [← (shiftFactor_isometry c).dist_eq,shiftFactor_chart_origin,hva,ha]
  have hw : dist (tangentChart 0) (tangentChart w) = dist a b / 2 := by
    rw [← (shiftFactor_isometry c).dist_eq,shiftFactor_chart_origin,hwb,hb]
  have hvw : dist (tangentChart v) (tangentChart w) = 2*(dist a b / 2) := by
    rw [← (shiftFactor_isometry c).dist_eq, hva, hwb]; ring
  have hanti := antipodal_of_radial_dist hv hw hvw
  rw [factor_dist_radius] at hw
  refine ⟨c, unitDirection w,unitDirection_norm _,?_,?_⟩
  · rw [← hw, tangentLine, sinh_neg, sinh_arsinh, _root_.neg_smul, norm_smul_unitDirection, ← hanti, hva]
  · rw [← hw, tangentChart_radial, hwb]

end Epoch

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0108x0
section


-- SOURCE OAI.Computability.BorderVNP.ParseBooleanLayout
section
/-! # Ternary factors for a shared Boolean circuit and weighted guesses

Only the distinguished unary factors need non-Boolean entries. Two private
wires, checked against their names, provide the two Boolean constants.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP (Ref)
open VPVNP.BooleanTranscript
open scoped Classical

variable {X W J : Type} {s : ℕ}

/-- Private guesses, intermediate Boolean gate values and two fixed Boolean constants. -/
abbrev Hidden (W : Type) (s : ℕ) := W ⊕ (Fin s ⊕ Bool)

/-- The gate constraints, constant checks, output acceptance and unary weight factors. -/
abbrev Tests (J : Type) (s : ℕ) := Fin s ⊕ (Bool ⊕ (Unit ⊕ J))

/-- Every Boolean gate test takes two operands and its output. All other tests are unary. -/
abbrev arity : Tests J s → ℕ := Sum.elim (fun _ => 3) (fun _ => 1)

def wire {k : ℕ} (emb : Fin k → Fin s) : Ref Bool (X ⊕ W) k → X ⊕ Hidden W s
  | .var (.inl x) => .inl x
  | .var (.inr w) => .inr (.inl w)
  | .gate i => .inr (.inr (.inl (emb i)))
  | .const b => .inr (.inr (.inr b))

def earlier (i : Fin s) (j : Fin i.val) : Fin s := ⟨j.val,j.isLt.trans i.isLt⟩

def gateArgs (i : Fin s) (g : Gate (X ⊕ W) i.val) : Fin 3 → X ⊕ Hidden W s :=
  match g with
  | .and a b => ![wire (earlier i) a, wire (earlier i) b, .inr (.inr (.inl i))]
  | .not a => ![wire (earlier i) a, .inr (.inr (.inr false)), .inr (.inr (.inl i))]

/-- Assignment of each local argument to its original variable. -/
def args (c : Circuit (X ⊕ W) s) (weighted : J → W) :
    (t : Tests J s) → Fin (arity t) → X ⊕ Hidden W s
  | .inl i => gateArgs i (BooleanRows.row c.program i)
  | .inr (.inl b) => fun _ => .inr (.inr (.inr b))
  | .inr (.inr (.inl _)) => fun _ => wire id c.output
  | .inr (.inr (.inr j)) => fun _ => .inr (.inl (weighted j))

variable {R : Type*} [CommSemiring R]

def gateOk {σ : Type} {k : ℕ} (g : Gate σ k) (z : Fin 3 → Bool) : Bool :=
  match g with
  | .and _ _ => (z 0 && z 1) == z 2
  | .not _ => (!z 0) == z 2

/-- The local tensor tables of the Boolean computation. -/
def factor (c : Circuit (X ⊕ W) s) (weight : J → Bool → R) :
    (t : Tests J s) → (Fin (arity t) → Bool) → R
  | .inl i => fun z => if gateOk (BooleanRows.row c.program i) z then 1 else 0
  | .inr (.inl b) => fun z => if z (0 : Fin 1) = b then 1 else 0
  | .inr (.inr (.inl _)) => fun z => if z (0 : Fin 1) then 1 else 0
  | .inr (.inr (.inr j)) => fun z => weight j (z (0 : Fin 1))

/-- A particular truth assignment before splitting variables across their occurrences. -/
def assignment (x : X → Bool) (w : W → Bool) (v : Fin s → Bool) (k : Bool → Bool) :
    X ⊕ Hidden W s → Bool := Sum.elim x (Sum.elim w (Sum.elim v k))

private theorem read_wire {k : ℕ} (emb : Fin k → Fin s) (r : Ref Bool (X ⊕ W) k)
    (x : X → Bool) (w : W → Bool) (v : Fin s → Bool) :
    assignment x w v id (wire emb r) = r.read id (Sum.elim x w) (v ∘ emb) := by
  cases r with
  | var a => cases a <;> rfl
  | gate i => rfl
  | const b => rfl

private theorem check_gate (i : Fin s) (g : Gate (X ⊕ W) i.val)
    (x : X → Bool) (w : W → Bool) (v : Fin s → Bool) :
    gateOk g (assignment x w v id ∘ gateArgs i g) =
      decide (g.eval (Sum.elim x w) (BooleanRows.before v i) = v i) := by
  cases g with
  | and a b =>
    change ((assignment x w v id (wire (earlier i) a) &&
      assignment x w v id (wire (earlier i) b)) == v i) = _
    rw [read_wire, read_wire]
    rfl
  | not a =>
    change ((!assignment x w v id (wire (earlier i) a)) == v i) = _
    rw [read_wire]
    rfl

/-- Multiplying all local factors enforces the Boolean transcript and its accepted output. -/
theorem factors_eq [Fintype J] (c : Circuit (X ⊕ W) s) (weighted : J → W) (weight : J → Bool → R)
    (x : X → Bool) (w : W → Bool) (v : Fin s → Bool) (k : Bool → Bool) :
    (∏ t, factor c weight t (assignment x w v k ∘ args c weighted t)) =
      if k = id then if v = c.program.run (Sum.elim x w) then
        (if c.eval (Sum.elim x w) then 1 else 0) * ∏ j, weight j (w (weighted j))
      else 0 else 0 := by
  classical
  let test (i : Fin s) := gateOk (BooleanRows.row c.program i)
    (assignment x w v k ∘ gateArgs i (BooleanRows.row c.program i))
  have expand :
      (∏ t, factor c weight t (assignment x w v k ∘ args c weighted t)) =
        (∏ i : Fin s, (if test i then 1 else 0 : R)) *
        ((∏ b : Bool, (if k b = b then 1 else 0 : R)) *
        ((if assignment x w v k (wire id c.output) then 1 else 0) *
          ∏ j, weight j (w (weighted j)))) := by
    simp only [test, Fintype.prod_sum_type, Fintype.prod_unique, factor, args,
      Function.comp_apply, assignment, Sum.elim_inl, Sum.elim_inr]
    rfl
  have constCheck : (∏ b : Bool, (if k b = b then 1 else 0 : R)) =
      if k = id then 1 else 0 := by
    rw [Fintype.prod_boole]
    congr 1
    exact propext ⟨fun h => funext h, fun h b => congrFun h b⟩
  rw [expand, constCheck]
  by_cases hk : k = id
  · subst k
    have good : (∀ i, test i = true) ↔ v = c.program.run (Sum.elim x w) := by
      simpa only [test, check_gate, decide_eq_true_eq] using
        (BooleanRows.rows_iff c.program (Sum.elim x w) v)
    simp only [Fintype.prod_boole, good]
    by_cases hv : v = c.program.run (Sum.elim x w)
    · subst v
      have out : assignment x w (c.program.run (Sum.elim x w)) id (wire id c.output) =
          c.eval (Sum.elim x w) := read_wire id c.output x w _
      simp [out]
    · simp [hv]
  · simp [hk]

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBooleanNetwork
section
/-! # Weighted Boolean verifiers as bounded-degree bit networks

The network sums over each original guess once. The checks fix the two constant
wires and all intermediate gate values, and the chains fix every copy bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP.BooleanTranscript
open scoped Classical

variable {X W J : Type} {s : ℕ} [Fintype X] [Fintype W] [Fintype J]

/-- The physical layout of the verifier and its unary weights. -/
noncomputable def layout (c : Circuit (X ⊕ W) s) (weighted : J → W) :
    Layout X (Hidden W s) (Tests J s) := Layout.ofArguments arity (args c weighted)

private theorem sum_split {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (f : (α ⊕ β → Bool) → R) :
    ∑ z, f z = ∑ a : α → Bool, ∑ b : β → Bool, f (Sum.elim a b) := by
  rw [← (Equiv.sumArrowEquivProdArrow α β Bool).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem sum_split_with {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    [Fintype (α ⊕ β → Bool)] [Fintype (α → Bool)] [Fintype (β → Bool)]
    (f : (α ⊕ β → Bool) → R) :
    ∑ z, f z = ∑ a : α → Bool, ∑ b : β → Bool, f (Sum.elim a b) := by
  convert (sum_split f) using 1
  · apply Finset.sum_congr (Finset.ext fun z => by simp)
    intros; rfl
  · apply Finset.sum_congr (Finset.ext fun a => by simp)
    intro a _
    apply Finset.sum_congr (Finset.ext fun b => by simp)
    intros; rfl

variable (c : Circuit (X ⊕ W) s) (weighted : J → W)

/-- Each accepted original guess contributes its product of unary weights. -/
theorem value_eq {R : Type*} [CommSemiring R] (weight : J → Bool → R) (x : X → Bool) :
    (layout c weighted).network.value ((layout c weighted).tables (factor c weight))
        (fun i _ => x i) =
      ∑ w : W → Bool, if c.eval (Sum.elim x w) then ∏ j, weight j (w (weighted j)) else 0 := by
  refine ((layout c weighted).network_value (factor c weight) x).trans ?_
  trans ∑ h : Hidden W s → Bool, ∏ t, factor c weight t (Sum.elim x h ∘ args c weighted t)
  · unfold Layout.contract
    apply Finset.sum_congr (Finset.ext fun h => by simp)
    intro h _
    apply Finset.prod_congr (Finset.ext fun t => by simp)
    intro t _
    rfl
  let contribution (h : Hidden W s → Bool) := ∏ t, factor c weight t
    (Sum.elim x h ∘ args c weighted t)
  refine (sum_split_with (α := W) (β := Fin s ⊕ Bool) contribution).trans ?_
  apply Finset.sum_congr (Finset.ext fun w => by simp)
  intro w _
  refine (sum_split_with (α := Fin s) (β := Bool) (fun h => contribution (Sum.elim w h))).trans ?_
  change (∑ v : Fin s → Bool, ∑ k : Bool → Bool, ∏ t, factor c weight t
    (assignment x w v k ∘ args c weighted t)) = _
  simp only [factors_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split <;> simp_all

/-- All vertices in the physical network have at most three incident endpoints. -/
theorem degree_bound (v : (layout c weighted).Site) :
    (Finset.univ.filter (fun e : (layout c weighted).Endpoint =>
      (layout c weighted).incident e = v)).card ≤ 3 := by
  have ht (t : Tests J s) : (layout c weighted).arity t ≤ 3 := by
    rcases t with i | t
    · exact le_rfl
    · exact Nat.le_add_right 1 2
  convert (layout c weighted).degree_le_three ht v using 2
  ext e
  simp

/-- Vertices, wires and external pins together have linear size. -/
theorem volume_bound :
    Fintype.card (layout c weighted).Site + Fintype.card (layout c weighted).Edge + Fintype.card X ≤
      20 * (Fintype.card X + Fintype.card W + Fintype.card J + s + 1) := by
  rw [Layout.volume_eq, Layout.uses_eq]
  change Fintype.card (Tests J s) + 3 * (∑ t : Tests J s, arity t) +
    3 * Fintype.card (X ⊕ Hidden W s) + Fintype.card X ≤ _
  simp [Tests, Hidden, arity, Fintype.sum_sum_type]
  omega

omit [Fintype X] [Fintype W] [Fintype J] in
/-- Every original table except the specified unary weight tables has Boolean entries. -/
theorem factor_zero_one {R : Type*} [CommSemiring R] (weight : J → Bool → R) (t : Tests J s)
    (h : ∀ j : J, t ≠ .inr (.inr (.inr j))) (z : Fin (arity t) → Bool) :
    factor c weight t z = 0 ∨ factor c weight t z = 1 := by
  rcases t with i | (b | (u | j))
  · simp only [factor]; split <;> simp
  · simp only [factor]; split <;> simp
  · simp only [factor]; split <;> simp
  · exact (h j rfl).elim

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBooleanPhysical
section
/-! # The physical degree and entry types of a Boolean verifier network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP.BooleanTranscript
open scoped Classical

variable {X W J : Type} {s : ℕ} [Fintype X] [Fintype W] [Fintype J]
variable (c : Circuit (X ⊕ W) s) (weighted : J → W)

/-- Every wire carries a single bit and every physical site has degree at most three. -/
theorem trivalent : (layout c weighted).network.Trivalent := by
  refine ⟨fun _ => rfl, fun v => ?_⟩
  unfold Crossing.Network.bitDegree
  convert degree_bound c weighted v using 2
  ext e
  rcases e with i | ⟨e,b⟩
  · simp [Layout.incident]
  · cases b <;> simp [Layout.incident]

/-- There is one distinct physical site per designated weight. -/
def weightSite : J ↪ (layout c weighted).Site where
  toFun j := .inl (.inr (.inr (.inr j)))
  inj' := by intro i j h; simpa using h

/-- The unique occurrence wire at a unary weight site. -/
noncomputable def weightEdge (j : J) : (layout c weighted).Edge :=
  .inr ((layout c weighted).slots.symm ⟨.inr (.inr (.inr j)), (0 : Fin 1)⟩)

/-- The occurrence wire enters the weight site. -/
theorem weightEdge_dst (j : J) :
    (layout c weighted).network.dst (weightEdge c weighted j) = weightSite c weighted j := by
  simp [weightEdge, weightSite, Layout.network]

variable {R : Type*} [CommSemiring R] (weight : J → Bool → R)

/-- The only value at a weighted site is its weight applied to its single incident bit. -/
theorem weight_table (j : J) (a p) :
    (layout c weighted).tables (factor c weight) (weightSite c weighted j) a p =
      weight j (a ⟨weightEdge c weighted j, Or.inr (weightEdge_dst c weighted j)⟩ 0) := rfl

/-- Every entry at every other physical vertex is zero or one. -/
theorem other_tables_zero_one (v : (layout c weighted).Site)
    (hv : ∀ j, v ≠ weightSite c weighted j) (a p) :
    (layout c weighted).tables (factor c weight) v a p = 0 ∨
      (layout c weighted).tables (factor c weight) v a p = 1 := by
  rcases v with t | (u | (i | u))
  · exact factor_zero_one c weight t (fun j h => hv j (congrArg Sum.inl h)) _
  · cases u with
    | inl x => simp only [Layout.tables]; split <;> simp
    | inr w => exact Or.inr rfl
  · rcases i with ⟨u,i⟩
    simp only [Layout.tables]
    split <;> simp
  · exact Or.inr rfl

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochEndpoints
section
/-!
# Endpoint tolerance inside direction and position bins

For either orientation of a segment, two configurations in the same bin
give close terminal points. The proof uses the uniform hook estimate
between the spatial hyperboloid chart and the true geodesic, followed by
uniform continuity of the chart on the compact lifted configuration set.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Metric Set MeasureTheory

variable {I : Type*} [Fintype I]

omit [Fintype I] in
/-- The placed chart varies continuously with both the center and the tangent
coordinate. This uses Mathlib's product and hyperbolic topologies. -/
theorem continuous_placed_chart :
    Continuous (fun cv : HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) =>
      shiftTo cv.1 (productChart cv.2)) := by
  have hc : Continuous tangentChart := (LipschitzWith.of_dist_le_mul (K := 1)
    (fun v w => by simpa using dist_tangentChart_le v w)).continuous
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  have hcenter := (PiLp.continuous_apply (p := 2) (β := fun _ : I => UpperHalfPlane) i).comp
    (continuous_fst (Y := PiLp 2 fun _ : I => ℂ))
  have hcoord := hc.comp ((PiLp.continuous_apply (p := 2) (β := fun _ : I => ℂ) i).comp
    (continuous_snd (X := HyperbolicHost I)))
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun cv : HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) =>
    ((cv.1 i).re : ℂ) + (cv.1 i).im • ((tangentChart (cv.2 i) : UpperHalfPlane) : ℂ))
  exact (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_re.comp hcenter)).add
    ((UpperHalfPlane.continuous_im.comp hcenter).smul (UpperHalfPlane.continuous_coe.comp hcoord))

/-- At every positive, sufficiently small scale one can choose null-frontier
bins so that both true endpoints of each oriented segment are within
`η * s` of the corresponding endpoints of its representative, including
zero-speed surface components. -/
theorem exists_endpointBins {G X : Type*} [Group G] [Fintype G] [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ] {S : Set X} (hS : IsCompact S)
    (center : X → HyperbolicHost I) (v : X → PiLp 2 (fun _ : I => ℂ))
    (hc : ContinuousOn center S) (hv : ContinuousOn v S) (hunit : ∀ x ∈ S, ‖v x‖ ≤ 1)
    {η s : ℝ} (hη : 0 < η) (hs : 0 < s)
    (hhook : ∀ d : PiLp 2 (fun _ : I => ℂ), ‖d‖ ≤ 1 →
      dist (productChart (s • d)) (productLine d s) ≤ η/3*s) :
    ∃ bins : DirectionBins G X,
      (∀ b, MeasurableSet (bins.code ⁻¹' {b}) ∧ μ (frontier (bins.code ⁻¹' {b})) = 0) ∧
      (∀ x ∈ S, ∀ y, bins.code x = bins.code y → dist x y < 1) ∧
      ∀ x ∈ S, ∀ y ∈ S, bins.code x = bins.code y → ∀ positive : Bool,
        let dir := fun z => if positive then v z else -v z
        dist (shiftTo (center x) (productLine (dir x) s))
          (shiftTo (center y) (productLine (dir y) s)) ≤ η * s := by
  let d (b : Bool) (x : X) := if b then v x else -v x
  let chart (b : Bool) (x : X) := shiftTo (center x) (productChart (s • d b x))
  let endpoint (b : Bool) (x : X) := shiftTo (center x) (productLine (d b x) s)
  have tol (b : Bool) (x : X) (hx : x ∈ S) :
      dist (chart b x) (endpoint b x) ≤ (η / 3) * s := by
    dsimp only [chart, endpoint]
    rw [(shiftTo_isometry (center x)).dist_eq]
    apply hhook
    cases b <;> simpa [d] using hunit x hx
  have cont (b : Bool) : ContinuousOn (chart b) S := by
    change ContinuousOn ((fun cv : HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) =>
      shiftTo cv.1 (productChart cv.2)) ∘ (fun z => (center z, s • d b z))) S
    apply continuous_placed_chart.continuousOn.comp (t := univ) _ (mapsTo_univ _ _)
    apply hc.prodMk
    apply (continuous_const_smul s).comp_continuousOn
    cases b <;> [exact hv.neg; exact hv]
  have scale (b : Bool) := uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous (cont b))
    (η/3*s) (mul_pos (by positivity) hs)
  choose δ hδ hdiam using scale
  obtain ⟨bins, hnull, hfine⟩ := exists_directionBins (G := G) μ hS
    (lt_min (lt_min (hδ true) (hδ false)) (show (0 : ℝ) < 1 by norm_num))
  refine ⟨bins, hnull, fun x hx y he => (hfine x hx y he).trans_le (min_le_right _ _), ?_⟩
  intro x hx y hy he b
  have hxy := (hfine x hx y he).trans_le (min_le_left _ _)
  have hxy' : dist x y < δ b := by cases b <;> exact lt_of_lt_of_le hxy (by simp)
  have hcxy := hdiam b x hx y hy hxy'
  have ht := dist_triangle4 (endpoint b x) (chart b x) (chart b y) (endpoint b y)
  change dist (endpoint b x) (endpoint b y) ≤ η*s
  rw [dist_comm (endpoint b x) (chart b x)] at ht
  linarith only [ht, hcxy, tol b x hx, tol b y hy]

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochCrossingBins
section
/-!
# Canonical endpoint bins for the signed directions

For a compact window of the hyperbolic product and a prescribed multiset
of component speeds, the ideal position law and independent Haar-angle law
supply finite addresses with the properties used in (6.3): signed flips
permute addresses, preserve their probabilities, and preserve null-boundary
tests. Actual segment endpoints in a common bin are uniformly close for
both orientations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open MeasureTheory Set

variable {D : ℕ}

/-- The product of the ideal center law and the speed/angle law in one class. -/
noncomputable def configurationLaw (position : Measure (HyperbolicHost (Cube D)))
    (speed : Cube D → ℝ) := position.prod (idealDirectionLaw speed)

/-- Canonical bins on the actual hyperbolic configuration space, with each
`A_j` and the exact ideal probabilities exported together. -/
theorem canonical_crossing_bins {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Ioc (0 : ℝ) h, ∀ (position : Measure (HyperbolicHost (Cube D))) [SFinite position]
      (speed : Cube D → ℝ) {K : Set (HyperbolicHost (Cube D))}, IsCompact K → ∃ (n : ℕ)
      (code : HyperbolicHost (Cube D) × Direction D ℂ → Fin n) (A : Fin D → Equiv.Perm (Fin n)),
      (∀ j c v, code (c, signedFlip j v) = A j (code (c,v))) ∧
      (∀ b, MeasurableSet (code ⁻¹' {b}) ∧ configurationLaw position speed (frontier (code ⁻¹' {b})) = 0) ∧
      (∀ j b, configurationLaw position speed (code ⁻¹' {A j b}) = configurationLaw position speed (code ⁻¹' {b})) ∧
      (∀ c ∈ K, ∀ v : Direction D ℂ, ‖v‖ = 1 → Function.Injective (fun j => A j (code (c,v)))) ∧
      ∀ c ∈ K, ∀ c' ∈ K, ∀ v v' : Direction D ℂ, ‖v‖ ≤ 1 → ‖v'‖ ≤ 1 →
        code (c,v) = code (c',v') → ∀ b : Bool,
          dist (shiftTo c (productLine (if b then v else -v) s))
            (shiftTo c' (productLine (if b then v' else -v') s)) ≤ η*s := by
  classical
  obtain ⟨h,hh,hhook⟩ := uniform_product_hooks (I := Cube D) (show 0 < η/3 by positivity)
  refine ⟨h,hh,?_⟩
  intro s hs position inst speed K hK
  let G := signedFactorGroup (Cube D)
  let H := HyperbolicHost (Cube D)
  let V := Direction D ℂ
  let μ := configurationLaw position speed
  let : Fintype G := Fintype.ofFinite _
  let : MulAction G H := {
    smul := fun _ c => c
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  let : ContinuousConstSMul G H := ⟨fun _ => continuous_id⟩
  let : SFinite μ := by dsimp [μ, configurationLaw]; infer_instance
  let : SMulInvariantMeasure G (H × V) μ := {
    measure_preimage_smul := fun g {E} hE => by
      have hdir := measurePreserving_smul g (idealDirectionLaw speed)
      have h := (MeasurePreserving.id position).prod hdir
      exact h.measure_preimage hE.nullMeasurableSet }
  let S := K ×ˢ Metric.closedBall (0 : V) 1
  have hS : IsCompact S := hK.prod (isCompact_closedBall _ _)
  obtain ⟨bins,hnull,hfine,hend⟩ := exists_endpointBins (G := G) μ hS Prod.fst Prod.snd
    continuous_fst.continuousOn continuous_snd.continuousOn
    (fun x hx => by simpa [Metric.mem_closedBall] using hx.2) hη hs.1 (hhook s ⟨hs.1.le,hs.2⟩)
  let e := Fintype.equivFin bins.Address
  choose g hg using (exists_signedFactor_smul (D := D))
  let perm (j : Fin D) := e.symm.trans ((bins.perm (g j)).trans e)
  let code := e ∘ bins.code
  have hcode (a : bins.Address) : code ⁻¹' {e a} = bins.code ⁻¹' {a} := by
    ext x
    exact e.injective.eq_iff
  refine ⟨_,code,perm,?_,?_,?_,?_,?_⟩
  · intro j c v
    have he := bins.equivariant (g j) (c,v)
    change bins.code (c, g j • v) = _ at he
    rw [hg] at he
    simpa only [code, perm, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply] using congrArg e he
  · intro b
    obtain ⟨a,rfl⟩ := e.surjective b
    rw [hcode]
    exact hnull a
  · intro j b
    obtain ⟨a,rfl⟩ := e.surjective b
    simp only [perm, Equiv.trans_apply, Equiv.symm_apply_apply, hcode]
    exact bins.ideal_mass μ (g j) a
  · intro c hc v hu j k hjk
    by_contra hj
    let vj := signedFlip j v
    let vk := signedFlip k v
    have hjn : ‖vj‖ = 1 := (signedFlip_orthonormal v hu).1 j
    have hkn : ‖vk‖ = 1 := (signedFlip_orthonormal v hu).1 k
    have he : bins.code (c,vj) = bins.code (c,vk) := by
      have e1 := bins.equivariant (g j) (c,v)
      have e2 := bins.equivariant (g k) (c,v)
      change bins.code (c,g j • v) = _ at e1
      change bins.code (c,g k • v) = _ at e2
      rw [hg] at e1 e2
      have e3 := e.injective (by simpa only [perm, code, Equiv.trans_apply, Function.comp_apply,
        Equiv.symm_apply_apply] using hjk)
      exact e1.trans (e3.trans e2.symm)
    have hdist := hfine (c,vj) ⟨hc,by simpa [Metric.mem_closedBall] using hjn.le⟩ (c,vk) he
    rw [dist_prod_same_left, dist_eq_norm] at hdist
    have hs : ‖vj - vk‖^2 = 2 := by
      rw [norm_sub_sq_real, hjn, hkn, signedFlip_orthogonal hj]
      norm_num
    nlinarith only [hs, hdist, norm_nonneg (vj-vk)]
  · intro c hc c' hc' v v' hv hv' he b
    apply hend (c,v) ⟨hc,by simpa [Metric.mem_closedBall] using hv⟩
      (c',v') ⟨hc',by simpa [Metric.mem_closedBall] using hv'⟩ (e.injective he) b

end Epoch

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0106x0
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalPins
section
/-!
# Binary pin fields and padded residue indices

A pin stores one finite-field basis coordinate followed by the Laurent
exponents, all in fixed-width binary fields. Adding the box radius encodes
signed exponents. Extra binary words are rejected by coordinate range tests,
so a program never indexes an array by the entire matrix index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open ResiduePins ResidueBox VPVNP.RAMSerialization VPVNP.BurstRAM
open scoped Classical

/-- One binary field encoding each allowed index exactly once. -/
structure PinCodec (I : Type*) (d : ℕ) where
  /-- Canonical pin bits for the index. -/
  encode : I → Fin d → Bool
  /-- Range-check all fields and recover the index, or reject the word. -/
  decode : (Fin d → Bool) → Option I
  /-- Successful words have exactly one canonical representation. -/
  decode_eq_some : ∀ b i, decode b = some i ↔ b = encode i

variable {h β H w : ℕ}

/-- The basis address, shifted time exponent and shifted parameter exponents, in field order. -/
def pinWords (hβ : β ≤ 2^w) (hH : 2*H < 2^w) (i : Index (Fin β) (Fin h) H) :
    Fin (h+2) → Word w :=
  let x (k : Option (Fin h)) : Word w :=
    ⟨(i.2.val k + H).toNat, by
      have bound : i.2.val k ≤ H := by cases k with
        | none => exact i.2.property.1.2
        | some j => exact (i.2.property.2 j).2
      omega⟩
  Fin.cons (i.1.castLE hβ) (Fin.cons (x none) fun j => x (some j))

/-- Admissible binary fields for a pin, with nonnegative parameter exponents. -/
def within (β H : ℕ) (a : Fin (h+2) → Word w) : Prop :=
  (a 0).val < β ∧ (a 1).val ≤ 2*H ∧
    ∀ j : Fin h, H ≤ (a j.succ.succ).val ∧ (a j.succ.succ).val ≤ 2*H

def wordsIndex (a : Fin (h+2) → Word w) (ha : within β H a) : Index (Fin β) (Fin h) H :=
  (⟨(a 0).val, ha.1⟩, ⟨fun k => match k with
    | none => ((a 1).val : ℤ) - H
    | some j => ((a j.succ.succ).val : ℤ) - H, by
      refine ⟨⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
      · change - (H : ℤ) ≤ ((a 1).val : ℤ) - H
        omega
      · change ((a 1).val : ℤ) - H ≤ H
        have := ha.2.1; omega
      · change 0 ≤ ((a j.succ.succ).val : ℤ) - H
        have := (ha.2.2 j).1; omega
      · change ((a j.succ.succ).val : ℤ) - H ≤ H
        have := (ha.2.2 j).2; omega⟩)

theorem pinWords_valid (hβ : β ≤ 2^w) (hH : 2*H < 2^w) (i : Index (Fin β) (Fin h) H) :
    within β H (pinWords hβ hH i) := by
  refine ⟨by simp [pinWords], ?_, fun j => ?_⟩
  · change (i.2.val none + H).toNat ≤ 2*H
    have := i.2.property.1.2; omega
  · change H ≤ (i.2.val (some j) + H).toNat ∧ (i.2.val (some j) + H).toNat ≤ 2*H
    have := i.2.property.2 j; omega

theorem wordsIndex_pinWords (hβ : β ≤ 2^w) (hH : 2*H < 2^w)
    (i : Index (Fin β) (Fin h) H) : wordsIndex (pinWords hβ hH i) (pinWords_valid ..) = i := by
  apply Prod.ext
  · apply Fin.ext; rfl
  · apply Subtype.ext; funext k
    cases k with
    | none =>
      change (((i.2.val none + H).toNat : ℕ) : ℤ) - H = i.2.val none
      have := i.2.property.1.1; omega
    | some j =>
      change (((i.2.val (some j) + H).toNat : ℕ) : ℤ) - H = i.2.val (some j)
      have := (i.2.property.2 j).1; omega

theorem pinWords_wordsIndex (hβ : β ≤ 2^w) (hH : 2*H < 2^w)
    (a : Fin (h+2) → Word w) (ha : within β H a) : pinWords hβ hH (wordsIndex a ha) = a := by
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) j
  · apply Fin.ext; rfl
  · apply Fin.ext; change (((a 1).val : ℤ) - H + H).toNat = (a 1).val; simp
  · apply Fin.ext
    change (((a i.succ.succ).val : ℤ) - H + H).toNat = (a i.succ.succ).val
    simp

/-- Explicit coding used by the live and substituted pins of a numbered
residue chart. Only individual `w`-bit words are decoded. -/
noncomputable def boxPinCodec (h : ℕ) (hβ : β ≤ 2^w) (hH : 2*H < 2^w) :
    PinCodec (Index (Fin β) (Fin h) H) ((h+2)*w) where
  encode i := arrayBits _ _ (pinWords hβ hH i)
  decode b :=
    let a := (arrayBits _ _).symm b
    if ha : within β H a then some (wordsIndex a ha) else none
  decode_eq_some b i := by
    let a := (arrayBits _ _).symm b
    change (if ha : within β H a then some (wordsIndex a ha) else none) = some i ↔ _
    constructor
    · split_ifs with ha
      · intro he
        obtain rfl := Option.some.inj he
        rw [pinWords_wordsIndex]
        exact ((arrayBits _ _).apply_symm_apply _).symm
      · simp
    · rintro rfl
      have he : a = pinWords hβ hH i := (arrayBits _ _).symm_apply_apply _
      have ha : within β H a := he ▸ pinWords_valid hβ hH i
      rw [dite_eq_left ha]
      congr 1
      simpa only [he] using wordsIndex_pinWords hβ hH i

/-- The box codec accepts exactly when its decoded words pass the component range checks. -/
theorem boxPinCodec_decode_isSome_iff (hβ : β ≤ 2^w) (hH : 2*H < 2^w)
    (b : Fin ((h+2)*w) → Bool) :
    ((boxPinCodec h hβ hH).decode b).isSome = true ↔ within β H ((arrayBits (h+2) w).symm b) := by
  simp only [boxPinCodec]
  split_ifs <;> simp_all

/-- A chosen bit of a chosen pin field is an actual little-endian array bit. -/
theorem boxPinCodec_encode_word_get (hβ : β ≤ 2^w) (hH : 2*H < 2^w)
    (i : Index (Fin β) (Fin h) H) (f : Fin (h+2)) (j : Fin w) :
    (boxPinCodec h hβ hH).encode i (finProdFinEquiv (f,j)) =
      VPVNP.RAMSerialization.wordBits w (pinWords hβ hH i f) j := arrayBits_at ..

/-- Extending a contribution by zero on all rejected binary indices preserves
its finite sum. This includes all extra rows of the padded matrix. -/
theorem PinCodec.sum_decode {I A : Type*} [Fintype I] [AddCommMonoid A] {d : ℕ}
    (codec : PinCodec I d) (f : I → A) :
    ∑ b, (codec.decode b).elim 0 f = ∑ i, f i := by
  have henc (i) := (codec.decode_eq_some (codec.encode i) i).mpr rfl
  let inc : I ↪ (Fin d → Bool) := ⟨codec.encode, fun i j he =>
    Option.some.inj ((henc i).symm.trans (he ▸ henc j))⟩
  calc
    _ = ∑ b ∈ Finset.univ.map inc, (codec.decode b).elim 0 f := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro b _ hb
      cases h : codec.decode b with
      | none => rfl
      | some i =>
        exact (hb (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, ((codec.decode_eq_some _ _).mp h).symm⟩)).elim
    _ = _ := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (codec.decode (codec.encode i)).elim 0 f = _
      rw [henc]
      rfl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEvaluator
section
/-!
# The evaluator with independent substituted and live indices

Section 11 first guesses the substituted index and one assigned network term.
Only after aggregating the team's gadget and parameter counts does it read
one Fourier matrix entry. This module computes the integer path sum of these
choices and proves its reduction is the corresponding column of the matrix.
Unassigned binary index codes contribute zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open ResiduePins ResidueFourier Module
open scoped BigOperators Classical

variable {σ β ι Team Gadget E K : Type*} [Fintype σ] [Fintype β] [Fintype ι]
    [Fintype Team] [Fintype Gadget] [Field E] [Field K] [Fintype K]
    {p H q b pinBits : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- A fully assigned term supplies each individual unary use bit and each
team's count of every fixed gadget position. -/
structure Tally (Team Param Gadget : Type*) (b : ℕ) where
  /-- Selected parameter powers, separated by substituted batch. -/
  powers : Team → Param → Fin b → Bool
  /-- Occurrence counts for gadget entries, including zero-valued entries. -/
  counts : Team → Gadget → ℕ

/-- Sum the parameter exponents across the teams exactly once. -/
noncomputable def Tally.exponents (t : Tally Team σ Gadget b) : σ →₀ ℕ :=
  ∑ team, batchExponent (t.powers team)

/-- Reconstruct the coefficient of a fully assigned term from the scalar subtotals. -/
noncomputable def Tally.coefficient (values : Gadget → E) (t : Tally Team σ Gadget b) : E :=
  ∏ g, values g ^ (∑ team, t.counts team g)

/-- The finite integer evaluation mode for a supplied live pin. Its physical
branches choose the row, assigned term, interpolation grid, and threshold. -/
noncomputable def evaluationMode (B : Basis β (ZMod p) E) (φ : E →ₐ[ZMod p] K)
    (enc : K ≃ Fin (Fintype.card K)) (projection : β → K →ₗ[ZMod p] ZMod p)
    (g : ι → MvPolynomial (Option σ) E) (values : Gadget → E)
    {Path : Index β σ H → Type*} [∀ i, Fintype (Path i)]
    (assigned : ∀ i, Path i → Tally Team σ Gadget b) (q : ℕ)
    (codec : PinCodec (Index β σ H) pinBits) (h : Index β σ H) : ℤ :=
  ∑ bin, (codec.decode bin).elim 0 (fun i => ∑ path, ∑ guess : EntryChoices σ K p,
    let t := assigned i path
    entryBranch B φ enc projection q g (t.coefficient values) t.exponents i h guess)

/-- For every live pin, reduction of the full evaluation mode is the sum
of the selected entries of the actual substituted row polynomials. The
coordinate advice is independent of all expansion and pin guesses. -/
theorem evaluationMode_reduction (B : Basis β (ZMod p) E) (φ : E →ₐ[ZMod p] K)
    (enc : K ≃ Fin (Fintype.card K)) (g : ι → MvPolynomial (Option σ) E)
    (hq : 0 < q) (hwidth : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ)
    (values : Gadget → E) {Path : Index β σ H → Type*} [∀ i, Fintype (Path i)]
    (assigned : ∀ i, Path i → Tally Team σ Gadget b) (codec : PinCodec (Index β σ H) pinBits) :
    ∃ projection : β → K →ₗ[ZMod p] ZMod p, ∀ h,
      (evaluationMode B φ enc projection g values assigned q codec h : ZMod p) =
        ∑ i, pinEntry (entryWeight p B H q hq g) i h
          (∑ path, MvPolynomial.monomial (assigned i path).exponents
            ((assigned i path).coefficient values)) := by
  obtain ⟨projection, _, correct⟩ := exists_entry_reader (σ := σ) (ι := ι) B φ enc
  refine ⟨projection, fun h => ?_⟩
  rw [evaluationMode, codec.sum_decode]
  simp only [map_sum, pinEntry_monomial, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun path _ => ?_
  simpa only [Int.cast_sum] using
    (correct H q hq g hwidth ((assigned i path).coefficient values)
      (assigned i path).exponents i h).symm

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCellLeaves
section
/-! # Reading the expanded factors in one private cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing

/-- The three events recorded by the bit checker after it reads the private
assignment and routes any selector subsequence. -/
inductive Leaf (Param Gadget : Type*)
  | check (accepted : Bool)
  | scalar (position : Gadget)
  | power (parameter : Param) (place : ℕ) (selected : Bool)
  deriving DecidableEq

variable {Param Gadget E : Type*}

/-- A scalar entry is counted independently of its value. Only a failed
Boolean gate, equality, histogram or pin test rejects the assignment. -/
def Leaf.accepted : Leaf Param Gadget → Bool
  | .check ok => ok
  | .scalar .. | .power .. => true

/-- A surviving unary factor supplies its parameter and the binary power
that it contributed. -/
def Leaf.powerEvent : Leaf Param Gadget → Option (Param × ℕ)
  | .power p j true => some (p, 2 ^ j)
  | _ => none

/-- A lookup of a fixed table records its exact position. -/
def Leaf.scalarEvent : Leaf Param Gadget → Option Gadget
  | .scalar g => some g
  | _ => none

/-- Mathematical tagged value of one expanded local observation. -/
noncomputable def Leaf.entry : Leaf Param Gadget → Entry Param Gadget
  | .check b => if b then 1 else 0
  | .scalar g => gadget g
  | .power p j b => unary p j b

/-- Accumulate the actual selected powers in a polynomial exponent. -/
noncomputable def powerCounts (ls : List (Leaf Param Gadget)) : Param →₀ ℕ :=
  ((ls.filterMap Leaf.powerEvent).map (fun z => Finsupp.single z.1 z.2)).sum

/-- Accumulate each occurrence of a gadget position, including repetitions. -/
noncomputable def scalarCounts (ls : List (Leaf Param Gadget)) : Gadget →₀ ℕ :=
  ((ls.filterMap Leaf.scalarEvent).map (fun g => Finsupp.single g 1)).sum

private theorem passed_mul (x y : Param →₀ ℕ) (a b : Gadget →₀ ℕ) :
    passed x a * passed y b = passed (x+y) (a+b) := rfl

/-- A private scan's Boolean flag and counter arrays recover the same
tagged product as multiplying every expanded local factor separately. -/
theorem list_entries (ls : List (Leaf Param Gadget)) :
    (ls.map Leaf.entry).prod =
      if ls.all Leaf.accepted then passed (powerCounts ls) (scalarCounts ls) else 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    cases h : ls.all Leaf.accepted <;> cases l with
    | check b =>
      cases b <;> simp [ih, h, Leaf.entry, Leaf.accepted, powerCounts, scalarCounts,
        List.filterMap_cons, Leaf.powerEvent, Leaf.scalarEvent]
    | scalar g =>
      simp [ih, h, Leaf.entry, Leaf.accepted, gadget, passed_mul, powerCounts, scalarCounts,
        List.filterMap_cons, Leaf.powerEvent, Leaf.scalarEvent]
    | power p j b =>
      cases b <;> simp [ih, h, Leaf.entry, Leaf.accepted, unary, passed_mul, powerCounts,
        scalarCounts, List.filterMap_cons, Leaf.powerEvent, Leaf.scalarEvent]

/-- The local check on a passing assignment forces *both* tallies to their
unique values. Passing a zero gadget scalar cannot change these tallies. -/
theorem claimed_iff (ls : List (Leaf Param Gadget)) (μ : Param →₀ ℕ) (δ : Gadget →₀ ℕ) :
    (ls.map Leaf.entry).prod = passed μ δ ↔
      ls.all Leaf.accepted = true ∧ powerCounts ls = μ ∧ scalarCounts ls = δ := by
  rw [list_entries]
  cases h : ls.all Leaf.accepted <;> simp [passed]

variable {A D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} [CommSemiring E]

/-- The existing physical profile tables can be run directly on counter
records. At their origin and terminals the tests are Boolean, and inside
the term bank they multiply the records of the chosen one-copy table. -/
theorem interpret_profile (N : Fin A → Network D P bits)
    (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)
    (j : ℕ) (p : Fin A → ℕ) (first : P) (tags : ∀ a, (N a).Tables (Entry Param Gadget))
    (values : Gadget → E) (site : (Profile.network N place hball j p).Site) (y x) :
    interpret values (Profile.tables N place hball j p first tags site y x) =
      Profile.tables N place hball j p first (fun a v z e => interpret values (tags a v z e))
        site y x :=
  Profile.map_tables N place hball j p first tags (interpret values) site y x

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMTapeSuccessorCap
section


/-!
# Comparing the successor cost with its cap

The cost and the cap arrive least-significant bit first. Subtracting the cap
with an initial borrow of one tests whether the cost is at most the cap.
Each pair of popped bits is saved and later returned to its original stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorCap

open TapeWord BurstRAM

/-- Control states for subtracting the cap with an initial borrow, restoring both operands, and
reporting whether the cost fits. -/
inductive State where
  | left (borrow : Bool)
  | right (borrow x : Bool)
  | saveLeft (borrow x y : Bool)
  | saveRight (borrow y : Bool)
  | restore (borrow : Bool)
  | takeRight (borrow x : Bool)
  | putLeft (borrow x y : Bool)
  | putRight (borrow y : Bool)
  | done (withinCap : Bool)
  | reject
  deriving DecidableEq, Fintype

/-- The scratch ports `.tmp` and `.out` save the left and right inputs. -/
def code : StackCode ScanPort State
  | .left c => .pop .left fun b => b.elim (.restore c) (.right c)
  | .right c x => .pop .right fun b => b.elim .reject fun y => .saveLeft (subBit c x y).2 x y
  | .saveLeft c x y => .push .tmp x (.saveRight c y)
  | .saveRight c y => .push .out y (.left c)
  | .restore c => .pop .tmp fun b => b.elim (.done c) (.takeRight c)
  | .takeRight c x => .pop .out fun b => b.elim .reject (.putLeft c x)
  | .putLeft c x y => .push .left x (.putRight c y)
  | .putRight c y => .push .right y (.restore c)
  | .done _ => .halt true
  | .reject => .halt false

private theorem update_stacks (x y t u word : List Bool) (k : ScanPort) :
    Function.update (scanStacks x y t u) k word = match k with
      | .left => scanStacks word y t u
      | .right => scanStacks x word t u
      | .tmp => scanStacks x y word u
      | .out => scanStacks x y t word := by
  funext j; cases k <;> cases j <;> simp [scanStacks]

local macro "cap_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none, update_stacks])

private theorem save_run (c : Bool) (x y t u : List Bool) (hlen : x.length = y.length) :
    StackRuns code (4 * x.length + 1) (.left c) (scanStacks x y t u)
      (.restore (subScan c x y).2) (scanStacks [] [] (x.reverse ++ t) (y.reverse ++ u)) := by
  induction x generalizing c y t u with
  | nil =>
    have hy := List.length_eq_zero_iff.mp hlen.symm
    subst y
    cap_step
    exact .nil ..
  | cons x xs ih =>
    cases y with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
        List.singleton_append, subScan, scan]
      cap_step
      cap_step
      cap_step
      cap_step
      exact ih _ _ _ _ (Nat.succ.inj hlen)

private theorem restore_run (c : Bool) (x y t u : List Bool) (hlen : t.length = u.length) :
    StackRuns code (4 * t.length + 1) (.restore c) (scanStacks x y t u)
      (.done c) (scanStacks (t.reverse ++ x) (u.reverse ++ y) [] []) := by
  induction t generalizing x y u with
  | nil =>
    have hu := List.length_eq_zero_iff.mp hlen.symm
    subst u
    cap_step
    exact .nil ..
  | cons a t ih =>
    cases u with
    | nil => simp at hlen
    | cons b u =>
      simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      cap_step
      cap_step
      cap_step
      cap_step
      exact ih _ _ _ (Nat.succ.inj hlen)

/-- Exactly eight stack instructions per bit and two empty pops. The final
state holds the unsigned comparison and all four stacks have their entry values. -/
theorem run (x y : List Bool) (hlen : x.length = y.length) :
    StackRuns code (8 * x.length + 2) (.left true) (scanStacks x y [] [])
      (.done (decide (value x ≤ value y))) (scanStacks x y [] []) := by
  have hb : (subScan true x y).2 = decide (value x ≤ value y) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [Bool.toNat_true, Nat.lt_succ_iff, decide_eq_true_eq] using
      subScan_borrow (c := true) hlen
  have hf := save_run true x y [] [] hlen
  have hr := restore_run (subScan true x y).2 [] [] x.reverse y.reverse (by simpa)
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, hb] at hf hr
  convert hf.trans hr using 1
  omega

theorem word_run {w : ℕ} (cost cap : Word w) :
    StackRuns code (8 * w + 2) (.left true) (scanStacks (wordBits cost) (wordBits cap) [] [])
      (.done (decide (cost.val ≤ cap.val))) (scanStacks (wordBits cost) (wordBits cap) [] []) := by
  simpa only [length_wordBits, value_wordBits] using run (wordBits cost) (wordBits cap) (by simp)

/-- A caller can use any four distinct ports. The entire caller stack bank
is restored, and the caller can use the terminal flag to select its continuation. -/
theorem run_lift {K Q : Type*} [DecidableEq K] {target : StackCode K Q}
    (ports : ScanPort → K) (hp : Function.Injective ports) (labels : State → Q)
    (rows : ∀ q, (code q).returns = false → target (labels q) = (code q).rename ports labels)
    (s : Stacks K) (hlen : (s (ports .left)).length = (s (ports .right)).length)
    (ht : s (ports .tmp) = []) (hu : s (ports .out) = []) :
    StackRuns target (8 * (s (ports .left)).length + 2) (labels (.left true)) s
      (labels (.done (decide (value (s (ports .left)) ≤ value (s (ports .right)))))) s := by
  have he := installStacks_eq hp s (scanStacks (s (ports .left)) (s (ports .right)) [] [])
    (by intro k; cases k <;> first | rfl | exact ht | exact hu)
  simpa only [he] using (run _ _ hlen).lift ports hp labels s rows

end RAMTape.SuccessorCap

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMTapeNamed
section


/-!
# Named stack ports for the literal coefficient machine

Port zero receives the raw input tape. All other labels in the finite bank
are sent to distinct positive ports, so a program can be compiled directly
from its named stack control. Renaming preserves each branch's halting bound
and the integer count of accepting paths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- Relabel a finite-control machine with all instructions preserved,
including both targets of each binary choice. -/
theorem stopsWithin_lift {K L Q R : Type*} [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {target : StackCode L R} (ports : K → L)
    (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels)
    (n : ℕ) (q : Q) (s : Stacks K) :
    StopsWithin target n (labels q) (installStacks ports base s) ↔ StopsWithin src n q s := by
  induction n generalizing q s with
  | zero => rfl
  | succ n ih =>
    rw [StopsWithin, hc, StopsWithin]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih]

namespace StackCompiler

open UniversalMachine BurstRAM

variable {K Q : Type*} [Fintype K] [DecidableEq K]

/-- The physical compiler uses a spare positive port to avoid subtracting
one from the bank size when moving the designated input to port zero. -/
noncomputable def labeledPort (inputPort p : K) : Fin (Fintype.card K + 1) :=
  if p = inputPort then 0 else (Fintype.equivFin K p).succ

theorem labeledPort_injective (inputPort : K) : Function.Injective (labeledPort inputPort) := by
  intro i j h
  by_cases hi : i = inputPort <;> by_cases hj : j = inputPort <;>
    simp_all [labeledPort, Fin.succ_inj]
  exact (Fin.succ_ne_zero _ h.symm).elim

/-- Relocate the named stack instructions to numerical stack indices. -/
noncomputable def labeledCode (inputPort : K) (code : StackCode K Q) : StackCode (Fin (Fintype.card K + 1)) Q :=
  fun q => (code q).rename (labeledPort inputPort) id

/-- Initialize the designated input stack with the raw input word. -/
def labeledInput (inputPort : K) (raw : Word) : Stacks K :=
  fun p => if p = inputPort then raw else []

theorem installedInput (inputPort : K) (raw : Word) :
    installStacks (labeledPort inputPort) (inputStacks raw) (labeledInput inputPort raw) = inputStacks raw := by
  apply installStacks_eq (labeledPort_injective inputPort)
  intro p
  by_cases h : p = inputPort <;> simp [h, labeledPort, labeledInput, inputStacks]

variable [Fintype Q]

/-- The literal universal-machine program for the named stack machine. -/
noncomputable abbrev labeledProgram (inputPort : K) (code : StackCode K Q) (start : Q) : _root_.OAI.Computability.VPVNP.UniversalMachine.Program :=
  program (labeledCode inputPort code) start

/-- The fixed two-tape table for a labeled stack program computes its exact
bounded accepting-path count from a raw input. -/
theorem input_count_labeled (inputPort : K) (code : StackCode K Q) (start : Q) (raw : Word)
    (T ticks : ℕ) (stops : StopsWithin code T start (labeledInput inputPort raw))
    (clock : T * (6 * (raw.length + (Fintype.card K + 1) + T) + 4) ≤ ticks) :
    paths (labeledProgram inputPort code start) ticks (initial (labeledProgram inputPort code start) raw) =
      stackPaths code T start (labeledInput inputPort raw) := by
  have halt := (stopsWithin_lift (target := labeledCode inputPort code) (labeledPort inputPort)
    (labeledPort_injective inputPort) id (inputStacks raw) (fun _ => rfl) T start _).2 stops
  have count := stackPaths_lift (src := code) (target := labeledCode inputPort code) (labeledPort inputPort)
    (labeledPort_injective inputPort) id (inputStacks raw) (fun _ => rfl) T start (labeledInput inputPort raw)
  rw [installedInput] at halt count
  exact (input_count _ _ _ _ _ halt clock).trans count

/-- At a site, the input on the designated named port contains the fixed
program's own prefix, header, incidence messages, and padding to length n. -/
theorem site_count_labeled (inputPort : K) (code : StackCode K Q) (start : Q) (n T : ℕ) {d H w : ℕ}
    (v : Fin (2^d)) (hdr : ProcessorInput.Header) (inc : Fin (RAMLayout.width d H w) → Bool)
    (fits : ProcessorInput.Fits (labeledProgram inputPort code start) n d H w)
    (stops : StopsWithin code T start (labeledInput inputPort
      (ProcessorInput.tape (labeledProgram inputPort code start) n v hdr inc)))
    (clock : T * (6 * (n + (Fintype.card K + 1) + T) + 4) ≤ n^clockExponent) :
    acceptingCount (ProcessorInput.encode (labeledProgram inputPort code start) n v hdr inc fits) =
      stackPaths code T start (labeledInput inputPort
        (ProcessorInput.tape (labeledProgram inputPort code start) n v hdr inc)) := by
  rw [ProcessorInput.coefficient]
  apply input_count_labeled _ _ _ _ _ _ stops
  simpa only [ProcessorInput.length_tape _ _ _ _ fits] using clock

end StackCompiler
end RAMTape

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0153x2
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalPaidReplacement
section
/-!
# Paying for a crossing over the formal parameter ring

The shortening tables have entries in the gadget field. The old network
can have parameter monomials as entries. Replacing a group of its wires
keeps all the old local tables, records the positions selected in the new
gadget tables, and preserves the contracted polynomial after interpreting
the gadget counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial
open scoped BigOperators Classical

variable {D m j : ℕ} {P : Type*} {bits : P → ℕ} {E Param Gadget : Type*} [Field E]

/-- Interpret every local counter record as a parameter-ring polynomial. -/
noncomputable def interpretPack (values : Gadget → E) (p : Pack D P bits (Entry Param Gadget)) :
    Pack D P bits (MvPolynomial Param E) :=
  ⟨p.layout, fun v a x => interpret values (p.table v a x)⟩

/-- Local profile tables retain the *one-copy entry addresses*, even when
many equal entries occur or an entry happens to vanish after specialization. -/
noncomputable def profileTags (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    (j : ℕ) (p : Fin e.count → ℕ) (first : Fin D × Bool) :
    (e.profile j p).Tables (Entry Param Gadget) :=
  Profile.tables e.net antipodalPosition
    (fun v => by obtain ⟨i,b⟩ := v; cases b <;> simp [antipodalPosition]) j p first
    (fun a v z x => gadget (position ⟨a,v,z,x⟩))

/-- The interpreted tagged profile is the original field-valued profile
extended as constants to the polynomial ring. -/
theorem interpret_profileTags (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i)
    (j : ℕ) (p : Fin e.count → ℕ) (first : Fin D × Bool) (v : (e.profile j p).Site) (z x) :
    interpret values (profileTags (Param := Param) e position j p first v z x) =
      C (e.profileTables j p first v z x) := by
  let bound (v : Fin D × Bool) : ‖antipodalPosition v‖ ≤ 1 := by
    obtain ⟨i,b⟩ := v; cases b <;> simp [antipodalPosition]
  let tags (a) : (e.net a).Tables (Entry Param Gadget) := fun v z x => gadget (position ⟨a,v,z,x⟩)
  have h₁ := Profile.map_tables e.net antipodalPosition bound j p first tags
    (interpret values) v z x
  have h₂ := Profile.map_tables e.net antipodalPosition bound j p first e.table
    (C : E →+* MvPolynomial Param E).toMonoidWithZeroHom v z x
  refine h₁.trans (?_ : _ = _)
  apply Eq.trans _ h₂.symm
  have he (a) (v : (e.net a).Site) (z x) :
      interpret values (tags a v z x) = C (e.table a v z x) := by
    change interpret values (gadget (position ⟨a,v,z,x⟩)) = _
    rw [interpret_gadget, lookup]; rfl
  simp only [he]
  rfl

/-- All public histogram choices and each corresponding tagged output.
The original site's tagged factor remains at the exterior of the cut. -/
noncomputable def replace (src : Pack D P bits (Entry Param Gadget))
    (S : Finset src.layout.Edge) (bundle : Bundle src.layout S (j*m))
    (e : PaidIdentity E D m) (position : e.Entry → Gadget) (hist : Fin e.count → ℕ)
    (first : Fin D × Bool) : Pack D P bits (Entry Param Gadget) :=
  let O := src.layout.cut S
  let G := bundle.expose (e.profile j hist)
  ⟨O.sew G, O.sewTables G (src.layout.cutTables S src.table)
    (bundle.exposeTables _ (profileTags e position j hist first))⟩

/-- The concrete cable replacement is an ordinary sum over the attained
histograms *in the polynomial ring*. It therefore remains valid for
substituted batches containing original unary powers with poles. -/
theorem value_replacements (src : Pack D P bits (Entry Param Gadget))
    (S : Finset src.layout.Edge) (bundle : Bundle src.layout S (j*m))
    (e : PaidIdentity E D m) (position : e.Entry → Gadget) (first : Fin D × Bool)
    (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i) (x : Ports bits) :
    (interpretPack values src).tensor x =
      ∑ h ∈ Finset.univ.image (@Profile.histogram e.count j),
        (interpretPack values (replace src S bundle e position h first)).tensor x := by
  let H := Finset.univ.image (@Profile.histogram e.count j)
  let prof (h : ↥H) := bundle.expose (e.profile j h.val)
  let scalar (h : ↥H) := bundle.exposeTables (e.profile j h.val) (e.profileTables j h.val first)
  let inner (h : ↥H) : (prof h).Tables (MvPolynomial Param E) := fun v a z => C (scalar h v a z)
  have fieldJoint (s : Ports (src.layout.cutWidths S)) :
      src.layout.cutEquality (R := E) S s = ∑ h : ↥H, (prof h).value (scalar h) s := by
    rw [bundle.cutEquality_gather]
    simp only [prof, scalar, Bundle.value_expose]
    exact (e.profile_sum j first (bundle.gather s)).symm.trans (Finset.sum_coe_sort H _).symm
  have joint (s : Ports (src.layout.cutWidths S)) :
      src.layout.cutEquality (R := MvPolynomial Param E) S s = ∑ h : ↥H, (prof h).value (inner h) s := by
    have eq := congrArg (C : E →+* MvPolynomial Param E) (fieldJoint s)
    simpa only [Network.cutEquality, apply_ite C, map_one, map_zero, map_sum, map_prod,
      Network.value, Network.read, inner] using eq
  have h := src.layout.value_replace S (interpretPack values src).table prof inner joint x
  rw [← Finset.sum_coe_sort H]
  refine h.trans (Finset.sum_congr rfl fun t _ => ?_)
  let O := src.layout.cut S
  apply congrArg (fun tab : (O.sew (prof t)).Tables (MvPolynomial Param E) =>
    (O.sew (prof t)).value tab x)
  funext v z a
  cases v with
  | inl v => rfl
  | inr v =>
    change C (e.profileTables j t.val first v _ _) = interpret values (profileTags e position j t.val first v _ _)
    exact (interpret_profileTags e position values lookup j t.val first v _ _).symm

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPowerSites
section
/-! # Reading the unique unary power positions of an expanded pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {Param Gadget Team E : Type*}

/-- Read back the two counter arrays of a passing factor. On a failed factor
the readback is immaterial and is set to zero. -/
def counters (z : Entry Param Gadget) : (Param →₀ ℕ) × (Gadget →₀ ℕ) :=
  WithZero.recZeroCoe 0 Multiplicative.toAdd z

@[simp] theorem counters_passed (μ : Param →₀ ℕ) (δ : Gadget →₀ ℕ) :
    counters (passed μ δ) = (μ, δ) := rfl

theorem passed_counters {z : Entry Param Gadget} (hz : z ≠ 0) :
    passed (counters z).1 (counters z).2 = z := by
  induction z using WithZero.recZeroCoe with
  | zero => contradiction
  | coe z => rfl

/-- A product of passing entries retains the sum of both independent tallies. -/
theorem counters_prod {A : Type*} [Fintype A] (f : A → Entry Param Gadget)
    (hp : ∀ i, f i ≠ 0) :
    (∏ i, f i) = passed (∑ i, (counters (f i)).1) (∑ i, (counters (f i)).2) := by
  let g := fun i => Multiplicative.ofAdd (counters (f i))
  have hfg (i) : f i = WithZero.coeMonoidHom (g i) := (passed_counters (hp i)).symm
  simp_rw [hfg]
  rw [← map_prod, ← ofAdd_sum]
  change WithZero.coeMonoidHom (Multiplicative.ofAdd (∑ i, counters (f i))) = _
  apply congrArg (fun z : (Param →₀ ℕ) × (Gadget →₀ ℕ) => WithZero.coeMonoidHom (Multiplicative.ofAdd z))
  apply Prod.ext
  · exact map_sum (AddMonoidHom.fst _ _) _ _
  · exact map_sum (AddMonoidHom.snd _ _) _ _

/-- The original unary positions survive as distinct sites. Outside those
sites no parameter exponent is accumulated, even inside a grouped gadget. -/
structure PowerSites (Team Param Gadget : Type*) (b : ℕ) (N : Network D P bits)
    (tags : N.Tables (Entry Param Gadget)) where
  /-- One physical site per batch, parameter and place in the count word. -/
  site : Team × Param × Fin b ↪ N.Site
  /-- At that site the exponent is zero or the specified power of two. -/
  named : ∀ w z x, (counters (tags (site w) z x)).1 = 0 ∨
    (counters (tags (site w) z x)).1 = Finsupp.single w.2.1 (2 ^ w.2.2.val)
  /-- Every other site is a Boolean or gadget factor with zero parameter tally. -/
  other : ∀ v, v ∉ Set.range site → ∀ z x, (counters (tags v z x)).1 = 0

variable {N : Network D P bits} {tags : N.Tables (Entry Param Gadget)}
variable (sites : PowerSites Team Param Gadget b N tags)

/-- The actual unary selections recovered from a complete network assignment. -/
noncomputable def PowerSites.use (a : N.Assignment) (x : Ports bits) (t : Team)
    (p : Param) (j : Fin b) : Bool :=
  decide ((counters (N.read tags a x (sites.site (t,p,j)))).1 ≠ 0)

variable [Fintype Param] [Fintype Team]

/-- The local tallies at every vertex equal the sum of the readback words
at the surviving unary factors. -/
theorem PowerSites.sum_exponents (a : N.Assignment) (x : Ports bits) :
    (∑ v, (counters (N.read tags a x v)).1) = ∑ t, batchExponent (sites.use a x t) := by
  let F := fun v => (counters (N.read tags a x v)).1
  have hnamed (w : Team × Param × Fin b) : F (sites.site w) =
      Finsupp.single w.2.1 (if sites.use a x w.1 w.2.1 w.2.2 then 2 ^ w.2.2.val else 0) := by
    obtain ⟨t,p,j⟩ := w
    rcases sites.named (t,p,j) (fun e => a e.val) (fun i => x i.val) with hz | hbit
    · change F (sites.site _) = 0 at hz
      simpa only [PowerSites.use, show (counters (N.read tags a x (sites.site (t,p,j)))).1 = 0 from hz,
        ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, Finsupp.single_zero] using hz
    · change F (sites.site _) = Finsupp.single p (2 ^ j.val) at hbit
      have hn : F (sites.site (t,p,j)) ≠ 0 := by simp [hbit]
      change F (sites.site _) = Finsupp.single p (if decide (F (sites.site _) ≠ 0) then _ else _)
      rw [ite_eq_left (decide_eq_true hn)]
      exact hbit
  have hred : (∑ v, F v) = ∑ v ∈ Finset.univ.map sites.site, F v := by
    apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro v _ hv
    have h : v ∉ Set.range sites.site := fun ⟨w,hw⟩ => hv (Finset.mem_map.mpr ⟨w,Finset.mem_univ _,hw⟩)
    exact sites.other v h _ _
  rw [hred, Finset.sum_map]
  simp only [hnamed, Fintype.sum_prod_type, batchExponent, Finsupp.single_finsetSum]

/-- Every passing assigned term is literally one monomial of degree within
the residue bound, and its coefficient is the product of gadget entries
raised to their counted multiplicities. -/
theorem PowerSites.interpret_assignment [CommSemiring E] (values : Gadget → E)
    (a : N.Assignment) (x : Ports bits) (hpass : assignmentEntry N tags a x ≠ 0) :
    interpret values (assignmentEntry N tags a x) =
      monomial (∑ t, batchExponent (sites.use a x t))
        ((∑ v, (counters (N.read tags a x v)).2).prod fun g n => values g ^ n) := by
  have hv := Finset.prod_ne_zero_iff.mp hpass
  rw [assignmentEntry, counters_prod _ (fun v => hv v (Finset.mem_univ _)),
    interpret_passed, sites.sum_exponents]

/-- The exponents are grouped by original batch; scalar multiplicities
are grouped by the team to which the corresponding site was assigned. -/
noncomputable def PowerSites.tally (owner : N.Site → Team) (a : N.Assignment)
    (x : Ports bits) : Tally Team Param Gadget b where
  powers := sites.use a x
  counts t g := ∑ v : {v : N.Site // owner v = t}, (counters (N.read tags a x v.val)).2 g

omit [Fintype Param] in
/-- The counts sent to the other teams recover every gadget multiplicity. -/
theorem PowerSites.sum_counts (owner : N.Site → Team) (a : N.Assignment)
    (x : Ports bits) (g : Gadget) :
    (∑ t, (sites.tally owner a x).counts t g) = (∑ v, (counters (N.read tags a x v)).2) g := by
  rw [Finsupp.finsetSum_apply]
  exact Fintype.sum_fiberwise owner (fun v => (counters (N.read tags a x v)).2 g)

/-- Interpret all passing assignments in the input format of the residue
reader. Each path is a genuine assignment of every internal cable. -/
theorem PowerSites.value_eq_passing_tallies [Field E] [Fintype Gadget]
    (owner : N.Site → Team) (values : Gadget → E) (x : Ports bits) :
    N.value (fun v a y => interpret values (tags v a y)) x =
      ∑ z : {z : N.Assignment // assignmentEntry N tags z x ≠ 0},
        monomial (sites.tally owner z.val x).exponents
          ((sites.tally owner z.val x).coefficient values) := by
  rw [value_eq_passing_sum]
  rw [Finset.sum_subtype (p := fun z => assignmentEntry N tags z x ≠ 0) _
    (fun z => by simp)]
  apply Finset.sum_congr rfl
  intro z _
  rw [sites.interpret_assignment values z.val x z.property, Finsupp.prod_pow]
  congr 1
  unfold Tally.coefficient
  simp_rw [sites.sum_counts]

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPowerTransport
section
/-! # Transporting the original unary sites through public rewiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening
open scoped BigOperators Classical

variable {D b m : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} {tags : N.Tables (Entry Param Gadget)}

/-- Boolean factors carry no powers of the parse parameters. -/
theorem guard_noPower (ok : Prop) [Decidable ok] :
    (counters (if ok then (1 : Entry Param Gadget) else 0)).1 = 0 := by
  split <;> rfl

/-- An entire packed product of scalar gadget entries has zero parameter tally. -/
theorem scalar_product_noPower {I : Type*} [Fintype I] (position : I → Gadget) :
    (counters (∏ i, gadget (Param := Param) (position i))).1 = 0 := by
  rw [counters_prod (fun i => gadget (Param := Param) (position i)) (fun _ => WithZero.coe_ne_zero)]
  simp [gadget]

/-- All three kinds of local box in a profile preserve the zero parameter
tally. The center and terminals check the shared selector, while the bank
accumulates gadget counts over the selected copies. -/
theorem profile_noPower {E : Type*} [Field E] (e : PaidIdentity E D m)
    (pos : e.Entry → Gadget) (j : ℕ) (h : Fin e.count → ℕ) (first : Fin D × Bool)
    (v : (e.profile j h).Site) (a x) :
    (counters (profileTags (Param := Param) e pos j h first v a x)).1 = 0 := by
  rcases v with ⟨⟩ | u | ⟨k,w⟩
  · exact guard_noPower _
  · exact guard_noPower _
  · exact scalar_product_noPower (I := Fin (h k)) _

namespace PowerSites

variable (sites : PowerSites Team Param Gadget b N tags)

/-- Replacing a bundle of cables by an arbitrary network of scalar factors
preserves the injection of the original unary sites. The claim uses
independent incident inputs even for the two ends of a cut cable. -/
noncomputable def cutSew (S : Finset N.Edge)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (inner : G.Tables (Entry Param Gadget))
    (hzero : ∀ v z x, (counters (inner v z x)).1 = 0) :
    PowerSites Team Param Gadget b ((N.cut S).sew G)
      ((N.cut S).sewTables G (N.cutTables S tags) inner) where
  site := sites.site.trans Function.Embedding.inl
  named w _ _ := sites.named w _ _
  other v hv z x := by
    rcases v with old | new
    · apply sites.other old _ _ _
      rintro ⟨w,rfl⟩
      exact hv ⟨w,rfl⟩
    · exact hzero new _ _

/-- Splitting a wire into its ordered bands changes only the lookup
of a local input word. The surviving unary vertices retain their names. -/
noncomputable def bands {J : Type} [Fintype J] (label : ∀ e, Fin (N.width e) → J) :
    PowerSites Team Param Gadget b (N.bands label) (N.bandTables label tags) where
  site := sites.site
  named w _ _ := sites.named w _ _
  other v hv _ _ := sites.other v hv _ _

/-- Adding intermediate sites on routed cables creates only equality guards. -/
noncomputable def subdivision (routes : Network.WireRoutes N) :
    PowerSites Team Param Gadget b (N.subdivide routes) (N.subdivideTables routes tags) where
  site := sites.site.trans Function.Embedding.inl
  named w _ _ := sites.named w _ _
  other v hv z x := by
    rcases v with old | new
    · apply sites.other old _ _ _
      rintro ⟨w,rfl⟩
      exact hv ⟨w,rfl⟩
    · exact guard_noPower _

end PowerSites

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalLocalTallies
section
/-! # Reading per-team tallies after the two ends of a packet are separated -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerSites

open Crossing MvPolynomial
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} {tags : N.Tables (Entry Param Gadget)}
    (sites : PowerSites Team Param Gadget b N tags)

/-- The independent incident cable words read by every original site. -/
abbrev LocalEdges (N : Network D P bits) :=
  (v : N.Site) → (e : {e : N.Edge // N.src e = v ∨ N.dst e = v}) → Fin (N.width e.val) → Bool

/-- The external port words read by every original site. -/
abbrev LocalPorts (N : Network D P bits) :=
  (v : N.Site) → (i : {i : P // N.attach i = v}) → Fin (bits i.val) → Bool

variable (edges : LocalEdges N) (ports : LocalPorts N)

/-- The bit at an original weighted unary site after its cable word has been supplied. -/
noncomputable def localUse (t : Team) (p : Param) (j : Fin b) : Bool :=
  let v := sites.site (t,p,j)
  decide ((counters (tags v (edges v) (ports v))).1 ≠ 0)

variable [Fintype Team] [Fintype Param]

/-- The binary powers still form exactly one word per parameter and batch
when different sites receive independent words at former wire ends. -/
theorem sum_local_exponents :
    (∑ v, (counters (tags v (edges v) (ports v))).1) =
      ∑ t, batchExponent (sites.localUse edges ports t) := by
  let localTags : N.Tables (Entry Param Gadget) := fun v _ _ => tags v (edges v) (ports v)
  let frozen : PowerSites Team Param Gadget b N localTags :=
    ⟨sites.site, fun w _ _ => sites.named w _ _, fun v h _ _ => sites.other v h _ _⟩
  exact frozen.sum_exponents (fun _ _ => false) (fun _ _ => false)

variable {Extra E : Type*} [Fintype Extra]
    (extra : Extra → Entry Param Gadget) (owner : N.Site ⊕ Extra → Team)

/-- Assign host and cube entries to their actual owner teams before taking
scalar subtotals. Only the original weighted sites supply parameter bits. -/
noncomputable def localTally : Tally Team Param Gadget b where
  powers := sites.localUse edges ports
  counts t g := ∑ v : {v : N.Site ⊕ Extra // owner v = t},
    (counters (v.val.elim (fun w => tags w (edges w) (ports w)) extra)).2 g

/-- Interpret a passing assigned term, including all the scalar factors
chosen by the independent cube selectors. This formula uses the same
per-team counters read by the entry processor. -/
theorem interpret_local_product [Field E] [Fintype Gadget] (values : Gadget → E)
    (hscalar : ∀ i, (counters (extra i)).1 = 0)
    (hpass : (∏ v, tags v (edges v) (ports v)) * (∏ i, extra i) ≠ 0) :
    interpret values ((∏ v, tags v (edges v) (ports v)) * (∏ i, extra i)) =
      monomial (sites.localTally edges ports extra owner).exponents
        ((sites.localTally edges ports extra owner).coefficient values) := by
  let factors : N.Site ⊕ Extra → Entry Param Gadget :=
    Sum.elim (fun v => tags v (edges v) (ports v)) extra
  have hsplit : (∏ v, factors v) = (∏ v, tags v (edges v) (ports v)) * (∏ i, extra i) :=
    Fintype.prod_sum_type factors
  rw [← hsplit] at hpass ⊢
  have hp := Finset.prod_ne_zero_iff.mp hpass
  rw [counters_prod factors (fun i => hp i (Finset.mem_univ _)), interpret_passed]
  have hμ : (∑ v, (counters (factors v)).1) = (sites.localTally edges ports extra owner).exponents := by
    rw [Fintype.sum_sum_type]
    simp only [factors, Sum.elim_inl, Sum.elim_inr, hscalar, Finset.sum_const_zero, add_zero]
    exact sites.sum_local_exponents edges ports
  rw [hμ, Finsupp.prod_pow]
  apply congrArg (monomial _)
  unfold Tally.coefficient
  apply Finset.prod_congr rfl
  intro g _
  apply congrArg (fun i : ℕ => values g ^ i)
  rw [Finsupp.finsetSum_apply]
  exact (Fintype.sum_fiberwise owner (fun v => (counters (factors v)).2 g)).symm

/-- The coarse degree budget remains valid for every row of the final packet expansion. -/
theorem local_degree_le :
    (sites.localTally edges ports extra owner).exponents.degree ≤
      Fintype.card Team * Fintype.card Param * (2 ^ b - 1) :=
  exponent_degree_le _

end Diagonal.CellEntries.PowerSites

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBooleanPowerSites
section
/-! # Tagged physical unary sites after Boolean input rewiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP.BooleanTranscript Diagonal.CellEntries MvPolynomial
open scoped Classical

variable {X W Param Gadget : Type} {s b : ℕ} [Fintype X] [Fintype W] [Fintype Param]
    (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W)

/-- Integral formal-polynomial entry of each selected binary exponent position. -/
noncomputable def powerWeight (j : Param × Fin b) (z : Bool) : MvPolynomial Param ℤ :=
  if z then MvPolynomial.X j.1 ^ (2^j.2.val) else 1

/-- Named unary factors read the supplying wire. All other physical entries are Boolean checks. -/
noncomputable def powerTags : (layout c weighted).network.Tables (Entry Param Gadget) :=
  fun v a x => if hj : ∃ j, weightSite c weighted j = v then
    let j := hj.choose
    unary j.1 j.2.val (a ⟨weightEdge c weighted j,Or.inr ((weightEdge_dst ..).trans hj.choose_spec)⟩ 0)
  else if (layout c weighted).tables (factor c powerWeight) v a x = 1 then 1 else 0

/-- The tagged entry of the indicated site reads exactly its original count bit. -/
theorem powerTags_at (j : Param × Fin b) (a x) :
    powerTags (Gadget := Gadget) c weighted (weightSite c weighted j) a x =
      unary j.1 j.2.val (a ⟨weightEdge c weighted j, Or.inr (weightEdge_dst ..)⟩ 0) := by
  have h : ∃ t, weightSite c weighted t = weightSite c weighted j := ⟨j,rfl⟩
  have he := (weightSite c weighted).injective h.choose_spec
  simp only [powerTags, dite_eq_left h, he]
  congr 1
  apply congrArg (fun e => a e 0)
  exact Subtype.ext (congrArg (weightEdge c weighted) he)

/-- All fine weight occurrences remain distinct after replacing the visible inputs
with public slots, private interior edges and Boolean constants. -/
noncomputable def powerSites : PowerSites Unit Param Gadget b (layout c weighted).network (powerTags c weighted) where
  site := { toFun := fun w => weightSite c weighted w.2
            inj' := fun _ _ h => Prod.ext (Subsingleton.elim ..) ((weightSite c weighted).injective h) }
  named := by
    rintro ⟨_,p,j⟩ a x
    change (counters (powerTags (Gadget := Gadget) c weighted (weightSite c weighted (p,j)) a x)).1 = 0 ∨
      (counters (powerTags (Gadget := Gadget) c weighted (weightSite c weighted (p,j)) a x)).1 =
        Finsupp.single p (2^j.val)
    rw [powerTags_at]
    cases a ⟨weightEdge c weighted (p,j),Or.inr (weightEdge_dst ..)⟩ 0
    · exact Or.inl rfl
    · exact Or.inr rfl
  other := by
    intro v hv a x
    have h : ¬ ∃ j, weightSite c weighted j = v := fun ⟨j,hj⟩ => hv ⟨((),j),hj⟩
    simp only [powerTags,dite_eq_right h]
    split <;> rfl

/-- The tagged table interpreted over any coefficient ring is exactly the
scalar extension of the corresponding Boolean verifier with integral weights. -/
theorem powerTags_interpret {E : Type*} [CommRing E] (values : Gadget → E) (v a x) :
    interpret values (powerTags c weighted v a x) =
      map (Int.castRingHom E) ((layout c weighted).tables (factor c powerWeight) v a x) := by
  by_cases h : ∃ j, weightSite c weighted j = v
  · obtain ⟨j,rfl⟩ := h
    rw [powerTags_at,interpret_unary,weight_table]
    cases a ⟨weightEdge c weighted j,Or.inr (weightEdge_dst ..)⟩ 0 <;> simp [powerWeight]
  · rcases other_tables_zero_one c weighted powerWeight v (fun j he => h ⟨j,he.symm⟩) a x with hv | hv <;>
      simp [powerTags,h,hv]

/-- Interpretation specializes the entire physical network, summing every private bit. -/
theorem powerTags_value {E : Type*} [CommRing E] (values : Gadget → E) (x : X → Bool) :
    (layout c weighted).network.value (fun v z y => interpret values (powerTags c weighted v z y)) (fun i _ => x i) =
      map (Int.castRingHom E) ((layout c weighted).network.value
        ((layout c weighted).tables (factor c powerWeight)) (fun i _ => x i)) := by
  simp_rw [powerTags_interpret]
  exact Crossing.Network.value_mapTables _ _ _ _

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPowerWords
section
/-!
# Unary count words inside packed local boxes

Several weighted unary factors can occupy one public cell. A local assignment
of that cell's fine variables determines their individual use bits. Grouping
several copies into a shared cable changes these use bits only by slicing the
word read at the public vertex.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing MvPolynomial
open scoped BigOperators Classical

/-- A unary power occurrence, indexed by its original batch, parameter, and bit. -/
abbrev PowerSlot (Team Param : Type*) (b : ℕ) := Team × Param × Fin b

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)}

/-- Formal exponent contributed by one unary use bit. -/
noncomputable def slotPower (w : PowerSlot Team Param b) (bit : Bool) : Param →₀ ℕ :=
  Finsupp.single w.2.1 (if bit then 2 ^ w.2.2.val else 0)

omit [Fintype Team] [Fintype Param] in
@[simp] theorem slotPower_false (w : PowerSlot Team Param b) : slotPower w false = 0 := by
  simp [slotPower]

/-- Selected powers at a cell, with one unique physical owner for every
original occurrence. The owner map need not be injective. -/
structure PowerWords (Team Param Gadget : Type*) [Fintype Team] [Fintype Param] (b : ℕ)
    (N : Network D P bits) (tags : N.Tables (Entry Param Gadget)) where
  /-- Current host site of each original unary factor. -/
  site : PowerSlot Team Param b → N.Site
  /-- Read the selected original bits from the current local words. -/
  selected : N.Tables (PowerSlot Team Param b → Bool)
  /-- Only the owning host can activate an occurrence. -/
  located : ∀ v z x w, selected v z x w = true → site w = v
  /-- The sum of all recorded contributions is the local parameter exponent. -/
  exact : ∀ v z x, (counters (tags v z x)).1 = ∑ w, slotPower w (selected v z x w)

namespace PowerWords

variable (words : PowerWords Team Param Gadget b N tags)
    (edges : PowerSites.LocalEdges N) (ports : PowerSites.LocalPorts N)

/-- Extract each selected bit at its one physical owner. -/
noncomputable def localUse (t : Team) (p : Param) (j : Fin b) : Bool :=
  let v := words.site (t,p,j)
  words.selected v (edges v) (ports v) (t,p,j)

/-- Even if a single box contains many unary occurrences and opposite
endpoints receive different words, every parameter power is tallied once. -/
theorem sum_local_exponents :
    (∑ v, (counters (tags v (edges v) (ports v))).1) =
      ∑ t, batchExponent (words.localUse edges ports t) := by
  simp_rw [words.exact]
  rw [Finset.sum_comm]
  have h (w : PowerSlot Team Param b) :
      (∑ v, slotPower w (words.selected v (edges v) (ports v) w)) =
        slotPower w (words.selected (words.site w) (edges _) (ports _) w) := by
    apply Finset.sum_eq_single (words.site w)
    · intro v _ hv
      have hfalse : words.selected v (edges v) (ports v) w = false := by
        cases hbit : words.selected v (edges v) (ports v) w with
        | false => rfl
        | true => exact False.elim (hv (words.located v _ _ w hbit).symm)
      simp [hfalse]
    · simp
  simp_rw [h]
  simp only [PowerSlot, Fintype.sum_prod_type, slotPower, batchExponent,
    Finsupp.single_finsetSum, localUse]
  rfl

variable {Extra E : Type*} [Fintype Extra] (extra : Extra → Entry Param Gadget)
    (owner : N.Site ⊕ Extra → Team)

/-- The subtotals of the actual grouped host factors and the extra cube positions. -/
noncomputable def localTally : Tally Team Param Gadget b where
  powers := words.localUse edges ports
  counts t g := ∑ v : {v : N.Site ⊕ Extra // owner v = t},
    (counters (v.val.elim (fun w => tags w (edges w) (ports w)) extra)).2 g

/-- Every passing grouped host and packet term evaluates to the monomial
specified by the subtotals of the respective cells and cube vertices. -/
theorem interpret_local_product [Field E] [Fintype Gadget] (values : Gadget → E)
    (hscalar : ∀ i, (counters (extra i)).1 = 0)
    (hpass : (∏ v, tags v (edges v) (ports v)) * (∏ i, extra i) ≠ 0) :
    interpret values ((∏ v, tags v (edges v) (ports v)) * (∏ i, extra i)) =
      monomial (words.localTally edges ports extra owner).exponents
        ((words.localTally edges ports extra owner).coefficient values) := by
  let factors : N.Site ⊕ Extra → Entry Param Gadget :=
    Sum.elim (fun v => tags v (edges v) (ports v)) extra
  have hsplit : (∏ v, factors v) = (∏ v, tags v (edges v) (ports v)) * (∏ i, extra i) :=
    Fintype.prod_sum_type factors
  rw [← hsplit] at hpass ⊢
  have hp := Finset.prod_ne_zero_iff.mp hpass
  rw [counters_prod factors (fun i => hp i (Finset.mem_univ _)), interpret_passed]
  have hμ : (∑ v, (counters (factors v)).1) = (words.localTally edges ports extra owner).exponents := by
    rw [Fintype.sum_sum_type]
    simp only [factors, Sum.elim_inl, Sum.elim_inr, hscalar, Finset.sum_const_zero, add_zero]
    exact words.sum_local_exponents edges ports
  rw [hμ, Finsupp.prod_pow]
  apply congrArg (monomial _)
  unfold Tally.coefficient
  apply Finset.prod_congr rfl
  intro g _
  apply congrArg (fun i : ℕ => values g ^ i)
  rw [Finsupp.finsetSum_apply]
  exact (Fintype.sum_fiberwise owner (fun v => (counters (factors v)).2 g)).symm

/-- Transport grouped words across cutting and sewing. New local boxes
may contain arbitrarily many scalar gadget factors. -/
noncomputable def cutSew (S : Finset N.Edge)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (inner : G.Tables (Entry Param Gadget))
    (hzero : ∀ v z x, (counters (inner v z x)).1 = 0) :
    PowerWords Team Param Gadget b ((N.cut S).sew G)
      ((N.cut S).sewTables G (N.cutTables S tags) inner) where
  site w := .inl (words.site w)
  selected := (N.cut S).sewTables G (N.cutTables S words.selected) (fun _ _ _ _ => false)
  located v z x w hbit := by
    rcases v with old | new
    · exact congrArg Sum.inl (words.located old _ _ w hbit)
    · contradiction
  exact v z x := by
    rcases v with old | new
    · exact words.exact old _ _
    · change (counters (inner new _ _)).1 = ∑ w, slotPower w false
      simp only [slotPower_false, Finset.sum_const_zero]
      exact hzero new _ _

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalInitialSiteWords
section
/-! # Reading a single fine unary site as a one-bit power word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerSites

open Crossing
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {tags : N.Tables (Entry Param Gadget)}
    (sites : PowerSites Team Param Gadget b N tags)

/-- Before any boxes are merged, each named site selects only its unique
occurrence, exactly when its fine parameter tally is nonzero. -/
noncomputable def toWords : PowerWords Team Param Gadget b N tags where
  site := sites.site
  selected v z x w := decide (sites.site w = v ∧ (counters (tags v z x)).1 ≠ 0)
  located v z x w h := (of_decide_eq_true h).1
  exact v z x := by
    by_cases hz : (counters (tags v z x)).1 = 0
    · simp [hz]
    obtain ⟨w,rfl⟩ : v ∈ Set.range sites.site :=
      by_contra fun hv => hz (sites.other v hv z x)
    have hw := (sites.named w z x).resolve_left hz
    conv_lhs => rw [hw]
    symm
    calc
      _ = slotPower w (decide (sites.site w = sites.site w ∧ (counters (tags (sites.site w) z x)).1 ≠ 0)) := by
        apply Finset.sum_eq_single w
        · intro u _ hu
          have hne : sites.site u ≠ sites.site w := sites.site.injective.ne hu
          simp [hne]
        · simp
      _ = Finsupp.single w.2.1 (2 ^ w.2.2.val) := by simp [hz, slotPower]

end Diagonal.CellEntries.PowerSites

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenBundleCost
section
/-!
# The saving of the physical histogram network after insertion

A bundle can be assembled from any finite set of intervals with the
required width in each direction. Sorting the public cable names and
then the within-cable indices gives the common order used at both ends.
After placement, the saving includes each interval's individual hooks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Bundle

open Crossing Epoch
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable {S : Finset N.Edge} {w : ℕ}

/-- Sort matched intervals by cable name, then by the bit index within a cable.
Matching the width in each axis suffices to construct a bundle. -/
noncomputable def sorted [LinearOrder N.Edge] (axis : ↥S → Fin D) (positive : ↥S → Bool)
    (hw : ∀ d, (∑ e : {e : ↥S // axis e = d}, N.width e.val.val) = w) : Bundle N S w where
  axis := axis
  positive := positive
  order d :=
    let W := Σₗ e : {e : ↥S // axis e = d}, Fin (N.width e.val.val)
    (Fintype.orderIsoFinOfCardEq W (by
      change Fintype.card (Σ e : {e : ↥S // axis e = d}, Fin (N.width e.val.val)) = w
      simpa using hw d)).symm.toEquiv

/-- Width in each matched direction is the common terminal width. -/
theorem axisWidth (b : Bundle N S w) (d : Fin D) :
    (∑ e : {e : ↥S // b.axis e = d}, N.width e.val.val) = w := by
  simpa using Fintype.card_congr (b.order d)

/-- Matched bit width, with one copy per old cable. -/
theorem totalWidth (b : Bundle N S w) : (∑ e : ↥S, N.width e.val) = D * w := by
  rw [← Fintype.sum_fiberwise b.axis (fun e : ↥S => N.width e.val)]
  simp [b.axisWidth]

/-- Width delivered to the replacement, counting both endpoint hooks. -/
theorem hookWidth (b : Bundle N S w) :
    (∑ p : N.CutPorts S, (N.cutWidths S p : ℝ)) = 2 * (D : ℝ) * w := by
  rw [Fintype.sum_sum_type]
  have h : (∑ e : ↥S, (N.width e.val : ℝ)) = (D : ℝ) * w := by exact_mod_cast b.totalWidth
  change (∑ e : ↥S, (N.width e.val : ℝ)) + (∑ e : ↥S, (N.width e.val : ℝ)) = _
  linarith only [h]

/-- For equal-length old segments the matched length is exactly half the
segment length times the sum of the widths of the individual endpoint hooks. -/
theorem selectedLength_eq {H : Type*} [PseudoMetricSpace H] (b : Bundle N S w) (place : N.Site → H) (s : ℝ)
    (hlen : ∀ e : ↥S, dist (place (N.src e.val)) (place (N.dst e.val)) = 2*s) :
    selectedLength N place S = s * ∑ p : N.CutPorts S, (N.cutWidths S p : ℝ) := by
  unfold selectedLength
  simp_rw [hlen]
  rw [← Finset.sum_mul, b.hookWidth]
  have h : (∑ e : ↥S, (N.width e.val : ℝ)) = (D : ℝ) * w := by exact_mod_cast b.totalWidth
  rw [h]; ring

variable {I : Type*} [Fintype I]

/-- Each paid identity admits a single strictly positive saving and radius
for every group of matched intervals and every attained histogram. The charged
output is the sewn network on the original external ports. -/
theorem paid_host_saving {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)
    (hD : 0 < D) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ s ∈ Set.Icc (0 : ℝ) h,
      ∀ {P : Type*} {bits : P → ℕ} (N : Network D P bits)
        (place : N.Site → HyperbolicHost I) (charged : N.Edge → Bool) (S : Finset N.Edge),
      (∀ c ∈ S, charged c = true) → ∀ j (b : Bundle N S (j*m))
        (hist : Fin e.count → ℕ), (∑ a, hist a) = j →
      ∀ (axes : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] PiLp 2 (fun _ : I => ℂ))
        (center : HyperbolicHost I),
      (∀ c : ↥S, dist (place (N.src c.val)) (place (N.dst c.val)) = 2*s) →
      (∀ q : N.CutPorts S, dist (oldEndpoint N S place q)
        (shiftTo center (productLine (axes (antipodalPosition (b.terminal q))) s)) ≤ ν/4*s) →
      let G := b.expose (e.profile j hist)
      let sites := fun v => shiftTo center (productChart (s • axes (G.position v)))
      chargedLength ((N.cut S).sew G) (Sum.elim place sites) (profileCharges N S G charged) ≤
        chargedLength N place charged - (ν/2) * selectedLength N place S := by
  obtain ⟨ν, hν, hbudget⟩ := e.profile_uniform_saving hD hm
  obtain ⟨h, hh, hscale⟩ := place_profile_saving (I := I) hν
  refine ⟨ν, hν, h, hh, ?_⟩
  intro s hs P bits N place charged S hc j b hist hj axes center hlen hnear G sites
  apply chargedLength_replace_le N place charged S hc G sites
  have hcost : G.cost ≤ (1-ν) * ∑ q : N.CutPorts S, (N.cutWidths S q : ℝ) := by
    rw [b.hookWidth, Nat.cast_mul]
    change (e.profile j hist).cost ≤ _
    convert hbudget j hist hj using 1
    ring
  have hnear' (q : N.CutPorts S) : dist (oldEndpoint N S place q)
      (shiftTo center (productLine (axes (G.position (G.attach q))) s)) ≤ ν/4*s := by
    change dist _ (shiftTo center (productLine
      (axes ((e.profile j hist).position ((e.profile j hist).attach (b.terminal q)))) s)) ≤ _
    rw [e.profile_placedAt j hist (b.terminal q)]
    exact hnear q
  have hactual := hscale s hs G axes center (oldEndpoint N S place) hcost hnear'
  rw [b.selectedLength_eq place s hlen]
  simpa only [mul_assoc] using hactual

end Shortening.Bundle

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenAddressPartition
section
/-!
# Simultaneous replacements at disjoint seed addresses

A seed partition tags each matched interval at both its old endpoints. The
tensor of a disjoint union of profile networks is their ordinary product,
including when their widths and port sets differ from seed to seed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable {A : Type} [Fintype A]

/-- Selected cables grouped by seed address. -/
structure AddressPartition (N : Network D P bits) (A : Type) where
  /-- Matched intervals for each seed. -/
  part : A → Finset N.Edge
  /-- A matched interval belongs to just one seed. -/
  unique : ∀ {a b c}, c ∈ part a → c ∈ part b → a = b

namespace AddressPartition

variable (t : AddressPartition N A)

/-- All matched intervals in a combining step. -/
noncomputable def selected : Finset N.Edge := Finset.univ.biUnion t.part

/-- Regard one seed's selected interval as a globally selected interval. -/
def includeEdge (a : A) (e : ↥(t.part a)) : ↥t.selected :=
  ⟨e.val, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, e.property⟩⟩

/-- Including all tagged interval names gives a bijection onto the global names. -/
noncomputable def edgeIndex : (Σ a, ↥(t.part a)) ≃ ↥t.selected :=
  Equiv.ofBijective (fun e => t.includeEdge e.1 e.2) <| by
    constructor
    · rintro ⟨a,e⟩ ⟨b,f⟩ h
      have hval : e.val = f.val := congrArg Subtype.val h
      obtain rfl := t.unique e.property (hval ▸ f.property)
      congr 1; exact Subtype.ext hval
    · rintro ⟨e, he⟩
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp he
      exact ⟨⟨a, e, ha⟩, rfl⟩

/-- A port at one seed retains its old source/destination slot. -/
def includePort (a : A) : N.CutPorts (t.part a) → N.CutPorts t.selected :=
  Sum.map (t.includeEdge a) (t.includeEdge a)

/-- The union of local slot names gives a bijection onto all the cut ends. -/
noncomputable def portIndex : (Σ a, N.CutPorts (t.part a)) ≃ N.CutPorts t.selected :=
  Equiv.ofBijective (fun q => t.includePort q.1 q.2) <| by
    constructor
    · rintro ⟨a, u | u⟩ ⟨b, v | v⟩ h
      · have he : (⟨a,u⟩ : Σ a, ↥(t.part a)) = ⟨b,v⟩ :=
          t.edgeIndex.injective (Sum.inl.inj h)
        cases he
        rfl
      · cases h
      · cases h
      · have he : (⟨a,u⟩ : Σ a, ↥(t.part a)) = ⟨b,v⟩ :=
          t.edgeIndex.injective (Sum.inr.inj h)
        cases he
        rfl
    · rintro (e | e) <;> obtain ⟨⟨a,u⟩, he⟩ := t.edgeIndex.surjective e
      · exact ⟨⟨a,.inl u⟩, congrArg Sum.inl he⟩
      · exact ⟨⟨a,.inr u⟩, congrArg Sum.inr he⟩

/-- Read a seed's interval words from the joint vector of cut slots. -/
def inputs (s : Ports (N.cutWidths t.selected)) (a : A) : Ports (N.cutWidths (t.part a))
  | .inl e => s (.inl (t.includeEdge a e))
  | .inr e => s (.inr (t.includeEdge a e))

/-- The joint wire tensor is exactly the product of the wire equalities at the seeds. -/
theorem equality_product {R : Type*} [CommSemiring R] (s : Ports (N.cutWidths t.selected)) :
    N.cutEquality t.selected s = ∏ a, (N.cutEquality (t.part a) (t.inputs s a) : R) := by
  unfold Network.cutEquality
  rw [Fintype.prod_boole]
  have he : ((fun e : ↥t.selected => s (.inl e)) = fun e => s (.inr e)) ↔
      ∀ a, (fun e : ↥(t.part a) => t.inputs s a (.inl e)) = fun e => t.inputs s a (.inr e) := by
    constructor
    · intro h a; funext e; exact congrFun h (t.includeEdge a e)
    · intro h; funext e
      obtain ⟨⟨a,u⟩, rfl⟩ := t.edgeIndex.surjective e
      exact congrFun (h a) u
  by_cases h : (fun e : ↥t.selected => s (.inl e)) = fun e => s (.inr e)
  · rw [ite_eq_left h, ite_eq_left (he.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]

variable (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))

/-- Disjoint union of the seed gadgets, exposing ports indexed by the global cut. -/
noncomputable def parallel : Network D (N.CutPorts t.selected) (N.cutWidths t.selected) where
  Site := Σ a, (G a).Site
  Edge := Σ a, (G a).Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := ⟨e.1, (G e.1).src e.2⟩
  dst e := ⟨e.1, (G e.1).dst e.2⟩
  width e := (G e.1).width e.2
  attach q := let z := t.portIndex.symm q; ⟨z.1, (G z.1).attach z.2⟩
  position v := (G v.1).position v.2
  in_ball v := (G v.1).in_ball v.2

/-- The global port for a local endpoint still attaches at that endpoint's chosen site. -/
theorem attach_include (a : A) (q : N.CutPorts (t.part a)) :
    (t.parallel G).attach (t.includePort a q) = ⟨a, (G a).attach q⟩ := by
  let attach := fun z : Σ a, N.CutPorts (t.part a) => (⟨z.1, (G z.1).attach z.2⟩ : Σ a, (G a).Site)
  exact congrArg attach (t.portIndex.symm_apply_apply ⟨a,q⟩)

variable {R : Type*} [CommSemiring R]

/-- Tables on the disjoint union read only the tagged local cables and old endpoint slots. -/
noncomputable def parallelTables (table : ∀ a, (G a).Tables R) : (t.parallel G).Tables R := by
  intro v z x
  rcases v with ⟨a,v⟩
  apply table a v
  · intro e; exact z ⟨⟨a,e.val⟩, e.property.imp (congrArg (Sigma.mk a)) (congrArg (Sigma.mk a))⟩
  · rintro ⟨q | q, h⟩
    · exact x ⟨t.includePort a (.inl q), (t.attach_include G a _).trans (congrArg (Sigma.mk a) h)⟩
    · exact x ⟨t.includePort a (.inr q), (t.attach_include G a _).trans (congrArg (Sigma.mk a) h)⟩

/-- Actual independent assignments at each seed factor the tensor of their parallel union. -/
theorem parallel_value (table : ∀ a, (G a).Tables R) (s : Ports (N.cutWidths t.selected)) :
    (t.parallel G).value (t.parallelTables G table) s =
      ∏ a, (G a).value (table a) (t.inputs s a) := by
  let e : (t.parallel G).Assignment ≃ ∀ a, (G a).Assignment :=
    Equiv.piCurry fun a (c : (G a).Edge) => Fin ((G a).width c) → Bool
  unfold Network.value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv e
  intro z
  refine (Fintype.prod_sigma (fun v : Σ a, (G a).Site =>
    (t.parallel G).read (t.parallelTables G table) z s v)).trans ?_
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg (table a v _)
  funext q
  rcases q with ⟨q | q, h⟩ <;> rfl

end AddressPartition
end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSeedIntervals
section
/-!
# Allocating the actual intervals at every seed

Within each bin the charged bits are numbered in lexicographic cable-name
and bit-ordinal order. Direction `i` uses pool `i` of the permuted bin, with
one common, whole-block prefix at every direction. An uncharged cable uses
only its tail.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A)

/-- The charged bits in a bin, tagged by their public old cable name. -/
abbrev BinBits (a : A) := Σ e : {c : N.Edge // bin c = some a}, Fin (N.width e.val)

/-- Integral bin population before any pool cuts. -/
noncomputable def count (a : A) := Fintype.card (BinBits N bin a)

/-- The population counts all and only the widths of the bin's old cables. -/
theorem count_eq_sum (a : A) : count N bin a = ∑ e, if bin e = some a then N.width e else 0 := by
  unfold count BinBits
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun e => bin e = some a) _ (fun e => by simp) N.width]

noncomputable abbrev cableOrder : LinearOrder N.Edge :=
  LinearOrder.lift' (Fintype.equivFin N.Edge) (Fintype.equivFin N.Edge).injective

attribute [local instance] cableOrder

/-- Enumerate all the bin's bits, with each cable consecutive and its bits increasing. -/
noncomputable def rank (a : A) : BinBits N bin a ≃ Fin (count N bin a) :=
  (Fintype.orderIsoFinOfCardEq (Lex (BinBits N bin a)) rfl).symm.toEquiv

/-- The bin numbering is increasing on every old cable. -/
theorem rank_mono (a : A) (e : {c : N.Edge // bin c = some a}) :
    Monotone fun k : Fin (N.width e.val) => (rank N bin a ⟨e,k⟩).val := by
  intro k l h
  apply (Fintype.orderIsoFinOfCardEq (Lex (BinBits N bin a)) rfl).symm.monotone
  exact Sigma.Lex.right _ _ h

variable [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Number of whole width-`m` blocks available on every direction of a seed. -/
noncomputable def blocks (a : A) : ℕ :=
  Epoch.leastCount (fun i : Fin D => count N bin (perm i a) / D) / m

/-- Actual width selected by the seed in each of its bins. -/
noncomputable def common (a : A) : ℕ := blocks N bin perm m a * m

/-- Total matched width is precisely the pooled-bit count used in (6.3). -/
theorem pooledBits_eq (a : A) :
    Epoch.pooledBits m (fun i : Fin D => count N bin (perm i a)) = D * common N bin perm m a := by
  simp [Epoch.pooledBits, common, blocks, Nat.mul_comm]

/-- Width per direction, expressed as pooled bits divided by the dimension. -/
theorem common_eq_pooled_div (a : A) :
    common N bin perm m a = Epoch.pooledBits m (fun i : Fin D => count N bin (perm i a)) / D := by
  rw [pooledBits_eq, Nat.mul_div_cancel_left _ (NeZero.pos D)]

/-- Length of the prefix selected in pool `i` of actual bin `c`. -/
noncomputable def take (c : A) (i : Fin D) : ℕ := common N bin perm m ((perm i).symm c)

/-- Every matched prefix fits inside its own direction pool. -/
theorem take_le (c : A) (i : Fin D) : take N bin perm m c i ≤ count N bin c / D := by
  let a := (perm i).symm c
  let f := fun j : Fin D => count N bin (perm j a) / D
  have hmin : Epoch.leastCount f ≤ f i :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
  exact (Nat.div_mul_le_self (Epoch.leastCount f) m).trans (by simpa [f, a] using hmin)

/-- Physical band containing one bit of one old cable. -/
noncomputable def label (e : N.Edge) (k : Fin (N.width e)) : Band D :=
  match h : bin e with
  | none => none
  | some c => poolLabel (count N bin c / D) (take N bin perm m c)
      (rank N bin c ⟨⟨e,h⟩, k⟩).val

/-- On a charged cable the bit's pool is read from its sorted bin ordinal. -/
theorem label_at {c : A} (e : {e : N.Edge // bin e = some c}) (k : Fin (N.width e.val)) :
    label N bin perm m e.val k = poolLabel (count N bin c / D) (take N bin perm m c)
      (rank N bin c ⟨e,k⟩).val := by
  unfold label
  split
  · rename_i he
    cases he.symm.trans e.property
  · rename_i b he
    obtain rfl := Option.some.inj (he.symm.trans e.property)
    rfl

private theorem label_none (e : N.Edge) (h : bin e = none) (k : Fin (N.width e)) :
    label N bin perm m e k = none := by
  unfold label
  split
  · rfl
  · rename_i b he
    cases he.symm.trans h

/-- The split layout has a matched and residual band per direction and one tail per cable. -/
noncomputable abbrev layout := N.bands (label N bin perm m)

/-- The number of pieces per old cable is bounded independently of its bit width. -/
theorem card_layout : Fintype.card (layout N bin perm m).Edge = Fintype.card N.Edge * (2 * D + 1) := by
  change Fintype.card (N.Edge × Band D) = _
  simp [Band, Nat.mul_comm]

/-- Each old cable has exactly one available piece name per band, including empty pieces. -/
theorem pieces_per_cable (e : N.Edge) :
    Fintype.card {c : (layout N bin perm m).Edge // c.1 = e} = 2 * D + 1 := by
  let E : {c : (layout N bin perm m).Edge // c.1 = e} ≃ Band D := {
    toFun c := c.val.2
    invFun b := ⟨(e,b), rfl⟩
    left_inv c := by
      rcases c with ⟨⟨u,b⟩,h⟩
      change u = e at h
      subst u
      rfl
    right_inv _ := rfl }
  simpa [Band, Nat.mul_comm] using Fintype.card_congr E

/-- At either endpoint every band is a single contiguous interval of old bit ordinals. -/
theorem label_convex (e : N.Edge) {k l t : Fin (N.width e)} (hkl : k ≤ l) (hlt : l ≤ t)
    {band : Band D} (hk : label N bin perm m e k = band) (ht : label N bin perm m e t = band) :
    label N bin perm m e l = band := by
  cases h : bin e with
  | none => exact (label_none N bin perm m e h l).trans ((label_none N bin perm m e h k).symm.trans hk)
  | some c =>
    let e' : {e : N.Edge // bin e = some c} := ⟨e,h⟩
    rw [label_at N bin perm m e' k] at hk
    rw [label_at N bin perm m e' t] at ht
    rw [label_at N bin perm m e' l]
    have h₁ := rank_mono N bin c e' hkl
    have h₂ := rank_mono N bin c e' hlt
    cases band with
    | none => rw [poolLabel_tail (take_le N bin perm m c)] at hk ⊢; exact hk.trans h₁
    | some z =>
      rcases z with ⟨i,b⟩
      cases b
      · rw [poolLabel_residual (take_le N bin perm m c)] at hk ht ⊢
        exact ⟨hk.1.trans h₁, h₂.trans_lt ht.2⟩
      · rw [poolLabel_prefix (take_le N bin perm m c)] at hk ht ⊢
        exact ⟨hk.1.trans h₁, h₂.trans_lt ht.2⟩

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenAddressReplacement
section
/-!
# Exact combining step for all seed addresses

One public profile is a tuple of attained histograms, one per seed. The
combined profile network has one physical copy of the appropriate selector
wiring at each seed; its internal wire assignments remain private.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (e : PaidIdentity K D m) (j : A → ℕ)

/-- Public counts at each seed: the histogram must be attained by a word of
the matched block length, including the unique empty word at an empty match. -/
abbrev ProfileCounts := ∀ a : A, ↥(Finset.univ.image (@Profile.histogram e.count (j a)))

omit [Fintype A] in
/-- Counts in an attained histogram sum to the number of matched blocks. -/
theorem profileCounts_total (q : ProfileCounts e j) (a : A) :
    ∑ u, (q a).val u = j a := by
  obtain ⟨word, _, hw⟩ := Finset.mem_image.mp (q a).property
  rw [← hw]
  simpa using (Profile.cableWidth word rfl (fun _ => 1)).symm

variable {p : Pack D P bits K} (t : AddressPartition p.layout A)
variable (b : ∀ a, Bundle p.layout (t.part a) (j a * m))

/-- Concrete local histogram network on the slots exposed by this seed. -/
noncomputable def seedNetwork (q : ProfileCounts e j) (a : A) :=
  (b a).expose (e.profile (j a) (q a).val)

/-- Local tables that enforce the histogram and the order of the selected old slots. -/
noncomputable def seedTables (first : Fin D × Bool) (q : ProfileCounts e j) (a : A) :
    (seedNetwork e j t b q a).Tables K :=
  (b a).exposeTables _ (e.profileTables (j a) (q a).val first)

/-- Product of all physical seed networks realizes the joint wire equality
when summed over all public profile tuples. -/
theorem sum_seedNetworks (first : Fin D × Bool) (s : Ports (p.layout.cutWidths t.selected)) :
    p.layout.cutEquality t.selected s = ∑ q : ProfileCounts e j,
      (t.parallel (seedNetwork e j t b q)).value
        (t.parallelTables (seedNetwork e j t b q) (seedTables e j t b first q)) s := by
  rw [t.equality_product]
  simp only [AddressPartition.parallel_value]
  let H := fun a => Finset.univ.image (@Profile.histogram e.count (j a))
  let val := fun a (q : ↥(H a)) =>
    (e.profile (j a) q.val).value (e.profileTables (j a) q.val first) ((b a).gather (t.inputs s a))
  have hsum (a : A) : p.layout.cutEquality (t.part a) (t.inputs s a) = ∑ q : ↥(H a), val a q := by
    rw [(b a).cutEquality_gather]
    exact (e.profile_sum (j a) first _).symm.trans (Finset.sum_coe_sort (H a) _).symm
  simp_rw [hsum, Fintype.prod_sum]
  rfl

/-- One simultaneous shortening operation. Its choices depend only on the
public tuple of histogram counts. -/
noncomputable def combineSeeds (first : Fin D × Bool) : Replacement p := by
  let ix := (Fintype.equivFin (ProfileCounts e j)).symm
  exact {
    cables := t.selected
    count := Fintype.card (ProfileCounts e j)
    profile i := t.parallel (seedNetwork e j t b (ix i))
    entry i := t.parallelTables _ (seedTables e j t b first (ix i))
    joint s := (sum_seedNetworks e j t b first s).trans (ix.sum_comp (fun q =>
      (t.parallel (seedNetwork e j t b q)).value
        (t.parallelTables _ (seedTables e j t b first q)) s)).symm }

/-- The concrete output pack indexed directly by its public histogram tuple. -/
noncomputable def seedOutput (first : Fin D × Bool) (q : ProfileCounts e j) : Pack D P bits K :=
  let G := t.parallel (seedNetwork e j t b q)
  let T := t.parallelTables (seedNetwork e j t b q) (seedTables e j t b first q)
  ⟨(p.layout.cut t.selected).sew G, (p.layout.cut t.selected).sewTables G
    (p.layout.cutTables t.selected p.table) T⟩

/-- The direct histogram indexing gives exactly the summands of the adaptive step. -/
theorem branch_eq_seedOutput (first : Fin D × Bool) (i : Fin (Fintype.card (ProfileCounts e j))) :
    (combineSeeds e j t b first).branch i =
      seedOutput e j t b first ((Fintype.equivFin (ProfileCounts e j)).symm i) := rfl

/-- The pointwise pack identity, summed over the public count tuples themselves. -/
theorem sum_seedOutputs (first : Fin D × Bool) (x : Ports bits) :
    p.tensor x = ∑ q : ProfileCounts e j, (seedOutput e j t b first q).tensor x :=
  p.layout.value_replace t.selected p.table _ _ (sum_seedNetworks e j t b first) x

/-- Independent simultaneous profile choices give an exact sum of actual
full packs, valid under every assignment to the original free connections. -/
theorem combineSeeds_exact (first : Fin D × Bool) (x : Ports bits) :
    p.tensor x = ∑ i, ((combineSeeds e j t b first).branch i).tensor x :=
  (combineSeeds e j t b first).sum_branches x

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenAddressCost
section
/-!
# Charged length of a simultaneous profile replacement

The joint profile retains the unselected part of the exterior once. Its
other cables partition into hooks and internal profile cables at the
individual seed addresses, including their selector wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable {A : Type} [Fintype A] {H : Type*} [PseudoMetricSpace H] (t : AddressPartition N A)
variable (place : N.Site → H)
variable (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))
variable (sites : ∀ a, (G a).Site → H)

/-- Independent seed networks keep their own site placements. -/
def AddressPartition.parallelSites : (t.parallel G).Site → H :=
  fun v => sites v.1 v.2

/-- The selected old length is the sum over seeds. -/
theorem AddressPartition.selectedLength_sum :
    selectedLength N place t.selected = ∑ a, selectedLength N place (t.part a) := by
  let f := fun c : ↥t.selected => (N.width c.val : ℝ) * dist (place (N.src c.val)) (place (N.dst c.val))
  exact (t.edgeIndex.sum_comp f).symm.trans (Fintype.sum_sigma _)

/-- Internal charged cost of the joint profile is the sum over seed gadgets. -/
theorem AddressPartition.placedCost_parallel :
    placedCost (t.parallel G) (t.parallelSites G sites) = ∑ a, placedCost (G a) (sites a) :=
  Fintype.sum_sigma _

/-- Each endpoint hook belongs to the unique seed that selected its interval. -/
theorem AddressPartition.hookCost_parallel :
    hookCost (t.parallel G) (t.parallelSites G sites) (oldEndpoint N t.selected place) =
      ∑ a, hookCost (G a) (sites a) (oldEndpoint N (t.part a) place) := by
  let f := fun q : N.CutPorts t.selected => (N.cutWidths t.selected q : ℝ) *
    dist (oldEndpoint N t.selected place q) (t.parallelSites G sites ((t.parallel G).attach q))
  refine (t.portIndex.sum_comp f).symm.trans ((Fintype.sum_sigma _).trans ?_)
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro q _
  change f (t.includePort a q) = _
  dsimp only [f]
  rw [t.attach_include G a q]
  cases q <;> rfl

/-- One profile's actual charged output: it loses all matched old wires and
pays for all hooks and profile interiors. -/
theorem AddressPartition.chargedLength_parallel (charged : N.Edge → Bool)
    (hc : ∀ a c, c ∈ t.part a → charged c = true) :
    chargedLength ((N.cut t.selected).sew (t.parallel G))
        (Sum.elim place (t.parallelSites G sites)) (profileCharges N t.selected _ charged) =
      chargedLength N place charged - (∑ a, selectedLength N place (t.part a)) +
        ∑ a, (placedCost (G a) (sites a) + hookCost (G a) (sites a) (oldEndpoint N (t.part a) place)) := by
  have hall (c : N.Edge) (hc' : c ∈ t.selected) : charged c = true := by
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hc'
    exact hc a c ha
  rw [chargedLength_replace N place charged t.selected hall, t.selectedLength_sum place,
    t.placedCost_parallel, t.hookCost_parallel, Finset.sum_add_distrib]

/-- Geometric data selected by the motion and bin at a single seed. -/
structure SeedChart (I : Type*) [Fintype I] (D : ℕ) where
  /-- Half the common length of matched segments. -/
  radius : ℝ
  /-- Directions of the representative orthogonal crossing. -/
  axes : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] PiLp 2 (fun _ : I => ℂ)
  /-- Representative center in the lifted host. -/
  center : HyperbolicHost I

variable {I : Type*} [Fintype I]

/-- Actual host position of an inserted site. -/
noncomputable def SeedChart.atSite (c : SeedChart I D) (z : EuclideanSpace ℝ (Fin D)) :=
  shiftTo c.center (productChart (c.radius • c.axes z))

/-- Canonical endpoint toward which an old slot is hooked. -/
noncomputable def SeedChart.atTerminal (c : SeedChart I D) (q : Fin D × Bool) :=
  shiftTo c.center (productLine (c.axes (antipodalPosition q)) c.radius)

variable {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m) (j : A → ℕ)
variable (p : Pack D P bits K) (u : AddressPartition p.layout A)
variable (b : ∀ a, Bundle p.layout (u.part a) (j a * m))

/-- Total charged length of the actual network for a joint histogram tuple. -/
noncomputable def combinedLength (oldSites : p.layout.Site → HyperbolicHost I)
    (charged : p.layout.Edge → Bool) (charts : A → SeedChart I D) (q : ProfileCounts e j) : ℝ :=
  let nets := seedNetwork e j u b q
  let host := fun a v => (charts a).atSite ((nets a).position v)
  chargedLength ((p.layout.cut u.selected).sew (u.parallel nets))
    (Sum.elim oldSites (u.parallelSites nets host)) (profileCharges p.layout u.selected _ charged)

/-- For every simultaneous profile, the sewn pack saves a fixed fraction
of the sum of the actually matched old lengths. The constants precede
the pack, seed addresses, subdivisions, and public counts. -/
theorem combinedLength_saving (hD : 0 < D) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ {P : Type*} {bits : P → ℕ}
      (p : Pack D P bits K) {A : Type} [Fintype A] (u : AddressPartition p.layout A)
      (j : A → ℕ) (b : ∀ a, Bundle p.layout (u.part a) (j a * m))
      (oldSites : p.layout.Site → HyperbolicHost I) (charged : p.layout.Edge → Bool)
      (charts : A → SeedChart I D),
      (∀ a, (charts a).radius ∈ Set.Icc (0 : ℝ) h) →
      (∀ a c, c ∈ u.part a → charged c = true) →
      (∀ a (c : ↥(u.part a)), dist (oldSites (p.layout.src c.val)) (oldSites (p.layout.dst c.val)) =
        2*(charts a).radius) →
      (∀ a (q : p.layout.CutPorts (u.part a)), dist (oldEndpoint p.layout (u.part a) oldSites q)
        ((charts a).atTerminal ((b a).terminal q)) ≤ ν/4*(charts a).radius) →
      ∀ q : ProfileCounts e j, combinedLength e j p u b oldSites charged charts q ≤
        chargedLength p.layout oldSites charged - (ν/2) * ∑ a, selectedLength p.layout oldSites (u.part a) := by
  obtain ⟨ν, hν, h, hh, save⟩ := Bundle.paid_host_saving (I := I) e hD hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro P bits p A _ u j b oldSites charged charts hr hc hl hn q
  let nets := seedNetwork e j u b q
  let sites := fun a v => (charts a).atSite ((nets a).position v)
  have hlocal (a : A) : placedCost (nets a) (sites a) +
      hookCost (nets a) (sites a) (oldEndpoint p.layout (u.part a) oldSites) ≤
      selectedLength p.layout oldSites (u.part a) - ν/2 * selectedLength p.layout oldSites (u.part a) := by
    have h' := save (charts a).radius (hr a) p.layout oldSites charged (u.part a) (hc a)
      (j a) (b a) (q a).val (profileCounts_total e j q a) (charts a).axes (charts a).center (hl a) (hn a)
    have hx := chargedLength_replace p.layout oldSites charged (u.part a) (hc a) (nets a) (sites a)
    change chargedLength ((p.layout.cut (u.part a)).sew (nets a)) (Sum.elim oldSites (sites a))
      (profileCharges p.layout (u.part a) (nets a) charged) ≤ _ at h'
    linarith only [hx, h']
  unfold combinedLength
  rw [u.chargedLength_parallel oldSites nets sites charged hc]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun a _ => hlocal a
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at ht
  linarith only [ht]

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSeedIntervalsBundles
section
/-!
# The common matched ordinals and actual seed bundles

A matched physical cable is exactly one prefix of an old cable in the seed's
permuted bin. Concatenate the pieces by their old cable names. At both
terminals the resulting word uses the same ordinal in the same pool prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Direction field in a physical band name, used only on selected prefixes. -/
def direction (b : Band D) : Fin D := b.elim 0 Prod.fst

/-- Select exactly the matched prefixes in the seed's `D` permuted bins. -/
noncomputable def partition : AddressPartition (layout N bin perm m) A where
  part a := Finset.univ.filter fun c =>
    c.2 = some (direction c.2, true) ∧ bin c.1 = some (perm (direction c.2) a)
  unique := by
    intro a b c h₁ h₂
    have h := (Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2
    exact (perm (direction c.2)).injective (Option.some.inj h)

/-- Every selected old cable belongs to the correct permuted bin. -/
theorem bin_selected {a : A} (e : ↥((partition N bin perm m).part a)) :
    bin e.val.1 = some (perm (direction e.val.2) a) := (Finset.mem_filter.mp e.property).2.2

abbrev AxisEdges (a : A) (d : Fin D) :=
  {e : ↥((partition N bin perm m).part a) // direction e.val.2 = d}

noncomputable def selectedEquiv (a : A) (d : Fin D) :
    {e : N.Edge // bin e = some (perm d a)} ≃ AxisEdges N bin perm m a d where
  toFun e := ⟨⟨(e.val, some (d,true)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, e.property⟩⟩, rfl⟩
  invFun e := ⟨e.val.val.1, (bin_selected N bin perm m e.val).trans (by rw [e.property])⟩
  left_inv _ := rfl
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    change (e.val.val.1, some (d,true)) = e.val.val
    refine Prod.ext (by rfl) ?_
    have h := (Finset.mem_filter.mp e.val.property).2.1
    rw [e.property] at h
    exact h.symm

noncomputable def oldPrefix (a : A) (d : Fin D) :
    (Σ e : {c : N.Edge // bin c = some (perm d a)},
      N.BandBits (label N bin perm m) e.val (some (d,true))) ≃
    {t : BinBits N bin (perm d a) // label N bin perm m t.1.val t.2 = some (d,true)} where
  toFun t := ⟨⟨t.1,t.2.val⟩,t.2.property⟩
  invFun t := ⟨t.val.1,⟨t.val.2,t.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def orderedPrefix (a : A) (d : Fin D) :
    (Σ e : {e : N.Edge // bin e = some (perm d a)},
      Fin ((layout N bin perm m).width (e.val, some (d,true)))) ≃ Fin (blocks N bin perm m a * m) := by
  let c := perm d a
  let toBits := Equiv.sigmaCongrRight fun (e : {c' : N.Edge // bin c' = some c}) =>
    (N.bandOrder (label N bin perm m) e.val (some (d,true))).toEquiv
  let toRank := (rank N bin c).subtypeEquiv (p := fun t =>
      label N bin perm m t.1.val t.2 = some (d,true))
    (q := fun k => poolLabel (count N bin c / D) (take N bin perm m c) k.val = some (d,true))
    fun t => by rw [label_at N bin perm m t.1 t.2]
  let toPrefix := prefixOrder (take_le N bin perm m c)
    (Nat.mul_div_le (count N bin c) D) d
  exact toBits.trans ((oldPrefix N bin perm m a d).trans (toRank.trans
    (toPrefix.trans (finCongr (by simp [take, c, common])))))

/-- The matched prefix of an actual old cable, regarded as a selected interval in this direction. -/
noncomputable def prefixEdge (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)}) :
    {z : ↥((partition N bin perm m).part a) // direction z.val.2 = d} :=
  selectedEquiv N bin perm m a d e

/-- One seed's bundle, with the common integer prefix ordinal used at both ends. -/
noncomputable def bundle (positive : N.Edge → Bool) (a : A) :
    Bundle (layout N bin perm m) ((partition N bin perm m).part a) (blocks N bin perm m a * m) where
  axis e := direction e.val.2
  positive e := positive e.val.1
  order d :=
    let W := fun e : AxisEdges N bin perm m a d => Fin ((layout N bin perm m).width e.val.val)
    (Equiv.sigmaCongrLeft (β := W) (selectedEquiv N bin perm m a d)).symm.trans
      (orderedPrefix N bin perm m a d)

/-- At a matched prefix the joint terminal reads the old sorted bit ordinal minus the pool start. -/
theorem bundle_order_rank (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)})
    (k : Fin ((layout N bin perm m).width (e.val,some (d,true)))) :
    ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val =
      (rank N bin (perm d a) ⟨e, (N.bandOrder (label N bin perm m) e.val (some (d,true)) k).val⟩).val -
        d.val * (count N bin (perm d a) / D) := by
  let W := fun e : AxisEdges N bin perm m a d => Fin ((layout N bin perm m).width e.val.val)
  let push := Equiv.sigmaCongrLeft (β := W) (selectedEquiv N bin perm m a d)
  change (orderedPrefix N bin perm m a d (push.symm (push ⟨e,k⟩))).val = _
  rw [push.symm_apply_apply]
  unfold orderedPrefix
  rfl

/-- Charged length selected by all seeds equals the sum of their matched bit counts times lengths. -/
theorem selectedLength_eq [Fintype A] {H : Type*} [PseudoMetricSpace H]
    (place : N.Site → H) (length : A → ℝ)
    (hℓ : ∀ e c, bin e = some c → dist (place (N.src e)) (place (N.dst e)) = length c)
    (hperm : ∀ d a, length (perm d a) = length a) :
    Epoch.selectedLength (layout N bin perm m) place (partition N bin perm m).selected =
      ∑ a, length a * Epoch.pooledBits m (fun d : Fin D => count N bin (perm d a)) := by
  let t := partition N bin perm m
  let L := layout N bin perm m
  let weight := fun e : ↥t.selected =>
    (L.width e.val : ℝ) * dist (place (L.src e.val)) (place (L.dst e.val))
  change (∑ e : ↥t.selected, weight e) = _
  rw [← t.edgeIndex.sum_comp weight, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  have hdist (e : ↥(t.part a)) :
      dist (place (L.src e.val)) (place (L.dst e.val)) = length a :=
    (hℓ _ _ (bin_selected N bin perm m e)).trans (hperm _ _)
  change (∑ e : ↥(t.part a), (L.width e.val : ℝ) *
    dist (place (L.src e.val)) (place (L.dst e.val))) = _
  simp_rw [hdist]
  rw [← Finset.sum_mul, ← Nat.cast_sum, pooledBits_eq]
  rw [(bundle N bin perm m (fun _ => true) a).totalWidth]
  exact mul_comm _ _

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end
end
end
