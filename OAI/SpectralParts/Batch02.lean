module
-- Split at an original section boundary. See NOTICE and audit/line-limits.md.
public import OAI.SpectralParts.Batch02Middle

@[expose] public section
-- PART OAI.SpectralParts.P06
section


-- MODULE OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Convex.FixedPoint
section
namespace OAI

/-! Fixed points of continuous maps on compact convex sets of real-valued functions. -/

namespace MatrixMultiplication.AuxiliarySeparation

open Set
open scoped BigOperators

private def weightSimplex (J : Type*) [Fintype J] : Set (J → ℝ) :=
  {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1}

private theorem weightSimplex_convex (J : Type*) [Fintype J] :
    Convex ℝ (weightSimplex J) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro j
    exact add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2]
    simpa using hab

private theorem weightSimplex_compact (J : Type*) [Fintype J] :
    IsCompact (weightSimplex J) := by
  have hc : IsClosed (weightSimplex J) := by
    change IsClosed ({w : J → ℝ | ∀ j, 0 ≤ w j} ∩ {w | ∑ j, w j = 1})
    have hn : IsClosed {w : J → ℝ | ∀ j, 0 ≤ w j} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const
        (continuous_apply j : Continuous (fun w : J → ℝ => w j))
    exact hn.inter
      (isClosed_eq (continuous_finsetSum _ fun _ _ => continuous_apply _) continuous_const)
  apply isCompact_Icc.of_isClosed_subset hc
  intro w hw
  constructor
  · exact hw.1
  · intro j
    calc
      w j ≤ ∑ k, w k := Finset.single_le_sum (fun k _ => hw.1 k) (Finset.mem_univ j)
      _ = 1 := hw.2

/-- A finite continuous system of barycentric weights gives an approximate fixed point.
The approximation is measured on any prescribed finite set of coordinates. -/
theorem exists_approximate_fixedPoint_of_weights
    {I J : Type*} [Fintype J] [Nonempty J]
    {K : Set (I → ℝ)} (hK : Convex ℝ K) (f : C(K, K))
    (a : J → K) (w : J → C(K, ℝ))
    (hw0 : ∀ j x, 0 ≤ w j x) (hw1 : ∀ x, ∑ j, w j x = 1)
    (s : Finset I) (ε : ℝ)
    (hclose : ∀ x j, w j x ≠ 0 → ∀ i ∈ s, |(a j).val i - x.val i| ≤ ε) :
    ∃ x : K, ∀ i ∈ s, |(f x).val i - x.val i| ≤ ε := by
  classical
  let D := weightSimplex J
  let b : D → K := fun v =>
    ⟨∑ j, v.val j • (a j).val,
      hK.sum_mem (fun j _ => v.property.1 j) v.property.2 (fun j _ => (a j).property)⟩
  have hb : Continuous b := by
    apply Continuous.subtype_mk
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_subtype_val).smul continuous_const
  let q : K → D := fun x => ⟨fun j => w j x, (fun j => hw0 j x), hw1 x⟩
  have hq : Continuous q := by
    exact (continuous_pi fun j => (w j).continuous).subtype_mk _
  let g : C(D, D) := ⟨fun v => q (f (b v)), hq.comp (f.continuous.comp hb)⟩
  have hDne : D.Nonempty := by
    let j₀ : J := Classical.choice inferInstance
    refine ⟨Pi.single j₀ 1, ?_, ?_⟩
    · intro j
      by_cases h : j = j₀ <;> simp [h]
    · simp
  obtain ⟨v, hv⟩ := brouwer_fixed_point D (weightSimplex_convex J)
    (weightSimplex_compact J) hDne g
  let x := b v
  have hwv (j : J) : w j (f x) = v.val j := congrArg (fun t : D => t.val j) hv
  refine ⟨x, fun i hi => ?_⟩
  have hx : x.val i - (f x).val i = ∑ j, v.val j * ((a j).val i - (f x).val i) := by
    change (∑ j, v.val j • (a j).val) i - (f x).val i = _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, v.property.2, one_mul]
  rw [abs_sub_comm, hx]
  calc
    |∑ j, v.val j * ((a j).val i - (f x).val i)|
        ≤ ∑ j, |v.val j * ((a j).val i - (f x).val i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, v.val j * |(a j).val i - (f x).val i| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_mul, abs_of_nonneg (v.property.1 j)]
    _ ≤ ∑ j, v.val j * ε := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : v.val j = 0
      · simp [hj]
      · exact mul_le_mul_of_nonneg_left
          (hclose (f x) j (by rwa [hwv]) i hi) (v.property.1 j)
    _ = ε := by rw [← Finset.sum_mul, v.property.2, one_mul]

theorem exists_finite_partition_weights {I : Type*} {K : Set (I → ℝ)}
    (hK : IsCompact K) (s : Finset I) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ a : Fin n → K, ∃ w : Fin n → C(K, ℝ),
      (∀ x j, 0 ≤ w j x) ∧ (∀ x, ∑ j, w j x = 1) ∧
      (∀ x j, w j x ≠ 0 → ∀ i ∈ s, |(a j).val i - x.val i| < ε) := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U : K → Set K := fun a => {x | ∀ i ∈ s, |a.val i - x.val i| < ε}
  have hUo : ∀ a, IsOpen (U a) := by
    intro a
    have hUa : U a = ⋂ i ∈ s, {x : K | |a.val i - x.val i| < ε} := by
      ext x
      simp [U]
    rw [hUa]
    apply isOpen_biInter_finset
    intro i hi
    exact isOpen_lt (continuous_const.sub ((continuous_apply i).comp continuous_subtype_val)).abs continuous_const
  have hUc : (univ : Set K) ⊆ ⋃ a, U a := by
    intro x hx
    refine mem_iUnion.mpr ⟨x, ?_⟩
    intro i hi
    simpa using hε
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo hUc
  have htc : (univ : Set K) ⊆ ⋃ a : t, U a.val := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hat, hax⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨⟨a, hat⟩, hax⟩
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun a : t => U a.val) (fun a => hUo a.val) htc
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, (fun j => (e j).val), (fun j => w (e j)), ?_, ?_, ?_⟩
  · intro x j
    exact w.nonneg (e j) x
  · intro x
    change ∑ j, w (e j) x = 1
    calc
      ∑ j, w (e j) x = ∑ a : t, w a x := e.sum_comp (fun a => w a x)
      _ = 1 := by simpa only [finsum_eq_sum_of_fintype] using w.sum_eq_one (mem_univ x)
  · intro x j hj i hi
    exact hw (e j) (subset_closure hj) i hi


theorem exists_finite_partition_weights_nonempty {I : Type*} {K : Set (I → ℝ)}
    (hK : IsCompact K) (hne : K.Nonempty) (s : Finset I) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : Fin n → K, ∃ w : Fin n → C(K, ℝ),
      (∀ x j, 0 ≤ w j x) ∧ (∀ x, ∑ j, w j x = 1) ∧
      (∀ x j, w j x ≠ 0 → ∀ i ∈ s, |(a j).val i - x.val i| < ε) := by
  obtain ⟨n, a, w, hw0, hw1, hwa⟩ := exists_finite_partition_weights hK s hε
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    obtain ⟨x, hx⟩ := hne
    simpa using hw1 ⟨x, hx⟩
  exact ⟨n, hn, a, w, hw0, hw1, hwa⟩

theorem compact_approx_limit {I : Type*} {K : Set (I → ℝ)}
    (hK : IsCompact K) (_hne : K.Nonempty) (f : K → (I → ℝ)) (hf : Continuous f)
    (happrox : ∀ s : Finset I, ∀ ε : ℝ, 0 < ε →
      ∃ x : K, ∀ i ∈ s, |f x i - x.val i| ≤ ε) :
    ∃ x : K, f x = x.val := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let C : (I × {ε : ℝ // 0 < ε}) → Set K :=
    fun p => {x | |f x p.1 - x.val p.1| ≤ p.2.val}
  have hclosed (p : I × {ε : ℝ // 0 < ε}) : IsClosed (C p) := by
    exact isClosed_le
      (((continuous_apply p.1).comp hf).sub
        ((continuous_apply p.1).comp continuous_subtype_val)).abs continuous_const
  have hfinite (s : Finset (I × {ε : ℝ // 0 < ε})) :
      (⋂ p ∈ s, C p).Nonempty := by
    let es : Finset ℝ := insert 1 (s.image fun p => p.2.val)
    have hes : es.Nonempty := ⟨1, by simp [es]⟩
    have he : 0 < es.min' hes := by
      rw [Finset.lt_min'_iff]
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · norm_num
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
        exact p.2.property
    obtain ⟨x, hx⟩ := happrox (s.image Prod.fst) (es.min' hes) he
    refine ⟨x, ?_⟩
    simp only [Set.mem_iInter]
    intro p hp
    exact (hx p.1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)).trans
      (Finset.min'_le es p.2.val (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  refine ⟨x, funext fun i => ?_⟩
  have hzero : |f x i - x.val i| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    simpa only [C, Set.mem_ofPred_eq, zero_add] using
      (Set.mem_iInter.mp hx (i, ⟨ε, hε⟩))
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))


/-- Schauder--Tychonoff for an arbitrary product of real lines. Compactness of the
set, rather than finite dimensionality of the ambient space, is the hypothesis. -/
theorem compact_convex_fixedPoint {I : Type*} {K : Set (I → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (f : C(K, K)) : ∃ x : K, f x = x := by
  have happrox : ∀ s : Finset I, ∀ ε : ℝ, 0 < ε →
      ∃ x : K, ∀ i ∈ s, |(f x).val i - x.val i| ≤ ε := by
    intro s ε hε
    obtain ⟨n, hn, a, w, hw0, hw1, hwa⟩ :=
      exists_finite_partition_weights_nonempty hKcompact hKne s hε
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact exists_approximate_fixedPoint_of_weights hKconvex f a w
      (fun j x => hw0 x j) hw1 s ε
      (fun x j hj i hi => (hwa x j hj i hi).le)
  obtain ⟨x, hx⟩ := compact_approx_limit hKcompact hKne
    (fun x => (f x).val) (continuous_subtype_val.comp f.continuous) happrox
  exact ⟨x, Subtype.ext hx⟩

/-- An unbundled form of the product-space fixed-point theorem. -/
theorem compact_convex_fixedPoint_of_continuous {I : Type*} {K : Set (I → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (f : K → K) (hf : Continuous f) : ∃ x : K, f x = x :=
  compact_convex_fixedPoint hKcompact hKconvex hKne ⟨f, hf⟩

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.Model
section
namespace OAI

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Arithmetic

inductive Gate (F Input Register : Type*) where
  | constant : F → Gate F Input Register
  | input : Input → Gate F Input Register
  | add : Register → Register → Gate F Input Register
  | sub : Register → Register → Gate F Input Register
  | mul : Register → Register → Gate F Input Register

namespace Gate

variable {F Input Register : Type*}

def cost : Gate F Input Register → ℕ
  | .constant _ => 0
  | .input _ => 0
  | .add _ _ => 1
  | .sub _ _ => 1
  | .mul _ _ => 1

def eval [Field F] (inputs : Input → F) (registers : Register → F) :
    Gate F Input Register → F
  | .constant z => z
  | .input i => inputs i
  | .add i j => registers i + registers j
  | .sub i j => registers i - registers j
  | .mul i j => registers i * registers j

end Gate

inductive Program (F Input : Type*) : ℕ → Type _ where
  | nil : Program F Input 0
  | step {r : ℕ} : Program F Input r → Gate F Input (Fin r) → Program F Input (r + 1)

namespace Program

variable {F Input : Type*}

def eval [Field F] : {r : ℕ} → Program F Input r → (Input → F) → Fin r → F
  | 0, .nil, _ => Fin.elim0
  | _ + 1, .step p g, inputs =>
    Fin.cases (g.eval inputs (p.eval inputs)) (p.eval inputs)

def cost : {r : ℕ} → Program F Input r → ℕ
  | 0, .nil => 0
  | _ + 1, .step p g => p.cost + g.cost

end Program

abbrev MatrixInput (a b c : ℕ) := (Fin a × Fin b) ⊕ (Fin b × Fin c)

def matrixInputs {F : Type*} {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) F) (B : Matrix (Fin b) (Fin c) F) :
    MatrixInput a b c → F
  | .inl (i, j) => A i j
  | .inr (j, k) => B j k

structure MatrixAlgorithm (F : Type*) (a b c : ℕ) where
  registers : ℕ
  program : Program F (MatrixInput a b c) registers
  output : Fin a → Fin c → Fin registers

namespace MatrixAlgorithm

variable {F : Type*} [Field F] {a b c : ℕ}

def eval (P : MatrixAlgorithm F a b c)
    (A : Matrix (Fin a) (Fin b) F) (B : Matrix (Fin b) (Fin c) F) :
    Matrix (Fin a) (Fin c) F :=
  fun i k => P.program.eval (matrixInputs A B) (P.output i k)

def Correct (P : MatrixAlgorithm F a b c) : Prop :=
  ∀ (A : Matrix (Fin a) (Fin b) F) (B : Matrix (Fin b) (Fin c) F), P.eval A B = A * B

def cost (P : MatrixAlgorithm F a b c) : ℕ := P.program.cost

end MatrixAlgorithm

/-- Positive slack, one uniform constant, and a correct program at every size. -/
def AdmissibleExponent (F : Type*) [Field F] (τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∃ P : MatrixAlgorithm F n n n,
      P.Correct ∧ (P.cost : ℝ) ≤ C * (n : ℝ) ^ (τ + ε)

def omega (F : Type*) [Field F] : ℝ := sInf {τ : ℝ | AdmissibleExponent F τ}

/-- The inner dimension of an `n × n^k` by `n^k × n` multiplication. -/
def innerSize (n : ℕ) (k : ℝ) : ℕ := ⌈(n : ℝ) ^ k⌉₊

def RectangularAdmissibleExponent (F : Type*) [Field F] (k τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∃ P : MatrixAlgorithm F n (innerSize n k) n,
      P.Correct ∧ (P.cost : ℝ) ≤ C * (n : ℝ) ^ (τ + ε)

def rectangularOmega (F : Type*) [Field F] (k : ℝ) : ℝ :=
  sInf {τ : ℝ | RectangularAdmissibleExponent F k τ}

/-- The dual exponent is a supremum of exact exponent-two rectangular shapes. -/
def complexAlpha : ℝ :=
  sSup {k : ℝ | k ∈ Set.Icc 0 1 ∧ rectangularOmega ℂ k = 2}

end MatrixMultiplication.Arithmetic

end

end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.DyadicSegment.GeodesicExtensionTimes
section
/-! # Dyadic times for iterated midpoint segments

Rounding a nonnegative time down to the grid of mesh `2⁻ⁿ` gives nested
adjacent cells and converges to the original time.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter Topology

namespace DyadicSegment

/-- The grid index immediately to the left of a nonnegative time. -/
def index (n : ℕ) (t : ℝ) : ℕ := ⌊(2 : ℝ) ^ n * t⌋₊

@[simp] theorem index_zero (n : ℕ) : index n 0 = 0 := by simp [index]

@[simp] theorem index_one (n : ℕ) : index n 1 = 2 ^ n := by
  simp only [index, mul_one]
  exact_mod_cast Nat.floor_natCast (R := ℝ) (2 ^ n)

theorem index_mono (n : ℕ) : Monotone (index n) :=
  fun _ _ h ↦ Nat.floor_mono (mul_le_mul_of_nonneg_left h (by positivity))

theorem index_le (n : ℕ) {t : ℝ} (ht : t ≤ 1) : index n t ≤ 2 ^ n := by
  simpa using index_mono n ht

theorem index_refine (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    index (n + 1) t = 2 * index n t ∨ index (n + 1) t = 2 * index n t + 1 := by
  have hfloor : (index n t : ℝ) ≤ 2 ^ n * t := Nat.floor_le (by positivity)
  have hsucc : 2 ^ n * t < (index n t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : 2 * index n t ≤ index (n + 1) t := by
    apply Nat.le_floor
    push_cast
    rw [pow_succ]
    linarith
  have hhi : index (n + 1) t < 2 * index n t + 2 := by
    apply (Nat.floor_lt (by positivity)).2
    push_cast
    rw [pow_succ]
    linarith
  omega

theorem tendsto_index_div {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ (index n t : ℝ) / 2 ^ n) atTop (𝓝 t) := by
  have hmesh : Tendsto (fun n : ℕ ↦ 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub hmesh) tendsto_const_nhds
  · intro n
    have h := Nat.lt_floor_add_one ((2 : ℝ) ^ n * t)
    change (2 : ℝ) ^ n * t < (index n t : ℝ) + 1 at h
    change t - 1 / 2 ^ n ≤ (index n t : ℝ) / 2 ^ n
    rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    linarith
  · intro n
    apply (div_le_iff₀ (by positivity)).2
    rw [mul_comm]
    exact Nat.floor_le (by positivity)

end DyadicSegment

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.Scaling
section
/-! # Logarithmic scaling of rectangular wire dimensions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology

noncomputable section

/-- The integer wire dimension at scale `N` and weight `w`. -/
def wireDimension (N : ℕ) (w : ℝ) : ℕ := ⌈(N : ℝ) ^ w⌉₊

theorem wireDimension_pos {N : ℕ} (hN : 0 < N) (w : ℝ) : 0 < wireDimension N w := by
  exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)

theorem wireDimension_log_ge {N : ℕ} (hN : 0 < N) (w : ℝ) :
    w * Real.logb 2 N ≤ Real.logb 2 (wireDimension N w) := by
  have h : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [← Real.logb_rpow_eq_mul_logb_of_pos h]
  exact Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos h w) (Nat.le_ceil _)

theorem dyadic_wireDimension_log_ge (k : ℕ) (w : ℝ) :
    (k : ℝ) * w ≤ Real.logb 2 (wireDimension (2 ^ k) w) := by
  have h := wireDimension_log_ge (N := 2 ^ k) (by positivity) w
  push_cast at h
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, mul_comm] at h
  exact h

/-- For positive scales and nonnegative weights, rounding costs a factor of at most two. -/
theorem wireDimension_le {N : ℕ} (hN : 1 ≤ N) {w : ℝ} (hw : 0 ≤ w) :
    (wireDimension N w : ℝ) ≤ 2 * (N : ℝ) ^ w := by
  have hp : 1 ≤ (N : ℝ) ^ w := Real.one_le_rpow (by exact_mod_cast hN) hw
  unfold wireDimension
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans hp)]

/-- Rounding a wire dimension up adds at most one bit for nonnegative weights. -/
theorem wireDimension_log_le {N : ℕ} (hN : 0 < N) {w : ℝ} (hw : 0 ≤ w) :
    Real.logb 2 (wireDimension N w) ≤ 1 + w * Real.logb 2 N := by
  calc
    _ ≤ Real.logb 2 (2 * (N : ℝ) ^ w) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast wireDimension_pos hN w) (wireDimension_le hN hw)
    _ = _ := by rw [Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num), Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]

/-- The normalized logarithmic dimension converges to the wire weight. -/
theorem tendsto_log_wireDimension_div {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun N : ℕ ↦ Real.logb 2 (wireDimension N w) / Real.logb 2 N) atTop (𝓝 w) := by
  have ht : Tendsto (fun N : ℕ ↦ (Real.logb 2 N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((Real.tendsto_logb_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun N : ℕ ↦ (Real.logb 2 N)⁻¹ + w) atTop (𝓝 w) by
      simpa using ht.add_const w)
  · filter_upwards [eventually_gt_atTop 1] with N hN
    have hd := Real.logb_pos (b := 2) (by norm_num) (x := (N : ℝ)) (by exact_mod_cast hN)
    exact (le_div_iff₀ hd).mpr (wireDimension_log_ge (by omega) w)
  · filter_upwards [eventually_gt_atTop 1] with N hN
    have hd := Real.logb_pos (b := 2) (by norm_num) (x := (N : ℝ)) (by exact_mod_cast hN)
    apply (div_le_iff₀ hd).mpr
    rw [add_mul, inv_mul_cancel₀ hd.ne']
    exact wireDimension_log_le (by omega) hw

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.Probability.SpanningForest.CauchyBinet
section
namespace OAI

noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace Problem336.CauchyBinet

variable {R m n : Type*} [CommRing R]
variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem coeff_det_one_add_X_smul_card (M : Matrix n n R) :
    (Matrix.det (1 + (X : R[X]) • M.map C)).coeff (Fintype.card n) = M.det := by
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  have hsets : (Finset.univ : Finset n).powersetCard (Fintype.card n) =
      {Finset.univ} := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_singleton]
    exact Finset.card_eq_iff_eq_univ s
  rw [hsets, Finset.sum_singleton]
  let e : (Finset.univ : Finset n) ≃ n :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Matrix.det_submatrix_equiv_self e M

theorem det_one_add_X_mul_comm (A : Matrix n m R) (B : Matrix m n R) :
    Matrix.det (1 + (X : R[X]) • (A * B).map C) =
      Matrix.det (1 + (X : R[X]) • (B * A).map C) := by
  simpa only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul] using
    Matrix.det_one_add_mul_comm ((X : R[X]) • A.map C) (B.map C)

theorem det_mul_eq_sum_principal_minors (A : Matrix n m R) (B : Matrix m n R) :
    Matrix.det (A * B) =
      ∑ s ∈ (Finset.univ : Finset m).powersetCard (Fintype.card n),
        Matrix.det ((B * A).submatrix (Subtype.val : s → m) (Subtype.val : s → m)) := by
  rw [← coeff_det_one_add_X_smul_card (A * B), det_one_add_X_mul_comm A B,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors]

theorem det_mul_transpose_eq_sum_principal_minors (A : Matrix n m R) :
    Matrix.det (A * A.transpose) =
      ∑ s ∈ (Finset.univ : Finset m).powersetCard (Fintype.card n),
        Matrix.det ((A.transpose * A).submatrix
          (Subtype.val : s → m) (Subtype.val : s → m)) :=
  det_mul_eq_sum_principal_minors A A.transpose

abbrev ColumnSets (n m : Type*) [Fintype n] [Fintype m] :=
  ((Finset.univ : Finset m).powersetCard (Fintype.card n))

def columnIndexEquiv (s : ColumnSets n m) : (s.val : Finset m) ≃ n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_coe]
    exact (Finset.mem_powersetCard.mp s.property).2)

def columnMinor (A : Matrix n m R) (s : ColumnSets n m) :
    Matrix (s.val : Finset m) (s.val : Finset m) R :=
  A.submatrix (columnIndexEquiv s) Subtype.val

omit [DecidableEq m] [DecidableEq n] in
theorem columnMinor_map {S : Type*} [CommRing S]
    (A : Matrix n m R) (f : R →+* S) (s : ColumnSets n m) :
    columnMinor (A.map f) s = (columnMinor A s).map f := rfl

omit [DecidableEq n] in
theorem columnMinor_map_det {S : Type*} [CommRing S]
    (A : Matrix n m R) (f : R →+* S) (s : ColumnSets n m) :
    (columnMinor (A.map f) s).det = f (columnMinor A s).det := by
  rw [columnMinor_map]
  exact (RingHom.map_det f (columnMinor A s)).symm

theorem det_mul_eq_sum_minors (A : Matrix n m R) (B : Matrix m n R) :
    Matrix.det (A * B) =
      ∑ s : ColumnSets n m,
        (columnMinor A s).det *
          (B.submatrix Subtype.val (columnIndexEquiv s)).det := by
  rw [det_mul_eq_sum_principal_minors, ← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Matrix.submatrix_mul_equiv B A Subtype.val (columnIndexEquiv s) Subtype.val,
    Matrix.det_mul]
  exact mul_comm _ _

theorem det_mul_transpose_eq_sum_sq_minors (A : Matrix n m R) :
    Matrix.det (A * A.transpose) =
      ∑ s : ColumnSets n m, (columnMinor A s).det ^ 2 := by
  rw [det_mul_eq_sum_minors]
  apply Finset.sum_congr rfl
  intro s _
  have ht : A.transpose.submatrix Subtype.val (columnIndexEquiv s) =
      (columnMinor A s).transpose := rfl
  rw [ht, Matrix.det_transpose, pow_two]

omit [DecidableEq n] in
theorem columnMinor_mul_diagonal (A : Matrix n m R) (w : m → R)
    (s : ColumnSets n m) :
    columnMinor (A * Matrix.diagonal w) s =
      columnMinor A s * Matrix.diagonal (fun j : (s.val : Finset m) => w j.val) := by
  ext i j
  simp [columnMinor, Matrix.mul_diagonal]

theorem det_weighted_gram_eq_sum_sq_minors (A : Matrix n m R) (w : m → R) :
    Matrix.det (A * Matrix.diagonal w * A.transpose) =
      ∑ s : ColumnSets n m,
        (∏ j : (s.val : Finset m), w j.val) * (columnMinor A s).det ^ 2 := by
  rw [det_mul_eq_sum_minors]
  apply Finset.sum_congr rfl
  intro s _
  have ht : A.transpose.submatrix Subtype.val (columnIndexEquiv s) =
      (columnMinor A s).transpose := rfl
  rw [columnMinor_mul_diagonal, Matrix.det_mul, Matrix.det_diagonal,
    ht, Matrix.det_transpose]
  ring

theorem det_weighted_gram_eq_sum_of_sq_minors
    (A : Matrix n m R) (w : m → R) (P : Finset m → Prop) [DecidablePred P]
    (hminor : ∀ s : ColumnSets n m,
      (columnMinor A s).det ^ 2 = if P s.val then 1 else 0) :
    Matrix.det (A * Matrix.diagonal w * A.transpose) =
      ∑ s ∈ (Finset.univ : Finset m).powersetCard (Fintype.card n),
        if P s then ∏ j ∈ s, w j else 0 := by
  rw [det_weighted_gram_eq_sum_sq_minors,
    ← Finset.sum_coe_sort (ColumnSets n m)
      (fun s : Finset m => if P s then ∏ j ∈ s, w j else 0)]
  apply Finset.sum_congr rfl
  intro s _
  rw [hminor s]
  by_cases hs : P s.val
  · simp only [ite_eq_left hs, mul_one]
    exact Finset.prod_coe_sort s.val w
  · simp only [ite_eq_right hs, mul_zero]

theorem det_weighted_gram_eq_sum_filter
    (A : Matrix n m R) (w : m → R) (P : Finset m → Prop) [DecidablePred P]
    (hminor : ∀ s : ColumnSets n m,
      (columnMinor A s).det ^ 2 = if P s.val then 1 else 0) :
    Matrix.det (A * Matrix.diagonal w * A.transpose) =
      ∑ s ∈ ((Finset.univ : Finset m).powersetCard (Fintype.card n)).filter P,
        ∏ j ∈ s, w j := by
  rw [det_weighted_gram_eq_sum_of_sq_minors A w P hminor, Finset.sum_filter]

theorem det_weighted_gram_map_eq_sum_filter {S : Type*} [CommRing S]
    (A : Matrix n m R) (f : R →+* S) (w : m → S)
    (P : Finset m → Prop) [DecidablePred P]
    (hminor : ∀ s : ColumnSets n m,
      (columnMinor A s).det ^ 2 = if P s.val then 1 else 0) :
    Matrix.det (A.map f * Matrix.diagonal w * (A.map f).transpose) =
      ∑ s ∈ ((Finset.univ : Finset m).powersetCard (Fintype.card n)).filter P,
        ∏ j ∈ s, w j := by
  apply det_weighted_gram_eq_sum_filter
  intro s
  rw [columnMinor_map_det, ← map_pow, hminor s]
  by_cases hs : P s.val <;> simp [hs]

end Problem336.CauchyBinet

end

end OAI
end
end

-- PART OAI.SpectralParts.P09
section


-- MODULE OAI.Fused.B0046x4
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.VNP.WeightedClosing
section
/-! # Closing the weighted contraction at a boundary point

This file proves the concluding finite identities of Sections 10 and 11 of the VNP companion.
Each monomial carries a matrix depending linearly on its coefficient. The live program and
substituted contractions are compared only after all assignments contributing to a monomial
have been added. All identities hold in positive characteristic as well as characteristic zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace VNP

open MvPolynomial Matrix

noncomputable section

variable {K E ι σ τ : Type*} [Field K] [Field E] [Algebra K E]

/-- Apply the matrix weight for each monomial and add. The weights are indexed by exponents
and are linear over the prime field in the application to the signed witness. -/
def pinMatrix (W : (σ →₀ ℕ) → E →ₗ[K] Matrix ι ι K) (P : MvPolynomial σ E) : Matrix ι ι K :=
  (Finsupp.lsum K W) P.coeff

@[simp] theorem pinMatrix_monomial (W : (σ →₀ ℕ) → E →ₗ[K] Matrix ι ι K) (μ : σ →₀ ℕ) (a : E) :
    pinMatrix W (monomial μ a) = W μ a := by
  apply Finsupp.lsum_single

@[simp] theorem pinMatrix_sum {η : Type*} (W : (σ →₀ ℕ) → E →ₗ[K] Matrix ι ι K)
    (s : Finset η) (P : η → MvPolynomial σ E) :
    pinMatrix W (∑ j ∈ s, P j) = ∑ j ∈ s, pinMatrix W (P j) := by
  have he : (∑ j ∈ s, P j).coeff = ∑ j ∈ s, (P j).coeff := by
    ext; simp
  simp only [pinMatrix, he, map_sum]

/-- One designated nonzero residue makes the two finite contraction identities incompatible. -/
theorem weighted_diagonal_impossible [Fintype ι] [DecidableEq ι] (Ω Z : ι → K)
    (H : ι) (hH : Ω H ≠ 0) (M : Matrix ι ι K)
    (hrow : ∀ i, ∑ j, M i j * Ω j = Z i * Ω i)
    (hprogram : ∀ j, Z j = (if j = H then 1 else 0) + ∑ i, M i j) : False := by
  have h : (∑ j, Z j * Ω j) = Ω H + ∑ j, Z j * Ω j := calc
    _ = ∑ j, ((if j = H then 1 else 0) + ∑ i, M i j) * Ω j :=
      Finset.sum_congr rfl fun j _ => congrArg (· * Ω j) (hprogram j)
    _ = Ω H + ∑ j, ∑ i, M i j * Ω j := by
      simp [add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul]
    _ = _ := by rw [Finset.sum_comm (f := fun j i => M i j * Ω j)]; simp_rw [hrow]
  apply hH
  exact add_right_cancel (show Ω H + (∑ j, Z j * Ω j) = 0 + _ by rw [zero_add]; exact h.symm)

/-- The finite contraction argument of the border stretch theorem. `F i` is the polynomial
of queried entries before any wire shortening. Its substitution by `Y` has an exact expansion
into weighted assignments, after all wires have been shortened. The live query is `F i(c)`.
This statement allows coefficients of the assignments to lie in an extension field. -/
theorem boundary_program_impossible [Fintype ι] [DecidableEq ι]
    (W : (σ →₀ ℕ) → E →ₗ[K] Matrix ι ι K) (Ω : ι → K) (H : ι) (hH : Ω H ≠ 0)
    (Y : τ → MvPolynomial σ E) (c : τ → K) (F : ι → MvPolynomial τ K)
    (L : ℕ) (degree : ∀ i, ((aeval Y) (F i)).totalDegree ≤ L)
    (hpins : ∀ G : MvPolynomial τ K, ((aeval Y) G).totalDegree ≤ L →
      pinMatrix W ((aeval Y) G) *ᵥ Ω = eval c G • Ω)
    (A : ι → Type*) [∀ i, Fintype (A i)] (μ : (i : ι) → A i → σ →₀ ℕ)
    (a : (i : ι) → A i → E)
    (hexp : ∀ i, (aeval Y) (F i) = ∑ e, monomial (μ i e) (a i e))
    (hprogram : ∀ j, eval c (F j) = (if j = H then 1 else 0) +
      ∑ i, ∑ e, W (μ i e) (a i e) i j) : False := by
  let M : Matrix ι ι K := fun i j => pinMatrix W ((aeval Y) (F i)) i j
  apply weighted_diagonal_impossible Ω (fun i => eval c (F i)) H hH M
  · intro i
    exact congrFun (hpins (F i) (degree i)) i
  · intro j
    rw [hprogram j]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [M, hexp, Matrix.sum_apply]

end
end VNP

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.WidthSphere
section
/-! # Surface measure in the flat diagonal law

The area measure on the unit sphere is scaled by the reciprocal of the mean
support of a unit segment, so that every segment has width equal to its length.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Metric AffineBernstein
open scoped ENNReal InnerProductSpace

section
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "S" => sphere (0 : E) 1
local notation "σ₀" => Measure.toSphere (volume : Measure E)

/-- The support integral of a unit segment against surface area. -/
def segmentMoment (e : S) := ∫ n : S, max 0 ⟪(n : E), (e : E)⟫_ℝ ∂σ₀

theorem segmentMoment_pos (e : S) : 0 < segmentMoment e := by
  have he : ‖(e : E)‖ = 1 := by simp
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := e)
  · exact continuous_const.max (continuous_subtype_val.inner continuous_const)
  · exact HasCompactSupport.of_compactSpace _
  · exact fun _ ↦ le_max_left _ _
  · simp [he]

theorem segmentMoment_eq (u v : S) : segmentMoment u = segmentMoment v := by
  let g := Submodule.reflection (ℝ ∙ ((u : E) - v))ᗮ
  have huv : g u = v := Submodule.reflection_sub (by simp)
  have h := (linearIsometrySphere_measurePreserving g).integral_comp
    (linearIsometrySphereHomeomorph g).measurableEmbedding (fun n : S ↦ max 0 ⟪(n : E), (v : E)⟫_ℝ)
  unfold segmentMoment
  convert h using 1
  apply integral_congr_ae
  filter_upwards with n
  simp [← huv, g.inner_map_map]

/-- The rotation-invariant surface measure in the sphere formula for mean width. -/
def widthSphereMeasure (e : S) : Measure S := ENNReal.ofReal (segmentMoment e)⁻¹ • σ₀

theorem widthSphereMeasure_eq (e v : S) : widthSphereMeasure e = widthSphereMeasure v := by
  simp only [widthSphereMeasure, segmentMoment_eq e v]

instance (e : S) : IsFiniteMeasure (widthSphereMeasure e) :=
  Measure.smul_finite σ₀ ENNReal.ofReal_ne_top

instance (e : S) : Measure.IsOpenPosMeasure (widthSphereMeasure e) :=
  Measure.isOpenPosMeasure_smul σ₀ (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (segmentMoment_pos e)))

theorem widthSphereMeasure_rotation (e : S) (g : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (linearIsometrySphereHomeomorph g) (widthSphereMeasure e) (widthSphereMeasure e) :=
  (linearIsometrySphere_measurePreserving g).smul_measure _

theorem widthSphereMeasure_segment (e v : S) :
    ∫ n : S, max 0 ⟪(n : E), (v : E)⟫_ℝ ∂widthSphereMeasure e = 1 := by
  rw [widthSphereMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (segmentMoment_pos e).le)]
  change (segmentMoment e)⁻¹ * segmentMoment v = 1
  rw [segmentMoment_eq v e, inv_mul_cancel₀ (segmentMoment_pos e).ne']

theorem widthSphereMeasure_segment_from_zero (e : S) (v : E) :
    ∫ n : S, max 0 ⟪(n : E), v⟫_ℝ ∂widthSphereMeasure e = ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  let w : S := ⟨NormedSpace.normalize v, by simp [NormedSpace.norm_normalize hv]⟩
  have hw : ‖v‖ • (w : E) = v := NormedSpace.norm_smul_normalize v
  calc
    _ = ∫ n : S, ‖v‖ * max 0 ⟪(n : E), (w : E)⟫_ℝ ∂widthSphereMeasure e := by
      apply integral_congr_ae
      filter_upwards with n
      conv_lhs => rw [← hw, real_inner_smul_right]
      rw [mul_max_of_nonneg _ _ (norm_nonneg v), mul_zero]
    _ = _ := by rw [integral_const_mul, widthSphereMeasure_segment, mul_one]

theorem widthSphereMeasure_inner (e : S) (v : E) :
    ∫ n : S, ⟪(n : E), v⟫_ℝ ∂widthSphereMeasure e = 0 := by
  let g : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have h := (widthSphereMeasure_rotation e g).integral_comp
    (linearIsometrySphereHomeomorph g).measurableEmbedding (fun n : S ↦ ⟪(n : E), v⟫_ℝ)
  simp [g, integral_neg] at h
  linarith

theorem widthSphereMeasure_segment_length (e : S) (x y : E) :
    ∫ n : S, max ⟪(n : E), x⟫_ℝ ⟪(n : E), y⟫_ℝ ∂widthSphereMeasure e = dist x y := by
  have hsub : Continuous (fun n : S ↦ max 0 ⟪(n : E), (y - x)⟫_ℝ) :=
    continuous_const.max (continuous_subtype_val.inner continuous_const)
  have hx : Continuous (fun n : S ↦ ⟪(n : E), x⟫_ℝ) := continuous_subtype_val.inner continuous_const
  calc
    _ = ∫ n : S, ⟪(n : E), x⟫_ℝ + max 0 ⟪(n : E), (y - x)⟫_ℝ ∂widthSphereMeasure e := by
      apply integral_congr_ae
      filter_upwards with n
      rw [inner_sub_right, add_max, add_zero, add_sub_cancel]
    _ = _ := by
      rw [integral_add (hx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hsub.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        widthSphereMeasure_inner, widthSphereMeasure_segment_from_zero, zero_add, dist_eq_norm, norm_sub_rev]

end
end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0063
section
-- SOURCE OAI.Geometry.HyperbolicGroups.FinitePolyhedronDeck
section
namespace OAI

/-! The literal voltage cover has a free transitive deck action. This supplies
an actual quotient covering to Mathlib's monodromy theorems. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

def coordinate (e : v.TotalSpace) : G := e.snd

lemma totalSpace_ext {e f : v.TotalSpace} (h₁ : e.proj = f.proj)
    (h₂ : v.coordinate e = v.coordinate f) : e = f := by
  cases e with | mk a g =>
  cases f with | mk b h =>
  dsimp at h₁
  subst b
  congr

instance deckAction : MulAction G v.TotalSpace where
  smul g e := ⟨e.proj,g * v.coordinate e⟩
  one_smul e := v.totalSpace_ext rfl (one_mul (v.coordinate e))
  mul_smul g h e := v.totalSpace_ext rfl (mul_assoc g h (v.coordinate e))

@[simp] lemma deck_proj (g : G) (e : v.TotalSpace) : v.proj (g • e) = v.proj e := rfl
@[simp] lemma deck_coordinate (g : G) (e : v.TotalSpace) :
    v.coordinate (g • e) = g * v.coordinate e := rfl

lemma chart_deck (i : V) (g : G) (e : v.TotalSpace) :
    v.core.localTriv i (g • e) = ((v.core.localTriv i e).1,g * (v.core.localTriv i e).2) := by
  change (e.proj,(g * v.coordinate e) * v.value _ i) =
    (e.proj,g * (v.coordinate e * v.value _ i))
  rw [mul_assoc]
  rfl

instance deckContinuous : ContinuousConstSMul G v.TotalSpace where
  continuous_const_smul g := by
    apply continuous_iff_continuousAt.mpr
    intro e
    let i := v.core.indexAt e.proj
    let t := v.core.localTriv i
    have he : e.proj ∈ t.baseSet := v.core.mem_baseSet_at e.proj
    apply t.continuousAt_of_comp_left
    · exact v.core.continuous_proj.continuousAt
    · exact he
    · have ht : ContinuousAt t e := t.continuousAt (t.mem_source.mpr he)
      have hg : Continuous (fun a : G => g * a) := continuous_of_discreteTopology
      have hc := ht.fst.prodMk (hg.continuousAt.comp ht.snd)
      convert hc using 1
      funext z
      exact v.chart_deck i g z

lemma same_fiber_iff_orbit (e f : v.TotalSpace) :
    v.proj e = v.proj f ↔ e ∈ MulAction.orbit G f := by
  constructor
  · intro he
    refine ⟨v.coordinate e * (v.coordinate f)⁻¹,?_⟩
    apply v.totalSpace_ext
    · exact he.symm
    · rw [deck_coordinate,mul_assoc,inv_mul_cancel,mul_one]
  · rintro ⟨g,rfl⟩
    rfl

lemma disjoint_deck_neighborhood (e : v.TotalSpace) :
    ∃ U ∈ 𝓝 e, ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g = 1 := by
  let t := v.core.localTriv (v.core.indexAt e.proj)
  have he : e ∈ t.source := t.mem_source.mpr (v.core.mem_baseSet_at e.proj)
  let U : Set v.TotalSpace := t.source ∩ (fun z => (t z).2) ⁻¹' {(t e).2}
  have hopen : IsOpen U := t.continuousOn.snd.isOpen_inter_preimage t.open_source (isOpen_discrete _)
  refine ⟨U,hopen.mem_nhds ⟨he,rfl⟩,?_⟩
  intro g hg
  obtain ⟨z,⟨y,hy,rfl⟩,hz⟩ := hg
  have hy' : (t y).2 = (t e).2 := hy.2
  have hz' : (t (g • y)).2 = (t e).2 := hz.2
  rw [chart_deck] at hz'
  change g * (t y).2 = (t e).2 at hz'
  rw [hy'] at hz'
  exact mul_right_cancel (hz'.trans (one_mul _).symm)

lemma isQuotientCoveringMap : IsQuotientCoveringMap v.proj G where
  toIsQuotientMap := v.isCoveringMap.isQuotientMap v.proj_surjective
  continuous_const_smul g := continuous_const_smul g
  apply_eq_iff_mem_orbit := v.same_fiber_iff_orbit _ _
  disjoint := v.disjoint_deck_neighborhood

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FinitePolyhedronPaths
section
namespace OAI

/-! Canonical straight paths and the actual contractible open vertex stars.
There are no combinatorial-to-topological equivalences assumed here. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

lemma wideStar_vertex (v : V) : wideStar K (vertex K v) = {y | 0 < y v} := by
  ext y
  simp only [wideStar,vertex,mem_ofPred_eq,Pi.single_apply]
  constructor
  · intro h; simpa using h v (by simp)
  · intro h i hi
    by_cases hv : i = v
    · subst i; exact h
    · simp [hv] at hi

lemma openStar_ambient_starConvex (v : V) :
    StarConvex ℝ (vertex K v).val (carrierSet K ∩ {y | 0 < y v}) := by
  simpa only [wideStar_vertex] using wideStar_starConvex K (vertex K v)

omit [DecidableEq V] in
lemma vertex_mem_openStar (v : V) : vertex K v ∈ openStar K v := by
  simp [openStar,vertex]

def openStarHomeomorph (v : V) :
    openStar K v ≃ₜ ((carrierSet K ∩ {y : V → ℝ | 0 < y v}) : Set (V → ℝ)) where
  toFun x := ⟨x.val.val,x.val.property,x.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

instance openStar_contractible (v : V) : ContractibleSpace (openStar K v) := by
  have : ContractibleSpace ((carrierSet K ∩ {y : V → ℝ | 0 < y v}) : Set (V → ℝ)) :=
    (openStar_ambient_starConvex K v).contractibleSpace
      ⟨(vertex K v).val,(vertex K v).property,vertex_mem_openStar K v⟩
  exact (openStarHomeomorph K v).contractibleSpace

/-- The affine path when its entire segment lies in the actual carrier. -/
def straight (x y : Carrier K) (h : segment ℝ x.val y.val ⊆ carrierSet K) : Path x y where
  toFun t := ⟨Path.segment x.val y.val t,h (Path.range_segment x.val y.val ▸ mem_range_self t)⟩
  continuous_toFun := (Path.segment x.val y.val).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment x.val y.val).source
  target' := Subtype.ext (Path.segment x.val y.val).target

omit [DecidableEq V] in
@[simp] lemma straight_val (x y : Carrier K) (h) (t) :
    (straight K x y h t).val = AffineMap.lineMap x.val y.val (t : ℝ) := rfl

omit [DecidableEq V] in
lemma straight_in_face {s : Finset V} (hs : s ∈ K.faces) (x y : Carrier K)
    (hx : x.val ∈ simplex s) (hy : y.val ∈ simplex s) :
    segment ℝ x.val y.val ⊆ carrierSet K :=
  ((simplex_convex s).segment_subset hx hy).trans (simplex_subset_carrier K hs)

def facePath {s : Finset V} (hs : s ∈ K.faces) (x y : Carrier K)
    (hx : x.val ∈ simplex s) (hy : y.val ∈ simplex s) : Path x y :=
  straight K x y (straight_in_face K hs x y hx hy)

def edgePath {a b : V} (h : {a,b} ∈ K.faces) : Path (vertex K a) (vertex K b) :=
  facePath K h _ _ (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp))

/-- The radial path from a star-center to a point in its open star. -/
def starPath (v : V) (x : Carrier K) (hx : x ∈ openStar K v) : Path (vertex K v) x :=
  straight K _ _ (((openStar_ambient_starConvex K v).segment_subset ⟨x.property,hx⟩).trans inter_subset_left)

lemma starPath_mem (v : V) (x : Carrier K) (hx : x ∈ openStar K v) (t) :
    starPath K v x hx t ∈ openStar K v :=
  ((openStar_ambient_starConvex K v).segment_subset ⟨x.property,hx⟩
    (Path.range_segment (vertex K v).val x.val ▸ mem_range_self t)).2

lemma homotopic_in_star (v : V) {x y : Carrier K} (p q : Path x y)
    (hp : ∀ t, p t ∈ openStar K v) (hq : ∀ t, q t ∈ openStar K v) : p.Homotopic q :=
  PathInSet.homotopic (openStar K v) p q hp hq

end HyperbolicObstruction.FinitePolyhedron
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FinitePolyhedronEdgePaths
section
namespace OAI

/-! Edge paths generate the actual path homotopy groupoid of a finite
barycentric realization. The proof uses the literal open stars, not an
unproved simplicial-approximation principle. -/
noncomputable section

open Set
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

abbrev inFace (s : Finset V) : Set (Carrier K) := {x | x.val ∈ simplex s}

def inFaceHomeomorph {s : Finset V} (hs : s ∈ K.faces) : inFace K s ≃ₜ simplex s where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,simplex_subset_carrier K hs x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

omit [DecidableEq V] in
lemma inFace_contractible {s : Finset V} (hs : s ∈ K.faces) : ContractibleSpace (inFace K s) := by
  obtain ⟨i,hi⟩ := (K.isRelLowerSet_faces hs).1
  have : Nonempty (simplex s) := ⟨⟨(vertex K i).val,vertex_mem_simplex K hi⟩⟩
  have : ContractibleSpace (simplex s) := (simplex_convex s).contractibleSpace ⟨(vertex K i).val,vertex_mem_simplex K hi⟩
  exact (inFaceHomeomorph K hs).contractibleSpace

omit [DecidableEq V] in
lemma homotopic_in_face {s : Finset V} (hs : s ∈ K.faces) {x y : Carrier K}
    (p q : Path x y) (hp : ∀ t, p t ∈ inFace K s) (hq : ∀ t, q t ∈ inFace K s) : p.Homotopic q := by
  have := inFace_contractible K hs
  exact PathInSet.homotopic (inFace K s) p q hp hq

omit [DecidableEq V] in
lemma straight_mem_face {s : Finset V} {x y : Carrier K} (h)
    (hx : x ∈ inFace K s) (hy : y ∈ inFace K s) (t) : straight K x y h t ∈ inFace K s :=
  (simplex_convex s).segment_subset hx hy
    (Path.range_segment x.val y.val ▸ mem_range_self t)

lemma positive_mem_face {s : Finset V} (x : Carrier K)
    (hx : x ∈ inFace K s) {a : V} (ha : x ∈ openStar K a) : a ∈ s := by
  by_contra hn
  have hp : 0 < x.val a := ha
  rw [hx.2.2 a hn] at hp
  exact lt_irrefl _ hp

lemma commonStar_edge (x : Carrier K) {a b : V}
    (ha : x ∈ openStar K a) (hb : x ∈ openStar K b) : {a,b} ∈ K.faces := by
  apply face_of_positive K x (by simp)
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl <;> assumption

lemma radial_bridge (x : Carrier K) {a b : V}
    (ha : x ∈ openStar K a) (hb : x ∈ openStar K b) :
    ((starPath K a x ha).trans (starPath K b x hb).symm).Homotopic
      (edgePath K (commonStar_edge K x ha hb)) := by
  obtain ⟨s,hs,hxs⟩ := x.property.2.2
  have hx : x ∈ inFace K s := ⟨x.property.1,x.property.2.1,hxs⟩
  have hsa := vertex_mem_simplex K (positive_mem_face K x hx ha)
  have hsb := vertex_mem_simplex K (positive_mem_face K x hx hb)
  apply homotopic_in_face K hs
  · intro t
    have ht := mem_range_self (f := (starPath K a x ha).trans (starPath K b x hb).symm) t
    rw [Path.trans_range] at ht
    rcases ht with ⟨u,heq⟩|⟨u,heq⟩
    · rw [←heq]; exact straight_mem_face K _ hsa hx u
    · rw [←heq]
      change starPath K b x hb (unitInterval.symm u) ∈ inFace K s
      exact straight_mem_face K _ hsb hx _
  · intro t
    unfold edgePath facePath
    exact straight_mem_face K _ hsa hsb t

/-- A genuine finite vertex edge path. -/
inductive EdgeChain : V → V → Type _
  | nil (a) : EdgeChain a a
  | cons {a b c} (edge : {a,b} ∈ K.faces) (tail : EdgeChain b c) : EdgeChain a c

end HyperbolicObstruction.FinitePolyhedron
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.EdgeCoordinates
section
namespace OAI

/-! Literal equality tests for barycentric edges. These prevent arbitrary
choices of edge homotopies from being silently identified at intersections. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

lemma vertex_injective : Function.Injective (vertex K) := by
  intro a b hab
  by_contra hn
  have hh := congrArg (fun x : Carrier K => x.val a) hab
  simp [vertex,hn] at hh

lemma edgePath_coordinate {a b : V} (h : {a,b} ∈ K.faces) (s : I) (j : V) :
    (edgePath K h s).val j = (if j = a then 1-(s:ℝ) else 0) + (if j = b then (s:ℝ) else 0) := by
  change (AffineMap.lineMap (vertex K a).val (vertex K b).val (s:ℝ)) j = _
  simp [AffineMap.lineMap_apply_module,vertex,Pi.single_apply]

lemma edgePath_eq_vertex_cases {a b c : V} (h : {a,b} ∈ K.faces) (hab : a ≠ b)
    (s : I) (he : edgePath K h s = vertex K c) :
    (s = 0 ∧ a = c) ∨ (s = 1 ∧ b = c) := by
  have hc : c = a ∨ c = b := by
    by_contra hn
    push Not at hn
    have hh := congrArg (fun x : Carrier K => x.val c) he
    change (edgePath K h s).val c = (vertex K c).val c at hh
    rw [edgePath_coordinate] at hh
    simp [vertex,hn.1,hn.2] at hh
  rcases hc with hc|hc
  all_goals subst c
  · left
    refine ⟨Subtype.ext ?_,rfl⟩
    have hh := congrArg (fun x : Carrier K => x.val b) he
    change (edgePath K h s).val b = (vertex K _).val b at hh
    rw [edgePath_coordinate] at hh
    simpa [vertex,Pi.single_apply,hab,Ne.symm hab] using hh
  · right
    refine ⟨Subtype.ext ?_,rfl⟩
    have hh := congrArg (fun x : Carrier K => x.val b) he
    change (edgePath K h s).val b = (vertex K _).val b at hh
    rw [edgePath_coordinate] at hh
    simpa [vertex,Pi.single_apply,hab,Ne.symm hab] using hh

lemma edgePath_eq_edge_interior {a b c d : V} (h : {a,b} ∈ K.faces) (h' : {c,d} ∈ K.faces)
    (hab : a ≠ b) (hcd : c ≠ d) (s t : I) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (he : edgePath K h s = edgePath K h' t) :
    (a = c ∧ b = d ∧ s = t) ∨ (a = d ∧ b = c ∧ s = unitInterval.symm t) := by
  have hspos : 0 < (s:ℝ) := lt_of_le_of_ne s.property.1 (fun hz => hs0 (Subtype.ext hz.symm))
  have hslt : (s:ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun hz => hs1 (Subtype.ext hz))
  have ha : a = c ∨ a = d := by
    by_contra hn
    push Not at hn
    have hh := congrArg (fun x : Carrier K => x.val a) he
    simp [edgePath_coordinate,hn.1,hn.2,hab] at hh
    linarith
  have hb : b = c ∨ b = d := by
    by_contra hn
    push Not at hn
    have hh := congrArg (fun x : Carrier K => x.val b) he
    simp [edgePath_coordinate,hn.1,hn.2,Ne.symm hab] at hh
    exact hs0 hh
  rcases ha with rfl|rfl <;> rcases hb with hb|hb
  · exact (hab hb.symm).elim
  · subst d
    left
    refine ⟨rfl,rfl,Subtype.ext ?_⟩
    have hh := congrArg (fun x : Carrier K => x.val b) he
    simpa [edgePath_coordinate,Ne.symm hab] using hh
  · subst c
    right
    refine ⟨rfl,rfl,Subtype.ext ?_⟩
    have hh := congrArg (fun x : Carrier K => x.val b) he
    simpa [edgePath_coordinate,Ne.symm hab] using hh
  · exact (hab hb.symm).elim

end HyperbolicObstruction.FinitePolyhedron
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.EdgeChain
section
namespace OAI

noncomputable section

open Set
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

namespace EdgeChain
variable {K}
def append {a b c : V} : EdgeChain K a b → EdgeChain K b c → EdgeChain K a c
  | .nil _, q => q
  | .cons h p, q => .cons h (append p q)

def path {a b : V} : EdgeChain K a b → Path (vertex K a) (vertex K b)
  | .nil _ => .refl _
  | .cons h p => (edgePath K h).trans p.path

abbrev pathClass {a b : V} (p : EdgeChain K a b) :
    Path.Homotopic.Quotient (vertex K a) (vertex K b) := .mk p.path

@[simp] lemma pathClass_nil (a : V) : pathClass (.nil a : EdgeChain K a a) = .refl _ := rfl
@[simp] lemma pathClass_cons {a b c : V} (h : {a,b} ∈ K.faces) (p : EdgeChain K b c) :
    pathClass (.cons h p) = (Path.Homotopic.Quotient.mk (edgePath K h)).trans p.pathClass := rfl

@[simp] lemma pathClass_append {a b c : V} (p : EdgeChain K a b) (q : EdgeChain K b c) :
    (p.append q).pathClass = p.pathClass.trans q.pathClass := by
  induction p with
  | nil _ => simp [append]
  | cons h p ih => simp only [append,pathClass_cons,ih,Path.Homotopic.Quotient.trans_assoc]
end EdgeChain

/-- Normal form with one radial segment at each endpoint. -/
def EdgeTame {x y : Carrier K} (p : Path.Homotopic.Quotient x y) : Prop :=
  ∃ (a b : V) (ha : x ∈ openStar K a) (hb : y ∈ openStar K b) (c : EdgeChain K a b),
    p = (Path.Homotopic.Quotient.mk (starPath K a x ha)).symm.trans
      (c.pathClass.trans (Path.Homotopic.Quotient.mk (starPath K b y hb)))

lemma edgeTame_of_star {x y : Carrier K} (v : V) (p : Path x y)
    (hp : ∀ t, p t ∈ openStar K v) : EdgeTame K (.mk p) := by
  have hx : x ∈ openStar K v := p.source ▸ hp 0
  have hy : y ∈ openStar K v := p.target ▸ hp 1
  refine ⟨v,v,hx,hy,.nil v,?_⟩
  simp only [EdgeChain.pathClass_nil,Path.Homotopic.Quotient.refl_trans,
    ←Path.Homotopic.Quotient.mk_symm,←Path.Homotopic.Quotient.mk_trans]
  apply Path.Homotopic.Quotient.eq.mpr
  apply homotopic_in_star K v p _ hp
  intro t
  have ht := mem_range_self (f := (starPath K v x hx).symm.trans (starPath K v y hy)) t
  rw [Path.trans_range] at ht
  rcases ht with ⟨u,heq⟩|⟨u,heq⟩
  · rw [←heq]; exact starPath_mem K v x hx (unitInterval.symm u)
  · rw [←heq]; exact starPath_mem K v y hy u

lemma edgeTame_refl (x : Carrier K) : EdgeTame K (.refl x) := by
  obtain ⟨v,hv⟩ := exists_positive K x
  exact edgeTame_of_star K v (.refl x) (fun _ => hv)

lemma edgeTame_trans {x y z : Carrier K} {p : Path.Homotopic.Quotient x y}
    {q : Path.Homotopic.Quotient y z} (hp : EdgeTame K p) (hq : EdgeTame K q) :
    EdgeTame K (p.trans q) := by
  obtain ⟨a,b,ha,hb,c,rfl⟩ := hp
  obtain ⟨d,e,hd,he,f,rfl⟩ := hq
  refine ⟨a,e,ha,he,c.append (.cons (commonStar_edge K y hb hd) f),?_⟩
  have hbridge := Path.Homotopic.Quotient.eq.mpr (radial_bridge K y hb hd)
  change (Path.Homotopic.Quotient.mk (starPath K b y hb)).trans
    (Path.Homotopic.Quotient.mk (starPath K d y hd)).symm = _ at hbridge
  simp only [EdgeChain.pathClass_append,EdgeChain.pathClass_cons,
    Path.Homotopic.Quotient.trans_assoc]
  rw [←hbridge]
  simp only [Path.Homotopic.Quotient.trans_assoc]

theorem all_paths_edgeTame {x y : Carrier K} (p : Path x y) : EdgeTame K (.mk p) :=
  PathLocalToGlobal.of_open_cover (fun _ _ => EdgeTame K) (openStar K)
    (openStar_isOpen K) (exists_positive K) (edgeTame_refl K)
    (fun hp hq => edgeTame_trans K hp hq)
    (fun index {_ _} path hypothesis => edgeTame_of_star K index path hypothesis) p

lemma vertex_in_openStar {a b : V} (h : vertex K a ∈ openStar K b) : a = b := by
  by_contra hn
  have he : b ≠ a := Ne.symm hn
  change 0 < (vertex K a).val b at h
  simp [vertex,he] at h

@[simp] lemma starPath_self (a : V) (h : vertex K a ∈ openStar K a) :
    starPath K a (vertex K a) h = Path.refl (vertex K a) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  exact AffineMap.lineMap_same_apply _ _

/-- Every actual continuous path between vertices has a finite edge-chain
representative, with the same endpoints and in its actual homotopy class. -/
theorem edgePath_representative {a b : V} (p : Path (vertex K a) (vertex K b)) :
    ∃ c : EdgeChain K a b, p.Homotopic c.path := by
  obtain ⟨x,y,hx,hy,c,hc⟩ := all_paths_edgeTame K p
  have ha := vertex_in_openStar K hx
  have hb := vertex_in_openStar K hy
  subst x; subst y
  refine ⟨c,Path.Homotopic.Quotient.eq.mp ?_⟩
  have hr : (Path.Homotopic.Quotient.refl (vertex K a)).symm = .refl _ := rfl
  simpa only [starPath_self, Path.Homotopic.Quotient.mk_refl, hr,
    Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_refl] using hc

end HyperbolicObstruction.FinitePolyhedron
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FinitePolyhedronMonodromy
section
namespace OAI

/-! Actual path-homotopy invariance of edge voltages, obtained from the
constructed covering and its literal charts. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

def inChart (a : V) (x : Carrier K) (g : G) : v.TotalSpace :=
  (v.core.localTriv a).toOpenPartialHomeomorph.symm (x,g)

@[simp] lemma inChart_proj (a : V) (x : Carrier K) (g : G) :
    v.proj (v.inChart a x g) = x := rfl

@[simp] lemma inChart_coordinate (a : V) (x : Carrier K) (g : G) :
    v.coordinate (v.inChart a x g) = g * v.value a (v.core.indexAt x) := rfl

def chartFiber (a : V) (x : Carrier K) (g : G) : v.proj ⁻¹' {x} :=
  ⟨v.inChart a x g,rfl⟩

def vertexFiber (a : V) (g : G) : v.proj ⁻¹' {vertex K a} :=
  ⟨⟨vertex K a,g⟩,rfl⟩

lemma indexAt_vertex (a : V) : v.core.indexAt (vertex K a) = a :=
  (vertex_in_openStar K (v.core.mem_baseSet_at (vertex K a))).symm

@[simp] lemma chartFiber_vertex (a : V) (g : G) :
    v.chartFiber a (vertex K a) g = v.vertexFiber a g := by
  apply Subtype.ext
  apply v.totalSpace_ext
  · rfl
  · change g * v.value a (v.core.indexAt (vertex K a)) = g
    rw [indexAt_vertex,v.self,mul_one]

lemma chartFiber_change (x : Carrier K) {a b : V}
    (ha : x ∈ openStar K a) (hb : x ∈ openStar K b) (g : G) :
    v.chartFiber b x (g * v.value a b) = v.chartFiber a x g := by
  apply Subtype.ext
  apply v.totalSpace_ext
  · rfl
  change (g * v.value a b) * v.value b (v.core.indexAt x) = g * v.value a (v.core.indexAt x)
  rw [mul_assoc,v.triangle a b _ (triangle_of_positive K x ha hb (v.core.mem_baseSet_at x))]

def liftInChart {x y : Carrier K} (a : V) (p : Path x y)
    (hp : ∀ t, p t ∈ openStar K a) (g : G) :
    Path (v.inChart a x g) (v.inChart a y g) where
  toFun t := v.inChart a (p t) g
  continuous_toFun := (v.core.localTriv a).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
    (p.continuous.prodMk continuous_const) (fun t => (v.core.localTriv a).mem_target.mpr (hp t))
  source' := by rw [p.source]
  target' := by rw [p.target]

lemma monodromy_inChart {x y : Carrier K} (a : V) (p : Path x y)
    (hp : ∀ t, p t ∈ openStar K a) (g : G) :
    v.isCoveringMap.monodromy (.mk p) (v.chartFiber a x g) = v.chartFiber a y g := by
  apply v.isCoveringMap.monodromy_eq_of_map_eq (.mk (v.liftInChart a p hp g))
  rfl

lemma monodromy_starPath (a : V) (x : Carrier K) (hx : x ∈ openStar K a) (g : G) :
    v.isCoveringMap.monodromy (.mk (starPath K a x hx)) (v.vertexFiber a g) =
      v.chartFiber a x g := by
  simpa only [chartFiber_vertex] using v.monodromy_inChart a (starPath K a x hx)
    (starPath_mem K a x hx) g

lemma monodromy_symm {x y : Carrier K} (p : Path.Homotopic.Quotient x y)
    (e : v.proj ⁻¹' {x}) :
    v.isCoveringMap.monodromy p.symm (v.isCoveringMap.monodromy p e) = e := by
  rw [←v.isCoveringMap.monodromy_trans_apply,Path.Homotopic.Quotient.trans_symm,
    v.isCoveringMap.monodromy_refl]
  rfl

/-- The midpoint lies in both endpoint stars, even for a collapsed edge. -/
def edgeMid {a b : V} (h : {a,b} ∈ K.faces) : Carrier K :=
  edgePath K h ⟨1/2,by norm_num,by norm_num⟩

lemma edgeMid_left {a b : V} (h : {a,b} ∈ K.faces) :
    edgeMid h ∈ openStar K a := by
  change 0 < (AffineMap.lineMap (vertex K a).val (vertex K b).val (1/2 : ℝ)) a
  rw [AffineMap.lineMap_apply_module]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have ha : (vertex K a).val a = 1 := by simp [vertex]
  rw [ha]
  have hb := (vertex K b).property.1 a
  linarith

lemma edgeMid_right {a b : V} (h : {a,b} ∈ K.faces) :
    edgeMid h ∈ openStar K b := by
  change 0 < (AffineMap.lineMap (vertex K a).val (vertex K b).val (1/2 : ℝ)) b
  rw [AffineMap.lineMap_apply_module]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hb : (vertex K b).val b = 1 := by simp [vertex]
  rw [hb]
  have ha := (vertex K a).property.1 b
  linarith

lemma monodromy_edge {a b : V} (h : {a,b} ∈ K.faces) (g : G) :
    v.isCoveringMap.monodromy (.mk (edgePath K h)) (v.vertexFiber a g) =
      v.vertexFiber b (g * v.value a b) := by
  let x : Carrier K := edgeMid h
  have ha : x ∈ openStar K a := edgeMid_left h
  have hb : x ∈ openStar K b := edgeMid_right h
  have hh := Path.Homotopic.Quotient.eq.mpr (radial_bridge K x ha hb)
  rw [←hh,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    v.isCoveringMap.monodromy_trans_apply,v.monodromy_starPath]
  rw [←v.chartFiber_change x ha hb g]
  rw [←v.monodromy_starPath b x hb (g * v.value a b),v.monodromy_symm]

namespace EdgeChain
variable {v} {a b : V}
def eval (v : Voltage K G) {a b : V} (p : FinitePolyhedron.EdgeChain K a b) : G := by
  induction p with
  | nil _ => exact 1
  | @cons a b c h q ih => exact v.value a b * ih

omit [Fintype V] [TopologicalSpace G] [DiscreteTopology G] in
@[simp] lemma eval_nil (a : V) : eval v (.nil a) = 1 := rfl
omit [Fintype V] [TopologicalSpace G] [DiscreteTopology G] in
@[simp] lemma eval_cons {a b c : V} (h : {a,b} ∈ K.faces) (q : FinitePolyhedron.EdgeChain K b c) :
    eval v (.cons h q) = v.value a b * eval v q := rfl

lemma monodromy (q : FinitePolyhedron.EdgeChain K a b) (g : G) :
    v.isCoveringMap.monodromy q.pathClass (v.vertexFiber a g) =
      v.vertexFiber b (g * eval v q) := by
  induction q generalizing g with
  | nil a => simp [FinitePolyhedron.EdgeChain.pathClass_nil,v.isCoveringMap.monodromy_refl]
  | cons h q ih =>
    rw [FinitePolyhedron.EdgeChain.pathClass_cons,v.isCoveringMap.monodromy_trans_apply,
      v.monodromy_edge,ih,eval_cons,mul_assoc]
end EdgeChain

/-- Every literal triangular cocycle is invariant under actual continuous
relative-endpoint path homotopies, not just formal triangle moves. -/
theorem eval_eq_of_homotopic {a b : V} (p q : FinitePolyhedron.EdgeChain K a b)
    (h : p.path.Homotopic q.path) : EdgeChain.eval v p = EdgeChain.eval v q := by
  have hh := congrArg (fun z => v.isCoveringMap.monodromy z (v.vertexFiber a 1))
    (Path.Homotopic.Quotient.eq.mpr h)
  rw [EdgeChain.monodromy,EdgeChain.monodromy] at hh
  have he := congrArg (fun z : v.proj ⁻¹' {vertex K b} => v.coordinate z.val) hh
  simpa only [vertexFiber,coordinate,one_mul] using he

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FinitePolyhedronPathAlgebra
section
namespace OAI

/-! The triangle relations and rooted path groupoid calculations in the
actual realization. -/
noncomputable section

open Set
attribute [local instance] Classical.propDecidable
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

omit [Fintype V] in
lemma edge_of_subset {s : Finset V} (hs : s ∈ K.faces) {a b : V}
    (ha : a ∈ s) (hb : b ∈ s) : {a,b} ∈ K.faces := by
  apply (K.isRelLowerSet_faces hs).2 _ (by simp)
  simpa using (Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩)

omit [Fintype V] in
lemma edge_self (a : V) : {a,a} ∈ K.faces := by simpa using K.singleton_mem a

@[simp] lemma edgePath_self (a : V) (h : {a,a} ∈ K.faces) :
    edgePath K h = Path.refl (vertex K a) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  exact AffineMap.lineMap_same_apply _ _

lemma edgePath_triangle {a b c : V} (hs : {a,b,c} ∈ K.faces)
    (hab : {a,b} ∈ K.faces) (hbc : {b,c} ∈ K.faces) (hac : {a,c} ∈ K.faces) :
    ((edgePath K hab).trans (edgePath K hbc)).Homotopic (edgePath K hac) := by
  apply homotopic_in_face K hs
  · intro t
    have ht := mem_range_self (f := (edgePath K hab).trans (edgePath K hbc)) t
    rw [Path.trans_range] at ht
    rcases ht with ⟨u,hu⟩|⟨u,hu⟩ <;> rw [←hu]
    · unfold edgePath facePath
      exact straight_mem_face K _ (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp)) u
    · unfold edgePath facePath
      exact straight_mem_face K _ (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp)) u
  · intro t
    unfold edgePath facePath
    exact straight_mem_face K _ (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp)) t

namespace RootedPaths
variable {K} (o : V) (R : ∀ a : V, Path.Homotopic.Quotient (vertex K o) (vertex K a))

abbrev PiOne := (FundamentalGroup (Carrier K) (vertex K o))ᵐᵒᵖ

def based {a b : V} (p : Path.Homotopic.Quotient (vertex K a) (vertex K b)) : PiOne (K := K) o :=
  MulOpposite.op (FundamentalGroup.fromPath ((R a).trans (p.trans (R b).symm)))

omit [DecidableEq V] in
lemma based_refl (a : V) : based o R (.refl (vertex K a)) = 1 := by
  apply MulOpposite.unop_injective
  apply CategoryTheory.End.ext
  change (R a).trans ((Path.Homotopic.Quotient.refl _).trans (R a).symm) = .refl _
  simp

omit [DecidableEq V] in
lemma based_trans {a b c : V} (p : Path.Homotopic.Quotient (vertex K a) (vertex K b))
    (q : Path.Homotopic.Quotient (vertex K b) (vertex K c)) :
    based o R (p.trans q) = based o R p * based o R q := by
  apply MulOpposite.unop_injective
  apply CategoryTheory.End.ext
  change (R a).trans ((p.trans q).trans (R c).symm) =
    ((R a).trans (p.trans (R b).symm)).trans ((R b).trans (q.trans (R c).symm))
  simp only [Path.Homotopic.Quotient.trans_assoc]
  have hc : (R b).symm.trans ((R b).trans (q.trans (R c).symm)) = q.trans (R c).symm := by
    rw [←Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  rw [hc]

omit [DecidableEq V] in
lemma based_route (hR : R o = .refl _) (a : V) : based o R (R a) = 1 := by
  apply MulOpposite.unop_injective
  apply CategoryTheory.End.ext
  change (R o).trans ((R a).trans (R a).symm) = .refl _
  rw [hR,Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans]

omit [DecidableEq V] in
lemma based_loop (hR : R o = .refl _) (p : FundamentalGroup (Carrier K) (vertex K o)) :
    based o R p.toPath = MulOpposite.op p := by
  apply MulOpposite.unop_injective
  apply CategoryTheory.End.ext
  change (R o).trans (p.toPath.trans (R o).symm) = p.toPath
  rw [hR]
  have hr : (Path.Homotopic.Quotient.refl (vertex K o)).symm = .refl _ := rfl
  rw [hr,Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.refl_trans]

/-- Every edge yields the actual loop obtained by the fixed endpoint routes. -/
def edgeLoop (a b : V) : PiOne (K := K) o :=
  if h : {a,b} ∈ K.faces then based o R (.mk (edgePath K h)) else 1

lemma edgeLoop_of_edge {a b : V} (h : {a,b} ∈ K.faces) :
    edgeLoop o R a b = based o R (.mk (edgePath K h)) := dite_eq_left h

/-- The actual triangle disks imply a group-valued flat cocycle. -/
def voltage : Voltage K (PiOne (K := K) o) where
  value := edgeLoop o R
  self a := by rw [edgeLoop_of_edge o R (edge_self K a),edgePath_self]; exact based_refl o R a
  triangle a b c h := by
    have hab := edge_of_subset K h (a := a) (b := b) (by simp) (by simp)
    have hbc := edge_of_subset K h (a := b) (b := c) (by simp) (by simp)
    have hac := edge_of_subset K h (a := a) (b := c) (by simp) (by simp)
    rw [edgeLoop_of_edge o R hab,edgeLoop_of_edge o R hbc,edgeLoop_of_edge o R hac,
      ←based_trans]
    congr 1
    exact Path.Homotopic.Quotient.eq.mpr (edgePath_triangle K h hab hbc hac)

lemma eval_chain {a b : V} (p : EdgeChain K a b) :
    Voltage.EdgeChain.eval (voltage o R) p = based o R p.pathClass := by
  induction p with
  | nil a => exact (based_refl o R a).symm
  | @cons a b c h p ih =>
    rw [Voltage.EdgeChain.eval_cons,ih,EdgeChain.pathClass_cons,based_trans]
    congr 1
    exact edgeLoop_of_edge o R h
end RootedPaths

/-- Actual edge-chain routes exist in every path-connected finite realization. -/
def edgeRoutes [PathConnectedSpace (Carrier K)] (o : V) (a : V) : EdgeChain K o a :=
  if h : a = o then h.symm ▸ .nil o else
    (edgePath_representative K (PathConnectedSpace.somePath (vertex K o) (vertex K a))).choose

@[simp] lemma edgeRoutes_self [PathConnectedSpace (Carrier K)] (o : V) :
    edgeRoutes K o o = .nil o := by simp [edgeRoutes]

end HyperbolicObstruction.FinitePolyhedron
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltageClosedCells
section
namespace OAI

/-! Closed simplices in the actual voltage cover. The extended chart formula is
continuous even when its anchor coordinate is zero, by the triangle cocycle. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

instance totalSpace_t2 : T2Space v.TotalSpace := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro e f hne
  by_cases hp : v.proj e = v.proj f
  · let j := v.core.indexAt e.proj
    let t := v.core.localTriv j
    have he : e ∈ t.source := t.mem_source.mpr (v.core.mem_baseSet_at e.proj)
    have hf : f ∈ t.source := t.mem_source.mpr (by
      change v.proj f ∈ openStar K j
      rw [←hp]
      exact v.core.mem_baseSet_at e.proj)
    have hn : t e ≠ t f := fun h => hne (t.injOn he hf h)
    exact (t.continuousAt he).disjoint (disjoint_nhds_nhds.mpr hn) (t.continuousAt hf)
  · exact v.core.continuous_proj.continuousAt.disjoint
      (disjoint_nhds_nhds.mpr hp) v.core.continuous_proj.continuousAt

def closedFace (s : Finset V) : Set (Carrier K) := {x | x.val ∈ simplex s}
omit [DecidableEq V] in
lemma closedFace_isClosed (s : Finset V) : IsClosed (closedFace (K := K) s) :=
  (simplex_closed s).preimage continuous_subtype_val
instance closedFace_compact (s : Finset V) : CompactSpace (closedFace (K := K) s) :=
  isCompact_iff_compactSpace.mp (closedFace_isClosed s).isCompact

lemma member_of_positive {s : Finset V} (x : closedFace (K := K) s) {a : V}
    (ha : 0 < x.val.val a) : a ∈ s := by
  by_contra hn
  have hz := x.property.2.2 a hn
  exact (ne_of_gt ha) hz

lemma inChart_change_face {s : Finset V} (hs : s ∈ K.faces)
    {a b : V} (ha : a ∈ s) (hb : b ∈ s) (x : closedFace (K := K) s) (g : G) :
    v.inChart b x.val (g * v.value a b) = v.inChart a x.val g := by
  apply v.totalSpace_ext
  · rfl
  simp only [inChart_coordinate,mul_assoc]
  congr 1
  apply v.triangle
  apply (K.isRelLowerSet_faces hs).2 _ (by simp)
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact member_of_positive x (v.core.mem_baseSet_at x.val)

lemma inChart_continuous_face {s : Finset V} (hs : s ∈ K.faces)
    {a : V} (ha : a ∈ s) (g : G) :
    Continuous (fun x : closedFace (K := K) s => v.inChart a x.val g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let j := v.core.indexAt x.val
  have hx : x.val ∈ openStar K j := v.core.mem_baseSet_at x.val
  have hj : j ∈ s := member_of_positive x hx
  have he : (fun z : closedFace (K := K) s => v.inChart a z.val g) =
      fun z => v.inChart j z.val (g * v.value a j) := by
    funext z
    exact (v.inChart_change_face hs ha hj z g).symm
  rw [he]
  apply ((v.core.localTriv j).toOpenPartialHomeomorph.continuousAt_symm ?_).comp
    (continuousAt_subtype_val.prodMk continuousAt_const)
  exact (v.core.localTriv j).mem_target.mpr hx

def faceLift {s : Finset V} (hs : s ∈ K.faces) {a : V} (ha : a ∈ s) (g : G) :
    C(closedFace (K := K) s,v.TotalSpace) :=
  ⟨fun x => v.inChart a x.val g,v.inChart_continuous_face hs ha g⟩

@[simp] lemma faceLift_proj {s : Finset V} (hs : s ∈ K.faces) {a : V}
    (ha : a ∈ s) (g : G) (x : closedFace (K := K) s) :
    v.proj (v.faceLift hs ha g x) = x.val := rfl

lemma faceLift_injective {s : Finset V} (hs : s ∈ K.faces) {a : V}
    (ha : a ∈ s) (g : G) : Function.Injective (v.faceLift hs ha g) := by
  intro x y h
  exact Subtype.ext (congrArg v.proj h)

lemma faceLift_closedEmbedding {s : Finset V} (hs : s ∈ K.faces) {a : V}
    (ha : a ∈ s) (g : G) : Topology.IsClosedEmbedding (v.faceLift hs ha g) :=
  (v.faceLift hs ha g).continuous.isClosedEmbedding (v.faceLift_injective hs ha g)

lemma faceLift_chart {s : Finset V} (hs : s ∈ K.faces) {a b : V}
    (ha : a ∈ s) (hb : b ∈ s) (g : G) (x : closedFace (K := K) s) :
    v.core.localTriv b (v.faceLift hs ha g x) = (x.val,g * v.value a b) := by
  apply Prod.ext
  · rfl
  change (g * v.value a (v.core.indexAt x.val)) * v.value (v.core.indexAt x.val) b = _
  rw [mul_assoc]
  congr 1
  apply v.triangle
  apply (K.isRelLowerSet_faces hs).2 _ (by simp)
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact ha
  · exact member_of_positive x (v.core.mem_baseSet_at x.val)
  · exact hb

/-- Anchor is finite data; no choice of deck coordinate is lost. -/
abbrev FaceAnchor := {sa : Finset V × V // sa.1 ∈ K.faces ∧ sa.2 ∈ sa.1}

def liftedClosedFace (q : FaceAnchor (K := K) × G) : Set v.TotalSpace :=
  Set.range (v.faceLift q.1.property.1 q.1.property.2 q.2)

lemma liftedClosedFace_closed (q : FaceAnchor (K := K) × G) :
    IsClosed (v.liftedClosedFace q) :=
  (v.faceLift_closedEmbedding q.1.property.1 q.1.property.2 q.2).isClosed_range

lemma liftedClosedFace_cover : ⋃ q, v.liftedClosedFace q = Set.univ := by
  apply Set.eq_univ_of_forall
  intro e
  obtain ⟨s,hs,hx⟩ := e.proj.property.2.2
  have hxs : e.proj ∈ closedFace s := ⟨e.proj.property.1,e.proj.property.2.1,hx⟩
  let a := v.core.indexAt e.proj
  have ha : a ∈ s := member_of_positive ⟨e.proj,hxs⟩ (v.core.mem_baseSet_at e.proj)
  apply Set.mem_iUnion.mpr
  refine ⟨(⟨(s,a),hs,ha⟩,v.coordinate e),⟨e.proj,hxs⟩,?_⟩
  apply v.totalSpace_ext
  · rfl
  change v.coordinate e * v.value a a = v.coordinate e
  rw [v.self,mul_one]

/-- The original covering topology has a locally finite closed simplex cover.
There are only finitely many base faces/anchors and at most one deck label per
anchored face in a fixed small chart neighborhood. -/
lemma liftedClosedFace_locallyFinite : LocallyFinite v.liftedClosedFace := by
  intro e
  let j := v.core.indexAt e.proj
  let t := v.core.localTriv j
  have he : e ∈ t.source := t.mem_source.mpr (v.core.mem_baseSet_at e.proj)
  let U : Set v.TotalSpace := t.source ∩ (fun z => (t z).2) ⁻¹' {(t e).2}
  have hopen : IsOpen U := t.continuousOn.snd.isOpen_inter_preimage t.open_source (isOpen_discrete _)
  refine ⟨U,hopen.mem_nhds ⟨he,rfl⟩,?_⟩
  apply Set.Finite.of_injOn (f := Prod.fst) (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_
    (Set.toFinite _)
  rintro ⟨q,g⟩ hq ⟨q',g'⟩ hq' hqq
  change q = q' at hqq
  subst q'
  obtain ⟨x,⟨z,rfl⟩,hx⟩ := hq
  obtain ⟨x',⟨z',rfl⟩,hx'⟩ := hq'
  have hj : j ∈ q.val.1 := member_of_positive z (t.mem_source.mp hx.1)
  have h1 := congrArg Prod.snd (v.faceLift_chart q.property.1 q.property.2 hj g z)
  have h2 := congrArg Prod.snd (v.faceLift_chart q.property.1 q.property.2 hj g' z')
  have hx0 : (t (v.faceLift q.property.1 q.property.2 g z)).2 = (t e).2 := hx.2
  have hx1 : (t (v.faceLift q.property.1 q.property.2 g' z')).2 = (t e).2 := hx'.2
  apply Prod.ext
  · rfl
  exact mul_right_cancel (h1.symm.trans (hx0.trans (hx1.symm.trans h2)))

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltageEdges
section
namespace OAI

/-! Literal oriented edges and triangles of the genuine voltage cover. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

def vertexLift (a : V) (g : G) : v.TotalSpace := (v.vertexFiber a g).val
@[simp] lemma vertexLift_proj (a : V) (g : G) : v.proj (v.vertexLift a g) = vertex K a := rfl
@[simp] lemma vertexLift_coordinate (a : V) (g : G) : v.coordinate (v.vertexLift a g) = g := rfl
lemma inChart_vertex (a b : V) (g : G) :
    v.inChart a (vertex K b) g = v.vertexLift b (g * v.value a b) := by
  apply v.totalSpace_ext
  · rfl
  · simp [indexAt_vertex]

variable {v}
def edgePoint {a b : V} (h : {a,b} ∈ K.faces) : C(I,closedFace (K := K) {a,b}) where
  toFun t := ⟨edgePath K h t,
    straight_mem_face K (straight_in_face K h _ _ (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp))) (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp)) t⟩
  continuous_toFun := (edgePath K h).continuous.subtype_mk _
variable (v)

def edgeLift {a b : V} (h : {a,b} ∈ K.faces) (g : G) :
    Path (v.vertexLift a g) (v.vertexLift b (g * v.value a b)) where
  toFun t := v.faceLift h (a:=a) (by simp) g (edgePoint h t)
  continuous_toFun := (v.faceLift h (a:=a) (by simp) g).continuous.comp (edgePoint h).continuous
  source' := by
    change v.inChart a (edgePath K h 0) g = _
    rw [Path.source,inChart_vertex,v.self,mul_one]
  target' := by
    change v.inChart a (edgePath K h 1) g = _
    rw [Path.target,inChart_vertex]

@[simp] lemma edgeLift_proj {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t : I) :
    v.proj (v.edgeLift h g t) = edgePath K h t := rfl
@[simp] lemma edgeLift_apply {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t : I) :
    v.edgeLift h g t = v.inChart a (edgePath K h t) g := rfl

lemma edgePath_reverse {a b : V} (h : {a,b} ∈ K.faces) (t : I) :
    edgePath K (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h) t =
      edgePath K h (unitInterval.symm t) := by
  apply Subtype.ext
  change AffineMap.lineMap (vertex K b).val (vertex K a).val (t : ℝ) =
    AffineMap.lineMap (vertex K a).val (vertex K b).val (1-(t:ℝ))
  exact AffineMap.lineMap_apply_one_sub _ _ _ |>.symm

lemma edgeLift_reverse {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t : I) :
    v.edgeLift (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h)
      (g * v.value a b) t = v.edgeLift h g (unitInterval.symm t) := by
  rw [edgeLift_apply,edgeLift_apply,edgePath_reverse]
  exact v.inChart_change_face h (a:=a) (b:=b) (by simp) (by simp) (edgePoint h (unitInterval.symm t)) g

lemma edgeLift_self (a : V) (g : G) (t : I) :
    v.edgeLift (edge_self K a) g t = v.vertexLift a g := by
  rw [edgeLift_apply,edgePath_self]
  change v.inChart a (vertex K a) g = _
  rw [inChart_vertex,v.self,mul_one]

lemma edgeLift_deck {a b : V} (h : {a,b} ∈ K.faces) (g d : G) (t : I) :
    v.edgeLift h (d*g) t = d • v.edgeLift h g t := by
  apply v.totalSpace_ext
  · rfl
  · simp [edgeLift_apply,mul_assoc]

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltageGraphHomotopy
section
namespace OAI

/-! A coherent contraction of the actual lifted one-skeleton. The negative
orientation uses spatial reversal of the SAME square, not another choice. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

omit [Fintype V] [LinearOrder V] [TopologicalSpace G] [DiscreteTopology G] in
lemma value_reverse_mul {a b : V} (h : {a,b} ∈ K.faces) (g : G) :
    (g * v.value a b) * v.value b a = g := by
  rw [mul_assoc,v.reverse h,mul_inv_cancel,mul_one]

variable [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)
def vertexTrack (a : V) (g : G) : Path (v.vertexLift a g) z := by
  classical
  exact if h : v.vertexLift a g = z then (Path.refl z).cast h rfl
  else (PathConnectedSpace.joined (v.vertexLift a g) z).some

omit [LinearOrder V] in
lemma vertexTrack_fixed (a : V) (g : G) (h : v.vertexLift a g = z) (t : I) :
    v.vertexTrack z a g t = z := by
  simp [vertexTrack,h]

def rawEdgeHomotopy {a b : V} (h : {a,b} ∈ K.faces) (g : G) : C(I × I,v.TotalSpace) :=
  EdgeContraction.contraction (v.edgeLift h g) (v.vertexTrack z a g)
    (v.vertexTrack z b (g * v.value a b))

def edgeHomotopy {a b : V} (h : {a,b} ∈ K.faces) (g : G) : C(I × I,v.TotalSpace) :=
  if a = b then (v.vertexTrack z a g).toContinuousMap.comp (⟨Prod.fst,continuous_fst⟩ : C(I × I,I))
  else if a < b then v.rawEdgeHomotopy z h g
  else (v.rawEdgeHomotopy z (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h)
    (g*v.value a b)).comp ⟨fun ts => (ts.1,unitInterval.symm ts.2),by fun_prop⟩

lemma edgeHomotopy_initial {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.edgeHomotopy z h g (0,s) = v.edgeLift h g s := by
  unfold edgeHomotopy
  split_ifs with hab hlt
  · subst b
    change v.vertexTrack z a g 0 = _
    rw [Path.source]
    exact (v.edgeLift_self a g s).symm
  · exact EdgeContraction.contraction_initial _ _ _ s
  · change v.rawEdgeHomotopy z _ _ (0,unitInterval.symm s) = _
    rw [rawEdgeHomotopy,EdgeContraction.contraction_initial,v.edgeLift_reverse,unitInterval.symm_symm]

lemma edgeHomotopy_final {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.edgeHomotopy z h g (1,s) = z := by
  unfold edgeHomotopy
  split_ifs
  · exact Path.target _
  · exact EdgeContraction.contraction_final _ _ _ s
  · exact EdgeContraction.contraction_final _ _ _ (unitInterval.symm s)

lemma edgeHomotopy_left {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t : I) :
    v.edgeHomotopy z h g (t,0) = v.vertexTrack z a g t := by
  unfold edgeHomotopy
  split_ifs
  · rfl
  · exact EdgeContraction.contraction_left _ _ _ t
  · change v.rawEdgeHomotopy z _ _ (t,unitInterval.symm 0) = _
    rw [unitInterval.symm_zero,rawEdgeHomotopy,EdgeContraction.contraction_right,v.value_reverse_mul h]

lemma edgeHomotopy_right {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t : I) :
    v.edgeHomotopy z h g (t,1) = v.vertexTrack z b (g*v.value a b) t := by
  unfold edgeHomotopy
  split_ifs with hab hlt
  · subst b
    change v.vertexTrack z a g t = v.vertexTrack z a (g*v.value a a) t
    rw [v.self a,mul_one]
  · exact EdgeContraction.contraction_right _ _ _ t
  · change v.rawEdgeHomotopy z _ _ (t,unitInterval.symm 1) = _
    rw [unitInterval.symm_one,rawEdgeHomotopy,EdgeContraction.contraction_left]

lemma edgeHomotopy_reverse {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t s : I) :
    v.edgeHomotopy z (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h)
      (g*v.value a b) (t,s) = v.edgeHomotopy z h g (t,unitInterval.symm s) := by
  by_cases hab : a = b
  · subst b
    simp only [edgeHomotopy,ite_true,eq_self]
    change v.vertexTrack z a (g*v.value a a) t = v.vertexTrack z a g t
    rw [v.self a,mul_one]
  by_cases hlt : a < b
  · have hnl : ¬ b < a := not_lt_of_gt hlt
    simp only [edgeHomotopy,hab,Ne.symm hab,ite_false,hlt,hnl,ite_true,ContinuousMap.comp_apply]
    rw [v.value_reverse_mul h]
    rfl
  · have hgt : b < a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hab)
    simp only [edgeHomotopy,hab,Ne.symm hab,ite_false,hlt,hgt,ite_true,ContinuousMap.comp_apply]
    change _ = v.rawEdgeHomotopy z _ _ (t,unitInterval.symm (unitInterval.symm s))
    rw [unitInterval.symm_symm]

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltageEdgeAgreement
section
namespace OAI

/-! Gluing of edge data is proved from the literal lifted coordinates. No
agreement of independent choices on intersecting edges is assumed. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

lemma vertexLift_eq_iff (a b : V) (g d : G) :
    v.vertexLift a g = v.vertexLift b d ↔ a = b ∧ g = d := by
  refine ⟨fun h => ⟨vertex_injective K (congrArg v.proj h),congrArg v.coordinate h⟩,?_⟩
  rintro ⟨rfl,rfl⟩; rfl
lemma edgeLift_sheet_injective {a b : V} (h : {a,b} ∈ K.faces) (s : I) :
    Function.Injective (fun g => v.edgeLift h g s) := by
  intro g d he
  have hh := congrArg v.coordinate he
  change g*v.value a (v.core.indexAt (edgePath K h s)) = d*v.value a (v.core.indexAt (edgePath K h s)) at hh
  exact mul_right_cancel hh

variable {X : Type*}
structure EdgeData where
  vertex : V → G → I → X
  edge : ∀ {a b : V}, {a,b} ∈ K.faces → G → I → I → X
  left : ∀ {a b : V} (h : {a,b} ∈ K.faces) g t, edge h g t 0 = vertex a g t
  right : ∀ {a b : V} (h : {a,b} ∈ K.faces) g t, edge h g t 1 = vertex b (g*v.value a b) t
  collapsed : ∀ a g t s, edge (edge_self K a) g t s = vertex a g t
  reversed : ∀ {a b : V} (h : {a,b} ∈ K.faces) g t s,
    edge (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h) (g*v.value a b) t s =
      edge h g t (unitInterval.symm s)

namespace EdgeData
variable {v} (H : v.EdgeData (X := X))
lemma at_vertex {a b c : V} (h : {a,b} ∈ K.faces) (g d : G) (t s : I)
    (he : v.edgeLift h g s = v.vertexLift c d) : H.edge h g t s = H.vertex c d t := by
  by_cases hab : a = b
  · subst b
    rw [v.edgeLift_self] at he
    obtain ⟨rfl,rfl⟩ := (v.vertexLift_eq_iff a c g d).mp he
    exact H.collapsed _ _ _ _
  have hp := congrArg v.proj he
  obtain ⟨rfl,hac⟩|⟨rfl,hbc⟩ := edgePath_eq_vertex_cases K h hab s hp
  · rw [Path.source] at he
    obtain ⟨rfl,rfl⟩ := (v.vertexLift_eq_iff a c g d).mp he
    exact H.left _ _ _
  · rw [Path.target] at he
    obtain ⟨rfl,rfl⟩ := (v.vertexLift_eq_iff b c (g*v.value a b) d).mp he
    exact H.right _ _ _

lemma agree {a b c d : V} (h : {a,b} ∈ K.faces) (h' : {c,d} ∈ K.faces)
    (g k : G) (t s r : I) (he : v.edgeLift h g s = v.edgeLift h' k r) :
    H.edge h g t s = H.edge h' k t r := by
  by_cases hab : a = b
  · subst b
    rw [H.collapsed]
    exact (H.at_vertex h' k g t r (he.symm.trans (v.edgeLift_self a g s))).symm
  by_cases hcd : c = d
  · subst d
    rw [H.collapsed]
    exact H.at_vertex h g k t s (he.trans (v.edgeLift_self c k r))
  by_cases hs0 : s = 0
  · subst s
    rw [H.left]
    exact (H.at_vertex h' k g t r (he.symm.trans (Path.source _))).symm
  by_cases hs1 : s = 1
  · subst s
    rw [H.right]
    exact (H.at_vertex h' k (g*v.value a b) t r (he.symm.trans (Path.target _))).symm
  have hp := congrArg v.proj he
  obtain ⟨hac,hbd,hst⟩|⟨had,hbc,hst⟩ := edgePath_eq_edge_interior K h h' hab hcd s r hs0 hs1 hp
  · subst c; subst d; subst r
    have hg : g = k := v.edgeLift_sheet_injective h s he
    subst k; rfl
  · subst d; subst c; subst s
    rw [←v.edgeLift_reverse h g r] at he
    have hg : g*v.value a b = k := v.edgeLift_sheet_injective h' r he
    subst k
    exact (H.reversed h g t r).symm
end EdgeData

variable [LinearOrder V] [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)
def graphEdgeData : v.EdgeData (X := v.TotalSpace) where
  vertex a g t := v.vertexTrack z a g t
  edge h g t s := v.edgeHomotopy z h g (t,s)
  left := v.edgeHomotopy_left z
  right := v.edgeHomotopy_right z
  collapsed a g t s := by simp only [edgeHomotopy,ite_true,eq_self]; rfl
  reversed := v.edgeHomotopy_reverse z

lemma edgeHomotopy_agree {a b c d : V} (h : {a,b} ∈ K.faces) (h' : {c,d} ∈ K.faces)
    (g k : G) (t s r : I) (he : v.edgeLift h g s = v.edgeLift h' k r) :
    v.edgeHomotopy z h g (t,s) = v.edgeHomotopy z h' k (t,r) :=
  (v.graphEdgeData z).agree h h' g k t s r he

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltageTriangles
section
namespace OAI

/-! Exact triangular coordinates in the independent lifted cells. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open TriangleSquare
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

omit [Fintype V] in
lemma triangle_image (a b c : V) : Finset.univ.image ![a,b,c] = {a,b,c} := by
  ext j
  simp [Fin.exists_fin_succ,eq_comm]

variable {v}
def trianglePoint {a b c : V} (h : {a,b,c} ∈ K.faces) : C(Triangle,closedFace (K := K) {a,b,c}) := by
  let f : C(Triangle,simplex {a,b,c}) :=
    ⟨fun z => ⟨barycentric ![a,b,c] z, by
      have hz := barycentric_mem ![a,b,c] z
      rw [triangle_image] at hz
      exact hz⟩, by
      apply Continuous.subtype_mk
      exact (barycentric_continuous ![a,b,c]).comp continuous_subtype_val⟩
  exact (⟨closedSimplexHomeomorph K h,(closedSimplexHomeomorph K h).continuous⟩ : C(simplex {a,b,c},closedFace (K := K) {a,b,c})).comp f

lemma trianglePoint_bottom {a b c : V} (h : {a,b,c} ∈ K.faces) (s : I) :
    (trianglePoint h (quotient (s,0))).val =
      edgePath K (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) s := by
  apply Subtype.ext
  funext j
  change barycentric ![a,b,c] (quotient (s,0)).val j =
    (AffineMap.lineMap (vertex K a).val (vertex K b).val (s:ℝ)) j
  rw [quotient_zero]
  simp [barycentric,Fin.sum_univ_succ,AffineMap.lineMap_apply_module,vertex,Pi.single_apply,eq_comm]

lemma trianglePoint_left {a b c : V} (h : {a,b,c} ∈ K.faces) (s : I) :
    (trianglePoint h (quotient (0,s))).val =
      edgePath K (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) s := by
  apply Subtype.ext
  funext j
  change barycentric ![a,b,c] (quotient (0,s)).val j =
    (AffineMap.lineMap (vertex K a).val (vertex K c).val (s:ℝ)) j
  rw [quotient_left]
  simp [barycentric,Fin.sum_univ_succ,AffineMap.lineMap_apply_module,vertex,Pi.single_apply,eq_comm]

lemma trianglePoint_right {a b c : V} (h : {a,b,c} ∈ K.faces) (s : I) :
    (trianglePoint h (quotient (1,s))).val =
      edgePath K (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) s := by
  apply Subtype.ext
  funext j
  change barycentric ![a,b,c] (quotient (1,s)).val j =
    (AffineMap.lineMap (vertex K b).val (vertex K c).val (s:ℝ)) j
  rw [quotient_right]
  simp [barycentric,Fin.sum_univ_succ,AffineMap.lineMap_apply_module,vertex,Pi.single_apply,eq_comm]

variable (v)
def triangleLift {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G) : C(Triangle,v.TotalSpace) :=
  (v.faceLift h (a:=a) (by simp) g).comp (trianglePoint h)

lemma triangleLift_bottom {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G) (s : I) :
    v.triangleLift h g (quotient (s,0)) =
      v.edgeLift (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g s := by
  change v.inChart a _ g = v.inChart a _ g
  rw [trianglePoint_bottom]
  rfl
lemma triangleLift_left {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G) (s : I) :
    v.triangleLift h g (quotient (0,s)) =
      v.edgeLift (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g s := by
  change v.inChart a _ g = v.inChart a _ g
  rw [trianglePoint_left]
  rfl
lemma triangleLift_right {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G) (s : I) :
    v.triangleLift h g (quotient (1,s)) =
      v.edgeLift (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b) s := by
  rw [edgeLift_apply,←trianglePoint_right h]
  exact (v.inChart_change_face h (a:=a) (b:=b) (by simp) (by simp) (trianglePoint h (quotient (1,s))) g).symm

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltageCellGluing
section
namespace OAI

/-! Genuine homotopy gluing on the locally finite family of closed lifted
simplices, with no alteration of the voltage-cover topology. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)
  {X : Type*} [TopologicalSpace X]

def faceLiftHomeomorph (q : FaceAnchor (K := K) × G) :
    closedFace (K := K) q.1.val.1 ≃ₜ v.liftedClosedFace q :=
  (v.faceLift_closedEmbedding q.1.property.1 q.1.property.2 q.2).isEmbedding.toHomeomorph

variable (H : ∀ q : FaceAnchor (K := K) × G, C(I × closedFace (K := K) q.1.val.1,X))
  (ha : ∀ i j t x y,
    v.faceLift i.1.property.1 i.1.property.2 i.2 x = v.faceLift j.1.property.1 j.1.property.2 j.2 y →
      H i (t,x) = H j (t,y))

def homotopyOnRange (q : FaceAnchor (K := K) × G) : C(I × v.liftedClosedFace q,X) :=
  (H q).comp ((ContinuousMap.id I).prodMap
    ⟨(v.faceLiftHomeomorph q).symm,(v.faceLiftHomeomorph q).symm.continuous⟩)

include ha in
lemma homotopyOnRange_agree (i j : FaceAnchor (K := K) × G) (t : I) x
    (hi : x ∈ v.liftedClosedFace i) (hj : x ∈ v.liftedClosedFace j) :
    v.homotopyOnRange H i (t,⟨x,hi⟩) = v.homotopyOnRange H j (t,⟨x,hj⟩) := by
  apply ha
  have h1 := congrArg Subtype.val ((v.faceLiftHomeomorph i).apply_symm_apply ⟨x,hi⟩)
  have h2 := congrArg Subtype.val ((v.faceLiftHomeomorph j).apply_symm_apply ⟨x,hj⟩)
  exact h1.trans h2.symm

/-- The actual global continuous prism. -/
def glueFaceHomotopies : C(I × v.TotalSpace,X) :=
  ClosedCoverGluing.gluePrism v.liftedClosedFace v.liftedClosedFace_cover
    v.liftedClosedFace_closed v.liftedClosedFace_locallyFinite
    (v.homotopyOnRange H) (v.homotopyOnRange_agree H ha)

lemma glueFaceHomotopies_apply (q : FaceAnchor (K := K) × G) (t : I)
    (x : closedFace (K := K) q.1.val.1) :
    v.glueFaceHomotopies H ha (t,v.faceLift q.1.property.1 q.1.property.2 q.2 x) = H q (t,x) := by
  rw [glueFaceHomotopies,ClosedCoverGluing.gluePrism_apply _ _ _ _ _ _ q t
    ⟨_,Set.mem_range_self x⟩]
  change H q (t,(v.faceLiftHomeomorph q).symm ((v.faceLiftHomeomorph q) x)) = _
  rw [(v.faceLiftHomeomorph q).symm_apply_apply]

lemma glueFaceHomotopies_endpoint (f : v.TotalSpace → X) (t : I)
    (hf : ∀ q x, H q (t,x) = f (v.faceLift q.1.property.1 q.1.property.2 q.2 x))
    (e : v.TotalSpace) : v.glueFaceHomotopies H ha (t,e) = f e := by
  obtain ⟨q,hq⟩ := Set.iUnion_eq_univ_iff.mp v.liftedClosedFace_cover e
  obtain ⟨x,rfl⟩ := hq
  rw [glueFaceHomotopies_apply,hf]

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SmallSimplexCoordinates
section
namespace OAI

/-! Low-dimensional shared-face coordinates, in the actual barycentric carrier. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}

omit [DecidableEq V] in
lemma coordinate_le_one (x : Carrier K) (a : V) : x.val a ≤ 1 := by
  rw [←x.property.2.1]
  exact Finset.single_le_sum (fun i hi => x.property.1 i) (Finset.mem_univ a)

omit [Fintype V] in
lemma nonempty_pair_of_card_le_two {s : Finset V} (hs : s.Nonempty) (hc : s.card ≤ 2) :
    ∃ a b, s = {a,b} := by
  by_cases h2 : s.card = 2
  · obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp h2
    exact ⟨a,b,he⟩
  · obtain ⟨a,ha⟩ := hs
    refine ⟨a,a,?_⟩
    have h1 : s.card ≤ 1 := by omega
    ext j
    simp only [Finset.mem_insert,Finset.mem_singleton,or_self]
    exact ⟨fun hj => Finset.card_le_one.mp h1 j hj a ha,fun h => h.symm ▸ ha⟩

lemma simplex_sum_pair {a b : V} (hab : a ≠ b) (x : Voltage.closedFace (K := K) {a,b}) :
    x.val.val a + x.val.val b = 1 := by
  have hh := Finset.sum_subset (Finset.subset_univ ({a,b} : Finset V))
    (fun j hj hj' => x.property.2.2 j hj')
  simpa [Finset.sum_pair hab] using hh.trans x.property.2.1

namespace Voltage

def edgeParameter {a b : V} (x : closedFace (K := K) {a,b}) : I :=
  if a = b then 0 else ⟨x.val.val b,x.property.1 b,coordinate_le_one x.val b⟩

lemma edgeParameter_continuous (a b : V) :
    Continuous (edgeParameter (K := K) (a:=a) (b:=b)) := by
  unfold edgeParameter
  split_ifs
  · fun_prop
  · apply Continuous.subtype_mk
    exact (continuous_apply b).comp (continuous_subtype_val.comp continuous_subtype_val)

lemma edgePoint_parameter {a b : V} (h : {a,b} ∈ K.faces)
    (x : closedFace (K := K) {a,b}) : edgePoint h (edgeParameter x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  change (edgePath K h (edgeParameter x)).val j = x.val.val j
  rw [edgePath_coordinate]
  by_cases hab : a = b
  · subst b
    have hh : x.val.val a = 1 := by
      have hh := Finset.sum_subset (Finset.subset_univ ({a} : Finset V))
        (fun j hj hj' => x.property.2.2 j (by simpa using hj'))
      simpa using hh.trans x.property.2.1
    by_cases hj : j = a
    · subst j; simp [edgeParameter,hh]
    · simp [hj,x.property.2.2 j (by simp [hj])]
  · have hsum := simplex_sum_pair hab x
    by_cases hj : j = a
    · subst j; simp [edgeParameter,hab]; linarith
    · by_cases hjb : j = b
      · subst j; simp [edgeParameter,hab,hj]
      · simp [hj,hjb,x.property.2.2 j (by simp [hj,hjb])]

lemma closedFace_inter {s t : Finset V} (x : Carrier K)
    (hs : x ∈ closedFace s) (ht : x ∈ closedFace t) : x ∈ closedFace (s ∩ t) := by
  refine ⟨hs.1,hs.2.1,?_⟩
  intro a ha
  by_cases hsa : a ∈ s
  · exact ht.2.2 a (fun hta => ha (Finset.mem_inter.mpr ⟨hsa,hta⟩))
  · exact hs.2.2 a hsa

omit [DecidableEq V] in
lemma closedFace_nonempty {s : Finset V} (x : closedFace (K := K) s) : s.Nonempty := by
  by_contra hn
  have hz : ∀ a, x.val.val a = 0 := fun a => x.property.2.2 a (fun ha => hn ⟨a,ha⟩)
  have hh := x.property.2.1
  simp [hz] at hh

omit [Fintype V] in
lemma inter_card_le_two {s t : Finset V} (hs : s.card ≤ 3) (ht : t.card ≤ 3) (hne : s ≠ t) :
    (s ∩ t).card ≤ 2 := by
  by_contra hn
  have h1 := Finset.card_le_card (Finset.inter_subset_left (s₁:=s) (s₂:=t))
  have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁:=s) (s₂:=t))
  have h3 : s = s ∩ t := (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm
  have h4 : s ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hne (h3.trans h4)

end Voltage
end HyperbolicObstruction.FinitePolyhedron
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltagePrismGluing
section
namespace OAI

/-! A genuine dimension-two contraction gluing theorem. Its local input is a
continuous prism for each face, compatible with the SAME edge prisms. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}
  {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  (v : Voltage K G)

lemma faceLift_sheet_injective {s : Finset V} (hs : s ∈ K.faces) {a : V} (ha : a ∈ s)
    (g k : G) (x y : closedFace (K := K) s)
    (he : v.faceLift hs ha g x = v.faceLift hs ha k y) : g = k ∧ x = y := by
  have hxy : x = y := Subtype.ext (congrArg v.proj he)
  subst y
  have h1 := congrArg Prod.snd (v.faceLift_chart hs ha ha g x)
  have h2 := congrArg Prod.snd (v.faceLift_chart hs ha ha k x)
  rw [he] at h1
  exact ⟨by simpa [v.self] using h1.symm.trans h2,rfl⟩

lemma edgeLift_exists {a b : V} (h : {a,b} ∈ K.faces) (e : v.TotalSpace)
    (he : v.proj e ∈ closedFace {a,b}) : ∃ g r, v.edgeLift h g r = e := by
  let x : closedFace (K := K) {a,b} := ⟨v.proj e,he⟩
  let g := v.coordinate e * (v.value a (v.core.indexAt (v.proj e)))⁻¹
  refine ⟨g,edgeParameter x,?_⟩
  have hp : edgePath K h (edgeParameter x) = v.proj e :=
    congrArg Subtype.val (edgePoint_parameter h x)
  rw [v.edgeLift_apply,hp]
  apply v.totalSpace_ext
  · rfl
  · simp [inChart_coordinate,g,mul_assoc]

lemma intersection_edge {s t : Finset V} (hs : s ∈ K.faces) (_ : t ∈ K.faces)
    (hsc : s.card ≤ 3) (htc : t.card ≤ 3) (hne : s ≠ t) (e : v.TotalSpace)
    (hx : v.proj e ∈ closedFace s) (hy : v.proj e ∈ closedFace t) :
    ∃ (a b : V) (h : {a,b} ∈ K.faces) (g : G) (r : I), v.edgeLift h g r = e := by
  have hxy := closedFace_inter (v.proj e) hx hy
  obtain ⟨a,b,hab⟩ := nonempty_pair_of_card_le_two
    (closedFace_nonempty (⟨v.proj e,hxy⟩ : closedFace (K := K) (s ∩ t)))
    (inter_card_le_two hsc htc hne)
  have he : {a,b} ∈ K.faces :=
    (K.isRelLowerSet_faces hs).2 (by rw [←hab]; exact Finset.inter_subset_left) (by simp)
  rw [hab] at hxy
  obtain ⟨g,r,hr⟩ := v.edgeLift_exists he e hxy
  exact ⟨a,b,he,g,r,hr⟩

variable (z : v.TotalSpace)
structure EdgePrisms where
  H : ∀ {a b : V}, {a,b} ∈ K.faces → G → C(I × I,v.TotalSpace)
  initial : ∀ {a b} (h : {a,b} ∈ K.faces) g r, H h g (0,r) = v.edgeLift h g r
  final : ∀ {a b} (h : {a,b} ∈ K.faces) g r, H h g (1,r) = z
  agree : ∀ {a b c d} (h : {a,b} ∈ K.faces) (h' : {c,d} ∈ K.faces) g k t r s,
    v.edgeLift h g r = v.edgeLift h' k s → H h g (t,r) = H h' k (t,s)

variable (E : v.EdgePrisms z)
structure FacePrism (s : Finset V) (hs : s ∈ K.faces) where
  anchor : V
  mem_anchor : anchor ∈ s
  H : G → C(I × closedFace (K := K) s,v.TotalSpace)
  initial : ∀ g x, H g (0,x) = v.faceLift hs mem_anchor g x
  final : ∀ g x, H g (1,x) = z
  edge : ∀ {a b} (he : {a,b} ∈ K.faces) g k t r x,
    v.faceLift hs mem_anchor g x = v.edgeLift he k r → H g (t,x) = E.H he k (t,r)

variable (F : ∀ (s : Finset V) (hs : s ∈ K.faces), v.FacePrism z E s hs)

def anchoredFacePrism (q : FaceAnchor (K := K) × G) :
    C(I × closedFace (K := K) q.1.val.1,v.TotalSpace) :=
  (F q.1.val.1 q.1.property.1).H
    (q.2 * v.value q.1.val.2 (F q.1.val.1 q.1.property.1).anchor)

lemma anchoredFacePrism_lift (q : FaceAnchor (K := K) × G)
    (x : closedFace (K := K) q.1.val.1) :
    v.faceLift q.1.property.1 (F q.1.val.1 q.1.property.1).mem_anchor
      (q.2 * v.value q.1.val.2 (F q.1.val.1 q.1.property.1).anchor) x =
      v.faceLift q.1.property.1 q.1.property.2 q.2 x :=
  v.inChart_change_face q.1.property.1 q.1.property.2
    (F q.1.val.1 q.1.property.1).mem_anchor x q.2

variable (hd : ∀ s ∈ K.faces, s.card ≤ 3)
include hd in
lemma anchoredFacePrism_agree (i j : FaceAnchor (K := K) × G) (t : I)
    (x : closedFace (K := K) i.1.val.1) (y : closedFace (K := K) j.1.val.1)
    (he : v.faceLift i.1.property.1 i.1.property.2 i.2 x =
      v.faceLift j.1.property.1 j.1.property.2 j.2 y) :
    v.anchoredFacePrism z E F i (t,x) = v.anchoredFacePrism z E F j (t,y) := by
  have hh := (v.anchoredFacePrism_lift z E F i x).trans
    (he.trans (v.anchoredFacePrism_lift z E F j y).symm)
  by_cases hst : i.1.val.1 = j.1.val.1
  · rcases i with ⟨⟨⟨s,a⟩,hs,ha⟩,g⟩
    rcases j with ⟨⟨⟨s',b⟩,hs',hb⟩,k⟩
    dsimp at hst
    subst s'
    obtain ⟨hg,hxy⟩ := v.faceLift_sheet_injective hs (F s hs).mem_anchor _ _ x y hh
    change (F s hs).H _ (t,x) = (F s hs).H _ (t,y)
    rw [hg,hxy]
  · let e := v.faceLift i.1.property.1 i.1.property.2 i.2 x
    have hy : v.proj e ∈ closedFace j.1.val.1 := by
      change v.proj (v.faceLift i.1.property.1 i.1.property.2 i.2 x) ∈ _
      rw [he]; exact y.property
    obtain ⟨a,b,h,g,r,hr⟩ := v.intersection_edge i.1.property.1 j.1.property.1
      (hd _ i.1.property.1) (hd _ j.1.property.1) hst e x.property hy
    change (F _ _).H _ (t,x) = (F _ _).H _ (t,y)
    rw [(F _ _).edge h _ g t r x ((v.anchoredFacePrism_lift z E F i x).trans hr.symm),
      (F _ _).edge h _ g t r y ((v.anchoredFacePrism_lift z E F j y).trans (he.symm.trans hr.symm))]

def contraction : C(I × v.TotalSpace,v.TotalSpace) :=
  v.glueFaceHomotopies (v.anchoredFacePrism z E F) (v.anchoredFacePrism_agree z E F hd)

lemma contraction_initial (e : v.TotalSpace) : v.contraction z E F hd (0,e) = e := by
  apply v.glueFaceHomotopies_endpoint
  intro q x
  exact ((F _ _).initial _ x).trans (v.anchoredFacePrism_lift z E F q x)
lemma contraction_final (e : v.TotalSpace) : v.contraction z E F hd (1,e) = z := by
  apply v.glueFaceHomotopies_endpoint (f := fun _ => z)
  intro q x
  exact (F _ _).final _ x

lemma contraction_edge {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t r : I) :
    v.contraction z E F hd (t,v.edgeLift h g r) = E.H h g (t,r) := by
  let q : FaceAnchor (K := K) × G := (⟨({a,b},a),h,by simp⟩,g)
  change v.glueFaceHomotopies _ _ (t,v.faceLift h (a := a) (by simp) g (edgePoint h r)) = _
  rw [v.glueFaceHomotopies_apply (q := q)]
  exact (F _ _).edge h _ g t r (edgePoint h r)
    (v.anchoredFacePrism_lift z E F q (edgePoint h r))

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.TriangleCoordinates
section
namespace OAI

/-! Actual simplex coordinates and exact boundary decomposition. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open TriangleSquare
variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}

omit [Fintype V] [DecidableEq V] in
lemma three_injective {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a,b,c] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

def triangleCoordinates {a b c : V} (h : {a,b,c} ∈ K.faces)
    (he : Function.Injective ![a,b,c]) : Triangle ≃ₜ closedFace (K := K) {a,b,c} :=
  (simplexCoordinates he).trans
    ((Homeomorph.setCongr (congrArg simplex (triangle_image a b c))).trans
      (closedSimplexHomeomorph K h))

lemma triangleCoordinates_apply {a b c : V} (h : {a,b,c} ∈ K.faces)
    (he : Function.Injective ![a,b,c]) (z : Triangle) :
    triangleCoordinates h he z = trianglePoint h z := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

lemma trianglePoint_surjective {a b c : V} (h : {a,b,c} ∈ K.faces)
    (he : Function.Injective ![a,b,c]) : Function.Surjective (trianglePoint h) := by
  intro x
  obtain ⟨z,hz⟩ := (triangleCoordinates h he).surjective x
  exact ⟨z,(triangleCoordinates_apply h he z).symm.trans hz⟩

lemma trianglePoint_coordinate {a b c : V} (h : {a,b,c} ∈ K.faces)
    (he : Function.Injective ![a,b,c]) (z : Triangle) (i : Fin 3) :
    (trianglePoint h z).val.val (![a,b,c] i) = z.val i :=
  barycentric_at he z i

end HyperbolicObstruction.FinitePolyhedron.Voltage

end

end OAI
end
end

-- MODULE OAI.Fused.B0064
section
-- SOURCE OAI.Geometry.HyperbolicGroups.FinitePolygonVoltage
section
namespace OAI

/-! Literal source voltages on the mapping-cylinder triangulation. -/
noncomputable section

namespace HyperbolicObstruction.FinitePolygonModel.Data
open FinitePolyhedron
variable {V E C G : Type*} [Group G]
variable (P : Data V E C) (v : E → G)

def signed (e : E × Bool) : G := if e.2 then v e.1 else (v e.1)⁻¹

def segment (q : P.Position) : G := if q.2.2.val = 1 then signed v (P.side q.1 q.2.1) else 1

def cornerOffset (q : P.Position) : G :=
  ((List.ofFn (fun i => signed v (P.side q.1 i))).take q.2.1.val).prod *
    (if q.2.2.val = 2 then signed v (P.side q.1 q.2.1) else 1)

lemma cornerOffset_next (h : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1)
    (q : P.Position) : P.cornerOffset v (P.next q) = P.cornerOffset v q * P.segment v q := by
  rcases q with ⟨c,i,j⟩
  fin_cases j
  · simp [next,cornerOffset,segment]
  · simp [next,cornerOffset,segment]
  · simpa [next,cornerOffset,segment] using IntegralIncidence.group_prefix_rotate
      (fun i => signed v (P.side c i)) (h c) i

lemma next_next_ne (q : P.Position) : P.next (P.next q) ≠ q := by
  rcases q with ⟨c,i,j⟩
  intro h
  have hh := congrArg (fun a : P.Position => a.2.2.val) h
  fin_cases j <;> simp [next] at hh

lemma base_next (q : P.Position) : P.base (P.next q) =
    if q.2.2.val = 2 then P.old (P.start ((P.side q.1 q.2.1).1, !(P.side q.1 q.2.1).2))
    else if q.2.2.val = 0 then P.mid (P.side q.1 q.2.1).1 (P.side q.1 q.2.1).2
    else P.mid (P.side q.1 q.2.1).1 (!(P.side q.1 q.2.1).2) := by
  rcases q with ⟨c,i,j⟩
  fin_cases j
  · simp [base,next,dartStart]
  · simp [base,next,dartStart]
  · simpa [base,next,dartStart] using congrArg P.old (P.closed c i)

lemma base_ne_next (q : P.Position) : P.base q ≠ P.base (P.next q) := by
  rw [base_next]
  rcases q with ⟨c,i,j⟩
  rcases he : P.side c i with ⟨e,b⟩
  fin_cases j <;> cases b <;> simp [base,dartStart,he]

variable [DecidableEq E]

/-- Only the middle third of each graph edge carries its original voltage. -/
def graphValue : (V ⊕ (E × Bool)) → (V ⊕ (E × Bool)) → G
  | .inr (e,a), .inr (f,b) => if e = f ∧ a ≠ b then signed v (e,a) else 1
  | _,_ => 1

lemma graphValue_self (a : (V ⊕ (E × Bool))) : graphValue (V := V) v a a = 1 := by
  rcases a with a|⟨e,b⟩ <;> simp [graphValue]

lemma graphValue_reverse (a b : (V ⊕ (E × Bool))) : graphValue (V := V) v b a = (graphValue (V := V) v a b)⁻¹ := by
  rcases a with a|⟨e,a⟩ <;> rcases b with b|⟨f,b⟩ <;> simp [graphValue]
  by_cases h : e = f
  · subst f; cases a <;> cases b <;> simp [signed]
  · simp [h,Ne.symm h]

variable [DecidableEq V] [DecidableEq C]

/-- The collar and cap formulas retain each occurrence's independent cornerOffset. -/
def value : P.Vertex → P.Vertex → G
  | .inl a, .inl b => graphValue (V := V) v a b
  | .inr (.inr q), .inl b => if P.graph b = P.base (P.next q) then P.segment v q else 1
  | .inl a, .inr (.inr q) => (if P.graph a = P.base (P.next q) then P.segment v q else 1)⁻¹
  | .inr (.inr q), .inr (.inr r) =>
      if r = P.next q then P.segment v q else if q = P.next r then (P.segment v r)⁻¹ else 1
  | .inr (.inl c), .inr (.inr q) => if c = q.1 then P.cornerOffset v q else 1
  | .inr (.inr q), .inr (.inl c) => (if c = q.1 then P.cornerOffset v q else 1)⁻¹
  | _,_ => 1

lemma value_self (a : P.Vertex) : P.value v a a = 1 := by
  rcases a with a|(c|q)
  · exact graphValue_self (V := V) v a
  · rfl
  · simp [value,Ne.symm (P.next_ne q)]

lemma value_reverse (a b : P.Vertex) : P.value v b a = (P.value v a b)⁻¹ := by
  rcases a with a|(c|q) <;> rcases b with b|(d|r) <;> first | exact graphValue_reverse v _ _ | simp only [value,inv_inv,inv_one]
  by_cases h : r = P.next q
  · subst r
    simp [Ne.symm (P.next_next_ne q)]
  · by_cases h' : q = P.next r
    · subst q; simp [h]
    · simp [h,h']

omit [DecidableEq V] [DecidableEq E] [DecidableEq C] in
lemma base_graph (q : P.Position) : ∃ b : V ⊕ (E × Bool), P.base q = P.graph b := by
  dsimp [base,dartStart]
  split_ifs <;> exact ⟨_,rfl⟩

lemma value_outer_base (q : P.Position) : P.value v (P.outer q) (P.base q) = 1 := by
  obtain ⟨b,hb⟩ := P.base_graph q
  have hn := P.base_ne_next q
  rw [hb] at hn ⊢
  simp [value,hn]

lemma value_outer_nextbase (q : P.Position) :
    P.value v (P.outer q) (P.base (P.next q)) = P.segment v q := by
  obtain ⟨b,hb⟩ := P.base_graph (P.next q)
  rw [hb]
  simp [value,hb]

lemma value_outer_next (q : P.Position) :
    P.value v (P.outer q) (P.outer (P.next q)) = P.segment v q := by simp [value]

lemma value_apex_outer (q : P.Position) :
    P.value v (P.apex q.1) (P.outer q) = P.cornerOffset v q := by simp [value]

lemma value_base_next (q : P.Position) :
    P.value v (P.base q) (P.base (P.next q)) = P.segment v q := by
  rw [base_next]
  rcases q with ⟨c,i,j⟩
  fin_cases j <;> simp [base,dartStart,value,graphValue,segment]

lemma collar_ordered (h : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1)
    (q : P.Position) :
    P.value v (P.outer q) (P.base q) * P.value v (P.base q) (P.base (P.next q)) =
      P.value v (P.outer q) (P.base (P.next q)) ∧
    P.value v (P.outer q) (P.outer (P.next q)) * P.value v (P.outer (P.next q)) (P.base (P.next q)) =
      P.value v (P.outer q) (P.base (P.next q)) ∧
    P.value v (P.outer q) (P.outer (P.next q)) * P.value v (P.outer (P.next q)) (P.apex q.1) =
      P.value v (P.outer q) (P.apex q.1) := by
  refine ⟨by simp [value_outer_base,value_base_next,value_outer_nextbase],
    by simp [value_outer_next,value_outer_base,value_outer_nextbase],?_⟩
  have hc : (P.next q).1 = q.1 := rfl
  rw [value_outer_next,P.value_reverse v (P.apex q.1) (P.outer (P.next q)),
    P.value_reverse v (P.apex q.1) (P.outer q)]
  rw [← hc, value_apex_outer,hc,value_apex_outer,cornerOffset_next P v h]
  simp

lemma facet_flat (h : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1)
    (f : P.Facet) {a b c : P.Vertex} (ha : a ∈ P.facet f) (hb : b ∈ P.facet f)
    (hc : c ∈ P.facet f) : P.value v a b * P.value v b c = P.value v a c := by
  cases f with
  | inl e =>
    dsimp [facet,graphFace] at ha hb hc
    split_ifs at ha hb hc <;> exact flat_two (P.value v) (P.value_self v) (P.value_reverse v) ha hb hc
  | inr q =>
    obtain ⟨h0,h1,h2⟩ := P.collar_ordered v h q.1
    dsimp [facet,collarFace] at ha hb hc
    split_ifs at ha hb hc
    · exact flat_three (P.value v) (P.value_self v) (P.value_reverse v) h0 ha hb hc
    · exact flat_three (P.value v) (P.value_self v) (P.value_reverse v) h1 ha hb hc
    · exact flat_three (P.value v) (P.value_self v) (P.value_reverse v) h2 ha hb hc

/-- Every literal source relation gives a genuine topological voltage cover of
its finite simplicial mapping-cylinder realization. -/
def voltage (h : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1) :
    Voltage P.complex G where
  value := P.value v
  self := P.value_self v
  triangle a b c ht := by
    rcases ht.2 with hsmall|⟨f,hf⟩
    · have hab : a = b := Finset.card_le_one.mp hsmall a (by simp) b (by simp)
      have hbc : b = c := Finset.card_le_one.mp hsmall b (by simp) c (by simp)
      subst b; subst c
      simp [value_self]
    · exact P.facet_flat v h f (hf (by simp)) (hf (by simp)) (hf (by simp))

end HyperbolicObstruction.FinitePolygonModel.Data
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PolygonLiftedCochain
section
namespace OAI

/-! Oriented cochains on the literal lifted triangulation, retaining all
independent sheet labels. Negative edges use the reverse initial sheet. -/
noncomputable section

namespace HyperbolicObstruction.FinitePolygonModel.Data
variable {V E C G B : Type*} [Fintype V] [Fintype E] [Fintype C]
  [DecidableEq V] [DecidableEq E] [DecidableEq C] [Group G] [AddCommGroup B]
  (P : Data V E C) (v : E → G)
  (w : G × E → B) (diag outer apex : G → P.Position → B)

def graphCochain (g : G) : GraphVertex (V := V) (E := E) → GraphVertex (V := V) (E := E) → B
  | .inr (e,a), .inr (f,b) => if e = f ∧ a ≠ b then
      if a then w (g,e) else -w (g*(v e)⁻¹,e) else 0
  | _,_ => 0

def liftedCochain (g : G) : P.Vertex → P.Vertex → B
  | .inl a, .inl b => graphCochain v w g a b
  | .inr (.inr q), .inl b => if P.graph b = P.base (P.next q) then diag g q else 0
  | .inl a, .inr (.inr q) =>
      if P.graph a = P.base (P.next q) then -diag (g*(P.segment v q)⁻¹) q else 0
  | .inr (.inr q), .inr (.inr r) =>
      if r = P.next q then outer g q else if q = P.next r then -outer (g*(P.segment v r)⁻¹) r else 0
  | .inr (.inl c), .inr (.inr q) => if c = q.1 then apex g q else 0
  | .inr (.inr q), .inr (.inl c) => if c = q.1 then -apex (g*(P.cornerOffset v q)⁻¹) q else 0
  | _,_ => 0

omit [Fintype V] [Fintype E] [DecidableEq V] in
lemma graphCochain_reverse (g : G) (a b : GraphVertex (V := V) (E := E)) :
    graphCochain v w (g*graphValue v a b) b a = -graphCochain v w g a b := by
  rcases a with a|⟨e,a⟩ <;> rcases b with b|⟨f,b⟩ <;> simp [graphCochain,graphValue]
  by_cases he : e = f
  · subst f
    cases a <;> cases b <;> simp [signed,mul_assoc]
  · simp [he,Ne.symm he]

omit [Fintype V] [Fintype E] [Fintype C] in
lemma liftedCochain_self (g : G) (a : P.Vertex) : P.liftedCochain v w diag outer apex g a a = 0 := by
  rcases a with a|(c|q)
  · rcases a with a|⟨e,b⟩ <;> simp [liftedCochain,graphCochain]
  · rfl
  · simp [liftedCochain,Ne.symm (P.next_ne q)]

omit [Fintype V] [Fintype E] [Fintype C] in
lemma liftedCochain_reverse (g : G) (a b : P.Vertex) :
    P.liftedCochain v w diag outer apex (g*P.value v a b) b a =
      -P.liftedCochain v w diag outer apex g a b := by
  rcases a with a|(c|q) <;> rcases b with b|(d|r)
  · exact graphCochain_reverse v w g a b
  · simp [liftedCochain]
  · simp only [liftedCochain,value]
    split_ifs <;> simp
  · simp [liftedCochain]
  · simp [liftedCochain]
  · simp only [liftedCochain,value]
    split_ifs <;> simp [mul_assoc]
  · simp only [liftedCochain,value]
    split_ifs <;> simp
  · simp only [liftedCochain,value]
    split_ifs <;> simp
  · by_cases hr : r = P.next q
    · subst r
      simp [liftedCochain,value,Ne.symm (P.next_next_ne q),mul_assoc]
    · by_cases hq : q = P.next r
      · subst q
        simp [liftedCochain,value,hr]
      · simp [liftedCochain,hr,hq]

omit [Fintype V] [Fintype E] [Fintype C] in
lemma cochain_outer_base (g : G) (q : P.Position) :
    P.liftedCochain v w diag outer apex g (P.outer q) (P.base q) = 0 := by
  obtain ⟨b,hb⟩ := P.base_graph q
  have hn := P.base_ne_next q
  rw [hb] at hn ⊢
  simp [liftedCochain,hn]
omit [Fintype V] [Fintype E] [Fintype C] in
lemma cochain_outer_nextbase (g : G) (q : P.Position) :
    P.liftedCochain v w diag outer apex g (P.outer q) (P.base (P.next q)) = diag g q := by
  obtain ⟨b,hb⟩ := P.base_graph (P.next q)
  rw [hb]
  simp [liftedCochain,hb]
omit [Fintype V] [Fintype E] [Fintype C] in
lemma cochain_outer_next (g : G) (q : P.Position) :
    P.liftedCochain v w diag outer apex g (P.outer q) (P.outer (P.next q)) = outer g q := by
  simp [liftedCochain]
omit [Fintype V] [Fintype E] [Fintype C] in
lemma cochain_apex_outer (g : G) (q : P.Position) :
    P.liftedCochain v w diag outer apex g (P.apex q.1) (P.outer q) = apex g q := by
  simp [liftedCochain]
omit [Fintype V] [Fintype E] [Fintype C] in
lemma cochain_outer_apex (g : G) (q : P.Position) :
    P.liftedCochain v w diag outer apex g (P.outer q) (P.apex q.1) = -apex (g*(P.cornerOffset v q)⁻¹) q := by
  simp [liftedCochain]

end HyperbolicObstruction.FinitePolygonModel.Data
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PolygonCornerPrimitive
section
namespace OAI

section


/-! Explicit cyclic antiderivatives for the literal threefold-subdivided
polygon corners. This retains the actual constructor `Position`. -/
noncomputable section
namespace HyperbolicObstruction.FinitePolygonModel.Data
open CyclicTriangleBoundary
variable {V E C B : Type*} [AddCommGroup B]
  (P : Data V E C)

def cornerPrimitive (f : P.Position → B) (q : P.Position) : B :=
  cyclePrimitive (fun i => ∑ j : Fin 3, f ⟨q.1,(i,j)⟩) q.2.1 -
    ∑ j ∈ Finset.Iio q.2.2, f ⟨q.1,(q.2.1,j)⟩

lemma cornerPrimitive_difference (f : P.Position → B)
    (hf : ∀ c, ∑ i : Fin (P.size c), ∑ j : Fin 3, f ⟨c,(i,j)⟩ = 0)
    (q : P.Position) : P.cornerPrimitive f q - P.cornerPrimitive f (P.next q) = f q := by
  have h0 : Finset.Iio (0 : Fin 3) = ∅ := by decide
  have h1 : Finset.Iio (1 : Fin 3) = {0} := by decide
  have h2 : Finset.Iio (2 : Fin 3) = {0,1} := by decide
  rcases q with ⟨c,i,j⟩
  fin_cases j
  · simp [cornerPrimitive,next,Fin.sum_univ_succ,h0,h1]
  · simp [cornerPrimitive,next,Fin.sum_univ_succ,h1,h2]
  · have hh := cyclePrimitive_difference (fun i => ∑ j : Fin 3, f ⟨c,(i,j)⟩) (hf c) i
    simp only [cornerPrimitive]
    change (cyclePrimitive _ i - ∑ j ∈ Finset.Iio (2 : Fin 3), f ⟨c,(i,j)⟩) -
      (cyclePrimitive _ (finRotate (P.size c) i) - ∑ j ∈ Finset.Iio (0 : Fin 3), f ⟨c,(finRotate (P.size c) i,j)⟩) = f ⟨c,(i,2)⟩
    rw [h2,h0,Finset.sum_empty,sub_zero,Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    calc _ = (cyclePrimitive (fun i => ∑ j : Fin 3, f ⟨c,(i,j)⟩) i -
        cyclePrimitive (fun i => ∑ j : Fin 3, f ⟨c,(i,j)⟩) (finRotate (P.size c) i)) -
        (f ⟨c,(i,0)⟩ + f ⟨c,(i,1)⟩) := by abel
      _ = _ := by
        rw [hh]
        simp only [Fin.sum_univ_three]
        abel

end HyperbolicObstruction.FinitePolygonModel.Data
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PolygonTriangleCochains
section
namespace OAI

/-! Cochain extension with literal initial-sheet coordinates for every collar
triangle. Its only algebraic input is the precise polygon boundary equation. -/
noncomputable section

namespace HyperbolicObstruction.FinitePolygonModel.Data
variable {V E C G B : Type*}
  [DecidableEq V] [DecidableEq E] [DecidableEq C] [Group G] [AddCommGroup B]
  (P : Data V E C) (v : E → G) (w : G × E → B)

def signedCochain (g : G) (e : E × Bool) : B :=
  if e.2 then w (g,e.1) else -w (g*(v e.1)⁻¹,e.1)
def segmentCochain (g : G) (q : P.Position) : B :=
  if q.2.2.val = 1 then signedCochain v w g (P.side q.1 q.2.1) else 0

lemma cochain_base_next (diag outer apex : G → P.Position → B) (g : G) (q : P.Position) :
    P.liftedCochain v w diag outer apex g (P.base q) (P.base (P.next q)) = P.segmentCochain v w g q := by
  rw [P.base_next]
  rcases q with ⟨c,i,j⟩
  fin_cases j <;> cases hb : (P.side c i).2 <;>
    simp [base,dartStart,liftedCochain,graphCochain,segmentCochain,signedCochain,hb]

variable (T : G → P.Position → Fin 3 → B)
def triangleWeight (g : G) (q : P.Position) : B := T g q 0 - T g q 1 + T g q 2

def correctionDiagonal (g : G) (q : P.Position) : B := P.segmentCochain v w g q - T g q 0
def correctionOuter (g : G) (q : P.Position) : B := P.correctionDiagonal v w T g q + T g q 1
def correctionIncrement (d : G) (q : P.Position) : B :=
  P.triangleWeight T (d*P.cornerOffset v q) q - P.segmentCochain v w (d*P.cornerOffset v q) q

def correctionApex (d : G) (q : P.Position) : B := P.cornerPrimitive (P.correctionIncrement v w T d) q

def triangleCochain (g : G) (a b : P.Vertex) : B := P.liftedCochain v w
  (P.correctionDiagonal v w T) (P.correctionOuter v w T) (P.correctionApex v w T) g a b

variable (hc : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1)
variable (hw : ∀ d c, (∑ i : Fin (P.size c),
    signedCochain v w (d*((List.ofFn (fun i => signed v (P.side c i))).take i.val).prod) (P.side c i)) =
    ∑ i : Fin (P.size c), ∑ j : Fin 3,
      P.triangleWeight T (d*P.cornerOffset v ⟨c,(i,j)⟩) ⟨c,(i,j)⟩)

omit [DecidableEq V] [DecidableEq E] [DecidableEq C] in
include hw in
lemma correctionIncrement_sum (d : G) (c : C) :
    ∑ i : Fin (P.size c), ∑ j : Fin 3, P.correctionIncrement v w T d ⟨c,(i,j)⟩ = 0 := by
  simp only [correctionIncrement,Finset.sum_sub_distrib]
  rw [←hw d c]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro i hi
  simp [Fin.sum_univ_three,segmentCochain,cornerOffset]

omit [DecidableEq V] [DecidableEq E] [DecidableEq C] in
include hc hw in
lemma correctionApex_difference (g : G) (q : P.Position) :
    P.correctionApex v w T (g*(P.cornerOffset v q)⁻¹) q -
      P.correctionApex v w T ((g*P.segment v q)*(P.cornerOffset v (P.next q))⁻¹) (P.next q) =
      P.triangleWeight T g q - P.segmentCochain v w g q := by
  have he : (g*P.segment v q)*(P.cornerOffset v (P.next q))⁻¹ = g*(P.cornerOffset v q)⁻¹ := by
    rw [P.cornerOffset_next v hc]
    group
  rw [he,correctionApex,correctionApex,P.cornerPrimitive_difference _
    (P.correctionIncrement_sum v w T hw (g*(P.cornerOffset v q)⁻¹))]
  simp [correctionIncrement,mul_assoc]

include hc hw in
/-- Values on the three LITERAL oriented triangle boundaries. The second
collar orientation uses a plus rather than silently sharing the polygon sign. -/
theorem triangleCochain_coboundary (g : G) (q : P.Position) :
    (P.triangleCochain v w T g (P.outer q) (P.base q) +
      P.triangleCochain v w T (g*P.value v (P.outer q) (P.base q)) (P.base q) (P.base (P.next q)) -
      P.triangleCochain v w T g (P.outer q) (P.base (P.next q)) = T g q 0) ∧
    (P.triangleCochain v w T g (P.outer q) (P.outer (P.next q)) +
      P.triangleCochain v w T (g*P.value v (P.outer q) (P.outer (P.next q))) (P.outer (P.next q)) (P.base (P.next q)) -
      P.triangleCochain v w T g (P.outer q) (P.base (P.next q)) = T g q 1) ∧
    (P.triangleCochain v w T g (P.outer q) (P.outer (P.next q)) +
      P.triangleCochain v w T (g*P.value v (P.outer q) (P.outer (P.next q))) (P.outer (P.next q)) (P.apex q.1) -
      P.triangleCochain v w T g (P.outer q) (P.apex q.1) = T g q 2) := by
  simp only [triangleCochain,P.cochain_outer_base,P.cochain_base_next,P.cochain_outer_nextbase,
    P.cochain_outer_next,P.value_outer_base,P.value_outer_next,mul_one,zero_add,add_zero]
  constructor
  · unfold correctionDiagonal; abel
  constructor
  · unfold correctionOuter; abel
  · have hn : (P.next q).1 = q.1 := rfl
    rw [←hn,P.cochain_outer_apex,hn,P.cochain_outer_apex]
    have hh := P.correctionApex_difference v w T hc hw g q
    rw [←sub_eq_add_neg,sub_neg_eq_add]
    calc _ = P.correctionOuter v w T g q +
        (P.correctionApex v w T (g*(P.cornerOffset v q)⁻¹) q -
          P.correctionApex v w T ((g*P.segment v q)*(P.cornerOffset v (P.next q))⁻¹) (P.next q)) := by abel
      _ = T g q 2 := by rw [hh]; unfold correctionOuter correctionDiagonal triangleWeight; abel

end HyperbolicObstruction.FinitePolygonModel.Data
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SquareBoundaryExtension
section
namespace OAI

/-! Four actual edge homotopies extend a square homotopy, with their literal
boundary formulas retained. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.SquareBoundaryExtension
attribute [local instance] Classical.propDecidable
variable {X : Type*} [TopologicalSpace X]

def endpoint (b : Bool) : I := if b then 1 else 0
def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

def face (q : Fin 2 × Bool) : Set (I × Cube.boundary (Fin 2)) :=
  {tx | tx.2.val q.1 = endpoint q.2}

lemma face_closed (q : Fin 2 × Bool) : IsClosed (face q) :=
  isClosed_eq ((continuous_apply q.1).comp (continuous_subtype_val.comp continuous_snd))
    continuous_const
lemma face_cover : ⋃ q, face q = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro ⟨t,z⟩
  obtain ⟨i,hi|hi⟩ := z.property
  · exact Set.mem_iUnion.mpr ⟨(i,false),hi⟩
  · exact Set.mem_iUnion.mpr ⟨(i,true),hi⟩

structure Data where
  side : (Fin 2 × Bool) → C(I × I,X)
  corner : ∀ t b c, side (0,b) (t,endpoint c) = side (1,c) (t,endpoint b)

namespace Data
variable (D : Data (X := X))

def onFace (q : Fin 2 × Bool) : C(face q,X) where
  toFun tx := D.side q (tx.val.1,tx.val.2.val (other q.1))
  continuous_toFun := (D.side q).continuous.comp
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_apply (other q.1)).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))

lemma agree : ∀ i j x (hi : x ∈ face i) (hj : x ∈ face j),
    D.onFace i ⟨x,hi⟩ = D.onFace j ⟨x,hj⟩ := by
  rintro ⟨i,b⟩ ⟨j,c⟩ ⟨t,z⟩ hi hj
  change z.val i = endpoint b at hi
  change z.val j = endpoint c at hj
  change D.side (i,b) (t,z.val (other i)) = D.side (j,c) (t,z.val (other j))
  by_cases hij : i = j
  · subst j
    have hbc : b = c := by
      cases b <;> cases c <;> simp_all [endpoint]
    subst c
    rfl
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change D.side (0,b) (t,z.val 1) = D.side (1,c) (t,z.val 0)
      change z.val 0 = endpoint b at hi
      change z.val 1 = endpoint c at hj
      rw [hi,hj]
      exact D.corner t b c
    · change D.side (1,b) (t,z.val 0) = D.side (0,c) (t,z.val 1)
      change z.val 1 = endpoint b at hi
      change z.val 0 = endpoint c at hj
      rw [hi,hj]
      exact (D.corner t c b).symm
    · exact (hij rfl).elim

def boundary : C(I × Cube.boundary (Fin 2),X) :=
  ClosedCoverGluing.glue face D.onFace D.agree face_cover face_closed (locallyFinite_of_finite _)

lemma boundary_eq (q : Fin 2 × Bool) (t : I) (z : Cube.boundary (Fin 2))
    (hz : z.val q.1 = endpoint q.2) :
    D.boundary (t,z) = D.side q (t,z.val (other q.1)) :=
  ClosedCoverGluing.glue_eq _ _ _ _ _ _ q (t,z) hz

variable (f : C(Fin 2 → I,X))
  (hf : ∀ q (z : Fin 2 → I), z q.1 = endpoint q.2 →
    D.side q (0,z (other q.1)) = f z)

include hf in
lemma boundary_initial (z : Cube.boundary (Fin 2)) : D.boundary (0,z) = f z := by
  obtain ⟨i,hi|hi⟩ := z.property
  · rw [D.boundary_eq (i,false) 0 z hi]
    exact hf (i,false) z hi
  · rw [D.boundary_eq (i,true) 0 z hi]
    exact hf (i,true) z hi

/-- The complete square prism is extended, not merely its boundary class. -/
def extend : C(I × (Fin 2 → I),X) :=
  CubicalHomotopyExtension.extend f D.boundary (D.boundary_initial f hf)

lemma extend_initial (z : Fin 2 → I) : D.extend f hf (0,z) = f z :=
  CubicalHomotopyExtension.extend_bottom _ _ _ z
lemma extend_edge (q : Fin 2 × Bool) (t : I) (z : Fin 2 → I)
    (hz : z q.1 = endpoint q.2) :
    D.extend f hf (t,z) = D.side q (t,z (other q.1)) := by
  have hb : z ∈ Cube.boundary (Fin 2) := by
    refine ⟨q.1,?_⟩
    cases q.2 <;> simp_all [endpoint]
  exact (CubicalHomotopyExtension.extend_side _ _ _ t ⟨z,hb⟩).trans (D.boundary_eq q t ⟨z,hb⟩ hz)

end Data
end HyperbolicObstruction.SquareBoundaryExtension
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.TriangleHomotopyExtension
section
namespace OAI

/-! Exact homotopy extension on a genuine closed triangle, retaining all
three side tracks and collapsing the fourth square side throughout. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.TriangleHomotopyExtension
open TriangleSquare SquareBoundaryExtension
variable {X : Type*} [TopologicalSpace X]

def pairCube : C((Fin 2 → I),I × I) := ⟨Homeomorph.finTwoArrow,Homeomorph.finTwoArrow.continuous⟩
def cubePair : C(I × I,(Fin 2 → I)) := ⟨Homeomorph.finTwoArrow.symm,Homeomorph.finTwoArrow.symm.continuous⟩

variable (f : C(Triangle,X)) (D : Data (X := X))
  (hf : ∀ q (z : Fin 2 → I), z q.1 = endpoint q.2 →
    D.side q (0,z (other q.1)) = f (quotient (pairCube z)))
  (ht : ∀ t s, D.side (1,true) (t,s) = D.side (1,true) (t,0))

def square : C(I × (I × I),X) :=
  (D.extend (f.comp (quotient.comp pairCube)) hf).comp
    ((ContinuousMap.id I).prodMap cubePair)

lemma square_edge (q : Fin 2 × Bool) (t : I) (z : I × I)
    (hz : cubePair z q.1 = endpoint q.2) :
    square f D hf (t,z) = D.side q (t,cubePair z (other q.1)) :=
  D.extend_edge _ hf q t (cubePair z) hz

lemma square_initial (z : I × I) : square f D hf (0,z) = f (quotient z) := by
  change D.extend _ hf (0,cubePair z) = _
  rw [D.extend_initial]
  rfl

lemma square_top (t s : I) : square f D hf (t,(s,1)) = D.side (1,true) (t,s) :=
  square_edge f D hf (1,true) t (s,1) rfl

include ht in
lemma square_top_const (t s : I) : square f D hf (t,(s,1)) = square f D hf (t,(0,1)) := by
  rw [square_top,square_top,ht]

def extend : C(I × Triangle,X) := TriangleSquare.descend (square f D hf) (square_top_const f D hf ht)

lemma extend_square (t : I) (z : I × I) : extend f D hf ht (t,quotient z) = square f D hf (t,z) :=
  TriangleSquare.descend_quotient _ _ t z

lemma extend_initial (z : Triangle) : extend f D hf ht (0,z) = f z := by
  obtain ⟨z,rfl⟩ := quotient_surjective z
  rw [extend_square,square_initial]
lemma extend_bottom (t s : I) : extend f D hf ht (t,quotient (s,0)) = D.side (1,false) (t,s) := by
  rw [extend_square]
  exact square_edge f D hf (1,false) t (s,0) rfl
lemma extend_left (t s : I) : extend f D hf ht (t,quotient (0,s)) = D.side (0,false) (t,s) := by
  rw [extend_square]
  exact square_edge f D hf (0,false) t (0,s) rfl
lemma extend_right (t s : I) : extend f D hf ht (t,quotient (1,s)) = D.side (0,true) (t,s) := by
  rw [extend_square]
  exact square_edge f D hf (0,true) t (1,s) rfl
lemma extend_top (t s : I) : extend f D hf ht (t,quotient (s,1)) = D.side (1,true) (t,s) := by
  rw [extend_square,square_top]

end HyperbolicObstruction.TriangleHomotopyExtension
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.BasedTriangleContraction
section
namespace OAI

/-! The actual triangular pi2 obstruction has a literal contracting prism
when the three oriented edge corrections have the prescribed coboundary. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.BasedTriangleContraction
open TriangleSquare HSpacePathObstruction
variable {X : Type*} [TopologicalSpace X] (b : X)
local notation "e" => Path.refl b
variable (f : C(Triangle,X))
  (hb : ∀ s, f (quotient (s,0)) = b)
  (hl : ∀ s, f (quotient (0,s)) = b)
  (hr : ∀ s, f (quotient (1,s)) = b)

include hr in
lemma top_const (s : I) : f (quotient (s,1)) = b := by
  rw [quotient_one,←quotient_one (1 : I)]
  exact hr 1

def theta : FundamentalGroup (Path b b) e :=
  BasedSquareContraction.faceObstruction b (p:=e) (q:=e) (r:=e) (s:=e) (f.comp quotient) hb hl hr (top_const b f hr)
    (Path.refl e) (Path.refl e) (Path.refl e) (Path.refl e)

variable (u01 u02 u12 : Path (Path.refl b) (Path.refl b))
  (hu : loopClass u02 * theta b f hb hl hr = loopClass u01 * loopClass u12)

lemma corrected_zero (hu : loopClass u02 * theta b f hb hl hr = loopClass u01 * loopClass u12) :
    BasedSquareContraction.faceObstruction b (p:=e) (q:=e) (r:=e) (s:=e) (f.comp quotient) hb hl hr (top_const b f hr)
      ((Path.refl e).trans u01) ((Path.refl e).trans u02)
      ((Path.refl e).trans u12) ((Path.refl e).trans (Path.refl e)) = 1 := by
  unfold BasedSquareContraction.faceObstruction
  rw [correction]
  have he : loopClass (Path.refl e) = 1 := rfl
  rw [he,mul_one]
  change (loopClass u02 * theta b f hb hl hr) * (loopClass u01 * loopClass u12)⁻¹ = 1
  rw [hu,mul_inv_cancel]

def square : C(I × (I × I),X) :=
  BasedSquareContraction.contraction b (p:=e) (q:=e) (r:=e) (s:=e) (f.comp quotient) hb hl hr (top_const b f hr)
    ((Path.refl e).trans u01) ((Path.refl e).trans u02)
    ((Path.refl e).trans u12) ((Path.refl e).trans (Path.refl e))
    (corrected_zero b f hb hl hr u01 u02 u12 hu)

lemma square_top (t s : I) : square b f hb hl hr u01 u02 u12 hu (t,(s,1)) = b := by
  calc
    _ = ((Path.refl e).trans (Path.refl e)) t s :=
      BasedSquareContraction.contraction_top b (p := e) (q := e) (r := e) (s := e)
        (f.comp quotient) hb hl hr (top_const b f hr)
        ((Path.refl e).trans u01) ((Path.refl e).trans u02)
        ((Path.refl e).trans u12) ((Path.refl e).trans (Path.refl e))
        (corrected_zero b f hb hl hr u01 u02 u12 hu) t s
    _ = b := congrArg (fun p : Path e e => p t s) Path.refl_trans_refl

def contraction : C(I × Triangle,X) := TriangleSquare.descend
  (square b f hb hl hr u01 u02 u12 hu)
  (fun t s => (square_top b f hb hl hr u01 u02 u12 hu t s).trans
    (square_top b f hb hl hr u01 u02 u12 hu t 0).symm)

lemma contraction_initial (z : Triangle) : contraction b f hb hl hr u01 u02 u12 hu (0,z) = f z := by
  obtain ⟨z,rfl⟩ := quotient_surjective z
  unfold contraction
  rw [TriangleSquare.descend_quotient]
  exact BasedSquareContraction.contraction_initial _ _ _ _ _ _ _ _ _ _ _ z
lemma contraction_final (z : Triangle) : contraction b f hb hl hr u01 u02 u12 hu (1,z) = b := by
  obtain ⟨z,rfl⟩ := quotient_surjective z
  unfold contraction
  rw [TriangleSquare.descend_quotient]
  exact BasedSquareContraction.contraction_final _ _ _ _ _ _ _ _ _ _ _ z
lemma contraction_bottom (t s : I) :
    contraction b f hb hl hr u01 u02 u12 hu (t,quotient (s,0)) = ((Path.refl e).trans u01) t s := by
  unfold contraction
  rw [TriangleSquare.descend_quotient]
  exact BasedSquareContraction.contraction_bottom _ _ _ _ _ _ _ _ _ _ _ t s
lemma contraction_left (t s : I) :
    contraction b f hb hl hr u01 u02 u12 hu (t,quotient (0,s)) = ((Path.refl e).trans u02) t s := by
  unfold contraction
  rw [TriangleSquare.descend_quotient]
  exact BasedSquareContraction.contraction_left _ _ _ _ _ _ _ _ _ _ _ t s
lemma contraction_right (t s : I) :
    contraction b f hb hl hr u01 u02 u12 hu (t,quotient (1,s)) = ((Path.refl e).trans u12) t s := by
  unfold contraction
  rw [TriangleSquare.descend_quotient]
  exact BasedSquareContraction.contraction_right _ _ _ _ _ _ _ _ _ _ _ t s

end HyperbolicObstruction.BasedTriangleContraction
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.LoopSpaceReversal
section
namespace OAI

/-! Reversing the spatial coordinate of an actual two-loop negates its genuine
fundamental class in the compact-open loop space. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.LoopSpaceReversal
variable {X : Type*} [TopologicalSpace X] (b : X)
local notation "e" => (Path.refl b)
local notation "Q" => Path.Homotopic.Quotient.mk

def reverse (u : Path e e) : Path e e :=
  (u.map Path.continuous_symm).cast Path.refl_symm.symm Path.refl_symm.symm

@[simp] lemma reverse_apply (u : Path e e) (t s : I) : reverse b u t s = u t (unitInterval.symm s) := rfl

/-- The cancellation homotopy is continuous jointly in both parameters and
in the loop itself. -/
def cancel (u : Path e e) : (Path.refl e).Homotopy
    (HSpaceFundamental.combinePath u (reverse b u)) where
  toFun tx := (Path.Homotopy.reflTransSymm (u tx.2)).eval tx.1
  continuous_toFun := Path.continuous_uncurry_iff.mp (by
    change Continuous (fun z : (I × I) × I =>
      u z.1.2 ⟨Path.Homotopy.reflTransSymmAux (z.1.1,z.2),
        Path.Homotopy.reflTransSymmAux_mem_I (z.1.1,z.2)⟩)
    exact (Path.continuous_uncurry_iff.mpr u.continuous).comp
      ((continuous_snd.comp continuous_fst).prodMk
        ((Path.Homotopy.continuous_reflTransSymmAux.comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).subtype_mk _)))
  map_zero_left := by intro t; ext s; simp [Path.Homotopy.reflTransSymm]
  map_one_left := by
    intro t
    change (Path.Homotopy.reflTransSymm (u t)).eval 1 = _
    rw [Path.Homotopy.eval_one]
    rfl
  prop' := by
    intro t s hs
    rcases hs with hs|hs
    · subst s; ext r; simp [Path.Homotopy.reflTransSymm]; rfl
    · simp only [Set.mem_singleton_iff] at hs
      subst s; ext r; simp [Path.Homotopy.reflTransSymm]; rfl

lemma reverse_class (u : Path e e) :
    HSpacePathObstruction.loopClass (reverse b u) = (HSpacePathObstruction.loopClass u)⁻¹ := by
  have hh := Path.Homotopic.Quotient.eq.mpr (Nonempty.intro (cancel b u))
  have hz : HSpacePathObstruction.loopClass u * HSpacePathObstruction.loopClass (reverse b u) = 1 := by
    rw [←HSpacePathObstruction.loopClass_combine]
    apply CategoryTheory.End.ext
    exact hh.symm
  exact eq_inv_of_mul_eq_one_right hz

end HyperbolicObstruction.LoopSpaceReversal
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SeparatorGrouping
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Convert the connected-remainder formulation into the literal three
regions required by the recursive partition theorem. -/
theorem label_of_component_separator (G : SimpleGraph V) (U S : Finset V)
    (hSU : S ⊆ U)
    (hsep : ∀ W : Finset V, W ⊆ U → Disjoint W S →
      (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card) :
    ∃ t : V → Fin 3, region U t 0 = S ∧
      3*(region U t 1).card ≤ 2*U.card ∧
      3*(region U t 2).card ≤ 2*U.card ∧
      ∀ x ∈ region U t 1, ∀ y ∈ region U t 2, ¬G.Adj x y := by
  classical
  let R := U \ S
  let H := G.induce (R : Set V)
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let color : V → Option H.ConnectedComponent := fun v =>
    if hv : v ∈ R then some (H.connectedComponentMk ⟨v,hv⟩) else none
  have hcolor (v : V) (hv : v ∈ R) : color v = some (H.connectedComponentMk ⟨v,hv⟩) :=
    dite_eq_left hv
  let fiber := fun i => R.filter (fun v => color v = i)
  have htotal : ∑ i, (fiber i).card ≤ U.card := by
    have he := Finset.sum_card_fiberwise_eq_card_filter R
      (Finset.univ : Finset (Option H.ConnectedComponent)) color
    simp only [Finset.mem_univ,Finset.filter_true] at he
    exact he.le.trans (Finset.card_le_card Finset.sdiff_subset)
  have hblock : ∀ i, 2*(fiber i).card ≤ U.card := by
    intro i
    have hsub : fiber i ⊆ U := (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have hdisj : Disjoint (fiber i) S := by
      apply Finset.disjoint_left.mpr
      intro v hv hvs
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 hvs
    cases i with
    | none =>
      have he : fiber none = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        have hvR := (Finset.mem_filter.mp hv).1
        have hn := (Finset.mem_filter.mp hv).2
        rw [hcolor v hvR] at hn
        cases hn
      simp [he]
    | some c =>
      apply hsep _ hsub hdisj
      let g : c.toSimpleGraph →g G.induce (fiber (some c) : Set V) := {
        toFun := fun v => ⟨v.val.val,Finset.mem_filter.mpr ⟨v.val.property,by
          rw [hcolor _ v.val.property]
          exact congrArg some v.property⟩⟩
        map_rel' := fun h => h }
      apply c.connected_toSimpleGraph.preconnected.map g
      intro v
      have hvR := (Finset.mem_filter.mp v.property).1
      have hvC := (Finset.mem_filter.mp v.property).2
      rw [hcolor v.val hvR] at hvC
      exact ⟨⟨⟨v.val,hvR⟩,Option.some.inj hvC⟩,Subtype.ext rfl⟩
  obtain ⟨A,hA,hAc⟩ := balanced_grouping (fun i => (fiber i).card) U.card htotal hblock
  let t : V → Fin 3 := fun v => if v ∈ S then 0 else if color v ∈ A then 1 else 2
  have hzero : region U t 0 = S := by
    ext v
    simp only [mem_region,t]
    by_cases hs : v ∈ S
    · simp [hs,hSU hs]
    · by_cases hc : color v ∈ A <;> simp [hs,hc]
  have hone : region U t 1 = R.filter (fun v => color v ∈ A) := by
    ext v
    simp only [mem_region,Finset.mem_filter,Finset.mem_sdiff,t,R]
    by_cases hs : v ∈ S <;> by_cases hc : color v ∈ A <;> simp [hs,hc]
  have htwo : region U t 2 = R.filter (fun v => color v ∈ Aᶜ) := by
    ext v
    simp only [mem_region,Finset.mem_filter,Finset.mem_sdiff,t,R,Finset.mem_compl]
    by_cases hs : v ∈ S <;> by_cases hc : color v ∈ A <;> simp [hs,hc]
  have hcardA := Finset.sum_card_fiberwise_eq_card_filter R A color
  have hcardAc := Finset.sum_card_fiberwise_eq_card_filter R Aᶜ color
  refine ⟨t,hzero,?_,?_,?_⟩
  · rw [hone,← hcardA]
    exact hA
  · rw [htwo,← hcardAc]
    exact hAc
  · intro x hx y hy hadj
    rw [hone] at hx
    rw [htwo] at hy
    obtain ⟨hxR,hxA⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyR,hyA⟩ := Finset.mem_filter.mp hy
    have he : color x = color y := by
      rw [hcolor x hxR,hcolor y hyR]
      exact congrArg some (ConnectedComponent.sound (show H.Reachable ⟨x,hxR⟩ ⟨y,hyR⟩ from
        (show H.Adj ⟨x,hxR⟩ ⟨y,hyR⟩ from hadj).reachable))
    rw [← he] at hyA
    exact Finset.mem_compl.mp hyA hxA

/-- A uniform sqrt component-separator theorem supplies the exact recursive
separator interface, with no factor depending on the carrier or graph. -/
theorem balanced_separators_of_component_separators (G : SimpleGraph V) (c : ℕ)
    (h : ∀ U : Finset V, ∃ S : Finset V, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
      ∀ W : Finset V, W ⊆ U → Disjoint W S →
        (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card) :
    HasBalancedSeparators G c := by
  intro U
  obtain ⟨S,hSU,hSc,hsep⟩ := h U
  obtain ⟨t,ht,h1,h2,hno⟩ := label_of_component_separator G U S hSU hsep
  refine ⟨t,?_,h1,h2,hno⟩
  rw [ht]
  have hroot : (Nat.sqrt U.card : ℝ) ≤ Real.sqrt U.card := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    have hh := Nat.sqrt_le U.card
    norm_cast
    simpa only [pow_two] using hh
  have hh : (S.card : ℝ) ≤ (c : ℝ)*(Nat.sqrt U.card : ℝ) := by exact_mod_cast hSc
  exact hh.trans (mul_le_mul_of_nonneg_left hroot (by positivity))

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConeData
section
namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
namespace HyperbolicObstruction
open Filter Topology

namespace TangentCone
variable {X : Type*} [MetricSpace X] (h : CATZero X) (o : X)

/-- The constructed completed tangent cone is CAT(0). -/
theorem catZero : CATZero (TangentCone h o) :=
  catZero_of_midpoints (coneMid h o) (coneMid_left h o) (coneMid_cn h o)

end TangentCone
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace ConeData
variable {X : Type*} [MetricSpace X] (T : ConeData X)

/-- Two-vector affine combinations in a metric cone agree with its metric
segments; associativity has not been assumed. -/
theorem segment_eq_add_scale (h : CATZero X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    CATZero.segment h x y t = T.add h (T.scale (1 - t) x) (T.scale t y) := by
  let z := T.add h (T.scale (1 - t) x) (T.scale t y)
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hn := T.normSq_add h (T.scale (1 - t) x) (T.scale t y)
  rw [T.normSq_scale ht', T.normSq_scale ht.1, T.pairing_scale ht' ht.1] at hn
  have hpx := T.pairing_add h x (T.scale (1 - t) x) (T.scale t y)
  rw [T.pairing_scale_right ht', T.pairing_scale_right ht.1, T.pairing_self] at hpx
  have hpy := T.pairing_add h y (T.scale (1 - t) x) (T.scale t y)
  rw [T.pairing_scale_right ht', T.pairing_scale_right ht.1, T.pairing_self,
    T.pairing_comm y x] at hpy
  have hxz := T.dist_sq x z
  have hyz := T.dist_sq y z
  have hxy := T.dist_sq x y
  change T.normSq z = _ at hn
  change _ ≤ T.pairing x z at hpx
  change _ ≤ T.pairing y z at hpy
  have hx : dist x z ≤ t * dist x y := by
    nlinarith [mul_nonneg ht.1 (dist_nonneg (x := x) (y := y)),
      dist_nonneg (x := x) (y := z)]
  have hy : dist z y ≤ (1 - t) * dist x y := by
    rw [dist_comm]
    nlinarith [mul_nonneg ht' (dist_nonneg (x := x) (y := y)),
      dist_nonneg (x := y) (y := z)]
  have htri := dist_triangle x z y
  symm
  exact CATZero.eq_segment_of_dist h ht (by linarith) (by linarith)

theorem parallel_scale {c d x : X} (hx : T.Parallel c d x) {r : ℝ} (hr : 0 ≤ r) :
    T.Parallel c d (T.scale r x) := by
  unfold Parallel at hx ⊢
  rw [T.pairing_scale_right hr, T.pairing_scale_right hr]
  nlinarith

/-- Distance between opposite translations of one point in the parallel set. -/
theorem dist_opposite_translates_sq (h : CATZero X) {c d x : X}
    (hop : T.Opposite c d) (hx : T.Parallel c d x) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (T.translate h c r x) (T.translate h d s x) ^ 2 =
      (r + s) ^ 2 * T.normSq c := by
  have hpx := T.parallel_translate h hop hx hr
  have hp := T.pairing_translate h hop.symm hpx.symm hx.symm hs
  rw [T.pairing_comm (T.translate h c r x) x, T.pairing_translate_base h c x hr] at hp
  have ha := T.pairing_translate_axis h c x hr
  unfold Parallel at hx hpx
  rw [T.dist_sq, T.normSq_translate h c x hr, T.normSq_translate h d x hs, hp, ← hop.1]
  nlinarith

theorem dist_opposite_segments_sq (h : CATZero X) {c d x : X}
    (hop : T.Opposite c d) (hx : T.Parallel c d x) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (CATZero.segment h x c t) (CATZero.segment h x d t) ^ 2 = t ^ 2 * dist c d ^ 2 := by
  rw [T.segment_eq_add_scale h x c ht, T.segment_eq_add_scale h x d ht]
  change dist (T.translate h c t (T.scale (1 - t) x))
    (T.translate h d t (T.scale (1 - t) x)) ^ 2 = _
  rw [T.dist_opposite_translates_sq h hop (T.parallel_scale hx (sub_nonneg.mpr ht.2)) ht.1 ht.1,
    T.dist_sq c d, hop.2, ← hop.1]
  ring

end ConeData

namespace CATZero
variable {X : Type*} [MetricSpace X]

/-- Restricting a chosen CAT(0) segment gives the chosen segment, including
reversed subsegments. -/
theorem segment_between (h : CATZero X) (x y : X) {s u t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    segment h (segment h x y s) (segment h x y u) t =
      segment h x y ((1 - t) * s + t * u) := by
  have hm : (1 - t) * s + t * u ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hs.1) (mul_nonneg ht.1 hu.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs.2),
        mul_nonneg ht.1 (sub_nonneg.mpr hu.2)]
  symm
  apply eq_segment_of_dist h ht
  · rw [(segment_spec h x y).2.2 s hs _ hm, (segment_spec h x y).2.2 s hs u hu]
    rw [show s - ((1 - t) * s + t * u) = t * (s - u) by ring, abs_mul,
      abs_of_nonneg ht.1]
    ring
  · rw [(segment_spec h x y).2.2 _ hm u hu, (segment_spec h x y).2.2 s hs u hu]
    rw [show (1 - t) * s + t * u - u = (1 - t) * (s - u) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]
    ring

/-- A nonexpanding map that preserves one endpoint distance preserves the
whole parametrized segment between those endpoints. -/
theorem map_segment_of_dist {Y : Type*} [MetricSpace Y] (hX : CATZero X) (hY : CATZero Y)
    (f : X → Y) (hf : ∀ a b, dist (f a) (f b) ≤ dist a b)
    (x y : X) (hxy : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f (segment hX x y t) = segment hY (f x) (f y) t := by
  have hx := hf x (segment hX x y t)
  have hy := hf (segment hX x y t) y
  rw [segment_left hX x y ht, ← hxy] at hx
  rw [segment_right hX x y ht, ← hxy] at hy
  have htri := dist_triangle (f x) (f (segment hX x y t)) (f y)
  exact eq_segment_of_dist hY ht (by linarith) (by linarith)

end CATZero
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open Filter Topology UniformSpace
namespace TangentCone
variable {X : Type*} [MetricSpace X] (h : CATZero X)

/-- The log based at any point of a segment is distance preserving on that
segment, including pairs lying on opposite sides of the basepoint. -/
theorem log_dist_on_segment (x y : X) {v s u : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    dist (log h (CATZero.segment h x y v) (CATZero.segment h x y s))
      (log h (CATZero.segment h x y v) (CATZero.segment h x y u)) =
        dist (CATZero.segment h x y s) (CATZero.segment h x y u) := by
  rw [log, log, Completion.dist_eq, TangentRay.dist_def]
  change CATZero.tangentDist h (CATZero.segment h x y v)
    (CATZero.segment h x y s) (CATZero.segment h x y u) 1 1 = _
  apply tendsto_nhds_unique (CATZero.tangentDist_tendsto h (CATZero.segment h x y v)
    (CATZero.segment h x y s) (CATZero.segment h x y u) (by norm_num) (by norm_num))
  apply tendsto_const_nhds.congr'
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from eventually_mem_nhdsWithin,
    ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht0 ht1
  rw [mul_one, CATZero.segment_between h x y hv hs ⟨ht0.le, ht1⟩,
    CATZero.segment_between h x y hv hu ⟨ht0.le, ht1⟩]
  have hv' (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
      (1 - t) * v + t * a ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hv.1) (mul_nonneg ht0.le ha.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hv.2),
        mul_nonneg ht0.le (sub_nonneg.mpr ha.2)]
  rw [(CATZero.segment_spec h x y).2.2 _ (hv' s hs) _ (hv' u hu),
    (CATZero.segment_spec h x y).2.2 s hs u hu,
    show (1 - t) * v + t * s - ((1 - t) * v + t * u) = t * (s - u) by ring,
    abs_mul, abs_of_pos ht0]
  field_simp

theorem log_dist_mid_endpoints (x y : X) :
    dist (log h (CATZero.mid h x y) x) (log h (CATZero.mid h x y) y) = dist x y := by
  have he := log_dist_on_segment h x y
    (v := 1 / 2) (s := 0) (u := 1) (by norm_num) (by norm_num) (by norm_num)
  change dist (log h (CATZero.mid h x y) (CATZero.segment h x y 0))
    (log h (CATZero.mid h x y) (CATZero.segment h x y 1)) =
      dist (CATZero.segment h x y 0) (CATZero.segment h x y 1) at he
  rw [(CATZero.segment_spec h x y).1, (CATZero.segment_spec h x y).2.1] at he
  exact he

theorem opposite_mid_logs (x y : X) :
    (coneData h (CATZero.mid h x y)).Opposite
      (log h (CATZero.mid h x y) x) (log h (CATZero.mid h x y) y) := by
  constructor
  · rw [normSq_log, normSq_log, CATZero.dist_mid_right,
      dist_comm (CATZero.mid h x y) x, CATZero.dist_left_mid]
  · unfold ConeData.pairing
    rw [normSq_log, normSq_log, log_dist_mid_endpoints, CATZero.dist_mid_right,
      dist_comm (CATZero.mid h x y) x, CATZero.dist_left_mid]
    ring

theorem pairing_log_ge (o x y : X) :
    (dist o x ^ 2 + dist o y ^ 2 - dist x y ^ 2) / 2 ≤
      (coneData h o).pairing (log h o x) (log h o y) := by
  have hd := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (dist_log_le h o x y)
  unfold ConeData.pairing
  rw [normSq_log, normSq_log]
  linarith

/-- Equality in the original midpoint CN comparison puts the opposite
endpoint logs and the third log in their common parallel set, and the log
preserves both remaining triangle sides. -/
theorem midpoint_equality_parallel (o x y : X)
    (heq : dist o (CATZero.mid h x y) ^ 2 =
      (dist o x ^ 2 + dist o y ^ 2) / 2 - dist x y ^ 2 / 4) :
    (coneData h (CATZero.mid h x y)).Parallel
      (log h (CATZero.mid h x y) x) (log h (CATZero.mid h x y) y)
        (log h (CATZero.mid h x y) o) ∧
    dist (log h (CATZero.mid h x y) o) (log h (CATZero.mid h x y) x) = dist o x ∧
    dist (log h (CATZero.mid h x y) o) (log h (CATZero.mid h x y) y) = dist o y := by
  let m := CATZero.mid h x y
  let T := coneData h m
  let H := catZero h m
  have hop := opposite_mid_logs h x y
  have hc := T.opposite_pairing H hop (log h m o)
  have hx := pairing_log_ge h m x o
  have hy := pairing_log_ge h m y o
  have hmx : dist m x = dist x y / 2 := by
    rw [dist_comm]; exact CATZero.dist_left_mid h x y
  have hmy : dist m y = dist x y / 2 := CATZero.dist_mid_right h x y
  have hmo : dist m o ^ 2 = (dist o x ^ 2 + dist o y ^ 2) / 2 - dist x y ^ 2 / 4 := by
    rwa [dist_comm] at heq
  rw [hmx, hmo, dist_comm x o] at hx
  rw [hmy, hmo, dist_comm y o] at hy
  have hpar : T.Parallel (log h m x) (log h m y) (log h m o) := by
    unfold ConeData.Parallel
    dsimp only [T] at hc ⊢
    linarith
  refine ⟨hpar, ?_, ?_⟩
  · have hd := T.dist_sq (log h m x) (log h m o)
    dsimp only [T] at hd
    rw [normSq_log, normSq_log, hmx, hmo, dist_comm (log h m x) (log h m o)] at hd
    nlinarith [dist_nonneg (x := log h m o) (y := log h m x), dist_nonneg (x := o) (y := x)]
  · have hd := T.dist_sq (log h m y) (log h m o)
    dsimp only [T] at hd
    rw [normSq_log, normSq_log, hmy, hmo, dist_comm (log h m y) (log h m o)] at hd
    nlinarith [dist_nonneg (x := log h m o) (y := log h m y), dist_nonneg (x := o) (y := y)]

/-- The radial distance consequence of flat-triangle rigidity, proved via the
parallel set of the opposite logs at the midpoint. -/
theorem radial_distance_of_midpoint_equality (o x y : X)
    (heq : dist o (CATZero.mid h x y) ^ 2 =
      (dist o x ^ 2 + dist o y ^ 2) / 2 - dist x y ^ 2 / 4)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (CATZero.segment h o x t) (CATZero.segment h o y t) = t * dist x y := by
  obtain ⟨hpar, hx, hy⟩ := midpoint_equality_parallel h o x y heq
  let m := CATZero.mid h x y
  let T := coneData h m
  let H := catZero h m
  have he := T.dist_opposite_segments_sq H (opposite_mid_logs h x y) hpar ht
  rw [← CATZero.map_segment_of_dist h H (log h m) (dist_log_le h m) o x hx ht,
    ← CATZero.map_segment_of_dist h H (log h m) (dist_log_le h m) o y hy ht,
    log_dist_mid_endpoints] at he
  have hlo := dist_log_le h m (CATZero.segment h o x t) (CATZero.segment h o y t)
  have hhi := CATZero.radial_contraction h o x y ht
  have hlo' := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hlo
  rw [he] at hlo'
  nlinarith [mul_nonneg ht.1 (dist_nonneg (x := x) (y := y)),
    dist_nonneg (x := CATZero.segment h o x t) (y := CATZero.segment h o y t)]

/-- The tangent log preserves the base side of a triangle with midpoint CN
equality. This is the exact flat-triangle transfer needed by the obstruction. -/
theorem log_dist_of_midpoint_equality (o x y : X)
    (heq : dist o (CATZero.mid h x y) ^ 2 =
      (dist o x ^ 2 + dist o y ^ 2) / 2 - dist x y ^ 2 / 4) :
    dist (log h o x) (log h o y) = dist x y := by
  rw [log, log, Completion.dist_eq, TangentRay.dist_def]
  change CATZero.tangentDist h o x y 1 1 = _
  apply tendsto_nhds_unique (CATZero.tangentDist_tendsto h o x y (by norm_num) (by norm_num))
  apply tendsto_const_nhds.congr'
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from eventually_mem_nhdsWithin,
    ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht0 ht1
  rw [mul_one, radial_distance_of_midpoint_equality h o x y heq ⟨ht0.le, ht1⟩]
  field_simp

theorem log_mid_of_midpoint_equality (o x y : X)
    (heq : dist o (CATZero.mid h x y) ^ 2 =
      (dist o x ^ 2 + dist o y ^ 2) / 2 - dist x y ^ 2 / 4) :
    log h o (CATZero.mid h x y) = CATZero.mid (catZero h o) (log h o x) (log h o y) :=
  CATZero.map_segment_of_dist h (catZero h o) (log h o) (dist_log_le h o) x y
    (log_dist_of_midpoint_equality h o x y heq) (by norm_num)

end TangentCone
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace CATZero
variable {X : Type*} [MetricSpace X]

theorem segment_reverse (h : CATZero X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : segment h y x (1 - t) = segment h x y t := by
  have hs := segment_between h x y (s := 1) (u := 0) (t := 1 - t)
    (by norm_num) (by norm_num) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [(segment_spec h x y).1, (segment_spec h x y).2.1,
    sub_sub_cancel, mul_one, mul_zero, add_zero] using hs

theorem mid_swap (h : CATZero X) (x y : X) : mid h y x = mid h x y := by
  have he := segment_reverse h x y (t := 1 / 2) (by norm_num)
  norm_num at he
  exact he

/-- A CN equality at any nontrivial interior point implies equality at the
midpoint. The proof uses only convexity on the appropriate half-segment. -/
theorem midpoint_equality_of_interior (h : CATZero X) (o x y : X) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (heq : dist o (segment h x y t) ^ 2 = (1 - t) * dist o x ^ 2 + t * dist o y ^ 2 -
      t * (1 - t) * dist x y ^ 2) :
    dist o (mid h x y) ^ 2 = (dist o x ^ 2 + dist o y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have hhalf (a b : X) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1 / 2)
      (he : dist o (segment h a b s) ^ 2 = (1 - s) * dist o a ^ 2 + s * dist o b ^ 2 -
        s * (1 - s) * dist a b ^ 2) :
      dist o (mid h a b) ^ 2 = (dist o a ^ 2 + dist o b ^ 2) / 2 - dist a b ^ 2 / 4 := by
    have hc := segment_cn h a (mid h a b) o (t := 2 * s) ⟨by positivity, by linarith⟩
    have hsm : segment h a (mid h a b) (2 * s) = segment h a b s := by
      unfold mid
      rw [segment_mul h a b ⟨by positivity, by linarith⟩ (by norm_num)]
      congr 1
      ring
    rw [hsm, he, dist_left_mid] at hc
    apply le_antisymm (mid_cn h a b o)
    apply (mul_le_mul_iff_of_pos_left hs0).mp
    nlinarith
  by_cases htt : t ≤ 1 / 2
  · exact hhalf x y t ht.1 htt heq
  · have he : dist o (segment h y x (1 - t)) ^ 2 =
        (1 - (1 - t)) * dist o y ^ 2 + (1 - t) * dist o x ^ 2 -
          (1 - t) * (1 - (1 - t)) * dist y x ^ 2 := by
      rw [segment_reverse h x y ⟨ht.1.le, ht.2.le⟩, heq, dist_comm y x]
      ring
    have hh := hhalf y x (1 - t) (by linarith [ht.2]) (by linarith) he
    rw [mid_swap, dist_comm y x] at hh
    linarith

end CATZero

namespace TangentCone
variable {X : Type*} [MetricSpace X] (h : CATZero X)

theorem log_dist_of_interior_equality (o x y : X) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (heq : dist o (CATZero.segment h x y t) ^ 2 =
      (1 - t) * dist o x ^ 2 + t * dist o y ^ 2 - t * (1 - t) * dist x y ^ 2) :
    dist (log h o x) (log h o y) = dist x y :=
  log_dist_of_midpoint_equality h o x y (CATZero.midpoint_equality_of_interior h o x y ht heq)

end TangentCone
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace ConeData
variable {X : Type*} [MetricSpace X] (T : ConeData X)

theorem dist_scale {r : ℝ} (hr : 0 ≤ r) (x y : X) :
    dist (T.scale r x) (T.scale r y) = r * dist x y := by
  have he := T.radial_metric r r hr hr x y
  nlinarith [dist_nonneg (x := T.scale r x) (y := T.scale r y),
    mul_nonneg hr (dist_nonneg (x := x) (y := y))]

theorem scale_segment (h : CATZero X) {r : ℝ} (hr : 0 ≤ r) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    T.scale r (CATZero.segment h x y t) =
      CATZero.segment h (T.scale r x) (T.scale r y) t := by
  apply CATZero.eq_segment_of_dist h ht
  · rw [T.dist_scale hr, T.dist_scale hr, CATZero.segment_left h x y ht]
    ring
  · rw [T.dist_scale hr, T.dist_scale hr, CATZero.segment_right h x y ht]
    ring

theorem scale_add (h : CATZero X) {r : ℝ} (hr : 0 ≤ r) (x y : X) :
    T.scale r (T.add h x y) = T.add h (T.scale r x) (T.scale r y) := by
  unfold add
  rw [T.scale_mul hr (by norm_num), mul_comm r 2,
    ← T.scale_mul (by norm_num) hr, CATZero.mid,
    T.scale_segment h hr x y (by norm_num)]
  rfl

end ConeData

namespace TangentCone
open Filter Topology UniformSpace
variable {X : Type*} [MetricSpace X] (h : CATZero X)

theorem log_radial (o x : X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    log h o (CATZero.segment h o x t) = (coneData h o).scale t (log h o x) := by
  change log h o (CATZero.segment h o x t) = scaleN h o t.toNNReal (log h o x)
  rw [log, log, scaleN_coe]
  apply dist_eq_zero.mp
  rw [Completion.dist_eq, TangentRay.dist_def]
  dsimp only [TangentRay.log, TangentRay.scale, NNReal.coe_one, NNReal.coe_mul, mul_one]
  rw [Real.coe_toNNReal _ ht.1, mul_one,
    CATZero.tangentDist_radial_left h o x x ht (by norm_num) ht.1,
    one_mul, CATZero.tangentDist_same]
  simp

/-- Equality of distances at all sufficiently small radial fractions transfers
exactly to the completed tangent cone. -/
theorem log_dist_of_radial_equal (o x y : X)
    (heq : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      dist (CATZero.segment h o x t) (CATZero.segment h o y t) = t * dist x y) :
    dist (log h o x) (log h o y) = dist x y := by
  rw [log, log, Completion.dist_eq, TangentRay.dist_def]
  change CATZero.tangentDist h o x y 1 1 = _
  apply tendsto_nhds_unique (CATZero.tangentDist_tendsto h o x y (by norm_num) (by norm_num))
  apply tendsto_const_nhds.congr'
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from eventually_mem_nhdsWithin,
    ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht0 ht1
  rw [mul_one, heq t ⟨ht0, ht1⟩]
  field_simp

/-- The fixed-fraction angle test of the source suffices; no exchange of
ultralimits and angles is used. -/
theorem log_dist_of_right_fractional (o x y : X)
    (hsq : dist x y ^ 2 = dist o x ^ 2 + dist o y ^ 2)
    (hlower : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      t ^ 2 * (dist o x ^ 2 + dist o y ^ 2) ≤
        dist (CATZero.segment h o x t) (CATZero.segment h o y t) ^ 2) :
    dist (log h o x) (log h o y) = dist x y := by
  apply log_dist_of_radial_equal h o x y
  intro t ht
  have hc := CATZero.radial_contraction h o x y ⟨ht.1.le, ht.2⟩
  have hl := hlower t ht
  rw [← hsq] at hl
  nlinarith [mul_nonneg ht.1.le (dist_nonneg (x := x) (y := y)),
    dist_nonneg (x := CATZero.segment h o x t) (y := CATZero.segment h o y t)]

end TangentCone
end HyperbolicObstruction

noncomputable section

end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedFanCounts
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.FanLink
attribute [local instance] Classical.propDecidable
namespace Mark
@[simp] lemma plain_map {F G : Type*} (e : F ≃ G) (m : Mark F) :
    (map e m).plain = m.plain := by cases m <;> rfl
end Mark
namespace IndexedFanData
variable {I F O : Type*} {L : I → Type*} [Fintype I] [Fintype F] [Fintype O]
  [∀ z, Fintype (L z)] (D : IndexedFanData I F O L)

def state (z : I) := Mark.plain ∘ D.mark z
def triangles : ℕ := ∑ z, Q (D.state z)
def turns : ℕ := ∑ z, T (D.state z)
def payments : ℕ := ∑ z, P (D.next z) (D.state z) (D.line z)
def boundary : ℕ := ∑ z, B (D.next z) (D.state z)
def isPartial (z : I) : Prop := ∃ i, D.mark z i = .absent
def partialCount : ℕ := ∑ z, if D.isPartial z then 1 else 0
def multiplicity (a : O) : ℕ := Fintype.card {f : F // D.occurrence f = a}
def maxMultiplicity : ℕ := Finset.univ.sup D.multiplicity
def weight : ℕ := max (Fintype.card I) D.maxMultiplicity

lemma sum_transport (g : (z : I) → L z → ℕ) :
    (∑ z : Fin (Fintype.card I), ∑ i : Fin (D.numberLink z),
      g ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm i)) = ∑ z, ∑ i, g z i := by
  calc
    _ = ∑ z : Fin (Fintype.card I), ∑ i, g ((Fintype.equivFin I).symm z) i :=
      Finset.sum_congr rfl (fun z _ => Equiv.sum_comp (D.linkEquiv z).symm _)
    _ = _ := Equiv.sum_comp (Fintype.equivFin I).symm (fun z : I => ∑ i : L z, g z i)

lemma state_toFin (z : Fin (Fintype.card I)) (i : Fin (D.numberLink z)) :
    D.toFin.state z i = D.state ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm i) := by
  simp [FanData.state,toFin,markFin,state]

lemma triangles_toFin : D.toFin.triangles = D.triangles := by
  change (∑ z : Fin (Fintype.card I), ∑ i : Fin (D.numberLink z), (D.markFin z i).plain.f) = _
  simp only [markFin,Mark.plain_map]
  exact D.sum_transport (fun z i => (D.state z i).f)
lemma turns_toFin : D.toFin.turns = D.turns := by
  change (∑ z : Fin (Fintype.card I), ∑ i : Fin (D.numberLink z), (D.markFin z i).plain.turn) = _
  simp only [markFin,Mark.plain_map]
  exact D.sum_transport (fun z i => (D.state z i).turn)
lemma payments_toFin : D.toFin.payments = D.payments := by
  change (∑ z : Fin (Fintype.card I), ∑ i : Fin (D.numberLink z), (D.markFin z i).plain.turn *
    (State.bit (!(D.line ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm i))) +
     State.bit (!(D.line ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm (D.nextFin z i)))))) = _
  simp only [markFin,Mark.plain_map,D.nextFin_symm]
  exact D.sum_transport (fun z i => (D.state z i).turn *
    (State.bit (!(D.line z i)) + State.bit (!(D.line z (D.next z i)))))
lemma boundary_toFin : D.toFin.boundary = D.boundary := by
  change (∑ z : Fin (Fintype.card I), ∑ i : Fin (D.numberLink z),
    State.boundary (D.markFin z i).plain (D.markFin z (D.nextFin z i)).plain) = _
  simp only [markFin,Mark.plain_map,D.nextFin_symm]
  exact D.sum_transport (fun z i => State.boundary (D.state z i) (D.state z (D.next z i)))

lemma partial_toFin (z : Fin (Fintype.card I)) :
    D.toFin.isPartial z ↔ D.isPartial ((Fintype.equivFin I).symm z) := by
  simp only [FanData.isPartial,toFin,markFin,Mark.map_absent,isPartial]
  constructor
  · rintro ⟨i,hi⟩; exact ⟨(D.linkEquiv z).symm i,hi⟩
  · rintro ⟨i,hi⟩; exact ⟨D.linkEquiv z i,by simpa only [Equiv.symm_apply_apply] using hi⟩
lemma partialCount_toFin : D.toFin.partialCount = D.partialCount := by
  simp only [FanData.partialCount,D.partial_toFin,partialCount]
  exact Equiv.sum_comp (Fintype.equivFin I).symm (fun z : I => if D.isPartial z then (1 : ℕ) else 0)
lemma multiplicity_toFin (a : Fin (Fintype.card O)) :
    D.toFin.multiplicity a = D.multiplicity ((Fintype.equivFin O).symm a) := by
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv (Fintype.equivFin F).symm
  intro f
  change Fintype.equivFin O (D.occurrence ((Fintype.equivFin F).symm f)) = a ↔ _
  exact (Equiv.eq_symm_apply _).symm
lemma maxMultiplicity_toFin : D.toFin.maxMultiplicity = D.maxMultiplicity := by
  change Finset.univ.sup (fun a => D.toFin.multiplicity a) = Finset.univ.sup D.multiplicity
  simp_rw [D.multiplicity_toFin]
  apply le_antisymm
  · apply Finset.sup_le
    intro a _
    exact Finset.le_sup (f := D.multiplicity) (Finset.mem_univ _)
  · apply Finset.sup_le
    intro a _
    have hh := Finset.le_sup (s := Finset.univ) (f := fun a => D.multiplicity ((Fintype.equivFin O).symm a))
      (Finset.mem_univ (Fintype.equivFin O a))
    simpa only [Equiv.symm_apply_apply] using hh
lemma weight_toFin : D.toFin.weight = D.weight := by
  simp only [FanData.weight,weight,D.maxMultiplicity_toFin]

/-- Coordinate-free apex estimate. -/
theorem apex_bound :
    (D.turns : ℝ) + 2 * ((D.weight : ℝ) - Fintype.card F) ≤
      ((D.triangles : ℝ) + D.payments) / 2 + 2 * D.partialCount := by
  simpa only [D.turns_toFin,D.weight_toFin,D.triangles_toFin,D.payments_toFin,D.partialCount_toFin]
    using D.toFin.apex_bound
lemma triangles_le : D.triangles ≤ 5 * D.weight := by
  simpa only [D.triangles_toFin,D.weight_toFin] using D.toFin.triangles_le
lemma partial_le_boundary : 2 * D.partialCount ≤ D.boundary := by
  simpa only [D.partialCount_toFin,D.boundary_toFin] using D.toFin.partial_le_boundary

end IndexedFanData
end HyperbolicObstruction.FanLink
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedFanCards
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.FanLink.IndexedFanData
attribute [local instance] Classical.propDecidable
variable {I F O : Type*} {L : I → Type*} [Fintype I] [Fintype F] [Fintype O]
  [∀ z, Fintype (L z)] (D : IndexedFanData I F O L)

abbrev TurnIndex := {p : Σ z,L z // ∃ f, D.mark p.1 p.2 = Mark.top f}
abbrev TriangleIndex := {p : Σ z,L z // D.mark p.1 p.2 = Mark.triangle}

lemma turnIndex_card : Fintype.card D.TurnIndex = D.turns := by
  rw [show Fintype.card D.TurnIndex = _ from Fintype.card_subtype _]
  have hh := Finset.sum_boole (R := ℕ)
    (fun p : Σ z,L z => ∃ f, D.mark p.1 p.2 = Mark.top f) Finset.univ
  simp only [Nat.cast_id] at hh
  rw [← hh,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  cases he : D.mark z i <;> simp [he,state,Mark.plain,State.turn]

lemma triangleIndex_card : Fintype.card D.TriangleIndex = D.triangles := by
  rw [show Fintype.card D.TriangleIndex = _ from Fintype.card_subtype _]
  have hh := Finset.sum_boole (R := ℕ)
    (fun p : Σ z,L z => D.mark p.1 p.2 = Mark.triangle) Finset.univ
  simp only [Nat.cast_id] at hh
  rw [← hh,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  cases he : D.mark z i <;> simp [he,state,Mark.plain,State.f]

abbrev BoundaryIndex := {p : Σ z,L z // (D.state p.1 p.2).active ≠
  (D.state p.1 (D.next p.1 p.2)).active}

lemma boundaryIndex_card : Fintype.card D.BoundaryIndex = D.boundary := by
  rw [show Fintype.card D.BoundaryIndex = _ from Fintype.card_subtype _]
  have hh := Finset.sum_boole (R := ℕ)
    (fun p : Σ z,L z => (D.state p.1 p.2).active ≠ (D.state p.1 (D.next p.1 p.2)).active) Finset.univ
  simp only [Nat.cast_id] at hh
  rw [← hh,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (D.state z i).active = (D.state z (D.next z i)).active <;>
    simp [State.boundary,h]

section Family
variable {J : Type*} [Fintype J] {I F : J → Type*} {O : Type*}
  {L : (j : J) → I j → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (F j)]
  [Fintype O] [∀ j z, Fintype (L j z)]
  (D : (j : J) → IndexedFanData (I j) (F j) O (L j))
lemma family_turnIndex_card : Fintype.card (Σ j, (D j).TurnIndex) = ∑ j, (D j).turns := by
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun j _ => (D j).turnIndex_card)
lemma family_natTurnIndex_card : Nat.card (Σ j, (D j).TurnIndex) = ∑ j, (D j).turns := by
  rw [Nat.card_eq_fintype_card]
  exact family_turnIndex_card D
lemma family_natBoundaryIndex_card : Nat.card (Σ j, (D j).BoundaryIndex) = ∑ j, (D j).boundary := by
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun j _ => (D j).boundaryIndex_card)
lemma family_natTriangleIndex_card : Nat.card (Σ j, (D j).TriangleIndex) = ∑ j, (D j).triangles := by
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun j _ => (D j).triangleIndex_card)
end Family
end HyperbolicObstruction.FanLink.IndexedFanData
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedPayment
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.FanLink.IndexedFanData
attribute [local instance] Classical.propDecidable
variable {I F O : Type*} {L : I → Type*} [Fintype I] [Fintype F] [Fintype O]
  [∀ z, Fintype (L z)] (D : IndexedFanData I F O L)

/-- Outgoing and incoming exceptional-port incidences of selected top turns. -/
abbrev PaymentIndex := {p : (Σ z,L z) × Bool //
  (∃ f, D.mark p.1.1 p.1.2 = Mark.top f) ∧
    D.line p.1.1 (if p.2 then p.1.2 else D.next p.1.1 p.1.2) = false}

lemma paymentIndex_card : Fintype.card D.PaymentIndex = D.payments := by
  rw [show Fintype.card D.PaymentIndex = _ from Fintype.card_subtype _]
  have hh := Finset.sum_boole (R := ℕ) (fun p : (Σ z,L z) × Bool =>
    (∃ f, D.mark p.1.1 p.1.2 = Mark.top f) ∧
      D.line p.1.1 (if p.2 then p.1.2 else D.next p.1.1 p.1.2) = false) Finset.univ
  simp only [Nat.cast_id] at hh
  rw [← hh,Fintype.sum_prod_type,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  cases he : D.mark z i <;> cases hx : D.line z i <;> cases hy : D.line z (D.next z i) <;>
    simp [he, hx, hy, state, Mark.plain, State.turn,State.bit]

section Family
variable {J : Type*} [Fintype J] {I F : J → Type*} {O : Type*}
  {L : (j : J) → I j → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (F j)]
  [Fintype O] [∀ j z, Fintype (L j z)]
  (D : (j : J) → IndexedFanData (I j) (F j) O (L j))
lemma family_natPaymentIndex_card : Nat.card (Σ j, (D j).PaymentIndex) = ∑ j, (D j).payments := by
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun j _ => (D j).paymentIndex_card)
end Family
end HyperbolicObstruction.FanLink.IndexedFanData
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FanActivation
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.FanLink.IndexedFanData
attribute [local instance] Classical.propDecidable
variable {I F O : Type*} {L : I → Type*} [Fintype I] [Fintype F] [Fintype O]
  [∀ z, Fintype (L z)] (D : IndexedFanData I F O L)

lemma multiplicity_le_card (a : O) : D.multiplicity a ≤ Fintype.card F := by
  exact Fintype.card_subtype_le _
lemma maxMultiplicity_le_card : D.maxMultiplicity ≤ Fintype.card F := by
  apply Finset.sup_le
  intro a _
  exact D.multiplicity_le_card a

/-- A positive-weight nominal fan is supported either by a selected top slot
or by a selected fan triangle. This includes slots omitted by a top boundary. -/
lemma activation_bound (h : 0 < D.weight) : 1 ≤ Fintype.card F + D.triangles := by
  by_cases hf : 0 < Fintype.card F
  · omega
  have hf0 : Fintype.card F = 0 := by omega
  have hm := D.maxMultiplicity_le_card
  have hi : 0 < Fintype.card I := by
    unfold weight at h
    omega
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp hi
  obtain ⟨x,hx⟩ := D.represented z
  have hx' : D.mark z x = .triangle := by
    cases he : D.mark z x with
    | absent => exact False.elim (hx he)
    | triangle => rfl
    | top f => exact False.elim ((Fintype.card_eq_zero_iff.mp hf0).false f)
  have ht : 0 < Fintype.card D.TriangleIndex := Fintype.card_pos_iff.mpr ⟨⟨⟨z,x⟩,hx'⟩⟩
  rw [D.triangleIndex_card] at ht
  omega

end HyperbolicObstruction.FanLink.IndexedFanData
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureRestrict
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

omit [DecidableEq D] in
lemma invariant_of_sameCycle {P : D → Prop} (p : Perm D)
    (hp : ∀ x, P (p x) ↔ P x) {a b : D} (hab : p.SameCycle a b) : P a ↔ P b := by
  have hh : SameCycle.setoid p ≤ Setoid.ker P :=
    sameCycle_le_of_apply (fun x => propext (hp x).symm)
  exact Iff.of_eq (hh hab)

lemma cycles_subtype_split {P : D → Prop} (p : Perm D)
    (hp : ∀ x, P (p x) ↔ P x) :
    cycles p = cycles (p.subtypePerm hp) +
      cycles (p.subtypePerm (p := fun x => ¬ P x) (fun x => not_congr (hp x))) := by
  have hc := card_quotient_split (SameCycle.setoid p) P (invariant_of_sameCycle p hp)
  have he (Q : D → Prop) (hQ : ∀ x, Q (p x) ↔ Q x) :
      Nat.card (Quotient ((SameCycle.setoid p).comap (Subtype.val : Subtype Q → D))) =
        Nat.card (Quotient (SameCycle.setoid (p.subtypePerm hQ))) := by
    exact Nat.card_congr (Quotient.congrRight (fun a b => (sameCycle_subtypePerm_iff p hQ a b).symm))
  rw [he P hp,he (fun x => ¬ P x) (fun x => not_congr (hp x))] at hc
  simp only [cycles_eq_card_classes]
  exact_mod_cast hc


end HyperbolicObstruction.PictureSwitch
end
end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureEuler
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D] [Fintype D]

namespace PictureMap
variable (M : PictureMap D)

/-- Connected components of the actual polygon identifications on darts. -/
def components : Setoid D := SameCycle.setoid M.vertex ⊔ SameCycle.setoid M.edge

omit [DecidableEq D] [Fintype D] in
lemma vertex_le_components : SameCycle.setoid M.vertex ≤ M.components := le_sup_left
omit [DecidableEq D] [Fintype D] in
lemma edge_le_components : SameCycle.setoid M.edge ≤ M.components := le_sup_right

omit [DecidableEq D] in
lemma face_le_components : SameCycle.setoid M.face ≤ M.components := by
  have h := sameCycle_mul_le M.vertex_le_components M.edge_le_components
  have he : M.vertex * M.edge = M.face := by
    rw [vertex,mul_assoc,M.edge_sq,mul_one]
  rwa [he] at h

omit [DecidableEq D] in
lemma components_le {s : Setoid D}
    (hf : ∀ x, s x (M.face x)) (he : ∀ x, s x (M.edge x)) : M.components ≤ s := by
  apply sup_le
  · exact sameCycle_mul_le (sameCycle_le_of_apply hf) (sameCycle_le_of_apply he)
  · exact sameCycle_le_of_apply he

/-- Euler's upper bound for every finite oriented side-pairing, without
assuming a drawing or the surface classification theorem. -/
theorem euler_le : M.euler ≤ 2 * (Nat.card (Quotient M.components) : ℤ) := by
  classical
  obtain ⟨l,hl,hcard,hpairs⟩ := involution_pairs M.edge M.edge_sq
  have hsupp : M.edge.support = Finset.univ := by
    ext x
    simp [mem_support,M.edge_ne]
  rw [hsupp,Finset.card_univ] at hcard
  have hprod : swaps l = M.edge := hl
  have hc : joins (SameCycle.setoid M.vertex) l = M.components := by
    apply le_antisymm
    · apply joins_le _ _ _ M.vertex_le_components
      intro ab hab
      apply M.edge_le_components
      rw [← (hpairs ab hab).2]
      exact SameCycle.rfl.apply_right
    · apply sup_le
      · exact le_joins _ _
      · have h1 : SameCycle.setoid (1 : Perm D) ≤ SameCycle.setoid M.vertex := by
          intro a b hab
          exact (hab.eq_of_left rfl).sameCycle M.vertex
        have h := sameCycle_joins h1 l
        simpa only [one_mul,hprod] using h
  have h := potential_list (p := M.vertex) (s := SameCycle.setoid M.vertex) le_rfl l
  rw [hc,hprod] at h
  have he : M.vertex * M.edge = M.face := by rw [vertex,mul_assoc,M.edge_sq,mul_one]
  rw [he,← cycles_eq_card_classes M.vertex] at h
  have hn : (Fintype.card D : ℤ) = 2 * (l.length : ℤ) := by exact_mod_cast hcard.symm
  have heuler : M.euler = cycles M.vertex + cycles M.face - l.length := by
    rw [euler,hn]
    omega
  rw [heuler]
  omega

/-- Combinatorial genus zero, expressed directly on the actual side-pairing.
This definition neither asserts nor replaces a topological realization. -/
def GenusZero : Prop := M.euler = 2 * (Nat.card (Quotient M.components) : ℤ)

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end
end

-- MODULE OAI.Fused.B0079x0
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.DyadicSegment.GeodesicExtensionGrid
section
/-! # Dyadic subdivision by exact midpoints

At level `n` the chain has `2 ^ n` edges of equal length. Its total
length equals the distance between its endpoints, so every subchain
also realizes the distance between its endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace DyadicSegment

variable {X : Type*}

/-- The dyadic subdivision of the segment from `x` to `y` using `mid`.
The indices of level `n` range from zero to `2 ^ n`, inclusive. -/
def grid (mid : X → X → X) (x y : X) : ℕ → ℕ → X
  | 0, k => if k = 0 then x else y
  | n + 1, k => if k % 2 = 0 then grid mid x y n (k / 2)
    else mid (grid mid x y n (k / 2)) (grid mid x y n (k / 2 + 1))

theorem grid_even (mid : X → X → X) (x y : X) (n k : ℕ) :
    grid mid x y (n + 1) (2 * k) = grid mid x y n k := by
  simp [grid]

theorem grid_odd (mid : X → X → X) (x y : X) (n k : ℕ) :
    grid mid x y (n + 1) (2 * k + 1) =
      mid (grid mid x y n k) (grid mid x y n (k + 1)) := by
  simp [grid, show (2 * k + 1) / 2 = k by omega,
    show (2 * k + 1) % 2 = 1 by omega]

theorem grid_zero (mid : X → X → X) (x y : X) (n : ℕ) :
    grid mid x y n 0 = x := by
  induction n with
  | zero => simp [grid]
  | succ n ih => simpa using (grid_even mid x y n 0).trans ih

theorem grid_last (mid : X → X → X) (x y : X) (n : ℕ) :
    grid mid x y n (2 ^ n) = y := by
  induction n with
  | zero => simp [grid]
  | succ n ih => rwa [pow_succ', grid_even]

variable [MetricSpace X]

theorem grid_adjacent (mid : X → X → X)
    (hm : ∀ a b, dist a (mid a b) = dist a b / 2 ∧ dist (mid a b) b = dist a b / 2)
    (x y : X) (n k : ℕ) (hk : k < 2 ^ n) :
    dist (grid mid x y n k) (grid mid x y n (k + 1)) = dist x y / 2 ^ n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, grid]
  | succ n ih =>
    rw [pow_succ'] at hk
    let j := k / 2
    have hj : j < 2 ^ n := by dsimp [j]; omega
    have cases : k = 2 * j ∨ k = 2 * j + 1 := by dsimp [j]; omega
    have half : dist x y / 2 ^ n / 2 = dist x y / 2 ^ (n + 1) := by
      rw [pow_succ, div_div]
    rcases cases with he | ho
    · rw [he, grid_even, grid_odd, (hm _ _).1, ih _ hj, half]
    · rw [ho, show 2 * j + 1 + 1 = 2 * (j + 1) by omega,
        grid_odd, grid_even, (hm _ _).2, ih _ hj, half]

private theorem chain_dist_le (p : ℕ → X) (N : ℕ) (δ : ℝ)
    (h : ∀ k < N, dist (p k) (p (k + 1)) ≤ δ) (k l : ℕ) (hkl : k ≤ l) (hl : l ≤ N) :
    dist (p k) (p l) ≤ ((l : ℝ) - k) * δ := by
  induction l, hkl using Nat.le_induction with
  | base => simp
  | succ l hkl ih =>
    have h₁ := ih (by omega)
    have h₂ := h l (by omega)
    have h₃ := dist_triangle (p k) (p l) (p (l + 1))
    push_cast
    linarith

/-- Distances within one dyadic subdivision have the exact linear formula. -/
theorem grid_dist (mid : X → X → X)
    (hm : ∀ a b, dist a (mid a b) = dist a b / 2 ∧ dist (mid a b) b = dist a b / 2)
    (x y : X) (n k l : ℕ) (hkl : k ≤ l) (hl : l ≤ 2 ^ n) :
    dist (grid mid x y n k) (grid mid x y n l) = ((l : ℝ) - k) / 2 ^ n * dist x y := by
  let p := grid mid x y n
  let N := 2 ^ n
  let δ := dist x y / 2 ^ n
  have bound := chain_dist_le p N δ (fun i hi => (grid_adjacent mid hm x y n i hi).le)
  have full : (N : ℝ) * δ = dist x y := by
    dsimp [N, δ]
    push_cast
    field_simp
  have ends : dist (p 0) (p N) = dist x y := by
    simp only [p, N, grid_zero, grid_last]
  have h₁ := bound 0 k (Nat.zero_le _) (hkl.trans hl)
  have h₂ := bound l N hl le_rfl
  have h₃ := dist_triangle (p 0) (p k) (p N)
  have h₄ := dist_triangle (p k) (p l) (p N)
  rw [ends] at h₃
  simp only [Nat.cast_zero, sub_zero] at h₁
  change dist (p k) (p l) = _
  rw [show ((l : ℝ) - k) / 2 ^ n * dist x y = ((l : ℝ) - k) * δ by dsimp [δ]; ring]
  exact le_antisymm (bound k l hkl hl) (by linarith)

end DyadicSegment

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GeodesicExtensionSegments
section
/-! Exact midpoints generate a constant-speed segment by successive dyadic subdivision. -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Topology DyadicSegment

/-- In a complete metric space, exact midpoints suffice to join every two points by a
constant-speed geodesic. This also applies when more than one midpoint is available. -/
theorem isGeodesic_of_exactMidpoints {X : Type*} [MetricSpace X] [CompleteSpace X]
    (mid : X → X → X)
    (hm : ∀ a b, dist a (mid a b) = dist a b / 2 ∧ dist (mid a b) b = dist a b / 2) :
    HyperbolicObstruction.IsGeodesic X := by
  intro x y
  let : Nonempty X := ⟨x⟩
  let p (t : ℝ) (n : ℕ) := grid mid x y n (index n t)
  let γ (t : ℝ) := limUnder atTop (p t)
  have hlim (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Tendsto (p t) atTop (𝓝 (γ t)) := by
    apply CauchySeq.tendsto_limUnder
    apply cauchySeq_of_le_geometric_two (C := dist x y)
    intro n
    change dist (grid mid x y n (index n t)) (grid mid x y (n + 1) (index (n + 1) t)) ≤ _
    rw [← grid_even mid x y n (index n t)]
    rcases index_refine n ht.1 with he | ho
    · rw [he, dist_self]
      positivity
    · have h := index_le (n + 1) ht.2
      rw [ho] at h ⊢
      rw [grid_dist mid hm x y (n + 1) _ _ (by omega) h]
      push_cast
      rw [pow_succ]
      apply le_of_eq
      ring
  have hdist {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (hst : s ≤ t) : dist (γ s) (γ t) = (t - s) * dist x y := by
    apply tendsto_nhds_unique ((hlim s hs).dist (hlim t ht))
    apply (((tendsto_index_div ht.1).sub (tendsto_index_div hs.1)).mul_const (dist x y)).congr'
    apply Eventually.of_forall
    intro n
    dsimp only [p]
    rw [grid_dist mid hm x y n _ _ (index_mono n hst) (index_le n ht.2), sub_div]
  refine ⟨γ, ?_, ?_, ?_⟩
  · apply tendsto_nhds_unique (hlim 0 (by constructor <;> norm_num))
    simp [p, grid_zero]
  · apply tendsto_nhds_unique (hlim 1 (by constructor <;> norm_num))
    simp [p, grid_last]
  · intro s hs t ht
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hdist hs ht hst
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hdist ht hs hts

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Sector
section
/-!
# Affine segments in a sector

For two constant-speed paths with exactly linear separation from one another,
interpolate between their equal-radius points as in the sector construction in
`curvature.tex`. Busemann convexity forces all parameter segments of this map
to be constant-speed geodesics. The radius domain may be a bounded interval
or the whole nonnegative half-line.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Set

variable {X : Type*} [MetricSpace X]

/-- Metric characterization of the point at parameter `t` on a segment. -/
def SectorFraction (a b z : X) (t : ℝ) : Prop :=
  dist a z = t * dist a b ∧ dist z b = (1-t) * dist a b

/-- Busemann convexity in its metric-fraction form. -/
def SectorBusemann (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b a' b' z w : X, ∀ t ∈ Icc (0 : ℝ) 1,
    SectorFraction a b z t → SectorFraction a' b' w t →
    dist z w ≤ (1-t) * dist a a' + t * dist b b'

/-- Choose a metric segment in the geodesic space. -/
noncomputable def sectorSegment (g : IsGeodesic X) (a b : X) : ℝ → X := (g a b).choose

theorem sectorSegment_fraction (g : IsGeodesic X) (a b : X) {t : ℝ} (ht : t ∈ Icc 0 1) :
    SectorFraction a b (sectorSegment g a b t) t := by
  have h : IsSegment (sectorSegment g a b) a b := (g a b).choose_spec
  constructor
  · calc
      dist a _ = dist (sectorSegment g a b 0) (sectorSegment g a b t) := by rw [h.1]
      _ = _ := by simpa [abs_of_nonneg ht.1] using h.2.2 0 (by norm_num) t ht
  · calc
      dist _ b = dist (sectorSegment g a b t) (sectorSegment g a b 1) := by rw [h.2.1]
      _ = _ := by simpa [abs_of_nonpos (sub_nonpos.mpr ht.2)] using h.2.2 t ht 1 (by norm_num)

theorem SectorBusemann.fraction_unique (hB : SectorBusemann X) {a b z w : X} {t : ℝ}
    (ht : t ∈ Icc 0 1) (hz : SectorFraction a b z t) (hw : SectorFraction a b w t) :
    z = w := by
  exact dist_le_zero.mp (by simpa using hB a b a b z w t ht hz hw)

/-- Parameter domain of the sector with allowable radii `D`. -/
def sectorDomain (D : Set ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ∈ D}

private theorem sectorRatio_mem {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    v / (u+v) ∈ Icc 0 1 := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h | h
  · simp [← h]
  exact ⟨div_nonneg hv h.le, (div_le_one h).mpr (by linarith)⟩

/-- The manuscript's sector map. At the origin the parameter `0/0` is zero. -/
noncomputable def sectorMap (g : IsGeodesic X) (a b : ℝ → X) (p : ℝ × ℝ) : X :=
  sectorSegment g (a (p.1+p.2)) (b (p.1+p.2)) (p.2/(p.1+p.2))

/-- Distances to the two boundary rays at the radius of a sector point. -/
theorem sectorMap_boundary_dist (g : IsGeodesic X) {a b : ℝ → X} {D : Set ℝ} {c : ℝ}
    (hsep : ∀ r ∈ D, dist (a r) (b r) = c*r) {p : ℝ × ℝ} (hp : p ∈ sectorDomain D) :
    dist (a (p.1+p.2)) (sectorMap g a b p) = c*p.2 ∧
    dist (sectorMap g a b p) (b (p.1+p.2)) = c*p.1 := by
  obtain ⟨hu, hv, hD⟩ := hp
  obtain ⟨ha, hb⟩ := sectorSegment_fraction g (a (p.1+p.2)) (b (p.1+p.2))
    (sectorRatio_mem hu hv)
  change dist _ (sectorMap g a b p) = _ at ha
  change dist (sectorMap g a b p) _ = _ at hb
  rw [hsep _ hD] at ha hb
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h | h
  · have hu0 : p.1 = 0 := by linarith
    have hv0 : p.2 = 0 := by linarith
    simpa [hu0, hv0] using And.intro ha hb
  · constructor
    · rw [ha]
      field_simp
    · rw [hb]
      field_simp
      ring

/-- Constant-speed paths parametrized by radius take affine parameters to metric fractions. -/
private theorem radial_fraction {a : ℝ → X} {D : Set ℝ} {A : ℝ}
    (ha : ∀ r ∈ D, ∀ s ∈ D, dist (a r) (a s) = |r-s| * A)
    {r s t : ℝ} (hr : r ∈ D) (hs : s ∈ D) (ht : t ∈ Icc 0 1)
    (hi : (1-t)*r+t*s ∈ D) :
    SectorFraction (a r) (a s) (a ((1-t)*r+t*s)) t := by
  constructor
  · rw [ha _ hr _ hi, ha _ hr _ hs, show r-((1-t)*r+t*s) = t*(r-s) by ring,
      abs_mul, abs_of_nonneg ht.1]
    ring
  · rw [ha _ hi _ hs, ha _ hr _ hs, show (1-t)*r+t*s-s = (1-t)*(r-s) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    ring

/-- The sector map intertwines affine interpolation with geodesic interpolation. -/
theorem sectorMap_affine (g : IsGeodesic X) (hB : SectorBusemann X)
    {a b : ℝ → X} {D : Set ℝ} (hD : Convex ℝ D) {A B c : ℝ}
    (ha : ∀ r ∈ D, ∀ s ∈ D, dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r ∈ D, ∀ s ∈ D, dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r ∈ D, dist (a r) (b r) = c*r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain D) (hq : q ∈ sectorDomain D)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    sectorMap g a b ((1-t) • p + t • q) =
      sectorSegment g (sectorMap g a b p) (sectorMap g a b q) t := by
  let k := (1-t) • p + t • q
  let w := sectorSegment g (sectorMap g a b p) (sectorMap g a b q) t
  have hw : SectorFraction (sectorMap g a b p) (sectorMap g a b q) w t :=
    sectorSegment_fraction g _ _ ht
  have hk₁ : k.1 = (1-t)*p.1+t*q.1 := rfl
  have hk₂ : k.2 = (1-t)*p.2+t*q.2 := rfl
  have hr : k.1+k.2 = (1-t)*(p.1+p.2)+t*(q.1+q.2) := by rw [hk₁, hk₂]; ring
  have ht' := sub_nonneg.mpr ht.2
  have hsum : (1-t)*(p.1+p.2)+t*(q.1+q.2) ∈ D :=
    hD hp.2.2 hq.2.2 ht' ht.1 (by ring)
  have hk : k ∈ sectorDomain D := ⟨add_nonneg (mul_nonneg ht' hp.1) (mul_nonneg ht.1 hq.1),
    add_nonneg (mul_nonneg ht' hp.2.1) (mul_nonneg ht.1 hq.2.1), hr ▸ hsum⟩
  have hp' := sectorMap_boundary_dist g hsep hp
  have hq' := sectorMap_boundary_dist g hsep hq
  have hleft := hB _ _ _ _ _ _ t ht (radial_fraction ha hp.2.2 hq.2.2 ht hsum) hw
  have hright := hB _ _ _ _ _ _ t ht hw (radial_fraction hb hp.2.2 hq.2.2 ht hsum)
  rw [←hr, hp'.1, hq'.1] at hleft
  rw [←hr, hp'.2, hq'.2] at hright
  rw [show (1-t)*(c*p.2)+t*(c*q.2) = c*k.2 by rw [hk₂]; ring] at hleft
  rw [show (1-t)*(c*p.1)+t*(c*q.1) = c*k.1 by rw [hk₁]; ring] at hright
  have htr := dist_triangle (a (k.1+k.2)) w (b (k.1+k.2))
  rw [hsep _ hk.2.2] at htr
  have hval := sectorMap_boundary_dist g hsep hk
  have hfra := sectorSegment_fraction g (a (k.1+k.2)) (b (k.1+k.2)) (sectorRatio_mem hk.1 hk.2.1)
  apply hB.fraction_unique (sectorRatio_mem hk.1 hk.2.1) hfra
  constructor
  · rw [←hfra.1]
    change dist _ w = dist _ (sectorMap g a b k)
    rw [hval.1]
    linarith only [hleft, hright, htr]
  · rw [←hfra.2]
    change dist w _ = dist (sectorMap g a b k) _
    rw [hval.2]
    linarith only [hleft, hright, htr]

/-- Restrictions of the sector map to the two coordinate axes. -/
theorem sectorMap_axes (g : IsGeodesic X) {a b : ℝ → X} {D : Set ℝ} {c r : ℝ}
    (hsep : ∀ s ∈ D, dist (a s) (b s) = c*s) (hr : 0 ≤ r) (hrD : r ∈ D) :
    sectorMap g a b (r,0) = a r ∧ sectorMap g a b (0,r) = b r := by
  have h₁ := (sectorMap_boundary_dist g hsep (p := (r,0)) ⟨hr, le_rfl, by simpa⟩).1
  have h₂ := (sectorMap_boundary_dist g hsep (p := (0,r)) ⟨le_rfl, hr, by simpa⟩).2
  constructor
  · exact (dist_eq_zero.mp (by simpa using h₁)).symm
  · exact dist_eq_zero.mp (by simpa using h₂)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SectorTriangle
section
/-! # The seminorm on the parameter triangle of a bounded sector -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Set

/-- Convex radius ranges give convex sector domains. -/
theorem convex_sectorDomain {D : Set ℝ} (hD : Convex ℝ D) : Convex ℝ (sectorDomain D) := by
  intro p hp q hq a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
    add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1), ?_⟩
  change (a*p.1+b*q.1)+(a*p.2+b*q.2) ∈ D
  rw [show (a*p.1+b*q.1)+(a*p.2+b*q.2) = a*(p.1+p.2)+b*(q.1+q.2) by ring]
  exact hD hp.2.2 hq.2.2 ha hb hab

/-- Every positive-radius sector triangle contains an open rectangle. -/
theorem sectorDomain_Icc_interior_nonempty {R : ℝ} (hR : 0 < R) :
    (interior (sectorDomain (Icc 0 R))).Nonempty := by
  let U := Ioo 0 (R/2) ×ˢ Ioo 0 (R/2)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hsub : U ⊆ sectorDomain (Icc 0 R) := by
    intro p hp
    obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hp
    exact ⟨hx.le, hy.le, add_nonneg hx.le hy.le, by linarith⟩
  refine ⟨(R/4,R/4), interior_maximal hsub hU ?_⟩
  have hquarter : R/4 ∈ Ioo 0 (R/2) := ⟨by linarith, by linarith⟩
  exact ⟨hquarter, hquarter⟩

variable {X : Type*} [MetricSpace X]

/-- Distances in the bounded sector, including its edges, are given by a single seminorm. -/
theorem sectorMap_triangle_seminorm (g : IsGeodesic X) (hB : SectorBusemann X)
    {a b : ℝ → X} {A B c R : ℝ} (hR : 0 < R)
    (ha : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r ∈ Icc 0 R, dist (a r) (b r) = c*r) :
    ∃ N : Seminorm ℝ (ℝ × ℝ), ∀ p ∈ sectorDomain (Icc 0 R), ∀ q ∈ sectorDomain (Icc 0 R),
      dist (sectorMap g a b p) (sectorMap g a b q) = N (p-q) := by
  let H := sectorMap g a b
  have hfrac {p q : ℝ × ℝ} (hp : p ∈ sectorDomain (Icc 0 R))
      (hq : q ∈ sectorDomain (Icc 0 R)) {t : ℝ} (ht : t ∈ Icc 0 1) :
      SectorFraction (H p) (H q) (H ((1-t) • p + t • q)) t := by
    change SectorFraction _ _ (sectorMap g a b _) _
    rw [sectorMap_affine g hB (convex_Icc _ _) ha hb hsep hp hq ht]
    exact sectorSegment_fraction g _ _ ht
  apply convex_seminorm_of_affine (convex_sectorDomain (convex_Icc _ _))
    (sectorDomain_Icc_interior_nonempty hR) H
  · exact fun _ hp _ hq _ ht ↦ (hfrac hp hq ht).1
  · intro z hz p hp q hq t ht
    simpa using hB _ _ _ _ _ _ t ht (hfrac hz hp ht) (hfrac hz hq ht)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarSurgery.PlanarFirstReturn
section
/-! # Face cycles after suppressing the internal ports of a patch

Each patch contour encounters a genuine stub. Collapse a walk of unmarked
ports to the first stub reached in the forward direction. When the actual
external edges are paired, this gives a bijection between the face cycles on
all darts and the face cycles of the stub permutation.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarSurgery

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {D S : Type*} [Fintype D] (p : Perm D) (j : S ↪ D)

/-- Each contour has a marked port. -/
def Covers : Prop := ∀ x : D, ∃ s : S, p.SameCycle x (j s)

variable (hc : Covers p j)

include hc in
theorem eventually_marked (x : D) : ∃ n : ℕ, (p ^ n) x ∈ Set.range j := by
  obtain ⟨s, hs⟩ := hc x
  obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
  exact ⟨n,s,hn.symm⟩

open scoped Classical in
def arrivalTime (x : D) := Nat.find (eventually_marked p j hc x)

theorem arrival_mem (x : D) : (p ^ arrivalTime p j hc x) x ∈ Set.range j := by
  classical
  exact Nat.find_spec (eventually_marked p j hc x)

theorem arrival_min {x : D} {n : ℕ} (h : (p ^ n) x ∈ Set.range j) :
    arrivalTime p j hc x ≤ n := by
  classical
  exact Nat.find_min' (eventually_marked p j hc x) h

/-- The first marked stub at or after the specified dart. -/
def firstStub (x : D) : S := (arrival_mem p j hc x).choose

theorem firstStub_spec (x : D) :
    j (firstStub p j hc x) = (p ^ arrivalTime p j hc x) x := (arrival_mem p j hc x).choose_spec

@[simp] theorem arrivalTime_mark (s : S) : arrivalTime p j hc (j s) = 0 :=
  Nat.eq_zero_of_le_zero (arrival_min p j hc (n := 0) (by simp))

@[simp] theorem firstStub_mark (s : S) : firstStub p j hc (j s) = s := by
  apply j.injective
  simp [firstStub_spec]

theorem arrivalTime_advance {x : D} (hx : x ∉ Set.range j) :
    arrivalTime p j hc x = arrivalTime p j hc (p x) + 1 := by
  have hn : arrivalTime p j hc x ≠ 0 := by
    intro h
    have := arrival_mem p j hc x
    exact hx (by simpa [h] using this)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hl := arrival_mem p j hc x
  rw [hk, pow_succ, mul_apply] at hl
  have h₁ := arrival_min p j hc hl
  have h₂ := arrival_min p j hc (n := arrivalTime p j hc (p x) + 1) (x := x)
    (by simpa only [pow_succ, mul_apply] using arrival_mem p j hc (p x))
  omega

theorem firstStub_advance {x : D} (hx : x ∉ Set.range j) :
    firstStub p j hc (p x) = firstStub p j hc x := by
  apply j.injective
  rw [firstStub_spec, firstStub_spec, arrivalTime_advance p j hc hx, pow_succ, mul_apply]

variable [Fintype S]

theorem nextSurjective : Function.Surjective (fun s : S => firstStub p j hc (p (j s))) := by
  let f := fun s : S => firstStub p j hc (p (j s))
  have closed (x : D) (hin : firstStub p j hc x ∈ Set.range f) : firstStub p j hc (p x) ∈ Set.range f := by
    by_cases h : x ∈ Set.range j
    · obtain ⟨s,rfl⟩ := h
      exact ⟨s,rfl⟩
    · rwa [firstStub_advance p j hc h]
  intro s
  have start : firstStub p j hc (p (j s)) ∈ Set.range f := ⟨s,rfl⟩
  have iter (n : ℕ) : firstStub p j hc ((p ^ n) (p (j s))) ∈ Set.range f := by
    induction n with
    | zero => simpa only [pow_zero, one_apply] using start
    | succ n ih => simpa only [pow_succ', mul_apply] using closed _ ih
  obtain ⟨n, hn⟩ := (SameCycle.rfl (f := p) (x := j s)).apply_right.symm.exists_nat_pow_eq
  change s ∈ Set.range f
  simpa only [hn, firstStub_mark] using iter n

/-- First positive return on marked ports, in the orientation of the contour. -/
def onStubs : Perm S := Equiv.ofBijective (fun s => firstStub p j hc (p (j s)))
  ⟨(Finite.surjective_iff_bijective.mp (nextSurjective p j hc)).1, nextSurjective p j hc⟩

@[simp] theorem onStubs_apply (s : S) : onStubs p j hc s = firstStub p j hc (p (j s)) := rfl

variable (e : Perm S) (g : Perm D) (hedge : ∀ s, g (j s) = p (j (e s)))
  (hghost : ∀ x, x ∉ Set.range j → g x = p x)

include hghost in
theorem full_firstStub (x : D) : g.SameCycle x (j (firstStub p j hc x)) := by
  induction x using (measure (arrivalTime p j hc)).wf.induction with
  | h x ih =>
    by_cases h : x ∈ Set.range j
    · obtain ⟨s,rfl⟩ := h
      rw [firstStub_mark]
    · have hdecr : arrivalTime p j hc (p x) < arrivalTime p j hc x := by
        rw [arrivalTime_advance p j hc h]
        exact Nat.lt_succ_self _
      have hi := ih (p x) hdecr
      rw [firstStub_advance p j hc h] at hi
      apply (SameCycle.rfl (f := g) (x := x)).apply_right.trans
      rwa [hghost x h]

include hedge hghost in
/-- Close up the external stubs using their prescribed pairing. Ports in the
interior of an arc encounter the same next stub before and after closing. -/
def faceEquiv : Quotient (SameCycle.setoid g) ≃ Quotient (SameCycle.setoid (onStubs p j hc * e)) := by
  let q := onStubs p j hc * e
  have forward : SameCycle.setoid g ≤ (SameCycle.setoid q).comap (firstStub p j hc) := by
    apply sameCycle_le_of_apply
    intro x
    change q.SameCycle (firstStub p j hc x) (firstStub p j hc (g x))
    by_cases h : x ∈ Set.range j
    · obtain ⟨s,rfl⟩ := h
      rw [firstStub_mark, hedge]
      exact (SameCycle.rfl (f := q) (x := s)).apply_right
    · rw [hghost x h, firstStub_advance p j hc h]
  have backward : SameCycle.setoid q ≤ (SameCycle.setoid g).comap j := by
    apply sameCycle_le_of_apply
    intro s
    apply (SameCycle.rfl (f := g) (x := j s)).apply_right.trans
    rw [hedge]
    exact full_firstStub p j hc g hghost _
  refine ⟨Quotient.map (firstStub p j hc) (fun _ _ h => forward h),
    Quotient.map j (fun _ _ h => backward h), ?_, ?_⟩
  · intro x
    induction x using Quotient.inductionOn with
    | h x => exact Quotient.sound (full_firstStub p j hc g hghost x).symm
  · intro s
    induction s using Quotient.inductionOn with
    | h s => exact congrArg (Quotient.mk _) (firstStub_mark p j hc s)

include hedge hghost in
theorem cycles_close [DecidableEq D] [DecidableEq S] :
    cycles g = cycles (onStubs p j hc * e) := by
  rw [cycles_eq_card_classes, cycles_eq_card_classes]
  exact_mod_cast Nat.card_congr (faceEquiv p j hc e g hedge hghost)

end PlanarSurgery

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Spectrum.MultiplicativeStates
section
namespace OAI

/-! Multiplicative states obtained by normalizing translates of additive states. -/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S]

/-- Translate a state by multiplication, then normalize at the unit. -/
def normalizedTranslate (z : S) (f : S → ℝ) : S → ℝ :=
  fun x => f (z * x) / f z

theorem normalizedTranslate_continuousOn {K : Set (S → ℝ)} (z : S)
    (hz : ∀ f ∈ K, f z ≠ 0) :
    Continuous (fun f : K => normalizedTranslate z f.val) := by
  apply continuous_pi
  intro x
  exact ((continuous_apply (z * x)).comp continuous_subtype_val).div
    ((continuous_apply z).comp continuous_subtype_val) (fun f => hz f.val f.property)

def frozenConstraint (z : S) (c : ℝ) : Set (S → ℝ) :=
  {f | ∀ x, f (z * x) = c * f x}

def frozenSlice (C : Set (S → ℝ)) (z : S) (c : ℝ) : Set (S → ℝ) :=
  C ∩ frozenConstraint z c

theorem frozenConstraint_isClosed (z : S) (c : ℝ) :
    IsClosed (frozenConstraint z c) := by
  unfold frozenConstraint
  simp only [ofPred_forall]
  exact isClosed_iInter fun x =>
    isClosed_eq (continuous_apply (z * x)) (continuous_const.mul (continuous_apply x))

theorem frozenSlice_isClosed {C : Set (S → ℝ)} (hC : IsClosed C) (z : S) (c : ℝ) :
    IsClosed (frozenSlice C z c) :=
  hC.inter (frozenConstraint_isClosed z c)

theorem frozenSlice_isCompact {C : Set (S → ℝ)} (hC : IsCompact C) (z : S) (c : ℝ) :
    IsCompact (frozenSlice C z c) :=
  hC.inter_right (frozenConstraint_isClosed z c)

theorem frozenConstraint_convex (z : S) (c : ℝ) :
    Convex ℝ (frozenConstraint z c) := by
  intro f hf g hg a b _ _ _ x
  change a * f (z * x) + b * g (z * x) = c * (a * f x + b * g x)
  rw [hf x, hg x]
  ring

theorem frozenSlice_convex {C : Set (S → ℝ)} (hC : Convex ℝ C) (z : S) (c : ℝ) :
    Convex ℝ (frozenSlice C z c) :=
  hC.inter (frozenConstraint_convex z c)

theorem normalizedTranslate_mem_frozenConstraint {z w : S} {c : ℝ} {f : S → ℝ}
    (hf : f ∈ frozenConstraint z c) :
    normalizedTranslate w f ∈ frozenConstraint z c := by
  intro x
  change f (w * (z * x)) / f w = c * (f (w * x) / f w)
  rw [show w * (z * x) = z * (w * x) by ac_rfl, hf (w * x)]
  ring

theorem frozenSlice_mapsTo_normalizedTranslate {C : Set (S → ℝ)} {z w : S} {c : ℝ}
    (hC : MapsTo (normalizedTranslate w) C C) :
    MapsTo (normalizedTranslate w) (frozenSlice C z c) (frozenSlice C z c) := by
  intro f hf
  exact ⟨hC hf.1, normalizedTranslate_mem_frozenConstraint hf.2⟩

theorem frozenConstraint_value {z : S} {c : ℝ} {f : S → ℝ}
    (hf : f ∈ frozenConstraint z c) (hf1 : f 1 = 1) : f z = c := by
  simpa only [mul_one, hf1] using hf 1

theorem frozenConstraint_normalizedTranslate_eq {z : S} {c : ℝ} {f : S → ℝ}
    (hf : f ∈ frozenConstraint z c) (hf1 : f 1 = 1) (hfz : f z ≠ 0) :
    normalizedTranslate z f = f := by
  funext x
  change f (z * x) / f z = f x
  rw [hf x, ← frozenConstraint_value hf hf1]
  exact mul_div_cancel_left₀ (f x) hfz

theorem normalizedTranslate_eq_mem_frozenConstraint {z : S} {f : S → ℝ}
    (hfz : f z ≠ 0) (hf : normalizedTranslate z f = f) :
    f ∈ frozenConstraint z (f z) := by
  intro x
  have hx : f (z * x) / f z = f x := congrFun hf x
  exact (div_eq_iff hfz).mp hx |>.trans (mul_comm _ _)

theorem normalizedTranslate_eq_nonzero {z : S} {f : S → ℝ}
    (hf1 : f 1 = 1) (hf : normalizedTranslate z f = f) : f z ≠ 0 := by
  intro hfz
  have hx := congrFun hf 1
  simp [normalizedTranslate, hfz, hf1] at hx

theorem normalizedTranslate_eq_mem_frozenConstraint_of_normalized {z : S} {f : S → ℝ}
    (hf1 : f 1 = 1) (hf : normalizedTranslate z f = f) :
    f ∈ frozenConstraint z (f z) :=
  normalizedTranslate_eq_mem_frozenConstraint (normalizedTranslate_eq_nonzero hf1 hf) hf

theorem normalizedTranslate_eq_mem_frozenSlice {C : Set (S → ℝ)} {z : S} {f : S → ℝ}
    (hfC : f ∈ C) (hf1 : f 1 = 1) (hf : normalizedTranslate z f = f) :
    f ∈ frozenSlice C z (f z) :=
  ⟨hfC, normalizedTranslate_eq_mem_frozenConstraint_of_normalized hf1 hf⟩

/-- Every finite collection of multiplication identities holds throughout a
nonempty compact convex subset that remains invariant under all translates. -/
theorem exists_finite_multiplicative_slice {K : Set (S → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (hKnorm : ∀ f ∈ K, f 1 = 1)
    (hKnonzero : ∀ f ∈ K, ∀ z : S, z ≠ 0 → f z ≠ 0)
    (hKmap : ∀ z : S, z ≠ 0 → MapsTo (normalizedTranslate z) K K)
    (t : Finset {z : S // z ≠ 0}) :
    ∃ C : Set (S → ℝ), C ⊆ K ∧ C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      (∀ z : S, z ≠ 0 → MapsTo (normalizedTranslate z) C C) ∧
      ∀ f ∈ C, ∀ z ∈ t, ∀ x, f (z.val * x) = f z.val * f x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      exact ⟨K, Subset.rfl, hKne, hKcompact, hKconvex, hKmap, by simp⟩
  | @insert z t hzt ih =>
      obtain ⟨C, hCK, hCne, hCcompact, hCconvex, hCmap, hCt⟩ := ih
      let P : C → C := fun f =>
        ⟨normalizedTranslate z.val f.val, hCmap z.val z.property f.property⟩
      have hP : Continuous P := by
        apply Continuous.subtype_mk
        exact normalizedTranslate_continuousOn z.val
          (fun f hf => hKnonzero f (hCK hf) z.val z.property)
      obtain ⟨g, hg⟩ := compact_convex_fixedPoint_of_continuous
        hCcompact hCconvex hCne P hP
      have hg' : normalizedTranslate z.val g.val = g.val := congrArg Subtype.val hg
      let c : ℝ := g.val z.val
      let D := frozenSlice C z.val c
      have hDC : D ⊆ C := fun _ hf => hf.1
      have hDK : D ⊆ K := hDC.trans hCK
      refine ⟨D, hDK, ?_, frozenSlice_isCompact hCcompact z.val c,
        frozenSlice_convex hCconvex z.val c, ?_, ?_⟩
      · exact ⟨g.val, normalizedTranslate_eq_mem_frozenSlice g.property
          (hKnorm g.val (hCK g.property)) hg'⟩
      · intro w hw
        exact frozenSlice_mapsTo_normalizedTranslate (hCmap w hw)
      · intro f hf w hw x
        rcases Finset.mem_insert.mp hw with rfl | hwt
        · have hfc : f w.val = c := frozenConstraint_value hf.2 (hKnorm f (hDK hf))
          rw [hfc]
          exact hf.2 x
        · exact hCt f (hDC hf) w hwt x

/-- A compact convex normalized state space invariant under multiplication
translates contains a multiplicative state. Frozen eigenvalue slices preserve
convexity at each finite fixed-point step. -/
theorem exists_multiplicative_of_invariant_states {K : Set (S → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (hKnorm : ∀ f ∈ K, f 1 = 1) (hKzero : ∀ f ∈ K, f 0 = 0)
    (hKnonzero : ∀ f ∈ K, ∀ z : S, z ≠ 0 → f z ≠ 0)
    (hKmap : ∀ z : S, z ≠ 0 → MapsTo (normalizedTranslate z) K K) :
    ∃ f ∈ K, ∀ x y, f (x * y) = f x * f y := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKcompact
  let F : {z : S // z ≠ 0} → Set K :=
    fun z => {f | ∀ x, f.val (z.val * x) = f.val z.val * f.val x}
  have hFclosed (z : {z : S // z ≠ 0}) : IsClosed (F z) := by
    change IsClosed {f : K | ∀ x, f.val (z.val * x) = f.val z.val * f.val x}
    simp only [ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_eq ((continuous_apply (z.val * x)).comp continuous_subtype_val)
        (((continuous_apply z.val).comp continuous_subtype_val).mul
          ((continuous_apply x).comp continuous_subtype_val))
  have hFfinite (t : Finset {z : S // z ≠ 0}) : (⋂ z ∈ t, F z).Nonempty := by
    obtain ⟨C, hCK, hCne, _, _, _, hCt⟩ := exists_finite_multiplicative_slice
      hKcompact hKconvex hKne hKnorm hKnonzero hKmap t
    obtain ⟨f, hf⟩ := hCne
    refine ⟨⟨f, hCK hf⟩, ?_⟩
    simp only [mem_iInter]
    intro z hz
    exact hCt f hf z hz
  obtain ⟨f, hf⟩ := CompactSpace.iInter_nonempty hFclosed hFfinite
  refine ⟨f.val, f.property, fun x y => ?_⟩
  by_cases hx : x = 0
  · simp [hx, hKzero f.val f.property]
  · exact mem_iInter.mp hf ⟨x, hx⟩ y

/-- Appendix A.2 for a ranked restriction semiring: once the preliminary
normalized state set is nonempty, it contains a multiplicative state. -/
theorem normalizedStates_exists_multiplicative [Preorder S]
    (R : S → ℕ) (d : S) (k : ℝ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hmulmono : ∀ z x y : S, x ≤ y → z * x ≤ z * y)
    (hdom : ∀ z x : S, z * x ≤ (R x : S) * z)
    (hne : (normalizedStates (fun x => (R x : ℝ)) d k).Nonempty) :
    ∃ f ∈ normalizedStates (fun x => (R x : ℝ)) d k,
      ∀ x y, f (x * y) = f x * f y := by
  apply exists_multiplicative_of_invariant_states
    (normalizedStates_isCompact _ d k) (normalizedStates_convex _ d k) hne
  · exact fun _ hf => hf.2.1
  · exact fun _ hf => state_zero hf
  · intro f hf z hz
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (state_one_le hf (hunit z hz)))
  · intro z hz f hf
    exact state_rescale hf z (hunit z hz) (hmulmono z) (hdom z)

/-- The multiplicative state as a normalized monotone semiring homomorphism,
with the original rank bounds and detector inequality preserved. -/
theorem exists_monotone_semiringHom_of_normalizedStates [Preorder S]
    (R : S → ℕ) (d : S) (k : ℝ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hmulmono : ∀ z x y : S, x ≤ y → z * x ≤ z * y)
    (hdom : ∀ z x : S, z * x ≤ (R x : S) * z)
    (hne : (normalizedStates (fun x => (R x : ℝ)) d k).Nonempty) :
    ∃ χ : S →+* ℝ, Monotone χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ R x) ∧ k ≤ χ d := by
  obtain ⟨f, hf, hfmul⟩ :=
    normalizedStates_exists_multiplicative R d k hunit hmulmono hdom hne
  let χ : S →+* ℝ :=
    { toFun := f
      map_zero' := state_zero hf
      map_one' := hf.2.1
      map_add' := hf.2.2.1
      map_mul' := hfmul }
  refine ⟨χ, ?_, hf.1, ?_⟩
  · intro x y hxy
    exact hf.2.2.2.1 x y hxy
  · simpa only [χ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      mul_one, hf.2.1] using hf.2.2.2.2 1

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.Asymptotic
section
/-! # From finite height bounds to arithmetic exponents

Evaluate the finite bound at base sizes `2 ^ k`. Rounding each dimension
up only increases its logarithmic load. The logarithm of a constant in
a polynomial cost bound contributes a fixed additive term, which disappears
when the inequality holds at every dyadic scale.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

noncomputable section

/-- Logarithmic site loads at the three rounded wire dimensions of base size `N`. -/
def scaledLoads (N : ℕ) (w12 w23 w31 : ℝ) : Fin 3 → ℝ :=
  loads (Real.logb 2 (wireDimension N w12)) (Real.logb 2 (wireDimension N w23))
    (Real.logb 2 (wireDimension N w31))

/-- The dyadic loads dominate the real weights multiplied by the scale exponent. -/
theorem dyadic_load_le (k : ℕ) (w12 w23 w31 : ℝ) (i : Fin 3) :
    (k : ℝ) * loads w12 w23 w31 i ≤ scaledLoads (2 ^ k) w12 w23 w31 i := by
  fin_cases i <;> dsimp [scaledLoads, loads] <;> rw [mul_add] <;>
    exact add_le_add (dyadic_wireDimension_log_ge _ _) (dyadic_wireDimension_log_ge _ _)

/-- A uniform polynomial bound at dyadic scales forces the growth exponent
to dominate the slope, independently of the multiplicative constant. -/
theorem le_of_dyadic_log_bound {u τ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (k : ℝ) * u ≤ Real.logb 2 (C * ((2 ^ k : ℕ) : ℝ) ^ (τ + ε))) : u ≤ τ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨C, hC, hk⟩ := h ε hε
  by_contra! hlt
  obtain ⟨k, hlarge⟩ := exists_lt_nsmul (sub_pos.mpr hlt) (Real.logb 2 C)
  rw [nsmul_eq_mul] at hlarge
  have hbound := hk k
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_mul hC.ne' (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hbound
  nlinarith only [hlarge, hbound]

/-- A polynomial upper bound on the finite height-test parameter implies
the corresponding test on exponent loads, with all positive slack removed. -/
theorem heightTest_of_polynomial_bound {w12 w23 w31 τ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      HeightTest (scaledLoads N w12 w23 w31) (Real.logb 2 (C * (N : ℝ) ^ (τ + ε)))) :
    HeightTest (loads w12 w23 w31) τ := by
  intro a ha
  let M := ∑ i, a i * loads w12 w23 w31 i
  let D := ∑ i, Real.sqrt (1 + a i ^ 2) - 1
  have hD : 0 < D := heightDenom_pos a
  change M ≤ τ * D
  apply (div_le_iff₀ hD).mp
  apply le_of_dyadic_log_bound
  intro ε hε
  obtain ⟨C, hC, hN⟩ := h ε hε
  refine ⟨C, hC, fun k => ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hD]
  have hstep : (k : ℝ) * M ≤ ∑ i, a i * scaledLoads (2 ^ k) w12 w23 w31 i := by
    dsimp only [M]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (dyadic_load_le k _ _ _ i) (ha i).le
  exact hstep.trans (hN (2 ^ k) (Nat.one_le_pow _ _ (by decide)) a ha)

/-- Height tests pass to the infimum of any nonempty set of admissible exponents. -/
theorem heightTest_sInf {m : Fin 3 → ℝ} {S : Set ℝ} (hS : S.Nonempty)
    (h : ∀ τ ∈ S, HeightTest m τ) : HeightTest m (sInf S) := by
  intro a ha
  have hD := heightDenom_pos a
  apply (div_le_iff₀ hD).mp
  exact le_csInf hS fun τ hτ => (div_le_iff₀ hD).mpr (h τ hτ a ha)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.Fermion.PascalBinet
section
/-! # Cauchy–Binet factorization of the fermion Gram minors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset Matrix

private theorem stateMinor_of_card (f : ℕ → ℕ → ℤ) {I J : Finset ℕ} {k : ℕ}
    (hI : I.card = k) (hJ : J.card = k) :
    stateMinor f I J =
      (Matrix.of fun i j : Fin k ↦ f (I.orderEmbOfFin hI i) (J.orderEmbOfFin hJ j)).det := by
  subst k
  rw [stateMinor, dite_eq_left hJ]

private theorem sum_powersetCard_fin_val {M : Type*} [AddCommMonoid M] (N k : ℕ)
    (F : Finset ℕ → M) :
    ∑ S ∈ (univ : Finset (Fin N)).powersetCard k, F (S.map Fin.valEmbedding) =
      ∑ S ∈ (range N).powersetCard k, F S := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, powersetCard_map, sum_map]
  rfl

/-- Sorted column indices of a subset of `Fin N` agree with the sorted natural indices. -/
private theorem orderEmb_map_val {N k : ℕ} (S : Finset (Fin N)) (hS : S.card = k)
    (i : Fin k) :
    (S.orderEmbOfFin hS i : ℕ) =
      (S.map Fin.valEmbedding).orderEmbOfFin ((card_map _).trans hS) i := by
  apply congrFun (orderEmbOfFin_unique _ _ (Fin.val_strictMono.comp (S.orderEmbOfFin hS).strictMono))
  intro j
  exact mem_map.mpr ⟨_, S.orderEmbOfFin_mem hS j, rfl⟩

/-- The fully contracted binomial minor factors through the exterior Pascal matrix.
The cutoff can be chosen using the largest occupied mode of the left state alone. -/
theorem pascal_gram_minor {N : ℕ} {I J : Finset ℕ} (hI : I ⊆ range N) :
    stateMinor (fun i j ↦ ((i + j).choose i : ℤ)) I J =
      ∑ S ∈ (range N).powerset, pascalMinor I S * pascalMinor J S := by
  classical
  by_cases hJ : J.card = I.card
  · let A : Matrix (Fin I.card) (Fin N) ℤ :=
      Matrix.of fun i k ↦ ((I.orderEmbOfFin rfl i).choose k : ℤ)
    let B : Matrix (Fin I.card) (Fin N) ℤ :=
      Matrix.of fun j k ↦ ((J.orderEmbOfFin hJ j).choose k : ℤ)
    have hgram : stateMinor (fun i j ↦ ((i + j).choose i : ℤ)) I J = (A * B.transpose).det := by
      rw [stateMinor_of_card _ rfl hJ]
      congr 1
      ext i j
      change _ = ∑ k : Fin N, _
      exact ((Fin.sum_univ_eq_sum_range _ _).trans <|
        pascal_gram_entry (j := J.orderEmbOfFin hJ j) (mem_range.mp (hI (I.orderEmbOfFin_mem rfl i)))).symm
    rw [hgram, Problem336.CauchyBinet.det_mul_eq_sum_principal_minors, Fintype.card_fin]
    let F := fun S ↦ pascalMinor I S * pascalMinor J S
    calc
      _ = ∑ S ∈ (univ : Finset (Fin N)).powersetCard I.card, F (S.map Fin.valEmbedding) := by
        apply sum_congr rfl
        intro S hS
        have hc := (mem_powersetCard.mp hS).2
        let e := (S.orderIsoOfFin hc).toEquiv
        let col := fun i : Fin I.card ↦ S.orderEmbOfFin hc i
        have hA : (A.submatrix id col).det = pascalMinor I (S.map Fin.valEmbedding) := by
          rw [pascalMinor, stateMinor_of_card _ rfl ((card_map _).trans hc)]
          congr 1
          ext i j
          simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, A, col, orderEmb_map_val]
        have hB : (B.submatrix id col).det = pascalMinor J (S.map Fin.valEmbedding) := by
          rw [pascalMinor, stateMinor_of_card _ hJ ((card_map _).trans hc)]
          congr 1
          ext i j
          simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, B, col, orderEmb_map_val]
        rw [← Matrix.det_submatrix_equiv_self e]
        change ((B.transpose * A).submatrix col col).det = _
        rw [← Matrix.submatrix_mul_equiv B.transpose A col (Equiv.refl _) col, Matrix.det_mul]
        change ((B.submatrix id col).transpose).det * (A.submatrix id col).det = _
        rw [Matrix.det_transpose, hA, hB, mul_comm]
      _ = ∑ S ∈ (range N).powersetCard I.card, F S := sum_powersetCard_fin_val ..
      _ = _ := by
        apply sum_subset (by simp [powersetCard_eq_filter])
        intro S hS hout
        have hc : S.card ≠ I.card := fun h ↦ hout (mem_powersetCard.mpr ⟨mem_powerset.mp hS, h⟩)
        simp [F, pascalMinor, stateMinor, hc]
  · rw [stateMinor, dite_eq_right hJ]
    symm
    apply sum_eq_zero
    intro S _
    by_cases hS : S.card = I.card
    · have hSJ : S.card ≠ J.card := fun h ↦ hJ (h.symm.trans hS)
      simp [pascalMinor, stateMinor, hSJ]
    · simp [pascalMinor, stateMinor, hS]

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end
end
