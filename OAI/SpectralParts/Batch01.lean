module
-- Split at an original section boundary. See NOTICE and audit/line-limits.md.
public import OAI.SpectralParts.Batch01First

@[expose] public section
-- PART OAI.SpectralParts.P07
section


-- MODULE OAI.Fused.B0035ba
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchPruneMap
section
/-! # Specializing table entries in a single ordered pruning

The tree and all its edge dimensions are shared across evaluations of the input tables.
Specializing a table by a homomorphism commutes with contraction at every boundary assignment.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V K R : Type*} {d : V → ℕ}

namespace OrderedTensorTree

/-- Apply a scalar map to each table entry, preserving the ordered tree. -/
def map (f : K → R) : {q : ℕ} → OrderedTensorTree K d q → OrderedTensorTree R d q
  | _, .scalar v => .scalar (fun o => f (v o))
  | _, .stub j M => .stub j (fun o a => f (M o a))
  | _, .unary M t => .unary (fun o a => f (M o a)) (t.map f)
  | _, .branch B t u => .branch (fun o a b => f (B o a b)) (t.map f) (u.map f)

theorem eval_map [CommSemiring K] [CommSemiring R] (f : K →+* R) {q : ℕ}
    (t : OrderedTensorTree K d q) (x : ∀ j, Fin (d j)) (o : Fin q) :
    (t.map f).eval x o = f (t.eval x o) := by
  induction t with
  | scalar => rfl
  | stub => simp [map, eval, linEval, boundaryValue, apply_ite]
  | unary _ _ ih => simp [map, eval, linEval, ih]
  | branch _ _ _ ih jh => simp [map, eval, triEval, ih, jh]

end OrderedTensorTree

namespace TrivalentTree

/-- Apply a scalar map to every trivalent table. The ports retain their labels and dimensions. -/
def map (f : K → R) : {q : ℕ} → TrivalentTree K d q → TrivalentTree R d q
  | _, .port j => .port j
  | _, .branch B t u => .branch (fun o a b => f (B o a b)) (t.map f) (u.map f)

@[simp] theorem labels_map (f : K → R) {q : ℕ} (t : TrivalentTree K d q) :
    (t.map f).labels = t.labels := by induction t <;> simp [map, labels, *]

@[simp] theorem vertices_map (f : K → R) {q : ℕ} (t : TrivalentTree K d q) :
    (t.map f).vertices = t.vertices := by induction t <;> simp [map, vertices, *]

@[simp] theorem bounded_map (f : K → R) {q m : ℕ} (t : TrivalentTree K d q) :
    (t.map f).Bounded m ↔ t.Bounded m := by induction t <;> simp [map, Bounded, *]

theorem eval_map [CommSemiring K] [CommSemiring R] (f : K →+* R) {q : ℕ}
    (t : TrivalentTree K d q) (x : ∀ j, Fin (d j)) (o : Fin q) :
    (t.map f).eval x o = f (t.eval x o) := by
  induction t with
  | port v => by_cases h : o = x v <;> simp [map, eval, boundaryValue, h]
  | branch _ _ _ ih jh => simp [map, eval, triEval, ih, jh]

end TrivalentTree

/-- A pruning obtained with symbolic entries specializes simultaneously over all
homomorphisms into a commutative semiring. -/
theorem OrderedTensorTree.trivalent_pruning_specializes [CommSemiring K] [CommSemiring R]
    {q m : ℕ} (t : OrderedTensorTree K d q) (h : t.Bounded m) (hports : 2 ≤ t.labels.length) :
    ∃ u : TrivalentTree K d q, u.labels = t.labels ∧ u.Bounded m ∧
      u.vertices + 2 = t.labels.length + 1 ∧ ∀ (f : K →+* R) x,
        (u.map f).eval x = (t.map f).eval x := by
  obtain ⟨u, hl, hb, hv, he⟩ := t.trivalent_pruning h hports
  refine ⟨u, hl, hb, hv, fun f x => ?_⟩
  funext o
  rw [TrivalentTree.eval_map, OrderedTensorTree.eval_map, he]

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchEntries
section
/-! # The table entries of a trivalent patch

Each entry has an address identifying its vertex and the values at the three
incident ports. A common dimension bound gives at most its cube per vertex.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V K : Type*} {d : V → ℕ}

namespace TrivalentTree

/-- Addresses of scalar table entries at the internal vertices. -/
def Entry : {q : ℕ} → TrivalentTree K d q → Type
  | _, .port _ => Empty
  | q, .branch (i := i) (j := j) _ t u =>
    (Fin q × Fin i × Fin j) ⊕ (Entry t ⊕ Entry u)

instance instFintypeEntry : {q : ℕ} → (t : TrivalentTree K d q) → Fintype t.Entry
  | _, .port _ => inferInstanceAs (Fintype Empty)
  | q, .branch (i := i) (j := j) _ t u => by
    letI := instFintypeEntry t
    letI := instFintypeEntry u
    exact inferInstanceAs (Fintype ((Fin q × Fin i × Fin j) ⊕ (Entry t ⊕ Entry u)))

/-- Read the three-index table at a given address. -/
def entry : {q : ℕ} → (t : TrivalentTree K d q) → t.Entry → K
  | _, .port _ => Empty.elim
  | _, .branch B t u => Sum.elim (fun p ↦ B p.1 p.2.1 p.2.2) (Sum.elim t.entry u.entry)

theorem output_bounded {q D : ℕ} (t : TrivalentTree K d q) (h : t.Bounded D) : q ≤ D := by
  cases t with
  | port => exact h
  | branch => exact h.1

/-- A uniform cost estimate for enumerating all entries is cubic in the
maximum bond dimension, irrespective of the shape of the tree. -/
theorem card_entry_le {q D : ℕ} (t : TrivalentTree K d q) (h : t.Bounded D) :
    Fintype.card t.Entry ≤ t.vertices * D ^ 3 := by
  induction t with
  | port =>
    change @Fintype.card Empty _ ≤ 0 * D ^ 3
    rw [Fintype.card_of_isEmpty, Nat.zero_mul]
  | @branch q i j B t u ih jh =>
    obtain ⟨hq, ht, hu⟩ := h
    have hroot := Nat.mul_le_mul hq (Nat.mul_le_mul (t.output_bounded ht) (u.output_bounded hu))
    change Fintype.card ((Fin q × Fin i × Fin j) ⊕ (t.Entry ⊕ u.Entry)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, vertices, Nat.add_mul,
      one_mul]
    have hc : q * (i * j) ≤ D ^ 3 := by simpa [pow_succ, Nat.mul_assoc] using hroot
    have hl := ih ht
    have hr := jh hu
    omega

end TrivalentTree

namespace OrderedTensorTree

/-- The number of contraction levels bounds the number of successive
coefficient-table operations on any path in the pruning algorithm. -/
def height : {q : ℕ} → OrderedTensorTree K d q → ℕ
  | _, .scalar _ | _, .stub _ _ => 0
  | _, .unary _ t => t.height + 1
  | _, .branch _ t u => max t.height u.height + 1

end OrderedTensorTree

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTriangulation
section
/-! # Completing noncrossing wires to a triangulation

A triangulation rooted at the closing polygon side splits a vertex interval
at a third corner. The maximal neighbour of the left endpoint determines a
split such that every prescribed chord belongs to one of the two intervals.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset

/-- The rooted dual of a triangulation, including the polygon sides as leaves. -/
inductive Triangulation : ℕ → ℕ → Type
  | side (lo : ℕ) : Triangulation lo (lo+1)
  | split {lo mid hi : ℕ} (h₁ : lo < mid) (h₂ : mid < hi)
      (left : Triangulation lo mid) (right : Triangulation mid hi) : Triangulation lo hi

namespace Triangulation

/-- Sorted vertex pairs of every rooted side, both boundary and internal. -/
def edges {lo hi : ℕ} (T : Triangulation lo hi) : Finset (ℕ × ℕ) :=
  match T with
  | .side lo => {(lo, lo+1)}
  | .split (lo := lo) (hi := hi) _ _ left right => insert (lo,hi) (left.edges ∪ right.edges)

def HasEdge {lo hi : ℕ} (T : Triangulation lo hi) (a b : ℕ) := (a,b) ∈ T.edges

theorem mem_edges {lo hi a b : ℕ} {T : Triangulation lo hi} :
    (a,b) ∈ T.edges ↔ T.HasEdge a b := Iff.rfl

@[simp] theorem side_hasEdge {lo a b : ℕ} :
    (side lo).HasEdge a b ↔ a=lo ∧ b=lo+1 := by simp [HasEdge, edges]

@[simp] theorem split_hasEdge {lo mid hi a b : ℕ} {hl : lo < mid} {hr : mid < hi}
    {l : Triangulation lo mid} {r : Triangulation mid hi} :
    (split hl hr l r).HasEdge a b ↔ (a=lo ∧ b=hi) ∨ l.HasEdge a b ∨ r.HasEdge a b := by
  simp [HasEdge, edges]

@[simp] theorem root_mem {lo hi : ℕ} (T : Triangulation lo hi) : (lo,hi) ∈ T.edges := by
  cases T <;> simp [edges]

theorem bounds_of_mem_edges {lo hi a b : ℕ} (T : Triangulation lo hi)
    (h : (a,b) ∈ T.edges) : lo ≤ a ∧ a < b ∧ b ≤ hi := by
  induction T with
  | side lo =>
    obtain ⟨rfl,rfl⟩ := side_hasEdge.mp h
    omega
  | split hl hr l r ihl ihr =>
    rcases split_hasEdge.mp h with ⟨rfl,rfl⟩ | hx | hx
    · omega
    · obtain ⟨_,_,_⟩ := ihl hx
      omega
    · obtain ⟨_,_,_⟩ := ihr hx
      omega

/-- The two recursive edge sets are disjoint, so each prescribed wire has
a unique node to which its equality test can be assigned. -/
theorem disjoint_branches {lo mid hi : ℕ} (l : Triangulation lo mid) (r : Triangulation mid hi) :
    Disjoint l.edges r.edges := by
  apply disjoint_left.mpr
  rintro ⟨a,b⟩ hl hr
  have := l.bounds_of_mem_edges hl
  have := r.bounds_of_mem_edges hr
  omega

end Triangulation

/-- Every set of noncrossing sorted chords in an interval is contained in
a rooted triangulation on that same vertex order. -/
theorem exists_triangulation (W : ℕ → ℕ → Prop)
    (hW : ∀ a b c d, W a c → W b d → a<b → b<c → c<d → False)
    (lo hi : ℕ) (h : lo < hi) :
    ∃ T : Triangulation lo hi, ∀ a b, lo ≤ a → a < b → b ≤ hi → W a b → T.HasEdge a b := by
  classical
  by_cases he : hi = lo+1
  · subst hi
    refine ⟨.side lo, fun a b ha hab hb _ ↦ Triangulation.side_hasEdge.mpr ?_⟩
    omega
  let S := (range hi).filter (fun v ↦ lo < v ∧ (v=lo+1 ∨ W lo v))
  have hs : lo+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), by simp⟩
  let m := S.max' ⟨_,hs⟩
  obtain ⟨hmt, hlm, hmW⟩ := mem_filter.mp (S.max'_mem ⟨_,hs⟩)
  have hml : lo < m := hlm
  have hmr : m < hi := mem_range.mp hmt
  obtain ⟨l,hl⟩ := exists_triangulation W hW lo m hml
  obtain ⟨r,hr⟩ := exists_triangulation W hW m hi hmr
  refine ⟨.split hml hmr l r, fun a b ha hab hb hw ↦ Triangulation.split_hasEdge.mpr ?_⟩
  by_cases he : a=lo ∧ b=hi
  · exact Or.inl he
  by_cases hb' : b ≤ m
  · exact Or.inr (Or.inl (hl _ _ ha hab hb' hw))
  by_cases ha' : m ≤ a
  · exact Or.inr (Or.inr (hr _ _ ha' hab hb hw))
  exfalso
  by_cases hal : a=lo
  · subst a
    apply hb'
    apply S.le_max'
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hab, Or.inr hw⟩
  · change m = lo+1 ∨ W lo m at hmW
    rcases hmW with he | hmW
    · omega
    · exact hW lo a m b hmW hw (by omega) (by omega) (by omega)
termination_by hi-lo
decreasing_by
  · change m - lo < hi - lo
    omega
  · change hi - m < hi - lo
    omega

/-- Complete the positive-width wires of a polygon whose ordered vertices are
indexed by `Fin k`. The closing side runs from vertex zero to vertex `k-1`. -/
theorem exists_triangulation_fin {k : ℕ} (hk : 2 ≤ k) (W : Fin k → Fin k → Prop)
    (hW : ∀ a b c d, W a c → W b d → a<b → b<c → c<d → False) :
    ∃ T : Triangulation 0 (k-1), ∀ a b : Fin k, a < b → W a b → T.HasEdge a.val b.val := by
  let E (a b : ℕ) := ∃ x y : Fin k, x.val = a ∧ y.val = b ∧ W x y
  have hE (a b c d : ℕ) (hac : E a c) (hbd : E b d) (hab : a<b) (hbc : b<c)
      (hcd : c<d) : False := by
    obtain ⟨p,r,rfl,rfl,hpr⟩ := hac
    obtain ⟨q,s,rfl,rfl,hqs⟩ := hbd
    exact hW p q r s hpr hqs hab hbc hcd
  obtain ⟨T,hT⟩ := exists_triangulation E hE 0 (k-1) (by omega)
  exact ⟨T, fun a b hab h ↦ hT _ _ (Nat.zero_le _) hab (by have := b.isLt; omega)
    ⟨a,b,rfl,rfl,h⟩⟩

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0036
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.MultinomialExpansion
section
/-! # Counting exponent vectors in a multinomial expansion

The degree-`m` terms in a power of a finite sum are indexed by the functions
in `Finset.piAntidiag univ m`. The number of such profiles grows polynomially
in `m`, and each coefficient is bounded by the total number of words.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Placing every letter at a single index gives a degree profile. -/
theorem degreeProfiles_nonempty [Nonempty ι] (m : ℕ) :
    (piAntidiag (univ : Finset ι) m).Nonempty := by
  let i := Classical.arbitrary ι
  refine ⟨fun j ↦ if j = i then m else 0, ?_⟩
  simp

/-- Each entry of a degree profile lies between zero and its total degree. -/
theorem degreeProfiles_card_le (m : ℕ) :
    (piAntidiag (univ : Finset ι) m).card ≤ (m + 1) ^ Fintype.card ι := by
  let S := piAntidiag (univ : Finset ι) m
  let encode (k : S) (i : ι) : Fin (m + 1) :=
    ⟨k.val i, Nat.lt_succ_of_le (by
      rw [← (mem_piAntidiag.mp k.property).1]
      exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i))⟩
  have h : Function.Injective encode := by
    intro k l hkl
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun hkl i)
  simpa [S] using Fintype.card_le_of_injective encode h

/-- Each multinomial coefficient counts a subset of the length-`m` words. -/
theorem multinomial_le_wordCount {m : ℕ} {k : ι → ℕ}
    (hk : k ∈ piAntidiag univ m) :
    Nat.multinomial univ k ≤ Fintype.card ι ^ m := by
  have htotal : Fintype.card ι ^ m = ∑ q ∈ piAntidiag (univ : Finset ι) m,
      Nat.multinomial univ q := by
    simpa using sum_pow_eq_sum_piAntidiag (univ : Finset ι) (fun _ ↦ (1 : ℕ)) m
  rw [htotal]
  exact single_le_sum (fun _ _ ↦ Nat.zero_le _) hk

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SubadditiveSpectralBound
section
/-!
# Ordinary sums at the diagonal exponent

A multiplicative subadditive evaluation bounded by `n^p` on the positive
naturals satisfies the corresponding finite-sum bound with coefficient
`L^p`. In each power of the sum there are polynomially many exponent profiles.
Each multinomial coefficient costs at most `(L^p)^m`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset
open scoped NNReal

variable {A ι : Type*} [CommSemiring A] [Fintype ι] [Nonempty ι]
variable (v : A →* ℝ≥0) {p : ℝ} (hp : 0 ≤ p)
  (hadd : ∀ x y, v (x + y) ≤ v x + v y)
  (hnat : ∀ n : ℕ, 0 < n → v (n : A) ≤ (n : ℝ≥0) ^ p)

omit [Nonempty ι] in
include hp hnat in
private theorem spectralMonomial_le (x : ι → A) {B : ℝ≥0} (hx : ∀ i, v (x i) ≤ B)
    {m : ℕ} {k : ι → ℕ} (hdeg : ∑ i, k i = m)
    (hcoeff : Nat.multinomial univ k ≤ Fintype.card ι ^ m) :
    v ((Nat.multinomial univ k : A) * ∏ i, (x i) ^ k i) ≤
      ((Fintype.card ι : ℝ≥0) ^ p * B) ^ m := by
  have hc := hnat _ (Nat.multinomial_pos univ k)
  have hcoef' : (Nat.multinomial univ k : ℝ≥0) ≤ (Fintype.card ι : ℝ≥0) ^ m := by
    exact_mod_cast hcoeff
  have hpow : ((Fintype.card ι : ℝ≥0) ^ m) ^ p = ((Fintype.card ι : ℝ≥0) ^ p)^m := by
    rw [← NNReal.rpow_natCast_mul, mul_comm (m : ℝ) p, NNReal.rpow_mul_natCast]
  have hprod : ∏ i, (v (x i)) ^ k i ≤ B ^ m := calc
    _ ≤ ∏ i, B ^ k i := Finset.prod_le_prod fun i _ => by gcongr; exact hx i
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, hdeg]
  simp only [map_mul, map_prod, map_pow, mul_pow]
  exact mul_le_mul' (hc.trans ((NNReal.rpow_le_rpow hcoef' hp).trans_eq hpow)) hprod

include hp hadd hnat in
/-- A multiplicative subadditive evaluation pays at most the diagonal price
times the greatest summand value in every nonempty finite sum. -/
theorem subadditiveSpectral_sum_le (x : ι → A) {B : ℝ≥0} (hx : ∀ i, v (x i) ≤ B) :
    v (∑ i, x i) ≤ (Fintype.card ι : ℝ≥0) ^ p * B := by
  classical
  apply nnreal_le_of_pow_le_polynomial_mul_pow (Fintype.card ι)
  intro m _
  let profiles := (univ : Finset ι).piAntidiag m
  let term (k : ι → ℕ) := (Nat.multinomial univ k : A) * ∏ i, (x i)^k i
  have hcard : (profiles.card : ℝ≥0) ≤ ((m : ℝ≥0) + 1) ^ Fintype.card ι := by
    exact_mod_cast degreeProfiles_card_le (ι := ι) m
  calc
    v (∑ i, x i) ^ m = v (∑ k ∈ profiles, term k) := by
      rw [← map_pow, Finset.sum_pow_eq_sum_piAntidiag]
    _ ≤ ∑ k ∈ profiles, v (term k) :=
      Finset.le_sum_nonempty_of_subadditive v hadd (degreeProfiles_nonempty (ι := ι) m) term
    _ ≤ ∑ _k ∈ profiles, ((Fintype.card ι : ℝ≥0) ^ p * B) ^ m := by
      apply Finset.sum_le_sum
      intro k hk
      exact spectralMonomial_le v hp hnat x hx (Finset.mem_piAntidiag.mp hk).1
        (multinomial_le_wordCount hk)
    _ = (profiles.card : ℝ≥0) * ((Fintype.card ι : ℝ≥0) ^ p * B) ^ m := by simp
    _ ≤ _ := by gcongr

include hp hadd hnat in
/-- The binary case of the exact finite-sum bound. -/
theorem subadditiveSpectral_add_le (a b : A) :
    v (a + b) ≤ (2 : ℝ≥0) ^ p * max (v a) (v b) := by
  have h := subadditiveSpectral_sum_le v hp hadd hnat ![a, b] (B := max (v a) (v b)) (by
    intro i
    fin_cases i <;> simp)
  simpa [Fin.sum_univ_two] using h

include hp hadd hnat in
/-- Taking logarithms selects a positive summand at the diagonal price
`p * log₂ L`, including the case of a vanishing diagonal exponent. -/
theorem subadditiveSpectral_exists_logb_summand (x : ι → A) (hs : 0 < v (∑ i, x i)) :
    ∃ i, 0 < v (x i) ∧ Real.logb 2 (v (∑ j, x j)) ≤
      Real.logb 2 (v (x i)) + p * Real.logb 2 (Fintype.card ι) := by
  classical
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => v (x j)
  have h := subadditiveSpectral_sum_le v hp hadd hnat x hi
  have hi' : 0 < v (x i) := pos_of_mul_pos_right (hs.trans_le h) (by positivity)
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have h' : (v (∑ j, x j) : ℝ) ≤ (Fintype.card ι : ℝ) ^ p * (v (x i) : ℝ) := by
    exact_mod_cast h
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hs) h'
  rw [Real.logb_mul (Real.rpow_pos_of_pos hcard _).ne' (by exact_mod_cast hi'.ne'),
    Real.logb_rpow_eq_mul_logb_of_pos hcard, add_comm] at hlog
  exact ⟨i, hi', hlog⟩

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralNormalization
section
/-! # Normalized spectral evaluations on a subset of sites

A multiplicative subadditive evaluation monotone under inclusion of summands
becomes additive after taking the reciprocal diagonal power. This gives the
normalization on a subset of positive diameter in the manuscript.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset
open scoped NNReal

variable {A : Type*} [CommSemiring A] (v : A →* ℝ≥0) {p : ℝ} (hp : 0 < p)
  (hnat : ∀ n : ℕ, 0 < n → v (n : A) = (n : ℝ≥0) ^ p)

/-- Reciprocal diagonal power on a subset of positive diagonal price. -/
noncomputable def normalizeSpectral (p : ℝ) : A →* ℝ≥0 := (NNReal.rpowMonoidHom p⁻¹).comp v

include hp hnat in
private theorem normalizeSpectral_natCast (n : ℕ) (hn : 0 < n) :
    normalizeSpectral v p (n : A) = (n : ℝ≥0) := by
  change v (n : A) ^ p⁻¹ = _
  rw [hnat n hn, ← NNReal.rpow_mul, mul_inv_cancel₀ hp.ne', NNReal.rpow_one]

include hp hnat in
/-- The reciprocal power of a multiplicative, subadditive evaluation whose
value increases on adjoining direct summands is additive. -/
theorem normalizeSpectral_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (hadd : ∀ x y, v (x + y) ≤ v x + v y) (hsub : ∀ x y, v x ≤ v (x + y)) (x : ι → A) :
    normalizeSpectral v p (∑ i, x i) = ∑ i, normalizeSpectral v p (x i) := by
  classical
  let w := normalizeSpectral v p
  let a := ∑ i, x i
  let b := ∑ i, w (x i)
  have hw (z : A) : w z ^ p = v z := by
    change (v z ^ p⁻¹) ^ p = v z
    rw [← NNReal.rpow_mul, inv_mul_cancel₀ hp.ne', NNReal.rpow_one]
  have hpow (m : ℕ) : v a ^ m ≤ ((m : ℝ≥0) + 1) ^ Fintype.card ι * (b ^ p)^m ∧
      b^m ≤ ((m : ℝ≥0) + 1) ^ Fintype.card ι * (w a)^m := by
    let J := (univ : Finset ι).piAntidiag m
    let t (k : ι → ℕ) : A := (Nat.multinomial univ k : A) * ∏ i, (x i)^(k i)
    have ha : a ^ m = ∑ k ∈ J, t k := Finset.sum_pow_eq_sum_piAntidiag univ x m
    have hb : b ^ m = ∑ k ∈ J, w (t k) := by
      dsimp only [b]
      rw [Finset.sum_pow_eq_sum_piAntidiag]
      apply Finset.sum_congr rfl
      intro k _
      simp only [t, map_mul, map_prod, map_pow]
      rw [show w (Nat.multinomial univ k : A) = (Nat.multinomial univ k : ℝ≥0) from
        normalizeSpectral_natCast v hp hnat _ (Nat.multinomial_pos univ k)]
    have hcard : (J.card : ℝ≥0) ≤ ((m : ℝ≥0) + 1)^Fintype.card ι := by
      exact_mod_cast degreeProfiles_card_le (ι := ι) m
    constructor
    · have hterm (k : ι → ℕ) (hk : k ∈ J) : v (t k) ≤ (b ^ p)^m := by
        rw [← hw, ← NNReal.rpow_mul_natCast, mul_comm p (m : ℝ), NNReal.rpow_natCast_mul]
        apply NNReal.rpow_le_rpow _ hp.le
        rw [hb]
        exact Finset.single_le_sum (f := fun j => w (t j)) (fun _ _ => by positivity) hk
      rw [← map_pow, ha]
      calc
        v (∑ k ∈ J, t k) ≤ ∑ k ∈ J, v (t k) :=
          Finset.le_sum_nonempty_of_subadditive v hadd (degreeProfiles_nonempty m) t
        _ ≤ ∑ _k ∈ J, (b^p)^m := sum_le_sum hterm
        _ = (J.card : ℝ≥0) * (b^p)^m := by simp
        _ ≤ _ := by gcongr
    · have hterm (k : ι → ℕ) (hk : k ∈ J) : w (t k) ≤ (w a)^m := by
        rw [← map_pow, ha, ← J.add_sum_erase t hk]
        exact NNReal.rpow_le_rpow (hsub _ _) (inv_nonneg.mpr hp.le)
      rw [hb]
      calc
        ∑ k ∈ J, w (t k) ≤ ∑ _k ∈ J, (w a)^m := sum_le_sum hterm
        _ = (J.card : ℝ≥0) * (w a)^m := by simp
        _ ≤ _ := by gcongr
  change w a = b
  apply le_antisymm
  · apply (NNReal.rpow_le_rpow_iff hp).mp
    rw [hw]
    exact nnreal_le_of_pow_le_polynomial_mul_pow _ fun m _ => (hpow m).1
  · exact nnreal_le_of_pow_le_polynomial_mul_pow _ fun m _ => (hpow m).2

include hp hnat in
/-- Normalization produces the semiring homomorphism of the restricted
spectrum when the evaluation vanishes at zero. -/
noncomputable def normalizeSpectralHom (hzero : v 0 = 0)
    (hadd : ∀ x y, v (x + y) ≤ v x + v y) (hsub : ∀ x y, v x ≤ v (x + y)) : A →+* ℝ≥0 where
  __ := normalizeSpectral v p
  map_zero' := by
    change v 0 ^ p⁻¹ = 0
    rw [hzero, NNReal.zero_rpow (inv_ne_zero hp.ne')]
  map_add' a b := by
    simpa [Fin.sum_univ_two] using normalizeSpectral_sum v hp hnat hadd hsub ![a, b]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectrumComparisonExtension
section
/-! # Restricting strict spectral comparisons along a semiring homomorphism -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

/-- Strict comparison by all spectral points of the target implies weak comparison by
every normalized source point monotone for the induced preorder, provided the target
admits comparison of positive powers up to a fixed natural multiple. -/
theorem le_of_strict_restricted_spectral_comparison
    {S T : Type*} [CommSemiring S] [CommSemiring T] [Preorder T]
    (i : S →+* T) (f : S →+* ℝ≥0)
    (hmono : ∀ x y, i x ≤ i y → f x ≤ f y)
    (hcompare : ∀ (x y : T), x ≠ 0 → y ≠ 0 →
      (∀ g : normalizedSpectrum ((· ≤ ·) : T → T → Prop), g.val x < g.val y) →
      ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n)
    (x y : S)
    (gap : ∀ g : normalizedSpectrum ((· ≤ ·) : T → T → Prop), g.val (i x) < g.val (i y)) :
    f x ≤ f y := by
  have hne (z : S) : i (z + 1) ≠ 0 := by
    intro hz
    have hle := hmono (z + 1) 0 (by simp [hz])
    simp at hle
  obtain ⟨C, _, hC⟩ := hcompare (i (x + 1)) (i (y + 1)) (hne x) (hne y) (by
    intro g
    simp only [map_add, map_one, g.2.2.2.1]
    exact add_lt_add_left (gap g) _)
  have hle : f (x + 1) ≤ f (y + 1) := by
    apply nnreal_le_of_pow_le_polynomial_mul_pow C
    intro m hm
    have hp := hmono ((x + 1) ^ m) (C • (y + 1) ^ m) (by simpa using hC m hm)
    simp only [map_pow, nsmul_eq_mul, map_mul, map_natCast] at hp
    apply hp.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hnat : C ≤ (m + 1) ^ C :=
      (Nat.lt_two_pow_self (n := C)).le.trans (Nat.pow_le_pow_left (by omega) _)
    exact_mod_cast hnat
  simpa using hle

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectrumPolynomialSeparation
section
/-!
# Combining finitely many spectral inequalities

Clearing denominators gives a common right-hand side in a finite family of
comparisons. Taking powers and summing then turns the family into one strict
comparison, with the opposite inequality at every point of the given set.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Topology
open Filter

section

/-- Suppose one point satisfies every strict comparison in a finite family,
while each member of a set of points reverses at least one. If the right-hand
sides are positive there, two semiring elements separate the point from the set. -/
theorem exists_separating_pair_of_finite {S J : Type*} [CommSemiring S] [Fintype J]
    (A B : J → S) (f : S →+* ℝ≥0) (G : Set (S →+* ℝ≥0))
    (hf : ∀ j, f (A j) < f (B j))
    (hpos : ∀ g ∈ G, ∀ j, 0 < g (B j))
    (hG : ∀ g ∈ G, ∃ j, g (B j) < g (A j)) :
    ∃ X Y : S, f X < f Y ∧ ∀ g ∈ G, g Y < g X := by
  classical
  let D := ∏ j, B j
  let C (j : J) := A j * ∏ i ∈ Finset.univ.erase j, B i
  have hD (j : J) : D = B j * ∏ i ∈ Finset.univ.erase j, B i :=
    (Finset.mul_prod_erase _ B (Finset.mem_univ j)).symm
  have hB (j : J) : 0 < f (B j) := zero_le.trans_lt (hf j)
  have hd : 0 < f D := by
    simp only [D, map_prod]
    exact Finset.prod_pos fun j _ ↦ hB j
  have hc (j : J) : f (C j) < f D := by
    rw [hD j]
    simp only [C, map_mul, map_prod]
    exact mul_lt_mul_of_pos_right (hf j) (Finset.prod_pos fun i _ ↦ hB i)
  have hlim : Tendsto (fun n : ℕ ↦ ∑ j, (f (C j) / f D) ^ n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ ↦
      NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ((div_lt_one hd).mpr (hc j))
  obtain ⟨n, hsum, hn⟩ := ((hlim.eventually_lt_const zero_lt_one).and
    (eventually_gt_atTop 0)).exists
  refine ⟨∑ j, (C j) ^ n, D ^ n, ?_, ?_⟩
  · simp only [map_sum, map_pow]
    apply (div_lt_one (pow_pos hd n)).mp
    simpa only [div_eq_mul_inv, mul_pow, inv_pow, Finset.sum_mul] using hsum
  · intro g hg
    obtain ⟨j, hj⟩ := hG g hg
    have hj' : g D < g (C j) := by
      rw [hD j]
      simp only [C, map_mul, map_prod]
      exact mul_lt_mul_of_pos_right hj (Finset.prod_pos fun i _ ↦ hpos g hg i)
    simp only [map_sum, map_pow]
    exact (pow_lt_pow_left₀ hj' zero_le hn.ne').trans_le
      (Finset.single_le_sum_of_canonicallyOrdered (f := fun i ↦ g (C i) ^ n) (Finset.mem_univ j))

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectrumSeparation
section
/-! # Separating distinct semiring evaluations

A rational threshold between the two values of a separating tensor can be
expressed using natural-number constants in the semiring. Adding one to
each side makes both tensors strictly positive at every normalized point.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal
section

private theorem exists_nat_threshold {x y : ℝ≥0} (h : x < y) :
    ∃ n m : ℕ, x * n < m ∧ (m : ℝ≥0) < y * n := by
  have hxy : (x : ℝ) < (y : ℝ) := h
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ((y : ℝ) - x))
  have hgap := (div_lt_iff₀ (sub_pos.mpr hxy)).mp hn
  let m := ⌊(x : ℝ) * n⌋₊ + 1
  have hl : (x : ℝ) * n < m := by
    simpa [m] using Nat.lt_floor_add_one ((x : ℝ) * n)
  have hr : (m : ℝ) < (y : ℝ) * n := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ (x : ℝ) * n by positivity), hgap]
  exact ⟨n, m, by exact_mod_cast hl, by exact_mod_cast hr⟩

private theorem opposing_of_lt {S : Type*} [Semiring S] (f g : S →+* ℝ≥0)
    {x : S} (h : f x < g x) :
    ∃ B C : S, f B < f C ∧ g C < g B ∧ ∀ e : S →+* ℝ≥0, 0 < e B ∧ 0 < e C := by
  obtain ⟨n, m, hf, hg⟩ := exists_nat_threshold h
  refine ⟨x * n + 1, (m : S) + 1, ?_, ?_, ?_⟩
  · simpa using hf
  · simpa using hg
  · intro e
    simp only [map_add, map_mul, map_natCast, map_one]
    exact ⟨by positivity, by positivity⟩

/-- Two different normalized semiring homomorphisms order some pair of
tensors oppositely, with both evaluations positive everywhere. -/
theorem exists_opposing_evaluations {S : Type*} [Semiring S] (f g : S →+* ℝ≥0)
    (hne : f ≠ g) :
    ∃ B C : S, f B < f C ∧ g C < g B ∧ ∀ e : S →+* ℝ≥0, 0 < e B ∧ 0 < e C := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ g x := by
    by_contra! hall
    exact hne (RingHom.ext hall)
  rcases lt_or_gt_of_ne hx with hf | hg
  · exact opposing_of_lt f g hf
  · obtain ⟨B, C, h₁, h₂, hp⟩ := opposing_of_lt g f hg
    exact ⟨C, B, h₂, h₁, fun e => (hp e).symm⟩

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortNetwork
section
/-!
# Scalar contraction and decorations of a network

Each oriented edge has a tail port and a head port. Loops still have two
ports, and distinct edges may have the same endpoints. The local coordinate
at a vertex is one index for each incident port. The transformation below
implements the sum over vertex decorations by adding the two endpoint
decorations to the index of every wire.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

section

/-- A network with distinguishable wires and two ports per wire. -/
structure PortGraph (V E : Type*) where
  tail : E → V
  head : E → V

namespace PortGraph

variable {V E : Type*} (G : PortGraph V E)

/-- Incoming and outgoing ports are distinguished even for a loop. -/
def vertex (e : E) : Bool → V
  | false => G.tail e
  | true => G.head e

/-- The ports belonging to one vertex. -/
abbrev Port (v : V) := {p : E × Bool // G.vertex p.1 p.2 = v}

/-- Read the entries on all ports of a vertex from a global wire assignment. -/
def atVertex {A : E → Type*} (a : (e : E) → A e) (v : V) (p : G.Port v) : A p.1.1 := a p.1.1

variable {K : Type*} [CommSemiring K] [Fintype V] [Fintype E]

/-- Multiply local entries and sum over all shared wire indices. -/
def contraction {A : E → Type*} [∀ e, Fintype (A e)]
    (U : (v : V) → ((p : G.Port v) → A p.1.1) → K) : K :=
  ∑ a, ∏ v, U v (G.atVertex a v)

variable (D : Type*) [Fintype D]

/-- The index of a decorated wire contains the old tensor index and the
decorations of its two ends, in tail-to-head order. -/
abbrev DecoratedIndex (A : E → Type*) (e : E) := A e × D × D

def ownDecoration (p : Bool) (pair : D × D) : D := if p then pair.2 else pair.1

/-- A transformed table accepts one decoration consistent with the record
on every port. The tail of each edge checks its two endpoint decorations.
The original table may already include any vertex tests. -/
def decoratedTable {A : E → Type*}
    (U : (v : V) → D → ((p : G.Port v) → A p.1.1) → K)
    (valid : E → D → D → Prop) (v : V)
    (a : (p : G.Port v) → DecoratedIndex D A p.1.1) : K :=
  ∑ d : D, if (∀ p : G.Port v, ownDecoration D p.1.2 (a p).2 = d) ∧
      (∀ p : G.Port v, p.1.2 = false → valid p.1.1 (a p).2.1 (a p).2.2)
    then U v d (fun p => (a p).1) else 0

private theorem decorated_product {A : E → Type*}
    (U : (v : V) → D → ((p : G.Port v) → A p.1.1) → K)
    (valid : E → D → D → Prop) (a : (e : E) → DecoratedIndex D A e) :
    (∏ v, G.decoratedTable D U valid v (G.atVertex a v)) =
      ∑ d : V → D, if (∀ e, (a e).2 = (d (G.tail e), d (G.head e))) ∧
        (∀ e, valid e (d (G.tail e)) (d (G.head e))) then
          ∏ v, U v (d v) (G.atVertex (fun e => (a e).1) v) else 0 := by
  rw [show (∏ v, G.decoratedTable D U valid v (G.atVertex a v)) = _ from Fintype.prod_sum _]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.prod_ite_zero]
  congr 1
  apply propext
  constructor
  · intro h
    have header (e : E) : (a e).2 = (d (G.tail e), d (G.head e)) :=
      Prod.ext ((h (G.tail e)).1 ⟨(e,false), rfl⟩) ((h (G.head e)).1 ⟨(e,true), rfl⟩)
    refine ⟨header, fun e => ?_⟩
    have hh := (h (G.tail e)).2 ⟨(e,false), rfl⟩ rfl
    change valid e (a e).2.1 (a e).2.2 at hh
    simpa only [header] using hh
  · rintro ⟨hh, hv⟩ v
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨e, b⟩, rfl⟩
      cases b <;> simp [atVertex, ownDecoration, hh, vertex]
    · rintro ⟨⟨e,b⟩, _⟩ (rfl : b = false)
      simpa [atVertex, hh] using hv e

/-- Packing both endpoint decorations onto every wire implements exactly the
sum over legal decorations, over every commutative semiring. An isolated
vertex contributes its sum over permitted local decorations. -/
theorem contraction_decoratedTable {A : E → Type*} [∀ e, Fintype (A e)]
    (U : (v : V) → D → ((p : G.Port v) → A p.1.1) → K)
    (valid : E → D → D → Prop) :
    G.contraction (G.decoratedTable D U valid) =
      ∑ d : V → D, if ∀ e, valid e (d (G.tail e)) (d (G.head e)) then
        G.contraction (fun v => U v (d v)) else 0 := by
  unfold contraction
  simp_rw [G.decorated_product D U valid]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hv : ∀ e, valid e (d (G.tail e)) (d (G.head e))
  · simp only [hv, implies_true, and_true, ite_true]
    let enc (a : (e : E) → A e) (e : E) : DecoratedIndex D A e :=
      (a e, d (G.tail e), d (G.head e))
    symm
    apply Fintype.sum_of_injective enc
    · exact Function.LeftInverse.injective (g := fun z e => (z e).1) (fun _ => rfl)
    · intro a ha
      apply ite_eq_right
      intro h
      apply ha
      refine ⟨fun e => (a e).1, funext fun e => ?_⟩
      exact Prod.ext rfl (h e).symm
    · intro a
      simp [enc]
  · simp [hv]

end PortGraph
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PortPinning
section
/-!
# Pinning a connected rooted port graph by local names

If the vertex and edge names form a local bijection onto a connected graph,
every name has the same fiber size. Having exactly one preimage of the root
forces a global isomorphism. Distinct port numbers at a vertex make this
root-preserving naming unique, including edge names in a multigraph.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

variable {V E W D : Type*} {G : PortGraph V E} {H : PortGraph W D}

/-- One can move across a wire in either direction. -/
def Adj (G : PortGraph V E) (x y : V) : Prop :=
  ∃ e : E, ∃ b : Bool, G.vertex e b = x ∧ G.vertex e (!b) = y

/-- All vertices are reachable from the distinguished root. -/
def ConnectedFrom (G : PortGraph V E) (root : V) : Prop :=
  ∀ v, Relation.ReflTransGen G.Adj root v

/-- A consistent naming is a local bijection on incident ports, preserving
incoming and outgoing directions. -/
structure Covering (G : PortGraph V E) (H : PortGraph W D) where
  vertexName : V → W
  edgeName : E → D
  incidence : ∀ e b, vertexName (G.vertex e b) = H.vertex (edgeName e) b
  lift : ∀ (d : D) (b : Bool) (v : V), vertexName v = H.vertex d b →
    ∃! e : E, G.vertex e b = v ∧ edgeName e = d

namespace Covering

private theorem unique_next (f : Covering G H) {x y : W}
    (hx : ∃! v, f.vertexName v = x) (hxy : H.Adj x y) : ∃! v, f.vertexName v = y := by
  obtain ⟨d,b,rfl,rfl⟩ := hxy
  obtain ⟨v,hv,hu⟩ := hx
  obtain ⟨e,he,heu⟩ := f.lift d b v hv
  refine ⟨G.vertex e (!b), (f.incidence _ _).trans (by rw [he.2]), ?_⟩
  intro u huf
  obtain ⟨e',he',_⟩ := f.lift d (!b) u huf
  have htail : G.vertex e' b = v := hu _ ((f.incidence _ _).trans (by rw [he'.2]))
  have ee : e' = e := heu _ ⟨htail, he'.2⟩
  exact he'.1.symm.trans (congrArg (fun t => G.vertex t (!b)) ee)

/-- With a single root preimage the fiber of each other vertex is a singleton. -/
theorem unique_vertex (f : Covering G H) {r : W} (connected : H.ConnectedFrom r)
    (root : ∃! v, f.vertexName v = r) (x : W) : ∃! v, f.vertexName v = x := by
  induction connected x with
  | refl => exact root
  | tail _ hxy ih => exact unique_next f ih hxy

/-- The local tests uniquely identify both endpoints and wires of the pinned graph. -/
theorem bijective_names (f : Covering G H) {r : W} (connected : H.ConnectedFrom r)
    (root : ∃! v, f.vertexName v = r) :
    Function.Bijective f.vertexName ∧ Function.Bijective f.edgeName := by
  have verts := f.unique_vertex connected root
  have edges (d : D) : ∃! e, f.edgeName e = d := by
    obtain ⟨v,hv,hu⟩ := verts (H.tail d)
    obtain ⟨e,he,heu⟩ := f.lift d false v hv
    refine ⟨e, he.2, fun e' he' => heu _ ⟨hu _ ((f.incidence _ false).trans (by rw [he']; rfl)), he'⟩⟩
  exact ⟨(Function.bijective_iff_existsUnique _).mpr verts, (Function.bijective_iff_existsUnique _).mpr edges⟩

/-- Number the two kinds of ports at each vertex. Two consistent namings
agree at the root, and each port then determines the unique next edge and
vertex name. -/
theorem names_unique (f g : Covering G H) (label : D → Bool → ℕ)
    (local_inj : ∀ e d b, H.vertex e b = H.vertex d b → label e b = label d b → e = d)
    (sameLabels : ∀ e b, label (f.edgeName e) b = label (g.edgeName e) b)
    {r : V} (connected : G.ConnectedFrom r) (root : f.vertexName r = g.vertexName r) :
    f.vertexName = g.vertexName ∧ f.edgeName = g.edgeName := by
  have atEdge (e : E) (b : Bool) (h : f.vertexName (G.vertex e b) = g.vertexName (G.vertex e b)) :
      f.edgeName e = g.edgeName e :=
    local_inj _ _ _ ((f.incidence _ _).symm.trans (h.trans (g.incidence _ _))) (sameLabels _ _)
  have v (x : V) : f.vertexName x = g.vertexName x := by
    induction connected x with
    | refl => exact root
    | tail _ hxy ih =>
      obtain ⟨e,b,rfl,rfl⟩ := hxy
      rw [f.incidence, g.incidence, atEdge e b ih]
  exact ⟨funext v, funext fun e => atEdge e false (v _)⟩

end Covering
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortWiring
section
/-!
# Contracting the wiring tensor against vertex tables

Writing the state of each vertex independently turns the edge identifications
into a tensor coefficient. After a local restriction of this tensor, the
original tables can be multiplied by the transposes of the restricting
matrices. The entries may lie in any commutative algebra over the field
of the restricting matrices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

section

namespace PortGraph

variable {V E : Type*} (G : PortGraph V E) (A : E → Type*) {K : Type*} [CommSemiring K]

/-- The independent states at a vertex give one index for each incident port. -/
abbrev State (v : V) := (p : G.Port v) → A p.1.1

/-- The tensor product of the identity wires, grouped by vertex. -/
def wiring (x : (v : V) → G.State A v) : K :=
  if ∀ e : E, x (G.tail e) ⟨(e,false),rfl⟩ = x (G.head e) ⟨(e,true),rfl⟩ then 1 else 0

/-- An independent tuple of local states either fails an edge check, or
comes from exactly one global edge assignment. -/
theorem contraction_eq_wiring [Fintype V] [Fintype E] [∀ e, Fintype (A e)]
    (U : (v : V) → G.State A v → K) :
    G.contraction U = ∑ x, G.wiring A x * ∏ v, U v (x v) := by
  unfold contraction
  apply Fintype.sum_of_injective (G.atVertex (A := A))
  · exact Function.LeftInverse.injective (g := fun z e => z (G.tail e) ⟨(e,false),rfl⟩)
      (fun _ => rfl)
  · intro x hx
    have bad : ¬∀ e : E, x (G.tail e) ⟨(e,false),rfl⟩ = x (G.head e) ⟨(e,true),rfl⟩ := by
      intro h
      apply hx
      refine ⟨fun e => x (G.tail e) ⟨(e,false),rfl⟩, ?_⟩
      funext v p
      obtain ⟨⟨e,b⟩,hv⟩ := p
      subst v
      cases b with
      | false => rfl
      | true => exact h e
    simp [wiring, bad]
  · intro a
    simp [wiring, atVertex]

end PortGraph

/-- The pairing of a tensor with a family of local tables, allowing the
tables to have coefficients in an extension algebra. -/
def tablePairing {V K R : Type*} [Fintype V] [CommSemiring K] [CommSemiring R]
    (h : K →+* R) {A : V → Type*} [∀ v, Fintype (A v)] (X : (∀ v, A v) → K)
    (U : ∀ v, A v → R) : R :=
  ∑ x, h (X x) * ∏ v, U v (x v)

/-- Transpose the local matrices while keeping the ambient coefficient ring
of the circuit. This holds at each choice of the patch's free stub indices. -/
theorem tablePairing_of_restriction {V K R : Type*} [Fintype V] [CommSemiring K] [CommSemiring R]
    (h : K →+* R) {A B : V → Type*} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)]
    (Y : (∀ v, B v) → K) (X : (∀ v, A v) → K) (res : Crossing.IsRestriction Y X) (U : ∀ v, B v → R) :
    ∃ M : ∀ v, B v → A v → K,
      tablePairing h Y U = tablePairing h X (fun v a => ∑ b, h (M v b a) * U v b) := by
  obtain ⟨M, hM⟩ := res
  refine ⟨M, ?_⟩
  simp only [tablePairing, hM, map_sum, map_mul, map_prod, Finset.sum_mul, Fintype.prod_sum,
    Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarPortViews
section
/-! # Local certificates for bounded-radius port views

The four slots at each visit are indexed by departure port number. Each occupied
slot gives the arrival port at the other end of that same wire and the view from
there. Padding unoccupied slots with `none` gives one encoding even for a vertex
of degree zero. The alphabet `A` carries the base fields and the vertex type.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

variable {V E : Type*} (G : PortGraph V E)

/-- Port numbers, with the four possible port positions indexed from zero. -/
abbrev FourPortNumbering := (v : V) → G.Port v ↪ Fin 4

/-- Degree at most four provides the slots needed by the certificate. -/
theorem exists_fourPortNumbering [∀ v, Fintype (G.Port v)]
    (h : ∀ v, Fintype.card (G.Port v) ≤ 4) : Nonempty G.FourPortNumbering := by
  classical
  exact ⟨fun v => (Function.Embedding.nonempty_of_card_le (β := Fin 4) (by simpa using h v)).some⟩

/-- The paired port on the same wire, retaining its new incoming/outgoing side. -/
def pairedPort {v : V} (p : G.Port v) : G.Port (G.vertex p.1.1 (!p.1.2)) :=
  ⟨(p.1.1, !p.1.2), rfl⟩

/-- The neighbor and its arrival port as seen from a numbered departure slot. -/
noncomputable def portStep (num : G.FourPortNumbering) (v : V) (i : Fin 4) : Option (V × Fin 4) := by
  classical
  exact if h : ∃ p : G.Port v, num v p = i then
    let p := h.choose
    some (G.vertex p.1.1 (!p.1.2), num _ (G.pairedPort p)) else none

@[simp] theorem portStep_port (num : G.FourPortNumbering) {v : V} (p : G.Port v) :
    G.portStep num v (num v p) = some (G.vertex p.1.1 (!p.1.2), num _ (G.pairedPort p)) := by
  classical
  have h : ∃ q : G.Port v, num v q = num v p := ⟨p, rfl⟩
  unfold portStep
  rw [dite_eq_left h]
  exact congrArg (fun q : G.Port v => some (G.vertex q.1.1 (!q.1.2), num _ (G.pairedPort q)))
    ((num v).injective h.choose_spec)

@[simp] theorem portStep_missing (num : G.FourPortNumbering) (v : V) (i : Fin 4)
    (h : ¬∃ p : G.Port v, num v p = i) : G.portStep num v i = none := by
  classical
  simp [portStep, h]

universe u

/-- The tree of walks of length at most `r`, including a slot for every possible
one-port continuation, including immediate reversal of the previous step. -/
def PortView (A : Type u) : ℕ → Type u
  | 0 => A
  | r + 1 => A × (Fin 4 → Option (Fin 4 × PortView A r))

namespace PortView

variable {A : Type u}

/-- Remove the final layer of a view, retaining all earlier arrival ports. -/
def truncate : (r : ℕ) → PortView A (r + 1) → PortView A r
  | 0, z => z.1
  | r + 1, z => (z.1, fun i => (z.2 i).map (fun a => (a.1, truncate r a.2)))

variable {G} (num : G.FourPortNumbering) (base : V → A)

/-- The genuine records, obtained by traversing the actual paired ports. -/
noncomputable def actual : (r : ℕ) → V → PortView A r
  | 0, v => base v
  | r + 1, v => (base v, fun i => (G.portStep num v i).map (fun a => (a.2, actual r a.1)))

/-- The vertex checks its own base data and its unused slots. Each departure
port checks the arrival at its partner and compares the suffix to the partner's
record truncated by one level. All comparisons involve just one vertex or wire. -/
def LocalTests : (r : ℕ) → (V → PortView A r) → Prop
  | 0, z => ∀ v, z v = base v
  | r + 1, z => ∀ v, (z v).1 = base v ∧ ∀ i, (z v).2 i =
      (G.portStep num v i).map (fun a => (a.2, truncate r (z a.1)))

/-- The vertex predicate reads just the root entry and slots not occupied by a port. -/
def VertexTest (v : V) : (r : ℕ) → PortView A r → Prop
  | 0, z => z = base v
  | _ + 1, z => z.1 = base v ∧ ∀ i, (¬∃ p : G.Port v, num v p = i) → z.2 i = none

/-- The endpoint predicate reads the two records on one wire, checking arrival
and the suffix in the direction of the chosen departure port. -/
def PortTest {v : V} (p : G.Port v) : (r : ℕ) → PortView A r → PortView A r → Prop
  | 0, _, _ => True
  | r + 1, z, w => z.2 (num v p) = some (num _ (G.pairedPort p), truncate r w)

/-- Both endpoint tests apply to a loop as well as to an ordinary wire. -/
def EdgeTest (e : E) (r : ℕ) (z w : PortView A r) : Prop :=
  PortTest num (v := G.tail e) ⟨(e, false), rfl⟩ r z w ∧
  PortTest num (v := G.head e) ⟨(e, true), rfl⟩ r w z

/-- The view test factors into a predicate at each vertex and a predicate on
pairs of records at the endpoints of each oriented edge. -/
theorem localTests_iff_vertex_edge (r : ℕ) (z : V → PortView A r) :
    LocalTests num base r z ↔ (∀ v, VertexTest num base v r (z v)) ∧
      ∀ e, EdgeTest num e r (z (G.tail e)) (z (G.head e)) := by
  cases r with
  | zero => exact ⟨fun h => ⟨h, fun _ => ⟨trivial, trivial⟩⟩, fun h => h.1⟩
  | succ r =>
    constructor
    · intro h
      have hp {v : V} (p : G.Port v) : PortTest num p (r + 1) (z v) (z (G.vertex p.1.1 (!p.1.2))) := by
        simpa only [PortTest, portStep_port, Option.map_some] using (h v).2 (num v p)
      exact ⟨fun v => ⟨(h v).1, fun i hi => by rw [(h v).2, portStep_missing _ _ _ _ hi]; rfl⟩,
        fun e => ⟨hp (v := G.tail e) ⟨(e, false), rfl⟩, hp (v := G.head e) ⟨(e, true), rfl⟩⟩⟩
    · rintro ⟨hv, he⟩ v
      refine ⟨(hv v).1, fun i => ?_⟩
      by_cases h : ∃ p : G.Port v, num v p = i
      · obtain ⟨⟨⟨e, b⟩, rfl⟩, rfl⟩ := h
        rw [portStep_port, Option.map_some]
        cases b with
        | false => exact (he e).1
        | true => exact (he e).2
      · rw [portStep_missing _ _ _ _ h]
        exact (hv v).2 i h

private theorem truncate_actual (r : ℕ) (v : V) :
    truncate r (actual num base (r + 1) v) = actual num base r v := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    apply Prod.ext
    · rfl
    · funext i
      change (((G.portStep num v i).map (fun a => (a.2, actual num base (r + 1) a.1))).map _) = _
      cases h : G.portStep num v i with
      | none => change _ = (G.portStep num v i).map _; rw [h]; rfl
      | some a =>
        change some (a.2, truncate r (actual num base (r + 1) a.1)) = (G.portStep num v i).map _
        rw [h, ih]
        rfl

theorem actual_valid (r : ℕ) : LocalTests num base r (actual num base r) := by
  cases r with
  | zero => exact fun _ => rfl
  | succ r =>
    intro v
    refine ⟨rfl, fun i => ?_⟩
    change (G.portStep num v i).map _ = (G.portStep num v i).map _
    simp only [truncate_actual]

private theorem truncate_valid {r : ℕ} {z : V → PortView A (r + 1)}
    (hz : LocalTests num base (r + 1) z) : LocalTests num base r (fun v => truncate r (z v)) := by
  cases r with
  | zero => exact fun v => (hz v).1
  | succ r =>
    intro v
    refine ⟨(hz v).1, fun i => ?_⟩
    change ((z v).2 i).map _ = _
    rw [(hz v).2]
    cases G.portStep num v i <;> rfl

/-- A global family of locally consistent records is precisely the genuine view
at every vertex, including for loops, parallel wires and isolated vertices. -/
theorem localTests_iff {r : ℕ} (z : V → PortView A r) :
    LocalTests num base r z ↔ z = actual num base r := by
  refine ⟨fun hz => ?_, fun he => he ▸ actual_valid num base r⟩
  induction r with
  | zero => exact funext hz
  | succ r ih =>
    have h := ih (fun v => truncate r (z v)) (truncate_valid num base hz)
    funext v
    apply Prod.ext (hz v).1
    funext i
    have hh (w : V) : truncate r (z w) = actual num base r w := congrFun h w
    change (z v).2 i = (G.portStep num v i).map (fun a => (a.2, actual num base r a.1))
    simpa only [hh] using (hz v).2 i

/-- There is exactly one view assignment passing the vertex and edge tests. -/
theorem existsUnique_localTests (r : ℕ) : ∃! z, LocalTests num base r z :=
  ⟨actual num base r, actual_valid num base r, fun z hz => (localTests_iff num base z).mp hz⟩

/-- The view alphabet is finite at every fixed radius. -/
noncomputable instance instFintype [Fintype A] (r : ℕ) : Fintype (PortView A r) := by
  classical
  induction r with
  | zero => exact ‹Fintype A›
  | succ r ih =>
    letI := ih
    exact inferInstanceAs (Fintype (A × (Fin 4 → Option (Fin 4 × PortView A r))))

private theorem card_succ [Fintype A] (r : ℕ) :
    Fintype.card (PortView A (r + 1)) = Fintype.card A * (4 * Fintype.card (PortView A r) + 1) ^ 4 := by
  change Fintype.card (A × (Fin 4 → Option (Fin 4 × PortView A r))) = _
  simp

/-- A polynomial bound on the base alphabet gives a polynomial bound on the
entire bounded-radius view alphabet, uniformly in the graph. -/
theorem card_le_pow [Fintype A] (r : ℕ) {d N : ℕ} (hN : 0 < N)
    (hA : Fintype.card A ≤ (2 * N) ^ d) :
    Fintype.card (PortView A r) ≤ (2 * N) ^ ((d + 12) * 5 ^ r) := by
  have htwo : 2 ≤ 2 * N := by omega
  have hone : 1 ≤ 2 * N := by omega
  induction r with
  | zero =>
    change Fintype.card A ≤ _
    exact hA.trans (pow_le_pow_right' hone (by simp))
  | succ r ih =>
    let m := (d + 12) * 5 ^ r
    have hm : d + 12 ≤ m := by
      exact Nat.le_mul_of_pos_right _ (by positivity)
    have hslot : 4 * Fintype.card (PortView A r) + 1 ≤ (2 * N) ^ (m + 3) := by
      have hpos : 0 < (2 * N) ^ m := pow_pos (by omega) _
      calc
        _ ≤ (2 * N) ^ m * 5 := by change Fintype.card (PortView A r) ≤ (2 * N) ^ m at ih; omega
        _ ≤ (2 * N) ^ m * (2 * N) ^ 3 := by
          apply Nat.mul_le_mul_left
          exact (by decide : 5 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left htwo 3)
        _ = _ := (pow_add ..).symm
    rw [card_succ]
    calc
      _ ≤ (2 * N) ^ d * ((2 * N) ^ (m + 3)) ^ 4 := Nat.mul_le_mul hA (Nat.pow_le_pow_left hslot 4)
      _ = (2 * N) ^ (d + (m + 3) * 4) := by rw [pow_add (2 * N) d _, pow_mul (2 * N) (m + 3) 4]
      _ ≤ _ := by
        apply pow_le_pow_right' hone
        rw [pow_succ, ← Nat.mul_assoc]
        change d + (m + 3) * 4 ≤ m * 5
        omega

/-- Each possible view has a distinct bit encoding of length at most a fixed
multiple of `⌈log₂(2N)⌉`. In the patch certificate the radius is `2K + 2`. -/
theorem exists_bitEncoding [Fintype A] (r : ℕ) {d N : ℕ} (hN : 0 < N)
    (hA : Fintype.card A ≤ (2 * N) ^ d) :
    Nonempty (PortView A r ↪ (Fin (((d + 12) * 5 ^ r) * Nat.clog 2 (2 * N)) → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.mul_comm, pow_mul]
  exact (card_le_pow r hN hA).trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

end PortView
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.PlanarLabelFields
section
/-! # Numbered darts in vertex face certificates

The local face entry for a dart gives the vertex name and one-based port number
of the reported minimum, followed by its forward distance. Vacant port slots
carry three zeros.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarCertSize

variable {V E : Type*} (G : PortGraph V E) (num : G.FourPortNumbering) (name : V → ℕ)

/-- A vertex name and one-based port number identify a dart. -/
def dartCode (p : E × Bool) : ℕ × ℕ :=
  (name (G.vertex p.1 p.2), (num _ ⟨p, rfl⟩).val + 1)

theorem dartCode_injective (hn : Function.Injective name) :
    Function.Injective (dartCode G num name) := by
  have eq_ports {v w : V} (p : G.Port v) (q : G.Port w) (hv : v = w)
      (hp : (num v p).val + 1 = (num w q).val + 1) : p.val = q.val := by
    subst w
    exact congrArg Subtype.val ((num v).injective (Fin.ext (Nat.succ.inj hp)))
  intro p q h
  exact eq_ports ⟨p, rfl⟩ ⟨q, rfl⟩ (hn (congrArg Prod.fst h)) (congrArg Prod.snd h)

variable (report : E × Bool → (E × Bool) × ℕ)

/-- Read the report for the dart at a numbered slot; pad unused slots by zeros. -/
noncomputable def slotFace (v : V) (i : Fin 4) : ℕ × ℕ × ℕ :=
  match Function.partialInv (num v) i with
  | none => (0, 0, 0)
  | some p =>
    let (m, d) := report p.val
    let c := dartCode G num name m
    (c.1, c.2, d)

@[simp] theorem slotFace_port {v : V} (p : G.Port v) :
    slotFace G num name report v (num v p) =
      ((dartCode G num name (report p.val).1).1,
       (dartCode G num name (report p.val).1).2, (report p.val).2) := by
  simp only [slotFace, Function.partialInv_left (num v).injective p]

@[simp] theorem slotFace_none (v : V) (i : Fin 4) (h : ¬∃ p, num v p = i) :
    slotFace G num name report v i = (0, 0, 0) := by
  simp [slotFace, Function.partialInv, h]

/-- The collection of local slot fields determines the entire dart report. -/
theorem slotFace_injective (hn : Function.Injective name) :
    Function.Injective (slotFace G num name) := by
  intro f g he
  funext p
  let q : G.Port (G.vertex p.1 p.2) := ⟨p, rfl⟩
  have h := congrFun (congrFun he (G.vertex p.1 p.2)) (num _ q)
  simp only [slotFace_port] at h
  have hc := congrArg (fun a : ℕ × ℕ × ℕ => (a.1, a.2.1)) h
  exact Prod.ext (dartCode_injective G num name hn hc) (congrArg (fun a => a.2.2) h)

end PlanarCertSize

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PortTreeCover
section
/-! # Recognition of a replacement tree from its local port roles

Orienting each tree edge toward a root gives one parent edge for every other
vertex. A local covering lifts this edge uniquely. Following lifted parent
edges to their root assigns a root preimage to each vertex of the cover.
Both ends of an edge have the same assigned root, so the assignment is
constant on each connected component.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

variable {V E W D : Type*} {G : PortGraph V E} {H : PortGraph W D} {r : W}

/-- Rooted description of an internally wired tree with arbitrary original
edge orientations. The edge at each nonroot vertex joins it to a vertex of
smaller depth, and these parent edges exhaust the internal wires exactly once. -/
structure RootedTreeData (H : PortGraph W D) (r : W) where
  edge : {w : W // w ≠ r} ≃ D
  side : {w : W // w ≠ r} → Bool
  at_child : ∀ w, H.vertex (edge w) (side w) = w.val
  depth : W → ℕ
  toward_root : ∀ w, depth (H.vertex (edge w) (!(side w))) < depth w.val

namespace RootedTreeData

/-- A parent-edge descent connects the root to every role of the tree. -/
theorem connected (T : RootedTreeData H r) : H.ConnectedFrom r := by
  intro w
  induction w using (measure T.depth).wf.induction with
  | h w ih =>
    by_cases hw : w = r
    · subst w
      exact .refl
    let s : {w : W // w ≠ r} := ⟨w, hw⟩
    refine (ih _ (T.toward_root s)).tail ⟨T.edge s, !(T.side s), rfl, ?_⟩
    simpa only [Bool.not_not] using T.at_child s

end RootedTreeData

/-- Vertices in the component containing a given internal tree vertex. -/
abbrev ComponentVertex (G : PortGraph V E) (v₀ : V) :=
  {v : V // Relation.ReflTransGen G.Adj v₀ v}

/-- A wire lies in the component exactly when its tail does. -/
abbrev ComponentEdge (G : PortGraph V E) (v₀ : V) :=
  {e : E // Relation.ReflTransGen G.Adj v₀ (G.tail e)}

theorem component_tail_iff {v₀ : V} (e : E) (b : Bool) :
    Relation.ReflTransGen G.Adj v₀ (G.tail e) ↔ Relation.ReflTransGen G.Adj v₀ (G.vertex e b) := by
  cases b
  · exact Iff.rfl
  · exact ⟨fun h => h.tail ⟨e, false, rfl, rfl⟩, fun h => h.tail ⟨e, true, rfl, rfl⟩⟩

/-- The port graph of one connected component, retaining both endpoint directions. -/
def component (G : PortGraph V E) (v₀ : V) : PortGraph (G.ComponentVertex v₀) (G.ComponentEdge v₀) where
  tail e := ⟨G.tail e.val, e.property⟩
  head e := ⟨G.head e.val, (component_tail_iff e.val true).mp e.property⟩

@[simp] theorem component_vertex_val {v₀ : V} (e : G.ComponentEdge v₀) (b : Bool) :
    ((G.component v₀).vertex e b).val = G.vertex e.val b := by cases b <;> rfl

/-- Any lifted walk from the chosen vertex stays in its internal component. -/
theorem component_connected (G : PortGraph V E) (v₀ : V) :
    (G.component v₀).ConnectedFrom ⟨v₀, .refl⟩ := by
  rintro ⟨x, hx⟩
  induction hx with
  | refl => exact .refl
  | tail h hstep ih =>
    obtain ⟨e, b, h₁, h₂⟩ := hstep
    let e' : G.ComponentEdge v₀ := ⟨e, (component_tail_iff e b).mpr (h₁.symm ▸ h)⟩
    exact ih.tail ⟨e', b, Subtype.ext ((component_vertex_val _ _).trans h₁),
      Subtype.ext ((component_vertex_val _ _).trans h₂)⟩

namespace Covering

noncomputable section
open scoped Classical

variable (f : Covering G H) (T : RootedTreeData H r)

private def upEdge (v : V) (h : f.vertexName v ≠ r) : E :=
  let s := (⟨f.vertexName v, h⟩ : {w : W // w ≠ r})
  (f.lift (T.edge s) (T.side s) v (T.at_child s).symm).exists.choose

private theorem upEdge_spec (v : V) (h : f.vertexName v ≠ r) :
    let s := (⟨f.vertexName v, h⟩ : {w : W // w ≠ r})
    G.vertex (f.upEdge T v h) (T.side s) = v ∧ f.edgeName (f.upEdge T v h) = T.edge s :=
  (f.lift _ _ v (T.at_child ⟨f.vertexName v, h⟩).symm).exists.choose_spec

private def upVertex (v : V) (h : f.vertexName v ≠ r) : V :=
  G.vertex (f.upEdge T v h) (!(T.side ⟨f.vertexName v, h⟩))

private theorem upVertex_depth (v : V) (h : f.vertexName v ≠ r) :
    T.depth (f.vertexName (f.upVertex T v h)) < T.depth (f.vertexName v) := by
  rw [upVertex, f.incidence, (f.upEdge_spec T v h).2]
  exact T.toward_root _

/-- End of the unique lift of the parent path from a vertex to the root role. -/
private def rootLift (v : V) : V :=
  if h : f.vertexName v = r then v else rootLift (f.upVertex T v h)
termination_by T.depth (f.vertexName v)
decreasing_by exact f.upVertex_depth T v h

private theorem rootLift_name (v : V) : f.vertexName (f.rootLift T v) = r := by
  induction v using (measure (T.depth ∘ f.vertexName)).wf.induction with
  | h v ih =>
    rw [rootLift]
    split_ifs with hv
    · exact hv
    · exact ih _ (f.upVertex_depth T v hv)

private theorem rootLift_edge (e : E) :
    f.rootLift T (G.vertex e false) = f.rootLift T (G.vertex e true) := by
  let s := T.edge.symm (f.edgeName e)
  have he : T.edge s = f.edgeName e := T.edge.apply_symm_apply _
  let b := T.side s
  have hv : f.vertexName (G.vertex e b) = s.val := by rw [f.incidence, ← he]; exact T.at_child s
  have hn : f.vertexName (G.vertex e b) ≠ r := hv ▸ s.property
  have hs : (⟨f.vertexName (G.vertex e b), hn⟩ : {w : W // w ≠ r}) = s := Subtype.ext hv
  have hu : f.upEdge T (G.vertex e b) hn = e := by
    apply (f.lift (T.edge s) b (G.vertex e b) (hv.trans (T.at_child s).symm)).unique
    · simpa only [hs] using f.upEdge_spec T (G.vertex e b) hn
    · exact ⟨rfl, he.symm⟩
  have h : f.rootLift T (G.vertex e b) = f.rootLift T (G.vertex e (!b)) := by
    rw [rootLift, dite_eq_right hn, upVertex, hu, hs]
  cases hb : b
  · simpa only [hb, Bool.not_false] using h
  · simpa only [hb, Bool.not_true] using h.symm

include T

/-- On a connected component of a port cover of a tree, exactly one vertex
carries the root role. The connected source may be based at any vertex. -/
theorem unique_root_of_tree {v₀ : V} (hc : G.ConnectedFrom v₀) :
    ∃! v, f.vertexName v = r := by
  have same (v : V) : f.rootLift T v₀ = f.rootLift T v := by
    induction hc v with
    | refl => rfl
    | tail _ hadj ih =>
      obtain ⟨e, b, rfl, rfl⟩ := hadj
      apply ih.trans
      cases b
      · exact f.rootLift_edge T e
      · exact (f.rootLift_edge T e).symm
  refine ⟨f.rootLift T v₀, f.rootLift_name T _, fun v hv => ?_⟩
  simpa only [rootLift.eq_def f T v, dite_eq_left hv] using (same v).symm

/-- A locally bijective role assignment identifies a whole connected
internal component with one copy of its designated tree, on vertices and
on labelled edges. No pinned root in the component is required. -/
theorem bijective_names_of_tree {v₀ : V} (hc : G.ConnectedFrom v₀) :
    Function.Bijective f.vertexName ∧ Function.Bijective f.edgeName :=
  f.bijective_names T.connected (f.unique_root_of_tree T hc)

/-- Restrict the local role map to the connected component of one actual
vertex. Every lift of a port used here belongs to that component. -/
def onComponent (v₀ : V) : Covering (G.component v₀) H where
  vertexName x := f.vertexName x.val
  edgeName e := f.edgeName e.val
  incidence e b := by rw [component_vertex_val, f.incidence]
  lift d b x h := by
    obtain ⟨e, he, hu⟩ := f.lift d b x.val h
    let e' : G.ComponentEdge v₀ := ⟨e, (component_tail_iff e b).mpr (he.1.symm ▸ x.property)⟩
    refine ⟨e', ⟨Subtype.ext ((component_vertex_val _ _).trans he.1), he.2⟩, ?_⟩
    intro y hy
    exact Subtype.ext (hu _ ⟨(component_vertex_val y b).symm.trans (congrArg Subtype.val hy.1), hy.2⟩)

/-- Even when the internal-edge graph is disconnected, each of its components
contains precisely one vertex of every role and one copy of every internal
tree edge. -/
theorem bijective_component_names_of_tree (v₀ : V) :
    Function.Bijective (fun x : G.ComponentVertex v₀ => f.vertexName x.val) ∧
    Function.Bijective (fun e : G.ComponentEdge v₀ => f.edgeName e.val) :=
  (f.onComponent v₀).bijective_names_of_tree T (G.component_connected v₀)

end
end Covering
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PortPatchContraction
section
/-! # Contraction across a partition into patches

An edge with both endpoints in the same patch is summed out there. A cut
edge carries one shared index into the two patch tensors. This separates
the original scalar contraction into open patch contractions and permits
their independent replacement by sums of open tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

namespace PortGraph

variable {V E J : Type*} (G : PortGraph V E) (p : V → J)

/-- Edges whose two endpoint vertices belong to different patches. -/
abbrev CrossEdge := {e : E // p (G.tail e) ≠ p (G.head e)}

/-- The edges internal to patch `j`, including loops. -/
abbrev PatchInternal (j : J) := {e : E // p (G.tail e) = j ∧ p (G.head e) = j}

/-- The cut edges incident to patch `j`. Each contributes one stub there. -/
abbrev PatchBoundary (j : J) :=
  {e : G.CrossEdge p // p (G.tail e.val) = j ∨ p (G.head e.val) = j}

/-- Wire assignments split into one assignment on the cut edges and one
assignment on the internal edges of each patch. -/
def patchAssignmentEquiv (A : E → Type*) :
    ((e : E) → A e) ≃
      ((e : G.CrossEdge p) → A e.val) × ((j : J) → (e : G.PatchInternal p j) → A e.val) where
  toFun a := (fun e => a e.val, fun _ e => a e.val)
  invFun z e := if h : p (G.tail e) = p (G.head e) then
    z.2 (p (G.tail e)) ⟨e, rfl, h.symm⟩ else z.1 ⟨e, h⟩
  left_inv a := by funext e; dsimp; split <;> rfl
  right_inv z := by
    refine Prod.ext (funext fun e => by simp [e.property]) ?_
    funext j e
    obtain ⟨e, rfl, h⟩ := e
    simp [h]

variable {A : E → Type*}

/-- Read all local indices at a vertex from this patch's internal assignment
and its fixed stub indices. -/
def patchAtVertex {j : J} (x : (e : G.PatchBoundary p j) → A e.1.1)
    (y : (e : G.PatchInternal p j) → A e.val) (v : {v : V // p v = j}) :
    G.State A v.val := by
  rintro ⟨⟨e, b⟩, hv⟩
  have hit : p (G.tail e) = j ∨ p (G.head e) = j := by
    have h := (congrArg p hv).trans v.property
    cases b with
    | false => exact Or.inl h
    | true => exact Or.inr h
  by_cases h : p (G.tail e) = p (G.head e)
  · have inside : p (G.tail e) = j ∧ p (G.head e) = j := by
      rcases hit with ht | hh
      · exact ⟨ht, h.symm.trans ht⟩
      · exact ⟨h.trans hh, hh⟩
    exact y ⟨e, inside⟩
  · exact x ⟨⟨e, h⟩, hit⟩

private theorem patchAtVertex_of_global (a : (e : E) → A e) {j : J} (v : {v : V // p v = j}) :
    G.patchAtVertex p (fun e => a e.1.1) (fun e => a e.1) v = G.atVertex a v.1 := by
  funext port
  obtain ⟨⟨e,b⟩, hv⟩ := port
  simp only [patchAtVertex, atVertex]
  split <;> rfl

variable {K : Type*} [CommSemiring K] [Fintype V] [Fintype E] [∀ e, Fintype (A e)]

/-- Contract all internal wires of a patch with its incident stub indices fixed. -/
def patchContraction (U : (v : V) → G.State A v → K) (j : J)
    (x : (e : G.PatchBoundary p j) → A e.1.1) : K :=
  ∑ y : (e : G.PatchInternal p j) → A e.1, ∏ v : {v : V // p v = j},
    U v.val (G.patchAtVertex p x y v)

variable [Fintype J]

/-- Independent patch contractions glue to the original scalar network.
Every cut wire is identified once and summed over once. -/
theorem contraction_eq_patchContractions (U : (v : V) → G.State A v → K) :
    G.contraction U = ∑ x : (e : G.CrossEdge p) → A e.val,
      ∏ j, G.patchContraction p U j (fun e => x e.val) := by
  unfold contraction patchContraction
  simp_rw [Fintype.prod_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (G.patchAssignmentEquiv p A)
  intro a
  simp only [patchAssignmentEquiv, Equiv.coe_fn_mk, patchAtVertex_of_global]
  rw [← Fintype.prod_sigma']
  exact Fintype.prod_equiv (Equiv.sigmaFiberEquiv p).symm _ _ (fun _ => rfl)

/-- Replacing each open patch tensor by a finite sum expands the network
as a sum indexed by one choice of replacement in each patch. -/
theorem contraction_eq_sum_patchReplacements (U : (v : V) → G.State A v → K)
    (R : J → Type*) [∀ j, Fintype (R j)]
    (T : (j : J) → R j → ((e : G.PatchBoundary p j) → A e.1.1) → K)
    (h : ∀ j s, G.patchContraction p U j s = ∑ r, T j r s) :
    G.contraction U = ∑ r : (j : J) → R j, ∑ x : (e : G.CrossEdge p) → A e.val,
      ∏ j, T j (r j) (fun e => x e.val) := by
  rw [G.contraction_eq_patchContractions p U]
  simp_rw [h, Fintype.prod_sum]
  exact Finset.sum_comm

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PortPatchSubstitution
section
/-!
# Simultaneous substitution of open tensor networks

A replacement keeps one stub for each original cut edge at each end. Its
internal wires have their own alphabets. Splicing attaches the cut edges at
the prescribed local vertices and retains every internal wire. This applies
in particular to a trivalent tree with boundary stubs.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

namespace PortGraph

universe u v w

/-- A finite tensor network with named open stubs. A local entry reads the
internal ports and the open stubs attached at that vertex. -/
structure OpenNetwork (S : Type*) (D : S → Type u) (K : Type*) where
  Vertex : Type v
  Wire : Type w
  graph : PortGraph Vertex Wire
  Index : Wire → Type u
  attach : S → Vertex
  table : (v : Vertex) → graph.State Index v → ((s : {s : S // attach s = v}) → D s.val) → K
  [vertexFintype : Fintype Vertex]
  [wireFintype : Fintype Wire]
  [indexFintype : ∀ e, Fintype (Index e)]

attribute [instance] OpenNetwork.vertexFintype OpenNetwork.wireFintype OpenNetwork.indexFintype

/-- Sum the internal assignments, holding the stub assignment fixed. -/
def OpenNetwork.eval {S K : Type*} {D : S → Type*} [CommSemiring K]
    (T : OpenNetwork S D K) (s : (b : S) → D b) : K :=
  ∑ y : (e : T.Wire) → T.Index e, ∏ v, T.table v (T.graph.atVertex y v) (fun b => s b.val)

variable {V E J K : Type*} (G : PortGraph V E) (p : V → J) {A : E → Type u}

/-- One finite open network for each patch, with the original cut wires as
its boundary and the corresponding original index types on those wires. -/
abbrev PatchNetworks (A : E → Type u) (K : Type*) :=
  (j : J) → OpenNetwork.{u,v,v} (G.PatchBoundary p j) (fun b => A b.1.1) K

variable (T : G.PatchNetworks p A K)

/-- Keep the cut wires, add each new internal wire in its own patch, and
attach each end of each cut wire at its prescribed replacement vertex. -/
def splice : PortGraph ((j : J) × (T j).Vertex)
    (G.CrossEdge p ⊕ ((j : J) × (T j).Wire)) where
  tail
    | .inl e => ⟨p (G.tail e.1), (T _).attach ⟨e, Or.inl rfl⟩⟩
    | .inr ⟨j, e⟩ => ⟨j, (T j).graph.tail e⟩
  head
    | .inl e => ⟨p (G.head e.1), (T _).attach ⟨e, Or.inr rfl⟩⟩
    | .inr ⟨j, e⟩ => ⟨j, (T j).graph.head e⟩

/-- The old alphabet on cut wires and each replacement's alphabet on its
own internal wires. -/
def spliceIndex : G.CrossEdge p ⊕ ((j : J) × (T j).Wire) → Type u
  | .inl e => A e.1
  | .inr ⟨j, e⟩ => (T j).Index e

instance [∀ e, Fintype (A e)] (e) : Fintype (G.spliceIndex p T e) := by
  cases e with
  | inl e => exact inferInstanceAs (Fintype (A e.1))
  | inr e => exact (T e.1).indexFintype e.2

def spliceInternalPort {j : J} {v : (T j).Vertex} (b : (T j).graph.Port v) :
    (G.splice p T).Port ⟨j, v⟩ :=
  ⟨(.inr ⟨j, b.1.1⟩, b.1.2), by
    obtain ⟨⟨e,i⟩, he⟩ := b
    cases i <;> exact congrArg (Sigma.mk j) he⟩

def spliceBoundaryPort {j : J} {v : (T j).Vertex}
    (b : {s : G.PatchBoundary p j // (T j).attach s = v}) : (G.splice p T).Port ⟨j, v⟩ :=
  ⟨(.inl b.1.1, if p (G.tail b.1.1.1) = j then false else true), by
    obtain ⟨⟨e, he⟩, rfl⟩ := b
    dsimp only
    split_ifs with h
    · subst j
      rfl
    · obtain ht | rfl := he
      · exact (h ht).elim
      · rfl⟩

/-- Read a table of the spliced graph by indexing the internal ports and
the external ports landing at this vertex. -/
def spliceTable (v : (j : J) × (T j).Vertex) :
    (G.splice p T).State (G.spliceIndex p T) v → K :=
  fun z => (T v.1).table v.2 (fun b => z (G.spliceInternalPort p T b))
    (fun b => z (G.spliceBoundaryPort p T b))

variable [Fintype J] [Fintype E] [∀ e, Fintype (A e)] [CommSemiring K]

/-- Gluing the open network on each patch has exactly the contraction of the
explicit spliced port graph. -/
theorem contraction_splice :
    (G.splice p T).contraction (G.spliceTable p T) =
      ∑ x : (e : G.CrossEdge p) → A e.1, ∏ j, (T j).eval (fun b => x b.1) := by
  unfold contraction OpenNetwork.eval
  simp_rw [Fintype.prod_sum]
  rw [← Fintype.sum_prod_type']
  let : DecidableEq (G.CrossEdge p ⊕ ((j : J) × (T j).Wire)) := Classical.decEq _
  apply Fintype.sum_equiv ((Equiv.sumPiEquivProdPi (G.spliceIndex p T)).trans
    ((Equiv.refl _).prodCongr (Equiv.piCurry (fun j e => (T j).Index e))))
  intro z
  rw [Fintype.prod_sigma]
  rfl

/-- Simultaneous local replacement by a finite sum of open networks yields a
sum of contractions of genuine spliced port graphs. -/
theorem contraction_eq_sum_splices [Fintype V] (U : (v : V) → G.State A v → K)
    (R : J → Type*) [∀ j, Fintype (R j)]
    (N : (j : J) → R j → OpenNetwork (G.PatchBoundary p j) (fun b => A b.1.1) K)
    (h : ∀ j s, G.patchContraction p U j s = ∑ r, (N j r).eval s) :
    G.contraction U = ∑ r : (j : J) → R j,
      (G.splice p (fun j => N j (r j))).contraction (G.spliceTable p (fun j => N j (r j))) := by
  simp_rw [G.contraction_splice p]
  exact G.contraction_eq_sum_patchReplacements p U R (fun j r => (N j r).eval) h

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementAssembly
section
/-!
# Assembling patches by their named boundary ports

The cut wires and their attachment to the *named stubs* survive replacement.
The vertex at a stub can change. A single boundary pairing therefore specifies
both the old and new closed graphs, even in configurations with parallel wires
or loops inside a patch. Each cut wire has exactly one tail and one head.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

universe u

/-- The incidence data of a finite patch, with one attachment vertex per
named stub. -/
structure OpenPiece (S : Type u) where
  Vertex : Type u
  Edge : Type u
  graph : PortGraph Vertex Edge
  attach : S → Vertex
  [vertexFintype : Fintype Vertex]
  [edgeFintype : Fintype Edge]

attribute [instance] OpenPiece.vertexFintype OpenPiece.edgeFintype

/-- A pairing of the stubs of the different occurrences. The equivalence
keeps both ports of every exterior edge and precludes dangling stubs. -/
structure StubPairing {J : Type u} (S : J → Type u) where
  Wire : Type u
  [wireFintype : Fintype Wire]
  ends : Wire × Bool ≃ Σ j, S j
  cross : ∀ e, (ends (e,false)).1 ≠ (ends (e,true)).1

attribute [instance] StubPairing.wireFintype

namespace StubPairing

variable {J : Type u} {S : J → Type u} (C : StubPairing S) (P : ∀ j, OpenPiece (S j))

/-- One copy of every piece vertex. -/
abbrev Vertex := Σ j, (P j).Vertex

/-- Retain the single set of exterior wires and allocate disjoint copies
of the wires internal to each occurrence. -/
abbrev Edge := C.Wire ⊕ Σ j, (P j).Edge

/-- The landing site of either end of a cut wire. -/
def outside (e : C.Wire) (b : Bool) : Vertex P :=
  ⟨(C.ends (e,b)).1, (P _).attach (C.ends (e,b)).2⟩

/-- Gluing along the pairing gives an oriented multigraph. -/
def assemble : PortGraph (Vertex P) (C.Edge P) where
  tail
    | .inl e => C.outside P e false
    | .inr ⟨j,e⟩ => ⟨j, (P j).graph.tail e⟩
  head
    | .inl e => C.outside P e true
    | .inr ⟨j,e⟩ => ⟨j, (P j).graph.head e⟩

@[simp] theorem vertex_exterior (e : C.Wire) (b : Bool) :
    (C.assemble P).vertex (.inl e) b = C.outside P e b := by cases b <;> rfl

@[simp] theorem vertex_internal (j : J) (e : (P j).Edge) (b : Bool) :
    (C.assemble P).vertex (.inr ⟨j,e⟩) b = ⟨j, (P j).graph.vertex e b⟩ := by cases b <;> rfl

/-- The cut wires of the assembled graph are exactly the original paired
wires. In particular deleting the internal wires does not identify any
parallel cut edges. -/
def exteriorEquiv : C.Wire ≃ (C.assemble P).CrossEdge Sigma.fst where
  toFun e := ⟨.inl e, C.cross e⟩
  invFun e := match e with
    | ⟨.inl e,_⟩ => e
    | ⟨.inr ⟨_,_⟩, h⟩ => False.elim (h rfl)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨e,h⟩
    rcases e with e | ⟨j,e⟩
    · rfl
    · exact False.elim (h rfl)

/-- The internal wires of an assembled occurrence recover its local wire
set, with loops retained. -/
def internalEquiv (j : J) : (P j).Edge ≃ (C.assemble P).PatchInternal Sigma.fst j where
  toFun e := ⟨.inr ⟨j,e⟩, rfl, rfl⟩
  invFun
    | ⟨.inl e,ht,hh⟩ => False.elim (C.cross e (ht.trans hh.symm))
    | ⟨.inr ⟨k,e⟩,ht,_⟩ => (show k = j from ht) ▸ e
  left_inv _ := rfl
  right_inv := by
    rintro ⟨e,ht,hh⟩
    rcases e with e | ⟨k,e⟩
    · exact False.elim (C.cross e (ht.trans hh.symm))
    · change k = j at ht
      subst k
      rfl

/-- Relabel a global dart by its occurrence and its local internal dart
or stub. -/
def dartEquiv : C.Edge P × Bool ≃ Σ j, (((P j).Edge × Bool) ⊕ S j) where
  toFun
    | (.inl e,b) => ⟨(C.ends (e,b)).1,.inr (C.ends (e,b)).2⟩
    | (.inr ⟨j,e⟩,b) => ⟨j,.inl (e,b)⟩
  invFun
    | ⟨_,.inr s⟩ => let q := C.ends.symm ⟨_,s⟩; (.inl q.1,q.2)
    | ⟨j,.inl (e,b)⟩ => (.inr ⟨j,e⟩,b)
  left_inv := by
    rintro ⟨e,b⟩
    rcases e with e | ⟨j,e⟩
    · simp
    · rfl
  right_inv := by
    rintro ⟨j,(⟨e,b⟩ | s)⟩
    · rfl
    · change (fun d : Σ j, S j => (⟨d.1, Sum.inr d.2⟩ : Σ j, (((P j).Edge × Bool) ⊕ S j)))
        (C.ends (C.ends.symm ⟨j,s⟩)) = _
      rw [Equiv.apply_symm_apply]

/-- The local vertex of an internal dart or named stub. -/
def owner (j : J) : ((P j).Edge × Bool) ⊕ S j → (P j).Vertex
  | .inl (e,b) => (P j).graph.vertex e b
  | .inr s => (P j).attach s

theorem dartEquiv_owner (q : C.Edge P × Bool) :
    (C.assemble P).vertex q.1 q.2 =
      ⟨(C.dartEquiv P q).1, owner P _ (C.dartEquiv P q).2⟩ := by
  rcases q with ⟨(e | ⟨j,e⟩),b⟩ <;> cases b <;> rfl

def localFiber {D V : J → Type u} (f : (j : J) → D j → V j) (j : J) (v : V j) :
    {q : Σ j, D j // (⟨q.1,f q.1 q.2⟩ : Σ j, V j) = ⟨j,v⟩} ≃ {d : D j // f j d = v} where
  toFun := by
    rintro ⟨⟨k,d⟩,h⟩
    obtain rfl : k = j := congrArg Sigma.fst h
    exact ⟨d, (Sigma.mk.inj_iff.mp h).2.eq⟩
  invFun d := ⟨⟨j,d.1⟩, congrArg (Sigma.mk j) d.2⟩
  left_inv := by
    rintro ⟨⟨k,d⟩,h⟩
    obtain rfl : k = j := congrArg Sigma.fst h
    rfl
  right_inv _ := rfl

/-- At an assembled vertex the local ports consist exactly of the internal
ports and the stubs attached at that vertex. -/
def portEquiv (j : J) (v : (P j).Vertex) :
    (C.assemble P).Port ⟨j,v⟩ ≃ (P j).graph.Port v ⊕ {s : S j // (P j).attach s = v} :=
  ((C.dartEquiv P).subtypeEquiv (fun q => by rw [C.dartEquiv_owner P q])).trans
    ((localFiber (owner P) j v).trans Equiv.subtypeSum)

end StubPairing
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementPartition
section
/-! # Recovering an original graph by gluing its induced patches -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

noncomputable section
open scoped Classical

universe u
variable {V E J : Type u} (G : PortGraph V E) (p : V → J) [Fintype V] [Fintype E]

/-- A cut edge supplies one named stub in each of its endpoint occurrences. -/
def boundaryPairing : StubPairing (G.PatchBoundary p) where
  Wire := G.CrossEdge p
  ends :=
    { toFun := fun q => if q.2 then ⟨p (G.head q.1.1),⟨q.1,Or.inr rfl⟩⟩
        else ⟨p (G.tail q.1.1),⟨q.1,Or.inl rfl⟩⟩
      invFun := fun s => (s.2.1, if p (G.tail s.2.1.1) = s.1 then false else true)
      left_inv := by
        rintro ⟨e,(_|_)⟩ <;> simp [e.property]
      right_inv := by
        rintro ⟨j,⟨e,h⟩⟩
        rcases h with rfl | rfl <;> simp [e.property] }
  cross e := e.property

/-- The induced old patch, keeping both internal edges and all outside stubs. -/
def originalPiece (j : J) : OpenPiece (G.PatchBoundary p j) where
  Vertex := {v : V // p v = j}
  Edge := G.PatchInternal p j
  graph :=
    { tail := fun e => ⟨G.tail e.1,e.property.1⟩
      head := fun e => ⟨G.head e.1,e.property.2⟩ }
  attach s := if h : p (G.tail s.1.1) = j then ⟨G.tail s.1.1,h⟩
    else ⟨G.head s.1.1,s.property.resolve_left h⟩

def originalVertexEquiv : StubPairing.Vertex (G.originalPiece p) ≃ V :=
  Equiv.sigmaFiberEquiv p

/-- Recover the original edge name by forgetting whether this was an internal
edge or an exterior wire. -/
def originalEdgeEquiv : (G.boundaryPairing p).Edge (G.originalPiece p) ≃ E where
  toFun
    | .inl e => e.1
    | .inr ⟨_,e⟩ => e.1
  invFun e := if h : p (G.tail e) = p (G.head e) then .inr ⟨_,⟨e,rfl,h.symm⟩⟩
    else .inl ⟨e,h⟩
  left_inv := by
    rintro (⟨e,h⟩ | ⟨j,⟨e,ht,hh⟩⟩)
    · simp [h]
    · subst j
      simp [hh.symm]
  right_inv e := by by_cases h : p (G.tail e) = p (G.head e) <;> simp [h]

theorem original_incidence (e : (G.boundaryPairing p).Edge (G.originalPiece p)) (b : Bool) :
    G.originalVertexEquiv p (((G.boundaryPairing p).assemble (G.originalPiece p)).vertex e b) =
      G.vertex (G.originalEdgeEquiv p e) b := by
  rcases e with e | ⟨j,e⟩
  · cases b with
    | false =>
      change ((G.originalPiece p (p (G.tail e.1))).attach ⟨e,Or.inl rfl⟩).1 = G.tail e.1
      simp [originalPiece]
    | true =>
      change ((G.originalPiece p (p (G.head e.1))).attach ⟨e,Or.inr rfl⟩).1 = G.head e.1
      simp [originalPiece, e.property]
  · cases b <;> rfl

end
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0038x2
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.MachinePadding
section
/-!
# Fixed-length guesses for the signed witness

The deterministic verifier reads a guess only when a step requests a fresh bit. At a valid
halt it accepts the signed output only if all unread guesses are zero. Thus each computation
path has a unique padded guess string, even when different paths reach the same configuration.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedMachine

variable {C : Type*}

/-- Execute the branch addressed by the guess string. Report zero on timeout, failure,
exhaustion of the guesses at a branch, or a nonzero unused suffix. -/
def paddedOutput (next : C → Outcome C) : ℕ → C → {g : ℕ} → (Fin g → Bool) → Output
  | 0, _, _, _ => .zero
  | fuel + 1, cfg, g, bits =>
    match next cfg with
    | .fail => .zero
    | .halt out => if bits = (fun _ ↦ false) then out else .zero
    | .step c => paddedOutput next fuel c bits
    | .branch a b =>
      match g, bits with
      | 0, _ => .zero
      | _ + 1, bs => paddedOutput next fuel (if bs 0 then b else a) (Fin.tail bs)

/-- Integer value of the deterministic verifier's signed output. -/
def paddedRun (next : C → Outcome C) (fuel : ℕ) (cfg : C) {g : ℕ} (bits : Fin g → Bool) : ℤ :=
  (paddedOutput next fuel cfg bits).value

private theorem sum_cons {g : ℕ} (f : (Fin (g + 1) → Bool) → ℤ) :
    ∑ bits, f bits =
      (∑ tail, f (Fin.cons false tail)) + ∑ tail, f (Fin.cons true tail) := by
  let e := Fin.consEquiv fun _ : Fin (g + 1) ↦ Bool
  rw [← e.sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

/-- Summing over all fixed-length guesses recovers the signed path sum. Any guess length
at least the clock bound gives the same sum. -/
theorem sum_paddedRun (next : C → Outcome C) (fuel : ℕ) (cfg : C) {g : ℕ}
    (h : fuel ≤ g) : ∑ bits : Fin g → Bool, paddedRun next fuel cfg bits = run next fuel cfg := by
  induction fuel generalizing g cfg with
  | zero => simp [run, paddedRun, paddedOutput, Output.value]
  | succ fuel ih =>
    cases g with
    | zero => omega
    | succ g =>
      cases e : next cfg with
      | fail => simp [run, paddedRun, paddedOutput, e, Output.value]
      | halt out =>
        have hz : Output.zero.value = 0 := rfl
        simp [run, paddedRun, paddedOutput, e, apply_ite Output.value, hz]
      | step c =>
        simpa [run, paddedRun, paddedOutput, e] using ih c (g := g + 1) (by omega)
      | branch a b =>
        rw [sum_cons]
        simpa [run, paddedRun, paddedOutput, e] using
          congrArg₂ (· + ·) (ih a (g := g) (by omega)) (ih b (g := g) (by omega))

/-- The signed count is the difference between two ordinary counts of padded guesses. -/
theorem run_eq_card_pos_sub_card_neg (next : C → Outcome C) (fuel : ℕ) (cfg : C)
    {g : ℕ} (h : fuel ≤ g) :
    run next fuel cfg =
      ((Finset.univ.filter fun bits : Fin g → Bool ↦ paddedOutput next fuel cfg bits = .pos).card : ℤ) -
      (Finset.univ.filter fun bits : Fin g → Bool ↦ paddedOutput next fuel cfg bits = .neg).card := by
  have score (o : Output) : o.value = (if o = .pos then 1 else 0) - (if o = .neg then 1 else 0) := by
    cases o <;> decide
  rw [← sum_paddedRun next fuel cfg h]
  simp_rw [paddedRun, score, Finset.sum_sub_distrib]
  simp

end SignedMachine

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.MachineLookup
section
/-!
# Counting work-symbol tests in the machine interpreter

The rule search compares a rule's state and input symbol before inspecting any work
tape. The count records one test for each comparison of a work head with a symbol.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedMachine

/-- Compare the requested symbols with the work heads, stopping at the first mismatch. -/
def matchWork : List Symbol → List Tape → Bool × ℕ
  | [], [] => (true, 0)
  | [], _ :: _ | _ :: _, [] => (false, 0)
  | s :: ss, t :: ts =>
    if s == t.head then
      let rest := matchWork ss ts
      (rest.1, rest.2 + 1)
    else (false, 1)

theorem matchWork_spec (ss : List Symbol) (ts : List Tape) :
    (matchWork ss ts).1 = (ss == ts.map Tape.head) ∧ (matchWork ss ts).2 ≤ ts.length := by
  induction ss generalizing ts with
  | nil => cases ts <;> exact ⟨rfl, Nat.zero_le _⟩
  | cons s ss ih =>
    cases ts with
    | nil => trivial
    | cons t ts =>
      have ⟨h₁, h₂⟩ := ih ts
      change (matchWork (s :: ss) (t :: ts)).1 = ((s == t.head) && (ss == ts.map Tape.head)) ∧ _
      cases e : s == t.head <;> simp [matchWork, e, h₁, h₂]

/-- Find the first applicable rule, counting the work-symbol tests actually performed. -/
def scanRules (cfg : Config) : List Rule → Option Rule × ℕ
  | [] => (none, 0)
  | r :: rs =>
    if r.state == cfg.state && r.inputSymbol == cfg.inputTape.head then
      let tested := matchWork r.workSymbols cfg.work
      if tested.1 then (some r, tested.2)
      else
        let rest := scanRules cfg rs
        (rest.1, tested.2 + rest.2)
    else scanRules cfg rs

/-- The profiled search selects the rule used by `Program.next`. Even malformed rules
with too many requested symbols perform at most one comparison per actual tape. -/
theorem scanRules_spec (cfg : Config) (rs : List Rule) :
    (scanRules cfg rs).1 = rs.find? (fun r ↦ r.state == cfg.state &&
      r.inputSymbol == cfg.inputTape.head && r.workSymbols == cfg.work.map Tape.head) ∧
    (scanRules cfg rs).2 ≤ rs.length * cfg.work.length := by
  induction rs with
  | nil => simp [scanRules]
  | cons r rs ih =>
    obtain ⟨hf, hc⟩ := ih
    have ⟨hm, ht⟩ := matchWork_spec r.workSymbols cfg.work
    cases e : (r.state == cfg.state && r.inputSymbol == cfg.inputTape.head)
    · simp [scanRules, e, hf, Nat.succ_mul]
      omega
    · cases w : (matchWork r.workSymbols cfg.work).1 <;>
        simp [scanRules, e, ← hm, w, hf, Nat.succ_mul] <;> omega

end SignedMachine

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0039
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.BlockDiagRank
section
/-! # Ranks of matrices with two independent blocks -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- The rank of a rectangular block diagonal matrix is the sum of its block ranks. -/
theorem rank_fromBlocks_diagonal {F I J I' J' : Type*} [Field F] [Fintype J] [Fintype J']
    (A : Matrix I J F) (B : Matrix I' J' F) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow I I' F F
  let d := LinearEquiv.sumArrowLequivProdArrow J J' F F
  have h : (Matrix.fromBlocks A 0 0 B).mulVecLin =
      e.symm.toLinearMap ∘ₗ (A.mulVecLin.prodMap B.mulVecLin) ∘ₗ d.toLinearMap := by
    apply LinearMap.ext
    intro x
    ext (i | i) <;> simp [Matrix.fromBlocks_mulVec, e, d] <;> rfl
  rw [Matrix.rank, h, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top, LinearEquiv.finrank_map_eq, LinearMap.range_prodMap,
    (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]
  rfl

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ComparisonCatalyst
section
/-!
# Removing an additive catalyst from strict comparison

A one-unit gain in an ordered semiring can be amplified while reusing its
additive catalyst. Bounding the resulting multiplicative catalyst by a natural
number gives a uniform comparison of all positive powers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {S : Type*} [CommSemiring S] [Preorder S] [IsOrderedAddMonoid S] [IsOrderedMonoid S]

omit [IsOrderedMonoid S] in
private theorem reuse_additive_catalyst {a b w : S} (h : a + w ≤ b + w) (n : ℕ) :
    (n : S) * a + w ≤ n * b + w := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ((n + 1 : ℕ) : S) * a + w = a + (n * a + w) := by push_cast; ring
      _ ≤ a + (n * b + w) := add_le_add_right ih _
      _ = n * b + (a + w) := by ring
      _ ≤ n * b + (b + w) := add_le_add_right h _
      _ = ((n + 1 : ℕ) : S) * b + w := by push_cast; ring

/-- A strict additive gain yields a single natural overhead for every power. -/
theorem powerComparison_of_additiveGain
    (hzero : ∀ z : S, 0 ≤ z) (hbound : ∀ z : S, ∃ n : ℕ, z ≤ (n : S))
    {x y : S} (hy : 1 ≤ y) (gain : ∃ s w : S, 1 + s * x + w ≤ s * y + w) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  obtain ⟨s, w, hgain⟩ := gain
  obtain ⟨j, hj⟩ := hbound w
  let J : S := (j : S) + 1
  have hJ : 1 ≤ J := by
    simpa only [J, zero_add] using add_le_add_left (hzero (j : S)) 1
  have hw : w ≤ J * y := calc
    w ≤ (j : S) := hj
    _ ≤ J := by simpa only [J, add_zero] using add_le_add_right (hzero 1) (j : S)
    _ = J * 1 := (mul_one _).symm
    _ ≤ J * y := mul_le_mul_right hy J
  obtain ⟨r, hr⟩ := hbound (J * x)
  let t : S := r * s + J
  have ht : 1 ≤ t := hJ.trans (by
    simpa only [t, zero_add] using add_le_add_left (hzero ((r : S) * s)) J)
  have hxy : t * x ≤ t * y := calc
    t * x = r * s * x + J * x := by dsimp [t]; ring
    _ ≤ r * s * x + r := add_le_add_right hr _
    _ = r * (1 + s * x) + 0 := by ring
    _ ≤ r * (1 + s * x) + w := add_le_add_right (hzero w) _
    _ ≤ r * (s * y) + w := reuse_additive_catalyst hgain r
    _ ≤ r * (s * y) + J * y := add_le_add_right hw _
    _ = t * y := by dsimp [t]; ring
  have hpow (n : ℕ) : t * x ^ n ≤ t * y ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        t * x ^ (n + 1) = (t * x ^ n) * x := by rw [pow_succ, mul_assoc]
        _ ≤ (t * y ^ n) * x := mul_le_mul_left ih x
        _ = (t * x) * y ^ n := by ring
        _ ≤ (t * y) * y ^ n := mul_le_mul_left hxy _
        _ = t * y ^ (n + 1) := by ring
  obtain ⟨c, hc⟩ := hbound t
  refine ⟨c + 1, Nat.succ_pos _, fun n _ => ?_⟩
  calc
    x ^ n = 1 * x ^ n := (one_mul _).symm
    _ ≤ t * x ^ n := mul_le_mul_left ht _
    _ ≤ t * y ^ n := hpow n
    _ ≤ (c : S) * y ^ n := mul_le_mul_left hc _
    _ ≤ (c + 1) • y ^ n := by
      simpa only [succ_nsmul, nsmul_eq_mul, add_zero] using
        add_le_add_right (hzero (y ^ n)) ((c : S) * y ^ n)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ComparisonPreorder
section
/-!
# Adjoining a reversed tensor comparison

To separate `x` from `y`, impose the comparison `y ≤ x` and allow tensor
multipliers and a common direct summand. A compression of a positive natural
number in this enlarged preorder is a trade giving a scalar gain in the
original restriction order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {S : Type*} [CommSemiring S] [Preorder S]

/-- Compare after trading a multiple of `x` on the left for a multiple of `y`
on the right, retaining an arbitrary common summand. -/
def TradeLE (x y a b : S) : Prop := ∃ s w : S, a + s * x + w ≤ b + s * y + w

theorem TradeLE.of_le {x y a b : S} (h : a ≤ b) : TradeLE x y a b :=
  ⟨0, 0, by simpa using h⟩

theorem TradeLE.reversed (x y : S) : TradeLE x y y x :=
  ⟨1, 0, by simp [add_comm]⟩

variable [IsOrderedAddMonoid S]

theorem TradeLE.trans {x y a b c : S} (h : TradeLE x y a b) (g : TradeLE x y b c) :
    TradeLE x y a c := by
  obtain ⟨s, w, hs⟩ := h
  obtain ⟨t, v, ht⟩ := g
  refine ⟨s + t, w + v, ?_⟩
  calc
    _ = (a + s*x + w) + (t*x + v) := by ring
    _ ≤ (b + s*y + w) + (t*x + v) := add_le_add_left hs _
    _ = (s*y + w) + (b + t*x + v) := by ring
    _ ≤ (s*y + w) + (c + t*y + v) := add_le_add_right ht _
    _ = _ := by ring

theorem TradeLE.add {x y a b c d : S} (h : TradeLE x y a b) (g : TradeLE x y c d) :
    TradeLE x y (a + c) (b + d) := by
  obtain ⟨s, w, hs⟩ := h
  obtain ⟨t, v, ht⟩ := g
  refine ⟨s + t, w + v, ?_⟩
  calc
    _ = (a + s*x + w) + (c + t*x + v) := by ring
    _ ≤ (b + s*y + w) + (d + t*y + v) := add_le_add hs ht
    _ = _ := by ring

variable [IsOrderedMonoid S]

omit [IsOrderedAddMonoid S] in
theorem TradeLE.mul_left {x y a b : S} (z : S) (h : TradeLE x y a b) :
    TradeLE x y (z*a) (z*b) := by
  obtain ⟨s, w, hs⟩ := h
  refine ⟨z*s, z*w, ?_⟩
  calc
    _ = z * (a + s*x + w) := by ring
    _ ≤ z * (b + s*y + w) := mul_le_mul_right hs z
    _ = _ := by ring

/-- The enlarged preorder is installed only while extracting a separating state. -/
@[instance_reducible] def tradePreorder (x y : S) : Preorder S where
  le := TradeLE x y
  lt a b := TradeLE x y a b ∧ ¬ TradeLE x y b a
  le_refl a := TradeLE.of_le (le_refl a)
  le_trans _ _ _ := TradeLE.trans

/-- A compression in the enlarged preorder pays for all tensor powers in the
original order. -/
theorem powerComparison_of_tradeCompression (hzero : ∀ a : S, 0 ≤ a)
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S)) {x y : S} (hy : 1 ≤ y)
    {D : S} {m : ℕ} (hm : 0 < m) (h : TradeLE x y (D + m) D) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  obtain ⟨s, w, hs⟩ := h
  have hm' : (1 : S) ≤ (m : S) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simpa using add_le_add_left (hzero (n : S)) (1 : S)
  apply powerComparison_of_additiveGain hzero hbound hy
  refine ⟨s, D + w, ?_⟩
  calc
    _ ≤ (m : S) + s*x + (D+w) := add_le_add_left (add_le_add_left hm' _) _
    _ = D + m + s*x + w := by ring
    _ ≤ D + s*y + w := hs
    _ = _ := by ring

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ComparisonExpansion
section
/-!
# From strict tensor comparison to an ordinary sum

The comparison theorem gives a restriction of `K` direct copies of
`(⊕ j, Y j)^⊗n`. In coordinates each input to those local maps carries a
copy label and a word of direct-sum tags. Keeping a fixed copy and word
gives a local image of the corresponding product of `Y`'s. Summing the
nonzero images gives the ordinary sum needed by the doubling argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace ComparisonExpansion

open scoped BigOperators Classical
open Crossing

noncomputable section

variable {F I : Type*} [CommSemiring F] [Fintype I]

/-- The coefficient function obtained by summing weighted coordinate basis tensors. -/
def basisSum {A : I → Type*} {S : Type*} [Fintype S]
    (coord : S → ∀ i, A i) (weight : S → F) (x : ∀ i, A i) : F :=
  ∑ s, if x = coord s then weight s else 0

/-- A finite direct sum tags every local coordinate with the same summand index. -/
def directSum {J : Type*} [Fintype J] {A : J → I → Type*} [∀ j i, Fintype (A j i)]
    (Y : (j : J) → (∀ i, A j i) → F) : (∀ i, Σ j, A j i) → F :=
  basisSum (fun p : Σ j, ∀ i, A j i => fun i => ⟨p.1, p.2 i⟩) (fun p => Y p.1 p.2)

/-- Group corresponding coordinates at every site in the tensor product indexed by `w`. -/
def wordProduct {J P : Type*} [Fintype P] {A : J → I → Type*}
    (Y : (j : J) → (∀ i, A j i) → F) (w : P → J)
    (x : (i : I) → (t : P) → A (w t) i) : F :=
  ∏ t, Y (w t) (fun i => x i t)

/-- The corresponding grouped tensor power of a single tensor. -/
def power {A : I → Type*} (Y : (∀ i, A i) → F) (n : ℕ)
    (x : (i : I) → Fin n → A i) : F :=
  ∏ t, Y (fun i => x i t)

private theorem power_basisSum {A : I → Type*} {S : Type*} [Fintype S]
    (coord : S → ∀ i, A i) (weight : S → F) (n : ℕ) :
    power (basisSum coord weight) n =
      basisSum (fun z : Fin n → S => fun i t => coord (z t) i)
        (fun z => ∏ t, weight (z t)) := by
  funext x
  simp only [power, basisSum, Fintype.prod_sum, Fintype.prod_ite_zero]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  exact propext (by simp only [funext_iff]; exact forall_comm)

private theorem image_basisSum {A B : I → Type*} [∀ i, Fintype (A i)] {S : Type*}
    [Fintype S] (coord : S → ∀ i, A i) (weight : S → F)
    (M : ∀ i, B i → A i → F) (x : ∀ i, B i) :
    (∑ a, basisSum coord weight a * ∏ i, M i (x i) (a i)) =
      ∑ s, weight s * ∏ i, M i (x i) (coord s i) := by
  simp only [basisSum, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private def splitTags {J P : Type*} (A : J → Type*) :
    (P → Σ j, A j) ≃ Σ w : P → J, (t : P) → A (w t) where
  toFun x := ⟨fun t => (x t).1, fun t => (x t).2⟩
  invFun p t := ⟨p.1 t, p.2 t⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Expanding the comparison restriction supplies one local image for every
pair consisting of a copy and a word. Tensor formats may vary among the `Y j`. -/
theorem restriction_directSum_power {J : Type*} [Fintype J] {A : J → I → Type*}
    [∀ j i, Fintype (A j i)] {B : I → Type*} (Y : (j : J) → (∀ i, A j i) → F)
    (X : (∀ i, B i) → F) (K n : ℕ)
    (h : IsRestriction X (directSum (fun _ : Fin K => power (directSum Y) n))) :
    ∃ Z : Fin K × (Fin n → J) → (∀ i, B i) → F,
      X = ∑ p, Z p ∧ ∀ p, IsRestriction (Z p) (wordProduct Y p.2) := by
  obtain ⟨M, hM⟩ := h
  let M' (p : Fin K × (Fin n → J)) (i : I) (x : B i) (a : (t : Fin n) → A (p.2 t) i) :=
    M i x ⟨p.1, fun t => ⟨p.2 t, a t⟩⟩
  let Z (p : Fin K × (Fin n → J)) (x : ∀ i, B i) :=
    ∑ a, wordProduct Y p.2 a * ∏ i, M' p i (x i) (a i)
  refine ⟨Z, ?_, fun p => ⟨M' p, fun _ => rfl⟩⟩
  funext x
  rw [Finset.sum_apply, hM]
  unfold directSum
  rw [image_basisSum, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [power_basisSum]
  change (∑ a : (i : I) → Fin n → Σ j, A j i, _ * ∏ i, (fun i u v => M i u ⟨k, v⟩) i (x i) (a i)) = _
  rw [image_basisSum (A := fun i => Fin n → Σ j, A j i) _ _ (fun i u v => M i u ⟨k, v⟩) x]
  let e := splitTags (P := Fin n) (fun j => ∀ i, A j i)
  trans ∑ p : (w : Fin n → J) × ((t : Fin n) → ∀ i, A (w t) i),
    (∏ t, Y (p.1 t) (p.2 t)) * ∏ i, M' (k, p.1) i (x i) (fun t => p.2 t i)
  · exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact Fintype.sum_equiv (Equiv.piComm (fun t i => A (w t) i)) _ _ fun _ => rfl

/-- Reindex the nonzero terms of a nonzero finite sum. The map back to the
original index set retains the source of each surviving term. -/
theorem nonzero_terms_of_sum {P M : Type*} [Fintype P] [AddCommMonoid M]
    {x : M} (hx : x ≠ 0) (z : P → M) (hsum : x = ∑ p, z p) :
    ∃ L : ℕ, 0 < L ∧ L ≤ Fintype.card P ∧ ∃ idx : Fin L → P,
      (∀ l, z (idx l) ≠ 0) ∧ x = ∑ l, z (idx l) := by
  let S := {p : P // z p ≠ 0}
  let e := Fintype.equivFin S
  have hex : ∃ p, z p ≠ 0 := by
    by_contra! hz
    exact hx (hsum.trans (by simp [hz]))
  obtain ⟨p, hp⟩ := hex
  refine ⟨Fintype.card S, Fintype.card_pos_iff.mpr ⟨⟨p, hp⟩⟩, Fintype.card_subtype_le _,
    fun l => (e.symm l).1, fun l => (e.symm l).2, ?_⟩
  calc
    x = ∑ p, z p := hsum
    _ = ∑ p ∈ Finset.univ.filter (fun p => z p ≠ 0), z p := (Finset.sum_filter_ne_zero _).symm
    _ = ∑ p : S, z p.1 := Finset.sum_subtype _ (by simp) _
    _ = _ := Fintype.sum_equiv e _ _ fun p => by simp

/-- Discarding zero images gives between one and `K * J^n` actual nonzero
summands, still with a separate restriction witness for each surviving word. -/
theorem nonzero_ordinary_sum_of_comparison {J K n : ℕ} {A : Fin J → I → Type*}
    [∀ j i, Fintype (A j i)] {B : I → Type*} (Y : (j : Fin J) → (∀ i, A j i) → F)
    (X : (∀ i, B i) → F) (hX : X ≠ 0)
    (h : IsRestriction X (directSum (fun _ : Fin K => power (directSum Y) n))) :
    ∃ L : ℕ, 0 < L ∧ L ≤ K * J ^ n ∧ ∃ U : Fin L → (∀ i, B i) → F,
      X = ∑ l, U l ∧ ∀ l, U l ≠ 0 ∧ ∃ w : Fin n → Fin J, IsRestriction (U l) (wordProduct Y w) := by
  obtain ⟨Z, hsum, himage⟩ := restriction_directSum_power Y X K n h
  obtain ⟨L, hL, hcount, idx, hnz, heq⟩ := nonzero_terms_of_sum hX Z hsum
  exact ⟨L, hL, hcount.trans_eq (by simp), Z ∘ idx, heq, fun l => ⟨hnz l, (idx l).2, himage _⟩⟩

end
end ComparisonExpansion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TriangleAPFormat
section
/-! # The three wires and the progression support

The three edges carry the labels `i`, `j`, and `k`. At each site the two
incident labels form a local basis index. On arithmetic-progression support
those indices determine the entire term.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- A pure basis term of the wire triangle, ordered cyclically at the three sites. -/
def triangleWireTerm (q : ℕ) (s : Fin q × Fin q × Fin q) : Fin 3 → Fin q × Fin q :=
  ![(s.1, s.2.1), (s.2.1, s.2.2), (s.2.2, s.1)]

theorem triangleWireTerm_injective (q : ℕ) : Function.Injective (triangleWireTerm q) := by
  intro a b h
  have h₀ : (a.1, a.2.1) = (b.1, b.2.1) := congrFun h 0
  have h₁ : a.2 = b.2 := congrFun h 1
  exact Prod.ext (congrArg (Prod.fst : Fin q × Fin q → Fin q) h₀) h₁

/-- The tensor retaining exactly the triples whose integer labels satisfy `i + k = 2j`. -/
noncomputable def triangleAPTensor (K : Type*) [Field K] (q : ℕ)
    (x : Fin 3 → Fin q × Fin q) : K :=
  ∑ s : Fin q × Fin q × Fin q, if x = triangleWireTerm q s ∧
    (s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val = 0 then 1 else 0

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ProfileNetworkProduct
section
/-! # Parallel products of wire networks

Concatenating the wire lists lets each local table evaluate all factors on their
respective blocks. The shared strings of different factors vary independently.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

namespace Crossing

variable {I : Type*} [Fintype I] {F : Type*} [CommSemiring F]

/-- A parallel product of networks, pulled back along a block map at each site,
is a single network whose wire cost is the sum of the costs of the factors. -/
theorem exists_parallelNetwork {B C : I → Type*} {t : ℕ} (c : Fin t → ℕ)
    (W : (r : Fin t) → Fin (c r) → Wire I)
    (T : (r : Fin t) → LocalTables (B := B) (W r) F)
    (block : ∀ i, C i → Fin t → B i) :
    ∃ (n : ℕ) (V : Fin n → Wire I) (U : LocalTables (B := C) V F),
      (∀ x, network V U x = ∏ r, network (W r) (T r) (fun i => block i (x i) r)) ∧
      ∀ length : I → I → ℝ, (∑ k, wireCost length (V k)) =
        ∑ r, ∑ k, wireCost length (W r k) := by
  classical
  let J := (r : Fin t) × Fin (c r)
  let e := (Fintype.equivFin J).symm
  let w : J → Wire I := fun p => W p.1 p.2
  let U : LocalTables (B := C) (w ∘ e) F := fun i x a =>
    ∏ r, T r i (block i x r)
      (fun k => Equiv.piCongrLeft (fun p => (w p).Leg i) e a ⟨r, k⟩)
  refine ⟨_, w ∘ e, U, ?_, ?_⟩
  · intro x
    let S := fun (p : J) => Fin (w p).width → Bool
    let assignments := (Equiv.piCongrLeft S e).trans (Equiv.piCurry fun r k => S ⟨r, k⟩)
    unfold network
    rw [Fintype.prod_sum]
    symm
    apply Fintype.sum_equiv assignments.symm
    intro s
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _
    dsimp [U]
    apply Finset.prod_congr rfl
    intro r _
    congr 1
    funext k
    change (w ⟨r, k⟩).basisTerm (s r k) i =
      (Equiv.piCongrLeft (fun p => (w p).Leg i) e
        (fun a => (w (e a)).basisTerm (s (e a).1 (e a).2) i)) ⟨r, k⟩
    let legs := fun (p : J) => (w p).basisTerm (s p.1 p.2) i
    exact (congrFun ((Equiv.piCongrLeft (fun p => (w p).Leg i) e).apply_symm_apply legs)
      ⟨r, k⟩).symm
  · intro length
    exact (e.sum_comp (fun p => wireCost length (w p))).trans (Fintype.sum_sigma _)

end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ProfileSelectorCost
section
/-!
# Rounding the binary selector width in a network shortening

A strict saving with fractional selector cost persists after taking a sufficiently large
tensor power and rounding up to an integral number of bits.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Fixed-length binary tags for the summands in a power of a sum of networks. -/
noncomputable def profileSelectorTag {A t b : ℕ} (h : A ^ t ≤ 2 ^ b) :
    Fin (A ^ t) ↪ (Fin b → Bool) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using h))

/-- A single block has an integral selector width and a positive relative saving. -/
theorem exists_profile_selector_block {A D m : ℕ} (hA : 0 < A) (hD : 0 < D) (hm : 0 < m)
    {w : ℝ} (hsave : w + 2 * D * Real.logb 2 A < 2 * D * m) :
    ∃ (t b : ℕ) (ν : ℝ), 0 < t ∧ A ^ t ≤ 2 ^ b ∧ 0 < ν ∧ ν < 1 ∧
      t * w + 2 * D * b ≤ (1 - ν) * 2 * D * (t * m : ℕ) := by
  let gap := 2 * (D : ℝ) * m - (w + 2 * D * Real.logb 2 A)
  have hgap : 0 < gap := sub_pos.mpr hsave
  obtain ⟨t, ht⟩ := exists_nat_gt (2 * D / gap)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have htr : (0 : ℝ) < t := (div_pos (by positivity) hgap).trans ht
  have hround := (div_lt_iff₀ hgap).mp ht
  let b := ⌈(t : ℝ) * Real.logb 2 A⌉₊
  have hlog : 0 ≤ Real.logb 2 A := Real.logb_nonneg (by norm_num) (by exact_mod_cast hA)
  have hb : (b : ℝ) < t * Real.logb 2 A + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg htr.le hlog)
  have hcard : A ^ t ≤ 2 ^ b := by
    have h : Real.logb 2 ((A : ℝ) ^ t) ≤ b := by
      rw [Real.logb_pow]
      exact Nat.le_ceil _
    have h' := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
      (pow_pos (by exact_mod_cast hA) t)).mp h
    rw [Real.rpow_natCast] at h'
    exact_mod_cast h'
  let cost := t * w + 2 * D * b
  let direct := 2 * (D : ℝ) * (t * m : ℕ)
  have htpos : 0 < t := by exact_mod_cast htr
  have hdirect : 0 < direct := by
    dsimp [direct]
    positivity
  have hcost : cost < direct := by
    dsimp [cost, direct, gap] at *
    push_cast
    linarith only [hround, mul_lt_mul_of_pos_left hb (show 0 < 2 * (D : ℝ) by positivity)]
  obtain ⟨r, hrlo, hrhi⟩ := exists_between
    (max_lt ((div_lt_one hdirect).mpr hcost) zero_lt_one)
  have hratio := (div_lt_iff₀ hdirect).mp ((le_max_left _ _).trans_lt hrlo)
  refine ⟨t, b, 1 - r, htpos, hcard, sub_pos.mpr hrhi, ?_, ?_⟩
  · linarith only [(le_max_right _ _).trans_lt hrlo]
  · change cost ≤ (1 - (1 - r)) * 2 * D * (t * m : ℕ)
    simpa [direct, mul_assoc] using hratio.le

/-- Each further power retains the relative saving of the rounded block. -/
theorem profile_selector_cost_repeated {D t m b : ℕ} {w ν : ℝ}
    (h : t * w + 2 * D * b ≤ (1 - ν) * 2 * D * (t * m : ℕ)) (j : ℕ) :
    j * (t * w) + 2 * D * (j * b : ℕ) ≤ (1 - ν) * 2 * D * (j * (t * m) : ℕ) := by
  have hj := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) j)
  push_cast at hj ⊢
  linarith only [hj]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.KroneckerRank
section
/-! # Rank of a Kronecker product

In tensor product bases the image of a Kronecker product is the tensor
product of the images. Over a field, the natural inclusion of this tensor
product into the ambient space is injective.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Kronecker

/-- Matrix rank is multiplicative for Kronecker products over every field. -/
theorem rank_kronecker {K m n p q : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun K m
  let bn := Pi.basisFun K n
  let bp := Pi.basisFun K p
  let bq := Pi.basisFun K q
  rw [(A ⊗ₖ B).rank_eq_finrank_range_toLin (bm.tensorProduct bp) (bn.tensorProduct bq),
    Matrix.toLin_kronecker, A.rank_eq_finrank_range_toLin bm bn,
    B.rank_eq_finrank_range_toLin bp bq, TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Cube
section
/-! # Exterior splitting of a many-index endpoint price table

Each mark has two endpoints. The gap of a coordinate is the price at its
first endpoint minus that at its second, holding the other marks fixed.
Splitting clips that gap at the midpoint of its range and preserves the
bounds on all other gaps.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

abbrev CubeTable (r : ℕ) := (Fin r → Bool) → ℝ

namespace CubeTable

open Finset Function Set
noncomputable section
variable {r : ℕ}

def gap (N : CubeTable r) (i : Fin r) (x : Fin r → Bool) : ℝ :=
  N (update x i false) - N (update x i true)

def lower (N : CubeTable r) (i : Fin r) : ℝ :=
  univ.inf' univ_nonempty (gap N i)

def upper (N : CubeTable r) (i : Fin r) : ℝ :=
  univ.sup' univ_nonempty (gap N i)

def width (N : CubeTable r) (i : Fin r) : ℝ := upper N i - lower N i

def midpoint (N : CubeTable r) (i : Fin r) : ℝ := (upper N i + lower N i) / 2

theorem gap_mem (N : CubeTable r) (i : Fin r) (x : Fin r → Bool) :
    gap N i x ∈ Icc (lower N i) (upper N i) :=
  ⟨univ.inf'_le _ (mem_univ x), univ.le_sup' _ (mem_univ x)⟩

theorem lower_le_upper (N : CubeTable r) (i : Fin r) : lower N i ≤ upper N i :=
  let h := gap_mem N i (fun _ ↦ false)
  h.1.trans h.2

theorem lower_ge_of_forall (N : CubeTable r) (i : Fin r) {l : ℝ}
    (h : ∀ x, l ≤ gap N i x) : l ≤ lower N i :=
  Finset.le_inf' _ _ (fun x _ ↦ h x)

theorem upper_le_of_forall (N : CubeTable r) (i : Fin r) {u : ℝ}
    (h : ∀ x, gap N i x ≤ u) : upper N i ≤ u :=
  Finset.sup'_le _ _ (fun x _ ↦ h x)

theorem midpoint_mem (N : CubeTable r) (i : Fin r) : midpoint N i ∈ Icc (lower N i) (upper N i) := by
  unfold midpoint
  constructor <;> linarith [lower_le_upper N i]

theorem abs_gap_sub_gap_le_width (N : CubeTable r) (i : Fin r) (x y : Fin r → Bool) :
    |gap N i x - gap N i y| ≤ width N i := by
  have hx := gap_mem N i x
  have hy := gap_mem N i y
  rw [width, abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- The false child clips the first slice downward, and the true child clips
the second slice downward. -/
def child (N : CubeTable r) (i : Fin r) (b : Bool) : CubeTable r := fun x ↦
  if x i = b then min (N x) (N (update x i (!b)) + (if b then -midpoint N i else midpoint N i))
  else N x

abbrev plus (N : CubeTable r) (i : Fin r) := child N i false
abbrev minus (N : CubeTable r) (i : Fin r) := child N i true

theorem child_le (N : CubeTable r) (i : Fin r) (b : Bool) : child N i b ≤ N := by
  intro x
  unfold child
  split_ifs <;> first | exact min_le_left _ _ | rfl

theorem gap_plus (N : CubeTable r) (i : Fin r) (x : Fin r → Bool) :
    gap (plus N i) i x = min (gap N i x) (midpoint N i) := by
  simp [gap, plus, child, ← min_sub_sub_right]

theorem gap_minus (N : CubeTable r) (i : Fin r) (x : Fin r → Bool) :
    gap (minus N i) i x = max (gap N i x) (midpoint N i) := by
  simp [gap, minus, child, ← max_sub_sub_left]

private theorem gap_child_other_mem (N : CubeTable r) (i j : Fin r) (b : Bool)
    (hji : j ≠ i) (x : Fin r → Bool) :
    gap (child N i b) j x ∈ Icc (lower N j) (upper N j) := by
  have h := gap_mem N j x
  have h' := gap_mem N j (update x i (!b))
  simp only [gap, Set.mem_Icc] at h h'
  simp only [gap, child, update_of_ne hji.symm, update_comm hji]
  split_ifs <;> grind

theorem gap_child_mem (N : CubeTable r) (i j : Fin r) (b : Bool) (x : Fin r → Bool) :
    gap (child N i b) j x ∈ Icc (lower N j) (upper N j) := by
  by_cases hji : j = i
  · subst j
    have h := gap_mem N i x
    have hc := midpoint_mem N i
    cases b
    · rw [show child N i false = plus N i from rfl, gap_plus]
      exact ⟨le_min h.1 hc.1, (min_le_left _ _).trans h.2⟩
    · rw [show child N i true = minus N i from rfl, gap_minus]
      exact ⟨h.1.trans (le_max_left _ _), max_le h.2 hc.2⟩
  · exact gap_child_other_mem N i j b hji x

theorem lower_le_child (N : CubeTable r) (i j : Fin r) (b : Bool) :
    lower N j ≤ lower (child N i b) j :=
  lower_ge_of_forall _ _ (fun x ↦ (gap_child_mem N i j b x).1)

theorem upper_child_le (N : CubeTable r) (i j : Fin r) (b : Bool) :
    upper (child N i b) j ≤ upper N j :=
  upper_le_of_forall _ _ (fun x ↦ (gap_child_mem N i j b x).2)

theorem width_child_le (N : CubeTable r) (i j : Fin r) (b : Bool) :
    width (child N i b) j ≤ width N j :=
  sub_le_sub (upper_child_le N i j b) (lower_le_child N i j b)

/-- Halving the gap interval at the chosen mark. -/
theorem width_child (N : CubeTable r) (i : Fin r) (b : Bool) :
    width (child N i b) i ≤ width N i / 2 := by
  cases b
  · have h := upper_le_of_forall (plus N i) i (u := midpoint N i)
      (fun x ↦ by rw [gap_plus]; exact min_le_right _ _)
    dsimp [plus] at h
    unfold width
    linarith [lower_le_child N i i false, show 2 * midpoint N i = upper N i + lower N i by unfold midpoint; ring]
  · have h := lower_ge_of_forall (minus N i) i (l := midpoint N i)
      (fun x ↦ by rw [gap_minus]; exact le_max_right _ _)
    dsimp [minus] at h
    unfold width
    linarith [upper_child_le N i i true, show 2 * midpoint N i = upper N i + lower N i by unfold midpoint; ring]

end
end CubeTable

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CubeTable.CubeCost
section
/-! # Endpoint coupling costs after reducing all coordinate gap widths

A small width makes each one-coordinate change almost independent of the
other coordinates. Telescoping from the all-false corner approximates the
table by a sum of one-coordinate functions, whose mean depends only on the
one-coordinate marginals.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace CubeTable

open Finset Function
noncomputable section

variable {r : ℕ}

/-- An endpoint probability law with prescribed probabilities at the second endpoint. -/
structure IsCoupling (w : CubeTable r) (t : Fin r → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1
  marginal : ∀ i, (∑ x, if x i then w x else 0) = t i

def cost (w N : CubeTable r) : ℝ := ∑ x, w x * N x

def independent (t : Fin r → ℝ) : CubeTable r :=
  fun x ↦ ∏ i, if x i then t i else 1 - t i

theorem independent_isCoupling {t : Fin r → ℝ} (ht : ∀ i, t i ∈ Set.Icc 0 1) :
    IsCoupling (independent t) t := by
  let p (i : Fin r) (b : Bool) := if b then t i else 1 - t i
  have htotal (i : Fin r) : ∑ b : Bool, p i b = 1 := by simp [p]
  constructor
  · intro x
    exact Finset.prod_nonneg (fun i _ ↦ by
      change 0 ≤ if x i then t i else 1 - t i
      split <;> first | exact (ht i).1 | exact sub_nonneg.mpr (ht i).2)
  · change (∑ x : Fin r → Bool, ∏ i, p i (x i)) = 1
    rw [← Fintype.prod_sum]
    simp only [htotal, Finset.prod_const_one]
  · intro i
    let q (j : Fin r) (b : Bool) := if j = i ∧ b = false then 0 else p j b
    have hq (x : Fin r → Bool) : (if x i then independent t x else 0) = ∏ j, q j (x j) := by
      cases hi : x i with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [q, hi])).symm
      | true =>
        simp only [↓reduceIte]
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : j = i
        · subst j
          simp [q, p, hi]
        · simp [q, p, hj]
    simp only [hq, ← Fintype.prod_sum]
    have hj (j : Fin r) : (∑ b : Bool, q j b) = if j = i then t j else 1 := by
      by_cases h : j = i <;> simp [q, p, h]
    simp only [hj, Fintype.prod_ite_eq']

theorem cost_mono {w : CubeTable r} {t : Fin r → ℝ} (hw : IsCoupling w t)
    {N M : CubeTable r} (h : N ≤ M) : cost w N ≤ cost w M :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (hw.nonneg x)

/-- Additive approximation, normalized to agree with the price at the all-false corner. -/
def additiveApprox (N : CubeTable r) : CubeTable r := fun x ↦
  N (fun _ ↦ false) + ∑ i, if x i then -gap N i (fun _ ↦ false) else 0

theorem abs_sub_additiveApprox (N : CubeTable r) {ε : ℝ} (hε : 0 ≤ ε)
    (hwid : ∀ i, width N i ≤ ε) (x : Fin r → Bool) : |N x - additiveApprox N x| ≤ r * ε := by
  let o : Fin r → Bool := fun _ ↦ false
  let d (i : Fin r) := if x i then -gap N i o else 0
  have h (s : Finset (Fin r)) :
      |N (s.piecewise x o) - (N o + ∑ i ∈ s, d i)| ≤ s.card * ε := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let y := s.piecewise x o
      have hy : update y i false = y := update_eq_self_iff.mpr (by simp [y, hi, o])
      have hstep : |N (update y i (x i)) - N y - d i| ≤ ε := by
        cases hx : x i with
        | false => simpa [d, hx, hy] using hε
        | true =>
          have hb := (abs_gap_sub_gap_le_width N i o y).trans (hwid i)
          simp only [gap, hy] at hb
          simp only [d, hx, ↓reduceIte, sub_neg_eq_add, gap]
          convert hb using 2
          ring
      rw [piecewise_insert, sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      calc
        _ = |(N (update y i (x i)) - N y - d i) + (N y - (N o + ∑ j ∈ s, d j))| := by
          congr 1
          change N (update y i (x i)) - _ = _
          ring
        _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hstep ih).trans_eq (by ring))
  simpa [additiveApprox, o, d] using h univ

private theorem cost_additiveApprox {w : CubeTable r} {t : Fin r → ℝ}
    (hw : IsCoupling w t) (N : CubeTable r) :
    cost w (additiveApprox N) = N (fun _ ↦ false) + ∑ i, t i * (-gap N i (fun _ ↦ false)) := by
  simp only [cost, additiveApprox, mul_add, mul_sum, sum_add_distrib, ← sum_mul, hw.total, one_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hw.marginal i, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x i <;> simp [hx]

private theorem abs_cost_sub_of_uniform {w N M : CubeTable r} {t : Fin r → ℝ}
    (hw : IsCoupling w t) {d : ℝ} (h : ∀ x, |N x - M x| ≤ d) :
    |cost w N - cost w M| ≤ d := by
  simp only [cost, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, w x * d := Finset.sum_le_sum fun x _ ↦ by
      rw [abs_mul, abs_of_nonneg (hw.nonneg x)]
      exact mul_le_mul_of_nonneg_left (h x) (hw.nonneg x)
    _ = d := by rw [← sum_mul, hw.total, one_mul]

/-- Couplings with the same marginals differ in expected cost by at most
twice the additive approximation error. -/
theorem cost_le_cost_of_width {w π : CubeTable r} {t : Fin r → ℝ}
    (hw : IsCoupling w t) (hπ : IsCoupling π t) (N : CubeTable r)
    {ε : ℝ} (hε : 0 ≤ ε) (hwid : ∀ i, width N i ≤ ε) :
    cost w N ≤ cost π N + 2 * (r : ℝ) * ε := by
  have hA := abs_sub_additiveApprox N hε hwid
  have hwA := (abs_le.mp (abs_cost_sub_of_uniform hw hA)).2
  have hπA := (abs_le.mp (abs_cost_sub_of_uniform hπ hA)).1
  rw [cost_additiveApprox hw] at hwA
  rw [cost_additiveApprox hπ] at hπA
  linarith

end
end CubeTable

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FacetCube
section
/-! # Coordinate cubes and their upper facets

At a relative interior point of a facet, each tangent line stays in that facet
for all sufficiently small positive and negative parameters.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology InnerProductSpace

section

variable {ι : Type*} [Fintype ι]

/-- The cube `[-a,a]^ι` in Euclidean coordinates. -/
def coordinateCube (ι : Type*) (a : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ j, x j ∈ Icc (-a) a}

/-- The upper facet of the unit cube perpendicular to the indicated axis. -/
def upperUnitCubeFacet (i : ι) : Set (EuclideanSpace ℝ ι) :=
  {x | x ∈ coordinateCube ι 1 ∧ x i = 1}

/-- The common unit cube sits in the interior of the doubled cube. -/
theorem coordinateCube_one_subset_interior_two :
    coordinateCube ι 1 ⊆ interior (coordinateCube ι 2) := by
  intro p hp
  apply mem_interior_iff_mem_nhds.mpr
  change ∀ᶠ x in 𝓝 p, ∀ j, x j ∈ Icc (-2 : ℝ) 2
  apply eventually_all.mpr
  intro j
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt (x := p)
  have hj := hp j
  have hmem : p j ∈ Ioo (-2 : ℝ) 2 :=
    ⟨lt_of_lt_of_le (by norm_num) hj.1, lt_of_le_of_lt hj.2 (by norm_num)⟩
  have hnear : ∀ᶠ x in 𝓝 p, x j ∈ Ioo (-2 : ℝ) 2 := hc (Ioo_mem_nhds hmem.1 hmem.2)
  exact hnear.mono fun _ hx ↦ Ioo_subset_Icc_self hx

variable [DecidableEq ι]

/-- If the charts agree on the unit facet, the distance in either chart
has the Euclidean value along each small tangent segment in that facet. -/
theorem eventually_tangent_line_facet_distance
    {C : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ}
    {p : EuclideanSpace ℝ ι} {r : ℝ} {i : ι}
    (hC : coordinateCube ι 1 ⊆ C) (hn : p i = 1)
    (ht : ∀ j, j ≠ i → p j ∈ Ioo (-1 : ℝ) 1)
    (hf : ∀ x ∈ upperUnitCubeFacet i, f x = ‖x - (p + r • EuclideanSpace.single i 1)‖) :
    ∀ v : EuclideanSpace ℝ ι, ⟪v, EuclideanSpace.single i 1⟫_ℝ = 0 →
      ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
        f (p + t • v) = ‖(p + t • v) - (p + r • EuclideanSpace.single i 1)‖ := by
  intro v hv
  have hvi : v i = 0 := by simpa [EuclideanSpace.inner_single_right] using hv
  have normal (t : ℝ) : (p + t • v) i = 1 := by
    simp [PiLp.add_apply, PiLp.smul_apply, hvi, hn]
  have hcube : ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ coordinateCube ι 1 := by
    apply eventually_all.mpr
    intro j
    by_cases h : j = i
    · subst j
      exact Eventually.of_forall fun t ↦ by simp [normal]
    · have hc : ContinuousAt (fun t : ℝ ↦ p j + t * v j) 0 :=
        continuous_const.continuousAt.add (continuousAt_id.mul continuousAt_const)
      have h0 : p j + 0 * v j ∈ Ioo (-1 : ℝ) 1 := by simpa using ht j h
      have hnear : ∀ᶠ t : ℝ in 𝓝 0, p j + t * v j ∈ Ioo (-1 : ℝ) 1 :=
        hc (Ioo_mem_nhds h0.1 h0.2)
      exact hnear.mono fun _ hx ↦ Ioo_subset_Icc_self hx
  filter_upwards [hcube] with t ht
  exact ⟨hC ht, hf _ ⟨ht, normal t⟩⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A coordinate cube is compact in its Euclidean metric. -/
theorem isCompact_coordinateCube (a : ℝ) : IsCompact (coordinateCube ι a) := by
  have hc : IsCompact {x : ι → ℝ | ∀ j, x j ∈ Icc (-a) a} :=
    isCompact_pi_infinite fun _ ↦ isCompact_Icc
  have h := hc.image (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ))
  convert! h using 1
  ext x
  exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨_, hx, h⟩ ↦ h ▸ hx⟩

omit [Fintype ι] in
/-- Extending any point of the upper facet upwards by at most one stays in the
doubled cube. -/
theorem outward_tip_mem_coordinateCube_two {i : ι} {p : EuclideanSpace ℝ ι}
    (hp : p ∈ upperUnitCubeFacet i) {r : ℝ} (hr : r ∈ Icc 0 1) :
    p + r • EuclideanSpace.single i 1 ∈ coordinateCube ι 2 := by
  intro j
  have hj := hp.1 j
  by_cases heq : j = i
  · subst j
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_true,
      smul_eq_mul, mul_one, hp.2, mem_Icc]
    constructor <;> linarith [hr.1, hr.2]
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_eq_right_iff.mpr (fun h ↦ (heq h).elim),
      smul_zero, add_zero]
    exact Icc_subset_Icc (by norm_num) (by norm_num) hj

/-- Approximate a boundary foot by feet in the relative interior of its facet. -/
theorem exists_seq_in_facet_relative_interior {i : ι} {p : EuclideanSpace ℝ ι}
    (hp : p ∈ upperUnitCubeFacet i) :
    ∃ u : ℕ → EuclideanSpace ℝ ι, Tendsto u atTop (𝓝 p) ∧
      ∀ n, u n ∈ upperUnitCubeFacet i ∧ ∀ j, j ≠ i → u n j ∈ Ioo (-1 : ℝ) 1 := by
  let a (n : ℕ) : ℝ := 1 / (n + 1)
  let e := EuclideanSpace.single i (1 : ℝ)
  let u (n : ℕ) := a n • e + (1 - a n) • p
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨u, ?_, fun n ↦ ?_⟩
  · simpa [u] using (ha.smul (tendsto_const_nhds (x := e))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ha |>.smul (tendsto_const_nhds (x := p)))
  · have ha0 : 0 < a n := by dsimp [a]; positivity
    have ha1 : a n ≤ 1 := by dsimp [a]; rw [div_le_one (by positivity)]; norm_cast; omega
    have normal : u n i = 1 := by
      simp [u, e, PiLp.add_apply, PiLp.smul_apply, hp.2]
    have ht j (hj : j ≠ i) : u n j ∈ Ioo (-1 : ℝ) 1 := by
      have h := hp.1 j
      simp only [u, e, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ (hj h).elim), smul_eq_mul, mem_Ioo]
      constructor
      · linarith [mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr ha1)]
      · linarith [mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr ha1)]
    refine ⟨⟨fun j ↦ ?_, normal⟩, ht⟩
    by_cases hj : j = i
    · simp [hj, normal]
    · exact Ioo_subset_Icc_self (ht j hj)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FacetApproach
section
/-! # Approaching a facet through differentiability points

In the proof of the three-page book theorem the inner cube's facet is inside the
larger cube. Rademacher's theorem can thus be applied on a neighborhood on its
outward side.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set MeasureTheory Module
open scoped Topology InnerProductSpace NNReal

section

/-- A Lipschitz distance function positive at an interior point of the larger
cube has differentiability points tending to that point from the specified side
of a hyperplane. The larger cube can be replaced by any neighborhood of the point. -/
theorem exists_differentiable_seq_above_facet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzOnWith K f C)
    {p e : E} (hp : p ∈ interior C) (hfp : 0 < f p) (he : ‖e‖ = 1) :
    ∃ y : ℕ → E, Tendsto y atTop (𝓝 p) ∧
      ∀ j, y j ∈ interior C ∧ 0 < ⟪y j - p, e⟫_ℝ ∧
        0 < f (y j) ∧ DifferentiableAt ℝ f (y j) := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  let D := {x : E | DifferentiableAt ℝ g x}
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hd : Dense D := Measure.dense_of_ae
    (hg.ae_differentiableAt (μ := (Basis.ofVectorSpace ℝ E).addHaar))
  let H := {x : E | 0 < ⟪x - p, e⟫_ℝ}
  have ho : IsOpen H := isOpen_lt continuous_const
    ((continuous_id.sub continuous_const).inner continuous_const)
  have hc : p ∈ closure H := by
    let ray : ℝ → E := fun t ↦ p + t • e
    have hcont : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
    have h0 : (0 : ℝ) ∈ closure (Ioi 0) := by simp [closure_Ioi]
    have hr : ray '' Ioi 0 ⊆ H := by
      rintro _ ⟨t, ht, rfl⟩
      simpa [ray, H, real_inner_smul_left, real_inner_self_eq_norm_sq, he] using ht
    have := closure_mono hr (image_closure_subset_closure_image hcont (mem_image_of_mem ray h0))
    simpa [ray] using this
  let U := interior C ∩ {x : E | 0 < g x}
  have hu : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const hg.continuous)
  have hpu : p ∈ U := ⟨hp, show 0 < g p from hfg (interior_subset hp) ▸ hfp⟩
  have hcl : p ∈ closure ((U ∩ H) ∩ D) :=
    closure_minimal (hd.open_subset_closure_inter (hu.inter ho)) isClosed_closure
      (hu.inter_closure ⟨hpu, hc⟩)
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  refine ⟨y, hlim, fun j ↦ ?_⟩
  obtain ⟨⟨⟨hj, hpos⟩, hh⟩, hdiff⟩ := hy j
  refine ⟨hj, hh, (hfg (interior_subset hj)) ▸ hpos, hdiff.congr_of_eventuallyEq ?_⟩
  exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hj) hfg

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.NonTripodSlope
section
/-! # A nondegenerate hinge in a non-tripod triangle

On a unit-speed side, the two reverse triangle inequalities give two affine
lower bounds for the distance to the opposite vertex. If both bounds are
strict at an interior point, the secants to the endpoints trap a derivative
strictly between minus one and one. This is the analytic step in the
non-tree-to-plane implication of the row-ordered circuit dichotomy.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology

/-- An interior defect in the tripod distance formula supplies a positive
distance with derivative of absolute value strictly less than one. -/
theorem exists_nonunit_slope {f : ℝ → ℝ} {L t : ℝ}
    (hlip : LipschitzOnWith 1 f (Icc 0 L)) (hcv : ConvexOn ℝ (Icc 0 L) f)
    (ht : t ∈ Ioo 0 L) (htpos : 0 < f t)
    (hleft : f 0 - t < f t) (hright : f L - (L - t) < f t) :
    ∃ y ∈ Ioo 0 L, 0 < f y ∧ DifferentiableAt ℝ f y ∧ |deriv f y| < 1 := by
  have hit : t ∈ interior (Icc 0 L) := by simpa only [interior_Icc] using ht
  obtain ⟨Y, hY, hprop⟩ := exists_differentiable_seq_above_facet hlip hit htpos
    (e := (1 : ℝ)) (by simp)
  have hyin (j : ℕ) : Y j ∈ Ioo 0 L := by simpa only [interior_Icc] using (hprop j).1
  have hcont := hlip.continuousOn.continuousAt (mem_interior_iff_mem_nhds.mp hit)
  have hf := hcont.tendsto.comp hY
  have hl := (tendsto_const_nhds.sub hY).eventually_lt hf hleft
  have hr := (tendsto_const_nhds.sub (tendsto_const_nhds.sub hY)).eventually_lt hf hright
  obtain ⟨j, hjl, hjr⟩ := (hl.and hr).exists
  have hy := hyin j
  have hL := (lt_trans hy.1 hy.2).le
  have hd := (hprop j).2.2.2
  refine ⟨Y j, hy, (hprop j).2.2.1, hd, abs_lt.mpr ⟨?_, ?_⟩⟩
  · apply lt_of_lt_of_le _ (hcv.slope_le_deriv (left_mem_Icc.mpr hL) (show Y j ∈ Icc 0 L from ⟨hy.1.le, hy.2.le⟩)
      hy.1 hd)
    rw [slope_def_field, sub_zero, lt_div_iff₀ hy.1]
    change f 0 - Y j < f (Y j) at hjl
    linarith
  · apply lt_of_le_of_lt (hcv.deriv_le_slope (show Y j ∈ Icc 0 L from ⟨hy.1.le, hy.2.le⟩) (right_mem_Icc.mpr hL)
      hy.2 hd) _
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hy.2)]
    change f L - (L - Y j) < f (Y j) at hjr
    linarith

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Exterior.Signs
section
/-! # Signs of exterior creation and contraction on subset coordinates -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Exterior

variable (K : Type*) [CommRing K] {Q : ℕ}

/-- Sign for inserting or removing an index in the ordered exterior monomial. -/
def sign (i : Fin Q) (S : Finset (Fin Q)) : K :=
  (-1) ^ (S.filter (· < i)).card

@[simp] theorem sign_sq (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i S * sign K i S = 1 := by
  simp [sign, ← mul_pow]

@[simp] theorem sign_erase_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (S.erase i) = sign K i S := by
  simp [sign, Finset.filter_erase]

@[simp] theorem sign_insert_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (insert i S) = sign K i S := by
  simp [sign, Finset.filter_insert]

theorem sign_insert (i j : Fin Q) (S : Finset (Fin Q)) (hi : i ∉ S) :
    sign K j (insert i S) = if i < j then -sign K j S else sign K j S := by
  by_cases h : i < j <;> simp [sign, Finset.filter_insert, h, hi, pow_succ]

/-- The two orders of creation at one index and contraction at another
give opposite coefficients, including in characteristic two. -/
theorem sign_cancel {i j : Fin Q} {S : Finset (Fin Q)} (hij : i ≠ j)
    (hi : i ∉ S) (hj : j ∈ S) :
    sign K i S * sign K j (insert i S) + sign K j S * sign K i (S.erase j) = 0 := by
  have he := sign_insert K j i (S.erase j) (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at he
  rw [sign_insert K i j S hi]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring

end Exterior

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Exterior.Exterior
section
/-!
# Creation and contraction in the ordered subset basis

The two orders of creation and contraction give the identity in the
wire-transport appendix, over any commutative ring.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Exterior

open scoped BigOperators

/-- Ordered exterior basis of degree `b` on `Q` generators. -/
abbrev Level (Q b : ℕ) := {S : Finset (Fin Q) // S.card = b}

theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  simp [Level, Fintype.card_finset_len]

variable (K : Type*) [CommRing K] {Q b : ℕ}

/-- Matrix of left exterior multiplication by the `i`th coordinate vector. -/
def create (i : Fin Q) : Matrix (Level Q (b + 1)) (Level Q b) K :=
  fun U S => if i ∉ S.val ∧ U.val = insert i S.val then sign K i S.val else 0

/-- Matrix of contraction with the `j`th dual coordinate vector. -/
def contract (j : Fin Q) : Matrix (Level Q b) (Level Q (b + 1)) K :=
  fun R S => if j ∈ S.val ∧ R.val = S.val.erase j then sign K j S.val else 0

private theorem contract_create_entry (i j : Fin Q) (R S : Level Q b) :
    (contract (b := b) K j * create (b := b) K i) R S =
      if i ∉ S.val ∧ j ∈ insert i S.val ∧ R.val = (insert i S.val).erase j then
        sign K i S.val * sign K j (insert i S.val) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ S.val
  · simp [create, hi]
  let U : Level Q (b + 1) := ⟨insert i S.val, by simp [hi, S.property]⟩
  rw [Finset.sum_eq_single U]
  · dsimp [U, create, contract]
    split_ifs <;> simp_all [mul_comm]
  · intro V _ hV
    have hne : V.val ≠ insert i S.val := fun h => hV (Subtype.ext h)
    simp [create, hne]
  · simp

private theorem create_contract_entry (i j : Fin Q) (R S : Level Q (b + 1)) :
    (create (b := b) K i * contract (b := b) K j) R S =
      if j ∈ S.val ∧ i ∉ S.val.erase j ∧ R.val = insert i (S.val.erase j) then
        sign K j S.val * sign K i (S.val.erase j) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ S.val
  · let U : Level Q b := ⟨S.val.erase j, by rw [Finset.card_erase_of_mem hj, S.property]; rfl⟩
    rw [Finset.sum_eq_single U]
    · dsimp [U, create, contract]
      split_ifs <;> simp_all [mul_comm]
    · intro V _ hV
      have hne : V.val ≠ S.val.erase j := fun h => hV (Subtype.ext h)
      simp [contract, hne]
    · simp
  · simp [contract, hj]

/-- The creation/contraction anticommutator on degree `b + 1`. Its two
summands factor through degrees `b + 2` and `b` respectively. -/
theorem anticommutator (i j : Fin Q) :
    contract (b := b+1) K j * create (b := b+1) K i +
      create (b := b) K i * contract (b := b) K j =
      (if i = j then 1 else 0 : Matrix (Level Q (b + 1)) (Level Q (b + 1)) K) := by
  ext R S
  rw [Matrix.add_apply, contract_create_entry, create_contract_entry]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S.val
    · simp [hi, Finset.insert_erase hi, Matrix.one_apply,
        Subtype.ext_iff]
    · simp [hi, Finset.erase_insert hi, Matrix.one_apply,
        Subtype.ext_iff]
  · have hji := Ne.symm hij
    by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val
    all_goals simp [hij, hji, hi, hj, Finset.erase_insert_of_ne hij]
    by_cases he : R.val = insert i (S.val.erase j)
    · simpa [he] using sign_cancel K hij hi hj
    · simp [he]

/-- Splitting a marked coefficient vector into the two exterior orders
introduces a diagonal pair of basis labels. -/
theorem split_coeff (v : Fin Q → K) (i : Fin Q) (R S : Level Q (b + 1)) :
    (∑ j, (contract (b := b + 1) K j * create (b := b + 1) K i) R S * v j) +
      (∑ j, (create (b := b) K i * contract (b := b) K j) R S * v j) =
        (if R = S then 1 else 0) * v i := by
  rw [← Finset.sum_add_distrib]
  simp_rw [← add_mul, ← Matrix.add_apply]
  simp_rw [anticommutator]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply]
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

end Exterior

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.DepthLimit
section
/-! # The two limits in the exterior split tree

At depth `a`, the tree has `2 ^ a` leaves. The resulting factor costs
`a * log 2 / log q` in the exponent and vanishes as the wire dimension
`q` grows. The remaining width error vanishes as the split depth grows.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Real
open scoped Topology

/-- Finite logarithmic bound for a wire whose normalized leaves have common
exponent bound `b` at depth `a`. -/
theorem relocation_depth_log_bound {q d b : ℝ} (hq : 1 < q) (a : ℕ)
    (h : q ^ d ≤ (2 : ℝ) ^ a * q ^ b) :
    d ≤ b + a * log 2 / log q := by
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hq₀ _) h
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hq₀ _).ne',
    Real.log_pow, Real.log_rpow hq₀, Real.log_rpow hq₀] at hl
  have : d - b ≤ a * log 2 / log q :=
    (le_div_iff₀ (Real.log_pos hq)).2 (by linarith only [hl])
  linarith only [this]

/-- For each fixed split depth the leaf-count factor disappears as the
integer wire dimension grows. The error may depend on the depth. -/
theorem relocation_fixed_depth_bound {d b : ℝ} (a : ℕ) {err : ℕ → ℝ}
    (herr : Tendsto err atTop (𝓝 0))
    (h : ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ d ≤ (2 : ℝ) ^ a * (q : ℝ) ^ (b + err q)) :
    d ≤ b := by
  have hlog : Tendsto (fun q : ℕ ↦ log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hcount : Tendsto (fun q : ℕ ↦ a * log 2 / log (q : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hlim : Tendsto (fun q : ℕ ↦ b + err q + a * log 2 / log (q : ℝ)) atTop (𝓝 b) := by
    simpa using (herr.const_add b).add hcount
  apply ge_of_tendsto hlim
  filter_upwards [h, eventually_gt_atTop 1] with q hq hq₁
  exact relocation_depth_log_bound (by exact_mod_cast hq₁) a hq

/-- For a fixed finite set of leaves, their individual exponent errors can
be replaced by one vanishing error. The sum of the normalized values then
has a prefactor equal to the number of leaves. -/
theorem relocation_leaf_sum_bound {ι : Type*} [Fintype ι] (v : ι → ℕ → ℝ) {b : ℝ}
    (h : ∀ i, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ q : ℕ in atTop, v i q ≤ (q : ℝ) ^ (b + e q)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ q : ℕ in atTop, ∑ i, v i q ≤ Fintype.card ι * (q : ℝ) ^ (b + e q) := by
  classical
  choose err herr hleaf using h
  refine ⟨fun q ↦ ∑ i, |err i q|, ?_, ?_⟩
  · simpa using tendsto_finsetSum Finset.univ (fun i _ ↦ (herr i).abs)
  filter_upwards [eventually_all.mpr hleaf, eventually_ge_atTop 1] with q hq hq₁
  calc
    _ ≤ ∑ _i : ι, (q : ℝ) ^ (b + ∑ j, |err j q|) := by
      apply Finset.sum_le_sum
      intro i _
      have hei : err i q ≤ ∑ j, |err j q| := (le_abs_self _).trans
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (err j q)) (Finset.mem_univ i))
      exact (hq i).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq₁)
        (add_le_add_right hei b))
    _ = _ := by simp

/-- Letting the depth grow removes the width loss from repeated halving. -/
theorem relocation_width_limit {d B w : ℝ}
    (h : ∀ a : ℕ, d ≤ B + w / (2 : ℝ) ^ a) : d ≤ B := by
  have hw : Tendsto (fun a : ℕ ↦ w / (2 : ℝ) ^ a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  exact ge_of_tendsto' (by simpa using hw.const_add B) h

/-- A path with error at most `ε` per split loses at most `a * ε`.
This bound at every positive tolerance and depth gives the exact inequality. -/
theorem relocation_depth_slack_limit {d B w : ℝ}
    (h : ∀ (a : ℕ) (ε : ℝ), 0 < ε → d ≤ B + w / (2 : ℝ) ^ a + a * ε) : d ≤ B := by
  apply relocation_width_limit (w := w)
  intro a
  have he : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply ge_of_tendsto' (by simpa using (he.const_mul (a : ℝ)).const_add (B + w / (2 : ℝ) ^ a))
  intro n
  exact h a _ (by positivity)

/-- The root exponent is bounded by the coupling cost if the finite split
bounds hold at every depth, with a vanishing dimension error for each depth. -/
theorem relocation_iterated_depth_bound {d B w : ℝ}
    (h : ∀ a : ℕ, ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ d ≤
        (2 : ℝ) ^ a * (q : ℝ) ^ (B + w / (2 : ℝ) ^ a + err q)) :
    d ≤ B := by
  apply relocation_width_limit (w := w)
  intro a
  obtain ⟨err, herr, hq⟩ := h a
  exact relocation_fixed_depth_bound a herr hq

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0044
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.CrossingTensor
section
/-!
# The crossing tensor on the signed coordinate axes

A coordinate at either end of a diameter is an `m`-bit string. The tensor
`C_{D,m}` tests equality on each of the `D` diameters independently. Its
single coordinate at the center represents the trivial leg.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

open scoped BigOperators

abbrev BitString (m : ℕ) := Fin m → Bool

abbrev AxisStrings (D m : ℕ) := Fin D → BitString m

/-- The entry of one equality wire on its endpoint labels. -/
def equalityEntry (k : Type*) [Zero k] [One k] {m : ℕ} (x y : BitString m) : k :=
  if x = y then 1 else 0

/-- The manuscript's tensor `C_{D,m}` in terminal coordinates. -/
def crossingEntry (k : Type*) [CommSemiring k] {D m : ℕ} (_center : Unit)
    (minus plus : AxisStrings D m) : k :=
  ∏ i, equalityEntry k (minus i) (plus i)

theorem crossingEntry_eq_indicator (k : Type*) [CommSemiring k] {D m : ℕ}
    (c : Unit) (minus plus : AxisStrings D m) :
    crossingEntry k c minus plus = if minus = plus then 1 else 0 := by
  simp only [crossingEntry, equalityEntry, Fintype.prod_boole]
  by_cases h : minus = plus
  · simp [h]
  · simp [h, show ¬ ∀ i, minus i = plus i from fun H ↦ h (funext H)]

/-- Each internal wire label is summed once. Both endpoint tables on that
diameter identify this common label with the respective terminal string. -/
def directContraction (k : Type*) [CommSemiring k] {D m : ℕ} (_center : Unit)
    (minus plus : AxisStrings D m) : k :=
  ∑ wire : AxisStrings D m,
    ∏ i, equalityEntry k (minus i) (wire i) * equalityEntry k (wire i) (plus i)

theorem directContraction_eq_crossingEntry (k : Type*) [CommSemiring k] {D m : ℕ}
    (c : Unit) (minus plus : AxisStrings D m) :
    directContraction k c minus plus = crossingEntry k c minus plus := by
  unfold directContraction
  simp_rw [Finset.prod_mul_distrib]
  change (∑ wire, crossingEntry k c minus wire * crossingEntry k c wire plus) = _
  simp_rw [crossingEntry_eq_indicator, ite_mul, one_mul, zero_mul]
  simp

/-- Split each width-`mj` terminal into the strings carried by the `j`
copies of a width-`m` crossing, with a fixed order on the bit coordinates. -/
def stringBlock {D m j : ℕ} (x : AxisStrings D (m * j)) (a : Fin j) : AxisStrings D m :=
  fun i t ↦ x i (finProdFinEquiv (t, a))

/-- Under the bit-coordinate identification, `C_{D,mj} = C_{D,m}^{⊗j}`. -/
theorem crossingEntry_tensorPower (k : Type*) [CommSemiring k] {D m j : ℕ} (c : Unit)
    (minus plus : AxisStrings D (m * j)) :
    crossingEntry k c minus plus =
      ∏ a : Fin j, crossingEntry k c (stringBlock minus a) (stringBlock plus a) := by
  have h : (∀ a : Fin j, stringBlock minus a = stringBlock plus a) ↔ minus = plus := by
    constructor
    · intro hb
      funext i u
      obtain ⟨⟨t, a⟩, rfl⟩ := finProdFinEquiv.surjective u
      exact congrFun (congrFun (hb a) i) t
    · rintro rfl a
      rfl
  simp_rw [crossingEntry_eq_indicator]
  rw [Fintype.prod_boole]
  by_cases he : minus = plus
  · simp [he]
  · simp [he, h]

/-- The widths times the Euclidean lengths of the `D` direct wires, summed
with the actual marked points as their endpoints. -/
noncomputable def directWireCost (D m : ℕ) : ℝ :=
  ∑ i : Fin D, (m : ℝ) * dist (EuclideanSpace.single i (-1 : ℝ)) (EuclideanSpace.single i 1)

theorem directWireCost_eq (D m : ℕ) : directWireCost D m = 2 * D * m := by
  simp [directWireCost, Real.dist_eq]
  ring

end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.AxisSites
section
/-! # The center, signed unit vectors, and unordered pairs of sites in the crossing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

noncomputable section

/-- The center and the signed coordinate axes. -/
abbrev AxisSite (D : ℕ) := Option (Fin D × Bool)

/-- The placements of the marked sites in the unit ball. -/
def axisPoint {D : ℕ} : AxisSite D → EuclideanSpace ℝ (Fin D)
  | none => 0
  | some (i, b) => EuclideanSpace.single i (if b then 1 else -1)

theorem axisPoint_in_ball {D : ℕ} (i : AxisSite D) :
    axisPoint i ∈ Metric.closedBall 0 1 := by
  rcases i with _ | ⟨i, b⟩
  · simp [axisPoint]
  · cases b <;> simp [axisPoint, Metric.mem_closedBall]

theorem axisPoint_injective (D : ℕ) : Function.Injective (axisPoint (D := D)) := by
  intro p q h
  rcases p with _ | ⟨i, a⟩ <;> rcases q with _ | ⟨j, b⟩
  · rfl
  · have hnorm := congrArg norm h
    cases b <;> norm_num [axisPoint] at hnorm
  · have hnorm := congrArg norm h
    cases a <;> norm_num [axisPoint] at hnorm
  · have hi := congrArg (fun v : EuclideanSpace ℝ (Fin D) => v i) h
    by_cases hij : i = j
    · subst j
      cases a <;> cases b <;> first | rfl | norm_num [axisPoint, EuclideanSpace.single, PiLp.single_apply] at hi
    · cases a <;> cases b <;> norm_num [axisPoint, EuclideanSpace.single, PiLp.single_apply, hij] at hi

/-- The unordered pairs of distinct sites in the proof of the alternative. -/
abbrev AxisPair (D : ℕ) := {e : Sym2 (AxisSite D) // ¬e.IsDiag}

theorem card_axisPair (D : ℕ) : Fintype.card (AxisPair D) = (2 * D + 1).choose 2 := by
  rw [Sym2.card_subtype_not_diag]
  simp [AxisSite, mul_comm]

theorem endpoints_ne {D : ℕ} (e : AxisPair D) : e.val.out.1 ≠ e.val.out.2 := by
  intro h
  apply e.prop
  have he : Sym2.mk e.val.out.1 e.val.out.2 = e.val := by
    rw [Sym2.mk, Prod.mk.eta, e.val.out_eq]
  rw [← he, Sym2.mk_isDiag_iff]
  exact h

def axisLength {D : ℕ} (e : AxisPair D) : ℝ :=
  dist (axisPoint e.val.out.1) (axisPoint e.val.out.2)

theorem axisLength_pos {D : ℕ} (e : AxisPair D) : 0 < axisLength e :=
  dist_pos.mpr fun h => endpoints_ne e (axisPoint_injective D h)

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ChordGraph.ChordGeometry
section
/-! # Uncrossing chords of a polygon

For four cyclically ordered vertices, each adjacent matching preserves all
incident widths. Replacing the crossing by either adjacent matching strictly
decreases the sum of the chord potentials, weighted by their bit widths.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace ChordGraph

noncomputable section

/-- A chord is named in increasing order of its two vertices. -/
abbrev Chord (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}

/-- A width of zero indicates the absence of the chord. -/
abbrev Widths (k : ℕ) := Chord k →₀ ℕ

variable {k : ℕ}

def edge (i j : Fin k) (h : i < j) : Chord k := ⟨(i, j), h⟩

def unitChord (e : Chord k) : Widths k := Finsupp.single e 1

def weightedSum (weight : Chord k → ℕ) : Widths k →+ ℕ :=
  Finsupp.liftAddHom fun e =>
    { toFun := fun w => weight e * w
      map_zero' := Nat.mul_zero _
      map_add' := Nat.mul_add _ }

private theorem weightedSum_apply (weight : Chord k → ℕ) (g : Widths k) :
    weightedSum weight g = ∑ e ∈ g.support, weight e * g e := rfl

@[simp] private theorem weightedSum_single (weight : Chord k → ℕ) (e : Chord k) (w : ℕ) :
    weightedSum weight (Finsupp.single e w) = weight e * w := by
  simp [weightedSum]

/-- The number of bit wires, counted with multiplicity. -/
def total : Widths k →+ ℕ := weightedSum (fun _ => 1)

/-- Incident width at a vertex, counting each endpoint of each chord. -/
def load (i : Fin k) : Widths k →+ ℕ :=
  weightedSum fun e => (if i = e.1.1 then 1 else 0) + (if i = e.1.2 then 1 else 0)

/-- The product of the two cyclic arc lengths between the endpoints. -/
def chordPotential (e : Chord k) : ℕ :=
  let s := e.1.2.val - e.1.1.val
  s * (k - s)

/-- The sum of the potentials of all bit wires. -/
def potential : Widths k →+ ℕ := weightedSum chordPotential

@[simp] theorem total_single (e : Chord k) (w : ℕ) :
    total (Finsupp.single e w) = w := by simp [total]

@[simp] theorem load_single (i : Fin k) (e : Chord k) (w : ℕ) :
    load i (Finsupp.single e w) =
      ((if i = e.1.1 then 1 else 0) + (if i = e.1.2 then 1 else 0)) * w := by simp [load]

@[simp] theorem potential_single (e : Chord k) (w : ℕ) :
    potential (Finsupp.single e w) = chordPotential e * w := by simp [potential]

theorem potential_le_total (g : Widths k) : potential g ≤ k * k * total g := by
  classical
  simp only [total, potential, weightedSum_apply, one_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => Nat.mul_le_mul_right _ ?_
  exact Nat.mul_le_mul (le_trans (Nat.sub_le _ _) e.1.2.isLt.le) (Nat.sub_le _ _)

variable {a b c d : Fin k}

def crossing (hab : a < b) (hbc : b < c) (hcd : c < d) : Widths k :=
  unitChord (edge a c (hab.trans hbc)) + unitChord (edge b d (hbc.trans hcd))

def parallel (hab : a < b) (_hbc : b < c) (hcd : c < d) : Widths k :=
  unitChord (edge a b hab) + unitChord (edge c d hcd)

def nested (hab : a < b) (hbc : b < c) (hcd : c < d) : Widths k :=
  unitChord (edge a d (hab.trans (hbc.trans hcd))) + unitChord (edge b c hbc)

variable (hab : a < b) (hbc : b < c) (hcd : c < d)

@[simp] theorem total_crossing : total (crossing hab hbc hcd) = 2 := by
  simp [crossing, unitChord]

@[simp] theorem total_parallel : total (parallel hab hbc hcd) = 2 := by
  simp [parallel, unitChord]

@[simp] theorem total_nested : total (nested hab hbc hcd) = 2 := by
  simp [nested, unitChord]

theorem load_parallel_eq_crossing (i : Fin k) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    load i (parallel hab hbc hcd) = load i (crossing hab hbc hcd) := by
  simp only [parallel, crossing, unitChord, map_add, load_single, edge, mul_one]
  ac_rfl

theorem load_nested_eq_crossing (i : Fin k) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    load i (nested hab hbc hcd) = load i (crossing hab hbc hcd) := by
  simp only [nested, crossing, unitChord, map_add, load_single, edge, mul_one]
  ac_rfl

/-- Both potential differences, in terms of the four cyclic gaps. -/
theorem potential_uncrossing_gaps :
    potential (crossing hab hbc hcd) = potential (parallel hab hbc hcd) +
      2 * (c.val - b.val) * (k - (d.val - a.val)) ∧
    potential (crossing hab hbc hcd) = potential (nested hab hbc hcd) +
      2 * (b.val - a.val) * (d.val - c.val) := by
  let x := b.val - a.val
  let y := c.val - b.val
  let z := d.val - c.val
  let t := k - (d.val - a.val)
  have hab' := show a.val < b.val from hab
  have hbc' := show b.val < c.val from hbc
  have hcd' := show c.val < d.val from hcd
  have hdk := d.isLt
  simp only [crossing, parallel, nested, map_add, unitChord, potential_single, mul_one,
    chordPotential, edge]
  rw [show c.val - a.val = x + y by dsimp [x, y]; omega,
      show d.val - b.val = y + z by dsimp [y, z]; omega,
      show k - (x + y) = z + t by dsimp [x, y, z, t]; omega,
      show k - (y + z) = t + x by dsimp [x, y, z, t]; omega,
      show k - (b.val - a.val) = y + z + t by dsimp [y, z, t]; omega,
      show k - (d.val - c.val) = t + x + y by dsimp [t, x, y]; omega,
      show k - (c.val - b.val) = z + t + x by dsimp [z, t, x]; omega]
  change (x + y) * (z + t) + (y + z) * (t + x) =
      x * (y + z + t) + z * (t + x + y) + 2 * y * t ∧
    (x + y) * (z + t) + (y + z) * (t + x) =
      (d.val - a.val) * t + y * (z + t + x) + 2 * x * z
  rw [show d.val - a.val = x + y + z by dsimp [x, y, z]; omega]
  constructor <;> ring

theorem potential_parallel_lt_crossing :
    potential (parallel hab hbc hcd) < potential (crossing hab hbc hcd) := by
  rw [(potential_uncrossing_gaps hab hbc hcd).1]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (show b.val < c.val from hbc)))
    (Nat.sub_pos_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) d.isLt)))

theorem potential_nested_lt_crossing :
    potential (nested hab hbc hcd) < potential (crossing hab hbc hcd) := by
  rw [(potential_uncrossing_gaps hab hbc hcd).2]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (show a.val < b.val from hab)))
    (Nat.sub_pos_of_lt (show c.val < d.val from hcd)))

end
end ChordGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ChordGraph.ChordPeeling
section
/-! # Removing crossing bundles

In the uncrossing induction a large crossing supplies a common number of bits
on each of its two diagonals. If no such crossing exists, discarding bundles
below the threshold leaves a noncrossing graph.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace ChordGraph

variable {k : ℕ}

/-- No two diagonals with alternating endpoints both carry positive width. -/
def Noncrossing (g : Widths k) : Prop :=
  ∀ {a b c d : Fin k} (hab : a < b) (hbc : b < c) (hcd : c < d),
    g (edge a c (hab.trans hbc)) = 0 ∨ g (edge b d (hbc.trans hcd)) = 0

theorem card_chord (k : ℕ) : Fintype.card (Chord k) = k.choose 2 := by
  rw [Fintype.card_subtype]
  simpa using Fintype.card_product_filter_lt (α := Fin k)

theorem total_eq_sum (g : Widths k) : total g = ∑ e, g e := by
  conv_lhs => rw [← Finsupp.univ_sum_single g]
  simp only [map_sum, total_single]

/-- Split off the light bundles when the heavy ones do not cross. -/
theorem split_of_no_large_crossing (g : Widths k) (N : ℕ)
    (h : ∀ {a b c d : Fin k} (hab : a < b) (hbc : b < c) (hcd : c < d),
      ¬ (N ≤ g (edge a c (hab.trans hbc)) ∧ N ≤ g (edge b d (hbc.trans hcd)))) :
    ∃ s b : Widths k, g = s + b ∧ total s ≤ Fintype.card (Chord k) * N ∧
      Noncrossing b ∧ ∀ i, load i b ≤ load i g := by
  classical
  let s := g.filter (fun e => g e < N)
  let b := g.filter (fun e => ¬ g e < N)
  have hsum : g = s + b := (Finsupp.filter_add_filter_not g _).symm
  refine ⟨s, b, hsum, ?_, ?_, ?_⟩
  · rw [total_eq_sum]
    calc
      ∑ e, s e ≤ ∑ _e : Chord k, N := Finset.sum_le_sum fun e _ => by
        simp only [s, Finsupp.filter_apply]
        split <;> omega
      _ = _ := by simp
  · intro a b' c d hab hbc hcd
    by_cases hac : g (edge a c (hab.trans hbc)) < N
    · exact Or.inl (by simp [b, hac])
    · have hbd : g (edge b' d (hbc.trans hcd)) < N :=
        lt_of_not_ge fun hbd => h hab hbc hcd ⟨Nat.le_of_not_gt hac, hbd⟩
      exact Or.inr (by simp [b, hbd])
  · intro i
    have heq := congrArg (load i) hsum
    rw [map_add] at heq
    omega

/-- Remove the same number of bits from each diagonal of a crossing. -/
theorem exists_peel_crossing (g : Widths k) {a b c d : Fin k}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (j : ℕ)
    (hac : j ≤ g (edge a c (hab.trans hbc))) (hbd : j ≤ g (edge b d (hbc.trans hcd))) :
    ∃ r : Widths k, g = r + j • crossing hab hbc hcd := by
  classical
  let ac := edge a c (hab.trans hbc)
  let bd := edge b d (hbc.trans hcd)
  have hne : ac ≠ bd := fun h => hab.ne (congrArg (fun e : Chord k => e.1.1) h)
  let removed := j • crossing hab hbc hcd
  have hle (e : Chord k) : removed e ≤ g e := by
    change (j • (unitChord ac + unitChord bd)) e ≤ g e
    by_cases hea : e = ac
    · subst e
      simpa [unitChord, Finsupp.single_apply, hne.symm] using hac
    by_cases heb : e = bd
    · subst e
      simpa [unitChord, Finsupp.single_apply, hne] using hbd
    simp [unitChord, Ne.symm hea, Ne.symm heb]
  refine ⟨Finsupp.equivFunOnFinite.symm (fun e => g e - removed e), ?_⟩
  ext e
  exact (Nat.sub_add_cancel (hle e)).symm

end ChordGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.RankProfileHistogram
section
/-! # Histograms of the factor indices of a tensor power -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

/-- Counts the positions bearing each pair of a summand index and a basis index. -/
noncomputable def rankProfileHistogram {n r : ℕ} {X : Type*}
    (s : Fin n → Fin r) (x : Fin n → X) (p : Fin r × X) : Fin (n + 1) := by
  classical
  refine ⟨(Finset.univ.filter fun k => (s k, x k) = p).card, Nat.lt_succ_of_le ?_⟩
  simpa using Finset.card_filter_le Finset.univ (fun k => (s k, x k) = p)

/-- The monomial with exponent vector given by the joint histogram. -/
def rankProfileWeight {F X : Type*} [CommMonoid F] [Fintype X] {r n : ℕ}
    (L : Fin r → X → F) (a : Fin r × X → Fin (n + 1)) : F :=
  ∏ p, L p.1 p.2 ^ (a p : ℕ)

/-- Grouping the factors in a tensor-power term by their pair of indices gives its weight. -/
theorem rankProfileWeight_histogram {F X : Type*} [CommMonoid F] [Fintype X] {r n : ℕ}
    (L : Fin r → X → F) (s : Fin n → Fin r) (x : Fin n → X) :
    rankProfileWeight L (rankProfileHistogram s x) = ∏ k, L (s k) (x k) := by
  classical
  simpa only [rankProfileWeight, rankProfileHistogram, Finset.prod_const] using
    Finset.prod_fiberwise' Finset.univ (fun k => (s k, x k)) (fun p => L p.1 p.2)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SphereProjections
section
/-! # Determining a sphere measure from half-line projections -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Metric Set
open scoped InnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "S" => sphere (0 : E) 1

/-- The projected laws on closed negative hemispheres determine a finite sphere measure.
The opposite direction recovers the positive hemisphere. -/
theorem sphereMeasure_eq_of_negative_projection (ξ η : Measure S)
    [IsFiniteMeasure ξ] [IsFiniteMeasure η]
    (h : ∀ z : E, (ξ.restrict {x : S | ⟪(x : E), z⟫_ℝ ≤ 0}).map (fun x : S ↦ ⟪(x : E), z⟫_ℝ)
      = (η.restrict {x : S | ⟪(x : E), z⟫_ℝ ≤ 0}).map (fun x : S ↦ ⟪(x : E), z⟫_ℝ)) :
    ξ = η := by
  let p (z : E) (x : S) := ⟪(x : E), z⟫_ℝ
  have hp (z : E) : Measurable (p z) := (continuous_subtype_val.inner continuous_const).measurable
  have hneg (z : E) : (ξ.map (p z)).restrict (Iic 0) = (η.map (p z)).restrict (Iic 0) := by
    rw [Measure.restrict_map (hp z) measurableSet_Iic, Measure.restrict_map (hp z) measurableSet_Iic]
    simpa [p, preimage, Iic] using h z
  have hpos (z : E) : (ξ.map (p z)).restrict (Ici 0) = (η.map (p z)).restrict (Ici 0) := by
    have H := congrArg (Measure.map (fun t : ℝ ↦ -t)) (h (-z))
    rw [Measure.map_map measurable_neg (hp (-z)), Measure.map_map measurable_neg (hp (-z))] at H
    rw [Measure.restrict_map (hp z) measurableSet_Ici, Measure.restrict_map (hp z) measurableSet_Ici]
    simpa [p, Function.comp_def, preimage, Ici] using H
  have hproj (z : E) : ξ.map (p z) = η.map (p z) := by
    have H := Measure.restrict_union_congr.mpr ⟨hneg z, hpos z⟩
    simpa using H
  apply (MeasurableEmbedding.subtype_coe (isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet).map_injective
  apply Measure.ext_of_charFun
  funext z
  rw [charFun_map_eq_charFun_map_inner_one measurable_subtype_coe.aemeasurable,
    charFun_map_eq_charFun_map_inner_one (μ := η) measurable_subtype_coe.aemeasurable]
  exact congrArg (fun μ : Measure ℝ ↦ charFun μ 1) (hproj z)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IntervalMoments
section
/-! # Moment determinacy for measures concentrated on a bounded interval -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

/-- Two finite measures concentrated on a bounded interval and having equal moments
in every natural degree are equal. -/
theorem measure_eq_of_moments_of_mem_Icc {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {a b : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hν : ∀ᵐ x ∂ν, x ∈ Icc a b)
    (hm : ∀ n : ℕ, (∫ x, x ^ n ∂μ) = ∫ x, x ^ n ∂ν) : μ = ν := by
  have hdom (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) :
      integrableExpSet id ξ = univ :=
    eq_univ_of_forall fun _ ↦ integrable_exp_mul_of_mem_Icc aemeasurable_id hξ
  have hhol (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) :
      AnalyticOnNhd ℂ (complexMGF id ξ) univ := by
    simpa [hdom ξ hξ] using (analyticOnNhd_complexMGF (X := id) (μ := ξ))
  have hder (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) (n : ℕ) :
      iteratedDeriv n (complexMGF id ξ) 0 = ((∫ x, x ^ n ∂ξ : ℝ) : ℂ) := by
    rw [iteratedDeriv_complexMGF (by simp [hdom ξ hξ])]
    simp only [id_eq, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow,
      integral_complex_ofReal]
  apply Measure.ext_of_complexMGF_id_eq
  apply AnalyticOnNhd.eq_of_eventuallyEq (hhol μ hμ) (hhol ν hν) (z₀ := 0)
  have hμseries := ((hhol μ hμ) 0 (mem_univ _)).hasFPowerSeriesAt
  have hνseries := ((hhol ν hν) 0 (mem_univ _)).hasFPowerSeriesAt
  simp_rw [hder μ hμ, hm] at hμseries
  simp_rw [hder ν hν] at hνseries
  filter_upwards [hμseries.eventually_hasSum_sub, hνseries.eventually_hasSum_sub] with z hz hz'
  exact hz.unique hz'

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.HemisphereMoments
section
/-! # Recovery of a sphere measure from even moments on hemispheres

On the negative hemisphere for a given projection, the squared projection determines
the projection by the negative square root. Its law is compactly supported, so
its moments determine its law. The scalar projections then determine the measure.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Set
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem negativeProjection_eq_of_even_moments
    (ξ η : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure ξ] [IsFiniteMeasure η] (z : E)
    (hmom : ∀ j : ℕ,
      (∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂ξ) =
      ∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂η) :
    (ξ.restrict {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}).map (fun x : Metric.sphere (0 : E) 1 ↦ ⟪(x : E), z⟫) =
    (η.restrict {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}).map (fun x : Metric.sphere (0 : E) 1 ↦ ⟪(x : E), z⟫) := by
  let p (x : Metric.sphere (0 : E) 1) := ⟪(x : E), z⟫
  let H := {x | p x ≤ 0}
  let q := fun x ↦ p x ^ 2
  have hp : Measurable p := by dsimp [p]; fun_prop
  have hH : MeasurableSet H := measurableSet_le hp measurable_const
  have hq : Measurable q := hp.pow_const 2
  have hbound (μ : Measure (Metric.sphere (0 : E) 1)) :
      ∀ᵐ s ∂μ.map q, s ∈ Icc 0 (‖z‖ ^ 2) := by
    apply (ae_map_iff hq.aemeasurable measurableSet_Icc).2
    refine ae_of_all _ fun x ↦ ⟨sq_nonneg _, ?_⟩
    have hpx : |p x| ≤ ‖z‖ := by simpa [p] using abs_real_inner_le_norm (x : E) z
    simpa only [q, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hpx 2
  have heq : (ξ.restrict H).map q = (η.restrict H).map q := by
    apply measure_eq_of_moments_of_mem_Icc (hbound _) (hbound _)
    intro j
    rw [integral_map hq.aemeasurable (by fun_prop), integral_map hq.aemeasurable (by fun_prop)]
    simpa only [q, p, H, ← pow_mul] using hmom j
  have hrecover (μ : Measure (Metric.sphere (0 : E) 1)) :
      ((μ.restrict H).map q).map (fun t : ℝ ↦ - Real.sqrt t) = (μ.restrict H).map p := by
    rw [Measure.map_map (by fun_prop) hq]
    refine Measure.map_congr ((ae_restrict_mem hH).mono fun x hx ↦ ?_)
    change -Real.sqrt (p x ^ 2) = p x
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hx, neg_neg]
  exact (hrecover ξ).symm.trans ((congrArg (Measure.map (fun t : ℝ ↦ -Real.sqrt t)) heq).trans
    (hrecover η))

/-- Even projection moments on all closed hemispheres determine a finite measure
on the sphere. -/
theorem sphereMeasure_eq_of_hemisphere_even_moments [FiniteDimensional ℝ E]
    (ξ η : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure ξ] [IsFiniteMeasure η]
    (hmom : ∀ (z v : E) (j : ℕ),
      (∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂ξ) =
      ∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂η) :
    ξ = η := by
  apply sphereMeasure_eq_of_negative_projection
  intro z
  exact negativeProjection_eq_of_even_moments ξ η z (hmom z z)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.InterpolationSupport
section
/-!
# Integer support of the coefficient extraction

For the proof of intersecting submodularity, `k` indexes the sites of the
intersection other than its first site. At the first site the labels are `h`
and `a`, the other labels are `v`, and the newly adjoined site has label `g`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {q k : ℕ}

/-- Exponent of the product of the local monomials. -/
def supportExponent (h g a : Fin q) (v : Fin k → Fin q) : ℕ :=
  (q - 1 - h.val + k * a.val) + (∑ j, (q - 1 - (v j).val)) + g.val

private theorem complement_sum_add (v : Fin k → Fin q) :
    (∑ j, (q - 1 - (v j).val)) + (∑ j, (v j).val) = k * (q - 1) := by
  rw [← Finset.sum_add_distrib]
  have h (j : Fin k) : q - 1 - (v j).val + (v j).val = q - 1 := by
    have := (v j).isLt
    omega
  simp [h]

/-- Extracting the coefficient at degree `(k + 1) * (q - 1)` selects the
specified integer equation independently of the characteristic of the field. -/
theorem supportExponent_eq_iff (h g a : Fin q) (v : Fin k → Fin q) :
    supportExponent h g a v = (k + 1) * (q - 1) ↔
      (g.val : ℤ) = h.val + (∑ j, ((v j).val : ℤ)) - (k : ℤ) * a.val := by
  rw [eq_sub_iff_add_eq]
  have heq : ((g.val + k * a.val : ℕ) : ℤ) = (g.val : ℤ) + (k : ℤ) * a.val := by
    norm_cast
  have hsum : ((h.val + ∑ j, (v j).val : ℕ) : ℤ) = (h.val : ℤ) + ∑ j, ((v j).val : ℤ) := by
    norm_cast
  rw [← heq, ← hsum, Nat.cast_inj]
  have hcomp := complement_sum_add v
  have hh := h.isLt
  simp only [supportExponent, Nat.add_mul, Nat.one_mul]
  omega

/-- The degree bound gives `2 * (k + 1) * (q - 1) + 1` evaluation points. -/
theorem supportExponent_le (h g a : Fin q) (v : Fin k → Fin q) :
    supportExponent h g a v ≤ 2 * (k + 1) * (q - 1) := by
  have ha : a.val ≤ q - 1 := by have := a.isLt; omega
  have hg : g.val ≤ q - 1 := by have := g.isLt; omega
  have hmul := Nat.mul_le_mul_left k ha
  have hcomp := complement_sum_add v
  rw [supportExponent, Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  omega

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Interpolation
section
/-!
# Interpolation for the common-label restriction

The coefficient of a prescribed monomial of degree at most `D` is a linear
combination of evaluations at `D + 1` distinct field elements. Applying this
to the monomial obtained by multiplying the local label weights gives a
restriction from a diagonal of dimension `2r(q-1)+1`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators
open Polynomial

section

/-- The weights are independent of the monomial being tested. This allows a
single shared diagonal label to select the evaluation at all sites. -/
theorem exists_monomial_coefficient_weights (F : Type*) [Field F] [Infinite F] (D d : ℕ) :
    ∃ x : Fin (D + 1) ↪ F, ∃ w : Fin (D + 1) → F, ∀ e ≤ D,
      ∑ i, w i * x i ^ e = if e = d then 1 else 0 := by
  classical
  let x : Fin (D + 1) ↪ F := Fin.valEmbedding.trans (Infinite.natEmbedding F)
  refine ⟨x, fun i ↦ (Lagrange.basis Finset.univ x i).coeff d, ?_⟩
  intro e he
  have hdeg : (X ^ e : F[X]).degree < (Finset.univ : Finset (Fin (D + 1))).card := by
    rw [degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le he
  have h := congrArg (fun f : F[X] ↦ f.coeff d) (Lagrange.eq_interpolate x.injective.injOn hdeg)
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, eval_pow, eval_X,
    coeff_X_pow] at h
  simpa only [mul_comm, eq_comm] using h.symm

/-- The shared evaluation label implements the equation from the proof of
intersecting submodularity. The three factors on the left are respectively
local to the first site, the other `k` sites of the intersection, and the
new site. The equation on the right is an equality of integers in every
field characteristic. -/
theorem exists_equation_restriction (F : Type*) [Field F] [Infinite F] (q k : ℕ) :
    ∃ x : Fin (2 * (k + 1) * (q - 1) + 1) ↪ F,
      ∃ w : Fin (2 * (k + 1) * (q - 1) + 1) → F,
        ∀ (h g a : Fin q) (v : Fin k → Fin q),
          ∑ l, (w l * x l ^ (q - 1 - h.val + k * a.val)) *
              (∏ j, x l ^ (q - 1 - (v j).val)) * x l ^ g.val =
            if (g.val : ℤ) = h.val + (∑ j, ((v j).val : ℤ)) - (k : ℤ) * a.val then 1 else 0 := by
  obtain ⟨x, w, hw⟩ := exists_monomial_coefficient_weights F (2 * (k + 1) * (q - 1))
    ((k + 1) * (q - 1))
  refine ⟨x, w, fun h g a v ↦ ?_⟩
  simp only [← supportExponent_eq_iff h g a v]
  rw [← hw _ (supportExponent_le h g a v)]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.prod_pow_eq_pow_sum]
  simp only [supportExponent, pow_add, mul_assoc]

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SourceRestrictions
section
/-! # Local coefficient maps for the common-label restriction

The diagonal on the original sites supplies `h`. Of these sites, `k + 1`
also receive a leg of an auxiliary diagonal, and `m` sites carry only `h`.
The final leg of the auxiliary diagonal supplies the new site with `g`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- One coordinate in the output format for the common-label construction. -/
structure IncrementCoordinate (q k m : ℕ) where
  h : Fin q
  a : Fin q
  g : Fin q
  hOther : Fin k → Fin q
  v : Fin k → Fin q
  hExtra : Fin m → Fin q

/-- Every copy of the original diagonal label agrees with the first site's copy. -/
def IncrementCoordinate.shared {q k m : ℕ} (c : IncrementCoordinate q k m) : Prop :=
  (∀ j, c.hOther j = c.h) ∧ (∀ j, c.hExtra j = c.h)

instance {q k m : ℕ} (c : IncrementCoordinate q k m) : Decidable c.shared := by
  unfold IncrementCoordinate.shared
  infer_instance

/-- Tensors obtained by choosing local coefficient maps on the legs of the
auxiliary diagonal and retaining the original common label at every old site. -/
def commonLabelRestrictions (F : Type*) [Field F] (q k m L : ℕ) :
    Set (IncrementCoordinate q k m → F) :=
  {T | ∃ (U : Fin q → Fin q → Fin L → F) (V : Fin k → Fin q → Fin q → Fin L → F)
      (Z : Fin q → Fin L → F), ∀ c, T c =
        if c.shared then ∑ l, U c.h c.a l * (∏ j, V j (c.hOther j) (c.v j) l) * Z c.g l
        else 0}

/-- Scaling each output basis by its local factors amounts to scaling the
rows of the corresponding local coefficient maps. -/
theorem localScaling_preserves_commonLabelRestrictions {F : Type*} [Field F] (q k m L : ℕ)
    (u : Fin q → Fin q → F) (b : Fin k → Fin q → Fin q → F) (z : Fin q → F) :
    Set.MapsTo (fun T c ↦ (u c.h c.a * (∏ j, b j (c.hOther j) (c.v j)) * z c.g) * T c)
      (commonLabelRestrictions F q k m L) (commonLabelRestrictions F q k m L) := by
  rintro T ⟨U, V, Z, hT⟩
  refine ⟨fun h a l ↦ u h a * U h a l, fun j h v l ↦ b j h v * V j h v l,
    fun g l ↦ z g * Z g l, fun c ↦ ?_⟩
  simp only [hT c]
  by_cases hc : c.shared
  · simp only [hc, ite_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.prod_mul_distrib]
    ac_rfl
  · simp [hc]

/-- The interpolation construction is a restriction by local maps at all
sites, with the same one of `2 * (k + 1) * (q - 1) + 1` evaluation labels. -/
theorem commonLabelEquation_mem_restrictions (F : Type*) [Field F] [Infinite F] (q k m : ℕ) :
    (fun c : IncrementCoordinate q k m ↦
      if c.shared ∧ (c.g.val : ℤ) = c.h.val + (∑ j, ((c.v j).val : ℤ)) - (k : ℤ) * c.a.val
      then 1 else 0) ∈ commonLabelRestrictions F q k m (2 * (k + 1) * (q - 1) + 1) := by
  obtain ⟨x, w, h⟩ := exists_equation_restriction F q k
  refine ⟨fun h a l ↦ w l * x l ^ (q - 1 - h.val + k * a.val),
    fun _ _ v l ↦ x l ^ (q - 1 - v.val), fun g l ↦ x l ^ g.val, fun c ↦ ?_⟩
  by_cases hc : c.shared
  · simpa only [hc, true_and, ite_true] using (h c.h c.g c.a c.v).symm
  · simp [hc]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IncrementFormat
section
/-! # Site coordinates for the one-site increment

The first summand of `IncrementSite` indexes the intersection `I`. The second
indexes the added site (`none`) and the sites of `A ∖ I` (`some j`).
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Sites used to append a common label. -/
abbrev IncrementSite (k m : ℕ) := Fin (k + 1) ⊕ Option (Fin m)

/-- Basis indices for the tensor product of the supplied diagonals. -/
def incrementOldInput (q k m L : ℕ) : IncrementSite k m → Type
  | .inl _ => Fin q × Fin L
  | .inr none => Fin L
  | .inr (some _) => Fin q

/-- Basis indices after appending a second label on the intersection. -/
def incrementSiteOutput (q k m : ℕ) : IncrementSite k m → Type
  | .inl _ => Fin q × Fin q
  | .inr _ => Fin q

instance (q k m L : ℕ) (i : IncrementSite k m) : Fintype (incrementOldInput q k m L i) :=
  match i with
  | .inl _ => inferInstanceAs (Fintype (Fin q × Fin L))
  | .inr none => inferInstanceAs (Fintype (Fin L))
  | .inr (some _) => inferInstanceAs (Fintype (Fin q))

instance (q k m : ℕ) (i : IncrementSite k m) : Fintype (incrementSiteOutput q k m i) :=
  match i with
  | .inl _ => inferInstanceAs (Fintype (Fin q × Fin q))
  | .inr _ => inferInstanceAs (Fintype (Fin q))

/-- Grouping the individual output site indices into the label record used in
coefficient extraction and the two diagonal specializations. -/
def incrementOutputCoordinate (q k m : ℕ) :
    (∀ i, incrementSiteOutput q k m i) ≃ IncrementCoordinate q k m where
  toFun x := {
    h := (x (.inl 0)).1
    a := (x (.inl 0)).2
    g := x (.inr none)
    hOther := fun j ↦ (x (.inl j.succ)).1
    v := fun j ↦ (x (.inl j.succ)).2
    hExtra := fun j ↦ x (.inr (some j)) }
  invFun c := fun i ↦ match i with
    | .inl j => Fin.cases (c.h, c.a) (fun t ↦ (c.hOther t, c.v t)) j
    | .inr none => c.g
    | .inr (some j) => c.hExtra j
  left_inv x := by
    funext i
    rcases i with j | j
    · refine Fin.cases ?_ (fun t ↦ ?_) j <;> rfl
    · cases j <;> rfl
  right_inv c := by rfl

/-- The first diagonal has label `s.1` at every site and the second has
label `s.2` at each site of the intersection. -/
def incrementTargetBasis (q k m : ℕ) (s : Fin q × Fin q) : ∀ i, incrementSiteOutput q k m i
  | .inl _ => s
  | .inr _ => s.1

/-- A coordinate of the tensor product of the two target diagonals survives
exactly when both labels are shared on their respective sets of sites. -/
theorem incrementTargetBasis_apply (F : Type*) [Field F] (q k m : ℕ)
    (x : ∀ i, incrementSiteOutput q k m i) :
    Crossing.basisTensor (F := F) (incrementTargetBasis q k m) x =
      let c := incrementOutputCoordinate q k m x
      if c.shared ∧ c.g = c.h ∧ (∀ j, c.v j = c.a) then 1 else 0 := by
  classical
  let c := incrementOutputCoordinate q k m x
  have match_iff (s : Fin q × Fin q) : x = incrementTargetBasis q k m s ↔
      (c.shared ∧ c.g = c.h ∧ ∀ j, c.v j = c.a) ∧ s = (c.h, c.a) := by
    constructor
    · intro heq
      subst x
      exact ⟨⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, rfl, fun _ ↦ rfl⟩, rfl⟩
    · rintro ⟨⟨hshare, hg, hv⟩, rfl⟩
      funext i
      rcases i with j | j
      · refine Fin.cases ?_ (fun t ↦ ?_) j
        · rfl
        · exact Prod.ext (hshare.1 t) (hv t)
      · cases j with
        | none => exact hg
        | some j => exact hshare.2 j
  unfold Crossing.basisTensor
  simp_rw [match_iff]
  by_cases hc : c.shared ∧ c.g = c.h ∧ ∀ j, c.v j = c.a <;> simp [hc, c] at *

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FactorialEstimate
section
/-! # Size of a balanced word class

For words on `R` letters with each letter occurring `k` times, the multinomial
identity controls the loss from `R * k * log₂ R` by an explicit logarithmic
error. This gives the word-count estimate in the permutation stretch lemma.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Real Filter
open scoped Topology

private theorem log_factorial_upper {n : ℕ} (hn : 0 < n) :
    log n.factorial ≤ n * log n - n + 1 + log n / 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le j)
  change log (Stirling.stirlingSeq (j+1)) ≤ log (Stirling.stirlingSeq 1) at h
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
      log_div (exp_pos 1).ne' (by positivity), log_exp, log_sqrt (by norm_num)] at h
  rw [log_div (by positivity) (exp_pos 1).ne', log_exp, log_mul (by norm_num) (by positivity)] at h
  linarith

/-- A balanced multinomial coefficient has at most a logarithmic loss in its
base-two logarithm compared with the number of all words. -/
theorem balanced_logb_lower {R k N : ℕ} (hR : 0 < R) (hk : 0 < k)
    (hN : N * k.factorial ^ R = (R * k).factorial) :
    (R : ℝ) * k * logb 2 R - R * (1 / log 2 + logb 2 k / 2) ≤ logb 2 N := by
  have hNpos : 0 < N := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hN
    exact Nat.factorial_ne_zero _ hN.symm
  have hreal : (N : ℝ) * (k.factorial : ℝ) ^ R = ((R*k).factorial : ℝ) := by
    exact_mod_cast hN
  have hlog := congrArg log hreal
  rw [log_mul (by positivity) (by positivity), log_pow] at hlog
  have lo := Stirling.le_log_factorial_stirling (Nat.mul_pos hR hk).ne'
  have hmk : 0 ≤ log ((R*k : ℕ) : ℝ) := log_nonneg (by exact_mod_cast Nat.mul_pos hR hk)
  have hpi : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.two_le_pi])
  have a : ((R*k : ℕ) : ℝ) * log ((R*k : ℕ) : ℝ) - ((R*k : ℕ) : ℝ) ≤
      log (N : ℝ) + (R : ℝ) * log (k.factorial : ℝ) := by linarith
  have b := mul_le_mul_of_nonneg_left (log_factorial_upper hk) (Nat.cast_nonneg (α := ℝ) R)
  push_cast at a
  rw [log_mul (by positivity) (by positivity)] at a
  have hass : (R : ℝ) * k * log R - R * (1 + log k / 2) ≤ log N := by linarith
  simpa only [logb, sub_div, mul_div_assoc, add_div, div_right_comm (log k) 2 (log 2)]
    using div_le_div_of_nonneg_right hass (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))

/-- The exponential growth rate of the number of balanced words, normalized
by word length along multiples of the alphabet size. -/
theorem tendsto_balanced_logb_div_length {R : ℕ} (hR : 0 < R) (N : ℕ → ℕ)
    (hfactorial : ∀ k, 0 < k → N k * k.factorial ^ R = (R * k).factorial)
    (hcard : ∀ k, 0 < k → N k ≤ R ^ (R * k)) :
    Tendsto (fun k : ℕ ↦ logb 2 (N k) / ((R : ℝ) * k)) atTop (𝓝 (logb 2 R)) := by
  have hlog : Tendsto (fun k : ℕ ↦ logb 2 k / k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have herr : Tendsto (fun k : ℕ ↦ (1 / log 2) / k + (logb 2 k / k) / 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 / log 2)).add (hlog.div_const 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun k : ℕ ↦
      logb 2 R - ((1 / log 2) / k + (logb 2 k / k) / 2)) ?_ tendsto_const_nhds ?_ ?_
  · simpa using tendsto_const_nhds.sub herr
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have h := balanced_logb_lower hR hk (hfactorial k hk)
    apply (le_div_iff₀ (by positivity)).mpr
    convert h using 1
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hN : 0 < N k := by
      have h := hfactorial k hk
      exact Nat.pos_of_mul_pos_right (h ▸ Nat.factorial_pos _)
    have hc : (N k : ℝ) ≤ (R : ℝ) ^ (R * k) := by exact_mod_cast hcard k hk
    have h := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hN) hc
    rw [logb_pow, Nat.cast_mul] at h
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlacementConvexity
section
/-! # Consequences of convexity of placed diagonal prices

A finite list of synchronized straight-line interpolations is recorded by its
finite set of endpoint pairs. Duplicates at an occupied site have no effect
on the diagonal price. In a homogeneous flat, the midpoint inequality for
all pairs of vertices implies subadditivity for Minkowski addition.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- Joint convexity of diagonal prices along synchronized straight lines. -/
def JointlyConvexPrice (δ : Finset E → ℝ) : Prop :=
  ∀ (P : Finset (E × E)), P.Nonempty → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    δ (P.image fun p ↦ a • p.1 + b • p.2) ≤
      a * δ (P.image Prod.fst) + b * δ (P.image Prod.snd)

/-- On a homogeneous flat, interpolating a list indexed by the full product of
two vertex sets gives the subadditive inequality for their Minkowski sum. -/
theorem price_add_le_of_jointConvex (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S) (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    δ (S + T) ≤ δ S + δ T := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have h := hjoint (S ×ˢ T) (hS.product hT) r r hr.le hr.le (by norm_num [r])
  have himage : (S ×ˢ T).image (fun p ↦ r • p.1 + r • p.2) = (S + T).image (r • ·) := by
    simp only [Finset.add_def, Finset.image_image, Function.comp_def, smul_add]
  rw [himage, hscale _ (hS.add hT) r hr, Finset.product_image_fst hT,
    Finset.product_image_snd hS] at h
  dsimp [r] at h
  linarith

omit [Module ℝ E] in
/-- Adding a singleton gives a translate, and adding its negative translates back. -/
theorem price_translate_of_add_le (δ : Finset E → ℝ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hsingle : ∀ x : E, δ {x} = 0) (S : Finset E) (hS : S.Nonempty) (v : E) :
    δ (S + {v}) = δ S := by
  apply le_antisymm
  · simpa [hsingle] using hsubadd S {v} hS (Finset.singleton_nonempty _)
  · have h := hsubadd (S + {v}) {-v} (hS.add (Finset.singleton_nonempty _))
        (Finset.singleton_nonempty _)
    simpa only [add_assoc, Finset.singleton_add_singleton, add_neg_cancel, hsingle, add_zero,
      show ({0} : Finset E) = 0 by rfl] using h

/-- Adjoining a point in the convex hull leaves a monotone, jointly convex
diagonal price unchanged. -/
theorem price_insert_of_mem_convexHull (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (S : Finset E) (hS : S.Nonempty) {z : E} (hz : z ∈ convexHull ℝ (S : Set E)) :
    δ (insert z S) = δ S := by
  refine le_antisymm (?_ : z ∈ {w : E | δ (insert w S) ≤ δ S})
    (hmono hS (Finset.subset_insert _ _))
  apply convexHull_min (t := {w : E | δ (insert w S) ≤ δ S}) _ _ hz
  · intro x hx
    simp [Finset.insert_eq_of_mem hx]
  · intro x hx y hy a b ha hb hab
    let P := S.image (fun s ↦ (s, s))
    have h := hjoint (insert (x, y) P) (Finset.insert_nonempty _ _) a b ha hb hab
    have hid (s : E) : a • s + b • s = s := by rw [← add_smul, hab, one_smul]
    simp [P, Finset.image_image, Function.comp_def, hid] at h
    change δ (insert (a • x + b • y) S) ≤ δ S
    change δ (insert x S) ≤ δ S at hx
    change δ (insert y S) ≤ δ S at hy
    calc
      _ ≤ a * δ (insert x S) + b * δ (insert y S) := h
      _ ≤ a * δ S + b * δ S := add_le_add
        (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]

/-- Adjoining a finite family of points in the convex hull preserves price. -/
theorem price_union_of_subset_convexHull (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (S T : Finset E) (hS : S.Nonempty) (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    δ (S ∪ T) = δ S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    have hzS := hT (Finset.mem_insert_self z T)
    have hT' := fun y (hy : y ∈ T) ↦ hT (Finset.mem_insert_of_mem hy)
    have hsub : (S : Set E) ⊆ ↑(S ∪ T) := Finset.subset_union_left
    rw [Finset.union_insert, price_insert_of_mem_convexHull δ hjoint hmono _
      (hS.mono Finset.subset_union_left) (convexHull_mono hsub hzS), ih hT']

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.WordPermutations
section
/-! # Coordinate permutations of words of fixed content

The balanced words in the permutation stretch are the special case where every
letter has the same multiplicity. The coordinate permutation carrying one word
to another is assembled from bijections between their corresponding fibers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Words on the alphabet `α` with positions indexed by `ι` and prescribed
multiplicity for each letter. -/
def WordsOfContent (ι α : Type*) [Fintype ι] [DecidableEq α] (counts : α → ℕ) :=
  {w : ι → α // ∀ a, Fintype.card {i : ι // w i = a} = counts a}

namespace WordsOfContent

variable {ι α : Type*} [Fintype ι] [DecidableEq α] {counts : α → ℕ}

noncomputable instance [Fintype α] : Fintype (WordsOfContent ι α counts) := by
  classical
  unfold WordsOfContent
  infer_instance

/-- Move each coordinate of a word from position `i` to position `π i`. -/
def permute (π : Equiv.Perm ι) (w : WordsOfContent ι α counts) : WordsOfContent ι α counts :=
  ⟨w.1 ∘ π.symm, fun a ↦ (Fintype.card_congr
    (Equiv.subtypeEquivOfSubtype (p := fun i ↦ w.1 i = a) π.symm)).trans (w.2 a)⟩

instance : MulAction (Equiv.Perm ι) (WordsOfContent ι α counts) where
  smul := permute
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

@[simp] theorem smul_apply (π : Equiv.Perm ι) (w : WordsOfContent ι α counts) (i : ι) :
    (π • w).1 i = w.1 (π.symm i) := rfl

/-- A bijection of each pair of letter fibers gives a permutation of all positions. -/
instance : MulAction.IsPretransitive (Equiv.Perm ι) (WordsOfContent ι α counts) where
  exists_smul_eq v w := by
    let e (a : α) : {i : ι // w.1 i = a} ≃ {i : ι // v.1 i = a} :=
      Fintype.equivOfCardEq ((w.2 a).trans (v.2 a).symm)
    exact ⟨(Equiv.ofFiberEquiv e).symm,
      Subtype.ext (funext fun i ↦ Equiv.ofFiberEquiv_map e i)⟩

end WordsOfContent

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BalancedWords
section
/-! # Counting balanced words

Numbering the positions of each letter shows that the number of words with
constant multiplicity `k` is `(R * k)! / (k!)^R`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Balanced words of length `R * k` on `R` letters. -/
abbrev BalancedWords (R k : ℕ) := WordsOfContent (Fin (R * k)) (Fin R) (fun _ => k)

/-- Label the positions in each fiber of a word by the second coordinate of a bijection. -/
private def labelFiber {ι α β : Type*} (w : ι → α) (e : ι ≃ α × β)
    (h : ∀ i, (e i).1 = w i) (a : α) : {i // w i = a} ≃ β where
  toFun i := (e i.1).2
  invFun b := ⟨e.symm (a, b), by rw [← h, e.apply_symm_apply]⟩
  left_inv i := by
    apply Subtype.ext
    apply e.injective
    change e (e.symm (a, (e i.1).2)) = e i.1
    rw [e.apply_symm_apply]
    exact Prod.ext ((h i.1).trans i.2).symm rfl
  right_inv b := by simp

private def joinLabels {ι α β : Type*} (w : ι → α) (label : ∀ a, {i // w i = a} ≃ β) :
    ι ≃ α × β :=
  (Equiv.sigmaFiberEquiv w).symm.trans
    ((Equiv.sigmaCongrRight label).trans (Equiv.sigmaEquivProd _ _))

private def firstWord {R k : ℕ} (e : Fin (R * k) ≃ Fin R × Fin k) :
    BalancedWords R k :=
  ⟨fun i => (e i).1, fun a => (Fintype.card_congr (labelFiber _ e (fun _ => rfl) a)).trans
    (Fintype.card_fin _)⟩

private def firstWordFiberEquiv {R k : ℕ}
    (w : BalancedWords R k) :
    {e // firstWord e = w} ≃ ((a : Fin R) → {i // w.1 i = a} ≃ Fin k) where
  toFun e := labelFiber w.1 e.1 fun i => congrArg (fun w => w.1 i) e.2
  invFun label := ⟨joinLabels w.1 label, Subtype.ext rfl⟩
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact Prod.ext (congrArg (fun w => w.1 i) e.2).symm rfl
  right_inv label := by
    funext a
    apply Equiv.ext
    rintro ⟨i, rfl⟩
    rfl

/-- The multinomial formula for the type with all letter counts equal to `k`. -/
theorem card_balancedWords_mul_factorial (R k : ℕ) :
    Fintype.card (BalancedWords R k) * k.factorial ^ R =
      (R * k).factorial := by
  classical
  let E := Fin (R * k) ≃ Fin R × Fin k
  have hfiber (w : BalancedWords R k) : Fintype.card {e : E // firstWord e = w} = k.factorial ^ R := by
    rw [Fintype.card_congr (firstWordFiberEquiv w), Fintype.card_pi]
    have he (a : Fin R) : Fintype.card ({i // w.1 i = a} ≃ Fin k) = k.factorial := by
      rw [Fintype.card_equiv (Fintype.equivFinOfCardEq (w.2 a)), w.2 a]
    simp [he]
  calc
    _ = ∑ _w : BalancedWords R k, k.factorial ^ R := by simp
    _ = ∑ w : BalancedWords R k, Fintype.card {e : E // firstWord e = w} := Finset.sum_congr rfl fun w _ =>
      (hfiber w).symm
    _ = Fintype.card E := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv firstWord)
    _ = _ := by
      rw [Fintype.card_equiv finProdFinEquiv.symm, Fintype.card_fin]

theorem card_balancedWords_le (R k : ℕ) :
    Fintype.card (BalancedWords R k) ≤ R ^ (R * k) := by
  simpa using Fintype.card_le_of_injective (fun w : BalancedWords R k => w.1) (fun _ _ h => Subtype.ext h)

/-- Explicit two-sided form of the balanced-word count in the permutation stretch. -/
theorem logb_card_balancedWords_bounds {R k : ℕ} (hR : 0 < R) (hk : 0 < k) :
    (R : ℝ) * k * Real.logb 2 R - R * (1 / Real.log 2 + Real.logb 2 k / 2) ≤
        Real.logb 2 (Fintype.card (BalancedWords R k)) ∧
      Real.logb 2 (Fintype.card (BalancedWords R k)) ≤ (R : ℝ) * k * Real.logb 2 R := by
  refine ⟨balanced_logb_lower hR hk (card_balancedWords_mul_factorial R k), ?_⟩
  have hpos : 0 < Fintype.card (BalancedWords R k) := Nat.pos_of_mul_pos_right
    ((card_balancedWords_mul_factorial R k) ▸ Nat.factorial_pos _)
  have hupper : (Fintype.card (BalancedWords R k) : ℝ) ≤ (R : ℝ) ^ (R * k) := by
    exact_mod_cast card_balancedWords_le R k
  simpa only [Real.logb_pow, Nat.cast_mul] using
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hpos) hupper

open Filter in
open scoped Topology in
/-- Along multiples of the alphabet size, balanced words have the same exponential
growth rate as all words. -/
theorem tendsto_logb_card_balancedWords_div_length {R : ℕ} (hR : 0 < R) :
    Tendsto (fun k : ℕ ↦ Real.logb 2 (Fintype.card (BalancedWords R k)) / ((R : ℝ) * k))
      atTop (𝓝 (Real.logb 2 R)) :=
  tendsto_balanced_logb_div_length hR _ (fun k _ => card_balancedWords_mul_factorial R k)
    (fun k _ => card_balancedWords_le R k)

end SpectralBooks
end LinearAlgebra
end OAI
end
end
end
