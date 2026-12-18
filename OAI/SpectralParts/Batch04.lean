module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Source sections preserved. Import the prerequisites for this group once.
public import OAI.SpectralParts.Batch02
public import OAI.SpectralParts.Batch03
public import OAI.SpectralParts.Batch01
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib

@[expose] public section

-- PART OAI.SpectralParts.P14
section


-- MODULE OAI.Fused.B0056x4
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetCubic.IndependentSetCubic
section
/-! # The cubic projection for homogeneous independent-set polynomials

The first copy retains the variable pair of the original vertex, the other
copies have unit weight, and each of the two internal vertices of a link
receives the signed pair `(1,-1)`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetCubic

open scoped Classical BigOperators
open IndependentSetGraph (independent weightedSum)
variable {V E R : Type*} [Fintype V] [Fintype E] [CommRing R] (l r : E → V)

/-- The original unary table appears on the zeroth copy in each chain. -/
def weights (w : V → Bool → R) : Vertex l r → Bool → R
  | .inl ⟨v, i⟩, b => if i = 0 then w v b else 1
  | .inr _, b => signWeight b

private theorem sum_split {A B M : Type*} [Fintype (A ⊕ B → Bool)]
    [Fintype (A → Bool)] [Fintype (B → Bool)] [AddCommMonoid M]
    (f : (A ⊕ B → Bool) → M) :
    (∑ z, f z) = ∑ a, ∑ b, f (Sum.elim a b) := by
  rw [← (Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

omit [Fintype V] in
private theorem independent_iff (c : Copies (incidenceDegree l r) → Bool)
    (p q : Links (incidenceDegree l r) → Bool) :
    independent (left l r) (right l r) (Sum.elim c (Sum.elim p q)) ↔
      (∀ e, c (port l r (.inl e)) = true → c (port l r (.inr e)) ≠ true) ∧
        ∀ j, pathCompatible (c (prev j)) (p j) (q j) (c (nextCopy j)) := by
  unfold independent pathCompatible
  simp only [Sum.forall, left, right, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h, h₁, h₂, h₃⟩
    exact ⟨h, fun j => ⟨h₁ j, h₂ j, h₃ j⟩⟩
  · rintro ⟨h, hlinks⟩
    exact ⟨h, fun j => (hlinks j).1, fun j => (hlinks j).2.1, fun j => (hlinks j).2.2⟩

private theorem prod_weights (w : V → Bool → R) (c : Copies (incidenceDegree l r) → Bool)
    (p q : Links (incidenceDegree l r) → Bool) :
    (∏ v : Vertex l r, weights l r w v (Sum.elim c (Sum.elim p q) v)) =
      (∏ v, w v (c ⟨v, 0⟩)) * ((∏ j, signWeight (p j)) * ∏ j, signWeight (q j)) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sigma]
  congr 2
  funext v
  rw [Fin.prod_univ_succ]
  simp [weights]

/-- Specialize the cubic graph's weights to recover the original graph sum. -/
theorem weightedSum_eq (w : V → Bool → R) :
    weightedSum (left l r) (right l r) (weights l r w) = weightedSum l r w := by
  let d := incidenceDegree l r
  let F (c : Copies d → Bool) : R :=
    if ∀ e, c (port l r (.inl e)) = true → c (port l r (.inr e)) ≠ true
    then ∏ v, w v (c ⟨v, 0⟩) else 0
  let : DecidableEq (Vertex l r) := fun a b => Classical.propDecidable (a = b)
  unfold weightedSum
  let g (b : Vertex l r → Bool) := if independent (left l r) (right l r) b then
    ∏ v, weights l r w v (b v) else 0
  calc
    _ = ∑ c : Copies d → Bool, ∑ a : Links d ⊕ Links d → Bool, g (Sum.elim c a) :=
      @sum_split (Copies d) (Links d ⊕ Links d) R _ _ _ _ g
    _ = ∑ c : Copies d → Bool, ∑ p : Links d → Bool, ∑ q : Links d → Bool,
      g (Sum.elim c (Sum.elim p q)) :=
      Finset.sum_congr rfl fun c _ =>
        @sum_split (Links d) (Links d) R _ _ _ _ (fun a => g (Sum.elim c a))
    _ = ∑ c : Copies d → Bool, ∑ p : Links d → Bool, ∑ q : Links d → Bool,
          if ∀ j, pathCompatible (c (prev j)) (p j) (q j) (c (nextCopy j)) then
            F c * (∏ j, signWeight (p j)) * ∏ j, signWeight (q j) else 0 := by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun q _ => ?_
      simp only [g, independent_iff, prod_weights, F]
      split_ifs <;> simp_all [mul_assoc]
      dsimp [d] at *
    _ = ∑ x : V → Bool, F (fun j => x j.1) := contract_paths d F
    _ = _ := by simp [F, independent, flagVertex]

/-- The substitution of variable pairs and constants is an integral p-projection. -/
def projection : Vertex l r × Bool → IndependentSetGraph.ProjectionAtom R (V × Bool)
  | (.inl ⟨v, i⟩, b) => if i = 0 then .inl (v,b) else .inr 1
  | (.inr _, b) => .inr (signWeight b)

theorem project_polynomial :
    IndependentSetGraph.project (projection (R := R) l r)
        (IndependentSetGraph.polynomial R (left l r) (right l r)) =
      IndependentSetGraph.polynomial R l r := by
  rw [IndependentSetGraph.project_polynomial]
  unfold IndependentSetGraph.polynomial
  convert weightedSum_eq l r (fun v b => (MvPolynomial.X (v, b) : MvPolynomial (V × Bool) R)) using 2
  funext v b
  rcases v with ⟨v, i⟩ | j
  · by_cases h : i = 0 <;> simp [projection, weights, IndependentSetGraph.atomPolynomial, h]
  · cases b <;> simp [projection, weights, signWeight, IndependentSetGraph.atomPolynomial]

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.IndependentSetSubcubicProjection
section
/-! # Projection from a prescribed-size bipartite subcubic graph

First split the vertices, then subdivide each edge, and finally pad with isolated
row vertices. All three reductions specialize individual variables to variables
or constants.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetGraph
open scoped Classical

/-- A bipartite graph on precisely `N` vertices and a projection from its
homogeneous independent-set polynomial to `f`. -/
structure GridProjection (R σ : Type*) [CommRing R] (f : MvPolynomial σ R) (N : ℕ) where
  m : ℕ
  k : ℕ
  size_eq : m + k = N
  edge : Fin m → Fin k → Prop
  row_degree : ∀ i, Fintype.card {j // edge i j} ≤ 3
  col_degree : ∀ j, Fintype.card {i // edge i j} ≤ 3
  pin : ((Fin m ⊕ Fin k) × Bool) → ProjectionAtom R σ
  identity : project pin (IndependentSetGrid.polynomial edge) = f

/-- Compose the graph projection with a further variable-or-constant projection. -/
def GridProjection.project {R σ τ : Type*} [CommRing R] {f : MvPolynomial σ R} {N : ℕ}
    (G : GridProjection R σ f N) (q : σ → ProjectionAtom R τ) :
    GridProjection R τ (IndependentSetGraph.project q f) N where
  m := G.m
  k := G.k
  size_eq := G.size_eq
  edge := G.edge
  row_degree := G.row_degree
  col_degree := G.col_degree
  pin i := (G.pin i).elim q Sum.inr
  identity := by rw [← project_comp, G.identity]

private theorem padded_row_degree {m k : ℕ} (G : Fin m → Fin k → Prop) (t : ℕ)
    (h : ∀ i, Fintype.card {j // G i j} ≤ 3) (i : Fin (m+t)) :
    Fintype.card {j // IndependentSetGrid.padded G t i j} ≤ 3 := by
  induction i using Fin.addCases with
  | left i => simpa [IndependentSetGrid.padded] using h i
  | right i => simp [IndependentSetGrid.padded]

private theorem padded_column_degree {m k : ℕ} (G : Fin m → Fin k → Prop) (t : ℕ)
    (h : ∀ j, Fintype.card {i // G i j} ≤ 3) (j : Fin k) :
    Fintype.card {i // IndependentSetGrid.padded G t i j} ≤ 3 := by
  let f : {i // G i j} → {i // IndependentSetGrid.padded G t i j} :=
    fun i => ⟨i.val.castAdd t, by simpa [IndependentSetGrid.padded] using i.property⟩
  have hf : Function.Surjective f := by
    rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact ⟨⟨i, by simpa [IndependentSetGrid.padded] using hi⟩, rfl⟩
    | right i => simp [IndependentSetGrid.padded] at hi
  exact (Fintype.card_le_of_surjective f hf).trans (h j)

/-- Every finite graph's independent-set polynomial is a projection of that of
a bipartite graph of degree at most three, at every size at least `|V| + 25|E|`. -/
theorem exists_gridProjection_of_polynomial {R V E : Type*} [CommRing R] [Fintype V] [Fintype E]
    (l r : E → V) {N : ℕ} (hN : Fintype.card V + 25 * Fintype.card E ≤ N) :
    Nonempty (GridProjection R (V × Bool) (polynomial R l r) N) := by
  let a := Fintype.card (IndependentSetCubic.Vertex l r)
  let b := Fintype.card (IndependentSetCubic.Edge l r)
  let t := N - (a + b)
  let G := numberedIncidence (IndependentSetCubic.left l r) (IndependentSetCubic.right l r)
  have hab : a + b = Fintype.card V + 25 * Fintype.card E := by
    dsimp only [a, b]
    rw [IndependentSetCubic.card_vertex, IndependentSetCubic.card_edge]
    omega
  let p := IndependentSetGrid.paddingProjection (R := R) a b t
  let q := numberedProjection (R := R) (V := IndependentSetCubic.Vertex l r)
    (E := IndependentSetCubic.Edge l r)
  let s := IndependentSetCubic.projection (R := R) l r
  refine ⟨{ m := a + t, k := b, size_eq := by dsimp [t]; omega
            edge := IndependentSetGrid.padded G t
            row_degree := padded_row_degree G t
              (row_degree_le _ _ 3 (fun v => by
                simpa only [← Nat.card_eq_fintype_card] using IndependentSetCubic.degree_le_three l r v))
            col_degree := padded_column_degree G t fun j => (column_degree_le _ _ j).trans (by decide)
            pin := fun i => ((p i).elim q Sum.inr).elim s Sum.inr
            identity := ?_ }⟩
  rw [← project_comp, ← project_comp]
  rw [show project p (IndependentSetGrid.polynomial (IndependentSetGrid.padded G t)) =
      IndependentSetGrid.polynomial G from IndependentSetGrid.project_padded_polynomial G t]
  rw [show project q (IndependentSetGrid.polynomial G) = _ from project_numbered_polynomial _ _]
  exact IndependentSetCubic.project_polynomial l r

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.IndependentSetCompleteGraphs
section
/-! # Bipartite subcubic projections for finite tables and Hamiltonian cycle -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph
open scoped Classical BigOperators
noncomputable section

/-- Every finite table of signed, weighted local choices projects from a bipartite
subcubic independent-set polynomial at each sufficiently large size. -/
theorem exists_gridProjection_of_choices {R σ I : Type*} [CommRing R] {A : I → Type*}
    [Fintype I] [∀ i, Fintype (A i)] (conflict : Sigma A → Sigma A → Prop)
    (w : Sigma A → ProjectionAtom R σ) {N : ℕ}
    (hN : Fintype.card (Sigma A) + Fintype.card I +
      25 * (Fintype.card (Sigma A)^2 + Fintype.card (Sigma A)) ≤ N) :
    Nonempty (GridProjection R σ (∑ s : ∀ i, A i, if compatibleSelector conflict s then
      ∏ i, atomPolynomial (w ⟨i,s i⟩) else 0) N) := by
  have hsize : Fintype.card (ChoiceVertex A) + 25 * Fintype.card (ChoiceEdge conflict) ≤ N := by
    rw [choice_vertex_card]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left 25 (choice_edge_card_le conflict)) _).trans hN
  obtain ⟨G⟩ := exists_gridProjection_of_polynomial (R := R) (choiceLeft conflict) (choiceRight conflict) hsize
  rw [← choice_projection conflict w]
  exact ⟨G.project (markedProjection w)⟩

/-- The ordinary directed Hamiltonian-cycle polynomial projects from a
bipartite subcubic independent-set polynomial at every size above this bound. -/
theorem exists_gridProjection_of_hamiltonian (R : Type*) [CommRing R] {m N : ℕ}
    (hm : 2 ≤ m) (hN : m^3 + m + 25 * (m^6 + m^3) ≤ N) :
    Nonempty (GridProjection R (Fin m × Fin m) (hamiltonianCyclePolynomial R m) N) := by
  let : NeZero m := ⟨by omega⟩
  have hsize : Fintype.card (TourVertex m) + 25 * Fintype.card (TourEdge m) ≤ N :=
    (Nat.add_le_add (tour_vertex_card_le m) (Nat.mul_le_mul_left 25 (tour_edge_card_le m))).trans hN
  obtain ⟨G⟩ := exists_gridProjection_of_polynomial (R := R) (tourLeft m) (tourRight m) hsize
  rw [← tour_projection R hm]
  exact ⟨G.project (tourProjection R m)⟩

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0058x1
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.Book.BookTangent
section
/-!
# Tangent distances from an isometric patch to an ambient geodesic

At a point where the distance to a fixed ambient point is differentiable in
flat coordinates, its gradient determines the distances between the rescaled
flat and the rescaled geodesic toward that point. This proves the limit in
`eq:book-tangent` using squared-distance comparison at the two opposite
directions of the flat.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Book

open Filter Set HyperbolicObstruction
open scoped Topology RealInnerProductSpace

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The derivative of the squared distance along a line, in difference quotient form. -/
private theorem sq_slope {f : E → ℝ} {y g : E} (hg : HasGradientAt f g y) (w : E) :
    Tendsto (fun h : ℝ ↦ (f (y + h • w) ^ 2 - f y ^ 2) / h)
      (𝓝[>] 0) (𝓝 (2 * f y * ⟪g, w⟫)) := by
  have hline : HasDerivAt (fun h : ℝ ↦ y + h • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have hf := hg.hasFDerivAt
  have hcomp : HasDerivAt (fun h : ℝ ↦ f (y + h • w)) ⟪g,w⟫ 0 := by
    exact (show HasFDerivAt f (InnerProductSpace.toDual ℝ E g) (y + (0 : ℝ) • w) by
      simpa using hf).comp_hasDerivAt 0 hline
  simpa [div_eq_inv_mul, mul_assoc] using (hcomp.pow 2).tendsto_slope_zero_right

/-- For `h ↓ 0`, the square of the rescaled distance from the point at
fraction `hM` on the geodesic to the point with flat coordinates `y + hv`
converges to the polarized Euclidean expression in `eq:book-tangent`. -/
theorem tendsto_tangent_dist_sq (hX : CATZero X) {U : Set E} {φ : E → X}
    (hφ : ∀ u ∈ U, ∀ z ∈ U, dist (φ u) (φ z) = dist u z)
    {y g : E} (hy : U ∈ 𝓝 y) (x : X)
    (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y) (v : E) {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun h : ℝ ↦ (dist (CATZero.segment hX (φ y) x (h * M))
      (φ (y + h • v)) / h) ^ 2) (𝓝[>] 0)
      (𝓝 (M ^ 2 * dist (φ y) x ^ 2 + ‖v‖ ^ 2 + 2 * M * dist (φ y) x * ⟪g, v⟫)) := by
  let f (z : E) := dist (φ z) x
  let P (h : ℝ) := CATZero.segment hX (φ y) x (h * M)
  let Z (w : E) (h : ℝ) := φ (y + h • w)
  let A (w : E) (h : ℝ) := (dist (P h) (Z w h) / h) ^ 2
  let B (w : E) (h : ℝ) := M ^ 2 * f y ^ 2 + (1 - h * M) * ‖w‖ ^ 2 +
    M * ((f (y + h • w) ^ 2 - f y ^ 2) / h)
  let L (w : E) := M ^ 2 * f y ^ 2 + ‖w‖ ^ 2 + 2 * M * f y * ⟪g,w⟫
  change Tendsto (A v) _ (𝓝 (L v))
  have hzero : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hscale : Tendsto (fun h : ℝ ↦ h * M) (𝓝[>] 0) (𝓝 0) := by
    simpa using hzero.mul_const M
  have hpar : ∀ᶠ h : ℝ in 𝓝[>] 0, h * M ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, hscale.eventually_lt_const zero_lt_one]
      with h hh h₁
    exact ⟨mul_nonneg (le_of_lt hh) hM, h₁.le⟩
  have hin (w : E) : ∀ᶠ h : ℝ in 𝓝[>] 0, y + h • w ∈ U := by
    have hlim : Tendsto (fun h : ℝ ↦ y + h • w) (𝓝[>] 0) (𝓝 y) := by
      simpa using (hzero.smul_const w).const_add y
    exact hlim hy
  have hdist (w : E) : ∀ᶠ h : ℝ in 𝓝[>] 0, dist (Z w h) (φ y) = h * ‖w‖ := by
    filter_upwards [hin w, self_mem_nhdsWithin] with h hin' hh
    dsimp only [Z]
    rw [hφ _ hin' y (mem_of_mem_nhds hy), dist_eq_norm]
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < h from hh)]
  have hupper (w : E) : ∀ᶠ h : ℝ in 𝓝[>] 0, A w h ≤ B w h := by
    filter_upwards [hpar, hdist w, self_mem_nhdsWithin] with h hp hd hh
    have hc := CATZero.segment_cn hX (φ y) x (Z w h) hp
    rw [hd, dist_comm (Z w h)] at hc
    change dist (P h) (Z w h) ^ 2 ≤ _ at hc
    change (dist (P h) (Z w h) / h) ^ 2 ≤ _
    dsimp only [B, f]
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos (show 0 < h from hh))]
    calc
      _ ≤ _ := hc
      _ = _ := by dsimp only [Z]; field_simp [(show 0 < h from hh).ne']; ring
  have hB (w : E) : Tendsto (B w) (𝓝[>] 0) (𝓝 (L w)) := by
    have hs := (sq_slope hg w).const_mul M
    have hl := (tendsto_const_nhds (x := M ^ 2 * f y ^ 2)).add
      (((tendsto_const_nhds (x := 1)).sub hscale).mul_const (‖w‖ ^ 2))
    convert! hl.add hs using 2
    dsimp [L, f]
    ring
  let D := M ^ 2 * f y ^ 2 + ‖v‖ ^ 2
  have hpair : ∀ᶠ h : ℝ in 𝓝[>] 0, 2 * D ≤ A v h + A (-v) h := by
    filter_upwards [hin v, hin (-v), hdist v, hdist (-v), hpar, self_mem_nhdsWithin]
      with h hv hn hd hd' hp hh
    have hh' : 0 < h := hh
    have hdiff : y + h • v - (y + h • -v) = (2 * h) • v := by
      rw [smul_neg, two_mul, add_smul]; abel
    have hspan : dist (Z v h) (Z (-v) h) = 2 * h * ‖v‖ := by
      dsimp only [Z]
      rw [hφ _ hv _ hn, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    rw [norm_neg] at hd'
    have hc := CATZero.cn_of_dist hX (x := Z v h) (y := Z (-v) h)
      (p := φ y) (P h) (t := 1 / 2) (by norm_num)
      (by rw [hd, hspan]; ring) (by rw [dist_comm, hd', hspan]; ring)
    rw [dist_comm (P h) (φ y), CATZero.segment_left hX (φ y) x hp, hspan] at hc
    dsimp only [D, A, f]
    rw [div_pow, div_pow, ← add_div, le_div_iff₀ (sq_pos_of_pos hh')]
    linarith only [hc]
  have hlower : ∀ᶠ h : ℝ in 𝓝[>] 0, 2 * D - B (-v) h ≤ A v h := by
    filter_upwards [hpair, hupper (-v)] with h hp hu
    linarith
  have hlowlim : Tendsto (fun h ↦ 2 * D - B (-v) h) (𝓝[>] 0) (𝓝 (L v)) := by
    have heq : 2 * D - L (-v) = L v := by
      dsimp [D, L]
      rw [norm_neg, inner_neg_right]
      ring
    rw [← heq]
    exact tendsto_const_nhds.sub (hB (-v))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowlim (hB v) hlower (hupper v)

/-- Rescaled distances converge to the actual Euclidean distance between the
lifted direction and the horizontal test point. -/
theorem tendsto_tangent_dist (hX : CATZero X) {U : Set E} {φ : E → X}
    (hφ : ∀ u ∈ U, ∀ z ∈ U, dist (φ u) (φ z) = dist u z)
    {y g : E} (hy : U ∈ 𝓝 y) (x : X)
    (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y) (v : E) {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun h : ℝ ↦ dist (CATZero.segment hX (φ y) x (h * M)) (φ (y + h • v)) / h)
      (𝓝[>] 0) (𝓝 (dist (M • liftedDirection g (dist (φ y) x)) (horizontal v))) := by
  have hlip : LipschitzOnWith 1 (fun u ↦ dist (φ u) x) U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu z hz
    simpa [hφ u hu z hz] using dist_dist_dist_le_left (φ u) (φ z) x
  have hgnorm : ‖g‖ ≤ 1 := by simpa using hg.hasFDerivAt.le_of_lipschitzOn hy hlip
  have hs := tendsto_tangent_dist_sq hX hφ hy x hg v hM
  rw [← liftedDirection_dist_sq _ _ _ _ hgnorm] at hs
  have hr := hs.sqrt
  rw [Real.sqrt_sq dist_nonneg] at hr
  apply hr.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact Real.sqrt_sq (div_nonneg dist_nonneg (le_of_lt hh))

end Book

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookComparison
section
/-! # Equivalent CAT(0) comparisons for the metric ultralimits and the Euclidean pages -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction SharpIntegralFillings

variable {X : Type*} [MetricSpace X]

/-- Squared-distance convexity along geodesics implies the full comparison
between points on two sides of a triangle. -/
theorem isCAT0_of_catZero (h : CATZero X) : IsCAT0 X := by
  refine ⟨CATZero.segment h, fun x y ↦ ⟨(CATZero.segment_spec h x y).1,
    (CATZero.segment_spec h x y).2.1⟩, fun x y s t hs ht ↦
      (CATZero.segment_spec h x y).2.2 s hs t ht, ?_⟩
  intro o x y s t hs ht
  have h₁ := CATZero.segment_cn h o x (CATZero.segment h o y t) hs
  have h₂ := CATZero.segment_cn h o y x ht
  rw [dist_comm (CATZero.segment h o y t) (CATZero.segment h o x s),
    dist_comm (CATZero.segment h o y t) o, CATZero.segment_left h o y ht,
    dist_comm (CATZero.segment h o y t) x] at h₁
  rw [dist_comm x o] at h₂
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hs.1]

/-- The triangle comparison implies the selected geodesic's squared-distance
inequality, by using the endpoint of the second side. -/
theorem catZero_of_isCAT0 (h : IsCAT0 X) : CATZero X := by
  obtain ⟨γ, hend, hdist, hcmp⟩ := h
  intro o x
  refine ⟨γ o x, ⟨(hend o x).1, (hend o x).2, fun s hs t ht ↦ hdist o x s t hs ht⟩, ?_⟩
  intro z t ht
  have h := hcmp o x z t 1 ht (by norm_num)
  rw [(hend o z).2, dist_comm (γ o x t) z, dist_comm o z, dist_comm x z] at h
  linarith only [h]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookCAT0
section
/-!
# Geodesic uniqueness and squared-distance convexity on the doubled cubes

We use the repository's metric triangle-comparison formulation of CAT(0).
Its squared-distance inequality yields the midpoint identification and the
agreement on the inner cube used in the proof of the book theorem.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set SharpIntegralFillings

variable {X : Type*} [MetricSpace X]

/-- A point at prescribed complementary fractions of the endpoint distance
coincides with the comparison geodesic at the same parameter. -/
theorem cat0_eq_fraction_point
    {γ : X → X → ℝ → X}
    (hγ : ∀ a b q t, t ∈ Icc (0 : ℝ) 1 → dist (γ a b t) q ^ 2 ≤
      (1 - t) * dist a q ^ 2 + t * dist b q ^ 2 - t * (1 - t) * dist a b ^ 2)
    {a b q : X} {t : ℝ} (ht : t ∈ Icc 0 1)
    (ha : dist a q = t * dist a b) (hb : dist b q = (1 - t) * dist a b) :
    γ a b t = q := by
  have h := hγ a b q t ht
  rw [ha, hb] at h
  ring_nf at h
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := γ a b t) (y := q)])

/-- The auxiliary site between the center and an outer corner is their unique
midpoint as soon as both wire distances are bounded by half the total. -/
theorem cat0_auxiliary_midpoint (hX : IsCAT0 X) {a b q : X} {r : ℝ}
    (hab : dist a b = 2 * r) (ha : dist a q ≤ r) (hb : dist b q ≤ r) :
    dist a q = r ∧ dist b q = r ∧
      ∀ p, dist a p ≤ r → dist b p ≤ r → p = q := by
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  have mid {p : X} (h₁ : dist a p ≤ r) (h₂ : dist b p ≤ r) :
      dist a p = r ∧ dist b p = r := by
    have h := dist_triangle a p b
    rw [dist_comm p b, hab] at h
    constructor <;> linarith
  obtain ⟨ha', hb'⟩ := mid ha hb
  refine ⟨ha', hb', fun p hp₁ hp₂ ↦ ?_⟩
  obtain ⟨hp₁', hp₂'⟩ := mid hp₁ hp₂
  have hq := cat0_eq_fraction_point hγ (a := a) (b := b) (q := q) (t := 1 / 2) (by norm_num)
    (by rw [ha', hab]; ring) (by rw [hb', hab]; ring)
  have hp := cat0_eq_fraction_point hγ (a := a) (b := b) (q := p) (t := 1 / 2) (by norm_num)
    (by rw [hp₁', hab]; ring) (by rw [hp₂', hab]; ring)
  exact hp.symm.trans hq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Set E} {f g : E → X}

/-- The image of a Euclidean line segment in a convex isometric patch follows
the comparison geodesic in the ambient CAT(0) space. -/
private theorem map_lineMap_eq_fraction
    {γ : X → X → ℝ → X}
    (hγ : ∀ a b q t, t ∈ Icc (0 : ℝ) 1 → dist (γ a b t) q ^ 2 ≤
      (1 - t) * dist a q ^ 2 + t * dist b q ^ 2 - t * (1 - t) * dist a b ^ 2)
    (hc : Convex ℝ C) (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) {t : ℝ} (ht : t ∈ Icc 0 1) :
    γ (f x) (f y) t = f (AffineMap.lineMap x y t) := by
  have hz := hc.lineMap_mem hx hy ht
  apply cat0_eq_fraction_point hγ ht
  · rw [hf x hx _ hz, hf x hx _ hy, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht.1]
  · rw [hf y hy _ hz, hf x hx _ hy, dist_right_lineMap, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]

/-- Isometric embeddings of a convex Euclidean patch into the same CAT(0)
space agree on the convex hull of any sites at which they agree. -/
theorem cat0_patch_eqOn_convexHull (hX : IsCAT0 X) (hc : Convex ℝ C)
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y)
    (hg : ∀ x ∈ C, ∀ y ∈ C, dist (g x) (g y) = dist x y)
    {V : Set E} (hVC : V ⊆ C) (hfg : V.EqOn f g) : (convexHull ℝ V).EqOn f g := by
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  have hconv : Convex ℝ {x : E | x ∈ C ∧ f x = g x} := by
    intro x hx y hy a b ha hb hab
    have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have heq := map_lineMap_eq_fraction hγ hc hf hx.1 hy.1 ht
    rw [hx.2, hy.2, map_lineMap_eq_fraction hγ hc hg hx.1 hy.1 ht] at heq
    refine ⟨hc hx.1 hy.1 ha hb hab, ?_⟩
    simpa only [AffineMap.lineMap_apply_module, show 1 - b = a by linarith] using heq.symm
  have hV : V ⊆ {x : E | x ∈ C ∧ f x = g x} := fun v hv ↦ ⟨hVC hv, hfg hv⟩
  exact fun _ hx ↦ (convexHull_min hV hconv hx).2

/-- On a convex isometric patch, the squared distance to any ambient point
is strongly convex with parameter two. -/
theorem cat0_patch_strongConvexOn_dist_sq (hX : IsCAT0 X) (hc : Convex ℝ C)
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y) (q : X) :
    StrongConvexOn C 2 (fun x ↦ dist (f x) q ^ 2) := by
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have h := hγ (f x) (f y) q b ht
  rw [map_lineMap_eq_fraction hγ hc hf hx hy ht, AffineMap.lineMap_apply_module,
    show 1 - b = a by linarith, hf x hx y hy, dist_eq_norm] at h
  simpa [mul_comm b a] using h

omit [NormedSpace ℝ E] in
/-- Distance to a fixed point is 1-Lipschitz on an isometric patch. -/
theorem patch_lipschitzOn_dist
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y) (q : X) :
    LipschitzOnWith 1 (fun x ↦ dist (f x) q) C := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simpa [hf _ hx _ hy] using dist_dist_dist_le_left (f x) (f y) q

/-- Distance to a fixed point is convex on a Euclidean patch in a CAT(0) space. -/
theorem cat0_patch_convexOn_dist (hX : IsCAT0 X) (hc : Convex ℝ C)
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y) (q : X) :
    ConvexOn ℝ C (fun x ↦ dist (f x) q) := by
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  have hstrong := (cat0_patch_strongConvexOn_dist_sq hX hc hf q).2 hx hy ha hb hab
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self, one_mul,
    smul_eq_mul] at hstrong
  have hd := abs_dist_sub_le (f x) (f y) q
  rw [hf _ hx _ hy, dist_eq_norm] at hd
  have hsquare := (sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2)
  have hprod := mul_le_mul_of_nonneg_left hsquare (mul_nonneg ha hb)
  simp only [smul_eq_mul]
  refine (sq_le_sq₀ dist_nonneg
    (add_nonneg (mul_nonneg ha dist_nonneg) (mul_nonneg hb dist_nonneg))).mp ?_
  apply hstrong.trans
  calc
    _ ≤ a * dist (f x) q ^ 2 + b * dist (f y) q ^ 2 -
        a * b * (dist (f x) q - dist (f y) q) ^ 2 := by linarith
    _ = _ := by rw [show a = 1 - b by linarith]; ring

section Cubes

variable {ι : Type*} [Fintype ι]

/-- The finite family of corners of the cube of half-side length `a`. -/
noncomputable def coordinateCubeCorners (ι : Type*) [Fintype ι] (a : ℝ) :
    Finset (EuclideanSpace ℝ ι) := by
  classical
  exact (Fintype.piFinset fun _ : ι ↦ ({-a, a} : Finset ℝ)).map
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toEmbedding

/-- Each coordinate interval is the segment between its endpoints, so the
coordinate cube is the convex hull of the finite family of sign choices. -/
theorem convexHull_coordinateCubeCorners {a : ℝ} (ha : 0 ≤ a) :
    convexHull ℝ (coordinateCubeCorners ι a : Set (EuclideanSpace ℝ ι)) =
      coordinateCube ι a := by
  classical
  let e := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  rw [coordinateCubeCorners, Finset.coe_map, Fintype.coe_piFinset]
  change convexHull ℝ (e.toLinearMap '' _) = _
  rw [← e.toLinearMap.image_convexHull, convexHull_pi]
  simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_Icc (by linarith : -a ≤ a)]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    exact hy j (mem_univ j)
  · intro hx
    exact ⟨WithLp.ofLp x, fun j _ ↦ hx j, rfl⟩

theorem convex_coordinateCube {a : ℝ} (ha : 0 ≤ a) : Convex ℝ (coordinateCube ι a) := by
  rw [← convexHull_coordinateCubeCorners ha]
  exact convex_convexHull _ _

/-- Agreement at the inner corners forces agreement at every point of the
inner cube for two isometries on the doubled cube in the same CAT(0) space. -/
theorem cat0_doubled_charts_agree (hX : IsCAT0 X) {f g : EuclideanSpace ℝ ι → X}
    (hf : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (f x) (f y) = dist x y)
    (hg : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (g x) (g y) = dist x y)
    (hfg : (coordinateCubeCorners ι 1 : Set (EuclideanSpace ℝ ι)).EqOn f g) :
    (coordinateCube ι 1).EqOn f g := by
  have hcorners : (coordinateCubeCorners ι 1 : Set (EuclideanSpace ℝ ι)) ⊆ coordinateCube ι 1 := by
    rw [← convexHull_coordinateCubeCorners (by norm_num : (0 : ℝ) ≤ 1)]
    exact subset_convexHull _ _
  have hinner : coordinateCube ι 1 ⊆ coordinateCube ι 2 :=
    coordinateCube_one_subset_interior_two.trans interior_subset
  rw [← convexHull_coordinateCubeCorners (by norm_num : (0 : ℝ) ≤ 1)]
  exact cat0_patch_eqOn_convexHull hX (convex_coordinateCube (by norm_num)) hf hg
    (hcorners.trans hinner) hfg

/-- In the doubled-grid construction each auxiliary corner has wire distances
at most `‖z‖` to the center and to both outer copies of `2z`. These wire bounds
alone identify the two embeddings on the entire inner cube. -/
theorem cat0_doubled_charts_agree_of_auxiliaries (hX : IsCAT0 X)
    {f g : EuclideanSpace ℝ ι → X}
    (hf : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (f x) (f y) = dist x y)
    (hg : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (g x) (g y) = dist x y)
    (hc : f 0 = g 0)
    (ho : ∀ z ∈ coordinateCubeCorners ι 1, ∃ o : X, dist (f 0) o ≤ ‖z‖ ∧
      dist (f ((2 : ℝ) • z)) o ≤ ‖z‖ ∧ dist (g ((2 : ℝ) • z)) o ≤ ‖z‖) :
    (coordinateCube ι 1).EqOn f g := by
  apply cat0_doubled_charts_agree hX hf hg
  intro z hz
  have hz₁ : z ∈ coordinateCube ι 1 := by
    rw [← convexHull_coordinateCubeCorners (zero_le_one' ℝ)]
    exact subset_convexHull _ _ hz
  have hz₂ := interior_subset (coordinateCube_one_subset_interior_two hz₁)
  have h0 : (0 : EuclideanSpace ℝ ι) ∈ coordinateCube ι 2 := fun _ ↦ by constructor <;> norm_num
  have h2z : (2 : ℝ) • z ∈ coordinateCube ι 2 := by
    intro j
    change -2 ≤ 2 * z j ∧ 2 * z j ≤ 2
    exact ⟨by linarith [(hz₁ j).1], by linarith [(hz₁ j).2]⟩
  obtain ⟨o, hcenter, hfo, hgo⟩ := ho z hz
  have identify {k : EuclideanSpace ℝ ι → X}
      (hk : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (k x) (k y) = dist x y)
      (hko : dist (k 0) o ≤ ‖z‖) (hzo : dist (k ((2 : ℝ) • z)) o ≤ ‖z‖) : k z = o := by
    apply (cat0_auxiliary_midpoint hX (a := k 0) (b := k ((2 : ℝ) • z))
      (by rw [hk _ h0 _ h2z, dist_zero_left, norm_smul]; norm_num) hko hzo).2.2
    · rw [hk _ h0 _ hz₂, dist_zero_left]
    · rw [hk _ h2z _ hz₂, dist_eq_norm, two_smul, add_sub_cancel_right]
  exact (identify hf hcenter hfo).trans (identify hg (hc ▸ hcenter) hgo).symm

end Cubes

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookFlat
section
/-!
# Distances to the base of the Euclidean tangent hull

If an apex has the distances of a Euclidean model point to an entire flat in
a CAT(0) space, the same is true along every ruling from the apex to the flat.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set SharpIntegralFillings
open scoped RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]

/-- The squared distance to a point along an affine segment in a real inner product space. -/
theorem euclidean_dist_lineMap_sq (a v w : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (AffineMap.lineMap a v t) w ^ 2 =
      (1 - t) * dist a w ^ 2 + t * dist v w ^ 2 - t * (1 - t) * dist a v ^ 2 := by
  simp only [dist_eq_norm, AffineMap.lineMap_apply_module]
  rw [show (1 - t) • a + t • v - w = (1 - t) • (a - w) + t • (v - w) by module,
    show a - v = (a - w) - (v - w) by abel, norm_add_sq_real, norm_sub_sq_real (a - w),
    norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
  ring

/-- For an isometrically embedded entire flat and an apex with the Euclidean
squared distances to that flat, every point on an apex-to-base segment has the
Euclidean squared distances to the flat. The model apex has foot `a` and altitude `H`. -/
theorem cat0_segment_dist_flat_sq (hX : IsCAT0 X) {g : E → X} (hg : Isometry g)
    {b P : X} {a v : E} {H t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hb : ∀ w, dist b (g w) ^ 2 = dist a w ^ 2 + H ^ 2)
    (hPb : dist b P = t * dist b (g v)) (hPv : dist (g v) P = (1 - t) * dist b (g v))
    (w : E) : dist P (g w) ^ 2 = dist (AffineMap.lineMap a v t) w ^ 2 + ((1 - t) * H) ^ 2 := by
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  have hP := cat0_eq_fraction_point hγ ht hPb hPv
  let c := AffineMap.lineMap a v t
  let F := fun z ↦ dist (g z) P ^ 2 - ‖z - c‖ ^ 2
  have major (z : E) : F z ≤ ((1 - t) * H) ^ 2 := by
    have h := hγ b (g v) (g z) t ht
    rw [hP, hb z, hb v, hg.dist_eq] at h
    dsimp only [F, c]
    rw [← dist_eq_norm, dist_comm z, euclidean_dist_lineMap_sq _ _ _ ht, dist_comm (g z) P]
    linarith
  have touch : F v = ((1 - t) * H) ^ 2 := by
    dsimp only [F, c]
    rw [hPv, mul_pow, hb v, ← dist_eq_norm, dist_right_lineMap,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    ring
  have hc : ConvexOn ℝ univ F := convexOn_sq_distance_sub_norm_sq
    (cat0_patch_strongConvexOn_dist_sq hX (convex_univ) (fun x _ y _ ↦ hg.dist_eq x y) P) c
  have lower : ((1 - t) * H) ^ 2 ≤ F w := by
    let z := v + (v - w)
    have hm := hc.2 (mem_univ w) (mem_univ z) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
    have hv : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • z = v := by dsimp only [z]; module
    rw [hv, touch] at hm
    simp only [smul_eq_mul] at hm
    linarith [major z]
  have heq := le_antisymm (major w) lower
  dsimp only [F, c] at heq
  rw [← dist_eq_norm, dist_comm w, dist_comm (g w) P] at heq
  linarith

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CubeGrid
section
/-! # Finite approximations to the doubled coordinate cube

At every mesh size one can retain the center and all the doubled corners.
Chosen grid approximations of cube points converge as the mesh goes to zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set Metric
open scoped Topology

section

variable {ι : Type*} [Fintype ι]

theorem exists_cubeGrid (ι : Type*) [Fintype ι] (n : ℕ) :
    ∃ s : Finset (EuclideanSpace ℝ ι),
      (s : Set _) ⊆ coordinateCube ι 2 ∧ 0 ∈ s ∧
      (∀ z ∈ coordinateCubeCorners ι 1, (2 : ℝ) • z ∈ s) ∧
      ∀ x ∈ coordinateCube ι 2, ∃ y ∈ s, dist x y < 1 / ((n : ℝ) + 1) := by
  classical
  obtain ⟨t, hsub, hfin, hcov⟩ :=
    (isCompact_coordinateCube (ι := ι) 2).finite_cover_balls
      (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  let corners := (coordinateCubeCorners ι 1).image (fun z ↦ (2 : ℝ) • z)
  have hcsub : (coordinateCubeCorners ι 1 : Set _) ⊆ coordinateCube ι 1 := by
    rw [← convexHull_coordinateCubeCorners (by norm_num : 0 ≤ (1 : ℝ))]
    exact subset_convexHull _ _
  refine ⟨insert 0 (corners ∪ hfin.toFinset), ?_, Finset.mem_insert_self .., ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · intro i
      norm_num
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_image.mp h with ⟨z, hz, rfl⟩
      intro i
      have hi := hcsub hz i
      change -2 ≤ 2 * z i ∧ 2 * z i ≤ 2
      constructor <;> linarith [hi.1, hi.2]
    · exact hsub (hfin.mem_toFinset.mp h)
  · intro z hz
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
  · intro x hx
    obtain ⟨y, hy, he⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hy)), he⟩

/-- A finite mesh of the doubled coordinate cube, including its center and doubled corners. -/
noncomputable def cubeGrid (ι : Type*) [Fintype ι] (n : ℕ) : Finset (EuclideanSpace ℝ ι) :=
  (exists_cubeGrid ι n).choose

theorem cubeGrid_subset (ι : Type*) [Fintype ι] (n : ℕ) :
    (cubeGrid ι n : Set _) ⊆ coordinateCube ι 2 :=
  (exists_cubeGrid ι n).choose_spec.1

theorem zero_mem_cubeGrid (ι : Type*) [Fintype ι] (n : ℕ) :
    0 ∈ cubeGrid ι n :=
  (exists_cubeGrid ι n).choose_spec.2.1

theorem double_corner_mem_cubeGrid (n : ℕ) {z : EuclideanSpace ℝ ι}
    (hz : z ∈ coordinateCubeCorners ι 1) : (2 : ℝ) • z ∈ cubeGrid ι n :=
  (exists_cubeGrid ι n).choose_spec.2.2.1 z hz

theorem exists_gridPoint (n : ℕ) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ coordinateCube ι 2) :
    ∃ y ∈ cubeGrid ι n, dist x y < 1 / ((n : ℝ) + 1) :=
  (exists_cubeGrid ι n).choose_spec.2.2.2 x hx

/-- Choose a nearby grid point for each point of the cube, fixing all grid points. -/
noncomputable def gridPoint (n : ℕ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := by
  classical
  exact if x ∈ cubeGrid ι n then x else
    if hx : x ∈ coordinateCube ι 2 then (exists_gridPoint n hx).choose else 0

theorem gridPoint_eq_of_mem {n : ℕ} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ cubeGrid ι n) : gridPoint n x = x := by
  classical
  simp [gridPoint, hx]

theorem gridPoint_mem (n : ℕ) (x : EuclideanSpace ℝ ι) :
    gridPoint n x ∈ cubeGrid ι n := by
  classical
  by_cases hx : x ∈ cubeGrid ι n
  · rwa [gridPoint_eq_of_mem hx]
  by_cases hc : x ∈ coordinateCube ι 2
  · simpa [gridPoint, hx, hc] using (exists_gridPoint n hc).choose_spec.1
  · simpa [gridPoint, hx, hc] using zero_mem_cubeGrid ι n

theorem dist_gridPoint_lt (n : ℕ) {x : EuclideanSpace ℝ ι} (hx : x ∈ coordinateCube ι 2) :
    dist (gridPoint n x) x < 1 / ((n : ℝ) + 1) := by
  classical
  by_cases h : x ∈ cubeGrid ι n
  · rw [gridPoint_eq_of_mem h, dist_self]
    positivity
  · simpa [dist_comm x, gridPoint, h, hx] using (exists_gridPoint n hx).choose_spec.2

theorem tendsto_gridPoint {x : EuclideanSpace ℝ ι} (hx : x ∈ coordinateCube ι 2) :
    Tendsto (fun n ↦ gridPoint n x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε
  exact h.mono fun n hn ↦ (dist_gridPoint_lt n hx).trans hn

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FacetChart
section
/-! # Cross distances in the doubled Euclidean cubes

The normal-cone comparison is needed only at interior differentiability
points above the facet, for feet in the relative interior and positive
heights. The lower bound then extends to the entire closed slab.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SharpIntegralFillings Book MeasureTheory Filter Set
open scoped InnerProductSpace Topology

section

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
variable [MeasurableSpace (LiftSphere (EuclideanSpace ℝ ι))] [BorelSpace (LiftSphere (EuclideanSpace ℝ ι))]

/-- The sphere integral comparison of the outward-increment argument, stated
in the coordinates of the doubled cube. Here `f` measures the distance to a
fixed point on the other page. -/
def FacetOutwardComparison (σ : Measure (LiftSphere (EuclideanSpace ℝ ι))) (i : ι) (f : (EuclideanSpace ℝ ι) → ℝ) : Prop :=
  ∀ y ∈ interior (coordinateCube ι 2), 1 < y i → 0 < f y → DifferentiableAt ℝ f y →
    ∫ n in normalCone (coordinateCube ι 1) y, outwardWeight (EuclideanSpace.single i 1) n ∂σ ≤
    ∫ n in normalCone (coordinateCube ι 1) y ∩
      {n | ⟪(n : Lift (EuclideanSpace ℝ ι)), liftedDirection (gradient f y) (f y)⟫_ℝ ≤ 0},
      outwardWeight (EuclideanSpace.single i 1) n ∂σ

variable (σ : Measure (LiftSphere (EuclideanSpace ℝ ι))) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    {b c : (EuclideanSpace ℝ ι) → X} {i : ι}

private theorem chart_lower_at_interior_foot (hX : IsCAT0 X)
    (hb : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube ι 1).EqOn b c) {p : (EuclideanSpace ℝ ι)} (hp : p ∈ upperUnitCubeFacet i)
    (hint : ∀ j, j ≠ i → p j ∈ Ioo (-1 : ℝ) 1) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hcmp : FacetOutwardComparison σ i (fun w ↦ dist (c w) (b (p + r • EuclideanSpace.single i 1))))
    {z : (EuclideanSpace ℝ ι)} (hz : z ∈ coordinateCube ι 2) :
    r ^ 2 + 2 * r * ⟪EuclideanSpace.single i 1, z - p⟫_ℝ + ‖z - p‖ ^ 2 ≤
      dist (c z) (b (p + r • EuclideanSpace.single i 1)) ^ 2 := by
  let e := EuclideanSpace.single i (1 : ℝ)
  let x := b (p + r • e)
  have hip : p ∈ interior (coordinateCube ι 2) := coordinateCube_one_subset_interior_two hp.1
  have hsub : coordinateCube ι 1 ⊆ coordinateCube ι 2 :=
    coordinateCube_one_subset_interior_two.trans interior_subset
  have ht := outward_tip_mem_coordinateCube_two hp (r := r) ⟨hr.le, hr₁⟩
  have he : ‖e‖ = 1 := by simp [e]
  have hface (w : (EuclideanSpace ℝ ι)) (hw : w ∈ upperUnitCubeFacet i) :
      dist (c w) x = ‖w - (p + r • e)‖ := by
    rw [← hbc hw.1, show x = b (p + r • e) from rfl, hb _ (hsub hw.1) _ ht, dist_eq_norm]
  have hfp : dist (c p) x = r := by
    rw [hface p hp, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, norm_smul, he,
      Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have hcv := convex_coordinateCube (ι := ι) (by norm_num : 0 ≤ (2 : ℝ))
  apply facet_sq_distance_of_outward_integral σ (patch_lipschitzOn_dist hc x)
    (cat0_patch_convexOn_dist hX hcv hc x) (cat0_patch_strongConvexOn_dist_sq hX hcv hc x)
    hip hr hfp he (isCompact_coordinateCube 1) _ _ (eventually_tangent_line_facet_distance
      hsub hp.2 hint hface) hz
  · intro w hw
    simpa [e, EuclideanSpace.inner_single_left, PiLp.sub_apply, hp.2] using
      sub_nonpos.mpr (hw i).2
  · intro y hy hout hpos hd
    apply hcmp y hy _ hpos hd
    simpa [e, EuclideanSpace.inner_single_right, PiLp.sub_apply, hp.2] using hout

/-- Equation (book-cross-distance) for two doubled charts in a CAT(0) space
agreeing on the inner cube. The comparison of normal-cone integrals is required
only for positive heights and relative interior feet. -/
theorem chart_sq_cross_distance_lower_bound (hX : IsCAT0 X)
    (hb : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube ι 1).EqOn b c)
    (hcmp : ∀ p ∈ upperUnitCubeFacet i, (∀ j, j ≠ i → p j ∈ Ioo (-1 : ℝ) 1) →
      ∀ r ∈ Ioc (0 : ℝ) 1, FacetOutwardComparison σ i
        (fun w ↦ dist (c w) (b (p + r • EuclideanSpace.single i 1))))
    {p : (EuclideanSpace ℝ ι)} (hp : p ∈ upperUnitCubeFacet i) {r : ℝ} (hr : r ∈ Icc 0 1)
    {z : (EuclideanSpace ℝ ι)} (hz : z ∈ coordinateCube ι 2) :
    r ^ 2 + 2 * r * ⟪EuclideanSpace.single i 1, z - p⟫_ℝ + ‖z - p‖ ^ 2 ≤
      dist (c z) (b (p + r • EuclideanSpace.single i 1)) ^ 2 := by
  rcases hr.1.eq_or_lt with hzero | hpos
  · subst r
    simp [hbc hp.1, hc _ hz _ (interior_subset (coordinateCube_one_subset_interior_two hp.1)),
      dist_eq_norm]
  let e := EuclideanSpace.single i (1 : ℝ)
  obtain ⟨u, hu, hui⟩ := exists_seq_in_facet_relative_interior hp
  have hbLip : LipschitzOnWith 1 b (coordinateCube ι 2) :=
    lipschitzOnWith_iff_dist_le_mul.mpr (fun _ hx _ hy ↦ by simp [hb _ hx _ hy])
  have htip : Tendsto (fun n ↦ b (u n + r • e)) atTop (𝓝 (b (p + r • e))) := by
    apply (hbLip.continuousOn _ (outward_tip_mem_coordinateCube_two hp hr)).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨hu.add tendsto_const_nhds, Eventually.of_forall
      (fun n ↦ outward_tip_mem_coordinateCube_two (hui n).1 hr)⟩
  have hzsub : Tendsto (fun n ↦ z - u n) atTop (𝓝 (z - p)) := tendsto_const_nhds.sub hu
  exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds.add
    (tendsto_const_nhds.mul (tendsto_const_nhds.inner hzsub))).add (hzsub.norm.pow 2))
    ((tendsto_const_nhds.dist htip).pow 2)
    (fun n ↦ chart_lower_at_interior_foot σ hX hb hc hbc (hui n).1 (hui n).2 hpos hr.2
      (hcmp _ (hui n).1 (hui n).2 _ ⟨hpos, hr.2⟩) hz)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookFlatHull
section
/-!
# The Euclidean hull of a flat and a tangent point

CAT(0) comparison gives the upper estimate between any two points on the
segments from the apex to the flat. The already determined distances to
the whole flat give the matching lower estimate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set SharpIntegralFillings

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]

/-- The distances between arbitrary points on two rulings of the tangent hull
agree with the Euclidean model. -/
theorem cat0_segment_pair_dist_sq (hX : IsCAT0 X) {g : E → X} (hg : Isometry g)
    {b P Q : X} {a u v : E} {H s t : ℝ} (hH : 0 ≤ H)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hb : ∀ w, dist b (g w) ^ 2 = dist a w ^ 2 + H ^ 2)
    (hPb : dist b P = s * dist b (g u)) (hPu : dist (g u) P = (1 - s) * dist b (g u))
    (hQb : dist b Q = t * dist b (g v)) (hQv : dist (g v) Q = (1 - t) * dist b (g v)) :
    dist P Q ^ 2 = dist (AffineMap.lineMap a u s) (AffineMap.lineMap a v t) ^ 2 +
      ((1 - s) * H - (1 - t) * H) ^ 2 := by
  have dP := cat0_segment_dist_flat_sq hX hg hs hb hPb hPu
  have dQ := cat0_segment_dist_flat_sq hX hg ht hb hQb hQv
  apply le_antisymm _ (euclidean_halfSpace_dist_sq_le g
    (mul_nonneg (sub_nonneg.mpr hs.2) hH) (mul_nonneg (sub_nonneg.mpr ht.2) hH) dP dQ)
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  have hc := hγ b (g v) P t ht
  rw [cat0_eq_fraction_point hγ ht hQb hQv, dist_comm Q P, hPb, mul_pow, hb u,
    dist_comm (g v) P, dP v, hb v] at hc
  rw [dist_comm (AffineMap.lineMap a u s), euclidean_dist_lineMap_sq _ _ _ ht,
    dist_left_lineMap, Real.norm_of_nonneg hs.1, dist_comm v]
  linarith

/-- A point whose squared distances to an isometrically embedded flat have
the Euclidean formula spans an isometric copy of its entire Euclidean convex
hull with the flat. The embedding extends the given flat and sends the
Euclidean apex to the prescribed point. -/
theorem cat0_flatApexHull_isometry (hX : IsCAT0 X) {g : E → X} (hg : Isometry g)
    (b : X) (a : E) (H : ℝ) (hH : 0 ≤ H)
    (hb : ∀ w, dist b (g w) ^ 2 = dist a w ^ 2 + H ^ 2) :
    ∃ f : flatApexHull a H → X, Isometry f ∧
      (∀ v, f ⟨WithLp.toLp 2 (v, 0), flatApexHull_base_mem a H v⟩ = g v) ∧
      f ⟨WithLp.toLp 2 (a, H), flatApexHull_apex_mem a H⟩ = b := by
  obtain ⟨γ, hends, hd, _⟩ := id hX
  have start (v : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      dist b (γ b (g v) t) = t * dist b (g v) := by
    have h := hd b (g v) 0 t (by simp) ht
    simpa [(hends b (g v)).1, abs_of_nonneg ht.1] using h
  have finish (v : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (g v) (γ b (g v) t) = (1 - t) * dist b (g v) := by
    have h := hd b (g v) 1 t (by simp) ht
    simpa [(hends b (g v)).2, abs_of_nonneg (sub_nonneg.mpr ht.2)] using h
  exact flatApexHull_isometry_of_segments g b a H (fun v t ↦ γ b (g v) t)
    (fun v ↦ (hends b (g v)).1) (fun v ↦ (hends b (g v)).2)
    (fun u v _ _ hs ht ↦ cat0_segment_pair_dist_sq hX hg hH hs ht hb
      (start u hs) (finish u hs) (start v ht) (finish v ht))

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CrossDistance
section
/-! # Distances across the two outward slabs

The reflected path gives an upper bound from the two page metrics. The
squared-distance support inequality on the other page makes it an equality.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set
open scoped RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [PseudoMetricSpace X]

private theorem dist_normal_translate {p q e : E} {r : ℝ} (he : ‖e‖ = 1)
    (hperp : ⟪p, e⟫ = ⟪q, e⟫) :
    dist (p + r • e) q ^ 2 = dist p q ^ 2 + r ^ 2 := by
  simp only [dist_eq_norm, show p + r • e - q = (p - q) + r • e by abel,
    norm_add_sq_real, real_inner_smul_right, inner_sub_left, hperp, sub_self, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]

/-- If the two charts are isometric over the facet and the squared-distance
support inequality holds at the foot of the first tip, then the cross distance
is exactly the reflected Euclidean distance. -/
theorem chart_sq_cross_distance {F C : Set E} {p q e : E} {r s : ℝ} (he : ‖e‖ = 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hF : Convex ℝ F) (hp : p ∈ F) (hq : q ∈ F)
    (hplane : ∀ z ∈ F, ⟪z, e⟫ = ⟪p, e⟫)
    (hFC : F ⊆ C) (hx : p + r • e ∈ C) (hy : q + s • e ∈ C)
    {b c : E → X} (hb : ∀ x ∈ C, ∀ y ∈ C, dist (b x) (b y) = dist x y)
    (hc : ∀ x ∈ C, ∀ y ∈ C, dist (c x) (c y) = dist x y)
    (hbc : F.EqOn b c)
    (hlower : r ^ 2 + 2 * r * ⟪e, (q + s • e) - p⟫ + ‖(q + s • e) - p‖ ^ 2 ≤
      dist (c (q + s • e)) (b (p + r • e)) ^ 2) :
    dist (b (p + r • e)) (c (q + s • e)) ^ 2 = dist p q ^ 2 + (r + s) ^ 2 := by
  have hseg := hF.segment_subset hp hq
  have hbz (z) (hz : z ∈ segment ℝ p q) :
      dist (b (p + r • e)) (c z) = Real.sqrt (dist p z ^ 2 + r ^ 2) := by
    rw [← hbc (hseg hz), hb _ hx _ (hFC (hseg hz)), ← dist_normal_translate he (hplane z (hseg hz)).symm,
      Real.sqrt_sq dist_nonneg]
  have hcz (z) (hz : z ∈ segment ℝ p q) :
      dist (c z) (c (q + s • e)) = Real.sqrt (dist z q ^ 2 + s ^ 2) := by
    rw [dist_comm (c z), hc _ hy _ (hFC (hseg hz)), dist_comm z q,
      ← dist_normal_translate he ((hplane q hq).trans (hplane z (hseg hz)).symm),
      Real.sqrt_sq dist_nonneg]
  have hu := dist_le_reflected_path hr hs c hbz hcz
  have hU := (Real.le_sqrt dist_nonneg (by positivity)).mp hu
  have hi : ⟪e, (q + s • e) - p⟫ = s := by
    rw [real_inner_comm, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he, hplane q hq]
    ring
  have hd : ‖(q + s • e) - p‖ ^ 2 = dist p q ^ 2 + s ^ 2 := by
    rw [← dist_eq_norm, dist_comm p q]
    exact dist_normal_translate he (hplane q hq)
  rw [hi, hd, dist_comm (c _)] at hlower
  linarith only [hU, hlower, show (r + s) ^ 2 = r ^ 2 + 2 * r * s + s ^ 2 by ring]

open Book MeasureTheory

/-- Exact cross distances of the outward slabs in the doubled coordinate cubes,
from the outward-increment integral at the relative interior feet. -/
theorem doubled_cube_cross_distance {ι X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
    [MeasurableSpace (LiftSphere (EuclideanSpace ℝ ι))] [BorelSpace (LiftSphere (EuclideanSpace ℝ ι))]
    (σ : Measure (LiftSphere (EuclideanSpace ℝ ι))) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    (hX : SharpIntegralFillings.IsCAT0 X) {b c : EuclideanSpace ℝ ι → X} {i : ι}
    (hb : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube ι 1).EqOn b c)
    (hcmp : ∀ p ∈ upperUnitCubeFacet i, (∀ j, j ≠ i → p j ∈ Ioo (-1 : ℝ) 1) →
      ∀ r ∈ Ioc (0 : ℝ) 1, FacetOutwardComparison σ i
        (fun w ↦ dist (c w) (b (p + r • EuclideanSpace.single i 1))))
    {p q : EuclideanSpace ℝ ι} (hp : p ∈ upperUnitCubeFacet i) (hq : q ∈ upperUnitCubeFacet i)
    {r s : ℝ} (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    dist (b (p + r • EuclideanSpace.single i 1)) (c (q + s • EuclideanSpace.single i 1)) ^ 2 =
      dist p q ^ 2 + (r + s) ^ 2 := by
  have hF : Convex ℝ (upperUnitCubeFacet i) := by
    intro u hu v hv a a₁ ha ha₁ hsum
    refine ⟨(convex_coordinateCube (ι := ι) (zero_le_one : (0 : ℝ) ≤ 1)) hu.1 hv.1 ha ha₁ hsum,
      ?_⟩
    simpa [PiLp.add_apply, PiLp.smul_apply, hu.2, hv.2] using hsum
  have hsub : upperUnitCubeFacet i ⊆ coordinateCube ι 2 := fun _ hz ↦
    interior_subset (coordinateCube_one_subset_interior_two hz.1)
  apply chart_sq_cross_distance (by simp) hr.1 hs.1 hF hp hq _ hsub
    (outward_tip_mem_coordinateCube_two hp hr) (outward_tip_mem_coordinateCube_two hq hs) hb hc
    (fun _ hz ↦ hbc hz.1)
  · exact chart_sq_cross_distance_lower_bound σ hX hb hc hbc hcmp hp hr
      (outward_tip_mem_coordinateCube_two hq hs)
  · intro z hz
    simp [EuclideanSpace.inner_single_right, hz.2, hp.2]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.AxisRigidity
section
/-!
# Rigidity of the marked axes

In the normalized configuration of Lemma `axis-rigidity`, contraction of the
marked radii and equality in the sum of diameters force equality on every
radius. CAT(0) comparison then recovers the Euclidean metric between all the
points on different marked axes, including the interiors of the segments.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction

variable {X : Type*} [MetricSpace X] {D : ℕ}

/-- Saturation of the total diameter forces every diameter and radius to
attain its Euclidean length. The two Boolean values index opposite signs. -/
theorem axis_diameters_and_radii_of_sum (o : X) (x : Fin D → Bool → X)
    {r : ℝ} (hr : ∀ i b, dist o (x i b) ≤ r)
    (hsum : ∑ i, dist (x i false) (x i true) = 2 * r * D) :
    (∀ i, dist (x i false) (x i true) = 2 * r) ∧
      (∀ i b, dist o (x i b) = r) := by
  have htri (i : Fin D) :
      dist (x i false) (x i true) ≤ dist o (x i false) + dist o (x i true) := by
    simpa only [dist_comm (x i false) o] using dist_triangle (x i false) o (x i true)
  have hdiam (i : Fin D) : dist (x i false) (x i true) ≤ 2 * r := by
    linarith [htri i, hr i false, hr i true]
  have hsum' : ∑ i, dist (x i false) (x i true) = ∑ _ : Fin D, (2 * r : ℝ) := by
    simpa [mul_comm] using hsum
  have heq (i : Fin D) : dist (x i false) (x i true) = 2 * r :=
    (Finset.sum_eq_sum_iff_of_le (fun k _ => hdiam k)).mp hsum' i (Finset.mem_univ i)
  refine ⟨heq, ?_⟩
  intro i b
  cases b <;> linarith [heq i, htri i, hr i false, hr i true]

/-- The unit-normalized form of diameter saturation. -/
theorem axis_diameters_and_radii (o : X) (x : Fin D → Bool → X)
    (hr : ∀ i b, dist o (x i b) ≤ 1)
    (hsum : ∑ i, dist (x i false) (x i true) = 2 * D) :
    (∀ i, dist (x i false) (x i true) = 2) ∧ (∀ i b, dist o (x i b) = 1) := by
  simpa using axis_diameters_and_radii_of_sum o x hr (by simpa using hsum)

/-- Arclength parametrization of a marked unit diameter on `[-1,1]`, from
the negative endpoint to the positive endpoint. -/
noncomputable def axisSegment (h : CATZero X) (a b : X) (s : ℝ) : X :=
  CATZero.segment h a b ((s + 1) / 2)

private theorem axis_parameter {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (s + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith [hs.1], by linarith [hs.2]⟩

theorem dist_axisSegment (h : CATZero X) {a b : X} (hab : dist a b = 2)
    {s t : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    dist (axisSegment h a b s) (axisSegment h a b t) = |s - t| := by
  rw [axisSegment, axisSegment, (CATZero.segment_spec h a b).2.2 _ (axis_parameter hs) _
    (axis_parameter ht), hab, ← sub_div, add_sub_add_right_eq_sub, abs_div]
  norm_num

theorem axis_origin_eq_mid (h : CATZero X) {o a b : X} (hab : dist a b = 2)
    (ha : dist o a = 1) (hb : dist o b = 1) : o = CATZero.mid h a b := by
  apply CATZero.eq_segment_of_dist h (t := 1/2) (by norm_num)
  · rw [dist_comm, ha, hab]
    norm_num
  · rw [hb, hab]
    norm_num

theorem axisSegment_zero (h : CATZero X) {o a b : X} (hab : dist a b = 2)
    (ha : dist o a = 1) (hb : dist o b = 1) : axisSegment h a b 0 = o := by
  simpa only [axisSegment, zero_add, CATZero.mid] using (axis_origin_eq_mid h hab ha hb).symm

/-- CAT(0) comparison on both halves of a marked diameter. If the squared
distances to its endpoints are bounded by the Euclidean perpendicular
values, every point on the diameter has that perpendicular distance. -/
theorem axis_perpendicular_distance (h : CATZero X) {o a b : X} (z : X)
    (hab : dist a b = 2) (ha : dist o a = 1) (hb : dist o b = 1)
    (hza : dist z a ^ 2 ≤ dist z o ^ 2 + 1)
    (hzb : dist z b ^ 2 ≤ dist z o ^ 2 + 1)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    dist z (axisSegment h a b s) ^ 2 = dist z o ^ 2 + s ^ 2 := by
  have upper (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
      dist z (axisSegment h a b t) ^ 2 ≤ dist z o ^ 2 + t ^ 2 := by
    let u := (t + 1) / 2
    have hu : u ∈ Set.Icc (0 : ℝ) 1 := axis_parameter ht
    have hc := CATZero.segment_cn h a b z hu
    change dist z (axisSegment h a b t) ^ 2 ≤ _ at hc
    rw [hab] at hc
    have hl := mul_le_mul_of_nonneg_left hza (sub_nonneg.mpr hu.2)
    have hr := mul_le_mul_of_nonneg_left hzb hu.1
    dsimp only [u] at *
    linarith
  have hneg : -s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hzero : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hsep : dist (axisSegment h a b s) (axisSegment h a b (-s)) = 2 * |s| := by
    rw [dist_axisSegment h hab hs hneg, show s - -s = 2 * s by ring, abs_mul]
    norm_num
  have hmid : o = CATZero.mid h (axisSegment h a b s) (axisSegment h a b (-s)) := by
    apply CATZero.eq_segment_of_dist h (t := 1/2) (by norm_num)
    · rw [← axisSegment_zero h hab ha hb, dist_axisSegment h hab hs hzero, hsep, sub_zero]
      ring
    · rw [← axisSegment_zero h hab ha hb, dist_axisSegment h hab hzero hneg, hsep, zero_sub,
        neg_neg]
      ring
  have hc := CATZero.mid_cn h (axisSegment h a b s) (axisSegment h a b (-s)) z
  rw [← hmid, hsep, mul_pow, sq_abs] at hc
  exact le_antisymm (upper s hs) (by linarith [upper (-s) hneg])

/-- The Euclidean cross-distance formula for all pairs of points on
distinct marked diameters, up to and including the endpoints. -/
theorem axis_cross_distance (h : CATZero X) (o : X) (x : Fin D → Bool → X)
    (hr : ∀ i b, dist o (x i b) ≤ 1)
    (hsum : ∑ i, dist (x i false) (x i true) = 2 * D)
    (hcross : ∀ i j, i ≠ j → ∀ a b, dist (x i a) (x j b) ≤ Real.sqrt 2)
    {i j : Fin D} (hij : i ≠ j) {s t : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    dist (axisSegment h (x i false) (x i true) s) (axisSegment h (x j false) (x j true) t) ^ 2 =
      s ^ 2 + t ^ 2 := by
  obtain ⟨hd, hu⟩ := axis_diameters_and_radii o x hr hsum
  let p := axisSegment h (x i false) (x i true) s
  have hpo : dist p o = |s| := by
    rw [← axisSegment_zero h (hd i) (hu i false) (hu i true)]
    exact (dist_axisSegment h (hd i) hs (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)).trans
      (by rw [sub_zero])
  have hendpoint (b : Bool) : dist p (x j b) ^ 2 = 1 + s ^ 2 := by
    have hup (a : Bool) : dist (x j b) (x i a) ^ 2 ≤ dist (x j b) o ^ 2 + 1 := by
      have hsqrt := sq_le_sq₀ (dist_nonneg (x := x j b) (y := x i a)) (Real.sqrt_nonneg 2)
      have hsquare := hsqrt.mpr (hcross j i hij.symm b a)
      rw [Real.sq_sqrt (by norm_num)] at hsquare
      rw [dist_comm (x j b) o, hu]
      linarith
    rw [dist_comm]
    have he := axis_perpendicular_distance h (x j b) (hd i) (hu i false) (hu i true)
      (hup false) (hup true) hs
    simpa [p, dist_comm (x j b) o, hu] using he
  have hup (b : Bool) : dist p (x j b) ^ 2 ≤ dist p o ^ 2 + 1 := by
    rw [hendpoint, hpo, sq_abs]
    linarith
  have he := axis_perpendicular_distance h p (hd j) (hu j false) (hu j true)
    (hup false) (hup true) ht
  rwa [hpo, sq_abs] at he

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ConeTranslate
section
/-! Signed translations along an axis in a CAT(0) cone. -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction

variable {X : Type*} [MetricSpace X] (T : ConeData X) (h : CATZero X)

/-- Translate by a signed amount along the axis whose ends are `c` and `d`. -/
noncomputable def signedTranslate (c d : X) (t : ℝ) (x : X) : X :=
  if 0 ≤ t then T.translate h c t x else T.translate h d (-t) x

/-- On the parallel set, the pairing is affine in the signed displacement. -/
theorem pairing_signedTranslate {c d x y : X} (hop : T.Opposite c d)
    (hx : T.Parallel c d x) (hy : T.Parallel c d y) (t : ℝ) :
    T.pairing x (signedTranslate T h c d t y) = T.pairing x y + t * T.pairing c x := by
  by_cases ht : 0 ≤ t
  · simp only [signedTranslate, ht, ↓reduceIte]
    exact T.pairing_translate h hop hx hy ht
  · simp only [signedTranslate, ht, ↓reduceIte]
    rw [T.pairing_translate h (hop.symm T)
      (hx.symm T) (hy.symm T) (neg_nonneg.mpr (le_of_not_ge ht))]
    have he : T.pairing d x = -T.pairing c x := by
      unfold ConeData.Parallel at hx
      linarith
    rw [he, neg_mul_neg]

/-- The pairings of signed translates split off a Euclidean coordinate when
both base points are orthogonal to the axis. -/
theorem pairing_signedTranslates_of_orthogonal {c d x y : X} (hop : T.Opposite c d)
    (hc : T.normSq c = 1) (hcx : T.pairing c x = 0) (hdx : T.pairing d x = 0)
    (hcy : T.pairing c y = 0) (hdy : T.pairing d y = 0) (s t : ℝ) :
    T.pairing (signedTranslate T h c d s x) (signedTranslate T h c d t y) =
      T.pairing x y + s * t := by
  have hx : T.Parallel c d x := by simp [ConeData.Parallel, hcx, hdx]
  have hy : T.Parallel c d y := by simp [ConeData.Parallel, hcy, hdy]
  have hd : T.normSq d = 1 := hop.1.symm.trans hc
  by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t
  · simp [signedTranslate, hs, ht, T.pairing_translates_same h hop hx hy hs ht, hcy, hcx, hc]
  · have ht' : 0 ≤ -t := neg_nonneg.mpr (le_of_not_ge ht)
    simp [signedTranslate, hs, ht, T.pairing_translates_opposite h hop hx hy hs ht', hcy, hcx, hc]
  · have hs' : 0 ≤ -s := neg_nonneg.mpr (le_of_not_ge hs)
    simp [signedTranslate, hs, ht, T.pairing_translates_opposite h (hop.symm T) (hx.symm T)
      (hy.symm T) hs' ht, hdy, hdx, hd]
  · have hs' : 0 ≤ -s := neg_nonneg.mpr (le_of_not_ge hs)
    have ht' : 0 ≤ -t := neg_nonneg.mpr (le_of_not_ge ht)
    simp [signedTranslate, hs, ht, T.pairing_translates_same h (hop.symm T) (hx.symm T)
      (hy.symm T) hs' ht', hdy, hdx, hd]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ConeFlat
section
/-!
# Euclidean flats spanned by orthogonal axes

In a CAT(0) cone, suppose the two unit endpoints of each marked axis are
opposite and every pairing between different axes vanishes. Successive
translations along the axes realize the Euclidean inner product on their
span. This proves the flat construction in Lemma `axis-rigidity`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction
open scoped BigOperators

section

variable {X : Type*} [MetricSpace X] {D : ℕ}

/-- Translate the cone vertex in the coordinate directions from a finite
set. The resulting map has the prescribed scalar products, and the unused
axes remain orthogonal to every point in its image. -/
private theorem exists_partial_flat (T : ConeData X) (h : CATZero X)
    (x : Fin D → Bool → X) (hunit : ∀ i a, T.normSq (x i a) = 1)
    (hopp : ∀ i, T.Opposite (x i false) (x i true))
    (hcross : ∀ i j, i ≠ j → ∀ a b, T.pairing (x i a) (x j b) = 0)
    (s : Finset (Fin D)) :
    ∃ f : EuclideanSpace ℝ (Fin D) → X,
      (∀ u v, T.pairing (f u) (f v) = ∑ i ∈ s, u i * v i) ∧
      ∀ j ∉ s, ∀ b u, T.pairing (x j b) (f u) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ T.vertex, by simp, ?_⟩
    intro j _ b u
    exact (T.pairing_comm _ _).trans (T.pairing_vertex _)
  | @insert i s hi ih =>
    obtain ⟨f, hdot, horth⟩ := ih
    refine ⟨fun u ↦ signedTranslate T h (x i false) (x i true) (u i) (f u), ?_, ?_⟩
    · intro u v
      rw [pairing_signedTranslates_of_orthogonal T h (hopp i) (hunit i false)
        (horth i hi false u) (horth i hi true u) (horth i hi false v) (horth i hi true v),
        hdot, Finset.sum_insert hi, add_comm]
    · intro j hj b u
      have hji : j ≠ i := fun he ↦ hj (Finset.mem_insert.mpr (Or.inl he))
      have hjs : j ∉ s := fun hs ↦ hj (Finset.mem_insert_of_mem hs)
      have hp : T.Parallel (x i false) (x i true) (x j b) := by
        simp [ConeData.Parallel, hcross i j hji.symm]
      have hfu : T.Parallel (x i false) (x i true) (f u) := by
        simp [ConeData.Parallel, horth i hi]
      rw [pairing_signedTranslate T h (hopp i) hp hfu,
        horth j hjs, hcross i j hji.symm, mul_zero, add_zero]

/-- A finite collection of opposite unit pairs which are orthogonal across
different axes spans an isometrically embedded Euclidean space. -/
theorem exists_isometry_of_orthogonal_axes (T : ConeData X) (h : CATZero X)
    (x : Fin D → Bool → X) (hunit : ∀ i a, T.normSq (x i a) = 1)
    (hopp : ∀ i, T.Opposite (x i false) (x i true))
    (hcross : ∀ i j, i ≠ j → ∀ a b, T.pairing (x i a) (x j b) = 0) :
    ∃ f : EuclideanSpace ℝ (Fin D) → X, Isometry f := by
  obtain ⟨f, hdot, _⟩ := exists_partial_flat T h x hunit hopp hcross Finset.univ
  refine ⟨f, Isometry.of_dist_eq fun u v ↦ ?_⟩
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [T.dist_sq, ← T.pairing_self, ← T.pairing_self, hdot, hdot, hdot,
    EuclideanSpace.dist_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.dist_eq, sq_abs]; ring

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0097x3
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarFace.PlanarFaceCertificate
section
/-!
# Local certificates for the face permutation of a planar map

Order the ports by vertex name and port number. Each port reports the least
port on its face cycle and the forward distance to that port. The local
successor equations force both reports. Counting one minimum per orbit
recovers the face count in the Euler test.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarFace

open Equiv Equiv.Perm
open HyperbolicObstruction.PictureSwitch

variable {D : Type*} [LinearOrder D] [Fintype D] (φ : Perm D)

/-- Ports visited on the face through `d`. -/
def orbit (d : D) : Finset D := Finset.univ.filter (φ.SameCycle d)

@[simp] theorem mem_orbit {d e : D} : e ∈ orbit φ d ↔ φ.SameCycle d e := by
  simp [orbit]

theorem orbit_congr {d e : D} (h : φ.SameCycle d e) : orbit φ d = orbit φ e := by
  ext a
  exact (mem_orbit φ).trans (Iff.trans ⟨h.symm.trans, h.trans⟩ (mem_orbit φ).symm)

theorem self_mem_orbit (d : D) : d ∈ orbit φ d := (mem_orbit φ).2 .rfl

/-- True least port on the directed face cycle. -/
def leastPort (d : D) : D := (orbit φ d).min' ⟨d, self_mem_orbit φ d⟩

theorem sameCycle_leastPort (d : D) : φ.SameCycle d (leastPort φ d) :=
  (mem_orbit φ).1 (Finset.min'_mem ..)

theorem leastPort_le {d e : D} (h : φ.SameCycle d e) : leastPort φ d ≤ e :=
  Finset.min'_le _ _ ((mem_orbit φ).2 h)

theorem leastPort_congr {d e : D} (h : φ.SameCycle d e) : leastPort φ d = leastPort φ e :=
  le_antisymm (leastPort_le φ (h.trans (sameCycle_leastPort φ e)))
    (leastPort_le φ (h.symm.trans (sameCycle_leastPort φ d)))

@[simp] theorem leastPort_apply (d : D) : leastPort φ (φ d) = leastPort φ d :=
  leastPort_congr φ SameCycle.rfl.apply_left

/-- The number of forward steps to the first visit to the least port. -/
def forwardDistance (d : D) : ℕ := Nat.find (sameCycle_leastPort φ d).exists_nat_pow_eq

theorem forwardDistance_hits (d : D) : (φ ^ forwardDistance φ d) d = leastPort φ d :=
  Nat.find_spec (sameCycle_leastPort φ d).exists_nat_pow_eq

theorem forwardDistance_le {d : D} {k : ℕ} (h : (φ ^ k) d = leastPort φ d) :
    forwardDistance φ d ≤ k := Nat.find_min' _ h

theorem forwardDistance_zero_iff {d : D} : forwardDistance φ d = 0 ↔ leastPort φ d = d := by
  constructor
  · intro h
    have hf := forwardDistance_hits φ d
    simpa [h] using hf.symm
  · intro h
    exact Nat.eq_zero_of_le_zero (forwardDistance_le φ (k := 0) (by simpa using h.symm))

theorem forwardDistance_succ {d : D} (h : leastPort φ d ≠ d) :
    forwardDistance φ d = forwardDistance φ (φ d) + 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (mt (forwardDistance_zero_iff φ).1 h)
  have hhit := forwardDistance_hits φ d
  rw [hk, pow_succ, mul_apply, ← leastPort_apply φ d] at hhit
  have h₁ := forwardDistance_le φ hhit
  have h₂ := forwardDistance_hits φ (φ d)
  rw [leastPort_apply, ← mul_apply, ← pow_succ] at h₂
  have h₃ := forwardDistance_le φ h₂
  omega

theorem forwardDistance_lt_card (d : D) : forwardDistance φ d < Fintype.card D := by
  have hcycle : φ.IsCycleOn (orbit φ d) := by
    constructor
    · refine ⟨fun x hx => (mem_orbit φ).2 ((mem_orbit φ).1 hx).apply_right,
        φ.injective.injOn, ?_⟩
      exact fun y hy => ⟨φ.symm y, (mem_orbit φ).2 ((mem_orbit φ).1 hy).symm_apply_right,
        φ.apply_symm_apply y⟩
    · exact fun _ hx _ hy => ((mem_orbit φ).1 hx).symm.trans ((mem_orbit φ).1 hy)
  have hm := (mem_orbit φ).2 (sameCycle_leastPort φ d)
  obtain ⟨k, hk, hhit⟩ := hcycle.exists_pow_eq (self_mem_orbit φ d) hm
  exact lt_of_le_of_lt (forwardDistance_le φ hhit) (hk.trans_le (Finset.card_le_univ _))

/-- The manuscript's local tests involve only the port and its face successor. -/
structure Valid (record : D → D × ℕ) : Prop where
  constant : ∀ d, (record (φ d)).1 = (record d).1
  lower : ∀ d, (record d).1 ≤ d
  zero : ∀ d, (record d).1 = d → (record d).2 = 0
  step : ∀ d, (record d).1 ≠ d → (record d).2 = (record (φ d)).2 + 1

/-- The true orbit minimum and first hitting distance pass the local checks. -/
theorem canonical_valid : Valid φ (fun d => (leastPort φ d, forwardDistance φ d)) :=
  ⟨leastPort_apply φ, fun _ => leastPort_le φ .rfl, fun _ => (forwardDistance_zero_iff φ).2,
    fun _ => forwardDistance_succ φ⟩

variable {φ} {record : D → D × ℕ}

omit [Fintype D] in
theorem Valid.constant_pow (h : Valid φ record) (d : D) (k : ℕ) :
    (record ((φ ^ k) d)).1 = (record d).1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply, h.constant, ih]

omit [Fintype D] in
/-- Following the stated number of forward steps actually attains the claimed
minimum. -/
theorem Valid.hits (h : Valid φ record) (d : D) : (φ ^ (record d).2) d = (record d).1 := by
  generalize hn : (record d).2 = n
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    by_cases hd : (record d).1 = d
    · rw [← hn, h.zero d hd, pow_zero, one_apply, hd]
    · have hs := h.step d hd
      have hrec := ih (record (φ d)).2 (by omega) (φ d) rfl
      rw [← hn, hs, pow_succ, mul_apply, hrec, h.constant]

theorem Valid.eq_leastPort (h : Valid φ record) (d : D) : (record d).1 = leastPort φ d := by
  have hhit := h.hits d
  have hin : φ.SameCycle d (record d).1 := hhit ▸ SameCycle.rfl.pow_right
  refine le_antisymm ?_ (leastPort_le φ hin)
  rw [← forwardDistance_hits φ d, ← h.constant_pow d (forwardDistance φ d)]
  exact h.lower _

/-- The tests have exactly one accepted record at every port. -/
theorem Valid.eq_canonical (h : Valid φ record) (d : D) :
    record d = (leastPort φ d, forwardDistance φ d) := by
  refine Prod.ext (h.eq_leastPort d) ?_
  generalize hn : (record d).2 = n
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    by_cases hd : (record d).1 = d
    · rw [← hn, h.zero d hd, (forwardDistance_zero_iff φ).2 ((h.eq_leastPort d).symm.trans hd)]
    · have hs := h.step d hd
      have hrec := ih (record (φ d)).2 (by omega) (φ d) rfl
      rw [← hn, hs, forwardDistance_succ φ (fun h' => hd ((h.eq_leastPort d).trans h')), hrec]

variable (φ)

/-- Ports witnessing one face each. -/
def minima : Finset D := Finset.univ.filter fun d => leastPort φ d = d

@[simp] theorem mem_minima {d : D} : d ∈ minima φ ↔ leastPort φ d = d := by simp [minima]

/-- The least ports are in bijection with the cycles, including one-port cycles. -/
def classEquivMinima : Quotient (SameCycle.setoid φ) ≃ ↥(minima φ) where
  toFun := Quotient.lift (fun d => ⟨leastPort φ d,
    (mem_minima φ).2 (leastPort_congr φ (sameCycle_leastPort φ d).symm)⟩)
    (fun _ _ h => Subtype.ext (leastPort_congr φ h))
  invFun d := Quotient.mk _ d.val
  left_inv := by
    intro a
    induction a using Quotient.inductionOn with
    | h d => exact Quotient.sound (sameCycle_leastPort φ d).symm
  right_inv d := Subtype.ext ((mem_minima φ).1 d.property)

theorem card_minima : ((minima φ).card : ℤ) = cycles φ := by
  rw [cycles_eq_card_classes]
  have h : (minima φ).card = Nat.card (VertexClasses φ) := by
    simpa only [Nat.card_eq_fintype_card (α := ↥(minima φ)), Fintype.card_coe] using
      (Nat.card_congr (classEquivMinima φ)).symm
  exact_mod_cast h

/-- The reported face count uses the single exterior face for an edgeless,
one-vertex connected map. -/
def faceCount (record : D → D × ℕ) : ℕ :=
  if Fintype.card D = 0 then 1 else (Finset.univ.filter fun d => (record d).1 = d).card

theorem faceCount_dartless [IsEmpty D] (record : D → D × ℕ) : faceCount record = 1 := by
  simp [faceCount]

variable {φ} in
theorem faceCount_eq_cycles [Nonempty D] (h : Valid φ record) :
    (faceCount record : ℤ) = cycles φ := by
  classical
  unfold faceCount
  simp only [Fintype.card_ne_zero, ↓reduceIte]
  have he : (Finset.univ.filter fun d => (record d).1 = d) = minima φ := by
    ext d
    simp [h.eq_leastPort]
  rw [he, card_minima]

omit [LinearOrder D] [Fintype D] in
/-- Cross each port to its partner before taking the cyclic successor at
that vertex. In the side-pairing API this is exactly the face permutation. -/
theorem crossThenSuccessor (M : PictureMap D) : M.vertex * M.edge = M.face := by
  rw [PictureMap.vertex, mul_assoc, M.edge_sq, mul_one]

/-- For a connected map with ports the local face count yields exactly the
combinatorial genus-zero Euler test on its oriented side pairing. -/
theorem euler_test_iff [Nonempty D] (M : PictureMap D)
    (hconn : Nat.card (Quotient M.components) = 1)
    (h : Valid (M.vertex * M.edge) record) :
    cycles M.vertex - (Fintype.card D : ℤ) / 2 + faceCount record = 2 ↔ M.GenusZero := by
  rw [crossThenSuccessor] at h
  rw [faceCount_eq_cycles h, PictureMap.GenusZero, hconn, PictureMap.euler]
  push_cast
  omega

/-- The connected map with no ports has one vertex and one face. -/
theorem euler_test_dartless [IsEmpty D] (record : D → D × ℕ) :
    (1 : ℤ) - (Fintype.card D : ℤ) / 2 + faceCount record = 2 := by
  simp [faceCount_dartless]

end PlanarFace

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.PlanarCertificateSize
section
/-! # Size of the base fields in the map certificate

The base data at each vertex consist of its type, eight integers, and three
integers for each of its four port positions. The port positions beyond its
degree have fixed zero fields. Counting all possible padded records gives an
upper bound on the number of base labels even before the local tests run.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarCertSize

open PlanarPatch

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Degree counts ports, so each loop contributes twice. -/
theorem card_ports_le (G : PortGraph V E) {N : ℕ} (hv : Fintype.card V ≤ N)
    (hdeg : ∀ v, Fintype.card (G.Port v) ≤ 4) : Fintype.card (E × Bool) ≤ 4*N := by
  calc
    Fintype.card (E × Bool) = Fintype.card ((v : V) × G.Port v) :=
      (Fintype.card_congr (Equiv.sigmaFiberEquiv fun p : E × Bool => G.vertex p.1 p.2)).symm
    _ = ∑ v, Fintype.card (G.Port v) := Fintype.card_sigma
    _ ≤ ∑ _ : V, 4 := Finset.sum_le_sum fun v _ => hdeg v
    _ ≤ 4*N := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 4 hv

theorem card_edges_le (G : PortGraph V E) {N : ℕ} (hv : Fintype.card V ≤ N)
    (hdeg : ∀ v, Fintype.card (G.Port v) ≤ 4) : Fintype.card E ≤ 2*N := by
  have h := card_ports_le G hv hdeg
  simp only [Fintype.card_prod, Fintype.card_bool] at h
  omega

omit [Fintype E] [DecidableEq V] in
/-- An accepted root-distance field is strictly less than the number of vertices. -/
theorem distance_lt_card {G : SimpleGraph V} {r : V} {d : V → ℕ}
    (hG : G.Connected) (hd : DistanceChecks G r d) (v : V) : d v < Fintype.card V := by
  obtain ⟨p,hp⟩ := hG.exists_isPath v r
  rw [hd.eq_dist]
  exact (G.dist_le p).trans_lt hp.length_lt

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- The patch name is a vertex name or the fixed zero for unused fields. -/
theorem leastName_le (key : V ↪ ℕ) {N : ℕ} (hk : ∀ v, key v ≤ N) (P : Finset V) :
    leastName key P ≤ N := by
  by_cases hp : P.Nonempty
  · obtain ⟨v,hv⟩ := hp.exists_mem
    simpa [leastName, hp] using
      (Finset.min'_le (P.map key) (key v) (Finset.mem_map.mpr ⟨v,hv,rfl⟩)).trans (hk v)
  · simp [leastName, hp]

omit [Fintype V] [Fintype E] in
/-- Both integers in an accepted partition report are at most the vertex cap. -/
theorem patchRecord_le (key : V ↪ ℕ) (C : Finset V → Finset (Finset V))
    {N : ℕ} {R : Finset V} {rec : V → ℕ × ℕ} (hk : ∀ v, key v ≤ N)
    (hc : RecordsValid key C R N rec) {v : V} (hv : v ∈ R) :
    (rec v).1 ≤ N ∧ (rec v).2 ≤ N := by
  have hpos := (hc.1 v hv).1
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hcheck := hc.2 v hv t (by omega)
  obtain ⟨P, hP, hin⟩ := hcheck.1.mp ht
  exact ⟨(hc.1 v hv).2, (hcheck.2 P hP hin).trans_le (leastName_le key hk P)⟩

/-- Each face's forward-distance field is bounded by the number of darts.
This includes faces traversing repeated vertices. -/
theorem faceDistance_le (G : PortGraph V E) [LinearOrder (E × Bool)]
    {N : ℕ} (hv : Fintype.card V ≤ N) (hdeg : ∀ v, Fintype.card (G.Port v) ≤ 4)
    (φ : Equiv.Perm (E × Bool)) {record : E × Bool → (E × Bool) × ℕ}
    (hc : PlanarFace.Valid φ record) (p : E × Bool) : (record p).2 ≤ 4*N := by
  rw [hc.eq_canonical]
  exact (PlanarFace.forwardDistance_lt_card φ p).le.trans (card_ports_le G hv hdeg)

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- The port's recorded minimum is itself a real dart. Its coordinates in
a valid naming therefore satisfy the same cap as every vertex and port name. -/
theorem leastPort_coordinates_le (G : PortGraph V E) (key : V ↪ ℕ) {N : ℕ}
    (hk : ∀ v, key v ≤ N) (number : (v : V) → G.Port v → Fin 4) (p : E × Bool) :
    key (G.vertex p.1 p.2) ≤ N ∧ (number _ ⟨p,rfl⟩).val + 1 ≤ 4 :=
  ⟨hk _, (number _ _).isLt⟩

/-- Scalar fields at a vertex, including the parent port with zero at the root. -/
inductive VertexField
  | distance | parentPort | subtreeSize | preorderName | subtreeEdges | subtreeFaces
  | removalRound | patchName
  deriving DecidableEq

instance : Fintype VertexField :=
  Fintype.ofList [.distance, .parentPort, .subtreeSize, .preorderName,
    .subtreeEdges, .subtreeFaces, .removalRound, .patchName] (by intro f; cases f <;> simp)

/-- Fields attached to each of the four port positions. -/
inductive PortField
  | minimumVertex | minimumPort | forwardDistance
  deriving DecidableEq

instance : Fintype PortField :=
  Fintype.ofList [.minimumVertex, .minimumPort, .forwardDistance] (by intro f; cases f <;> simp)

/-- Root flag, port directions in order (with an unused code), and the
bounded numerical fields. -/
abbrev BaseAlphabet (N : ℕ) :=
  Bool × (Fin 4 → Option Bool) × (VertexField ⊕ (Fin 4 × PortField) → Fin (4*N+1))

theorem baseAlphabet_card (N : ℕ) : Fintype.card (BaseAlphabet N) = 162 * (4*N+1)^20 := by
  have hV : Fintype.card VertexField = 8 := by decide
  have hP : Fintype.card PortField = 3 := by decide
  simp [BaseAlphabet, Fintype.card_sum, hV, hP, ← Nat.mul_assoc]

/-- The polynomial alphabet bound for one base label. It can be composed with
the constant number of entries in the bounded port-walk view. -/
theorem baseAlphabet_card_le {N : ℕ} (hN : 1 ≤ N) :
    Fintype.card (BaseAlphabet N) ≤ (2*N)^68 := by
  have h2 : 2 ≤ 2*N := by omega
  have hconst : 162 ≤ (2*N)^8 := (by decide : 162 ≤ 2^8).trans (Nat.pow_le_pow_left h2 8)
  have h4 : 4 ≤ (2*N)^2 := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left h2 2)
  have hfield : 4*N+1 ≤ (2*N)^3 := by
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (2*N) h4]
  rw [baseAlphabet_card]
  calc
    162 * (4*N+1)^20 ≤ (2*N)^8 * ((2*N)^3)^20 := Nat.mul_le_mul hconst (Nat.pow_le_pow_left hfield 20)
    _ = (2*N)^68 := by rw [← pow_mul, ← pow_add]

/-- A fixed-width binary encoding of the base label needs at most
`68 * ⌈log₂(2N)⌉` bits. -/
theorem baseAlphabet_bits {N : ℕ} (hN : 1 ≤ N) :
    Nat.clog 2 (Fintype.card (BaseAlphabet N)) ≤ 68 * Nat.clog 2 (2*N) := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  calc
    Fintype.card (BaseAlphabet N) ≤ (2*N)^68 := baseAlphabet_card_le hN
    _ ≤ (2 ^ Nat.clog 2 (2*N))^68 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ = _ := by rw [← pow_mul, Nat.mul_comm 68]

/-- The certificate including every walked-to base label and arrival port
out to radius `2K+2` admits a fixed-width binary encoding. -/
theorem exists_full_view_encoding {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    Nonempty (PortGraph.PortView (BaseAlphabet N) (2*K+2) ↪
      (Fin ((80 * 5^(2*K+2)) * Nat.clog 2 (2*N)) → Bool)) :=
  PortGraph.PortView.exists_bitEncoding (2*K+2) hN (baseAlphabet_card_le hN)

end PlanarCertSize

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0113
section
-- SOURCE OAI.Geometry.HyperbolicGroups.PermErase
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]

lemma sameCycle_setoid_merge_left [Fintype D] (p : Perm D) {a b : D}
    (h : ¬ p.SameCycle a b) :
    SameCycle.setoid (swap a b * p) = glue (SameCycle.setoid p) a b := by
  let q := swap a b * p
  have hq : q.SameCycle a b := sameCycle_after_swap p h
  have hle : SameCycle.setoid p ≤ SameCycle.setoid q := by
    apply sameCycle_le_of_apply
    intro x
    have ht : SameCycle.setoid q (q x) (swap a b (q x)) :=
      sameCycle_swap_le hq SameCycle.rfl.apply_right
    have he : swap a b (q x) = p x := by simp [q]
    rw [he] at ht
    exact SameCycle.rfl.apply_right.trans ht
  apply le_antisymm
  · exact sameCycle_mul_le (sameCycle_swap_le (glue_pair _ a b)) (le_glue _ a b)
  · exact glue_le _ a b hle hq

/-- Fix the punctured point and bypass it in its original cycle. Restricting
this permutation to the complement literally erases that indexed corner. -/
def bypass (p : Perm D) (a : D) : Perm D := swap a (p a) * p

@[simp] lemma bypass_fixed (p : Perm D) (a : D) : bypass p a a = a := by
  simp [bypass]

lemma bypass_away (p : Perm D) (a x : D) (hx : x ≠ a) :
    bypass p a x = if p x = a then p a else p x := by
  by_cases he : p x = a
  · simp [bypass,he]
  · simp [bypass,swap_apply_of_ne_of_ne he (p.injective.ne hx),he]

lemma bypass_invariant (p : Perm D) (a x : D) : bypass p a x ≠ a ↔ x ≠ a := by
  have h := (bypass p a).apply_eq_iff_eq (x := x) (y := a)
  rw [bypass_fixed] at h
  exact not_congr h

def erase (p : Perm D) (a : D) : Perm {x : D // x ≠ a} :=
  (bypass p a).subtypePerm (bypass_invariant p a)

variable [Fintype D]

lemma bypass_orbits (p : Perm D) (a x y : D) (hx : x ≠ a) (hy : y ≠ a) :
    (bypass p a).SameCycle x y ↔ p.SameCycle x y := by
  by_cases ha : p a = a
  · simp only [bypass,ha,swap_self,← Equiv.Perm.one_def,one_mul]
  · have hq : ¬ (bypass p a).SameCycle (p a) a := by
      intro h
      exact ha (h.eq_of_right (bypass_fixed p a))
    have hmerge := sameCycle_setoid_merge_left (bypass p a) hq
    have he : swap (p a) a * bypass p a = p := by
      rw [bypass,swap_comm (p a) a,← mul_assoc,swap_mul_self,one_mul]
    rw [he] at hmerge
    have hxa : ¬ (bypass p a).SameCycle x a := fun h => hx (h.eq_of_right (bypass_fixed p a))
    have hya : ¬ (bypass p a).SameCycle y a := fun h => hy (h.eq_of_right (bypass_fixed p a))
    change SameCycle.setoid (bypass p a) x y ↔ SameCycle.setoid p x y
    rw [hmerge,glue_iff]
    have hxq : ¬ (SameCycle.setoid (bypass p a)) x a := hxa
    have hyq : ¬ (SameCycle.setoid (bypass p a)) y a := hya
    simp only [hxq,hyq,ite_false,Quotient.eq]

lemma erase_orbits (p : Perm D) (a : D) (x y : {x : D // x ≠ a}) :
    (erase p a).SameCycle x y ↔ p.SameCycle x.val y.val := by
  rw [erase,sameCycle_subtypePerm]
  exact bypass_orbits p a x.val y.val x.property y.property

lemma bypass_cycles (p : Perm D) (a : D) :
    cycles (bypass p a) = cycles p + if p a = a then 0 else 1 := by
  by_cases h : p a = a
  · simp only [bypass,h,swap_self,← Equiv.Perm.one_def,one_mul,ite_eq_left,add_zero]
  · rw [ite_eq_right h,bypass]
    exact cycles_split p (Ne.symm h) SameCycle.rfl.apply_right

lemma erase_cycles (p : Perm D) (a : D) :
    cycles (erase p a) = cycles p - if p a = a then 1 else 0 := by
  let s := (bypass p a).subtypePerm (p := fun x => ¬ x ≠ a)
    (fun x => not_congr (bypass_invariant p a x))
  have hc : cycles (bypass p a) = cycles (erase p a) + cycles s := by
    simpa only [cycles_eq_card_classes,erase,s] using
      (cycles_subtype_split (P := fun x => x ≠ a) (bypass p a) (bypass_invariant p a))
  have hs : s = 1 := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change bypass p a x.val = x.val
    have hx : x.val = a := by simpa using x.property
    rw [hx,bypass_fixed]
  have hsingle : cycles s = 1 := by
    let : Unique {x : D // ¬ x ≠ a} :=
      ⟨⟨a,by simp⟩,fun x => Subtype.ext (by simpa using x.property)⟩
    rw [hs]
    simp [cycles,defect]
  rw [hsingle,bypass_cycles] at hc
  split_ifs at hc ⊢ <;> omega

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PermErasePair
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*}

def OffPair (a b x : D) : Prop := x ≠ a ∧ x ≠ b

lemma offPair_invariant {p : Perm D} {a b : D} (ha : p a = a) (hb : p b = b) (x : D) :
    OffPair a b (p x) ↔ OffPair a b x := by
  change (p x ≠ a ∧ p x ≠ b) ↔ (x ≠ a ∧ x ≠ b)
  have h₁ : p x = a ↔ x = a := by simpa only [ha] using (p.apply_eq_iff_eq (x := x) (y := a))
  have h₂ : p x = b ↔ x = b := by simpa only [hb] using (p.apply_eq_iff_eq (x := x) (y := b))
  simp only [ne_eq,h₁,h₂]

variable [DecidableEq D]

lemma bypass_keeps_fixed (p : Perm D) {a b : D} (hab : a ≠ b) (hb : p b = b) :
    bypass p a b = b := by
  rw [bypass_away p a b hab.symm,hb,ite_eq_right hab.symm]

def bypassPair (p : Perm D) (a b : D) : Perm D := bypass (bypass p a) b

lemma bypassPair_a (p : Perm D) {a b : D} (hab : a ≠ b) : bypassPair p a b a = a :=
  bypass_keeps_fixed (bypass p a) hab.symm (bypass_fixed p a)
lemma bypassPair_b (p : Perm D) (a b : D) : bypassPair p a b b = b := bypass_fixed _ _

def erasePair (p : Perm D) {a b : D} (hab : a ≠ b) : Perm {x // OffPair a b x} :=
  (bypassPair p a b).subtypePerm (offPair_invariant (bypassPair_a p hab) (bypassPair_b p a b))

variable [Fintype D]

lemma erasePair_orbits (p : Perm D) {a b : D} (hab : a ≠ b)
    (x y : {x // OffPair a b x}) :
    (erasePair p hab).SameCycle x y ↔ p.SameCycle x.val y.val := by
  rw [erasePair,sameCycle_subtypePerm]
  change (bypass (bypass p a) b).SameCycle x.val y.val ↔ _
  rw [bypass_orbits _ _ _ _ x.property.2 y.property.2,
    bypass_orbits _ _ _ _ x.property.1 y.property.1]

lemma card_offPair {a b : D} (hab : a ≠ b) :
    Fintype.card {x : D // OffPair a b x} + 2 = Fintype.card D := by
  have hc : Fintype.card {x : D // ¬ OffPair a b x} = 2 := by
    rw [Fintype.card_of_subtype ({a,b} : Finset D) (by intro x; simp only [Finset.mem_insert,Finset.mem_singleton,OffPair]; tauto)]
    simp [hab]
  have h := Fintype.card_subtype_compl (OffPair a b)
  omega

lemma erasePair_cycles (p : Perm D) {a b : D} (hab : a ≠ b)
    (ha : p a ≠ a) (hb : bypass p a b ≠ b) : cycles (erasePair p hab) = cycles p := by
  let q := bypassPair p a b
  have hqA : q a = a := bypassPair_a p hab
  have hqB : q b = b := bypassPair_b p a b
  let s := q.subtypePerm (p := fun x => ¬ OffPair a b x)
    (fun x => not_congr (offPair_invariant hqA hqB x))
  have hc : cycles q = cycles (erasePair p hab) + cycles s := by
    simpa only [cycles_eq_card_classes,erasePair,q,s] using
      (cycles_subtype_split (P := OffPair a b) q (offPair_invariant hqA hqB))
  have hs : s = 1 := by
    ext x
    change q x.val = x.val
    have hx : x.val = a ∨ x.val = b := by
      have hh := x.property
      unfold OffPair at hh
      tauto
    rcases hx with hx|hx
    · rw [hx,hqA]
    · rw [hx,hqB]
  have hcard : Fintype.card {x : D // ¬ OffPair a b x} = 2 := by
    rw [Fintype.card_of_subtype ({a,b} : Finset D) (by intro x; simp only [Finset.mem_insert,Finset.mem_singleton,OffPair]; tauto)]
    simp [hab]
  have hsC : cycles s = 2 := by rw [hs]; simp [cycles,defect,hcard]
  have hqC : cycles q = cycles p + 2 := by
    change cycles (bypass (bypass p a) b) = _
    rw [bypass_cycles,bypass_cycles,ite_eq_right hb,ite_eq_right ha]
    omega
  rw [hsC,hqC] at hc
  omega

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.StepChain
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D A : Type*} [DecidableEq D] [Fintype D] [AddCommMonoid A]

/-- Common-side cancellation and backtrack removal retain the EXACT sum of
oriented elementary cone triangles, with arbitrary additive coefficients. -/
lemma sum_offPair {a b : D} (hab : a ≠ b) (q : D → A) (hq : q a + q b = 0) :
    ∑ x : {x // OffPair a b x}, q x.val = ∑ x : D, q x := by
  have hs := Finset.sum_compl_add_sum ({a,b} : Finset D) q
  have hc : ∑ x ∈ ({a,b} : Finset D), q x = 0 := by simp [hab,hq]
  rw [hc,add_zero] at hs
  rw [← hs]
  symm
  exact Finset.sum_subtype _ (by intro x; simp [OffPair]) q

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureUnderlyingGraph
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
namespace PictureMap
variable (M : PictureMap D)

/-- The vertices of the actual rotation system, without collapsing darts or
parallel edge copies. Only the associated simple adjacency ignores loops. -/
abbrev GraphVertex := Quotient (SameCycle.setoid M.vertex)

def vertexClass (x : D) : M.GraphVertex := Quotient.mk _ x

omit [DecidableEq D] [Fintype D] in
lemma vertexClass_eq_iff (x y : D) :
    M.vertexClass x = M.vertexClass y ↔ M.vertex.SameCycle x y :=
  Quotient.eq

/-- The underlying simple graph used in the planar-separator argument.
Its adjacency is induced by real edge copies of the rotation system. -/
def underlyingGraph : SimpleGraph M.GraphVertex where
  Adj v w := v ≠ w ∧ ∃ x : D, M.vertexClass x = v ∧ M.vertexClass (M.edge x) = w
  symm := ⟨by
    rintro v w ⟨hne,x,hx,he⟩
    exact ⟨hne.symm,M.edge x,he,by rw [M.edge_edge]; exact hx⟩⟩
  loopless := ⟨by rintro v ⟨h,_⟩; exact h rfl⟩

omit [DecidableEq D] [Fintype D] in
lemma underlying_adj_iff (v w : M.GraphVertex) :
    M.underlyingGraph.Adj v w ↔ v ≠ w ∧ ∃ x : D,
      M.vertexClass x = v ∧ M.vertexClass (M.edge x) = w := Iff.rfl

omit [DecidableEq D] in
/-- Distinct neighbors inject into actual incident darts. This is the exact
reason the multigraph valence bound also bounds the underlying simple degree. -/
theorem underlying_neighbor_card_le (v : M.GraphVertex) :
    Nat.card (M.underlyingGraph.neighborSet v) ≤ Nat.card {x : D // M.vertexClass x = v} := by
  let f : M.underlyingGraph.neighborSet v → {x : D // M.vertexClass x = v} := fun w =>
    ⟨w.property.2.choose,w.property.2.choose_spec.1⟩
  apply Nat.card_le_card_of_injective f
  intro a b hab
  apply Subtype.ext
  have hx : (f a).val = (f b).val := congrArg Subtype.val hab
  exact a.property.2.choose_spec.2.symm.trans
    ((congrArg (fun x => M.vertexClass (M.edge x)) hx).trans b.property.2.choose_spec.2)

def vertex_fiber_equiv (x : D) :
    {y : D // M.vertexClass y = M.vertexClass x} ≃ {y : D // M.vertex.SameCycle x y} :=
  Equiv.subtypeEquivRight fun y => (M.vertexClass_eq_iff y x).trans sameCycle_comm

lemma underlying_neighbor_card_le_cycle (x : D) :
    Nat.card (M.underlyingGraph.neighborSet (M.vertexClass x)) ≤
      Fintype.card {y : D // M.vertex.SameCycle x y} := by
  have h := M.underlying_neighbor_card_le (M.vertexClass x)
  rw [Nat.card_congr (M.vertex_fiber_equiv x)] at h
  simpa only [Nat.card_eq_fintype_card] using h

omit [DecidableEq D] in
lemma components_le_underlying_reachable :
    M.components ≤ Setoid.comap M.vertexClass M.underlyingGraph.reachableSetoid := by
  apply sup_le
  · intro x y h
    change M.underlyingGraph.Reachable (M.vertexClass x) (M.vertexClass y)
    rw [(M.vertexClass_eq_iff x y).mpr h]
  · apply sameCycle_le_of_apply
    intro x
    change M.underlyingGraph.Reachable (M.vertexClass x) (M.vertexClass (M.edge x))
    by_cases h : M.vertexClass x = M.vertexClass (M.edge x)
    · rw [h]
    · exact SimpleGraph.Adj.reachable ⟨h,x,rfl,rfl⟩

/-- Sending each rotation vertex to its true connected component. -/
def graphComponent : M.GraphVertex → Quotient M.components :=
  Quotient.map id (fun _ _ h => M.vertex_le_components h)

omit [DecidableEq D] [Fintype D] in
lemma graphComponent_adj {v w : M.GraphVertex} (h : M.underlyingGraph.Adj v w) :
    M.graphComponent v = M.graphComponent w := by
  obtain ⟨hne,x,rfl,rfl⟩ := h
  exact Quotient.sound (M.edge_le_components SameCycle.rfl.apply_right)

omit [DecidableEq D] [Fintype D] in
lemma graphComponent_reachable {v w : M.GraphVertex} (h : M.underlyingGraph.Reachable v w) :
    M.graphComponent v = M.graphComponent w := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h p ih => exact (M.graphComponent_adj h).trans ih

omit [DecidableEq D] in
/-- Simple-graph reachability is exactly connectivity of the actual side
identifications, not an additional assumption about a planar drawing. -/
theorem underlying_reachable_iff (x y : D) :
    M.underlyingGraph.Reachable (M.vertexClass x) (M.vertexClass y) ↔ M.components x y := by
  constructor
  · intro h
    exact Quotient.exact (M.graphComponent_reachable h)
  · intro h; exact M.components_le_underlying_reachable h

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureBoundaryParity
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

/-- A cyclic word cannot have just one change of color. The colors need not
be Boolean; the proof counts the occurrences of the color at the exceptional
position. This is the literal rotation-system boundary conservation law. -/
lemma perm_transition_not_unique {C : Type*} (p : Perm D) (color : D → C) (x : D)
    (hx : color (p x) ≠ color x) :
    ∃ y : D, y ≠ x ∧ p.SameCycle x y ∧ color (p y) ≠ color y := by
  classical
  by_contra h
  push Not at h
  let V := {y : D // p.SameCycle x y}
  let z : V := ⟨x,SameCycle.rfl⟩
  let r : Perm V := p.subtypePerm (fun y => sameCycle_apply_right)
  let f : V → ℕ := fun y => if color y.val = color x then 1 else 0
  have hz : f z = 1 := by simp [f,z]
  have hrz : f (r z) = 0 := by
    change (if color (p x) = color x then 1 else 0) = 0
    simp only [ite_eq_right hx]
  have hrest : ∀ y ∈ (Finset.univ : Finset V).erase z, f (r y) = f y := by
    intro y hy
    have hne : y.val ≠ x := fun he => (Finset.mem_erase.mp hy).1 (Subtype.ext he)
    have hc := h y.val hne y.property
    change (if color (p y.val) = color x then 1 else 0) =
      (if color y.val = color x then 1 else 0)
    rw [hc]
  have hs := Equiv.sum_comp r f
  have hs₁ := Finset.sum_erase_add (Finset.univ : Finset V) (f ∘ r) (Finset.mem_univ z)
  have hs₂ := Finset.sum_erase_add (Finset.univ : Finset V) f (Finset.mem_univ z)
  have he : ∑ y ∈ (Finset.univ : Finset V).erase z, (f ∘ r) y =
      ∑ y ∈ (Finset.univ : Finset V).erase z, f y := by
    apply Finset.sum_congr rfl
    exact hrest
  change (∑ y ∈ (Finset.univ : Finset V).erase z, (f ∘ r) y) + f (r z) = _ at hs₁
  rw [he,hrz] at hs₁
  rw [hz] at hs₂
  change (∑ y : V, f (r y)) = ∑ y : V, f y at hs
  simp only [Function.comp_apply] at hs₁
  omega

namespace PictureMap
variable (M : PictureMap D)

/-- If a coloring is constant around faces, every vertex incident to a
color-boundary edge has at least TWO distinct incident boundary darts.
Parallel edges and loops are retained; there is no simple-graph assumption. -/
theorem boundary_dart_not_unique {C : Type*} (color : D → C)
    (hface : ∀ x, color (M.face x) = color x) (x : D)
    (hx : color (M.edge x) ≠ color x) :
    ∃ y : D, y ≠ x ∧ M.vertexClass y = M.vertexClass x ∧
      color (M.edge y) ≠ color y := by
  have hv : ∀ y, color (M.vertex y) = color (M.edge y) := by
    intro y
    exact hface (M.edge y)
  obtain ⟨y,hne,hcycle,hy⟩ := perm_transition_not_unique M.vertex color x (by rwa [hv])
  refine ⟨y,hne,(M.vertexClass_eq_iff y x).mpr hcycle.symm,?_⟩
  rwa [hv] at hy

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureVertexCut
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D I : Type*} [DecidableEq D] [Fintype D] [Fintype I]
namespace PictureMap
variable (M : PictureMap D)

omit [DecidableEq D] in
lemma incident_darts_card (S : Finset M.GraphVertex) :
    Nat.card {x : D // M.vertexClass x ∈ S} =
      ∑ v : S, Nat.card {x : D // M.vertexClass x = v.val} := by
  let e : {x : D // M.vertexClass x ∈ S} ≃
      (v : S) × {x : D // M.vertexClass x = v.val} := {
    toFun := fun x => ⟨⟨M.vertexClass x.val,x.property⟩,x.val,rfl⟩
    invFun := fun x => ⟨x.2.val,by rw [x.2.property]; exact x.1.property⟩
    left_inv := fun _ => rfl
    right_inv := by rintro ⟨⟨v,hv⟩,x,hx⟩; cases hx; rfl }
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]

omit [DecidableEq D] [Fintype I] in
/-- Recover the true multigraph cut count from a vertex separator in the
underlying simple graph. Every unordered edge copy is retained; multiple
contacts inject into distinct incident darts of separator vertices. -/
theorem relative_cuts_le_separator (active : D → Prop) (part : M.GraphVertex → I)
    (S : Finset M.GraphVertex) (d : ℕ)
    (hdegree : ∀ v ∈ S, Nat.card {x : D // M.vertexClass x = v} ≤ d)
    (hhit : ∀ x, active x → active (M.edge x) →
      part (M.vertexClass x) ≠ part (M.vertexClass (M.edge x)) →
      M.vertexClass x ∈ S ∨ M.vertexClass (M.edge x) ∈ S) :
    Fintype.card (RelativeCutContact M active (part ∘ M.vertexClass)) ≤ d * S.card := by
  let f : RelativeCutContact M active (part ∘ M.vertexClass) →
      {x : D // M.vertexClass x ∈ S} := fun x =>
    if h : M.vertexClass x.val ∈ S then ⟨x.val,h⟩ else
      ⟨M.edge x.val,(hhit x.val x.property.1 x.property.2.1 x.property.2.2.1).resolve_left h⟩
  have hf : Function.Injective f := by
    intro x y heq
    have he := congrArg Subtype.val heq
    apply Subtype.ext
    dsimp only [f] at he
    split_ifs at he with hx hy hy
    · exact he
    · have hxlt := x.property.2.2.2
      have hylt := y.property.2.2.2
      change x.val = M.edge y.val at he
      have hh : M.number (M.edge y.val) < M.number y.val := by
        simpa only [he,M.edge_edge] using hxlt
      exact (lt_asymm hylt hh).elim
    · have hxlt := x.property.2.2.2
      have hylt := y.property.2.2.2
      change M.edge x.val = y.val at he
      have hh : M.number (M.edge x.val) < M.number x.val := by
        simpa only [← he,M.edge_edge] using hylt
      exact (lt_asymm hxlt hh).elim
    · exact M.edge.injective he
  have h1 := Nat.card_le_card_of_injective f hf
  have h2 : Nat.card {x : D // M.vertexClass x ∈ S} ≤ d * S.card := by
    rw [M.incident_darts_card]
    calc
      _ ≤ ∑ _v : S, d := Finset.sum_le_sum (fun v _ => hdegree v.val v.property)
      _ = d * S.card := by simp [mul_comm]
  simpa only [Nat.card_eq_fintype_card] using h1.trans h2

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SubpairingGraph
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

omit [Fintype D] in
lemma swaps_fix_of_outside (l : List (D × D)) (x : D)
    (h : ∀ ab ∈ l, x ≠ ab.1 ∧ x ≠ ab.2) : swaps l x = x := by
  induction l with
  | nil => rfl
  | cons ab l ih =>
    change swap ab.1 ab.2 (swaps l x) = x
    rw [ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    exact swap_apply_of_ne_of_ne (h ab List.mem_cons_self).1
      (h ab List.mem_cons_self).2

namespace PictureMap
variable (M : PictureMap D) (q : Perm D) (hq : q*q = 1)

def subpairingGraph : SimpleGraph M.GraphVertex where
  Adj v w := v ≠ w ∧ ∃ x : D, M.vertexClass x = v ∧ M.vertexClass (q x) = w
  symm := ⟨by
    rintro v w ⟨hne,x,hx,he⟩
    refine ⟨hne.symm,q x,he,?_⟩
    have hh : q (q x) = x := congrArg (fun p : Perm D => p x) hq
    rw [hh]; exact hx⟩
  loopless := ⟨by rintro v ⟨h,_⟩; exact h rfl⟩

omit [DecidableEq D] in
lemma subpairing_reachable (x y : D)
    (h : (SameCycle.setoid M.vertex ⊔ SameCycle.setoid q) x y) :
    (M.subpairingGraph q hq).Reachable (M.vertexClass x) (M.vertexClass y) := by
  have hle : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q ≤
      Setoid.comap M.vertexClass (M.subpairingGraph q hq).reachableSetoid := by
    apply sup_le
    · intro a b hab
      change (M.subpairingGraph q hq).Reachable (M.vertexClass a) (M.vertexClass b)
      rw [(M.vertexClass_eq_iff a b).mpr hab]
    · apply sameCycle_le_of_apply
      intro a
      change (M.subpairingGraph q hq).Reachable (M.vertexClass a) (M.vertexClass (q a))
      by_cases he : M.vertexClass a = M.vertexClass (q a)
      · rw [he]
      · exact SimpleGraph.Adj.reachable ⟨he,a,rfl,rfl⟩
  exact hle h

omit [DecidableEq D] in
lemma subpairing_connected [Nonempty D]
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤) :
    (M.subpairingGraph q hq).Connected := by
  have : Nonempty M.GraphVertex := ⟨M.vertexClass (Classical.arbitrary D)⟩
  apply SimpleGraph.Connected.mk
  intro v w
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective v
  obtain ⟨y,rfl⟩ := Quotient.mk_surjective w
  apply M.subpairing_reachable q hq x y
  rw [hspan]; trivial

lemma subpairing_edge_card_le (l : List (D × D)) (hl : swaps l = q)
    (hpairs : ∀ ab ∈ l, q ab.1 = ab.2) :
    Nat.card (M.subpairingGraph q hq).edgeSet ≤ l.length := by
  classical
  let f : D × D → Sym2 M.GraphVertex := fun ab => s(M.vertexClass ab.1,M.vertexClass ab.2)
  have hsub : (M.subpairingGraph q hq).edgeFinset ⊆ l.toFinset.image f := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf v w =>
      have hadj : (M.subpairingGraph q hq).Adj v w := by simpa using he
      obtain ⟨hne,x,rfl,rfl⟩ := hadj
      have hqx : q x ≠ x := fun hh => hne (congrArg M.vertexClass hh.symm)
      have hex : ∃ ab ∈ l, x = ab.1 ∨ x = ab.2 := by
        by_contra h
        push Not at h
        exact hqx (hl ▸ swaps_fix_of_outside l x h)
      obtain ⟨ab,hab,ha | hb⟩ := hex
      · apply Finset.mem_image.mpr
        refine ⟨ab,List.mem_toFinset.mpr hab,?_⟩
        dsimp only [f]
        rw [ha,hpairs ab hab]
      · apply Finset.mem_image.mpr
        refine ⟨ab,List.mem_toFinset.mpr hab,?_⟩
        have hh : q ab.2 = ab.1 := by
          rw [← hpairs ab hab]
          exact congrArg (fun p : Perm D => p ab.1) hq
        dsimp only [f]
        rw [hb,hh,Sym2.eq_swap]
  calc
    Nat.card (M.subpairingGraph q hq).edgeSet = (M.subpairingGraph q hq).edgeFinset.card := by
      rw [Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card]
    _ ≤ (l.toFinset.image f).card := Finset.card_le_card hsub
    _ ≤ l.toFinset.card := Finset.card_image_le
    _ ≤ l.length := List.toFinset_card_le l

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PlanarPartitionBridge
section
namespace OAI

universe u

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open Finset
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace CutPartition
variable {G : SimpleGraph V} {U : Finset V} {K : ℕ} (P : CutPartition G U K)

abbrev Label := ↑(Finset.univ.image P.label)
def finiteLabel (v : V) : P.Label :=
  ⟨P.label v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩

omit [DecidableEq V] in
lemma finiteLabel_small (i : P.Label) :
    (U.filter (fun x => P.finiteLabel x = i)).card ≤ K := by
  have he : U.filter (fun x => P.finiteLabel x = i) = U.filter (fun x => P.label x = i.val) := by
    ext x
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => Subtype.ext_iff)
  rw [he]
  exact P.small _

end CutPartition
end HyperbolicObstruction.PlanarRecursion

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable

/-- Full uniform partition-to-multigraph-cut bridge. The required planar
separator producer remains EXPLICIT in the hypothesis; this theorem proves
all its downstream recursion, finite labeling and parallel-edge accounting.
The cutoff is chosen before the graph, its dart type, and its active carrier. -/
theorem uniform_relative_cut_partition (c : ℝ) (d : ℕ) (eta : ℝ)
    (hc : 0 ≤ c) (heta : 0 < eta) :
    ∃ K : ℕ, 0 < K ∧ ∀ (D : Type u) [Fintype D] [DecidableEq D] (M : PictureMap D),
      HasBalancedSeparators M.underlyingGraph c → ∀ U : Finset M.GraphVertex,
      (∀ v ∈ U, Nat.card {x : D // M.vertexClass x = v} ≤ d) →
      ∃ (I : Type) (_ : Fintype I) (part : M.GraphVertex → I),
        (∀ i, (U.filter (fun x => part x = i)).card ≤ K) ∧
        (Fintype.card (RelativeCutContact M (fun x => M.vertexClass x ∈ U)
          (part ∘ M.vertexClass)) : ℝ) ≤ eta * U.card := by
  obtain ⟨K,hK,huniform⟩ := uniform_bounded_partition c d eta hc (by positivity) heta
  refine ⟨K,hK,?_⟩
  intro D _ _ M hsep U hdegree
  classical
  obtain ⟨P,hP⟩ := huniform M.GraphVertex M.underlyingGraph hsep U
  refine ⟨P.Label,inferInstance,P.finiteLabel,?_,?_⟩
  · intro i
    convert P.finiteLabel_small i using 1
    congr 1
    ext x
    simp only [Finset.mem_filter]
  ·
    have hcut := M.relative_cuts_le_separator (fun x => M.vertexClass x ∈ U)
      P.finiteLabel P.removed d (fun v hv => hdegree v (P.removed_subset hv)) ?_
    · have hcR : (Fintype.card (RelativeCutContact M (fun x => M.vertexClass x ∈ U)
          (P.finiteLabel ∘ M.vertexClass)) : ℝ) ≤ d * (P.removed.card : ℝ) := by
        exact_mod_cast hcut
      exact hcR.trans hP
    · intro x hx he hne
      by_contra h
      push Not at h
      have hlabels := P.edge_const (M.vertexClass x) hx (M.vertexClass (M.edge x)) he
        (show M.underlyingGraph.Adj (M.vertexClass x) (M.vertexClass (M.edge x)) from
          ⟨fun hh => hne (congrArg P.finiteLabel hh),x,rfl,rfl⟩) h.1 h.2
      exact hne (Subtype.ext hlabels)

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureDual
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
namespace PictureMap
variable {D : Type*} (P : PictureMap D)

/-- Literal rotation-system duality: faces and vertices exchange, while
individual edge-side copies and their pairing are unchanged. -/
def dual : PictureMap D where
  face := P.vertex
  edge := P.edge
  edge_sq := P.edge_sq
  edge_ne := P.edge_ne

@[simp] lemma dual_edge : P.dual.edge = P.edge := rfl
@[simp] lemma dual_face : P.dual.face = P.vertex := rfl
@[simp] lemma dual_vertex : P.dual.vertex = P.face := by
  change (P.face * P.edge) * P.edge = P.face
  rw [mul_assoc,P.edge_sq,mul_one]
@[simp] lemma dual_dual : P.dual.dual = P := by
  cases P
  simp only [dual,vertex,mul_assoc]
  congr 1
  rename_i f e hs hn
  rw [hs,mul_one]

variable [Fintype D]

lemma dual_components : P.dual.components = P.components := by
  apply le_antisymm
  · apply P.dual.components_le
    · intro x
      exact P.vertex_le_components (SameCycle.rfl.apply_right)
    · intro x
      exact P.edge_le_components (SameCycle.rfl.apply_right)
  · apply P.components_le
    · intro x
      apply P.dual.vertex_le_components
      rw [P.dual_vertex]
      exact SameCycle.rfl.apply_right
    · intro x
      exact P.dual.edge_le_components (SameCycle.rfl.apply_right)

variable [DecidableEq D]

@[simp] lemma dual_euler : P.dual.euler = P.euler := by
  simp only [euler,dual_vertex,dual_face]
  omega

lemma dual_genusZero (h : P.GenusZero) : P.dual.GenusZero := by
  change P.dual.euler = 2 * (Nat.card (Quotient P.dual.components) : ℤ)
  rw [P.dual_euler,P.dual_components]
  exact h

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltageTriangleHomotopy
section
namespace OAI

/-! Extend the SAME coherent lifted graph contraction over each actual closed
triangle. Its terminal map is based along all three sides. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open TriangleSquare SquareBoundaryExtension TriangleHomotopyExtension
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)
  [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)

omit [Fintype V] [LinearOrder V] [TopologicalSpace G] [DiscreteTopology G]
    [SimplyConnectedSpace v.TotalSpace] in
lemma triangle_voltage {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G) :
    (g*v.value a b)*v.value b c = g*v.value a c := by
  rw [mul_assoc,v.triangle a b c h]

variable {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G)
def triangleSides : SquareBoundaryExtension.Data (X := v.TotalSpace) where
  side q := if q.1 = 0 then
      if q.2 then v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b)
      else v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g
    else if q.2 then (v.vertexTrack z c (g*v.value a c)).toContinuousMap.comp ⟨Prod.fst,continuous_fst⟩
      else v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g
  corner t i j := by
    cases i <;> cases j <;> dsimp [endpoint]
    · rw [v.edgeHomotopy_left,v.edgeHomotopy_left]
    · rw [v.edgeHomotopy_right]
    · rw [v.edgeHomotopy_left,v.edgeHomotopy_right]
    · rw [v.edgeHomotopy_right,v.triangle_voltage h]

lemma triangleSides_initial (q : Fin 2 × Bool) (w : Fin 2 → I)
    (hw : w q.1 = endpoint q.2) :
    (v.triangleSides z h g).side q (0,w (other q.1)) = v.triangleLift h g (quotient (pairCube w)) := by
  rcases q with ⟨i,j⟩
  fin_cases i <;> cases j <;> dsimp [triangleSides,other,pairCube,endpoint] at hw ⊢
  · change v.edgeHomotopy z _ g (0,w 1) = v.triangleLift h g (quotient (w 0,w 1))
    rw [v.edgeHomotopy_initial,hw,v.triangleLift_left]
  · change v.edgeHomotopy z _ (g*v.value a b) (0,w 1) = v.triangleLift h g (quotient (w 0,w 1))
    rw [v.edgeHomotopy_initial,hw,v.triangleLift_right]
  · change v.edgeHomotopy z _ g (0,w 0) = v.triangleLift h g (quotient (w 0,w 1))
    rw [v.edgeHomotopy_initial,hw,v.triangleLift_bottom]
  · rw [Path.source]
    change v.vertexLift c (g*v.value a c) = v.triangleLift h g (quotient (w 0,w 1))
    rw [hw,quotient_one,←quotient_one (1:I),v.triangleLift_right,Path.target,v.triangle_voltage h]

lemma triangleSides_top (t s : I) :
    (v.triangleSides z h g).side (1,true) (t,s) = (v.triangleSides z h g).side (1,true) (t,0) := rfl

def triangleHomotopy : C(I × Triangle,v.TotalSpace) :=
  TriangleHomotopyExtension.extend (v.triangleLift h g) (v.triangleSides z h g)
    (v.triangleSides_initial z h g) (v.triangleSides_top z h g)

lemma triangleHomotopy_initial (w : Triangle) : v.triangleHomotopy z h g (0,w) = v.triangleLift h g w :=
  TriangleHomotopyExtension.extend_initial _ _ _ _ w
lemma triangleHomotopy_bottom (t s : I) :
    v.triangleHomotopy z h g (t,quotient (s,0)) =
    v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g (t,s) :=
  TriangleHomotopyExtension.extend_bottom _ _ _ _ t s
lemma triangleHomotopy_left (t s : I) :
    v.triangleHomotopy z h g (t,quotient (0,s)) =
    v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g (t,s) :=
  TriangleHomotopyExtension.extend_left _ _ _ _ t s
lemma triangleHomotopy_right (t s : I) :
    v.triangleHomotopy z h g (t,quotient (1,s)) =
    v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b) (t,s) :=
  TriangleHomotopyExtension.extend_right _ _ _ _ t s

def basedTriangle : C(Triangle,v.TotalSpace) := (v.triangleHomotopy z h g).comp ⟨fun w => (1,w),by fun_prop⟩
lemma basedTriangle_bottom (s : I) : v.basedTriangle z h g (quotient (s,0)) = z := by
  change v.triangleHomotopy z h g (1,_) = _
  rw [v.triangleHomotopy_bottom,v.edgeHomotopy_final]
lemma basedTriangle_left (s : I) : v.basedTriangle z h g (quotient (0,s)) = z := by
  change v.triangleHomotopy z h g (1,_) = _
  rw [v.triangleHomotopy_left,v.edgeHomotopy_final]
lemma basedTriangle_right (s : I) : v.basedTriangle z h g (quotient (1,s)) = z := by
  change v.triangleHomotopy z h g (1,_) = _
  rw [v.triangleHomotopy_right,v.edgeHomotopy_final]

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltageEdgeCorrection
section
namespace OAI

/-! Choose representatives of a directed pi2-cochain with LITERAL spatial
reversal, so corrected edge prisms agree as maps, not merely as classes. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open HSpacePathObstruction
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G) (z : v.TotalSpace)
local notation "e" => Path.refl z
abbrev LoopClass := FundamentalGroup (Path z z) e

def loopRepresentative (c : v.LoopClass z) : Path e e :=
  (Path.Homotopic.Quotient.mk_surjective c.toPath).choose
omit [LinearOrder V] in
lemma loopRepresentative_class (c : v.LoopClass z) : loopClass (v.loopRepresentative z c) = c :=
  CategoryTheory.End.ext (Path.Homotopic.Quotient.mk_surjective c.toPath).choose_spec

variable (L : G → V → V → v.LoopClass z)
  (hs : ∀ g a, L g a a = 1)
  (hr : ∀ {a b}, {a,b} ∈ K.faces → ∀ g, L (g*v.value a b) b a = (L g a b)⁻¹)

def correctionLoop {a b : V} (_ : {a,b} ∈ K.faces) (g : G) : Path e e :=
  if a = b then Path.refl e else if a < b then v.loopRepresentative z (L g a b)
  else LoopSpaceReversal.reverse z (v.loopRepresentative z (L (g*v.value a b) b a))

include hs hr in
lemma correctionLoop_class {a b : V} (h : {a,b} ∈ K.faces) (g : G) :
    loopClass (v.correctionLoop z L h g) = L g a b := by
  unfold correctionLoop
  split_ifs with hab hlt
  · subst b; exact (hs g a).symm
  · exact v.loopRepresentative_class z _
  · rw [LoopSpaceReversal.reverse_class,v.loopRepresentative_class,hr h g,inv_inv]

lemma correctionLoop_reverse {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t s : I) :
    v.correctionLoop z L (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h)
      (g*v.value a b) t s = v.correctionLoop z L h g t (unitInterval.symm s) := by
  by_cases hab : a = b
  · subst b; simp only [correctionLoop,ite_true,eq_self]; rfl
  by_cases hlt : a < b
  · have hnl : ¬ b < a := not_lt_of_gt hlt
    simp only [correctionLoop,hab,Ne.symm hab,ite_false,hlt,hnl,ite_true]
    rw [v.value_reverse_mul h]
    rfl
  · have hgt : b < a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hab)
    simp only [correctionLoop,hab,Ne.symm hab,ite_false,hlt,hgt,ite_true]
    rw [LoopSpaceReversal.reverse_apply,unitInterval.symm_symm]

def correctionSquare {a b : V} (h : {a,b} ∈ K.faces) (g : G) : C(I × I,v.TotalSpace) :=
  ⟨fun ts => ((Path.refl e).trans (v.correctionLoop z L h g)) ts.1 ts.2,
    Path.continuous_uncurry_iff.mpr (Path.refl e |>.trans (v.correctionLoop z L h g)).continuous⟩

lemma correctionSquare_reverse {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t s : I) :
    v.correctionSquare z L (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h)
      (g*v.value a b) (t,s) = v.correctionSquare z L h g (t,unitInterval.symm s) := by
  simp only [correctionSquare,ContinuousMap.coe_mk,Path.trans_apply]
  split_ifs
  · rfl
  · exact v.correctionLoop_reverse z L h g _ s

lemma correctionSquare_initial {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.correctionSquare z L h g (0,s) = z := by simp [correctionSquare]
lemma correctionSquare_final {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.correctionSquare z L h g (1,s) = z := by simp [correctionSquare]

def correctionEdgeData : v.EdgeData (X := v.TotalSpace) where
  vertex _ _ _ := z
  edge h g t s := v.correctionSquare z L h g (t,s)
  left h g t := by change ((Path.refl e).trans (v.correctionLoop z L h g)) t 0 = z; exact Path.source _
  right h g t := by change ((Path.refl e).trans (v.correctionLoop z L h g)) t 1 = z; exact Path.target _
  collapsed a g t s := by
    change ((Path.refl e).trans (v.correctionLoop z L (edge_self K a) g)) t s = z
    simp only [correctionLoop,ite_true,eq_self,Path.refl_trans_refl]; rfl
  reversed := v.correctionSquare_reverse z L

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltageTriangleContraction
section
namespace OAI

/-! A literal contracting prism on each lifted triangle once its genuine pi2
obstruction is the coboundary of the constructed directed cochain. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open TriangleSquare HSpacePathObstruction
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)
  [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)
  (L : G → V → V → v.LoopClass z)
  (hs : ∀ g a, L g a a = 1)
  (hr : ∀ {a b}, {a,b} ∈ K.faces → ∀ g, L (g*v.value a b) b a = (L g a b)⁻¹)

def correctedEdge {a b : V} (h : {a,b} ∈ K.faces) (g : G) : C(I × I,v.TotalSpace) :=
  PrismConcat.concat (v.edgeHomotopy z h g) (v.correctionSquare z L h g)
    (fun s => (v.edgeHomotopy_final z h g s).trans (v.correctionSquare_initial z L h g s).symm)

lemma correctedEdge_agree {a b c d : V} (h : {a,b} ∈ K.faces) (h' : {c,d} ∈ K.faces)
    (g k : G) (t s r : I) (he : v.edgeLift h g s = v.edgeLift h' k r) :
    v.correctedEdge z L h g (t,s) = v.correctedEdge z L h' k (t,r) :=
  PrismConcat.agree _ _ _ _ _ _ s r
    (fun t => v.edgeHomotopy_agree z h h' g k t s r he)
    (fun t => (v.correctionEdgeData z L).agree h h' g k t s r he) t
lemma correctedEdge_initial {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.correctedEdge z L h g (0,s) = v.edgeLift h g s := by
  rw [correctedEdge,PrismConcat.initial,v.edgeHomotopy_initial]
lemma correctedEdge_final {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.correctedEdge z L h g (1,s) = z := by
  rw [correctedEdge,PrismConcat.final,v.correctionSquare_final]

lemma correctedEdge_fixed (a : V) (g : G) (he : v.vertexLift a g = z) (t r : I) :
    v.correctedEdge z L (edge_self K a) g (t,r) = z := by
  apply PrismConcat.constant_at
  · intro t
    change v.edgeHomotopy z (edge_self K a) g (t,r) = z
    simp only [edgeHomotopy,ite_true,eq_self]
    exact v.vertexTrack_fixed z a g he t
  · intro t
    change ((Path.refl (Path.refl z)).trans (v.correctionLoop z L (edge_self K a) g)) t r = z
    simp only [correctionLoop,ite_true,eq_self,Path.refl_trans_refl]
    rfl

variable {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G)
abbrev triangleObstruction : v.LoopClass z :=
  BasedTriangleContraction.theta z (v.basedTriangle z h g)
    (v.basedTriangle_bottom z h g) (v.basedTriangle_left z h g) (v.basedTriangle_right z h g)
variable (hL : L g a c * v.triangleObstruction z h g = L g a b * L (g*v.value a b) b c)

include hs hr hL in
lemma triangleLoops_correct :
    loopClass (v.correctionLoop z L (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g) *
      v.triangleObstruction z h g =
    loopClass (v.correctionLoop z L (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g) *
    loopClass (v.correctionLoop z L (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b)) := by
  simp only [v.correctionLoop_class z L hs hr]
  exact hL

def terminalContraction : C(I × Triangle,v.TotalSpace) :=
  BasedTriangleContraction.contraction z (v.basedTriangle z h g)
    (v.basedTriangle_bottom z h g) (v.basedTriangle_left z h g) (v.basedTriangle_right z h g)
    (v.correctionLoop z L (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g)
    (v.correctionLoop z L (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g)
    (v.correctionLoop z L (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b))
    (v.triangleLoops_correct z L hs hr h g hL)
lemma terminalContraction_initial (p : Triangle) :
    v.terminalContraction z L hs hr h g hL (0,p) = v.basedTriangle z h g p :=
  BasedTriangleContraction.contraction_initial _ _ _ _ _ _ _ _ _ p
lemma terminalContraction_final (p : Triangle) : v.terminalContraction z L hs hr h g hL (1,p) = z :=
  BasedTriangleContraction.contraction_final _ _ _ _ _ _ _ _ _ p
lemma terminalContraction_bottom (t s : I) :
    v.terminalContraction z L hs hr h g hL (t,quotient (s,0)) =
      v.correctionSquare z L (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g (t,s) :=
  BasedTriangleContraction.contraction_bottom _ _ _ _ _ _ _ _ _ t s
lemma terminalContraction_left (t s : I) :
    v.terminalContraction z L hs hr h g hL (t,quotient (0,s)) =
      v.correctionSquare z L (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g (t,s) :=
  BasedTriangleContraction.contraction_left _ _ _ _ _ _ _ _ _ t s
lemma terminalContraction_right (t s : I) :
    v.terminalContraction z L hs hr h g hL (t,quotient (1,s)) =
      v.correctionSquare z L (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b) (t,s) :=
  BasedTriangleContraction.contraction_right _ _ _ _ _ _ _ _ _ t s

def correctedTriangle : C(I × Triangle,v.TotalSpace) :=
  PrismConcat.concat (v.triangleHomotopy z h g) (v.terminalContraction z L hs hr h g hL)
    (fun p => (v.terminalContraction_initial z L hs hr h g hL p).symm)
lemma correctedTriangle_initial (p : Triangle) :
    v.correctedTriangle z L hs hr h g hL (0,p) = v.triangleLift h g p :=
  (PrismConcat.initial (v.triangleHomotopy z h g) (v.terminalContraction z L hs hr h g hL)
    (fun q => (v.terminalContraction_initial z L hs hr h g hL q).symm) p).trans
      (v.triangleHomotopy_initial z h g p)
lemma correctedTriangle_final (p : Triangle) : v.correctedTriangle z L hs hr h g hL (1,p) = z :=
  (PrismConcat.final (v.triangleHomotopy z h g) (v.terminalContraction z L hs hr h g hL)
    (fun q => (v.terminalContraction_initial z L hs hr h g hL q).symm) p).trans
      (v.terminalContraction_final z L hs hr h g hL p)
lemma correctedTriangle_bottom (t s : I) :
    v.correctedTriangle z L hs hr h g hL (t,quotient (s,0)) =
      v.correctedEdge z L (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g (t,s) :=
  PrismConcat.agree _ _ _ _ _ _ _ _ (fun t => v.triangleHomotopy_bottom z h g t s)
    (fun t => v.terminalContraction_bottom z L hs hr h g hL t s) t
lemma correctedTriangle_left (t s : I) :
    v.correctedTriangle z L hs hr h g hL (t,quotient (0,s)) =
      v.correctedEdge z L (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g (t,s) :=
  PrismConcat.agree _ _ _ _ _ _ _ _ (fun t => v.triangleHomotopy_left z h g t s)
    (fun t => v.terminalContraction_left z L hs hr h g hL t s) t
lemma correctedTriangle_right (t s : I) :
    v.correctedTriangle z L hs hr h g hL (t,quotient (1,s)) =
      v.correctedEdge z L (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b) (t,s) :=
  PrismConcat.agree _ _ _ _ _ _ _ _ (fun t => v.triangleHomotopy_right z h g t s)
    (fun t => v.terminalContraction_right z L hs hr h g hL t s) t

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PolygonTriangles
section
namespace OAI

/-! Literal ordered collar triangles and exhaustivity of their two-dimensional
faces. No uniqueness of polygon vertices is presumed. -/
noncomputable section

namespace HyperbolicObstruction.FinitePolygonModel.Data
open FinitePolyhedron FinitePolyhedron.Voltage
variable {V E C : Type*}
  [DecidableEq V] [DecidableEq E] [DecidableEq C] (P : Data V E C)

def collarB (q : P.Position) (j : Fin 3) : P.Vertex :=
  if j.val = 0 then P.base q else P.outer (P.next q)
def collarC (q : P.Position) (j : Fin 3) : P.Vertex :=
  if j.val = 2 then P.apex q.1 else P.base (P.next q)
lemma collarFace_eq (q : P.Position) (j : Fin 3) :
    P.collarFace q j = {P.outer q,P.collarB q j,P.collarC q j} := by
  fin_cases j <;> simp [collarFace,collarB,collarC]
lemma collar_mem (q : P.Position) (j : Fin 3) :
    {P.outer q,P.collarB q j,P.collarC q j} ∈ P.complex.faces := by
  rw [←P.collarFace_eq]
  exact P.facet_face (.inr (q,j))
omit [DecidableEq V] [DecidableEq E] [DecidableEq C] in
lemma collar_injective (q : P.Position) (j : Fin 3) :
    Function.Injective ![P.outer q,P.collarB q j,P.collarC q j] := by
  obtain ⟨a,ha⟩ := P.base_graph q
  obtain ⟨b,hb⟩ := P.base_graph (P.next q)
  have hn := P.base_ne_next q
  have hq := P.next_ne q
  fin_cases j <;> simp only [collarB,collarC]
  all_goals apply three_injective
  all_goals first
    | assumption
    | solve | simp [ha,hb,outer,apex,graph]
    | simpa [outer,eq_comm] using hq

lemma three_face_collar {s : Finset P.Vertex} (hs : s ∈ P.complex.faces) (hc : s.card = 3) :
    ∃ q j, s = P.collarFace q j := by
  rcases hs.2 with hh|⟨f,hf⟩
  · omega
  · cases f with
    | inl e =>
      have hh := Finset.card_le_card hf
      have he : (P.facet (.inl e)).card ≤ 2 := by
        dsimp [facet,graphFace]; split_ifs <;> exact Finset.card_le_two
      omega
    | inr q =>
      refine ⟨q.1,q.2,Finset.eq_of_subset_of_card_le hf ?_⟩
      exact (P.simplex_card_le_three (P.facet_face (.inr q))).trans (by omega)

end HyperbolicObstruction.FinitePolygonModel.Data
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PolygonContraction
section
namespace OAI

/-! A global continuous contraction of the literal polygon voltage cover,
constructed by cochain correction and locally finite closed-cell gluing. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)
  [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)
  (L : G → V → V → v.LoopClass z)

def correctedEdgePrisms : v.EdgePrisms z where
  H := v.correctedEdge z L
  initial := v.correctedEdge_initial z L
  final := v.correctedEdge_final z L
  agree := v.correctedEdge_agree z L

variable (hs : ∀ g a, L g a a = 1)
  (hr : ∀ {a b}, {a,b} ∈ K.faces → ∀ g, L (g*v.value a b) b a = (L g a b)⁻¹)
  {a b c : V} (h : {a,b,c} ∈ K.faces) (hi : Function.Injective ![a,b,c])
  (hL : ∀ g, L g a c * v.triangleObstruction z h g = L g a b * L (g*v.value a b) b c)

def correctedFacePrism : v.FacePrism z (v.correctedEdgePrisms z L) {a,b,c} h :=
  v.triangleFacePrism z (v.correctedEdgePrisms z L) h hi
    (fun g => v.correctedTriangle z L hs hr h g (hL g))
    (fun g => v.correctedTriangle_initial z L hs hr h g (hL g))
    (fun g => v.correctedTriangle_final z L hs hr h g (hL g))
    (fun g => v.correctedTriangle_bottom z L hs hr h g (hL g))
    (fun g => v.correctedTriangle_left z L hs hr h g (hL g))
    (fun g => v.correctedTriangle_right z L hs hr h g (hL g))
end HyperbolicObstruction.FinitePolyhedron.Voltage

namespace HyperbolicObstruction.FinitePolygonModel.Data
open FinitePolyhedron FinitePolyhedron.Voltage
variable {V E C G : Type*} [Fintype V] [Fintype E] [Fintype C]
  [DecidableEq V] [DecidableEq E] [DecidableEq C] [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (P : Data V E C) (ρ : E → G)
  (hc : ∀ c, (List.ofFn (fun i => signed ρ (P.side c i))).prod = 1)
  [LinearOrder P.Vertex] [SimplyConnectedSpace (P.voltage ρ hc).TotalSpace]
  (z : (P.voltage ρ hc).TotalSpace)

local instance : CommGroup ((P.voltage ρ hc).LoopClass z) := HSpaceFundamental.commGroup

def obstructionWeight (g : G) (q : P.Position) (j : Fin 3) : Additive ((P.voltage ρ hc).LoopClass z) :=
  Additive.ofMul ((P.voltage ρ hc).triangleObstruction z (P.collar_mem q j) g)

variable (w : G × E → Additive ((P.voltage ρ hc).LoopClass z))

def obstructionCochain (g : G) (a b : P.Vertex) : (P.voltage ρ hc).LoopClass z :=
  Additive.toMul (P.triangleCochain ρ w (P.obstructionWeight ρ hc z) g a b)

lemma obstructionCochain_self (g : G) (a : P.Vertex) : P.obstructionCochain ρ hc z w g a a = 1 := by
  apply Additive.ofMul.injective
  exact P.liftedCochain_self ρ w _ _ _ g a
lemma obstructionCochain_reverse {a b : P.Vertex} (_ : {a,b} ∈ P.complex.faces) (g : G) :
    P.obstructionCochain ρ hc z w (g*(P.voltage ρ hc).value a b) b a =
      (P.obstructionCochain ρ hc z w g a b)⁻¹ := by
  apply Additive.ofMul.injective
  exact P.liftedCochain_reverse ρ w _ _ _ g a b

variable (hw : ∀ d c, (∑ i : Fin (P.size c),
    signedCochain ρ w (d*((List.ofFn (fun i => signed ρ (P.side c i))).take i.val).prod) (P.side c i)) =
    ∑ i : Fin (P.size c), ∑ j : Fin 3,
      P.triangleWeight (P.obstructionWeight ρ hc z) (d*P.cornerOffset ρ ⟨c,(i,j)⟩) ⟨c,(i,j)⟩)
include hw in
lemma obstructionCochain_triangle (q : P.Position) (j : Fin 3) (g : G) :
    P.obstructionCochain ρ hc z w g (P.outer q) (P.collarC q j) *
      (P.voltage ρ hc).triangleObstruction z (P.collar_mem q j) g =
    P.obstructionCochain ρ hc z w g (P.outer q) (P.collarB q j) *
      P.obstructionCochain ρ hc z w (g*(P.voltage ρ hc).value (P.outer q) (P.collarB q j))
        (P.collarB q j) (P.collarC q j) := by
  have hh := P.triangleCochain_coboundary ρ w (P.obstructionWeight ρ hc z) hc hw g q
  apply Additive.ofMul.injective
  change P.triangleCochain ρ w (P.obstructionWeight ρ hc z) g (P.outer q) (P.collarC q j) +
      P.obstructionWeight ρ hc z g q j =
    P.triangleCochain ρ w (P.obstructionWeight ρ hc z) g (P.outer q) (P.collarB q j) +
      P.triangleCochain ρ w (P.obstructionWeight ρ hc z)
        (g*P.value ρ (P.outer q) (P.collarB q j)) (P.collarB q j) (P.collarC q j)
  fin_cases j
  · change _ + P.obstructionWeight ρ hc z g q 0 = _
    rw [add_comm _ (P.obstructionWeight ρ hc z g q 0)]
    exact (eq_add_of_sub_eq hh.1).symm
  · change _ + P.obstructionWeight ρ hc z g q 1 = _
    rw [add_comm _ (P.obstructionWeight ρ hc z g q 1)]
    exact (eq_add_of_sub_eq hh.2.1).symm
  · change _ + P.obstructionWeight ρ hc z g q 2 = _
    rw [add_comm _ (P.obstructionWeight ρ hc z g q 2)]
    exact (eq_add_of_sub_eq hh.2.2).symm

def contractionFace (q : P.Position) (j : Fin 3) :
    (P.voltage ρ hc).FacePrism z
      ((P.voltage ρ hc).correctedEdgePrisms z (P.obstructionCochain ρ hc z w))
      {P.outer q,P.collarB q j,P.collarC q j} (P.collar_mem q j) :=
  (P.voltage ρ hc).correctedFacePrism z (P.obstructionCochain ρ hc z w)
    (P.obstructionCochain_self ρ hc z w) (P.obstructionCochain_reverse ρ hc z w)
    (P.collar_mem q j) (P.collar_injective q j) (P.obstructionCochain_triangle ρ hc z w hw q j)

include hw in
lemma threeFacePrism (s : Finset P.Vertex) (hs : s ∈ P.complex.faces) (h3 : s.card = 3) :
    Nonempty ((P.voltage ρ hc).FacePrism z
      ((P.voltage ρ hc).correctedEdgePrisms z (P.obstructionCochain ρ hc z w)) s hs) := by
  obtain ⟨q,j,hq⟩ := P.three_face_collar hs h3
  rw [P.collarFace_eq] at hq
  subst s
  exact ⟨P.contractionFace ρ hc z w hw q j⟩

def coverContraction : C(I × (P.voltage ρ hc).TotalSpace,(P.voltage ρ hc).TotalSpace) :=
  (P.voltage ρ hc).fromTrianglePrisms z
    ((P.voltage ρ hc).correctedEdgePrisms z (P.obstructionCochain ρ hc z w))
    (fun _ hs => P.simplex_card_le_three hs) (P.threeFacePrism ρ hc z w hw)
lemma coverContraction_initial (e : (P.voltage ρ hc).TotalSpace) :
    P.coverContraction ρ hc z w hw (0,e) = e :=
  (P.voltage ρ hc).fromTrianglePrisms_initial _ _ _ _ e
lemma coverContraction_final (e : (P.voltage ρ hc).TotalSpace) :
    P.coverContraction ρ hc z w hw (1,e) = z :=
  (P.voltage ρ hc).fromTrianglePrisms_final _ _ _ _ e

lemma coverContraction_fixed (a : P.Vertex) (g : G)
    (he : (P.voltage ρ hc).vertexLift a g = z) (t : I) :
    P.coverContraction ρ hc z w hw (t,z) = z := by
  have hz : (P.voltage ρ hc).edgeLift (edge_self P.complex a) g 0 = z :=
    ((P.voltage ρ hc).edgeLift_self a g 0).trans he
  calc
    P.coverContraction ρ hc z w hw (t,z) =
        P.coverContraction ρ hc z w hw (t,(P.voltage ρ hc).edgeLift (edge_self P.complex a) g 0) :=
      congrArg (fun e => P.coverContraction ρ hc z w hw (t,e)) hz.symm
    _ = z := by
      rw [coverContraction,(P.voltage ρ hc).fromTrianglePrisms_edge]
      exact (P.voltage ρ hc).correctedEdge_fixed z (P.obstructionCochain ρ hc z w) a g he t 0

end HyperbolicObstruction.FinitePolygonModel.Data
end

end OAI
end
end

-- MODULE OAI.Fused.B0139
section
-- SOURCE OAI.Geometry.HyperbolicGroups.MetricHexagon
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
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section

namespace HyperbolicObstruction
namespace MetricHexagon
variable {X : Type*} [MetricSpace X] {z : Fin 6 → X}

/-- Central log comparison is equality for every pair of hexagon vertices.
This proves the exact flatness used by the obstruction without assuming a
flat-sector theorem or treating the tangent cone as a vector space. -/
theorem log_dist (D : MetricHexagon z) (h : CATZero X) (i j : Fin 6) :
    dist (TangentCone.log h (CATZero.mid h (z 0) (z 3)) (z i))
      (TangentCone.log h (CATZero.mid h (z 0) (z 3)) (z j)) = dist (z i) (z j) := by
  let c := CATZero.mid h (z 0) (z 3)
  let T := TangentCone.coneData h c
  let L := TangentCone.log h c
  obtain ⟨hd, hc⟩ := D.rigidity h
  have hr (k : Fin 6) : dist c (z k) ^ 2 = 3 / 4 := D.radius h k
  have hop : T.Opposite (L (z j)) (L (z (j + 3))) := by
    have hh := TangentCone.opposite_mid_logs h (z j) (z (j + 3))
    rw [hc j] at hh
    exact hh
  have hupper := T.opposite_pairing (TangentCone.catZero h c) hop (L (z i))
  rw [T.pairing_comm (L (z j)), T.pairing_comm (L (z (j + 3)))] at hupper
  have hl := TangentCone.pairing_log_ge h c (z i) (z j)
  have hl' := TangentCone.pairing_log_ge h c (z i) (z (j + 3))
  have hsum : dist (z i) (z j) ^ 2 + dist (z i) (z (j + 3)) ^ 2 = 3 := by
    rw [hd, hd]
    exact_mod_cast hexDistSq_opposite_sum i j
  rw [hr i, hr j] at hl
  rw [hr i, hr (j + 3)] at hl'
  change (3 / 4 + 3 / 4 - dist (z i) (z j) ^ 2) / 2 ≤
    T.pairing (L (z i)) (L (z j)) at hl
  change (3 / 4 + 3 / 4 - dist (z i) (z (j + 3)) ^ 2) / 2 ≤
    T.pairing (L (z i)) (L (z (j + 3))) at hl'
  have hp : T.pairing (L (z i)) (L (z j)) =
      (3 / 2 - dist (z i) (z j) ^ 2) / 2 := by linarith
  have hn (k : Fin 6) : T.normSq (L (z k)) = 3 / 4 := by
    exact (TangentCone.normSq_log h c (z k)).trans (hr k)
  unfold ConeData.pairing at hp
  rw [hn i, hn j] at hp
  change dist (L (z i)) (L (z j)) = dist (z i) (z j)
  nlinarith [dist_nonneg (x := L (z i)) (y := L (z j)), dist_nonneg (x := z i) (y := z j)]

/-- Every central midpoint comparison in the core hexagon is an equality. -/
theorem central_mid (D : MetricHexagon z) (h : CATZero X) (i j : Fin 6) :
    dist (CATZero.mid h (z 0) (z 3)) (CATZero.mid h (z i) (z j)) ^ 2 =
      3 / 4 - (hexDistSq i j : ℝ) / 4 := by
  have he := TangentCone.cn_eq_of_log_dist h (CATZero.mid h (z 0) (z 3)) (z i) (z j)
    (D.log_dist h i j) (t := 1 / 2) (by norm_num)
  rw [D.radius h i, D.radius h j, (D.rigidity h).1 i j] at he
  change dist _ (CATZero.mid h (z i) (z j)) ^ 2 = _ at he
  linarith

end MetricHexagon
end HyperbolicObstruction


noncomputable section
namespace HyperbolicObstruction
namespace IncidenceTemplate
open scoped BigOperators

/-- Points A,B,C,D followed by the three remaining nonzero vectors. -/
def vector : Fin 7 → Fin 3 → ZMod 2 :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,1], ![1,1,0], ![1,0,1], ![0,1,1]]

/-- Lines are the kernels of the seven nonzero linear functionals. -/
def Incident (i l : Fin 7) : Prop := ∑ j, vector i j * vector l j = 0

instance (i l : Fin 7) : Decidable (Incident i l) := inferInstanceAs (Decidable (_ = _))

/-- X representatives occupy 0,...,6 and the four Y representatives 7,...,10. -/
def pointOfRepresentative (r : Fin 11) : Fin 7 :=
  if h : r.val < 7 then ⟨r.val, h⟩ else ⟨r.val - 7, by omega⟩

end IncidenceTemplate
namespace CoreGeometry
open IncidenceTemplate
abbrev Vertex := Fin 11 ⊕ Fin 7
instance : DecidableEq Vertex := instDecidableEqSum

def Adjacent : Vertex → Vertex → Prop
  | .inl r, .inr l => Incident (pointOfRepresentative r) l ∧ (r,l) ≠ (10,4)
  | .inr l, .inl r => Incident (pointOfRepresentative r) l ∧ (r,l) ≠ (10,4)
  | _, _ => False
instance (v w : Vertex) : Decidable (Adjacent v w) := by
  cases v <;> cases w <;> unfold Adjacent <;> infer_instance

def Opposite : Vertex → Vertex → Prop
  | .inl r, .inr l => ¬Incident (pointOfRepresentative r) l
  | .inr l, .inl r => ¬Incident (pointOfRepresentative r) l
  | _, _ => False
instance (v w : Vertex) : Decidable (Opposite v w) := by
  cases v <;> cases w <;> unfold Opposite <;> infer_instance

structure HexagonCode where
  a : Fin 11
  ab : Fin 7
  b : Fin 11
  bc : Fin 7
  c : Fin 11
  ca : Fin 7

def HexagonCode.vertices (H : HexagonCode) : Fin 6 → Vertex :=
  ![.inl H.a, .inr H.ab, .inl H.b, .inr H.bc, .inl H.c, .inr H.ca]

def Valid (H : HexagonCode) : Prop :=
  (∀ i : Fin 6, Adjacent (H.vertices i) (H.vertices (i+1))) ∧
  (∀ i : Fin 6, H.vertices i ≠ H.vertices (i+2)) ∧
  (∀ i : Fin 6, Opposite (H.vertices i) (H.vertices (i+3)))
instance (H : HexagonCode) : Decidable (Valid H) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def centerPair : Fin 44 → Fin 11 × Fin 7 :=
  ![(0,0), (1,1), (1,6), (2,2), (2,6), (2,5), (3,2), (3,0), (3,1), (4,1), (4,0), (4,6), (4,5), (5,2), (5,0), (5,4), (5,6), (6,2), (6,1), (6,5), (6,4), (7,0), (7,5), (7,4), (7,3), (8,1), (8,6), (8,4), (8,3), (9,2), (9,6), (9,5), (9,3), (10,2), (10,0), (10,1), (10,3), (0,5), (0,4), (0,3), (1,4), (1,3), (2,3), (3,3)]

def centerParent : Fin 44 → Fin 44 :=
  ![0, 0, 0, 0, 0, 1, 2, 2, 4, 3, 3, 6, 6, 1, 1, 5, 8, 0, 0, 2, 4, 1, 2, 4, 9, 0, 0, 5, 12, 0, 0, 1, 9, 2, 2, 16, 16, 2, 4, 9, 5, 12, 9, 12]

def centerHex : Fin 44 → HexagonCode :=
  ![⟨0, 2, 1, 0, 2, 1⟩, ⟨1, 2, 0, 1, 2, 0⟩, ⟨1, 2, 0, 6, 6, 0⟩, ⟨2, 1, 0, 2, 1, 0⟩, ⟨2, 1, 0, 6, 6, 0⟩, ⟨2, 0, 1, 5, 5, 1⟩, ⟨3, 5, 1, 2, 0, 6⟩, ⟨3, 5, 1, 0, 6, 6⟩, ⟨3, 4, 2, 1, 0, 6⟩, ⟨4, 4, 2, 1, 0, 2⟩, ⟨4, 4, 2, 0, 1, 2⟩, ⟨4, 4, 3, 6, 0, 2⟩, ⟨4, 4, 3, 5, 1, 2⟩, ⟨5, 5, 1, 2, 0, 1⟩, ⟨5, 5, 1, 0, 2, 1⟩, ⟨5, 1, 2, 4, 3, 5⟩, ⟨5, 5, 3, 6, 0, 1⟩, ⟨6, 6, 0, 2, 1, 0⟩, ⟨6, 6, 0, 1, 2, 0⟩, ⟨6, 0, 1, 5, 3, 6⟩, ⟨6, 0, 2, 4, 3, 6⟩, ⟨7, 2, 1, 0, 2, 1⟩, ⟨7, 2, 1, 5, 3, 6⟩, ⟨7, 1, 2, 4, 3, 6⟩, ⟨7, 2, 4, 3, 5, 1⟩, ⟨8, 2, 0, 1, 2, 0⟩, ⟨8, 2, 0, 6, 6, 0⟩, ⟨8, 0, 2, 4, 3, 5⟩, ⟨8, 2, 4, 3, 5, 5⟩, ⟨9, 1, 0, 2, 1, 0⟩, ⟨9, 1, 0, 6, 6, 0⟩, ⟨9, 0, 1, 5, 5, 1⟩, ⟨9, 4, 4, 3, 5, 1⟩, ⟨10, 5, 1, 2, 0, 6⟩, ⟨10, 5, 1, 0, 6, 6⟩, ⟨10, 5, 5, 1, 0, 6⟩, ⟨10, 5, 5, 3, 6, 6⟩, ⟨0, 2, 1, 5, 3, 6⟩, ⟨0, 1, 2, 4, 3, 6⟩, ⟨0, 2, 4, 3, 5, 1⟩, ⟨1, 0, 2, 4, 3, 5⟩, ⟨1, 2, 4, 3, 5, 5⟩, ⟨2, 4, 4, 3, 5, 1⟩, ⟨3, 4, 4, 3, 5, 5⟩]

def pointIndex : Fin 11 → Fin 44 :=
  ![0, 1, 3, 6, 9, 13, 17, 21, 25, 29, 33]

def lineIndex : Fin 7 → Fin 44 :=
  ![0, 1, 3, 24, 15, 5, 2]

def lineHex : Fin 7 → Fin 7 → HexagonCode :=
  ![![⟨0, 2, 1, 0, 2, 1⟩, ⟨2, 0, 1, 2, 0, 1⟩, ⟨1, 0, 2, 1, 0, 2⟩, ⟨6, 0, 1, 2, 4, 3⟩, ⟨2, 0, 1, 5, 3, 4⟩, ⟨1, 0, 2, 4, 3, 5⟩, ⟨6, 0, 1, 2, 0, 6⟩], ![⟨2, 1, 0, 2, 1, 0⟩, ⟨0, 2, 1, 0, 2, 1⟩, ⟨0, 1, 2, 0, 1, 2⟩, ⟨5, 1, 0, 2, 4, 3⟩, ⟨2, 1, 0, 6, 3, 4⟩, ⟨5, 1, 0, 2, 1, 5⟩, ⟨0, 1, 2, 4, 3, 6⟩], ![⟨1, 2, 0, 1, 2, 0⟩, ⟨0, 2, 1, 0, 2, 1⟩, ⟨0, 2, 1, 0, 2, 1⟩, ⟨4, 2, 0, 1, 5, 3⟩, ⟨4, 2, 0, 1, 2, 4⟩, ⟨1, 2, 0, 6, 3, 5⟩, ⟨0, 2, 1, 5, 3, 6⟩], ![⟨6, 3, 4, 2, 1, 0⟩, ⟨5, 3, 4, 2, 0, 1⟩, ⟨4, 3, 5, 1, 0, 2⟩, ⟨0, 2, 1, 0, 2, 1⟩, ⟨4, 3, 5, 1, 2, 4⟩, ⟨5, 3, 4, 2, 1, 5⟩, ⟨6, 3, 4, 2, 0, 6⟩], ![⟨2, 4, 3, 5, 1, 0⟩, ⟨2, 4, 3, 6, 0, 1⟩, ⟨4, 4, 2, 1, 0, 2⟩, ⟨4, 4, 2, 1, 5, 3⟩, ⟨0, 2, 1, 0, 2, 1⟩, ⟨3, 4, 2, 0, 1, 5⟩, ⟨3, 4, 2, 1, 0, 6⟩], ![⟨1, 5, 3, 4, 2, 0⟩, ⟨5, 5, 1, 2, 0, 1⟩, ⟨1, 5, 3, 6, 0, 2⟩, ⟨5, 5, 1, 2, 4, 3⟩, ⟨3, 5, 1, 0, 2, 4⟩, ⟨0, 2, 1, 0, 2, 1⟩, ⟨3, 5, 1, 2, 0, 6⟩], ![⟨6, 6, 0, 2, 1, 0⟩, ⟨0, 6, 3, 4, 2, 1⟩, ⟨0, 6, 3, 5, 1, 2⟩, ⟨6, 6, 0, 2, 4, 3⟩, ⟨3, 6, 0, 1, 2, 4⟩, ⟨3, 6, 0, 2, 1, 5⟩, ⟨0, 2, 1, 0, 2, 1⟩]]


lemma centerHex_valid (n : Fin 44) : Valid (centerHex n) := by
  fin_cases n <;> decide

lemma centerHex_pair (n : Fin 44) :
    (centerHex n).a = (centerPair n).1 ∧ (centerHex n).bc = (centerPair n).2 := by
  fin_cases n <;> decide

lemma centerHex_parent (n : Fin 44) (hn : n ≠ 0) :
    centerParent n < n ∧ (centerHex n).b = (centerPair (centerParent n)).1 ∧
      (centerHex n).ca = (centerPair (centerParent n)).2 := by
  fin_cases n <;> first | contradiction | decide

lemma centerPair_complete : ∀ r l, ¬Incident (pointOfRepresentative r) l →
    ∃ n : Fin 44, centerPair n = (r,l) := by
  decide

lemma pointIndex_correct : ∀ r, (centerPair (pointIndex r)).1 = r := by decide
lemma lineIndex_correct : ∀ l, (centerPair (lineIndex l)).2 = l := by decide

lemma lineHex_valid (l m : Fin 7) (hne : l ≠ m) : Valid (lineHex l m) := by
  fin_cases l <;> fin_cases m <;> first | contradiction | decide

lemma lineHex_coordinates (l m : Fin 7) (hne : l ≠ m) :
    (lineHex l m).ab = l ∧ (lineHex l m).ca = m := by
  fin_cases l <;> fin_cases m <;> first | contradiction | decide

end CoreGeometry
end HyperbolicObstruction


noncomputable section
namespace HyperbolicObstruction
namespace CoreGeometry
open IncidenceTemplate

/-- Membership of an (unoriented) core edge in the fan over `i`. Adjacency is
imposed separately. The exceptional loose edge belongs to no fan. -/
def InFan (i : Fin 7) : Vertex → Vertex → Prop
  | .inl r, .inr l => pointOfRepresentative r = i ∧ (r,l) ≠ (3,4)
  | .inr l, .inl r => pointOfRepresentative r = i ∧ (r,l) ≠ (3,4)
  | _, _ => False

instance (i : Fin 7) (a b : Vertex) : Decidable (InFan i a b) := by
  cases a <;> cases b <;> unfold InFan <;> infer_instance

lemma Adjacent.symm {a b : Vertex} (hab : Adjacent a b) : Adjacent b a := by
  cases a <;> cases b <;> exact hab

lemma Opposite.symm {a b : Vertex} (hab : Opposite a b) : Opposite b a := by
  cases a <;> cases b <;> exact hab

lemma Adjacent.not_opposite {a b : Vertex} (hab : Adjacent a b) : ¬ Opposite a b := by
  cases a <;> cases b <;> simp_all [Adjacent, Opposite]

/-- The three-edge fan quota, expressed without choosing an orientation for
its fields. With distinct successive fields this says at most two per fan. -/
def ThreeQuota (a b c d : Vertex) : Prop :=
  ∀ i, ¬ (InFan i a b ∧ InFan i b c ∧ InFan i c d)

instance (a b c d : Vertex) : Decidable (ThreeQuota a b c d) :=
  inferInstanceAs (Decidable (∀ _i, ¬ (_ ∧ _ ∧ _)))

lemma threeQuota_of_opposite {a b c d : Vertex}
    (hab : Adjacent a b) (hbc : Adjacent b c) (hcd : Adjacent c d)
    (had : Opposite a d) : ThreeQuota a b c d := by
  intro i hi
  rcases hi with ⟨hi₁, hi₂, hi₃⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [Adjacent, Opposite, InFan]

/-- Exactly the core path distances in Proposition `configuration` (i).
The third condition uses distinct fields and the actual fan quota; the
exceptional loose edge is not charged to the D fan. -/
structure MetricCore {X : Type*} [MetricSpace X] (z : Vertex → X) : Prop where
  side : ∀ a b, Adjacent a b → dist (z a) (z b) ^ 2 = 1
  twoStep : ∀ a b c, Adjacent a b → Adjacent b c → a ≠ c →
    dist (z a) (z c) ^ 2 = 2
  threeStep : ∀ a b c d, Adjacent a b → Adjacent b c → Adjacent c d →
    a ≠ c → b ≠ d → ThreeQuota a b c d → 3 ≤ dist (z a) (z d) ^ 2

namespace MetricCore
variable {X : Type*} [MetricSpace X] {z : Vertex → X} (D : MetricCore z)
include D

theorem three_of_opposite {a b c d : Vertex}
    (hab : Adjacent a b) (hbc : Adjacent b c) (hcd : Adjacent c d)
    (had : Opposite a d) : 3 ≤ dist (z a) (z d) ^ 2 := by
  apply D.threeStep a b c d hab hbc hcd
  · intro he
    subst c
    exact hcd.not_opposite had
  · intro he
    subst d
    exact hab.not_opposite had
  · exact threeQuota_of_opposite hab hbc hcd had

theorem hexagon (H : HexagonCode) (hH : Valid H) : MetricHexagon (z ∘ H.vertices) := by
  constructor
  · intro i
    exact D.side _ _ (hH.1 i)
  · intro i
    apply D.twoStep _ (H.vertices (i + 1)) _ (hH.1 i)
    · simpa [add_assoc] using hH.1 (i + 1)
    · exact hH.2.1 i
  · intro i
    apply D.three_of_opposite (hH.1 i)
    · exact hH.1 (i + 1)
    · convert hH.1 (i + 2) using 1 <;> fin_cases i <;> rfl
    · exact hH.2.2 i

/-- A fixed actual opposite pair defines the common center. -/
def center (h : CATZero X) : X := CATZero.mid h (z (.inl 0)) (z (.inr 0))

theorem centerPairs (h : CATZero X) (n : Fin 44) :
    CATZero.mid h (z (.inl (centerPair n).1)) (z (.inr (centerPair n).2)) =
      center (z := z) h := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rfl
    · obtain ⟨hlt, ha, hb⟩ := centerHex_parent n hn
      have hh := ((D.hexagon (centerHex n) (centerHex_valid n)).rigidity h).2 (2 : Fin 6)
      change CATZero.mid h (z (.inl (centerHex n).b)) (z (.inr (centerHex n).ca)) =
        CATZero.mid h (z (.inl (centerHex n).a)) (z (.inr (centerHex n).bc)) at hh
      rw [ha, hb, (centerHex_pair n).1, (centerHex_pair n).2] at hh
      exact hh.symm.trans (ih (centerParent n) hlt)

theorem hexagon_center (h : CATZero X) (H : HexagonCode) (hH : Valid H) :
    CATZero.mid h (z (H.vertices 0)) (z (H.vertices 3)) = center (z := z) h := by
  have ho := hH.2.2 (0 : Fin 6)
  change ¬ Incident (pointOfRepresentative H.a) H.bc at ho
  obtain ⟨n, hn⟩ := centerPair_complete H.a H.bc ho
  have he := D.centerPairs h n
  rw [hn] at he
  exact he

theorem radius_point (h : CATZero X) (r : Fin 11) :
    dist (center (z := z) h) (z (.inl r)) ^ 2 = 3 / 4 := by
  let H := centerHex (pointIndex r)
  have he := (D.hexagon H (centerHex_valid _)).radius h (0 : Fin 6)
  simp only [Function.comp_apply] at he
  rw [D.hexagon_center h H (centerHex_valid _)] at he
  change dist (center (z := z) h) (z (.inl (centerHex (pointIndex r)).a)) ^ 2 = _ at he
  rw [(centerHex_pair _).1, pointIndex_correct] at he
  exact he

theorem radius_line (h : CATZero X) (l : Fin 7) :
    dist (center (z := z) h) (z (.inr l)) ^ 2 = 3 / 4 := by
  let H := centerHex (lineIndex l)
  have he := (D.hexagon H (centerHex_valid _)).radius h (3 : Fin 6)
  simp only [Function.comp_apply] at he
  rw [D.hexagon_center h H (centerHex_valid _)] at he
  change dist (center (z := z) h) (z (.inr (centerHex (lineIndex l)).bc)) ^ 2 = _ at he
  rw [(centerHex_pair _).2, lineIndex_correct] at he
  exact he

theorem line_dist (h : CATZero X) (l m : Fin 7) (hne : l ≠ m) :
    dist (z (.inr l)) (z (.inr m)) ^ 2 = 2 := by
  have he := ((D.hexagon (lineHex l m) (lineHex_valid l m hne)).rigidity h).1
    (1 : Fin 6) (5 : Fin 6)
  change dist (z (.inr (lineHex l m).ab)) (z (.inr (lineHex l m).ca)) ^ 2 = (2 : ℕ) at he
  rw [(lineHex_coordinates _ _ hne).1, (lineHex_coordinates _ _ hne).2] at he
  exact_mod_cast he

theorem line_flat (h : CATZero X) (l m : Fin 7) (hne : l ≠ m) :
    dist (center (z := z) h) (CATZero.mid h (z (.inr l)) (z (.inr m))) ^ 2 = 1 / 4 := by
  let H := lineHex l m
  have he := (D.hexagon H (lineHex_valid l m hne)).central_mid h (1 : Fin 6) (5 : Fin 6)
  simp only [Function.comp_apply] at he
  rw [D.hexagon_center h H (lineHex_valid l m hne)] at he
  change dist (center (z := z) h)
    (CATZero.mid h (z (.inr (lineHex l m).ab)) (z (.inr (lineHex l m).ca))) ^ 2 =
      3 / 4 - (2 : ℕ) / 4 at he
  rw [(lineHex_coordinates _ _ hne).1, (lineHex_coordinates _ _ hne).2] at he
  norm_num at he ⊢
  exact he

end MetricCore
end CoreGeometry
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace CoreGeometry

def xRep : Fin 4 → Fin 11 := ![0,1,2,3]
def yRep : Fin 4 → Fin 11 := ![7,8,9,10]
/-- AB, AC, AD, BC, BD, CD in the fixed linear-functional indexing. -/
def sixLine : Fin 6 → Fin 7 := ![2,1,6,0,5,4]

lemma sixLine_injective : Function.Injective sixLine := by decide
lemma xy_distinct (i : Fin 4) : xRep i ≠ yRep i := by fin_cases i <;> decide
lemma fullLines_x (i : Fin 4) (a : Fin 6) (ha : a ∈ fullLines i) :
    Adjacent (.inl (xRep i)) (.inr (sixLine a)) := by
  fin_cases i <;> fin_cases a <;> first | (solve | simp [fullLines] at ha) | decide
lemma fullLines_y (i : Fin 4) (a : Fin 6) (ha : a ∈ fullLines i) :
    Adjacent (.inl (yRep i)) (.inr (sixLine a)) := by
  fin_cases i <;> fin_cases a <;> first | (solve | simp [fullLines] at ha) | decide

/-- The three-field, two-fractional-geodesic inequality in the source's
configuration proposition, at the exceptional missing incidence. -/
def ExceptionalTest {X : Type*} [MetricSpace X] (h : CATZero X) (z : Vertex → X) : Prop :=
  ∀ t ∈ Set.Ioc (0 : ℝ) 1,
    t ^ 2 * (1 / 2 + 1) ≤
      dist (CATZero.segment h (z (.inr 4)) (CATZero.mid h (z (.inl 2)) (z (.inl 9))) t)
        (CATZero.segment h (z (.inr 4)) (z (.inl 3)) t) ^ 2

namespace MetricCore
variable {X : Type*} [MetricSpace X] {z : Vertex → X} (D : MetricCore z)

/-- Assemble the source's actual graph configuration, rather than assuming
common centers or tangent-cone distances, into the proved obstruction. -/
def toObstruction (h : CATZero X) (he : ExceptionalTest h z) : FiniteObstructionData h where
  c := center (z := z) h
  x := fun i => z (.inl (xRep i))
  y := fun i => z (.inl (yRep i))
  line := fun i => z (.inr (sixLine i))
  radiusX := fun i => D.radius_point h (xRep i)
  radiusY := fun i => D.radius_point h (yRep i)
  radiusLine := fun i => D.radius_line h (sixLine i)
  lineDist := fun a b hab => D.line_dist h _ _ (sixLine_injective.ne hab)
  lineFlat := fun a b hab => D.line_flat h _ _ (sixLine_injective.ne hab)
  square := by
    intro i a b ha hb hab
    constructor
    · exact D.side _ _ (fullLines_x i a ha)
    · exact D.side _ _ (fullLines_y i a ha).symm
    · exact D.side _ _ (fullLines_y i b hb)
    · exact D.side _ _ (fullLines_x i b hb).symm
    · exact D.twoStep _ _ _ (fullLines_x i a ha) (fullLines_y i a ha).symm
        (by simpa only [ne_eq, Sum.inl.injEq] using xy_distinct i)
    · exact D.line_dist h _ _ (sixLine_injective.ne hab)
  twoStepX := D.twoStep (.inl 2) (.inr 4) (.inl 3) (by decide) (by decide) (by decide)
  twoStepY := D.twoStep (.inl 9) (.inr 4) (.inl 3) (by decide) (by decide) (by decide)
  loose := D.side (.inr 4) (.inl 3) (by decide)
  missing := D.threeStep (.inl 10) (.inr 6) (.inl 3) (.inr 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  fractional := he

include D

/-- No CAT(0) space contains the exact limiting core configuration of
Proposition `configuration`, including its exceptional fractional test. -/
theorem impossible (h : CATZero X) (he : ExceptionalTest h z) : False :=
  no_finite_obstruction h (D.toObstruction h he)

end MetricCore
end CoreGeometry
end HyperbolicObstruction


noncomputable section
open scoped BigOperators ENNReal
namespace HyperbolicObstruction
namespace MetricScale
universe u
@[ext] structure Space (r : ℝ) (hr : 0 < r) (X : Type u) where
  val : X

variable {r : ℝ} {hr : 0 < r} {X : Type u} [MetricSpace X]

instance : MetricSpace (Space r hr X) where
  dist x y := r * dist x.val y.val
  dist_self x := by simp
  dist_comm x y := by simp only [dist_comm]
  dist_triangle x y z := by
    simpa only [mul_add] using mul_le_mul_of_nonneg_left
      (dist_triangle x.val y.val z.val) hr.le
  eq_of_dist_eq_zero {x y} h := by
    apply Space.ext
    exact dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hr.ne')

lemma dist_eq (x y : Space r hr X) : dist x y = r * dist x.val y.val := rfl

variable (h : CATZero X)
include h

theorem catZero : CATZero (Space r hr X) := by
  intro x y
  refine ⟨fun t => ⟨CATZero.segment h x.val y.val t⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · apply Space.ext
    exact (CATZero.segment_spec h _ _).1
  · apply Space.ext
    exact (CATZero.segment_spec h _ _).2.1
  · intro s hs t ht
    change r * dist (CATZero.segment h x.val y.val s) (CATZero.segment h x.val y.val t) =
      |s - t| * (r * dist x.val y.val)
    rw [CATZero.segment_dist h _ _ hs ht]
    ring
  · intro z t ht
    have hi := mul_le_mul_of_nonneg_left (CATZero.segment_cn h x.val y.val z.val ht)
      (sq_nonneg r)
    simp only [dist_eq]
    nlinarith only [hi]

lemma val_segment (x y : Space r hr X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (CATZero.segment (catZero h) x y t).val = CATZero.segment h x.val y.val t := by
  let z : Space r hr X := ⟨CATZero.segment h x.val y.val t⟩
  have he : z = CATZero.segment (catZero h) x y t := by
    apply CATZero.eq_segment_of_dist (catZero h) ht
    · change r * dist x.val (CATZero.segment h x.val y.val t) = t * (r * dist x.val y.val)
      rw [CATZero.segment_left h _ _ ht]
      ring
    · change r * dist (CATZero.segment h x.val y.val t) y.val = (1 - t) * (r * dist x.val y.val)
      rw [CATZero.segment_right h _ _ ht]
      ring
  exact congrArg Space.val he.symm

end MetricScale


end HyperbolicObstruction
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
end
end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.MetricProduct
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
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open scoped BigOperators ENNReal
namespace HyperbolicObstruction

namespace MetricProduct
universe u v
variable {ι : Type u} [Fintype ι] {X : ι → Type v} [∀ i, MetricSpace (X i)]

lemma dist_sq (x y : PiLp 2 X) : dist x y ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  have he : dist x y = Real.sqrt (∑ i, dist (x i) (y i) ^ 2) := by
    rw [PiLp.dist_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow]
  rw [he, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

variable (h : ∀ i, CATZero (X i))

def segment (x y : PiLp 2 X) (t : ℝ) : PiLp 2 X :=
  WithLp.toLp 2 (fun i => CATZero.segment (h i) (x i) (y i) t)

omit [Fintype ι] in
lemma segment_apply (x y : PiLp 2 X) (t : ℝ) (i : ι) :
    segment h x y t i = CATZero.segment (h i) (x i) (y i) t := rfl

omit [Fintype ι] in
lemma segment_zero (x y : PiLp 2 X) : segment h x y 0 = x := by
  ext i
  exact (CATZero.segment_spec (h i) _ _).1

omit [Fintype ι] in
lemma segment_one (x y : PiLp 2 X) : segment h x y 1 = y := by
  ext i
  exact (CATZero.segment_spec (h i) _ _).2.1

lemma segment_dist (x y : PiLp 2 X) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (segment h x y s) (segment h x y t) = |s - t| * dist x y := by
  have he : dist (segment h x y s) (segment h x y t) ^ 2 =
      (|s - t| * dist x y) ^ 2 := by
    rw [dist_sq, mul_pow, dist_sq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [segment_apply, segment_apply, CATZero.segment_dist (h i) _ _ hs ht, mul_pow]
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp he

lemma segment_cn (x y z : PiLp 2 X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist z (segment h x y t) ^ 2 ≤
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  simp only [dist_sq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => CATZero.segment_cn (h i) _ _ _ ht

include h
/-- Finite L2 products preserve CAT(0), by summing the coordinate CN comparisons. -/
theorem catZero : CATZero (PiLp 2 X) := by
  intro x y
  exact ⟨segment h x y, ⟨segment_zero h x y, segment_one h x y,
    fun _ hs _ ht => segment_dist h x y hs ht⟩, fun z _ ht => segment_cn h x y z ht⟩

lemma apply_segment (x y : PiLp 2 X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    CATZero.segment (catZero h) x y t i = CATZero.segment (h i) (x i) (y i) t := by
  have he : segment h x y t = CATZero.segment (catZero h) x y t := by
    apply CATZero.eq_segment_of_dist (catZero h) ht
    · have hh := segment_dist h x y (s := 0) (by norm_num) ht
      rw [segment_zero, zero_sub, abs_neg, abs_of_nonneg ht.1] at hh
      exact hh
    · have hh := segment_dist h x y ht (t := 1) (by norm_num)
      rw [segment_one, abs_of_nonpos (sub_nonpos.mpr ht.2)] at hh
      simpa only [neg_sub] using hh
  exact congrArg (fun z : PiLp 2 X => z i) he.symm

end MetricProduct
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace MeanProduct
open scoped BigOperators
universe u v
variable (ι : Type u) [Fintype ι] [Nonempty ι]

def factor : ℝ := 1 / Real.sqrt (Fintype.card ι)

lemma factor_pos : 0 < factor ι := by
  unfold factor
  positivity

lemma factor_sq : factor ι ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  rw [factor, div_pow, Real.sq_sqrt (by positivity), one_pow]

variable (X : ι → Type v) [∀ i, MetricSpace (X i)]

abbrev Space := MetricScale.Space (factor ι) (factor_pos ι) (PiLp 2 X)

def ofFn (x : ∀ i, X i) : Space ι X := ⟨WithLp.toLp 2 x⟩

variable {ι X}

def apply (x : Space ι X) (i : ι) : X i := x.val i

omit [∀ index, MetricSpace (X index)] in
lemma ofFn_apply (x : ∀ i, X i) (i : ι) : apply (ofFn ι X x) i = x i := rfl

lemma dist_sq (x y : Space ι X) : dist x y ^ 2 = 𝔼 i, dist (apply x i) (apply y i) ^ 2 := by
  rw [MetricScale.dist_eq, mul_pow, factor_sq, MetricProduct.dist_sq,
    Fintype.expect_eq_sum_div_card]
  exact one_div_mul_eq_div _ _

lemma dist_le_of_forall (x y : Space ι X) {R : ℝ} (hR : 0 ≤ R)
    (hxy : ∀ i, dist (apply x i) (apply y i) ≤ R) : dist x y ≤ R := by
  have he : dist x y ^ 2 ≤ R ^ 2 := by
    rw [dist_sq]
    calc
      _ ≤ 𝔼 i : ι, R ^ 2 := Finset.expect_le_expect fun i _ =>
        (sq_le_sq₀ dist_nonneg hR).mpr (hxy i)
      _ = _ := Fintype.expect_const _
  exact (sq_le_sq₀ dist_nonneg hR).mp he

variable (h : ∀ i, CATZero (X i))
include h

theorem catZero : CATZero (Space ι X) :=
  MetricScale.catZero (MetricProduct.catZero h)

lemma apply_segment (x y : Space ι X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    apply (CATZero.segment (catZero h) x y t) i =
      CATZero.segment (h i) (apply x i) (apply y i) t := by
  unfold apply
  rw [MetricScale.val_segment (MetricProduct.catZero h) x y ht,
    MetricProduct.apply_segment h _ _ ht]

end MeanProduct
end HyperbolicObstruction


noncomputable section
open Filter Topology
namespace HyperbolicObstruction
namespace MetricLimit
universe u
variable (U : Ultrafilter ℕ) (X : ℕ → Type u) [∀ n, MetricSpace (X n)] (o : ∀ n, X n)

/-- Uniformly bounded pointed sections of the actual varying action spaces. -/
@[ext] structure Bounded (U : Ultrafilter ℕ) (X : ℕ → Type u)
    [∀ n, MetricSpace (X n)] (o : ∀ n, X n) where
  val : ∀ n, X n
  bound : ∃ R : ℝ, ∀ n, dist (o n) (val n) ≤ R

variable {U X o}

lemma bounded_dist (x y : Bounded U X o) :
    ∃ R : ℝ, ∀ n, dist (x.val n) (y.val n) ∈ Set.Icc 0 R := by
  obtain ⟨R, hR⟩ := x.bound
  obtain ⟨S, hS⟩ := y.bound
  exact ⟨R + S, fun n => ⟨dist_nonneg, (dist_triangle (x.val n) (o n) (y.val n)).trans
    (by rw [dist_comm (x.val n)]; exact add_le_add (hR n) (hS n))⟩⟩

/-- Real ultrafilter distance; boundedness proves convergence rather than
assuming existence of a limiting metric. -/
def preDist (x y : Bounded U X o) : ℝ :=
  limUnder (U : Filter ℕ) (fun n => dist (x.val n) (y.val n))

lemma tendsto_dist (x y : Bounded U X o) :
    Tendsto (fun n => dist (x.val n) (y.val n)) (U : Filter ℕ) (𝓝 (preDist x y)) := by
  obtain ⟨R, hR⟩ := bounded_dist x y
  have hh := isCompact_Icc.ultrafilter_le_nhds' (U.map (fun n => dist (x.val n) (y.val n)))
    (show Set.Icc (0 : ℝ) R ∈ U.map (fun n => dist (x.val n) (y.val n)) from
      by
        change ∀ᶠ n in (U : Filter ℕ), dist (x.val n) (y.val n) ∈ Set.Icc (0 : ℝ) R
        exact Filter.Eventually.of_forall hR)
  obtain ⟨a, ha, ht⟩ := hh
  exact tendsto_nhds_limUnder ⟨a, ht⟩

instance : PseudoMetricSpace (Bounded U X o) where
  dist := preDist
  dist_self x := by
    exact tendsto_nhds_unique (tendsto_dist x x) (by simpa only [dist_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) U (𝓝 0)))
  dist_comm x y := by simp only [preDist, dist_comm]
  dist_triangle x y z := le_of_tendsto_of_tendsto (tendsto_dist x z)
    ((tendsto_dist x y).add (tendsto_dist y z))
    (Filter.Eventually.of_forall fun n => dist_triangle (x.val n) (y.val n) (z.val n))

/-- The separated metric ultralimit. Completeness is not needed for the finite
obstruction; all segment and CN comparisons are established below. -/
abbrev Space := SeparationQuotient (Bounded U X o)

def point (x : Bounded U X o) : Space (U := U) (X := X) (o := o) := SeparationQuotient.mk x

lemma tendsto_point_dist (x y : Bounded U X o) :
    Tendsto (fun n => dist (x.val n) (y.val n)) U (𝓝 (dist (point x) (point y))) :=
  tendsto_dist x y

variable (h : ∀ n, CATZero (X n))

/-- Coordinate segments are clamped outside the parameter interval, so the
boundedness obligation never relies on the arbitrary extension of a segment. -/
def segment (x y : Bounded U X o) (t : ℝ) : Bounded U X o :=
  if ht : t ∈ Set.Icc (0 : ℝ) 1 then
    ⟨fun n => CATZero.segment (h n) (x.val n) (y.val n) t, by
      obtain ⟨R, hR⟩ := x.bound
      obtain ⟨S, hS⟩ := y.bound
      refine ⟨2 * R + S, fun n => ?_⟩
      have hd : dist (x.val n) (y.val n) ≤ R + S :=
        (dist_triangle (x.val n) (o n) (y.val n)).trans (by
          rw [dist_comm (x.val n)]; exact add_le_add (hR n) (hS n))
      calc
        _ ≤ dist (o n) (x.val n) + dist (x.val n)
          (CATZero.segment (h n) (x.val n) (y.val n) t) := dist_triangle _ _ _
        _ = dist (o n) (x.val n) + t * dist (x.val n) (y.val n) := by
          rw [CATZero.segment_left (h n) _ _ ht]
        _ ≤ R + dist (x.val n) (y.val n) := add_le_add (hR n)
          (mul_le_of_le_one_left dist_nonneg ht.2)
        _ ≤ 2 * R + S := by linarith⟩
  else x

lemma segment_val (x y : Bounded U X o) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (segment h x y t).val n = CATZero.segment (h n) (x.val n) (y.val n) t := by
  simp only [segment, dite_eq_left ht]

lemma segment_zero (x y : Bounded U X o) : segment h x y 0 = x := by
  apply Bounded.ext
  funext n
  rw [segment_val h x y (by norm_num)]
  exact (CATZero.segment_spec (h n) _ _).1

lemma segment_one (x y : Bounded U X o) : segment h x y 1 = y := by
  apply Bounded.ext
  funext n
  rw [segment_val h x y (by norm_num)]
  exact (CATZero.segment_spec (h n) _ _).2.1

lemma segment_dist (x y : Bounded U X o) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (point (segment h x y s)) (point (segment h x y t)) =
      |s - t| * dist (point x) (point y) := by
  apply tendsto_nhds_unique (tendsto_point_dist _ _)
  convert (tendsto_point_dist x y).const_mul |s - t| using 1
  funext n
  rw [segment_val h x y hs, segment_val h x y ht, CATZero.segment_dist (h n) _ _ hs ht]

lemma segment_cn (x y z : Bounded U X o) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (point z) (point (segment h x y t)) ^ 2 ≤
      (1 - t) * dist (point z) (point x) ^ 2 + t * dist (point z) (point y) ^ 2 -
        t * (1 - t) * dist (point x) (point y) ^ 2 := by
  apply le_of_tendsto_of_tendsto ((tendsto_point_dist z (segment h x y t)).pow 2)
    ((((tendsto_point_dist z x).pow 2).const_mul (1 - t)).add
      (((tendsto_point_dist z y).pow 2).const_mul t) |>.sub
        (((tendsto_point_dist x y).pow 2).const_mul (t * (1 - t))))
  apply Filter.Eventually.of_forall
  intro n
  dsimp only
  rw [segment_val h x y ht]
  exact CATZero.segment_cn (h n) _ _ _ ht

include h

/-- CAT(0) comparison survives this metric ultralimit, proved directly from CN
and the convergence of every bounded pair of coordinate sections. -/
theorem catZero : CATZero (Space (U := U) (X := X) (o := o)) := by
  intro x y
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
  refine ⟨fun t => point (segment h x y t), ⟨?_, ?_, ?_⟩, ?_⟩
  · dsimp only
    rw [segment_zero]
    rfl
  · dsimp only
    rw [segment_one]
    rfl
  · exact fun s hs t ht => segment_dist h x y hs ht
  · intro z t ht
    obtain ⟨z, rfl⟩ := SeparationQuotient.surjective_mk z
    exact segment_cn h x y z ht

/-- Uniqueness identifies actual chosen limit segments, not just their endpoints. -/
lemma point_segment (x y : Bounded U X o) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    point (segment h x y t) = CATZero.segment (catZero h) (point x) (point y) t := by
  apply CATZero.eq_segment_of_dist (catZero h) ht
  · have he := segment_dist h x y (s := 0) (by norm_num) ht
    rw [segment_zero, zero_sub, abs_neg, abs_of_nonneg ht.1] at he
    exact he
  · have he := segment_dist h x y ht (t := 1) (by norm_num)
    rw [segment_one, abs_of_nonpos (sub_nonpos.mpr ht.2)] at he
    simpa only [neg_sub] using he

end MetricLimit
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open Filter Topology

/-- A one-sided error estimate suffices; the action-dependent errors need not
converge, and no illicit interchange of angle and ultralimit is used. -/
theorem le_of_tendsto_upper_error {α : Type*} {l : Filter α} [l.NeBot]
    {f g e : α → ℝ} {a b : ℝ} (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, e n < ε)
    (hfg : ∀ᶠ n in l, f n ≤ g n + e n) : a ≤ b := by
  by_contra hab
  have hab' : b < a := lt_of_not_ge hab
  have hε : 0 < (a - b) / 2 := by linarith
  have hb : a ≤ b + (a - b) / 2 :=
    le_of_tendsto_of_tendsto hf (hg.add_const ((a - b) / 2)) (by
      filter_upwards [he _ hε, hfg] with n hn hfn
      exact hfn.trans (add_le_add_right hn.le _))
  linarith

namespace MetricLimit
universe u
variable {U : Ultrafilter ℕ} {X : ℕ → Type u} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}

lemma tendsto_point_dist_sq (x y : Bounded U X o) :
    Tendsto (fun n => dist (x.val n) (y.val n) ^ 2) U (𝓝 (dist (point x) (point y) ^ 2)) :=
  (tendsto_point_dist x y).pow 2

lemma dist_sq_eq_of_tendsto (hU : (U : Filter ℕ) ≤ atTop) (x y : Bounded U X o)
    {a : ℝ} (ha : Tendsto (fun n => dist (x.val n) (y.val n) ^ 2) atTop (𝓝 a)) :
    dist (point x) (point y) ^ 2 = a :=
  tendsto_nhds_unique (tendsto_point_dist_sq x y) (ha.mono_left hU)

lemma lower_of_eventually (hU : (U : Filter ℕ) ≤ atTop) (x y : Bounded U X o) {a : ℝ}
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, a - ε ≤ dist (x.val n) (y.val n) ^ 2) :
    a ≤ dist (point x) (point y) ^ 2 := by
  by_contra hn
  have he : 0 < (a - dist (point x) (point y) ^ 2) / 2 := by linarith
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_point_dist_sq x y) (hU (ha _ he))
  linarith

end MetricLimit
end HyperbolicObstruction



noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace MetricScale
universe u
variable {r : ℝ} {hr : 0 < r} {X : Type u} [MetricSpace X]

def isometryEquiv (e : X ≃ᵢ X) : Space r hr X ≃ᵢ Space r hr X where
  toFun x := ⟨e x.val⟩
  invFun x := ⟨e.symm x.val⟩
  left_inv x := by ext; exact e.symm_apply_apply _
  right_inv x := by ext; exact e.apply_symm_apply _
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    change r * dist (e x.val) (e y.val) = r * dist x.val y.val
    rw [e.isometry.dist_eq]

def action {G : Type*} [Group G] (A : G →* (X ≃ᵢ X)) :
    G →* (Space r hr X ≃ᵢ Space r hr X) where
  toFun g := isometryEquiv (A g)
  map_one' := by ext x; change A 1 x.val = x.val; simp
  map_mul' g k := by
    ext x
    change A (g * k) x.val = A g (A k x.val)
    rw [map_mul, IsometryEquiv.mul_apply]

lemma action_val {G : Type*} [Group G] (A : G →* (X ≃ᵢ X)) (g : G) (x : Space r hr X) :
    (action A g x).val = A g x.val := rfl

end MetricScale

namespace IsometricAction
variable {G X : Type*} [Group G] [MetricSpace X]

theorem displacement_inv (A : G →* (X ≃ᵢ X)) (x : X) (g : G) :
    dist x (A g⁻¹ x) = dist x (A g x) := by
  have hh := (A g).isometry.dist_eq x (A g⁻¹ x)
  have he : A g (A g⁻¹ x) = x := by
    rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [he, dist_comm] at hh
  exact hh.symm

theorem displacement_mul_le (A : G →* (X ≃ᵢ X)) (x : X) (g k : G) :
    dist x (A (g * k) x) ≤ dist x (A g x) + dist x (A k x) := by
  calc
    _ ≤ dist x (A g x) + dist (A g x) (A (g * k) x) := dist_triangle _ _ _
    _ = _ := by rw [map_mul, IsometryEquiv.mul_apply, (A g).isometry.dist_eq]

theorem displacement_prod_le (A : G →* (X ≃ᵢ X)) (x : X) (w : List G) :
    dist x (A w.prod x) ≤ (w.map (fun g => dist x (A g x))).sum := by
  induction w with
  | nil => simp
  | cons g w ih =>
    simpa only [List.prod_cons, List.map_cons, List.sum_cons] using
      (displacement_mul_le A x g w.prod).trans (add_le_add le_rfl ih)

theorem six_letter_displacement_bound {α ι : Type*} [Fintype α] [Fintype ι]
    [Nonempty ι] (A : G →* (X ≃ᵢ X)) (x : X) (letter : ι → G)
    (hen : (𝔼 i, dist x (A (letter i) x) ^ 2) = 1)
    (a : G) (κ : FiniteLaw α) (row : α → Fin 5 → ι)
    (hrow : ∀ b, (List.ofFn (letter ∘ row b)).prod = a⁻¹)
    {R : ℝ} (hmarg : ∀ j i, (κ.map (fun b => row b j)).mass i ≤ R / Fintype.card ι) :
    dist x (A a x) ^ 2 ≤ 25 * R := by
  have hb : ∀ b, dist x (A a x) ^ 2 ≤ 5 * ∑ j, dist x (A (letter (row b j)) x) ^ 2 := by
    intro b
    have hp := displacement_prod_le A x (List.ofFn (letter ∘ row b))
    rw [hrow b, displacement_inv A x a, List.map_ofFn, List.sum_ofFn] at hp
    have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j : Fin 5 => dist x (A (letter (row b j)) x))
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hc
    have hs := (sq_le_sq₀ dist_nonneg (Finset.sum_nonneg (fun _ _ => dist_nonneg))).mpr hp
    exact hs.trans hc
  have hh := κ.expect_mono hb
  rw [κ.expect_const, κ.expect_mul, κ.expect_sum] at hh
  have hj : ∀ j : Fin 5, κ.expect (fun b => dist x (A (letter (row b j)) x) ^ 2) ≤ R := by
    intro j
    have he := κ.expect_map_le_uniform (fun b => row b j) (hmarg j)
      (fun i => dist x (A (letter i) x) ^ 2) (fun _ => sq_nonneg _)
    simpa only [Function.comp_def, hen, mul_one] using he
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 5))) => hj j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hs
  linarith

/-- Exact normalized displacement minimum obtained by rescaling the actual action. -/
theorem normalized_minimum [Nonempty X] [ProperSpace X] [Infinite G]
    {ι : Type*} [Fintype ι] [Nonempty ι] (A : GeometricAction G X) (letter : ι → G)
    (hgen : Subgroup.closure (Set.range letter) = ⊤) :
    ∃ r : ℝ, ∃ hr : 0 < r, ∃ o : MetricScale.Space r hr X,
      (𝔼 i, dist o (MetricScale.action A.act (letter i) o) ^ 2) = 1 ∧
      ∀ y : MetricScale.Space r hr X,
        (∑ i, dist o (MetricScale.action A.act (letter i) o) ^ 2) ≤
        ∑ i, dist y (MetricScale.action A.act (letter i) y) ^ 2 := by
  obtain ⟨x, hx⟩ := A.energy_minimum letter
  let E : ℝ := 𝔼 i, dist x (A.act (letter i) x) ^ 2
  have hE : 0 < E := by
    dsimp only [E]
    rw [Fintype.expect_eq_sum_div_card]
    exact div_pos (A.energy_pos letter hgen x) (by positivity)
  let r : ℝ := 1 / Real.sqrt E
  have hr : 0 < r := one_div_pos.mpr (Real.sqrt_pos.mpr hE)
  have hrsq : r ^ 2 = 1 / E := by
    dsimp only [r]
    rw [div_pow, one_pow, Real.sq_sqrt hE.le]
  refine ⟨r, hr, ⟨x⟩, ?_, ?_⟩
  · simp only [MetricScale.dist_eq, MetricScale.action_val, mul_pow]
    rw [← Finset.mul_expect, hrsq]
    exact one_div_mul_cancel hE.ne'
  · intro y
    simp only [MetricScale.dist_eq, MetricScale.action_val, mul_pow, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hx y.val) (sq_nonneg r)

end IsometricAction
end HyperbolicObstruction


noncomputable section
open scoped BigOperators
open Filter Topology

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


-- SOURCE OAI.Geometry.HyperbolicGroups.Template
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace IncidenceTemplate
open scoped BigOperators
/-- All incidences except Y_D--CD. Both sides have fixed named positions. -/
abbrev Edge := {p : Fin 11 × Fin 7 // Incident (pointOfRepresentative p.1) p.2 ∧ p ≠ (10,4)}

def isLoose (e : Edge) : Prop := e.val = (3,4)

instance (e : Edge) : Decidable (isLoose e) := inferInstanceAs (Decidable (_ = _))

def fan (i : Fin 7) : Finset Edge :=
  Finset.univ.filter (fun e => pointOfRepresentative e.val.1 = i ∧ ¬isLoose e)

lemma card_edges : Fintype.card Edge = 32 := by decide

lemma card_fan : ∀ i : Fin 7, (fan i).card = ![6,6,6,4,3,3,3] i := by decide

def code (e : Edge) : ℕ := 7 * e.val.1.val + e.val.2.val

/-- One canonical orientation of each unoriented nonbacktracking two-edge path. -/
abbrev TwoPath := {p : Edge × Edge // code p.1 < code p.2 ∧
  (p.1.val.1 = p.2.val.1 ∨ p.1.val.2 = p.2.val.2)}

lemma card_twoPaths : Fintype.card TwoPath = 90 := by decide

abbrev Field := Edge ⊕ (TwoPath × Fin 2)

instance instFieldDecidableEq : DecidableEq Field := instDecidableEqSum

lemma card_fields : Fintype.card Field = 212 := by
  simp [Fintype.card_sum, Fintype.card_prod, card_twoPaths, card_edges]


/-- The fan membership partition includes the unique loose edge separately. -/
lemma partition_per_edge : ∀ e : Edge,
    (if isLoose e then 1 else 0) + (∑ i, if e ∈ fan i then 1 else 0) = (1 : ℕ) := by
  decide

def fanCount (W : Finset Edge) (i : Fin 7) : ℕ := (W ∩ fan i).card

def looseCount (W : Finset Edge) : ℕ := (W.filter isLoose).card

lemma count_partition (W : Finset Edge) :
    W.card = looseCount W + ∑ i, fanCount W i := by
  classical
  calc
    W.card = ∑ e ∈ W, (1 : ℕ) := by simp
    _ = ∑ e ∈ W, ((if isLoose e then 1 else 0) +
        ∑ i, if e ∈ fan i then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro e _
      exact (partition_per_edge e).symm
    _ = looseCount W + ∑ i, fanCount W i := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      congr 1
      · simp [looseCount]
      · apply Finset.sum_congr rfl
        intro i _
        simp [fanCount]

lemma fanCount_le (W : Finset Edge) (i : Fin 7) : fanCount W i ≤ (fan i).card :=
  Finset.card_le_card Finset.inter_subset_right

lemma fanCount_eq_iff (W : Finset Edge) (i : Fin 7) :
    fanCount W i = (fan i).card ↔ fan i ⊆ W := by
  unfold fanCount
  constructor
  · intro hc
    have he := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hc.ge
    exact Finset.inter_eq_right.mp he
  · intro hs
    rw [Finset.inter_eq_right.mpr hs]

lemma fan_card_lower (i : Fin 7) : 3 ≤ (fan i).card := by
  rw [card_fan]
  fin_cases i <;> decide

/-- Each fan retains two units of critical exponent even when fully charged. -/
def fanScore (W : Finset Edge) (i : Fin 7) : ℤ :=
  fanCount W i - if fan i ⊆ W then ((fan i).card : ℤ) - 2 else 0

lemma fanScore_lower (W : Finset Edge) (i : Fin 7) :
    (min (fanCount W i) 2 : ℕ) ≤ fanScore W i := by
  have ha := fanCount_le W i
  have hk := fan_card_lower i
  unfold fanScore
  by_cases h : fan i ⊆ W
  · have he := (fanCount_eq_iff W i).mpr h
    simp only [h, ite_true]
    omega
  · simp only [h, ite_false, sub_zero]
    exact_mod_cast min_le_left (fanCount W i) 2

lemma fanScore_nonneg (W : Finset Edge) (i : Fin 7) : 0 ≤ fanScore W i :=
  (Nat.cast_nonneg _).trans (fanScore_lower W i)

def coreExponent (W : Finset Edge) : ℤ :=
  W.card - (∑ i, if fan i ⊆ W then ((fan i).card : ℤ) - 2 else 0) -
    if W = Finset.univ then 12 else 0

lemma coreExponent_decompose (W : Finset Edge) :
    coreExponent W = looseCount W + ∑ i, fanScore W i -
      if W = Finset.univ then 12 else 0 := by
  unfold coreExponent fanScore
  rw [count_partition W, Nat.cast_add, Nat.cast_sum, Finset.sum_sub_distrib]
  ring

lemma coreExponent_univ : coreExponent Finset.univ = 3 := by
  decide

lemma min_sum_le_sum_min {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    min (∑ i ∈ s, a i) 2 ≤ ∑ i ∈ s, min (a i) 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi hs =>
    simp only [Finset.sum_insert hi]
    omega

lemma coreExponent_lower (W : Finset Edge) :
    (min W.card 2 : ℕ) ≤ coreExponent W := by
  by_cases h : W = Finset.univ
  · subst W
    rw [coreExponent_univ]
    have hmin := min_le_right (Finset.univ : Finset Edge).card 2
    omega
  · rw [coreExponent_decompose, ite_eq_right h, sub_zero]
    have hs : (∑ i, (min (fanCount W i) 2 : ℕ) : ℤ) ≤ ∑ i, fanScore W i :=
      Finset.sum_le_sum (fun i _ => fanScore_lower W i)
    have hs' := min_sum_le_sum_min Finset.univ (fanCount W)
    have hw := count_partition W
    have hm : min W.card 2 ≤ looseCount W + ∑ i, min (fanCount W i) 2 := by omega
    have hc : ((min W.card 2 : ℕ) : ℤ) ≤ (looseCount W : ℤ) +
        ((∑ i, min (fanCount W i) 2 : ℕ) : ℤ) := by exact_mod_cast hm
    rw [Nat.cast_sum] at hc
    linarith

/-- Admissibility of core-field sets, retaining the exact three/two quotas. -/
def CoreAdmissible (S : Finset Edge) : Prop :=
  S.card ≤ 3 ∧ ∀ i, fanCount S i ≤ 2

lemma coreExponent_admissible (S W : Finset Edge) (hS : CoreAdmissible S)
    (hSW : S ⊆ W) : (S.card : ℤ) ≤ coreExponent W := by
  by_cases h : W = Finset.univ
  · subst W
    rw [coreExponent_univ]
    exact_mod_cast hS.1
  · rw [coreExponent_decompose, ite_eq_right h, sub_zero, count_partition S,
      Nat.cast_add, Nat.cast_sum]
    apply add_le_add
    · exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hSW)
    · apply Finset.sum_le_sum
      intro i _
      have hm : fanCount S i ≤ fanCount W i :=
        Finset.card_le_card (Finset.inter_subset_inter_right hSW)
      have ha := hS.2 i
      have hmin : fanCount S i ≤ min (fanCount W i) 2 := le_min hm ha
      exact (by exact_mod_cast hmin : (fanCount S i : ℤ) ≤
        (min (fanCount W i) 2 : ℕ)).trans (fanScore_lower W i)


/-- The four coordinates of a square row: two core fields and two private ones. -/
def squareSupport (τ : TwoPath) : Finset Field :=
  {Sum.inl τ.val.1, Sum.inl τ.val.2, Sum.inr (τ, 0), Sum.inr (τ, 1)}

def freshFields (W : Finset Field) (τ : TwoPath) : Finset (Fin 2) :=
  Finset.univ.filter (fun j : Fin 2 => (Sum.inr (τ, j) : Field) ∈ W)

def freshCount (W : Finset Field) (τ : TwoPath) : ℕ := (freshFields W τ).card

lemma freshCount_le (W : Finset Field) (τ : TwoPath) : freshCount W τ ≤ 2 := by
  unfold freshCount
  have h : freshFields W τ ⊆ Finset.univ := Finset.subset_univ _
  exact (Finset.card_le_card h).trans (by simp)

lemma freshCount_eq_two_iff (W : Finset Field) (τ : TwoPath) :
    freshCount W τ = 2 ↔ ∀ j : Fin 2, Sum.inr (τ, j) ∈ W := by
  classical
  simpa only [freshCount, freshFields, Finset.card_univ, Fintype.card_fin,
    Finset.mem_univ, forall_const] using
    (Finset.card_filter_eq_iff (s := (Finset.univ : Finset (Fin 2)))
      (p := fun j => (Sum.inr (τ, j) : Field) ∈ W))

private lemma card_sum_prod {E T J : Type*} [Fintype E] [Fintype T] [Fintype J]
    [DecidableEq E] [DecidableEq T] [DecidableEq J] (W : Finset (E ⊕ (T × J))) :
    W.card = W.toLeft.card + ∑ t, (Finset.univ.filter
      (fun j => (Sum.inr (t, j) : E ⊕ (T × J)) ∈ W)).card := by
  classical
  calc
    W.card = ∑ x : E ⊕ (T × J), if x ∈ W then (1 : ℕ) else 0 := by simp
    _ = _ := by
      rw [Fintype.sum_sum_type]
      congr 1
      · have he : (Finset.univ.filter (fun a : E =>
              (Sum.inl a : E ⊕ (T × J)) ∈ W)) = W.toLeft := by ext; simp
        simp only [Finset.sum_boole]
        exact congrArg Finset.card he
      · rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro t _
        simp

lemma count_split (W : Finset Field) :
    W.card = W.toLeft.card + ∑ τ, freshCount W τ := by
  have hc := card_sum_prod (E := Edge) (T := TwoPath) (J := Fin 2) W
  exact hc

def freshScore (W : Finset Field) (τ : TwoPath) : ℤ :=
  freshCount W τ - if squareSupport τ ⊆ W then 2 else 0

lemma freshScore_nonneg (W : Finset Field) (τ : TwoPath) : 0 ≤ freshScore W τ := by
  unfold freshScore
  by_cases h : squareSupport τ ⊆ W
  · have hc : freshCount W τ = 2 := by
      rw [freshCount_eq_two_iff]
      intro j
      apply h
      fin_cases j <;> simp [squareSupport]
    simp [h, hc]
  · simp [h]

lemma twoPath_ne (τ : TwoPath) : τ.val.1 ≠ τ.val.2 := by
  intro he
  have hlt := τ.property.1
  rw [he] at hlt
  exact (lt_irrefl _ hlt)

lemma no_square_of_small_core (W : Finset Field) (hW : W.toLeft.card < 2)
    (τ : TwoPath) : ¬squareSupport τ ⊆ W := by
  intro h
  have hs : {τ.val.1, τ.val.2} ⊆ W.toLeft := by
    intro e he
    rw [Finset.mem_toLeft]
    apply h
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [squareSupport]
  have hc := Finset.card_le_card hs
  rw [Finset.card_pair (twoPath_ne τ)] at hc
  omega

lemma coreExponent_small (W : Finset Edge) (hW : W.card < 2) :
    coreExponent W = W.card := by
  have hn (i : Fin 7) : ¬fan i ⊆ W := by
    intro hs
    have hcard := Finset.card_le_card hs
    have hl := fan_card_lower i
    omega
  have hu : W ≠ Finset.univ := by
    intro he
    subst W
    have hc := card_edges
    simp only [Finset.card_univ] at hW
    omega
  simp [coreExponent, hn, hu]

def criticalExponent (W : Finset Field) : ℤ :=
  coreExponent W.toLeft + ∑ τ, freshScore W τ

/-- Source Lemma `sample:lem-budget`, first inequality, for the actual template. -/
theorem criticalExponent_lower (W : Finset Field) :
    ((min 2 W.card : ℕ) : ℤ) ≤ criticalExponent W := by
  have hnonneg : 0 ≤ ∑ τ, freshScore W τ :=
    Finset.sum_nonneg (fun τ _ => freshScore_nonneg W τ)
  by_cases hW : W.toLeft.card < 2
  · have he : criticalExponent W = W.card := by
      simp only [criticalExponent, coreExponent_small _ hW, freshScore,
        no_square_of_small_core W hW, ite_false, sub_zero]
      rw [count_split W, Nat.cast_add, Nat.cast_sum]
    rw [he]
    exact_mod_cast min_le_right 2 W.card
  · have hc := coreExponent_lower W.toLeft
    have hm : min W.toLeft.card 2 = 2 := by omega
    rw [hm] at hc
    have hmin : ((min 2 W.card : ℕ) : ℤ) ≤ 2 := by exact_mod_cast min_le_left 2 W.card
    unfold criticalExponent
    omega

/-- Exact admissibility from Definition 2.3 of the manuscript. -/
def Admissible (S : Finset Field) : Prop :=
  (S.toRight = ∅ ∧ CoreAdmissible S.toLeft) ∨
    ∃ τ : TwoPath, S ⊆ squareSupport τ ∧ S.card ≤ 2

/-- Source Lemma `sample:lem-budget`, the strengthened admissible-set budget. -/
theorem criticalExponent_admissible (S W : Finset Field) (hS : Admissible S)
    (hSW : S ⊆ W) : (S.card : ℤ) ≤ criticalExponent W := by
  rcases hS with ⟨hS0, hcore⟩ | ⟨τ, _, hc⟩
  · have he : S.card = S.toLeft.card := by
      have hh := Finset.card_toLeft_add_card_toRight (u := S)
      rw [hS0, Finset.card_empty, add_zero] at hh
      exact hh.symm
    rw [he]
    have hbase := coreExponent_admissible S.toLeft W.toLeft hcore
      (Finset.toLeft_subset_toLeft hSW)
    have hz : 0 ≤ ∑ τ, freshScore W τ :=
      Finset.sum_nonneg (fun τ _ => freshScore_nonneg W τ)
    unfold criticalExponent
    omega
  · have hcard := Finset.card_le_card hSW
    have hi : S.card ≤ min 2 W.card := le_min hc hcard
    exact (by exact_mod_cast hi : (S.card : ℤ) ≤
      ((min 2 W.card : ℕ) : ℤ)).trans (criticalExponent_lower W)

end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.MacroCertificate
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.MacroGraph
open IncidenceTemplate

/-- The literal 15-vertex macro graph: point and line vertices, and the single
subdivision vertex of the exceptional incidence D--CD. -/
abbrev Vertex := (Fin 7 ⊕ Fin 7) ⊕ Unit

def point (i : Fin 7) : Vertex := .inl (.inl i)
def line (l : Fin 7) : Vertex := .inl (.inr l)
def exceptional : Vertex := .inr ()

def Adjacent : Vertex → Vertex → Prop
  | .inl (.inl i), .inl (.inr l) => Incident i l ∧ (i,l) ≠ (3,4)
  | .inl (.inr l), .inl (.inl i) => Incident i l ∧ (i,l) ≠ (3,4)
  | .inl (.inl i), .inr _ => i = 3
  | .inr _, .inl (.inl i) => i = 3
  | .inl (.inr l), .inr _ => l = 4
  | .inr _, .inl (.inr l) => l = 4
  | _, _ => False
instance (a b : Vertex) : Decidable (Adjacent a b) := by
  rcases a with ((i|l)|⟨⟩) <;> rcases b with ((j|m)|⟨⟩) <;> unfold Adjacent <;> infer_instance

lemma adjacent_symm {a b : Vertex} (h : Adjacent a b) : Adjacent b a := by
  rcases a with ((i|l)|⟨⟩) <;> rcases b with ((j|m)|⟨⟩) <;> exact h

lemma adjacent_ne {a b : Vertex} (h : Adjacent a b) : a ≠ b := by
  rintro rfl
  rcases a with ((i|l)|⟨⟩) <;> exact h

/-- Keep at most the specified two points, but retain every line and the
subdivision vertex. Such an induced graph is a forest. -/
def Allowed (p q : Fin 7) : Vertex → Prop
  | .inl (.inl i) => i = p ∨ i = q
  | _ => True
instance (p q : Fin 7) (a : Vertex) : Decidable (Allowed p q a) := by
  rcases a with ((i|l)|⟨⟩) <;> unfold Allowed <;> infer_instance

/-- A leaf-elimination certificate, rooted at p. Ranks strictly rise towards
the unique common line and the root; the exceptional rank subdivides its edge.
This is a formula on the actual seven Fano vectors, not a graph hypothesis. -/
def rank (p q : Fin 7) : Vertex → ℕ
  | .inl (.inl i) => if i = p then 8 else if i = q then 4 else 0
  | .inl (.inr l) => if p ≠ q ∧ Incident p l ∧ Incident q l then 6 else 2
  | .inr _ => if (3:Fin 7) = p ∨ (3:Fin 7) = q then
      if p ≠ q ∧ Incident p 4 ∧ Incident q 4 then if p = 3 then 7 else 5 else 3
    else 1

def Certificate (p q : Fin 7) : Prop :=
  ∀ v a b : Vertex, (Allowed p q v ∧ Allowed p q a ∧ Allowed p q b ∧
    Adjacent v a ∧ Adjacent v b ∧ rank p q v ≤ rank p q a ∧ rank p q v ≤ rank p q b) → a = b
instance (p q : Fin 7) : Decidable (Certificate p q) := by
  unfold Certificate
  infer_instance

private lemma certificate_0_0 : Certificate 0 0 := by decide
private lemma certificate_0_1 : Certificate 0 1 := by decide
private lemma certificate_0_2 : Certificate 0 2 := by decide
private lemma certificate_0_3 : Certificate 0 3 := by decide
private lemma certificate_0_4 : Certificate 0 4 := by decide
private lemma certificate_0_5 : Certificate 0 5 := by decide
private lemma certificate_0_6 : Certificate 0 6 := by decide
private lemma certificate_1_0 : Certificate 1 0 := by decide
private lemma certificate_1_1 : Certificate 1 1 := by decide
private lemma certificate_1_2 : Certificate 1 2 := by decide
private lemma certificate_1_3 : Certificate 1 3 := by decide
private lemma certificate_1_4 : Certificate 1 4 := by decide
private lemma certificate_1_5 : Certificate 1 5 := by decide
private lemma certificate_1_6 : Certificate 1 6 := by decide
private lemma certificate_2_0 : Certificate 2 0 := by decide
private lemma certificate_2_1 : Certificate 2 1 := by decide
private lemma certificate_2_2 : Certificate 2 2 := by decide
private lemma certificate_2_3 : Certificate 2 3 := by decide
private lemma certificate_2_4 : Certificate 2 4 := by decide
private lemma certificate_2_5 : Certificate 2 5 := by decide
private lemma certificate_2_6 : Certificate 2 6 := by decide
private lemma certificate_3_0 : Certificate 3 0 := by decide
private lemma certificate_3_1 : Certificate 3 1 := by decide
private lemma certificate_3_2 : Certificate 3 2 := by decide
private lemma certificate_3_3 : Certificate 3 3 := by decide
private lemma certificate_3_4 : Certificate 3 4 := by decide
private lemma certificate_3_5 : Certificate 3 5 := by decide
private lemma certificate_3_6 : Certificate 3 6 := by decide
private lemma certificate_4_0 : Certificate 4 0 := by decide
private lemma certificate_4_1 : Certificate 4 1 := by decide
private lemma certificate_4_2 : Certificate 4 2 := by decide
private lemma certificate_4_3 : Certificate 4 3 := by decide
private lemma certificate_4_4 : Certificate 4 4 := by decide
private lemma certificate_4_5 : Certificate 4 5 := by decide
private lemma certificate_4_6 : Certificate 4 6 := by decide
private lemma certificate_5_0 : Certificate 5 0 := by decide
private lemma certificate_5_1 : Certificate 5 1 := by decide
private lemma certificate_5_2 : Certificate 5 2 := by decide
private lemma certificate_5_3 : Certificate 5 3 := by decide
private lemma certificate_5_4 : Certificate 5 4 := by decide
private lemma certificate_5_5 : Certificate 5 5 := by decide
private lemma certificate_5_6 : Certificate 5 6 := by decide
private lemma certificate_6_0 : Certificate 6 0 := by decide
private lemma certificate_6_1 : Certificate 6 1 := by decide
private lemma certificate_6_2 : Certificate 6 2 := by decide
private lemma certificate_6_3 : Certificate 6 3 := by decide
private lemma certificate_6_4 : Certificate 6 4 := by decide
private lemma certificate_6_5 : Certificate 6 5 := by decide
private lemma certificate_6_6 : Certificate 6 6 := by decide

lemma certificate (p q : Fin 7) : Certificate p q := by
  fin_cases p <;> fin_cases q
  · exact certificate_0_0
  · exact certificate_0_1
  · exact certificate_0_2
  · exact certificate_0_3
  · exact certificate_0_4
  · exact certificate_0_5
  · exact certificate_0_6
  · exact certificate_1_0
  · exact certificate_1_1
  · exact certificate_1_2
  · exact certificate_1_3
  · exact certificate_1_4
  · exact certificate_1_5
  · exact certificate_1_6
  · exact certificate_2_0
  · exact certificate_2_1
  · exact certificate_2_2
  · exact certificate_2_3
  · exact certificate_2_4
  · exact certificate_2_5
  · exact certificate_2_6
  · exact certificate_3_0
  · exact certificate_3_1
  · exact certificate_3_2
  · exact certificate_3_3
  · exact certificate_3_4
  · exact certificate_3_5
  · exact certificate_3_6
  · exact certificate_4_0
  · exact certificate_4_1
  · exact certificate_4_2
  · exact certificate_4_3
  · exact certificate_4_4
  · exact certificate_4_5
  · exact certificate_4_6
  · exact certificate_5_0
  · exact certificate_5_1
  · exact certificate_5_2
  · exact certificate_5_3
  · exact certificate_5_4
  · exact certificate_5_5
  · exact certificate_5_6
  · exact certificate_6_0
  · exact certificate_6_1
  · exact certificate_6_2
  · exact certificate_6_3
  · exact certificate_6_4
  · exact certificate_6_5
  · exact certificate_6_6


end HyperbolicObstruction.MacroGraph
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.MacroCycle
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.MacroGraph
open IncidenceTemplate

/-- Every nonempty vertex subset all of whose vertices have two distinct
neighbors in the subset contains at least three point vertices. -/
theorem three_points (S : Finset Vertex) (hne : S.Nonempty)
    (hn : ∀ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Adjacent v a ∧ Adjacent v b) :
    3 ≤ (Finset.univ.filter (fun i => point i ∈ S)).card := by
  classical
  by_contra! hc
  let P := Finset.univ.filter (fun i => point i ∈ S)
  have hP : P.card ≤ 2 := by dsimp [P]; omega
  obtain ⟨p,q,hpq⟩ : ∃ p q : Fin 7, ∀ i ∈ P, i = p ∨ i = q := by
    rcases Nat.lt_or_eq_of_le hP with h | h
    · have h' : P.card ≤ 1 := by omega
      by_cases hp : P.Nonempty
      · obtain ⟨p,hp⟩ := hp
        exact ⟨p,p,fun i hi => Or.inl ((Finset.card_le_one.mp h') i hi p hp)⟩
      · exact ⟨0,0,fun i hi => False.elim (hp ⟨i,hi⟩)⟩
    · obtain ⟨p,q,_,hpq⟩ := Finset.card_eq_two.mp h
      refine ⟨p,q,?_⟩
      intro i hi
      simpa only [hpq,Finset.mem_insert,Finset.mem_singleton] using hi
  have ha : ∀ v ∈ S, Allowed p q v := by
    intro v hv
    rcases v with ((i|l)|⟨⟩)
    · apply hpq i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    · trivial
    · trivial
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image S (rank p q) hne
  obtain ⟨a,haS,b,hbS,hab,hva,hvb⟩ := hn v hv
  exact hab (certificate p q v a b ⟨ha v hv, ha a haS, ha b hbS, hva, hvb,
    hmin a haS, hmin b hbS⟩)

/-- A cyclic simple macro polygon with at least three sides, expressed by its
actual vertices and successor. The normal-form splitting must produce this
data; all template bounds below are derived. -/
structure Polygon where
  n : ℕ
  vertex : Fin n → Vertex
  next : Equiv.Perm (Fin n)
  injective : Function.Injective vertex
  adjacent : ∀ i, Adjacent (vertex i) (vertex (next i))
  no_backtrack : ∀ i, next (next i) ≠ i

namespace Polygon
variable (P : Polygon)

def vertices : Finset Vertex := Finset.univ.image P.vertex

def points : Finset (Fin 7) := Finset.univ.filter (fun i => point i ∈ P.vertices)

lemma perimeter_le : P.n ≤ 15 := by
  have h := Fintype.card_le_of_injective P.vertex P.injective
  simpa [Vertex] using h

lemma two_neighbors : ∀ v ∈ P.vertices, ∃ a ∈ P.vertices, ∃ b ∈ P.vertices,
    a ≠ b ∧ Adjacent v a ∧ Adjacent v b := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  refine ⟨P.vertex (P.next i),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,
    P.vertex (P.next.symm i),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,?_,P.adjacent i,?_⟩
  · intro h
    have hi := P.injective h
    have he := congrArg P.next hi
    simp only [Equiv.apply_symm_apply] at he
    exact P.no_backtrack i he
  · have h := adjacent_symm (P.adjacent (P.next.symm i))
    simpa only [Equiv.apply_symm_apply] using h

lemma points_ge (h : 0 < P.n) : 3 ≤ P.points.card := by
  apply three_points P.vertices _ P.two_neighbors
  exact ⟨P.vertex ⟨0,h⟩,Finset.mem_image.mpr ⟨⟨0,h⟩,Finset.mem_univ _,rfl⟩⟩

end Polygon
end HyperbolicObstruction.MacroGraph
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.MacroWalk
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.MacroGraph

def graph : SimpleGraph Vertex where
  Adj := Adjacent
  symm := ⟨fun _ _ => adjacent_symm⟩
  loopless := ⟨fun _ adjacent => adjacent_ne adjacent rfl⟩

/-- The actual vertex-simple macro polygon obtained from a library cycle. -/
def ofCycle {u : Vertex} (p : graph.Walk u u) (hp : p.IsCycle) : Polygon where
  n := p.length
  vertex i := p.getVert i.val
  next := finRotate p.length
  injective := by
    intro i j h
    apply Fin.ext
    exact hp.getVert_injOn' (by simpa using Nat.le_sub_one_of_lt i.isLt)
      (by simpa using Nat.le_sub_one_of_lt j.isLt) h
  adjacent := by
    intro i
    have : NeZero p.length := ⟨by have := hp.three_le_length; omega⟩
    have hone : ((1 : Fin p.length) : ℕ) = 1 := by
      change 1 % p.length = 1
      exact Nat.mod_eq_of_lt (by have := hp.three_le_length; omega)
    have h := p.adj_getVert_succ i.isLt
    change Adjacent (p.getVert i.val) (p.getVert (i.val + 1)) at h
    change Adjacent (p.getVert i.val) (p.getVert (finRotate p.length i).val)
    rw [finRotate_apply,Fin.val_add]
    by_cases hi : i.val + 1 < p.length
    · simpa only [hone,
        Nat.mod_eq_of_lt hi] using h
    · have he : i.val + 1 = p.length := by omega
      simpa only [hone,
        he,Nat.mod_self,SimpleGraph.Walk.getVert_length,SimpleGraph.Walk.getVert_zero] using h
  no_backtrack := by
    intro i he
    have : NeZero p.length := ⟨by have := hp.three_le_length; omega⟩
    simp only [finRotate_apply] at he
    have hval := congrArg Fin.val he
    have h3 := hp.three_le_length
    have hone : ((1 : Fin p.length) : ℕ) = 1 := by
      change 1 % p.length = 1
      exact Nat.mod_eq_of_lt (by omega)
    simp only [Fin.val_add,hone] at hval
    by_cases h1 : i.val + 1 < p.length
    · rw [Nat.mod_eq_of_lt h1] at hval
      by_cases h2 : i.val + 2 < p.length
      · rw [show i.val + 1 + 1 = i.val + 2 by omega, Nat.mod_eq_of_lt h2] at hval
        omega
      · rw [show i.val + 1 + 1 = p.length by omega, Nat.mod_self] at hval
        omega
    · rw [show i.val + 1 = p.length by omega, Nat.mod_self] at hval
      simp only [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < p.length by omega)] at hval
      omega

theorem cycle_perimeter {u : Vertex} (p : graph.Walk u u) (hp : p.IsCycle) :
    p.length ≤ 15 := (ofCycle p hp).perimeter_le

theorem cycle_points {u : Vertex} (p : graph.Walk u u) (hp : p.IsCycle) :
    3 ≤ (ofCycle p hp).points.card :=
  (ofCycle p hp).points_ge (by have := hp.three_le_length; exact lt_of_lt_of_le (by decide) this)

/-- Literal top-cone walks, including all repeats, have a finite simple-cycle
normalization preserving any specified antisymmetric lifted triangle chain.
No minimum diagram or abstract polygon hypothesis is used here. -/
theorem normalize_walk {A : Type*} [AddCommGroup A]
    (c : graph.Dart → A) (hc : ∀ d, c d.symm = -c d)
    {u : Vertex} (p : graph.Walk u u) :
    ∃ cs : List (ConeWalks.Circuit graph),
      ConeWalks.chain c p = ConeWalks.total c cs ∧
      ConeWalks.perimeter cs ≤ p.length ∧
      ∀ q ∈ cs, q.2.val.length ≤ 15 ∧ 3 ≤ (ofCycle q.2.val q.2.property).points.card := by
  obtain ⟨cs,he,hl⟩ := ConeWalks.decompose_closed c hc p
  exact ⟨cs,he,hl,fun q _ => ⟨cycle_perimeter q.2.val q.2.property,cycle_points q.2.val q.2.property⟩⟩

end HyperbolicObstruction.MacroGraph
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IncidenceTemplate
section
namespace OAI

section
section
noncomputable section
namespace HyperbolicObstruction

namespace IncidenceTemplate

abbrev Row := Fin 7 ⊕ (Unit ⊕ TwoPath)

instance instRowDecidableEq : DecidableEq Row := instDecidableEqSum

lemma card_rows : Fintype.card Row = 98 := by
  simp [Fintype.card_sum, card_twoPaths]

/-- The 98 distinct array types of the exact master pattern. -/
def rowSupport : Row → Finset Field
  | Sum.inl i => (fan i).map Function.Embedding.inl
  | Sum.inr (Sum.inl _) => Finset.univ.map Function.Embedding.inl
  | Sum.inr (Sum.inr τ) => squareSupport τ

def rowCost : Row → ℤ
  | Sum.inl i => (fan i).card - 2
  | Sum.inr (Sum.inl _) => 12
  | Sum.inr (Sum.inr _) => 2

def pattern : SparsePattern.Pattern Field Row where
  support := rowSupport
  cost := rowCost
  nonneg r := by
    rcases r with i | (_ | τ)
    · have h := fan_card_lower i
      dsimp [rowCost]
      omega
    · norm_num [rowCost]
    · norm_num [rowCost]

lemma pattern_exponent (W : Finset Field) :
    pattern.exponent W = criticalExponent W := by
  classical
  change (W.card : ℤ) - (∑ r, if rowSupport r ⊆ W then rowCost r else 0) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  dsimp only [rowSupport, rowCost]
  simp only [Finset.map_inl_subset_iff_subset_toLeft, Finset.univ_subset_iff]
  rw [count_split, Nat.cast_add, Nat.cast_sum]
  unfold criticalExponent coreExponent freshScore
  rw [Finset.sum_sub_distrib]
  ring_nf
  rfl

lemma rowSupport_card (r : Row) : 3 ≤ (rowSupport r).card := by
  rcases r with i | (_ | τ)
  · simpa [rowSupport] using fan_card_lower i
  · simp [rowSupport, card_edges]
  · have hn := twoPath_ne τ
    simp [rowSupport, squareSupport, hn]

lemma admissible_card (S : Finset Field) (hS : Admissible S) : S.card ≤ 3 := by
  rcases hS with ⟨he, hc⟩ | ⟨τ, _, hc⟩
  · have hh := Finset.card_toLeft_add_card_toRight (u := S)
    rw [he, Finset.card_empty, add_zero] at hh
    exact hh ▸ hc.1
  · omega

lemma admissible_subset {S T : Finset Field} (hT : Admissible T)
    (hST : S ⊆ T) : Admissible S := by
  rcases hT with ⟨ht, hc, hf⟩ | ⟨τ, hs, hc⟩
  · left
    refine ⟨?_, (Finset.card_le_card (Finset.toLeft_subset_toLeft hST)).trans hc, ?_⟩
    · exact Finset.subset_empty.mp (ht ▸ Finset.toRight_subset_toRight hST)
    · intro i
      exact (Finset.card_le_card (Finset.inter_subset_inter_right
        (Finset.toLeft_subset_toLeft hST))).trans (hf i)
  · exact Or.inr ⟨τ, hST.trans hs, (Finset.card_le_card hST).trans hc⟩

/-- The closure and its whole-integer positive margin with no uninstantiated
budget hypotheses: this is the exact master-pattern closure of Section 4. -/
theorem exists_critical_closure (I : Finset Field) (e : Field) (he : e ∉ I)
    (hadm : Admissible (insert e I)) :
    ∃ U : Finset Field, I ⊆ U ∧ criticalExponent U = I.card ∧ e ∉ U ∧
      ∀ V : Finset Field, V.Nonempty → Disjoint V U →
        1 ≤ criticalExponent (U ∪ V) - criticalExponent U := by
  have hcard := admissible_card _ hadm
  rw [Finset.card_insert_of_notMem he] at hcard
  have hsmall : I.card ≤ 2 := by omega
  have hnone (r : Row) : ¬rowSupport r ⊆ I := by
    intro hs
    have hle := Finset.card_le_card hs
    have hlo := rowSupport_card r
    omega
  have hi : pattern.exponent I = I.card :=
    pattern.exponent_eq_card I hnone
  have hIadm := admissible_subset hadm (Finset.subset_insert e I)
  obtain ⟨U, hu, hc, heu, hgap⟩ := pattern.critical_closure I e he hi
    (fun W hW => by rw [pattern_exponent]; exact criticalExponent_admissible I W hIadm hW)
    (fun W hW => by rw [pattern_exponent]; exact criticalExponent_admissible _ W hadm hW)
  refine ⟨U, hu, ?_, heu, ?_⟩
  · simpa only [pattern_exponent] using hc
  · intro V hV hdis
    simpa only [pattern_exponent] using hgap V hV hdis

end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI
end
end
end
