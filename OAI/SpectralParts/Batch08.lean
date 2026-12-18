module
-- Split at an original section boundary. See NOTICE and audit/line-limits.md.
public import OAI.SpectralParts.Batch08First

@[expose] public section
-- PART OAI.SpectralParts.P32
section


-- MODULE OAI.Fused.B0164
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.MetricLimitPrice
section
/-!
# Placement prices on a pointed metric ultralimit

For a fixed tensor, the vanishing of its price at a collapsed placement and
the finite-index transport inequality both pass to the metric ultralimit.
Every choice of bounded representatives yields the same price. The proof
uses a single ultrafilter for all finite index types and all price functions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter Topology HyperbolicObstruction MetricLimit

universe u v
variable {U : Ultrafilter ℕ} {X : ℕ → Type u} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}
variable {A : Type v} [Fintype A]

private def sectionCost (w : A → ℝ) (p q : A → Bounded U X o) (n : ℕ) : ℝ :=
  ∑ a, dist ((p a).val n) ((q a).val n) * w a

private theorem tendsto_sectionCost (w : A → ℝ) (p q : A → Bounded U X o) :
    Tendsto (sectionCost w p q) (U : Filter ℕ)
      (𝓝 (∑ a, dist (point (p a)) (point (q a)) * w a)) :=
  tendsto_finsetSum _ (fun a _ ↦ (tendsto_point_dist (p a) (q a)).mul_const (w a))

def sectionPrice (H : (n : ℕ) → (A → X n) → ℝ) (p : A → Bounded U X o) : ℝ :=
  limUnder (U : Filter ℕ) (fun n ↦ H n (fun a ↦ (p a).val n))

private theorem tendsto_sectionPrice (w : A → ℝ) (H : (n : ℕ) → (A → X n) → ℝ)
    (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (p : A → Bounded U X o) :
    Tendsto (fun n ↦ H n (fun a ↦ (p a).val n)) (U : Filter ℕ) (𝓝 (sectionPrice H p)) := by
  let base : Bounded U X o := ⟨o, 0, by simp⟩
  let B := (∑ a, dist (point (p a)) (point base) * w a) + 1
  have hb : ∀ᶠ n in (U : Filter ℕ), sectionCost w p (fun _ ↦ base) n < B :=
    (tendsto_sectionCost w p (fun _ ↦ base)).eventually_lt_const (lt_add_one _)
  let f (n : ℕ) := H n (fun a ↦ (p a).val n)
  have hm : Metric.closedBall (0 : ℝ) B ∈ U.map f := by
    apply hb.mono
    intro n hn
    have h := hmove n (fun a ↦ (p a).val n) (fun _ ↦ o n)
    rw [hzero] at h
    exact h.trans hn.le
  obtain ⟨_, _, ht⟩ := (isCompact_closedBall (0 : ℝ) B).ultrafilter_le_nhds' _ hm
  exact tendsto_nhds_limUnder ⟨_, ht⟩

private theorem dist_sectionPrice_le (w : A → ℝ) (H : (n : ℕ) → (A → X n) → ℝ)
    (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (p q : A → Bounded U X o) :
    dist (sectionPrice H p) (sectionPrice H q) ≤ ∑ a, dist (point (p a)) (point (q a)) * w a :=
  le_of_tendsto_of_tendsto' ((tendsto_sectionPrice w H hzero hmove p).dist
    (tendsto_sectionPrice w H hzero hmove q)) (tendsto_sectionCost w p q)
    (fun n ↦ hmove n _ _)

def representative (x : Space (U := U) (X := X) (o := o)) : Bounded U X o :=
  (SeparationQuotient.surjective_mk x).choose

private theorem point_representative (x : Space (U := U) (X := X) (o := o)) :
    point (representative x) = x := (SeparationQuotient.surjective_mk x).choose_spec

/-- The ultralimit price at a placement of points of the separated metric ultralimit. -/
def metricLimitPrice (H : (n : ℕ) → (A → X n) → ℝ)
    (q : A → Space (U := U) (X := X) (o := o)) : ℝ :=
  sectionPrice H (representative ∘ q)

/-- For any bounded representatives of the placed indices, the prices
converge to their value on the separated metric ultralimit. -/
theorem tendsto_metricLimitPrice (w : A → ℝ) (H : (n : ℕ) → (A → X n) → ℝ)
    (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (p : A → Bounded U X o) :
    Tendsto (fun n ↦ H n (fun a ↦ (p a).val n)) (U : Filter ℕ)
      (𝓝 (metricLimitPrice H (point ∘ p))) := by
  have h := dist_sectionPrice_le w H hzero hmove p (representative ∘ point ∘ p)
  simp only [Function.comp_apply, point_representative, dist_self, zero_mul, Finset.sum_const_zero,
    dist_le_zero] at h
  rw [metricLimitPrice, ← h]
  exact tendsto_sectionPrice w H hzero hmove p

/-- The weighted transport inequality and the zero price for a collapsed
placement hold on all points of the metric ultralimit. -/
theorem metricLimitPrice_spec (w : A → ℝ) (H : (n : ℕ) → (A → X n) → ℝ)
    (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a) :
    (∀ x : Space (U := U) (X := X) (o := o), metricLimitPrice H (fun _ ↦ x) = 0) ∧
    ∀ p q : A → Space (U := U) (X := X) (o := o),
      dist (metricLimitPrice H p) (metricLimitPrice H q) ≤ ∑ a, dist (p a) (q a) * w a := by
  refine ⟨fun x ↦ ?_, fun p q ↦ ?_⟩
  · apply tendsto_nhds_unique (tendsto_sectionPrice w H hzero hmove (fun _ ↦ representative x))
    exact tendsto_const_nhds.congr (fun n ↦ (hzero n _).symm)
  · simpa only [metricLimitPrice, Function.comp_apply, point_representative] using
      dist_sectionPrice_le w H hzero hmove (representative ∘ p) (representative ∘ q)

/-- Convexity along synchronized geodesics passes to the quotient prices in a
CAT(0) ultralimit. -/
theorem metricLimitPrice_jointConvex (hX : ∀ n, CATZero (X n)) (w : A → ℝ)
    (H : (n : ℕ) → (A → X n) → ℝ) (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (hconv : ∀ n p q t, t ∈ Set.Icc (0 : ℝ) 1 →
      H n (fun a ↦ CATZero.segment (hX n) (p a) (q a) t) ≤ (1-t) * H n p + t * H n q)
    (p q : A → Space (U := U) (X := X) (o := o)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    metricLimitPrice H (fun a ↦ CATZero.segment (MetricLimit.catZero hX) (p a) (q a) t) ≤
      (1-t) * metricLimitPrice H p + t * metricLimitPrice H q := by
  let m (a : A) := MetricLimit.segment hX (representative (p a)) (representative (q a)) t
  have hm := tendsto_metricLimitPrice w H hzero hmove m
  have he (a : A) : point (m a) = CATZero.segment (MetricLimit.catZero hX) (p a) (q a) t := by
    simp only [m, point_segment hX _ _ ht, point_representative]
  rw [show point ∘ m = _ by exact funext he] at hm
  apply le_of_tendsto_of_tendsto' hm
    (((tendsto_sectionPrice w H hzero hmove (representative ∘ p)).const_mul (1-t)).add
      ((tendsto_sectionPrice w H hzero hmove (representative ∘ q)).const_mul t))
  intro n
  simpa only [Function.comp_apply, m, segment_val hX _ _ ht] using
    hconv n (fun a ↦ (representative (p a)).val n) (fun a ↦ (representative (q a)).val n) t ht

/-- A unit binary wire has price equal to the distance in the actual metric ultralimit. -/
theorem metricLimitPrice_wire (p : Fin 2 → Space (U := U) (X := X) (o := o)) :
    metricLimitPrice (fun _ q ↦ dist (q 0) (q 1)) p = dist (p 0) (p 1) := by
  have h := tendsto_point_dist (representative (p 0)) (representative (p 1))
  rw [point_representative, point_representative] at h
  exact h.limUnder_eq

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralMetricLimit
section
/-! # Spectral structure on the pointed ultralimit of varying spectral spaces

Using the coordinate representatives with unit scale in the spectral blowup
construction puts spectral prices on the separated metric ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SpectralPlacementPrices

open Filter Topology HyperbolicObstruction MetricLimit SiteTensor

variable {K : Type*} [Field K] {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}

def rep {U : Ultrafilter ℕ} (x : Space (U := U) (X := X) (o := o)) : Bounded U X o :=
  (SeparationQuotient.surjective_mk x).choose

theorem point_rep {U : Ultrafilter ℕ} (x : Space (U := U) (X := X) (o := o)) :
    point (rep x) = x := (SeparationQuotient.surjective_mk x).choose_spec

/-- All tensor prices on the actual separated ultralimit of the varying
pointed spaces `(X n, o n)`. -/
def metricLimit (U : Ultrafilter ℕ) (P : ∀ n, SpectralPlacementPrices K (X n)) :
    SpectralPlacementPrices K (Space (U := U) (X := X) (o := o)) :=
  blowupFamily P U (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun n x ↦ (rep x).val n)
    (point (⟨o, 0, by simp⟩ : Bounded U X o))
    (fun x y ↦ by simpa only [div_one, point_rep] using tendsto_point_dist (rep x) (rep y))

/-- The ultralimit prices simultaneously agree with the limits on every
bounded representative of every finite placed tensor. -/
theorem metricLimit_price_tendsto (U : Ultrafilter ℕ) (P : ∀ n, SpectralPlacementPrices K (X n))
    {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → Bounded U X o) :
    Tendsto (fun n ↦ (P n).price T (fun i ↦ (p i).val n)) (U : Filter ℕ)
      (𝓝 ((metricLimit U P).price T (point ∘ p))) := by
  change Tendsto _ _ (𝓝 (limUnder (U : Filter ℕ)
    (fun n ↦ (P n).price T (fun i ↦ (rep (point (p i))).val n) / 1)))
  simp only [div_one]
  exact tendsto_metricLimitPrice _ _ (fun n ↦ (P n).collapsed T) (fun n ↦ (P n).transport T) p

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.MidpointTower.GeodesicExtensionUnion
section
/-! # The increasing union of finite spectral extensions

Each stage embeds into a single pointed ultralimit by following the site
through all later stages. The union of these images is closed under taking
midpoints and inherits every tensor price from the ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace MidpointTower

open Filter Topology HyperbolicObstruction MetricLimit SiteTensor

variable {K : Type*} [Field K] (T : MidpointTower K)

def push {n m : ℕ} (h : n ≤ m) (x : (T.stage n).carrier) : (T.stage m).carrier :=
  Nat.leRecOn (motive := fun i ↦ (T.stage i).carrier) h (fun {i} ↦ (T.step i).map) x

private theorem push_trans {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) (x : (T.stage n).carrier) :
    T.push (h.trans h') x = T.push h' (T.push h x) :=
  Nat.leRecOn_trans (motive := fun i ↦ (T.stage i).carrier) h h' x

private def pushEmbedding {n m : ℕ} (h : n ≤ m) :
    PriceEmbedding (T.stage n).prices (T.stage m).prices where
  map := T.push h
  isometry := by
    induction m, h using Nat.le_induction with
    | base =>
      apply Isometry.of_dist_eq
      intro x y
      simp only [push, Nat.leRecOn_self]
    | succ m h ih =>
      apply Isometry.of_dist_eq
      intro x y
      simpa only [push, Nat.leRecOn_succ h, (T.step m).isometry.dist_eq] using ih.dist_eq x y
  price := by
    intro I _ R p
    induction m, h using Nat.le_induction with
    | base => simp [push, Function.comp_def, Nat.leRecOn_self]
    | succ m h ih =>
      rw [← ih, ← (T.step m).price R (T.push h ∘ p)]
      simp only [push, Function.comp_def, Nat.leRecOn_succ h]

variable (o : (T.stage 0).carrier)

abbrev basepoint (n : ℕ) := T.push (Nat.zero_le n) o

abbrev tailU := Ultrafilter.of (atTop : Filter ℕ)

private def sectionAt (n : ℕ) (x : (T.stage n).carrier) :
    Bounded tailU (fun i ↦ (T.stage i).carrier) (T.basepoint o) where
  val k := if h : n ≤ k then T.push h x else T.basepoint o k
  bound := by
    refine ⟨dist (T.basepoint o n) x, fun k ↦ ?_⟩
    split_ifs with h
    · change dist (T.push (Nat.zero_le k) o) _ ≤ _
      rw [T.push_trans (Nat.zero_le n) h]
      exact ((T.pushEmbedding h).isometry.dist_eq _ _).le
    · simp [dist_nonneg]

abbrev ambient := Space (U := tailU) (X := fun i ↦ (T.stage i).carrier) (o := T.basepoint o)

abbrev prices : SpectralPlacementPrices K (T.ambient o) :=
  SpectralPlacementPrices.metricLimit tailU (fun n ↦ (T.stage n).prices)

private def embed (n : ℕ) : PriceEmbedding (T.stage n).prices (T.prices o) where
  map x := point (T.sectionAt o n x)
  isometry := by
    apply Isometry.of_dist_eq
    intro x y
    apply tendsto_nhds_unique (tendsto_point_dist (T.sectionAt o n x) (T.sectionAt o n y))
    apply tendsto_const_nhds.congr'
    filter_upwards [Ultrafilter.of_le (atTop : Filter ℕ) (eventually_ge_atTop n)] with k hk
    simpa only [sectionAt, dite_eq_left hk, pushEmbedding] using ((T.pushEmbedding hk).isometry.dist_eq x y).symm
  price := by
    intro I _ R p
    apply tendsto_nhds_unique (SpectralPlacementPrices.metricLimit_price_tendsto tailU
      (fun k ↦ (T.stage k).prices) R (T.sectionAt o n ∘ p))
    apply tendsto_const_nhds.congr'
    filter_upwards [Ultrafilter.of_le (atTop : Filter ℕ) (eventually_ge_atTop n)] with k hk
    exact (by simpa only [Function.comp_def, sectionAt, dite_eq_left hk, pushEmbedding] using
      ((T.pushEmbedding hk).price R p).symm)

private theorem embed_push {n m : ℕ} (h : n ≤ m) (x : (T.stage n).carrier) :
    (T.embed o m).map (T.push h x) = (T.embed o n).map x := by
  apply dist_eq_zero.mp
  apply tendsto_nhds_unique (tendsto_point_dist (T.sectionAt o m (T.push h x)) (T.sectionAt o n x))
  apply tendsto_const_nhds.congr'
  filter_upwards [Ultrafilter.of_le (atTop : Filter ℕ) (eventually_ge_atTop m)] with k hk
  simp only [sectionAt, dite_eq_left hk, dite_eq_left (h.trans hk), T.push_trans h hk, dist_self]

/-- The union of the finite stages is a metric spectral space with exact
midpoints, preserving the placement prices of the first stage. -/
theorem exists_midpoint_union (o : (T.stage 0).carrier) :
    ∃ (X : Type) (_ : MetricSpace X) (P : SpectralPlacementPrices K X),
      Nonempty (PriceEmbedding (T.stage 0).prices P) ∧
      ∀ a b : X, ∃ m, IsWireMidpoint a b m := by
  classical
  let S : Set (T.ambient o) := ⋃ n, Set.range (T.embed o n).map
  let ι (n : ℕ) (x : (T.stage n).carrier) : S :=
    ⟨(T.embed o n).map x, Set.mem_iUnion.mpr ⟨n, x, rfl⟩⟩
  let P := (T.prices o).pullback (Subtype.val : S → _) isometry_subtype_coe
  let f : PriceEmbedding (T.stage 0).prices P := {
    map := ι 0
    isometry := (T.embed o 0).isometry
    price := (T.embed o 0).price }
  refine ⟨S, inferInstance, P, ⟨f⟩, ?_⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j, y, rfl⟩ := Set.mem_iUnion.mp hb
  let k := max i j
  let u := T.push (le_max_left i j) x
  let v := T.push (le_max_right i j) y
  obtain ⟨m, hm⟩ := T.midpoint k u v
  refine ⟨ι (k+1) m, ?_⟩
  change IsWireMidpoint ((T.embed o i).map x) ((T.embed o j).map y) ((T.embed o (k+1)).map m)
  have eqstep (w : (T.stage k).carrier) :
      (T.embed o (k+1)).map ((T.step k).map w) = (T.embed o k).map w := by
    simpa only [push, Nat.leRecOn_succ'] using T.embed_push o (Nat.le_succ k) w
  have h := hm.map (T.embed o (k+1)).isometry
  rw [eqstep, eqstep] at h
  dsimp only [u, v, k] at h
  rwa [T.embed_push, T.embed_push] at h

end MidpointTower

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.MetricLimitComplete
section
/-! # Completeness of the countable pointed ultralimit

A Cauchy sequence in a cofinal ultralimit converges by following increasingly
long finite lists of representatives on an ultrafilter-large set of indices.
The factor spaces need only be metric spaces.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Topology HyperbolicObstruction MetricLimit

/-- The separated metric ultralimit along any ultrafilter on the naturals
finer than the tail filter is complete. -/
theorem completeSpace_metricLimit {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {o : ∀ n, X n} :
    CompleteSpace (Space (U := U) (X := X) (o := o)) := by
  classical
  let b (j : ℕ) : ℝ := 1 / (j + 1)
  have hb (j : ℕ) : 0 < b j := by dsimp [b]; positivity
  apply Metric.complete_of_convergent_controlled_sequences b hb
  intro q hq
  choose r hr using fun j ↦ SeparationQuotient.surjective_mk (q j)
  have hd (i j : ℕ) (hij : i ≤ j) :
      ∀ᶠ n in (U : Filter ℕ), dist ((r i).val n) ((r j).val n) ≤ 2 * b i := by
    have h := tendsto_point_dist (r i) (r j)
    change Tendsto _ _ (𝓝 (dist (SeparationQuotient.mk (r i)) (SeparationQuotient.mk (r j)))) at h
    rw [hr, hr] at h
    exact (h.eventually_lt_const (by linarith [hq i i j le_rfl hij, hb i])).mono
      (fun _ ↦ le_of_lt)
  let Good (n k : ℕ) : Prop := ∀ i ∈ Finset.range (k+1), ∀ j ∈ Finset.range (k+1),
    i ≤ j → dist ((r i).val n) ((r j).val n) ≤ 2 * b i
  have hevent (k : ℕ) : ∀ᶠ n in (U : Filter ℕ), Good n k := by
    apply (Finset.eventually_all _).2
    intro i _
    apply (Finset.eventually_all _).2
    intro j _
    by_cases hij : i ≤ j
    · exact (hd i j hij).mono (fun _ hn _ ↦ hn)
    · exact Eventually.of_forall (fun _ h ↦ (hij h).elim)
  let diag (n : ℕ) := Nat.findGreatest (Good n) n
  have hg (n : ℕ) : Good n (diag n) := by
    apply Nat.findGreatest_spec (Nat.zero_le _)
    simp [Good, mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (hb 0).le]
  have hdiag (i : ℕ) : ∀ᶠ n in (U : Filter ℕ), i ≤ diag n := by
    filter_upwards [hU (eventually_ge_atTop i), hevent i] with n hin hgood
    exact Nat.le_findGreatest hin hgood
  obtain ⟨R, hR⟩ := (r 0).bound
  let x : Bounded U X o := ⟨fun n ↦ (r (diag n)).val n, R + 2 * b 0, fun n ↦
    (dist_triangle _ ((r 0).val n) _).trans (add_le_add (hR n)
      (hg n 0 (by simp) (diag n) (by simp) (Nat.zero_le _)))⟩
  have hclose (i : ℕ) : dist (q i) (point x) ≤ 2 * b i := by
    rw [← hr i]
    apply le_of_tendsto (tendsto_point_dist (r i) x)
    filter_upwards [hdiag i] with n hn
    exact hg n i (Finset.mem_range.mpr (by omega)) (diag n) (by simp) hn
  refine ⟨point x, Metric.tendsto_nhds.mpr (fun ε hε ↦ ?_)⟩
  have hlim : Tendsto (fun n ↦ 2 * b n) atTop (𝓝 0) := by
    simpa [b] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  exact (hlim.eventually_lt_const hε).mono (fun i hi ↦ (hclose i).trans_lt hi)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GeodesicExtensionUltrapower
section
/-! # A complete geodesic extension of a spectral space with exact midpoints

Constant sequences preserve every finite placement price in the metric ultrapower.
Choosing midpoints coordinatewise gives exact midpoints in that complete space.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
section

open Filter Topology HyperbolicObstruction MetricLimit

universe u
variable {X : Type u} [MetricSpace X]

private theorem metricLimit_has_midpoints (U : Ultrafilter ℕ) (o : X)
    (hm : ∀ a b : X, ∃ m, IsWireMidpoint a b m) :
    ∀ a b : Space (U := U) (X := fun _ ↦ X) (o := fun _ ↦ o), ∃ m, IsWireMidpoint a b m := by
  intro a b
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk a
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk b
  choose v hv using fun n ↦ hm (a.val n) (b.val n)
  obtain ⟨R, hR⟩ := a.bound
  obtain ⟨D, hD⟩ := bounded_dist a b
  let m : Bounded U (fun _ ↦ X) (fun _ ↦ o) := ⟨v, R + D / 2, fun n ↦ by
    have ht := dist_triangle o (a.val n) (v n)
    rw [(hv n).1] at ht
    linarith [hR n, (hD n).2]⟩
  refine ⟨point m, ?_, ?_⟩
  · apply tendsto_nhds_unique (tendsto_point_dist a m)
    apply ((tendsto_point_dist a b).div_const 2).congr'
    exact Eventually.of_forall fun n ↦ (hv n).1.symm
  · apply tendsto_nhds_unique (tendsto_point_dist b m)
    apply ((tendsto_point_dist a b).div_const 2).congr'
    exact Eventually.of_forall fun n ↦ (hv n).2.symm

/-- A complete geodesic spectral space containing a price-preserving isometric copy
of a pointed spectral space with exact midpoints. -/
theorem exists_complete_geodesic_price_extension {K : Type*} [Field K]
    (P : SpectralPlacementPrices K X) (o : X) (hmid : ∀ a b : X, ∃ m, IsWireMidpoint a b m) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (PriceEmbedding P Q) ∧ CompleteSpace Y ∧ IsGeodesic Y := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let Y := Space (U := U) (X := fun _ ↦ X) (o := fun _ ↦ o)
  let c (x : X) : Bounded U (fun _ ↦ X) (fun _ ↦ o) := ⟨fun _ ↦ x, dist o x, fun _ ↦ le_rfl⟩
  let Q : SpectralPlacementPrices K Y := SpectralPlacementPrices.metricLimit U (fun _ ↦ P)
  let f : PriceEmbedding P Q := {
    map := point ∘ c
    isometry := Isometry.of_dist_eq fun x y ↦ tendsto_nhds_unique
      (tendsto_point_dist (c x) (c y)) tendsto_const_nhds
    price := fun T p ↦ tendsto_nhds_unique
      (SpectralPlacementPrices.metricLimit_price_tendsto U (fun _ ↦ P) T (c ∘ p)) tendsto_const_nhds }
  let : CompleteSpace Y := completeSpace_metricLimit (Ultrafilter.of_le atTop)
  choose mid h using metricLimit_has_midpoints U o hmid
  refine ⟨Y, inferInstance, Q, ⟨f⟩, inferInstance, isGeodesic_of_exactMidpoints mid ?_⟩
  exact fun a b ↦ ⟨(h a b).1, (dist_comm _ _).trans (h a b).2⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GeodesicExtension
section
/-! # Complete geodesic extensions of finite spectral configurations

Finite one-party interpolation suffices to realize every finite spectral price
in a complete geodesic space over the same ground field. The embedding
preserves the prices of all tensors, including placements with repeated sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open HyperbolicObstruction SiteTensor

variable {K : Type*} [Field K]

/-- Pass from finite one-point interpolation to a complete geodesic spectral
space preserving every old placement price. -/
theorem HasFiniteMidpointExtensions.complete_geodesic_extension
    (h : HasFiniteMidpointExtensions K) (A : FinitePriceSpace K) (o : A.carrier) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (PriceEmbedding A.prices Q) ∧ CompleteSpace Y ∧ IsGeodesic Y := by
  obtain ⟨T, ⟨f⟩⟩ := h.tower A
  obtain ⟨X, _, P, ⟨g⟩, hm⟩ := T.exists_midpoint_union (f.map o)
  obtain ⟨Y, met, Q, ⟨j⟩, complete, geodesic⟩ :=
    exists_complete_geodesic_price_extension P (g.map (f.map o)) hm
  exact ⟨Y, met, Q, ⟨(f.trans g).trans j⟩, complete, geodesic⟩

/-- A single complete geodesic space realizes all the finite placed values
at the prescribed scaled normalized spectral point. -/
theorem HasFiniteMidpointExtensions.realize_point (h : HasFiniteMidpointExtensions K)
    {J : Type} [Fintype J] [Nonempty J]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y) (p : J → Y),
      CompleteSpace Y ∧ IsGeodesic Y ∧
      (∀ a b, dist (p a) (p b) = rawWireDistance φ c a b) ∧
      ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (v : I → J),
        Q.price T (p ∘ v) = rawLogPrice φ c (T.group v) := by
  obtain ⟨X, met, P, q, hq, hd, hp⟩ := exists_metric_price_realization φ c hc
  let A : FinitePriceSpace K := ⟨X, met, Finite.of_surjective q hq, P⟩
  obtain ⟨Y, metY, Q, ⟨f⟩, hy, hgeo⟩ := h.complete_geodesic_extension A (q (Classical.arbitrary J))
  exact ⟨Y, metY, Q, f.map ∘ q, hy, hgeo, fun a b ↦ (f.isometry.dist_eq _ _).trans (hd a b),
    fun T v ↦ (f.price T (q ∘ v)).trans (hp T v)⟩

/-- Every nonempty finite spectral space over any field embeds in a complete
geodesic spectral space over that field, with all original prices preserved. -/
theorem FinitePriceSpace.exists_complete_geodesic_extension (A : FinitePriceSpace K)
    (o : A.carrier) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (PriceEmbedding A.prices Q) ∧ CompleteSpace Y ∧ IsGeodesic Y :=
  SpectralPlacementPrices.exists_finite_midpoint_extension.complete_geodesic_extension A o

/-- Every finite normalized point, at any nonnegative scale, has a complete
geodesic metric realization. The same placement computes all raw tensor
prices and all wire distances. -/
theorem SpectralPlacementPrices.realize_finite_point_geodesic
    {J : Type} [Fintype J] [Nonempty J]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y) (p : J → Y),
      CompleteSpace Y ∧ IsGeodesic Y ∧
      (∀ a b, dist (p a) (p b) = rawWireDistance φ c a b) ∧
      ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (v : I → J),
        Q.price T (p ∘ v) = rawLogPrice φ c (T.group v) :=
  exists_finite_midpoint_extension.realize_point φ c hc

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ArbitrarySpectralExtension
section
/-!
# Complete geodesic extension of an arbitrary pointed spectral space

Realize every finite subset together with the base point in a geodesic
spectral space. The ultrafilter on finite subsets contains every inclusion
tail. Consequently each fixed finite list of sites retains all distances
and tensor prices in the metric ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open Filter Topology HyperbolicObstruction SiteTensor

universe u
variable {X : Type u} [MetricSpace X] {K : Type*} [Field K]

/-- Outside the finite set, assign the base point. This gives a uniformly
bounded section for each old point in the eventual ultralimit. -/
private theorem finite_midpoint_model (P : SpectralPlacementPrices K X) (o : X) (S : Finset X) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y) (g : X → Y),
      (∀ a b : Y, ∃ m, IsWireMidpoint a b m) ∧
      (∀ x, dist (g o) (g x) ≤ dist o x) ∧
      (∀ x ∈ S, ∀ y ∈ S, dist (g x) (g y) = dist x y) ∧
      ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → X), (∀ i, p i ∈ S) →
        Q.price T (g ∘ p) = P.price T p := by
  classical
  let F := insert o S
  let e := Fintype.equivFin (↥F)
  let E : Fin (Fintype.card (↥F)) ↪ X := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let := MetricSpace.induced E E.injective inferInstance
  have hE : Isometry E := Isometry.of_dist_eq fun _ _ ↦ rfl
  let r (x : X) : Fin (Fintype.card (↥F)) :=
    e (if hx : x ∈ F then ⟨x, hx⟩ else ⟨o, Finset.mem_insert_self ..⟩)
  have hre (x : X) (hx : x ∈ F) : E (r x) = x := by simp [E, e, r, hx]
  have ho : o ∈ F := Finset.mem_insert_self ..
  let A : FinitePriceSpace K := ⟨_, inferInstance, inferInstance, P.pullback E hE⟩
  obtain ⟨T, ⟨f⟩⟩ := SpectralPlacementPrices.exists_finite_midpoint_extension.tower A
  obtain ⟨Y, met, Q, ⟨j⟩, hmid⟩ := T.exists_midpoint_union (f.map (r o))
  let g := f.trans j
  have hd (x y : X) (hx : x ∈ F) (hy : y ∈ F) :
      dist (g.map (r x)) (g.map (r y)) = dist x y := by
    rw [g.isometry.dist_eq]
    change dist (E (r x)) (E (r y)) = _
    rw [hre x hx, hre y hy]
  refine ⟨Y, met, Q, g.map ∘ r, hmid, fun x ↦ ?_, fun x hx y hy ↦ ?_, ?_⟩
  · by_cases hx : x ∈ F
    · exact (hd o x ho hx).le
    · have hrx : r x = r o := by simp [r, hx, ho]
      simpa only [Function.comp_apply, hrx, dist_self] using (dist_nonneg : 0 ≤ dist o x)
  · exact hd x y (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy)
  · intro I _ T p hp
    have h := g.price T (r ∘ p)
    change Q.price T (g.map ∘ (r ∘ p)) = P.price T (E ∘ (r ∘ p)) at h
    have heq : E ∘ (r ∘ p) = p := funext fun i ↦ hre (p i) (Finset.mem_insert_of_mem (hp i))
    exact h.trans (congrArg (P.price T) heq)

/-- Every pointed spectral space admits a price-preserving isometric embedding
in a complete geodesic spectral space over the same field. -/
theorem SpectralPlacementPrices.exists_complete_geodesic_extension
    (P : SpectralPlacementPrices K X) (o : X) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (PriceEmbedding P Q) ∧ CompleteSpace Y ∧ IsGeodesic Y := by
  classical
  choose Z met H g hmid hb hd hp using finite_midpoint_model P o
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let base (S : Finset X) := g S o
  let sec (x : X) : SpectralUltralimit.Section Z base :=
    ⟨fun S ↦ g S x, dist o x, fun S ↦ hb S x⟩
  let Q := SpectralUltralimit.prices U H base
  let f : PriceEmbedding P Q := {
    map := SpectralUltralimit.point U ∘ sec
    isometry := by
      apply Isometry.of_dist_eq
      intro x y
      apply tendsto_nhds_unique (SpectralUltralimit.tendsto_dist U (sec x) (sec y))
      apply tendsto_const_nhds.congr'
      filter_upwards [Ultrafilter.of_le atTop (eventually_ge_atTop ({x, y} : Finset X))] with S hS
      exact (hd S x (hS (by simp)) y (hS (by simp))).symm
    price := by
      intro I _ T p
      apply tendsto_nhds_unique (SpectralUltralimit.tendsto_price U H T (sec ∘ p))
      apply tendsto_const_nhds.congr'
      filter_upwards [Ultrafilter.of_le atTop (eventually_ge_atTop (Finset.univ.image p))] with S hS
      exact (hp S T p (fun i ↦ hS (Finset.mem_image_of_mem p (Finset.mem_univ i)))).symm }
  obtain ⟨Y, metY, QY, ⟨j⟩, hY, hg⟩ := exists_complete_geodesic_price_extension Q (f.map o)
    (SpectralUltralimit.exists_midpoints U base hmid)
  exact ⟨Y, metY, QY, ⟨f.trans j⟩, hY, hg⟩

/-- Every spectral space embeds in a complete geodesic spectral space. The
empty space already has both properties. -/
theorem SpectralPlacementPrices.exists_complete_geodesic_extension_unpointed
    (P : SpectralPlacementPrices K X) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (PriceEmbedding P Q) ∧ CompleteSpace Y ∧ IsGeodesic Y := by
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨X, inferInstance, P, ⟨PriceEmbedding.refl P⟩, inferInstance, fun a ↦ isEmptyElim a⟩
  | inr h => exact P.exists_complete_geodesic_extension h.some

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentContour
section
/-! # The oriented disk boundary of a trivalent tensor tree

A turn visits output, left input, and right input in that order. Crossing an
internal edge before turning visits the left subtree before the right one.
The root output and the leaf inputs are the unpaired darts of this walk.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarPatch.TrivalentTree

open Equiv HyperbolicObstruction.PictureSwitch
open scoped Classical

variable {F V D : Type*} {d : V → ℕ} {q : ℕ}

/-- Progress to the next slot in the positive rotation. -/
def positivePosition : Perm (Option Bool) where
  toFun | none => some false | some false => some true | some true => none
  invFun | none => some true | some false => none | some true => some false
  left_inv := by rintro (_ | (_ | _)) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

/-- Vertex rotation on the actual internal ports and stubs. -/
def positiveTurn (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) : Perm t.TreeEnd :=
  (t.treeEndEquiv h).trans (((Equiv.refl t.Role).prodCongr positivePosition).trans (t.treeEndEquiv h).symm)

/-- Crossing a retained wire interchanges its two darts and fixes the stubs. -/
def internalPairing (t : TrivalentTree F d q) : Perm t.TreeEnd where
  toFun | .inl (w,b) => .inl (w,!b) | .inr s => .inr s
  invFun | .inl (w,b) => .inl (w,!b) | .inr s => .inr s
  left_inv := by rintro (⟨w, _ | _⟩ | s) <;> rfl
  right_inv := by rintro (⟨w, _ | _⟩ | s) <;> rfl

/-- At a stub the walk turns, while at an internal port it first crosses the wire. -/
def diskTurn (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) : Perm t.TreeEnd :=
  t.positiveTurn h * t.internalPairing

abbrev Slots (D : Type*) := List Bool → Option Bool → D

def descend (f : Slots D) (b : Bool) : Slots D := fun p => f (b :: p)

/-- Visit both input slots, traversing each child before returning through the output. -/
def body : {q : ℕ} → TrivalentTree F d q → Slots D → List D
  | _, .port _, _ => []
  | _, .branch _ l r, f =>
    f [] (some false) :: (body l (descend f false) ++
      f [] (some true) :: (body r (descend f true) ++ [f [] none]))

def atEnd (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) : Slots t.TreeEnd :=
  fun p pos => if hp : p ∈ t.branchAddresses then (t.treeEndEquiv h).symm (⟨p,hp⟩,pos) else .inr none

private theorem atEnd_valid (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (a : Option Bool) :
    t.atEnd h p.val a = (t.treeEndEquiv h).symm (p,a) := by simp [atEnd,p.property]

private theorem pair_pos (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∈ t.branchAddresses) :
    t.internalPairing (t.atEnd h p.val (some b)) = t.atEnd h (p.val ++ [b]) none := by
  simp only [atEnd, p.property, hc, ↓reduceDIte, treeEndEquiv]
  simp [openOutputEnd,openChildEnd,hc,internalPairing]

private theorem pair_leaf (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∉ t.branchAddresses) :
    t.internalPairing (t.atEnd h p.val (some b)) = t.atEnd h p.val (some b) := by
  simp only [atEnd, p.property, ↓reduceDIte, treeEndEquiv]
  simp [openChildEnd,hc,internalPairing]

private theorem turn_pos (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : List Bool) (hp : p ∈ t.branchAddresses) (a : Option Bool) :
    t.positiveTurn h (t.atEnd h p a) = t.atEnd h p (positivePosition a) := by
  simp [atEnd,hp,positiveTurn]

private theorem pair_root (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    t.internalPairing (t.atEnd h [] none) = t.atEnd h [] none := by
  simp [atEnd,h,treeEndEquiv,openOutputEnd,internalPairing]

private theorem body_length (t : TrivalentTree F d q) (f : Slots D) :
    (body t f).length = 3*t.vertices := by
  induction t generalizing f with
  | port => rfl
  | branch B l r il ir =>
    simp only [body, List.length_cons, List.length_append,List.length_nil,il,ir,vertices]
    omega

private theorem mem_body (t : TrivalentTree F d q) (f : Slots D)
    (p : List Bool) (hp : p ∈ t.branchAddresses) (a : Option Bool) : f p a ∈ body t f := by
  induction t generalizing f p with
  | port => simp [branchAddresses] at hp
  | branch B l r il ir =>
    cases p with
    | nil => rcases a with _ | (_ | _) <;> simp [body]
    | cons b p =>
      cases b
      · have h := il (descend f false) p ((left_mem_branchAddresses ..).mp hp)
        simp only [descend] at h
        simp [body,h]
      · have h := ir (descend f true) p ((right_mem_branchAddresses ..).mp hp)
        simp only [descend] at h
        simp [body,h]

/-- The port list begins at the distinguished output. -/
def diskWalk : {q : ℕ} → (t : TrivalentTree F d q) → [] ∈ t.branchAddresses → List t.TreeEnd
  | _, .port _, h => False.elim (by simp [branchAddresses] at h)
  | _, .branch B l r, h =>
    let f := (branch B l r).atEnd h
    f [] none :: f [] (some false) :: (body l (descend f false) ++
      f [] (some true) :: body r (descend f true))

private theorem body_perm_walk (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    (body t (t.atEnd h)).Perm (diskWalk t h) := by
  cases t with
  | port => simp [branchAddresses] at h
  | branch B l r =>
    unfold body diskWalk
    simp only [← List.cons_append,← List.append_assoc]
    exact List.perm_append_singleton ..

theorem diskWalk_all (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) (e : t.TreeEnd) :
    e ∈ diskWalk t h := by
  let p := t.treeEndEquiv h e
  have he := mem_body t (t.atEnd h) p.1.val p.1.property p.2
  rw [atEnd_valid] at he
  exact (body_perm_walk t h).mem_iff.mp (by simpa [p] using he)

theorem diskWalk_nodup (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    (diskWalk t h).Nodup := by
  have hl := (body_perm_walk t h).length_eq
  rw [body_length] at hl
  have hc := Fintype.card_congr (t.treeEndEquiv h)
  rw [Fintype.card_prod,card_role,Fintype.card_option,Fintype.card_bool] at hc
  classical
  refine Multiset.coe_nodup.mp ((Multiset.toFinset_card_eq_card_iff_nodup
    (m := ((diskWalk t h : List t.TreeEnd) : Multiset t.TreeEnd))).mp ?_)
  change (diskWalk t h).toFinset.card = (diskWalk t h).length
  have he : (diskWalk t h).toFinset = Finset.univ := by ext; simp [diskWalk_all]
  rw [he,Finset.card_univ,hc,← hl]; omega

/-- `Run f a xs b` visits the entries of `xs` in order, starting at `a`, and ends
one step beyond the final entry at `b`. -/
private inductive Run (f : D → D) : D → List D → D → Prop
  | nil (a : D) : Run f a [] a
  | cons {a b : D} {xs : List D} : Run f (f a) xs b → Run f a (a :: xs) b

private theorem Run.append {f : D → D} {a b c : D} {xs ys : List D}
    (hx : Run f a xs b) (hy : Run f b ys c) : Run f a (xs ++ ys) c := by
  induction hx with
  | nil => exact hy
  | cons _ ih => exact .cons (ih hy)

private theorem Run.one {f : D → D} {a b : D} (h : f a = b) : Run f a [a] b :=
  h ▸ Run.cons (Run.nil _)

private theorem Run.get_next {f : D → D} {a b : D} {xs : List D} (r : Run f a xs b) :
    ∀ i (hi : i < xs.length), f xs[i] = (xs ++ [b])[i+1]'(by simp; omega) := by
  induction r with
  | nil => simp
  | @cons a b xs h ih =>
    intro i hi
    cases i with
    | zero =>
      cases h <;> rfl
    | succ i =>
      exact ih i (by simpa using hi)

private theorem Run.boundary [DecidableEq D] {f : Perm D} {a : D} {xs : List D}
    (r : Run f a xs a) (hn : xs.Nodup) : IsBoundary f xs := by
  refine ⟨hn, ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.formPerm_apply_getElem xs hn i hi]
  have h := r.get_next i hi
  by_cases hlt : i+1 < xs.length
  · simpa only [Nat.mod_eq_of_lt hlt,List.getElem_append_left hlt] using h
  · have he : i+1 = xs.length := by omega
    rw [List.getElem_concat_length he] at h
    have hhead : xs[0]'(by omega) = a := by
      cases r with
      | nil => simp at hi
      | cons => rfl
    simpa only [he,Nat.mod_self,hhead] using h

private theorem pair_return (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∈ t.branchAddresses) :
    t.internalPairing (t.atEnd h (p.val ++ [b]) none) = t.atEnd h p.val (some b) := by
  rw [← t.pair_pos h p b hc]
  generalize t.atEnd h p.val (some b) = e
  rcases e with ⟨w, _ | _⟩ | s <;> rfl

private def subslots (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) (p : List Bool) :
    Slots t.TreeEnd := fun a => t.atEnd h (p ++ a)

private theorem descend_subslots (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) (p) (b) :
    descend (t.subslots h p) b = t.subslots h (p ++ [b]) := by
  funext a
  simp [descend,subslots]

private theorem child_run (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) {i : ℕ}
    (u : TrivalentTree F d i) (p : t.Role) (b : Bool)
    (hs : ∀ a, (p.val ++ [b]) ++ a ∈ t.branchAddresses ↔ a ∈ u.branchAddresses) :
    Run (t.diskTurn h) (t.atEnd h p.val (some b))
      (t.atEnd h p.val (some b) :: body u (t.subslots h (p.val ++ [b])))
      (t.atEnd h p.val (positivePosition (some b))) := by
  induction u generalizing p b with
  | port v =>
    apply Run.one
    have hn : p.val ++ [b] ∉ t.branchAddresses := by simpa [branchAddresses] using hs []
    exact (congrArg (t.positiveTurn h) (t.pair_leaf h p b hn)).trans
      (t.turn_pos h p.val p.property (some b))
  | branch B l r il ir =>
    have hn : p.val ++ [b] ∈ t.branchAddresses := by simpa using (hs []).mpr (nil_mem_branchAddresses ..)
    let child : t.Role := ⟨p.val ++ [b],hn⟩
    have descend_left := il child false (fun a => by
      change ((p.val ++ [b]) ++ [false]) ++ a ∈ t.branchAddresses ↔ _
      rw [List.append_assoc]; exact (hs (false :: a)).trans (left_mem_branchAddresses ..))
    have descend_right := ir child true (fun a => by
      change ((p.val ++ [b]) ++ [true]) ++ a ∈ t.branchAddresses ↔ _
      rw [List.append_assoc]; exact (hs (true :: a)).trans (right_mem_branchAddresses ..))
    have enter : t.diskTurn h (t.atEnd h p.val (some b)) = t.atEnd h child.val (some false) :=
      (congrArg (t.positiveTurn h) (t.pair_pos h p b hn)).trans (t.turn_pos h _ hn none)
    have leave : t.diskTurn h (t.atEnd h child.val none) =
        t.atEnd h p.val (positivePosition (some b)) :=
      (congrArg (t.positiveTurn h) (t.pair_return h p b hn)).trans (t.turn_pos h _ p.property _)
    apply Run.cons
    rw [enter]
    simp only [body, descend_subslots]
    simpa [positivePosition,subslots, child, List.append_assoc] using
      (descend_left.append (descend_right.append (Run.one leave)))

private theorem diskWalk_run (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    Run (t.diskTurn h) (t.atEnd h [] none) (diskWalk t h) (t.atEnd h [] none) := by
  cases t with
  | port => simp [branchAddresses] at h
  | branch B l r =>
    let t := branch B l r
    let root : t.Role := ⟨[],h⟩
    have left := t.child_run h l root false (fun a => left_mem_branchAddresses ..)
    have right := t.child_run h r root true (fun a => right_mem_branchAddresses ..)
    apply Run.cons
    have he : t.diskTurn h (t.atEnd h [] none) = t.atEnd h [] (some false) :=
      (congrArg (t.positiveTurn h) (t.pair_root h)).trans (t.turn_pos h [] h none)
    rw [he]
    change Run (t.diskTurn h) (t.atEnd h [] (some false))
      (t.atEnd h [] (some false) :: (body l (t.subslots h [false]) ++
        t.atEnd h [] (some true) :: body r (t.subslots h [true]))) (t.atEnd h [] none)
    simpa [positivePosition,root] using left.append right

/-- The literal port walk is the positive boundary of the vertex disks and all
internal tree bands. Every port occurs exactly once, including external stubs. -/
theorem diskWalk_isBoundary (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    IsBoundary (t.diskTurn h) (diskWalk t h) :=
  (t.diskWalk_run h).boundary (t.diskWalk_nodup h)

/-- Read only the unpaired darts of the disk, retaining each named stub. -/
def readStub (t : TrivalentTree F d q) : t.TreeEnd → Option t.Stub
  | .inl _ => none
  | .inr s => some s

private def stubPath (t : TrivalentTree F d q) (e : t.TreeEnd) : Option (Option (List Bool)) :=
  (t.readStub e).map (Option.map Subtype.val)

private theorem read_child_leaf (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∉ t.branchAddresses) :
    t.stubPath (t.atEnd h p.val (some b)) = some (some (p.val ++ [b])) := by
  simp [stubPath,atEnd,p.property,treeEndEquiv,openChildEnd,hc,readStub]

private theorem skip_child (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∈ t.branchAddresses) :
    t.stubPath (t.atEnd h p.val (some b)) = none ∧
    t.stubPath (t.atEnd h (p.val ++ [b]) none) = none := by
  simp [stubPath,atEnd,p.property,treeEndEquiv,openChildEnd,openOutputEnd,hc,readStub]

private theorem child_stubs (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) {i : ℕ}
    (u : TrivalentTree F d i) (p : t.Role) (b : Bool)
    (hs : ∀ a, (p.val ++ [b]) ++ a ∈ t.branchAddresses ↔ a ∈ u.branchAddresses) :
    (t.atEnd h p.val (some b) :: body u (t.subslots h (p.val ++ [b]))).filterMap t.stubPath =
      u.leafPaths.map (fun a => some ((p.val ++ [b]) ++ a)) := by
  induction u generalizing p b with
  | port v =>
    have hn : p.val ++ [b] ∉ t.branchAddresses := by simpa [branchAddresses] using hs []
    simp [body,leafPaths,t.read_child_leaf h p b hn]
  | branch B l r il ir =>
    have hn : p.val ++ [b] ∈ t.branchAddresses := by simpa using (hs []).mpr (nil_mem_branchAddresses ..)
    let child : t.Role := ⟨p.val ++ [b],hn⟩
    have left := il child false (fun a => by
      change ((p.val ++ [b]) ++ [false]) ++ a ∈ t.branchAddresses ↔ _
      rw [List.append_assoc]; exact (hs (false :: a)).trans (left_mem_branchAddresses ..))
    have right := ir child true (fun a => by
      change ((p.val ++ [b]) ++ [true]) ++ a ∈ t.branchAddresses ↔ _
      rw [List.append_assoc]; exact (hs (true :: a)).trans (right_mem_branchAddresses ..))
    have he := t.skip_child h p b hn
    rw [List.filterMap_cons, he.1]
    simp only [body,descend_subslots]
    have join (a z o : t.TreeEnd) (ls rs : List t.TreeEnd) :
        a :: (ls ++ z :: (rs ++ [o])) = ((a :: ls) ++ (z :: rs)) ++ [o] := by simp
    rw [join,List.filterMap_append,List.filterMap_append]
    have sub_empty (pos : Option Bool) : t.subslots h (p.val ++ [b]) [] pos = t.atEnd h child.val pos := by simp [subslots,child]
    simp only [sub_empty]
    change (t.atEnd h child.val (some false) :: body l (t.subslots h (child.val ++ [false]))).filterMap t.stubPath ++
      (t.atEnd h child.val (some true) :: body r (t.subslots h (child.val ++ [true]))).filterMap t.stubPath ++
      [t.atEnd h (p.val ++ [b]) none].filterMap t.stubPath = _
    rw [left,right]
    simp [he.2,leafPaths,Function.comp_def,child]

/-- The stubs as encountered on the positive boundary, based at the output. -/
theorem diskWalk_stubs (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    (t.diskWalk h).filterMap t.readStub = none :: t.leafPaths.attach.map some := by
  apply List.map_injective_iff.mpr (Option.map_injective Subtype.val_injective)
  rw [List.map_filterMap]
  change (t.diskWalk h).filterMap t.stubPath = _
  cases t with
  | port => simp [branchAddresses] at h
  | branch B l r =>
    let t := branch B l r
    let root : t.Role := ⟨[],h⟩
    have left := t.child_stubs h l root false (fun a => left_mem_branchAddresses ..)
    have right := t.child_stubs h r root true (fun a => right_mem_branchAddresses ..)
    have he : t.stubPath (t.atEnd h [] none) = some none := by
      simp [stubPath,atEnd,treeEndEquiv,openOutputEnd,readStub]
    change (t.atEnd h [] none :: ((t.atEnd h root.val (some false) ::
      body l (t.subslots h (root.val ++ [false]))) ++ (t.atEnd h root.val (some true) ::
      body r (t.subslots h (root.val ++ [true]))))).filterMap t.stubPath = _
    rw [List.filterMap_cons,he,List.filterMap_append,left,right]
    simp [root,leafPaths,Function.comp_def]

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentNamedContour
section
/-! # Boundary names and numbered turns of a trivalent replacement

The names on the disk walk occur in the prescribed boundary order. Numbering
the slots as output, left, right identifies the disk's positive vertex rotation
with addition of one modulo three.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
namespace PlanarPatch.TrivalentTree

variable {K V S : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)
    (h : [] ∈ t.branchAddresses)

/-- Reading the external stubs on the disk, in order, recovers their original names. -/
theorem diskWalk_namedStubs (out : V) (nd : (out :: t.labels).Nodup)
    (all : ∀ v, v ∈ out :: t.labels) :
    ((t.diskWalk h).filterMap t.readStub).map (t.stubNames out nd all) = out :: t.labels := by
  rw [diskWalk_stubs, List.map_cons, stubNames_output, List.map_map, List.cons.injEq]
  refine ⟨rfl, ?_⟩
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < t.leafPaths.length := t.leafPaths_length ▸ hj
    let k : Fin t.leafPaths.length := ⟨i, hi'⟩
    have ht : t.leafPaths.attach[i]'(by simpa using hi') =
        (t.leafPaths_nodup.getEquiv t.leafPaths) k := by
      apply Subtype.ext
      simp [k]
    simp only [List.getElem_map, Function.comp_apply, ht, stubNames_input, leafName, leafSlot,
      Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl

include h in
/-- The parent wire belongs to its nonroot child, and the root supplies the one extra role. -/
theorem card_internalWire_add_one : Fintype.card t.InternalWire + 1 = Fintype.card t.Role := by
  let r : t.Role := ⟨[],h⟩
  have hc := Fintype.card_congr (t.rootedTreeData h).edge
  have hn : Nonempty t.Role := ⟨r⟩
  have hp := Fintype.card_pos_iff.mpr hn
  change Fintype.card {v : t.Role // v ≠ r} = Fintype.card t.InternalWire at hc
  rw [Fintype.card_subtype_compl] at hc
  simp only [Fintype.card_unique] at hc
  omega

/-- Interpret an incident port carrying its original boundary name as an actual tree dart. -/
def namedDartEquiv (e : S ≃ t.Stub) (v : t.Role) :
    t.internalGraph.Port v ⊕ {s : S // t.attach h (e s) = v} ≃
      {a : t.TreeEnd // t.endOwner h a = v} :=
  (Equiv.sumCongr (Equiv.refl _) (e.subtypeEquiv (fun _ => Iff.rfl))).trans (t.openDartEquiv h v)

theorem namedSlotEquiv_apply (e : S ≃ t.Stub) (v : t.Role)
    (p : t.internalGraph.Port v ⊕ {s : S // t.attach h (e s) = v}) :
    t.namedSlotEquiv h e v p = slotOfPosition (t.endPosition h (t.namedDartEquiv h e v p).val) := rfl

private theorem slotOfPosition_positive (a : Option Bool) :
    slotOfPosition (positivePosition a) = finRotate 3 (slotOfPosition a) := by
  rcases a with _ | (_ | _) <;> decide

/-- The physical turn from a named port is the port with the next number in cyclic order. -/
theorem positiveTurn_namedSlot (e : S ≃ t.Stub) (v : t.Role) (i : Fin 3) :
    t.positiveTurn h ((t.namedDartEquiv h e v) ((t.namedSlotEquiv h e v).symm i)).val =
      ((t.namedDartEquiv h e v) ((t.namedSlotEquiv h e v).symm (finRotate 3 i))).val := by
  let a (j : Fin 3) := (t.namedDartEquiv h e v) ((t.namedSlotEquiv h e v).symm j)
  have hpos (j : Fin 3) : slotOfPosition (t.endPosition h (a j).val) = j :=
    (t.namedSlotEquiv h e v).apply_symm_apply j
  apply (t.treeEndEquiv h).injective
  change t.treeEndEquiv h ((t.positiveTurn h) (a i).val) = t.treeEndEquiv h (a (finRotate 3 i)).val
  simp only [positiveTurn, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply]
  apply Prod.ext
  · exact (a i).property.trans (a _).property.symm
  · apply slotOfPosition.injective
    change slotOfPosition (positivePosition (t.endPosition h (a i).val)) =
      slotOfPosition (t.endPosition h (a (finRotate 3 i)).val)
    rw [slotOfPosition_positive, hpos, hpos]

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarSurgery.PlanarReturnEmbedding
section
/-! # The return permutation inside each glued occurrence -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarSurgery

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {D A S T : Type*} [Fintype D] [Fintype A] (p : Perm D) (q : Perm A)
  (j : S ↪ D) (k : T ↪ A) (hp : Covers p j) (hq : Covers q k)
  (ι : D → A) (ιs : S → T)
  (hturn : ∀ x, ι (p x) = q (ι x)) (hmark : ∀ s, ι (j s) = k (ιs s))
  (hreflect : ∀ x, ι x ∈ Set.range k → x ∈ Set.range j)

include hturn hmark hreflect in
theorem firstStub_map (x : D) : firstStub q k hq (ι x) = ιs (firstStub p j hp x) := by
  induction x using (measure (arrivalTime p j hp)).wf.induction with
  | h x ih =>
    by_cases hx : x ∈ Set.range j
    · obtain ⟨s,rfl⟩ := hx
      rw [hmark, firstStub_mark, firstStub_mark]
    · have h₁ : ι x ∉ Set.range k := fun h => hx (hreflect x h)
      have h₂ : arrivalTime p j hp (p x) < arrivalTime p j hp x := by
        rw [arrivalTime_advance p j hp hx]
        exact Nat.lt_succ_self _
      rw [← firstStub_advance q k hq h₁, ← hturn, ← firstStub_advance p j hp hx]
      exact ih _ h₂

include hturn hmark hreflect in
theorem onStubs_map [Fintype S] [Fintype T] (s : S) :
    onStubs q k hq (ιs s) = ιs (onStubs p j hp s) := by
  rw [onStubs_apply, ← hmark, ← hturn]
  exact firstStub_map p q j k hp hq ι ιs hturn hmark hreflect _

/-- Surjectivity on genuine stubs and equality of the local rotation words
identify two maps' returns on the common boundary. -/
theorem onStubs_eq_of_local [Fintype S] {B : Type*} [Fintype B]
    (j' : S ↪ B) (q' : Perm B) (hq' : Covers q' j') {I : Type*} {U : I → Type*}
    [∀ i, DecidableEq (U i)] (index : (i : I) → U i → S)
    (cover : ∀ s, ∃ i u, index i u = s) (word : ∀ i, List (U i))
    (old : ∀ i u, onStubs p j hp (index i u) = index i ((word i).formPerm u))
    (new_ : ∀ i u, onStubs q' j' hq' (index i u) = index i ((word i).formPerm u)) :
    onStubs p j hp = onStubs q' j' hq' := by
  ext s
  obtain ⟨i,u,rfl⟩ := cover s
  exact (old i u).trans (new_ i u).symm

end PlanarSurgery

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0167
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarSurgery.PlanarPatchContour
section
/-! # Spanning-tree boundary orders in the patch replacement

Run Kruskal on the actual internal edges in dart order. Its retained bands and
the vertex disks have one boundary walk per connected patch. Filtering that
walk to the external darts gives the stub list, with every stub appearing once.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarSurgery

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {D P : Type*} [LinearOrder D] [Fintype D] [DecidableEq P] (M : PictureMap D)
  (patch : M.GraphVertex → P)

/-- Ordered internal pairs. Both directions may be offered to Kruskal. -/
def internalPairs : List (D × D) :=
  ((Finset.univ.filter fun d => patch (M.vertexClass d) = patch (M.vertexClass (M.edge d))).sort
    (· ≤ ·)).map fun d => (d, M.edge d)

@[simp] theorem mem_internalPairs {x y : D} : (x, y) ∈ internalPairs M patch ↔
    M.edge x = y ∧ patch (M.vertexClass x) = patch (M.vertexClass y) := by
  simp [internalPairs]
  grind

private theorem joins_pair_mem {A : Type*} (s : Setoid A) (l : List (A × A)) {x y : A}
    (h : (x, y) ∈ l) : joins s l x y := by
  induction l generalizing s with
  | nil => simp at h
  | cons ab l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_joins (glue s x y) l (glue_pair s x y)
    · exact ih _ h

private theorem patch_joins (hc : ∀ i, (M.underlyingGraph.induce {v | patch v = i}).Preconnected) :
    joins (SameCycle.setoid M.vertex) (internalPairs M patch) =
      Setoid.ker (fun d => patch (M.vertexClass d)) := by
  let s := joins (SameCycle.setoid M.vertex) (internalPairs M patch)
  apply le_antisymm
  · apply joins_le
    · intro x y h
      exact congrArg patch ((M.vertexClass_eq_iff x y).mpr h)
    · intro ⟨x, y⟩ h
      exact (mem_internalPairs M patch).mp h |>.2
  · intro x y he
    let f : M.GraphVertex → Quotient s := Quotient.map id (fun _ _ h => le_joins _ _ h)
    let i := patch (M.vertexClass x)
    have move {v w : {v : M.GraphVertex // patch v = i}}
        (h : (M.underlyingGraph.induce {v | patch v = i}).Adj v w) : f v = f w := by
      change M.underlyingGraph.Adj v.val w.val at h
      obtain ⟨_, z, hz, hz'⟩ := h
      rw [← hz, ← hz']
      apply Quotient.sound
      apply joins_pair_mem
      exact (mem_internalPairs M patch).mpr ⟨rfl, by simp only [id_eq, hz, hz', v.property, w.property]⟩
    obtain ⟨walk⟩ := hc i ⟨M.vertexClass x, rfl⟩ ⟨M.vertexClass y, he.symm⟩
    have eq_end {v w : {v : M.GraphVertex // patch v = i}}
        (p : (M.underlyingGraph.induce {v | patch v = i}).Walk v w) : f v = f w := by
      induction p with
      | nil => rfl
      | cons h p ih => exact (move h).trans ih
    exact Quotient.exact (eq_end walk)

/-- Turning around the tree neighborhood means crossing a retained edge when
one is present, then turning at the incident vertex. -/
def contour : Perm D := M.vertex * swaps (forestEdges (SameCycle.setoid M.vertex) (internalPairs M patch))

/-- A connected patch has exactly one boundary cycle after retaining its
spanning tree, even if it surrounds another patch in the full map. -/
theorem contour_sameCycle (hc : ∀ i, (M.underlyingGraph.induce {v | patch v = i}).Preconnected)
    (x y : D) : (contour M patch).SameCycle x y ↔ patch (M.vertexClass x) = patch (M.vertexClass y) := by
  let s := SameCycle.setoid M.vertex
  let l := internalPairs M patch
  have hle : SameCycle.setoid (contour M patch) ≤ joins s l := by
    rw [← forestEdges_joins s l]
    exact sameCycle_joins le_rfl _
  have heq : SameCycle.setoid (contour M patch) = joins s l := by
    apply setoid_eq_of_card_eq hle
    have hCycle := forestEdges_cycles M.vertex s le_rfl l
    have hCard := forestEdges_card s l
    change cycles (contour M patch) = cycles M.vertex - _ at hCycle
    rw [cycles_eq_card_classes, cycles_eq_card_classes] at hCycle
    change (Nat.card (Quotient (joins s l)) : ℤ) + (forestEdges s l).length =
      Nat.card (Quotient (SameCycle.setoid M.vertex)) at hCard
    change (Nat.card (Quotient (SameCycle.setoid (contour M patch))) : ℤ) =
      Nat.card (Quotient (SameCycle.setoid M.vertex)) - (forestEdges s l).length at hCycle
    omega
  change SameCycle.setoid (contour M patch) x y ↔ _
  rw [heq, patch_joins M patch hc]
  rfl

/-- Enumerate the boundary in its positive orientation, based at the chosen
port. Fixed ports give a singleton boundary. -/
def boundaryWalk (x : D) : List D :=
  let f := contour M patch
  if f x = x then [x] else f.toList x

theorem boundaryWalk_spec (x : D) :
    IsBoundary (contour M patch) (boundaryWalk M patch x) ∧ x ∈ boundaryWalk M patch x := by
  let f := contour M patch
  change IsBoundary f (if f x = x then [x] else f.toList x) ∧ _
  by_cases h : f x = x
  · simp only [h, ite_true, boundaryWalk, ← show f = contour M patch from rfl,
      List.mem_singleton, and_true]
    refine ⟨by simp, ?_⟩
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    simpa only [List.formPerm_singleton, one_apply] using h
  · have hx := mem_support.mpr h
    have hlist : x ∈ f.toList x := mem_toList_iff.mpr ⟨SameCycle.rfl, hx⟩
    rw [ite_eq_right h]
    refine ⟨⟨f.nodup_toList x, ?_⟩, ?_⟩
    · intro y hy
      rw [formPerm_toList, cycleOf_apply, ite_eq_left (mem_toList_iff.mp hy).1]
    · simpa only [boundaryWalk, ← show f = contour M patch from rfl, ite_eq_right h] using hlist

/-- Drop all internal ports after traversing the chosen tree. -/
def stubOrder (x : D) : List D := (boundaryWalk M patch x).filter
  (fun y => decide (patch (M.vertexClass y) ≠ patch (M.vertexClass (M.edge y))))

theorem stubOrder_nodup (x : D) : (stubOrder M patch x).Nodup :=
  (boundaryWalk_spec M patch x).1.nodup.filter _

theorem mem_stubOrder (hc : ∀ i, (M.underlyingGraph.induce {v | patch v = i}).Preconnected)
    (x y : D) : y ∈ stubOrder M patch x ↔ patch (M.vertexClass x) = patch (M.vertexClass y) ∧
      patch (M.vertexClass y) ≠ patch (M.vertexClass (M.edge y)) := by
  obtain ⟨h, hx⟩ := boundaryWalk_spec M patch x
  simp only [stubOrder, List.mem_filter, decide_eq_true_eq]
  refine and_congr_left fun _ => ?_
  exact (Iff.intro (h.sameCycle hx) (h.mem_of_sameCycle hx)).trans (contour_sameCycle M patch hc x y)

end PlanarSurgery

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarSurgery.PlanarForestEuler
section
/-! # Euler's equation after retaining patch forests

A forest band joins two vertex cycles. Each such band decreases the number of
vertices by one and accounts for two darts. In the disk contour model the
only other retained bands are the exterior wires. Counting with these literal
subpairings works even when redundant edges of the old patch were loops.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarSurgery
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {D : Type*} [DecidableEq D] [Fintype D]

private theorem swap_count_lower (p : Perm D) (l : List (D × D)) :
    cycles p - l.length ≤ cycles (p * swaps l) := by
  induction l generalizing p with
  | nil => simp [swaps]
  | cons ab l ih =>
    have h := ih (p * swap ab.1 ab.2)
    have hstep : cycles p - 1 ≤ cycles (p * swap ab.1 ab.2) := by
      by_cases he : ab.1 = ab.2
      · rw [he,show swap ab.2 ab.2 = 1 from swap_self _, mul_one]
        omega
      by_cases hs : p.SameCycle ab.1 ab.2
      · rw [cycles_split_right p he hs]
        omega
      · have := cycles_merge_right p hs
        omega
    change cycles p - _ ≤ cycles (p * (swap ab.1 ab.2 * swaps l))
    rw [← mul_assoc]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private theorem swaps_support_le (l : List (D × D)) :
    (swaps l).support.card ≤ 2 * l.length := by
  induction l with
  | nil => simp [swaps]
  | cons ab l ih =>
    have hb : (swap ab.1 ab.2).support.card ≤ 2 := by
      by_cases he : ab.1 = ab.2
      · simp [he]
      · rw [card_support_swap he]
    have h := (Finset.card_le_card (support_mul_le (swap ab.1 ab.2) (swaps l))).trans
      (Finset.card_union_le _ _)
    change (swap ab.1 ab.2 * swaps l).support.card ≤ _
    simp only [List.length_cons]
    omega

omit [Fintype D] in
/-- Any product of actual paired-wire swaps fixes a dart or sends it to its partner. -/
theorem swaps_paired_sub (q : Perm D) (sq : q*q = 1) (l : List (D × D))
    (paired : ∀ ab ∈ l, q ab.1 = ab.2) (x : D) : swaps l x = x ∨ swaps l x = q x := by
  have inv (a : D) : q (q a) = a := congrArg (fun f : Perm D => f a) sq
  have one {a b : D} (hab : q a = b) (z : D) : swap a b z = z ∨ swap a b z = q z := by
    by_cases ha : z = a
    · subst z; exact Or.inr ((swap_apply_left a b).trans hab.symm)
    by_cases hb : z = b
    · subst z; exact Or.inr ((swap_apply_right a b).trans (hab ▸ inv a).symm)
    exact Or.inl (swap_apply_of_ne_of_ne ha hb)
  induction l with
  | nil => exact Or.inl rfl
  | cons ab l ih =>
    have h := one (paired ab List.mem_cons_self) (swaps l x)
    change swap ab.1 ab.2 (swaps l x) = x ∨ swap ab.1 ab.2 (swaps l x) = q x
    rcases ih (fun cd hm => paired cd (List.mem_cons_of_mem _ hm)) with he | he
    · simpa only [he] using h
    · rw [he] at h ⊢
      exact (h.imp_right fun hh => hh.trans (inv x)).symm

omit [Fintype D] in
/-- The paired ports may include fixed stubs. Every partial product of the
actual wire swaps remains an involution on the same named ports. -/
theorem swaps_paired_sq (q : Perm D) (sq : q*q = 1) (l : List (D × D))
    (paired : ∀ ab ∈ l, q ab.1 = ab.2) : swaps l * swaps l = 1 := by
  ext x
  have inv : q (q x) = x := congrArg (fun f : Perm D => f x) sq
  rcases swaps_paired_sub q sq l paired x with he | he
  · simp [mul_apply,he]
  · change swaps l (swaps l x) = x
    rw [he]
    rcases swaps_paired_sub q sq l paired (q x) with hh | hh
    · exact hh.trans ((swaps l).injective (he.trans hh.symm)).symm
    · exact hh.trans inv

/-- Each retained edge joins distinct vertex cycles. If its swaps are
disjoint actual edge pairs, the cycle drop counts exactly half the support. -/
theorem forest_support_card_of_sq (v : Perm D) (l : List (D × D))
    (sq : let f := swaps (forestEdges (SameCycle.setoid v) l); f*f = 1) :
    (swaps (forestEdges (SameCycle.setoid v) l)).support.card =
      2 * (forestEdges (SameCycle.setoid v) l).length := by
  let t := forestEdges (SameCycle.setoid v) l
  let f := swaps t
  obtain ⟨pairs, hp, hn, _⟩ := involution_pairs f sq
  change swaps pairs = f at hp
  have lower := swap_count_lower v pairs
  rw [hp] at lower
  have upper := forestEdges_cycles v (SameCycle.setoid v) le_rfl l
  change cycles (v * f) = cycles v - t.length at upper
  have small := swaps_support_le t
  change f.support.card ≤ 2 * t.length at small
  change f.support.card = 2 * t.length
  omega

/-- For a list of paired darts retained by Kruskal, the support of the
resulting involution has exactly two darts for each retained edge. -/
theorem forest_support_card (M : PictureMap D) (l : List (D × D))
    (paired : ∀ ab ∈ l, M.edge ab.1 = ab.2) :
    (swaps (forestEdges (SameCycle.setoid M.vertex) l)).support.card =
      2 * (forestEdges (SameCycle.setoid M.vertex) l).length :=
  forest_support_card_of_sq M.vertex l (swaps_paired_sq M.edge M.edge_sq _
    (fun ab h => paired ab ((forestEdges_sublist _ _).subset h)))

omit [DecidableEq D] in
private theorem setoid_disjoint_mul {f e : Perm D} (dis : f.Disjoint e) :
    SameCycle.setoid (f*e) = SameCycle.setoid f ⊔ SameCycle.setoid e := by
  apply le_antisymm (sameCycle_mul_le le_sup_left le_sup_right)
  have left {s t : Perm D} (hst : s.Disjoint t) : SameCycle.setoid s ≤ SameCycle.setoid (s*t) := by
    apply sameCycle_le_of_apply
    intro x
    rcases hst x with h | h
    · rw [h]
    · have h' : (s*t) x = s x := by simp only [mul_apply,h]
      rw [← h']
      exact SameCycle.rfl.apply_right
  exact sup_le (left dis) (dis.commute.eq ▸ left dis.symm)

variable (M : PictureMap D)

/-- Algebraic form of forest contraction for disjoint forest and exterior
subpairings. The contracted vertex cycles are the components of the forest. -/
theorem subpairing_forest_euler (f e : Perm D)
    (hf : ∀ x, f x = x ∨ f x = M.edge x) (he : ∀ x, e x = x ∨ e x = M.edge x)
    (dis : f.Disjoint e)
    (hcy : cycles (M.vertex*f) = cycles M.vertex - (f.support.card : ℤ)/2)
    (hspan : SameCycle.setoid (M.vertex*f) = SameCycle.setoid M.vertex ⊔ SameCycle.setoid f)
    (hs : M.GenusZero) :
    cycles (M.vertex*f) + cycles ((M.vertex*f)*e) - (e.support.card : ℤ)/2 =
      2 * (Nat.card (Quotient (SameCycle.setoid (M.vertex*f) ⊔ SameCycle.setoid e)) : ℤ) := by
  have h := M.subpairing_euler (f*e) (M.subpairing_mul f e hf he) hs
  obtain ⟨l,_,hl,_⟩ := involution_pairs f (M.subpairing_sq f hf)
  rw [setoid_disjoint_mul dis,← sup_assoc,← hspan,dis.card_support_mul,Nat.cast_add,
    ← mul_assoc] at h
  omega

/-- An exhaustive disjoint subpairing crosses every original edge. -/
theorem full_pairing_of_support_card (f e : Perm D)
    (hf : ∀ x, f x = x ∨ f x = M.edge x) (he : ∀ x, e x = x ∨ e x = M.edge x)
    (dis : f.Disjoint e) (hc : Fintype.card D ≤ f.support.card + e.support.card) :
    f*e = M.edge := by
  have hcard : (f*e).support.card = Fintype.card D :=
    le_antisymm (Finset.card_le_univ _) (dis.card_support_mul ▸ hc)
  have hu := Finset.eq_univ_of_card _ hcard
  ext x
  exact (M.subpairing_mul f e hf he x).resolve_left
    (mem_support.mp (hu ▸ Finset.mem_univ x))

/-- If every internal edge is a forest edge, the contour Euler equation
also implies sphericity of the original ribbon map. -/
theorem forest_euler_iff_of_full (f e : Perm D)
    (hf : ∀ x, f x = x ∨ f x = M.edge x) (dis : f.Disjoint e) (full : f*e = M.edge)
    (hcy : cycles (M.vertex*f) = cycles M.vertex - (f.support.card : ℤ)/2) :
    (cycles (M.vertex*f) + cycles ((M.vertex*f)*e) - (e.support.card : ℤ)/2 =
      2 * (Nat.card (Quotient M.components) : ℤ)) ↔ M.GenusZero := by
  have hD : M.edge.support = Finset.univ := by ext x; simp [mem_support,M.edge_ne]
  have hadd := dis.card_support_mul
  rw [full, hD, Finset.card_univ] at hadd
  obtain ⟨l,_,hl,_⟩ := involution_pairs f (M.subpairing_sq f hf)
  have hface : (M.vertex*f)*e = M.face := by
    rw [mul_assoc,full,PictureMap.vertex,mul_assoc,M.edge_sq,mul_one]
  rw [hface,hcy,PictureMap.GenusZero,PictureMap.euler]
  omega

variable {P : Type*} [DecidableEq P] (k : D → P)

/-- Inputs in occurrence coordinates: the contour has one cycle per
occurrence, forest darts stay in their occurrence, and the exterior
pairing crosses exactly at the old cut wires. -/
theorem forest_euler_of_fibers (f e : Perm D)
    (hf : ∀ x, f x = x ∨ f x = M.edge x)
    (hv : ∀ x, k (M.vertex x) = k x) (hk : ∀ x, k (f x) = k x)
    (he : ∀ x, e x = if k x = k (M.edge x) then x else M.edge x)
    (orbit : ∀ x y, (M.vertex*f).SameCycle x y ↔ k x = k y)
    (hcy : cycles (M.vertex*f) = cycles M.vertex - (f.support.card : ℤ)/2)
    (hs : M.GenusZero) :
    cycles (M.vertex*f) + cycles ((M.vertex*f)*e) - (e.support.card : ℤ)/2 =
      2 * (Nat.card (Quotient M.components) : ℤ) := by
  have esub (x : D) : e x = x ∨ e x = M.edge x := by rw [he]; split <;> simp
  have dis : f.Disjoint e := by
    intro x
    rcases hf x with h | h
    · exact Or.inl h
    · have heq := hk x
      rw [h] at heq
      exact Or.inr (by simp [he,heq.symm])
  have span : SameCycle.setoid (M.vertex*f) = SameCycle.setoid M.vertex ⊔ SameCycle.setoid f := by
    apply le_antisymm (sameCycle_mul_le le_sup_left le_sup_right)
    exact sup_le (sameCycle_le_of_apply fun x => (orbit _ _).mpr (hv x).symm)
      (sameCycle_le_of_apply fun x => (orbit _ _).mpr (hk x).symm)
  have sub {q : Perm D} (h : ∀ x, q x = x ∨ q x = M.edge x) : SameCycle.setoid q ≤ M.components := by
    apply sameCycle_le_of_apply
    intro x
    rcases h x with h | h <;> rw [h]
    exact M.edge_le_components SameCycle.rfl.apply_right
  have hcomp : SameCycle.setoid (M.vertex*f) ⊔ SameCycle.setoid e = M.components := by
    apply le_antisymm
    · rw [span]
      exact sup_le (sup_le M.vertex_le_components (sub hf)) (sub esub)
    · apply sup_le
      · rw [span]
        exact le_sup_of_le_left le_sup_left
      · apply sameCycle_le_of_apply
        intro x
        by_cases h : k x = k (M.edge x)
        · exact (show SameCycle.setoid (M.vertex*f) ≤ _ from le_sup_left) ((orbit x _).mpr h)
        · have hx : e x = M.edge x := by simp [he,h]
          exact (show SameCycle.setoid e ≤ _ from le_sup_right)
            (hx ▸ SameCycle.rfl.apply_right (f := e) (x := x))
  rw [← hcomp]
  exact subpairing_forest_euler M f e hf esub dis hcy span hs

omit [DecidableEq P] in
/-- One boundary cycle for each occurrence actually represented by a dart. -/
theorem cycles_eq_occurrences (t : Perm D) (orbit : ∀ x y, t.SameCycle x y ↔ k x = k y) :
    cycles t = Nat.card (Set.range k) := by
  have h : SameCycle.setoid t = Setoid.ker k := Setoid.ext (fun _ _ => orbit _ _)
  rw [cycles_eq_card_classes]
  change (Nat.card (Quotient (SameCycle.setoid t)) : ℤ) = _
  rw [h,Nat.card_congr (Setoid.quotientKerEquivRange k)]

end PlanarSurgery
end

noncomputable section
namespace PlanarSurgery
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch
variable {D P : Type*} [LinearOrder D] [Fintype D] [DecidableEq P] (M : PictureMap D) (patch : M.GraphVertex → P)

/-- The old spanning-forest bands determining the contour. -/
def forestPairing : Perm D :=
  swaps (forestEdges (SameCycle.setoid M.vertex) (internalPairs M patch))

/-- Pair precisely those old darts whose endpoints are in distinct patches. -/
def exteriorPairing : Perm D :=
  Function.Involutive.toPerm
    (fun x => if patch (M.vertexClass x) = patch (M.vertexClass (M.edge x)) then x else M.edge x)
    (by
      intro x
      by_cases h : patch (M.vertexClass x) = patch (M.vertexClass (M.edge x))
      · simp [h]
      · simp [h, Ne.symm h, M.edge_edge])

omit [LinearOrder D] [Fintype D] in
theorem exteriorPairing_apply (x : D) :
    exteriorPairing M patch x =
      if patch (M.vertexClass x) = patch (M.vertexClass (M.edge x)) then x else M.edge x := rfl

omit [LinearOrder D] [Fintype D] in
theorem exteriorPairing_sub (x : D) :
    exteriorPairing M patch x = x ∨ exteriorPairing M patch x = M.edge x := by
  rw [exteriorPairing_apply]
  split <;> simp

theorem forestPairing_sub (x : D) :
    forestPairing M patch x = x ∨ forestPairing M patch x = M.edge x :=
  M.swaps_subpairing _ (fun _ h => ((mem_internalPairs M patch).mp
    ((forestEdges_sublist _ _).subset h)).1) x

theorem forestPairing_preserves (x : D) :
    patch (M.vertexClass (forestPairing M patch x)) = patch (M.vertexClass x) := by
  let k := fun x : D => patch (M.vertexClass x)
  have step {a b : D} (h : k a = k b) (x : D) : k (swap a b x) = k x := by
    by_cases hx : x = a
    · simpa [hx] using h.symm
    by_cases hx' : x = b
    · simpa [hx'] using h
    rw [swap_apply_of_ne_of_ne hx hx']
  have all (l : List (D × D)) (h : ∀ ab ∈ l, k ab.1 = k ab.2) : ∀ x, k (swaps l x) = k x := by
    induction l with
    | nil => intro x; rfl
    | cons ab l ih =>
      intro x
      exact (step (h ab (by simp)) _).trans (ih (fun cd hm => h cd (List.mem_cons_of_mem _ hm)) x)
  exact all _ (fun _ h => ((mem_internalPairs M patch).mp ((forestEdges_sublist _ _).subset h)).2) x

theorem forest_disjoint_exterior : (forestPairing M patch).Disjoint (exteriorPairing M patch) := by
  intro x
  rcases forestPairing_sub M patch x with h | h
  · exact Or.inl h
  · have hm := forestPairing_preserves M patch x
    rw [h] at hm
    exact Or.inr (by simp [exteriorPairing_apply,hm.symm])

theorem contour_cycle_cost : cycles (contour M patch) =
    cycles M.vertex - ((forestPairing M patch).support.card : ℤ)/2 := by
  have h := forestEdges_cycles M.vertex (SameCycle.setoid M.vertex) le_rfl (internalPairs M patch)
  have hp := forest_support_card M (internalPairs M patch) (fun ab ha => ((mem_internalPairs M patch).mp ha).1)
  change (forestPairing M patch).support.card = _ at hp
  change cycles (contour M patch) = _ at h
  omega

variable (hc : ∀ i, (M.underlyingGraph.induce {v | patch v = i}).Preconnected)

include hc in
theorem contour_setoid : SameCycle.setoid (contour M patch) =
    SameCycle.setoid M.vertex ⊔ SameCycle.setoid (forestPairing M patch) := by
  apply le_antisymm (sameCycle_mul_le le_sup_left le_sup_right)
  apply sup_le
  · intro x y h
    exact (contour_sameCycle M patch hc x y).mpr (congrArg patch ((M.vertexClass_eq_iff x y).mpr h))
  · apply sameCycle_le_of_apply
    intro x
    exact (contour_sameCycle M patch hc x _).mpr (forestPairing_preserves M patch x).symm

include hc in
theorem contour_components : SameCycle.setoid (contour M patch) ⊔ SameCycle.setoid (exteriorPairing M patch)
    = M.components := by
  apply le_antisymm
  · rw [contour_setoid M patch hc]
    have sub {p : Perm D} (h : ∀ x, p x = x ∨ p x = M.edge x) : SameCycle.setoid p ≤ M.components := by
      apply sameCycle_le_of_apply
      intro x
      rcases h x with h | h <;> rw [h]
      exact M.edge_le_components (SameCycle.rfl.apply_right)
    exact sup_le (sup_le M.vertex_le_components (sub (forestPairing_sub M patch))) (sub (exteriorPairing_sub M patch))
  · apply sup_le
    · rw [contour_setoid M patch hc]
      exact le_sup_of_le_left le_sup_left
    · apply sameCycle_le_of_apply
      intro x
      by_cases h : patch (M.vertexClass x) = patch (M.vertexClass (M.edge x))
      · exact (show SameCycle.setoid (contour M patch) ≤ _ from le_sup_left)
          ((contour_sameCycle M patch hc x _).mpr h)
      · have he : exteriorPairing M patch x = M.edge x := by simp [exteriorPairing_apply,h]
        exact (show SameCycle.setoid (exteriorPairing M patch) ≤ _ from le_sup_right)
          (he ▸ SameCycle.rfl.apply_right (f := exteriorPairing M patch) (x := x))

include hc in
/-- Euler's equation for the actual contour and exterior pairing of a
spherical map. All original internal edges outside the forest have vanished. -/
theorem contour_exterior_euler (hs : M.GenusZero) :
    cycles (contour M patch) + cycles (contour M patch * exteriorPairing M patch) -
      ((exteriorPairing M patch).support.card : ℤ)/2 = 2 * (Nat.card (Quotient M.components) : ℤ) := by
  rw [← contour_components M patch hc]
  exact subpairing_forest_euler M _ _ (forestPairing_sub M patch) (exteriorPairing_sub M patch)
    (forest_disjoint_exterior M patch) (contour_cycle_cost M patch) (contour_setoid M patch hc) hs

include hc in
/-- The contour cycles count exactly the nonempty dart fibers. -/
theorem contour_patch_count :
    cycles (contour M patch) = Nat.card (Set.range (fun d => patch (M.vertexClass d))) :=
  cycles_eq_occurrences _ _ (contour_sameCycle M patch hc)

/-- For an assembly already made of trees, the contour identity reflects
sphericity as well as following from it. -/
theorem contour_euler_iff_of_full
    (full : forestPairing M patch * exteriorPairing M patch = M.edge) :
    (cycles (contour M patch) + cycles (contour M patch * exteriorPairing M patch) -
      ((exteriorPairing M patch).support.card : ℤ)/2 =
        2 * (Nat.card (Quotient M.components) : ℤ)) ↔ M.GenusZero :=
  forest_euler_iff_of_full M _ _ (forestPairing_sub M patch) (forest_disjoint_exterior M patch)
    full (contour_cycle_cost M patch)

end PlanarSurgery

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentNamedNetwork
section
/-! # Boundary names and external widths in a trivalent replacement

The uniform table uses the padded internal width on every wire. A boundary
port keeps its original width by assigning zero to any entry outside that
range. On the original boundary assignments the network evaluates the tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PlanarPatch.TrivalentTree

open PortGraph

variable {K V S : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)
variable (h : [] ∈ t.branchAddresses) (D U : ℕ) (e : S ≃ t.Stub)

/-- Local table in the three ordered slots, after renaming stubs and padding their indices. -/
def namedTable [CommSemiring K] : t.internalGraph.StubTable (t.attach h ∘ e) (Fin D) K :=
  fun v a s => if ∀ b, (s b).val < U then
    t.slotTensor v (fun i => Sum.elim (fun p => (a p).val) (fun b => (s b).val)
      ((t.namedSlotEquiv h e v).symm i)) else 0

/-- A nonzero table entry uses a legal value on every exterior port. -/
theorem namedTable_stub_lt [CommSemiring K] {v a s}
    (hn : t.namedTable h D U e v a s ≠ 0) (b) : (s b).val < U := by
  by_contra! hn'
  exact hn (ite_eq_right (fun hall => (hall b).not_ge hn'))

/-- One exterior index outside its original alphabet annihilates the entire open tensor. -/
theorem openValue_namedTable_zero [CommSemiring K] (z : S → Fin D) (b : S)
    (hb : U ≤ (z b).val) :
    t.internalGraph.openValue (t.attach h ∘ e) (t.namedTable h D U e) z = 0 := by
  unfold openValue
  apply Finset.sum_eq_zero
  intro y _
  let v := (t.attach h ∘ e) b
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  by_contra hn
  exact (t.namedTable_stub_lt h D U e hn ⟨b,rfl⟩).not_ge hb

/-- External zero padding preserves the formula bound on all entries. -/
theorem hasFormula_namedTable {F I : Type*} [Field F] (u : TrivalentTree (MvPolynomial I F) d q)
    (h : [] ∈ u.branchAddresses) (D U : ℕ) (e : S ≃ u.Stub) {W : ℕ}
    (hW : 1 ≤ W) (hf : u.FormulaBound W) (v a s) :
    HasFormula W (u.namedTable h D U e v a s) := by
  unfold namedTable
  split
  · exact u.hasFormula_slotTensor hW hf _ _
  · simpa using (HasFormula.const (I := I) (0 : F)).mono hW

/-- With legal exterior values, renaming the stubs preserves the open contraction. -/
theorem openValue_namedTable_eq_network [CommSemiring K] (z : S → Fin D) (hz : ∀ s, (z s).val < U) :
    t.internalGraph.openValue (t.attach h ∘ e) (t.namedTable h D U e) z =
      (t.openNetwork h D (A := fun _ => Fin D) (fun _ a => a.val)).eval (fun p => z (e.symm p)) := by
  unfold openValue OpenNetwork.eval
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) ?_
  intro y _
  refine Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) ?_
  intro v _
  have legal (b : {b // (t.attach h ∘ e) b = v}) : (z b.val).val < U := hz b.val
  simp only [namedTable, legal, implies_true, ite_true, openNetwork]
  change t.slotTensor v _ = t.slotTensor v _
  apply congrArg
  funext i
  simp only [localCoordinate, namedSlotEquiv, Equiv.symm_trans_apply,
    Equiv.sumCongr_symm]
  cases (t.openSlotEquiv h v).symm i <;> rfl

/-- The named, padded network evaluates the pruned tree on each assignment in
the original external width, including the value at its distinguished output. -/
theorem openValue_namedTable [CommSemiring K] (t : TrivalentTree K (fun _ : V => U) U)
    (h : [] ∈ t.branchAddresses) (D : ℕ) (hb : t.Bounded D) (out : V)
    (nd : (out :: t.labels).Nodup) (all : ∀ v, v ∈ out :: t.labels)
    (x : V → Fin U) (hd : U ≤ D) :
    t.internalGraph.openValue (t.attach h ∘ (t.stubNames out nd all).symm)
      (t.namedTable h D U (t.stubNames out nd all).symm) (fun v => (x v).castLE hd) =
      t.eval x (x out) := by
  refine (t.openValue_namedTable_eq_network h D U (t.stubNames out nd all).symm
    (fun v => (x v).castLE hd) (fun v => (x v).isLt)).trans ?_
  apply t.eval_openNetwork h D _ hb x (x out)
  · rfl
  · intro p
    exact (t.leafRead_eq_named x p).symm

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CharacteristicAlternative
section
/-!
# The characteristic-wise alternative

The matrix branch quantifies over every finite format and the circuit branch uses the degree-`n`
component of the explicit signed-path polynomial. The exponent in the circuit branch is chosen
before the field. `CharacteristicAlternative` is the statement of the theorem in the manuscript.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Filter

/-- The Gaussian inequality in every finite rectangular format over `F`. -/
def GaussianMatrixTest (F : Type*) [Field F] : Prop :=
  ∀ (x y z : ℕ), 0 < x → 0 < y → 0 < z →
    GaussianBound (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
      (Real.logb 2 (asymptoticRank (matrixTensor F x y z)))

/-- The Student inequality in dimension `D` over `F`. -/
def StudentMatrixTest (F : Type*) [Field F] (D : ℕ) : Prop :=
  ∀ (x y z : ℕ), 0 < x → 0 < y → 0 < z →
    StudentBound D (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
      (Real.logb 2 (asymptoticRank (matrixTensor F x y z)))

universe u

/-- The matrix multiplication or circuit hardness alternative in characteristic `p`. -/
def CharacteristicAlternative (p : ℕ) : Prop :=
  (∀ (F : Type u) [Field F] [CharP F p], GaussianMatrixTest F ∧
    2 * Real.exp (stdNormalQuantile (2 / 3) ^ 2 / 2) ≤ divisionOmega F 1 1 1) ∨
  ∃ ε : ℝ, 0 < ε ∧ ∀ (F : Type u) [Field F] [CharP F p], SignedWitnessHardness F ε

/-- Unbounded dimensions satisfying the finite Student tests give the finite Gaussian branch. -/
theorem gaussianMatrixTest_of_unbounded_student (F : Type*) [Field F]
    (h : ∃ᶠ D : ℕ in atTop, StudentMatrixTest F D) : GaussianMatrixTest F := by
  intro x y z hx hy hz
  apply gaussianBound_of_frequently_studentBound (matrix_load_le_log_asymptoticRank F hx hy hz)
  exact h.mono fun _ hD ↦ hD x y z hx hy hz

/-- One algebraic closure of a prime field suffices for the matrix branch as well. -/
theorem gaussianMatrixTest_iff_of_charP (F G : Type*) [Field F] [Field G] (p : ℕ)
    [CharP F p] [CharP G p] : GaussianMatrixTest F ↔ GaussianMatrixTest G := by
  simp only [GaussianMatrixTest, matrix_asymptoticRank_eq_of_charP F G p]

universe v

/-- The price-preserving realization of the marked sites used from the CAT(0) extension theorem.
Every nonzero tensor on the old sites retains its normalized log price. -/
def HasSpectralAxisExtensions (F : Type*) [Field F] (D : ℕ) : Prop :=
  ∀ φ : Crossing.AxisSpectrum F D, ∃ (X : Type v) (metric : MetricSpace X),
    letI := metric
    ∃ (_ : HyperbolicObstruction.CATZero X) (P : SpectralPlacementPrices F X)
        (y : Crossing.AxisSite D → X),
      ∀ T : SiteTensor.Raw.{0} (Crossing.AxisSite D) F, T.coeff ≠ 0 →
        P.price T y = Real.logb 2 (φ.val (SiteTensor.ofRaw T) : ℝ)

/-- The missing-flat branch produces a genuine finite fixed-format shortening. -/
theorem shortenedCrossing_of_no_flat (F : Type*) [Field F] {D : ℕ} (hD : 2 ≤ D)
    (extend : HasSpectralAxisExtensions.{v} F D)
    (missing : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin D)))) :
    ∃ m : ℕ, 0 < m ∧ Crossing.ShortenedCrossing F D m := by
  apply Crossing.exists_shortenedCrossing_of_spectral_gap hD
  intro φ
  obtain ⟨X, metric, hcat, P, y, hold⟩ := extend φ
  let := metric
  exact Crossing.exists_strict_wire_of_missing_flat (by omega) φ P hcat y hold missing

/-- Reduction of the characteristic-wise theorem to the per-dimension geometric test and the
companion paper's border stretch theorem for profiled shortenings. Both resulting branches use exactly the
ranks, field quantifiers, and exponents from the manuscript. -/
theorem characteristicAlternative_of_student_or_shortened (k : Type*) [Field k] (p : ℕ)
    [CharP k p]
    (dimensionAlternative : ∀ D : ℕ, 2 ≤ D → StudentMatrixTest k D ∨
      ∃ m : ℕ, 0 < m ∧ Crossing.ShortenedCrossing k D m)
    (borderStretch : ∀ D : ℕ, 2 ≤ D → Crossing.HasProfileShortening k D →
      ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness k ε) : CharacteristicAlternative.{u} p := by
  by_cases hs : ∃ D m : ℕ, 2 ≤ D ∧ 0 < m ∧ Crossing.ShortenedCrossing k D m
  · obtain ⟨D, m, hD, hm, hs⟩ := hs
    obtain ⟨ε, hε, hard⟩ := borderStretch D hD (hs.hasProfileShortening hD hm)
    exact Or.inr ⟨ε, hε, fun F _ _ ↦ (signedWitnessHardness_iff_of_charP k F p ε).mp hard⟩
  · left
    have hstudent : ∀ᶠ D : ℕ in atTop, StudentMatrixTest k D := by
      filter_upwards [eventually_ge_atTop 2] with D hD
      obtain h | ⟨m, hm, h⟩ := dimensionAlternative D hD
      · exact h
      · exact False.elim (hs ⟨D, m, hD, hm, h⟩)
    intro F _ _
    have hgauss := (gaussianMatrixTest_iff_of_charP k F p).mp
      (gaussianMatrixTest_of_unbounded_student k hstudent.frequently)
    exact ⟨hgauss, by rw [divisionOmega_square_eq_formalOmega]; exact formalOmega_gaussian_square_lower_bound hgauss⟩

/-- With price-preserving extensions, the higher-flat rank theorem and the border stretch theorem
suffice for the full characteristic-wise alternative. In the manuscript `k` is the algebraic
closure of the prime field in characteristic `p`. -/
theorem characteristicAlternative_of_spectral_extensions (k : Type*) [Field k] (p : ℕ)
    [CharP k p] (extend : ∀ D : ℕ, 2 ≤ D → HasSpectralAxisExtensions.{v} k D)
    (flatTest : ∀ D : ℕ, 2 ≤ D → Nonempty (SpectralPlacementPrices k (EuclideanSpace ℝ (Fin D))) →
      StudentMatrixTest k D)
    (borderStretch : ∀ D : ℕ, 2 ≤ D → Crossing.HasProfileShortening k D →
      ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness k ε) : CharacteristicAlternative.{u} p := by
  apply characteristicAlternative_of_student_or_shortened k p _ borderStretch
  intro D hD
  by_cases h : Nonempty (SpectralPlacementPrices k (EuclideanSpace ℝ (Fin D)))
  · exact Or.inl (flatTest D hD h)
  · exact Or.inr (shortenedCrossing_of_no_flat k hD (extend D hD) h)

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.WireRecursion
section
/-! # Coupled wire transport at a spectral point

The exterior splitting tree starts from the wire of dimension `2^n`. Its
root price is `n` times the binary-wire distance at every placement.
The two-coordinate relocation bound holds at every selected child. The
finite-depth estimate and its limits therefore apply to any coupling of
the two prescribed endpoint distributions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

open Relocation

variable {J : Type} [Fintype J] [Nonempty J] {K : Type*} [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)

/-- Equation `wire-coupling` in the transport appendix, for arbitrary
endpoint marginals and arbitrary couplings of those marginals. -/
theorem rawWireDistance_coupling (hc : 0 ≤ c) (A B : Fin 2 → J) (z w : J) (u v : ℝ)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
    (hz₀ : rawWireDistance φ c (A 0) z = u * rawWireDistance φ c (A 0) (A 1))
    (hz₁ : rawWireDistance φ c z (A 1) = (1-u) * rawWireDistance φ c (A 0) (A 1))
    (hw₀ : rawWireDistance φ c (B 0) w = v * rawWireDistance φ c (B 0) (B 1))
    (hw₁ : rawWireDistance φ c w (B 1) = (1-v) * rawWireDistance φ c (B 0) (B 1))
    (π : EndpointTable) (hπ : EndpointTable.IsCoupling π u v) :
    rawWireDistance φ c z w ≤ EndpointTable.cost π (fun i j ↦ rawWireDistance φ c (A i) (B j)) := by
  let M : EndpointTable := fun i j ↦ rawWireDistance φ c (A i) (B j)
  let endpoint (n : ℕ) (N : WireNode K J (2^n)) : EndpointTable :=
    fun i j ↦ WireNode.cost φ c N (A i) (B j)
  let interior (n : ℕ) (N : WireNode K J (2^n)) := WireNode.cost φ c N z w
  apply EndpointTable.coupling_of_exterior_splits endpoint interior hc hu hv hπ M
    (EndpointTable.gapBound_of_triangle (rawWireDistance φ c) (rawWireDistance_symm φ c)
      (rawWireDistance_triangle φ c hc) A B)
  · intro n hn
    exact WireNode.hasSplit φ c hc n hn A B z w
  · intro n hn N
    exact WireNode.independent φ c hc N A B z w u v hu hv hz₀ hz₁ hw₀ hw₁
  · intro n hn
    refine ⟨WireNode.root (K := K) z n, ?_, ?_⟩
    · exact (WireNode.cost_root φ c z n z w).ge
    · intro i j
      exact (WireNode.cost_root φ c z n (A i) (B j)).le

/-- Synchronized choices of the endpoints specialize the coupling inequality
to convexity of wire distance along two segments. -/
theorem rawWireDistance_synchronized (hc : 0 ≤ c) (a b a' b' z w : J) (u : ℝ)
    (hu : u ∈ Set.Icc 0 1)
    (hz₀ : rawWireDistance φ c a z = u * rawWireDistance φ c a b)
    (hz₁ : rawWireDistance φ c z b = (1-u) * rawWireDistance φ c a b)
    (hw₀ : rawWireDistance φ c a' w = u * rawWireDistance φ c a' b')
    (hw₁ : rawWireDistance φ c w b' = (1-u) * rawWireDistance φ c a' b') :
    rawWireDistance φ c z w ≤ (1-u) * rawWireDistance φ c a a' + u * rawWireDistance φ c b b' := by
  simpa [EndpointTable.cost_synchronized] using rawWireDistance_coupling φ c hc
    ![a,b] ![a',b'] z w u u hu hu hz₀ hz₁ hw₀ hw₁ _ (EndpointTable.synchronized_isCoupling hu)

end SiteTensor

namespace SpectralPlacementPrices

/-- Every metric spectral placement space has convex distance along
synchronized segments. -/
theorem sectorBusemann {K X : Type*} [Field K] [MetricSpace X]
    (P : SpectralPlacementPrices K X) : SectorBusemann X :=
  P.sectorBusemann_of_rawWireDistance (fun φ c hc a b a' b' z w u hu ↦
    SiteTensor.rawWireDistance_synchronized φ c hc a b a' b' z w u hu)

end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.Fused.B0170
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.Book.BookBlowup
section
/-!
# Pointed blow-ups with placement prices

A transport-controlled price on a finite list of sites descends to the pointed
metric ultralimit. Its value is the limit for every bounded representative
of a placement, so one can use the explicit page and geodesic representatives.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Book

open HyperbolicObstruction Filter
open scoped Topology Classical

variable {X : Type*} [MetricSpace X]

/-- Blow-up at `o` along positive scales `s n`, with distances divided by `s n`. -/
abbrev Blowup (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (o : X) :=
  MetricLimit.Space (U := ω) (X := fun n ↦ MetricScale.Space (s n)⁻¹ (inv_pos.mpr (hs n)) X)
    (o := fun _ ↦ ⟨o⟩)

/-- CAT(0) comparison holds in the pointed blow-up. -/
theorem blowup_catZero (hX : CATZero X) (ω : Ultrafilter ℕ) {s : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) (o : X) : CATZero (Blowup ω hs o) :=
  MetricLimit.catZero (fun _ ↦ MetricScale.catZero hX)

/-- Bounded representatives in the rescaled spaces. -/
abbrev BlowupSection (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (o : X) :=
  MetricLimit.Bounded ω (fun n ↦ MetricScale.Space (s n)⁻¹ (inv_pos.mpr (hs n)) X) (fun _ ↦ ⟨o⟩)

variable (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (o : X)

noncomputable def representative (b : Blowup ω hs o) : BlowupSection ω hs o :=
  (SeparationQuotient.surjective_mk b).choose

theorem representative_point (b : Blowup ω hs o) :
    MetricLimit.point (representative ω hs o b) = b :=
  (SeparationQuotient.surjective_mk b).choose_spec

theorem section_dist_tendsto (p q : BlowupSection ω hs o) :
    Tendsto (fun n ↦ dist (p.val n).val (q.val n).val / s n) (ω : Filter ℕ)
      (𝓝 (dist (MetricLimit.point p) (MetricLimit.point q))) := by
  simpa only [div_eq_inv_mul, ← MetricScale.dist_eq] using MetricLimit.tendsto_point_dist p q

private abbrev Stage (n : ℕ) (X : Type*) := MetricScale.Space (s n)⁻¹ (inv_pos.mpr (hs n)) X

private noncomputable def stagePrice {I : Type*} (price : (I → X) → ℝ) (n : ℕ) (u : I → Stage hs n X) : ℝ :=
  price (fun i ↦ (u i).val) / s n

private theorem stagePrice_transport {I : Type*} [Fintype I] (price : (I → X) → ℝ) (w : I → ℝ)
    (ht : ∀ u v, dist (price u) (price v) ≤ ∑ i, dist (u i) (v i) * w i)
    (n : ℕ) (u v : I → Stage hs n X) :
    dist (stagePrice hs price n u) (stagePrice hs price n v) ≤ ∑ i, dist (u i) (v i) * w i := by
  simp only [stagePrice, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hs n)]
  rw [div_eq_inv_mul]
  simpa only [Real.dist_eq, MetricScale.dist_eq, mul_assoc, ← Finset.mul_sum] using
    mul_le_mul_of_nonneg_left (ht (fun i ↦ (u i).val) (fun i ↦ (v i).val)) (inv_nonneg.mpr (hs n).le)

/-- A finite placement price has a common value on the ultralimit for all
representatives of each site. The collapsed price and weighted transport
inequality are inherited from the original space. -/
theorem exists_blowup_placement_price {I : Type*} [Fintype I]
    (w : I → ℝ) (price : (I → X) → ℝ)
    (hz : ∀ p : X, price (fun _ ↦ p) = 0)
    (ht : ∀ u v, dist (price u) (price v) ≤ ∑ i, dist (u i) (v i) * w i) :
    ∃ D : (I → Blowup ω hs o) → ℝ,
      (∀ z : I → BlowupSection ω hs o,
        Tendsto (fun n ↦ price (fun i ↦ ((z i).val n).val) / s n) (ω : Filter ℕ)
          (𝓝 (D (fun i ↦ MetricLimit.point (z i))))) ∧
      (∀ b, D (fun _ ↦ b) = 0) ∧
      ∀ u v, dist (D u) (D v) ≤ ∑ i, dist (u i) (v i) * w i := by
  let H := stagePrice hs price
  have hzero (n : ℕ) (p : Stage hs n X) : H n (fun _ ↦ p) = 0 := by
    simp [H, stagePrice, hz]
  have hmove := stagePrice_transport hs price w ht
  exact ⟨_, tendsto_metricLimitPrice w H hzero hmove,
    metricLimitPrice_spec w H hzero hmove⟩

/-- A single diagonal price on all finite subsets of the blow-up. -/
noncomputable def blowupDiagonal (δ : Finset X → ℝ) (S : Finset (Blowup ω hs o)) : ℝ :=
  limUnder (ω : Filter ℕ) (fun n ↦ δ (S.image fun b ↦ ((representative ω hs o b).val n).val) / s n)

/-- Repeated limiting sites and different representatives give the same
diagonal price. Only the transport inequality at the given arity is needed. -/
theorem tendsto_blowupDiagonal {I : Type*} [Fintype I] [Nonempty I]
    (δ : Finset X → ℝ) (hz : ∀ x, δ {x} = 0)
    (ht : ∀ u v : I → X, dist (δ (Finset.univ.image u)) (δ (Finset.univ.image v))
      ≤ ∑ i, dist (u i) (v i)) (z : I → BlowupSection ω hs o) :
    Tendsto (fun n ↦ δ (Finset.univ.image fun i ↦ ((z i).val n).val) / s n)
      (ω : Filter ℕ)
      (𝓝 (blowupDiagonal ω hs o δ (Finset.univ.image fun i ↦ MetricLimit.point (z i)))) := by
  let b (i : I) := MetricLimit.point (z i)
  let r (i : I) := representative ω hs o (b i)
  obtain ⟨D, hD, _, _⟩ := exists_blowup_placement_price ω hs o (fun _ : I ↦ 1)
    (fun u ↦ δ (Finset.univ.image u))
    (by simpa only [Finset.image_const Finset.univ_nonempty] using hz) (by simpa using ht)
  have hc := hD r
  have he : (fun i ↦ MetricLimit.point (r i)) = b := funext (fun i ↦ representative_point _ _ _ _)
  rw [he] at hc
  have hval : blowupDiagonal ω hs o δ (Finset.univ.image b) = D b := by
    simpa only [blowupDiagonal, Finset.image_image, Function.comp_def, r] using hc.limUnder_eq
  rw [show (fun i ↦ MetricLimit.point (z i)) = b from rfl, hval]
  exact hD z

/-- The spectral prices on the complete list of sites of the pointed blow-up,
obtained from the field's original spectral prices at each rescaling. -/
noncomputable def blowupSpectralPrices {K : Type*} [Field K] (H : SpectralPlacementPrices K X) :
    SpectralPlacementPrices K (Blowup ω hs o) :=
  H.blowup ω s hs (fun n b ↦ ((representative ω hs o b).val n).val)
    (MetricLimit.point (⟨fun _ ↦ ⟨o⟩, 0, fun _ ↦ by simp⟩ : BlowupSection ω hs o))
    (fun p q ↦ by simpa only [representative_point] using
      section_dist_tendsto ω hs o (representative ω hs o p) (representative ω hs o q))

/-- Every choice of bounded representatives computes the constructed spectral
price of every placed tensor in the pointed blow-up. -/
theorem tendsto_blowupSpectralPrices {K : Type*} [Field K] (H : SpectralPlacementPrices K X)
    {I : Type} [Fintype I] (T : SiteTensor.Raw.{0} I K) (z : I → BlowupSection ω hs o) :
    Tendsto (fun n ↦ H.price T (fun i ↦ ((z i).val n).val) / s n) (ω : Filter ℕ)
      (𝓝 ((blowupSpectralPrices ω hs o H).price T (MetricLimit.point ∘ z))) := by
  refine tendsto_metricLimitPrice (fun i ↦ Real.logb 2 (Fintype.card (T.Leg i)))
    (stagePrice hs (H.price T)) ?_ ?_ z
  · intro n p
    simp [stagePrice, H.collapsed]
  · exact stagePrice_transport hs (H.price T) _ (H.transport T)

/-- Synchronized geodesic convexity of a tensor price persists for that
tensor in the pointed blow-up. -/
theorem blowupSpectralPrices_jointConvex {K : Type*} [Field K] (P : SpectralPlacementPrices K X)
    (hX : CATZero X) {I : Type} [Fintype I] (T : SiteTensor.Raw.{0} I K)
    (hc : ∀ u v : I → X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      P.price T (fun i ↦ CATZero.segment hX (u i) (v i) t) ≤
        (1 - t) * P.price T u + t * P.price T v)
    (u v : I → Blowup ω hs o) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (blowupSpectralPrices ω hs o P).price T
        (fun i ↦ CATZero.segment (blowup_catZero hX ω hs o) (u i) (v i) t) ≤
      (1 - t) * (blowupSpectralPrices ω hs o P).price T u +
        t * (blowupSpectralPrices ω hs o P).price T v := by
  refine metricLimitPrice_jointConvex (fun _ ↦ MetricScale.catZero hX)
    (fun i ↦ Real.logb 2 (Fintype.card (T.Leg i))) (stagePrice hs (P.price T))
    (fun _ _ ↦ by simp [stagePrice, P.collapsed])
    (stagePrice_transport hs _ _ (P.transport T)) ?_ u v ht
  intro n x y r hr
  dsimp only [stagePrice]
  simp only [MetricScale.val_segment hX _ _ hr]
  simpa only [add_div, mul_div_assoc] using
    div_le_div_of_nonneg_right (hc (fun i ↦ (x i).val) (fun i ↦ (y i).val) r hr) (hs n).le

/-- Taking the price of the occupied diagonal commutes with the pointed blow-up.
The equality holds for every finite set of limit sites, regardless of its
ambient universe. -/
theorem blowupDiagonal_spectralPrices {K : Type*} [Field K] (P : SpectralPlacementPrices K X)
    (S : Finset (Blowup ω hs o)) (hS : S.Nonempty) :
    blowupDiagonal ω hs o P.diagonal S = (blowupSpectralPrices ω hs o P).diagonal S := by
  let b (i : Fin S.card) := (S.equivFin.symm i).val
  let z (i : Fin S.card) := representative ω hs o (b i)
  let _ : Nonempty (Fin S.card) := Fin.pos_iff_nonempty.mp hS.card_pos
  have hb : Finset.univ.image b = S := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (S.equivFin.symm i).prop
    · intro hy
      exact ⟨S.equivFin ⟨y, hy⟩, by simp [b]⟩
  have hr : MetricLimit.point ∘ z = b := funext (fun i ↦ representative_point _ _ _ _)
  have h₁ := tendsto_blowupDiagonal ω hs o P.diagonal P.diagonal_singleton P.diagonal_transport z
  have hzset : (Finset.univ.image fun i ↦ MetricLimit.point (z i)) = S := by
    change Finset.univ.image (MetricLimit.point ∘ z) = S
    rw [hr, hb]
  rw [hzset] at h₁
  have h₂ := tendsto_blowupSpectralPrices ω hs o P (SiteTensor.Raw.diagonal (Fin S.card) K (Fin 2)) z
  rw [hr, SpectralPlacementPrices.price_binaryDiagonal_eq, hb] at h₂
  exact tendsto_nhds_unique h₁ (by simpa only [P.price_binaryDiagonal_eq] using h₂)

end Book

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Book.BookTangentLimit
section
/-!
# The tangent flat and the point on the other page in the metric ultralimit

In the pointed ultralimit with distances divided by `hₙ`, the points with
coordinates `y + hₙ v` realize a whole Euclidean flat. The points at fraction
`hₙ M` on the geodesic toward `x` realize the point `b_M` in `eq:book-tangent`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Book

open HyperbolicObstruction Filter Set
open scoped Topology RealInnerProductSpace

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
  {U : Set E} {φ : E → X} (hφ : ∀ u ∈ U, ∀ z ∈ U, dist (φ u) (φ z) = dist u z)
  {y : E} (hy : U ∈ 𝓝 y)

/-- The bounded representative of a page direction, using the center until
the coordinates are inside the patch. -/
noncomputable def pageSection (v : E) : BlowupSection ω hs (φ y) := by
  classical
  refine ⟨fun n ↦ ⟨if y + s n • v ∈ U then φ (y + s n • v) else φ y⟩, ‖v‖, fun n ↦ ?_⟩
  rw [MetricScale.dist_eq]
  dsimp only
  split_ifs with hn
  · rw [hφ y (mem_of_mem_nhds hy) _ hn, dist_comm, dist_eq_norm]
    simp [norm_smul, Real.norm_of_nonneg (hs n).le, (hs n).ne']
  · simp

/-- The page coordinates in the pointed ultralimit. -/
noncomputable def tangentFlat (v : E) : Blowup ω hs (φ y) :=
  MetricLimit.point (pageSection ω hs hφ hy v)

variable (hX : CATZero X) (x : X) {M : ℝ} (hM : 0 ≤ M)

/-- The bounded representative on the segment to the fixed ambient point. -/
noncomputable def raySection : BlowupSection ω hs (φ y) := by
  classical
  refine ⟨fun n ↦ ⟨if s n * M ≤ 1 then CATZero.segment hX (φ y) x (s n * M) else φ y⟩,
    M * dist (φ y) x, fun n ↦ ?_⟩
  rw [MetricScale.dist_eq]
  dsimp only
  split_ifs with hn
  · rw [CATZero.segment_left hX (φ y) x ⟨mul_nonneg (hs n).le hM, hn⟩]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hs n).ne', one_mul]
  · simpa using mul_nonneg hM (dist_nonneg (x := φ y) (y := x))

/-- The manuscript's `b_M` in the metric ultralimit. -/
noncomputable def tangentRayPoint : Blowup ω hs (φ y) :=
  MetricLimit.point (raySection ω hs hX x hM)

variable (hω : (ω : Filter ℕ) ≤ atTop) (h₀ : Tendsto s atTop (𝓝 0))

include hy h₀ in
private theorem eventually_in_patch (v : E) : ∀ᶠ n in atTop, y + s n • v ∈ U := by
  have hlim : Tendsto (fun n ↦ y + s n • v) atTop (𝓝 y) := by
    simpa using (h₀.smul_const v).const_add y
  exact hlim hy

include h₀ in
/-- The representative of a fixed flat direction eventually has the manuscript's
unclamped coordinates. -/
theorem eventually_pageSection (v : E) :
    ∀ᶠ n in atTop, ((pageSection ω hs hφ hy v).val n).val = φ (y + s n • v) := by
  classical
  filter_upwards [eventually_in_patch hy h₀ v] with n hn
  simp [pageSection, hn]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
include h₀ in
/-- The apex representative eventually equals the point at fraction `s n * M`
on the original geodesic. -/
theorem eventually_raySection :
    ∀ᶠ n in atTop, ((raySection (φ := φ) (y := y) ω hs hX x hM).val n).val =
      CATZero.segment hX (φ y) x (s n * M) := by
  classical
  have hscale : Tendsto (fun n ↦ s n * M) atTop (𝓝 0) := by simpa using h₀.mul_const M
  filter_upwards [hscale.eventually_lt_const zero_lt_one] with n hn
  simp [raySection, hn.le]

include h₀ hM in
/-- For a corner of the original patch, its contracted displacement in the
blow-up is represented by the same fractional geodesic construction used for
the apex. This identifies the two descriptions of the sites `A_{h,M}`. -/
theorem eventually_pageSection_segment {z : E} (hz : z ∈ U) :
    ∀ᶠ n in atTop, ((pageSection ω hs hφ hy (M • (z - y))).val n).val =
      CATZero.segment hX (φ y) (φ z) (s n * M) := by
  have hscale : Tendsto (fun n ↦ s n * M) atTop (𝓝 0) := by simpa using h₀.mul_const M
  filter_upwards [eventually_pageSection ω hs hφ hy h₀ (M • (z - y)),
    eventually_in_patch hy h₀ (M • (z - y)), hscale.eventually_lt_const zero_lt_one]
    with n he hin hn
  rw [he]
  let t := s n * M
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg (hs n).le hM, hn.le⟩
  have hcoord : y + s n • M • (z - y) = AffineMap.lineMap y z t := by
    rw [smul_smul, AffineMap.lineMap_apply_module', add_comm]
  apply CATZero.eq_segment_of_dist hX ht
  · rw [hφ y (mem_of_mem_nhds hy) _ hin, hφ y (mem_of_mem_nhds hy) z hz, hcoord,
      dist_left_lineMap, Real.norm_of_nonneg ht.1]
  · rw [hφ _ hin z hz, hφ y (mem_of_mem_nhds hy) z hz, hcoord, dist_comm, dist_right_lineMap,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]

include hω h₀ in
/-- The rescaled page gives an isometric copy of the entire Euclidean space. -/
theorem isometry_tangentFlat : Isometry (tangentFlat ω hs hφ hy) := by
  classical
  apply Isometry.of_dist_eq
  intro v w
  apply tendsto_nhds_unique (MetricLimit.tendsto_point_dist _ _)
  apply (tendsto_const_nhds (x := dist v w)).congr'
  filter_upwards [hω (eventually_in_patch hy h₀ v), hω (eventually_in_patch hy h₀ w)]
    with n hv hw
  rw [MetricScale.dist_eq]
  dsimp only [pageSection]
  rw [ite_eq_left hv, ite_eq_left hw, hφ _ hv _ hw, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (hs n).le, ← mul_assoc,
    inv_mul_cancel₀ (hs n).ne', one_mul]

include hω h₀ in
/-- Equation `eq:book-tangent` in the actual pointed metric ultralimit. -/
theorem tangentRayPoint_dist_tangentFlat [CompleteSpace E] {g : E}
    (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y) (v : E) :
    dist (tangentRayPoint (φ := φ) (y := y) ω hs hX x hM) (tangentFlat ω hs hφ hy v) =
      dist (M • liftedDirection g (dist (φ y) x)) (horizontal v) := by
  classical
  apply tendsto_nhds_unique (MetricLimit.tendsto_point_dist _ _)
  have hpos : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₀, Eventually.of_forall hs⟩
  have ht := (tendsto_tangent_dist hX hφ hy x hg v hM).comp (hpos.mono_left hω)
  apply ht.congr'
  have hscale : Tendsto (fun n ↦ s n * M) atTop (𝓝 0) := by simpa using h₀.mul_const M
  filter_upwards [hω (eventually_in_patch hy h₀ v), hω (hscale.eventually_lt_const zero_lt_one)]
    with n hv hn
  rw [MetricScale.dist_eq]
  dsimp only [pageSection, raySection, Function.comp_apply]
  rw [ite_eq_left hv, ite_eq_left hn.le, div_eq_inv_mul]

include hω h₀ in
/-- The convex hull of the full flat and the Euclidean point `MX` embeds
isometrically in the rescaled ultralimit, taking the marked sites to their
actual bounded representatives. -/
theorem exists_tangentHull_isometry [CompleteSpace E] {g : E}
    (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y) :
    let A := M • liftedDirection g (dist (φ y) x)
    ∃ F : flatApexHull A.fst A.snd → Blowup ω hs (φ y), Isometry F ∧
      (∀ v, F ⟨horizontal v, flatApexHull_base_mem _ _ v⟩ = tangentFlat ω hs hφ hy v) ∧
      F ⟨A, flatApexHull_apex_mem _ _⟩ = tangentRayPoint (φ := φ) (y := y) ω hs hX x hM := by
  let A := M • liftedDirection g (dist (φ y) x)
  refine cat0_flatApexHull_isometry (isCAT0_of_catZero (blowup_catZero hX ω hs (φ y)))
    (isometry_tangentFlat ω hs hφ hy hω h₀) _ A.fst A.snd ?_ ?_
  · change 0 ≤ M * (dist (φ y) x * Real.sqrt (1 - ‖g‖ ^ 2))
    positivity
  · intro v
    rw [tangentRayPoint_dist_tangentFlat ω hs hφ hy hX x hM hω h₀ hg v]
    change dist A (horizontal v) ^ 2 = _
    rw [WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity)]
    simp [horizontal]

include hω h₀ in
/-- Spectral prices on the Euclidean convex hull of the tangent flat and `MX`.
They compute the limits of the original placed tensor prices for any bounded
representatives of the marked sites. -/
theorem exists_tangentHull_spectralPrices [CompleteSpace E] {K : Type*} [Field K]
    (P : SpectralPlacementPrices K X) {g : E}
    (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y) :
    let A := M • liftedDirection g (dist (φ y) x)
    ∃ (F : flatApexHull A.fst A.snd → Blowup ω hs (φ y))
      (Q : SpectralPlacementPrices K (flatApexHull A.fst A.snd)), Isometry F ∧
      (∀ v, F ⟨horizontal v, flatApexHull_base_mem _ _ v⟩ = tangentFlat ω hs hφ hy v) ∧
      F ⟨A, flatApexHull_apex_mem _ _⟩ = tangentRayPoint (φ := φ) (y := y) ω hs hX x hM ∧
      ∀ {I : Type} [Fintype I] (T : SiteTensor.Raw.{0} I K) (p : I → flatApexHull A.fst A.snd)
        (z : I → BlowupSection ω hs (φ y)), (∀ i, MetricLimit.point (z i) = F (p i)) →
        Tendsto (fun n ↦ P.price T (fun i ↦ ((z i).val n).val) / s n) (ω : Filter ℕ)
          (𝓝 (Q.price T p)) := by
  obtain ⟨F, hF, hb, ha⟩ := exists_tangentHull_isometry ω hs hφ hy hX x hM hω h₀ hg
  refine ⟨F, (blowupSpectralPrices ω hs (φ y) P).pullback F hF, hF, hb, ha, ?_⟩
  intro I _ T p z hz
  have h := tendsto_blowupSpectralPrices ω hs (φ y) P T z
  rwa [show MetricLimit.point ∘ z = F ∘ p from funext hz] at h

end Book

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PricePlanePatch
section
/-! # A spectral plane from a nonhorizontal tangent direction

The convex hull of a line and a positive-height apex contains the entire
open strip strictly between them. Blowing up at half the height gives
spectral prices on the whole Euclidean plane over the same field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter Topology Set WithLp

/-- The hull of a horizontal flat and a positive-height apex contains
the entire strip of intermediate heights. -/
theorem mem_flatApexHull_of_height {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) {H : ℝ} (hH : 0 < H) (z : Book.Lift E) (hz : z.snd ∈ Ioo 0 H) :
    z ∈ flatApexHull a H := by
  let t := z.snd / H
  have ht₀ : 0 ≤ t := div_nonneg hz.1.le hH.le
  have ht₁ : t < 1 := (div_lt_one hH).2 hz.2
  let v := (1-t)⁻¹ • (z.fst - t • a)
  have hm := (convex_convexHull ℝ _)
    (flatApexHull_base_mem a H v) (flatApexHull_apex_mem a H)
    (sub_nonneg.mpr ht₁.le) ht₀ (sub_add_cancel 1 t)
  have he : (1-t) • toLp 2 (v, (0 : ℝ)) + t • toLp 2 (a, H) = z := by
    apply ofLp_injective
    apply Prod.ext
    · change (1-t) • ((1-t)⁻¹ • (z.fst - t • a)) + t • a = z.fst
      rw [smul_smul, mul_inv_cancel₀ (sub_pos.mpr ht₁).ne', one_smul, sub_add_cancel]
    · change (1-t) * 0 + (z.snd / H) * H = z.snd
      simp [hH.ne']
  rwa [he] at hm

/-- Prices on a neighborhood of a point of a Euclidean space induce prices
on the entire space by integer magnification about that point. -/
def SpectralPlacementPrices.ofNeighborhood {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Field K] {U : Set E} {o : E} (hU : U ∈ 𝓝 o) (P : SpectralPlacementPrices K U) :
    SpectralPlacementPrices K E := by
  classical
  let φ (x : E) : U := if h : x ∈ U then ⟨x,h⟩ else ⟨o, mem_of_mem_nhds hU⟩
  have hφ : ∀ x ∈ U, ∀ y ∈ U, dist (φ x) (φ y) = dist x y := by
    intro x hx y hy
    simp only [φ, dite_eq_left hx, dite_eq_left hy, Subtype.dist_eq]
  let ω := Ultrafilter.of (atTop : Filter ℕ)
  let s (n : ℕ) : ℝ := 1 / (n+1)
  have hs (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  exact (Book.blowupSpectralPrices ω hs (φ o) P).pullback (Book.tangentFlat ω hs hφ hU)
    (Book.isometry_tangentFlat ω hs hφ hU (Ultrafilter.of_le _)
      tendsto_one_div_add_atTop_nhds_zero_nat)

/-- A nonhorizontal apex over a spectral line yields the same field's
spectral prices on the full two-dimensional Euclidean space. -/
def SpectralPlacementPrices.planeOfFlatApexHull {K : Type*} [Field K] {a H : ℝ} (hH : 0 < H)
    (P : SpectralPlacementPrices K (flatApexHull a H)) :
    SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2)) := by
  let c : Book.Lift ℝ := toLp 2 (a, H/2)
  have hc : c.snd ∈ Ioo (0 : ℝ) H := ⟨by change 0 < H/2; linarith, by change H/2 < H; linarith⟩
  have hn : flatApexHull a H ∈ 𝓝 c :=
    mem_of_superset ((show Continuous (fun x : Book.Lift ℝ ↦ x.snd) from WithLp.continuous_snd ..).continuousAt (Ioo_mem_nhds hc.1 hc.2))
      (fun z hz ↦ mem_flatApexHull_of_height a hH z hz)
  let f (x : EuclideanSpace ℝ (Fin 2)) : Book.Lift ℝ := toLp 2 (x 0, x 1)
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    rw [WithLp.prod_dist_eq_of_L2, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    rfl
  exact (P.ofNeighborhood hn).pullback f hf

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.NonTreePlane
section
/-! # A four-point violation yields a spectral Euclidean plane

This is the non-tree implication of the spectral geometry theorem used in both
manuscripts. The ambient space carries the tensor prices and satisfies the
CAT(0) comparison condition. A four-point violation gives an interval on
which distance to an off-segment point has an interior derivative of norm
strictly below one. Its tangent hull contains an open Euclidean disk.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set HyperbolicObstruction
open scoped Topology

variable {F X : Type*} [Field F] [MetricSpace X] (P : SpectralPlacementPrices F X) (hX : CATZero X)

include P hX

private theorem plane_of_side_defect {L t : ℝ} {c : ℝ → X} {z : X}
    (hc : ∀ s ∈ Icc 0 L, ∀ u ∈ Icc 0 L, dist (c s) (c u) = dist s u)
    (ht : t ∈ Ioo 0 L) (hpos : 0 < dist (c t) z)
    (hl : dist (c 0) z - t < dist (c t) z)
    (hr : dist (c L) z - (L-t) < dist (c t) z) :
    Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))) := by
  let f (s : ℝ) := dist (c s) z
  have hLip : LipschitzOnWith 1 f (Icc 0 L) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, ← hc x hx y hy] using
      abs_dist_sub_le (c x) (c y) z
  have hcv := cat0_patch_convexOn_dist (isCAT0_of_catZero hX) (convex_Icc 0 L) hc z
  obtain ⟨y, hy, hfy, hdiff, hsmall⟩ := exists_nonunit_slope hLip hcv ht hpos hl hr
  let ω := Ultrafilter.of (atTop : Filter ℕ)
  let s (n : ℕ) : ℝ := 1 / (n+1)
  have hs (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have hU : Icc 0 L ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
  obtain ⟨_, Q, _⟩ := Book.exists_tangentHull_spectralPrices ω hs hc hU hX z
    (M := 1) zero_le_one (Ultrafilter.of_le _)
    tendsto_one_div_add_atTop_nhds_zero_nat P hdiff.hasDerivAt.hasGradientAt'
  apply Nonempty.intro (Q.planeOfFlatApexHull ?_)
  change 0 < (1 : ℝ) * (f y * Real.sqrt (1 - ‖deriv f y‖ ^ 2))
  rw [one_mul]
  apply mul_pos hfy (Real.sqrt_pos.mpr ?_)
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (deriv f y), abs_nonneg (deriv f y),
    mul_pos (sub_pos.mpr hsmall) (show 0 < 1 + |deriv f y| by positivity)]

/-- Price-preserving CAT(0) realization of a strict four-point violation
suffices to produce a spectral plane over the same field. -/
theorem spectralPlane_of_fourPointDefect (a b z w : X)
    (hbad : max (dist a z + dist b w) (dist a w + dist b z) < dist a b + dist z w) :
    Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))) := by
  let L := dist a b
  have hL : 0 < L := by
    apply dist_pos.mpr
    rintro rfl
    rw [dist_self, zero_add, max_lt_iff] at hbad
    linarith [dist_triangle_left z w a]
  let c (t : ℝ) := CATZero.segment hX a b (t/L)
  have hfrac {t : ℝ} (ht : t ∈ Icc 0 L) : t/L ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hL.le, (div_le_one hL).mpr ht.2⟩
  have hc (s : ℝ) (hs : s ∈ Icc 0 L) (u : ℝ) (hu : u ∈ Icc 0 L) :
      dist (c s) (c u) = dist s u := by
    dsimp only [c]
    rw [CATZero.segment_dist hX a b (hfrac hs) (hfrac hu)]
    change |s/L - u/L| * L = _
    rw [← sub_div, abs_div, abs_of_pos hL, div_mul_cancel₀ _ hL.ne', Real.dist_eq]
  have hc0 : c 0 = a := by simp [c, (CATZero.segment_spec hX a b).1]
  have hcL : c L = b := by simp [c, hL.ne', (CATZero.segment_spec hX a b).2.1]
  let t (x : X) := (dist a x - dist b x + L)/2
  let h (x : X) := (dist a x + dist b x - L)/2
  have ht (x : X) : t x ∈ Icc 0 L := by
    dsimp [t,L]
    constructor <;> linarith [dist_triangle_left b x a, dist_triangle a b x, dist_comm b a]
  have hh (x : X) : 0 ≤ h x := by
    dsimp [h,L]
    linarith [dist_triangle_right a b x]
  have deficient : h z < dist (c (t z)) z ∨ h w < dist (c (t w)) w := by
    by_contra! hneg
    have tri := dist_triangle z (c (t z)) w
    have tri' := dist_triangle (c (t z)) (c (t w)) w
    rw [dist_comm z (c (t z))] at tri
    rw [hc _ (ht z) _ (ht w), Real.dist_eq] at tri'
    rw [max_lt_iff] at hbad
    cases le_total (t z) (t w) with
    | inl hz =>
      rw [abs_of_nonpos (sub_nonpos.mpr hz)] at tri'
      dsimp [h,t,L] at hneg tri'
      linarith [hneg.1,hneg.2,hbad.1,hbad.2]
    | inr hw =>
      rw [abs_of_nonneg (sub_nonneg.mpr hw)] at tri'
      dsimp [h,t,L] at hneg tri'
      linarith [hneg.1,hneg.2,hbad.1,hbad.2]
  have directly (x : X) (hd : h x < dist (c (t x)) x) :
      Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))) := by
    have hl : dist a x - t x = h x := by dsimp [t,h]; ring
    have hr : dist b x - (L - t x) = h x := by dsimp [t,h]; ring
    have hit : t x ∈ Ioo 0 L := by
      constructor
      · apply lt_of_le_of_ne (ht x).1
        intro eq
        rw [← eq, hc0] at hd
        linarith [hl]
      · apply lt_of_le_of_ne (ht x).2
        intro eq
        rw [eq, hcL] at hd
        linarith [hr]
    exact plane_of_side_defect P hX hc hit ((hh x).trans_lt hd)
      (by rwa [hc0,hl]) (by rwa [hcL,hr])
  exact deficient.elim (directly z) (directly w)

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0190
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarPatchRecordExtract
section
/-! # Reading the canonical old record from an induced patch

The vertex slots are the patch in increasing order of its certified names.
The actual wire determines its two numbered ports, and both are paired in
the record precisely when both endpoint vertices are in the patch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {V E A : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {n K : ℕ} (M : RootedMap V E) (old : Fin n ↪ V)

/-- The original oriented dart, read from the vertex slot and port number. -/
def actual (p : PatchDart (fun i => M.typeAt (old i))) : E × Bool :=
  ((M.num _).symm p.2).val

theorem actual_owner (p : PatchDart (fun i => M.typeAt (old i))) :
    M.graph.vertex (actual M old p).1 (actual M old p).2 = old p.1 :=
  ((M.num _).symm p.2).property

theorem actual_injective : Function.Injective (actual M old) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have hij := old.injective (((actual_owner M old ⟨i,u⟩).symm.trans
    (congrArg (fun p : E × Bool => M.graph.vertex p.1 p.2) h)).trans (actual_owner M old ⟨j,v⟩))
  change i = j at hij
  subst j
  exact congrArg (Sigma.mk i) ((M.num _).symm.injective (Subtype.ext h))

/-- The dart at an endpoint in the patch has one and only one valid slot. -/
theorem actual_range (p : E × Bool) :
    (∃ q, actual M old q = p) ↔ ∃ i, old i = M.graph.vertex p.1 p.2 := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.1, (actual_owner M old q).symm⟩
  · rintro ⟨i,hi⟩
    exact ⟨⟨i, M.num _ ⟨p,hi.symm⟩⟩, congrArg Subtype.val ((M.num _).symm_apply_apply _)⟩

/-- Retain the actual other port if it belongs to the patch. Otherwise this
port is a boundary stub, represented by a fixed point. -/
def partner (p : PatchDart (fun i => M.typeAt (old i))) : PatchDart (fun i => M.typeAt (old i)) :=
  if h : ∃ q, actual M old q = cross (actual M old p) then h.choose else p

theorem partner_of_internal {p q : PatchDart (fun i => M.typeAt (old i))}
    (h : actual M old q = cross (actual M old p)) : partner M old p = q := by
  have he : ∃ q, actual M old q = cross (actual M old p) := ⟨q,h⟩
  exact (dite_eq_left he).trans (actual_injective M old (he.choose_spec.trans h.symm))

omit [Fintype E] in
private theorem cross_twice (p : E × Bool) : cross (cross p) = p := by
  rcases p with ⟨e,(_|_)⟩ <;> rfl

omit [Fintype E] in
private theorem cross_ne (p : E × Bool) : cross p ≠ p := by
  rcases p with ⟨e,(_|_)⟩ <;> exact fun h => Bool.noConfusion (congrArg Prod.snd h)

theorem partner_fixed_iff (p : PatchDart (fun i => M.typeAt (old i))) :
    partner M old p = p ↔ ¬ ∃ q, actual M old q = cross (actual M old p) := by
  constructor
  · rintro hf ⟨q,hq⟩
    have he := hf.symm.trans (partner_of_internal M old hq)
    exact cross_ne _ (hq.symm.trans (congrArg _ he.symm))
  · exact fun h => dite_eq_right h

theorem actual_partner {p : PatchDart (fun i => M.typeAt (old i))} (hp : partner M old p ≠ p) :
    actual M old (partner M old p) = cross (actual M old p) := by
  obtain ⟨q,hq⟩ := not_not.mp (mt (partner_fixed_iff M old p).mpr hp)
  rw [partner_of_internal M old hq, hq]

theorem partner_involutive : Function.Involutive (partner M old) := by
  intro p
  by_cases hf : partner M old p = p
  · rw [hf,hf]
  · exact partner_of_internal M old (by rw [actual_partner M old hf, cross_twice])

/-- Restriction to the indicated injection of vertex slots. -/
def ofSlots (label : V → A) (hn : 0 < n) (hk : n ≤ K) : PatchRecord K A where
  shape := {
    size := ⟨n,Nat.lt_succ_of_le hk⟩
    positive := hn
    typeAt i := M.typeAt (old i)
    opposite := (partner_involutive M old).toPerm _
    involutive := partner_involutive M old
    direction := by
      intro p hp
      exact congrArg Prod.snd (actual_partner M old hp) }
  label i := label (old i)

/-- List a patch in increasing order of its distinct old vertex names. -/
def slotOrder (P : Finset V) (name : V ↪ ℕ) : Fin P.card ≃ ↥P :=
  let : LinearOrder ↥P := LinearOrder.lift' (fun v : P => name v) (name.injective.comp Subtype.val_injective)
  (Fintype.orderIsoFinOfCardEq ↥P (Fintype.card_coe _)).toEquiv

omit [Fintype V] [DecidableEq V] in
theorem slotOrder_strict (P : Finset V) (name : V ↪ ℕ) :
    StrictMono (fun i => name ((slotOrder P name i).val)) := by
  let : LinearOrder ↥P := LinearOrder.lift' (fun v : P => name v) (name.injective.comp Subtype.val_injective)
  exact (Fintype.orderIsoFinOfCardEq ↥P (Fintype.card_coe _)).strictMono

/-- The canonical injection of old vertices indexed by their record slots. -/
def slots (P : Finset V) (name : V ↪ ℕ) : Fin P.card ↪ V :=
  (slotOrder P name).toEmbedding.trans (Function.Embedding.subtype _)

omit [Fintype V] [DecidableEq V] in
theorem mem_slots_iff (P : Finset V) (name : V ↪ ℕ) (x : V) :
    (∃ i, slots P name i = x) ↔ x ∈ P := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (slotOrder P name i).property
  · intro h
    exact ⟨(slotOrder P name).symm ⟨x,h⟩, congrArg Subtype.val ((slotOrder P name).apply_symm_apply _)⟩

/-- Extracting a record retains the complete labels on the sorted slots. -/
def extract (label : V → A) (P : Finset V) (name : V ↪ ℕ) (hn : P.Nonempty) (hk : P.card ≤ K) :
    PatchRecord K A :=
  ofSlots M (slots P name) label (Finset.card_pos.mpr hn) hk

/-- Opposite ports are paired inside the record exactly on internal wires. -/
theorem extract_stub_iff (label : V → A) (P : Finset V) (name : V ↪ ℕ) (hn : P.Nonempty)
    (hk : P.card ≤ K) (p : (extract M label P name hn hk).shape.Dart) :
    (extract M label P name hn hk).shape.opposite p = p ↔
      M.graph.vertex (actual M (slots P name) p).1 (!(actual M (slots P name) p).2) ∉ P := by
  exact (partner_fixed_iff M (slots P name) p).trans (not_congr
    ((actual_range M (slots P name) _).trans (mem_slots_iff P name _)))

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementContour
section
/-! # The spanning-tree contour of a single numbered record

The vertex rotation reads the recorded slot numbers cyclically. Kruskal considers
internal wires in lexicographic order of their tail darts. On a connected record,
crossing just the retained wires and then turning gives one orbit on all darts.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

variable {K : ℕ} (R : PatchShape K)

/-- The internal connectivity test of a record, on its numbered vertices. -/
abbrev InternallyConnected :=
  (PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head).Connected

/-- Advance by one numbered port, wrapping around that vertex. -/
def contourTurn : Perm R.Dart := Equiv.sigmaCongrRight fun v => finRotate (R.typeAt v).degree.val

private theorem rotate_sameCycle {n : ℕ} (a b : Fin n) : (finRotate n).SameCycle a b := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    cases n with
    | zero => exact (show a = b by apply Fin.ext; omega).sameCycle _
    | succ n => exact isCycle_finRotate.sameCycle (by simp) (by simp)

theorem contourTurn_sameCycle (x y : R.Dart) : R.contourTurn.SameCycle x y ↔ x.1 = y.1 := by
  constructor
  · exact fun h => sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm R.Vertex))
      (j := Sigma.fst) (fun _ => rfl) h)
  · rcases x with ⟨v, a⟩
    rintro rfl
    exact semiconj_perm_sameCycle (j := Sigma.mk _) (fun _ => rfl) (rotate_sameCycle a _)

/-- The vertex index precedes the slot index when comparing numbered darts. -/
abbrev dartOrder : LinearOrder R.Dart := inferInstanceAs (LinearOrder (Lex R.Dart))

/-- Each internal wire occurs once, represented by its outgoing dart. -/
def contourPairs : List (R.Dart × R.Dart) :=
  let darts := (Finset.univ : Finset (Lex R.Dart)).filter fun x =>
    R.opposite (ofLex x) ≠ ofLex x ∧ (ofLex x).side = false
  (darts.sort (· ≤ ·)).map fun x => (ofLex x, R.opposite (ofLex x))

@[simp] theorem mem_contourPairs {x y : R.Dart} : (x,y) ∈ R.contourPairs ↔
    R.opposite x ≠ x ∧ x.side = false ∧ R.opposite x = y := by
  unfold contourPairs
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨e, ⟨hne, hside⟩, rfl, rfl⟩
    exact ⟨hne, hside, rfl⟩
  · rintro ⟨h, hd, rfl⟩
    exact ⟨toLex x, ⟨h, hd⟩, rfl, rfl⟩

/-- The retained internal wires, in deterministic record order. -/
def contourForest : List (R.Dart × R.Dart) :=
  forestEdges (SameCycle.setoid R.contourTurn) R.contourPairs

/-- The positive boundary walk crosses a retained wire and then turns at the vertex. -/
def contourPerm : Perm R.Dart := R.contourTurn * swaps R.contourForest

private theorem joins_wire {D : Type*} (s : Setoid D) (l : List (D × D)) {x y : D}
    (h : (x, y) ∈ l) : joins s l x y := by
  induction l generalizing s with
  | nil => simp at h
  | cons ab l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_joins (glue s x y) l (glue_pair s x y)
    · exact ih _ h

/-- Each component of the graph of all internal wires is a single orbit
for the contour of the retained forest, before imposing connectivity. -/
theorem contourPerm_orbits : SameCycle.setoid R.contourPerm =
    joins (SameCycle.setoid R.contourTurn) R.contourPairs := by
  let s := SameCycle.setoid R.contourTurn
  let l := R.contourPairs
  apply setoid_eq_of_card_eq
  · rw [← forestEdges_joins s l]
    exact sameCycle_joins le_rfl _
  · have hCycle := forestEdges_cycles R.contourTurn s le_rfl l
    have hCard := forestEdges_card s l
    rw [cycles_eq_card_classes, cycles_eq_card_classes] at hCycle
    change (Nat.card (Quotient (joins s l)) : ℤ) + (forestEdges s l).length =
      Nat.card (Quotient (SameCycle.setoid R.contourTurn)) at hCard
    change (Nat.card (Quotient (SameCycle.setoid R.contourPerm)) : ℤ) =
      Nat.card (Quotient (SameCycle.setoid R.contourTurn)) - (forestEdges s l).length at hCycle
    change Nat.card (Quotient (SameCycle.setoid R.contourPerm)) = Nat.card (Quotient (joins s l))
    omega

/-- The entire numbered dart set of a connected record is covered by one orbit. -/
theorem contourPerm_sameCycle (hc : R.InternallyConnected) (x y : R.Dart) :
    R.contourPerm.SameCycle x y := by
  let s := joins (SameCycle.setoid R.contourTurn) R.contourPairs
  have vertex {x y : R.Dart} (h : x.1 = y.1) : s x y :=
    le_joins _ _ ((R.contourTurn_sameCycle x y).2 h)
  have wire (e : R.Wire) : s e.val (R.opposite e.val) :=
    joins_wire _ _ ((mem_contourPairs R).2 ⟨e.property.1, e.property.2, rfl⟩)
  have adj {v w : R.Vertex} (h : (PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head).Adj v w) :
      ∃ a b : R.Dart, a.1 = v ∧ b.1 = w ∧ s a b := by
    obtain ⟨_, e, h | h⟩ := h
    · exact ⟨e.val, R.opposite e.val, h.1, h.2, wire e⟩
    · exact ⟨R.opposite e.val, e.val, h.2, h.1, s.symm (wire e)⟩
  have walk {v w : R.Vertex} (p : (PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head).Walk v w) :
      ∀ a b : R.Dart, a.1 = v → b.1 = w → s a b := by
    induction p with
    | nil => exact fun a b h h' => vertex (h.trans h'.symm)
    | cons h p ih =>
      intro a b ha hb
      obtain ⟨u,u',hu,hu',hwire⟩ := adj h
      exact s.trans (vertex (ha.trans hu.symm)) (s.trans hwire (ih u' b hu' hb))
  change SameCycle.setoid R.contourPerm x y
  rw [contourPerm_orbits]
  exact walk (hc.preconnected x.1 y.1).some x y rfl rfl

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementContourWord
section
/-! # Boundary words of numbered patch records

The positive boundary word starts at the lexicographically first stub. A closed
patch starts at its first dart, and a patch with no darts has the empty word.
Reading the fixed darts in traversal order numbers the stubs for replacement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

variable {K : ℕ} (R : PatchShape K)

/-- The positive orbit based at a dart, including singleton orbits. -/
def contourFrom (x : R.Dart) : List R.Dart :=
  if R.contourPerm x = x then [x] else R.contourPerm.toList x

theorem contourFrom_isBoundary (x : R.Dart) : IsBoundary R.contourPerm (R.contourFrom x) := by
  unfold contourFrom
  split_ifs with hx
  · refine ⟨by simp, ?_⟩
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    simpa using hx
  · refine ⟨nodup_toList _ _, ?_⟩
    intro y hy
    rw [formPerm_toList, cycleOf_apply, ite_eq_left (mem_toList_iff.mp hy).1]

@[simp] theorem contourFrom_head (x : R.Dart) : (R.contourFrom x).head? = some x := by
  unfold contourFrom
  split_ifs with h
  · rfl
  · have hx := mem_support.mpr h
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (length_toList_pos_of_mem_support _ _ hx),
      toList_getElem_zero _ _ hx]

theorem mem_contourFrom (hc : R.InternallyConnected) (x y : R.Dart) : y ∈ R.contourFrom x :=
  (R.contourFrom_isBoundary x).mem_of_sameCycle
    (List.mem_of_mem_head? (by simp)) (R.contourPerm_sameCycle hc x y)

/-- The least stub in the recorded order of vertex and slot numbers. -/
def contourAnchor (h : Nonempty R.Stub) : R.Stub :=
  letI := R.dartOrder
  Finset.univ.min' (@Finset.univ_nonempty R.Stub _ h)

theorem contourAnchor_le (h : Nonempty R.Stub) (s : R.Stub) :
    R.dartOrder.le (R.contourAnchor h).val s.val := by
  let := R.dartOrder
  exact Finset.min'_le (Finset.univ : Finset R.Stub) s (Finset.mem_univ s)

/-- Start at the least stub, or at the least dart if every dart is paired. -/
def contourWord : List R.Dart :=
  letI := R.dartOrder
  if hs : Nonempty R.Stub then R.contourFrom (R.contourAnchor hs).val
  else if hd : Nonempty R.Dart then R.contourFrom (Finset.univ.min' (@Finset.univ_nonempty _ _ hd))
  else []

theorem contourWord_isBoundary : IsBoundary R.contourPerm R.contourWord := by
  unfold contourWord
  split_ifs
  · exact R.contourFrom_isBoundary _
  · exact R.contourFrom_isBoundary _
  · exact ⟨by simp, by simp⟩

theorem mem_contourWord (hc : R.InternallyConnected) (x : R.Dart) : x ∈ R.contourWord := by
  unfold contourWord
  split_ifs with hs hd
  · exact R.mem_contourFrom hc _ _
  · exact R.mem_contourFrom hc _ _
  · exact (hd ⟨x⟩).elim

theorem contourWord_head_of_stub (h : Nonempty R.Stub) :
    R.contourWord.head? = some (R.contourAnchor h).val := by
  simpa only [contourWord, dite_eq_left h] using R.contourFrom_head (R.contourAnchor h).val

/-- Retain exactly the stubs, in the order they occur in the boundary word. -/
def contourStubWord : List R.Stub :=
  (R.contourWord.filter fun x => decide (R.opposite x = x)).attachWith _
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)

theorem contourStubWord_values : R.contourStubWord.map Subtype.val =
    R.contourWord.filter (fun x => decide (R.opposite x = x)) := by
  simp [contourStubWord]

theorem contourStubWord_nodup : R.contourStubWord.Nodup := by
  apply List.Nodup.of_map Subtype.val
  rw [R.contourStubWord_values]
  exact R.contourWord_isBoundary.nodup.filter _

theorem mem_contourStubWord (hc : R.InternallyConnected) (s : R.Stub) : s ∈ R.contourStubWord := by
  rw [contourStubWord, List.mem_attachWith, List.mem_filter]
  exact ⟨R.mem_contourWord hc _, decide_eq_true s.property⟩

def contourWordEquiv (hc : R.InternallyConnected) : Fin R.contourStubWord.length ≃ R.Stub :=
  List.Nodup.getEquivOfForallMemList _ R.contourStubWord_nodup (R.mem_contourStubWord hc)

theorem length_contourStubWord (hc : R.InternallyConnected) :
    R.contourStubWord.length = Fintype.card R.Stub := by
  simpa using Fintype.card_congr (R.contourWordEquiv hc)

/-- Number the stubs of a connected record in positive boundary order. -/
def contourStubEquiv (hc : R.InternallyConnected) : Fin (Fintype.card R.Stub) ≃ R.Stub :=
  (finCongr (R.length_contourStubWord hc).symm).trans (R.contourWordEquiv hc)

theorem contourStubWord_eq_ofFn (hc : R.InternallyConnected) :
    R.contourStubWord = List.ofFn (R.contourStubEquiv hc) :=
  (List.ofFn_get _).symm.trans (List.ofFn_congr (R.length_contourStubWord hc) _)

theorem contourWord_filter_eq_ofFn (hc : R.InternallyConnected) :
    R.contourWord.filter (fun x => decide (R.opposite x = x)) =
      List.ofFn (fun i => (R.contourStubEquiv hc i).val) := by
  rw [← R.contourStubWord_values, R.contourStubWord_eq_ofFn hc, List.map_ofFn]
  rfl

theorem contourStubEquiv_first (hc : R.InternallyConnected) (h : Nonempty R.Stub) :
    R.contourStubEquiv hc ⟨0, Fintype.card_pos_iff.mpr h⟩ = R.contourAnchor h := by
  obtain ⟨rest, he⟩ := List.head?_eq_some_iff.mp (R.contourWord_head_of_stub h)
  have hh := congrArg List.head? (R.contourWord_filter_eq_ofFn hc)
  simp only [he, List.filter_cons, (R.contourAnchor h).property, decide_true,
    ite_true, List.head?_cons] at hh
  change some _ = _ at hh
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa using Fintype.card_pos_iff.mpr h),
    List.getElem_ofFn] at hh
  exact Subtype.ext (Option.some.inj hh.symm)

/-- When the last stub is designated as the output, its predecessors are the
polygon sites, in boundary order. -/
theorem contourStubWord_eq_prefix_append_last (hc : R.InternallyConnected) {n : ℕ}
    (hcard : Fintype.card R.Stub = n + 1) :
    R.contourStubWord =
      List.ofFn (fun i : Fin n => R.contourStubEquiv hc (i.castSucc.cast hcard.symm)) ++
        [R.contourStubEquiv hc ((Fin.last n).cast hcard.symm)] := by
  rw [R.contourStubWord_eq_ofFn hc, List.ofFn_congr hcard, List.ofFn_succ', List.concat_eq_append]

/-- Removing the output stub leaves the ordered list of polygon sites. -/
theorem contourStubWord_filter_ne_last (hc : R.InternallyConnected) {n : ℕ}
    (hcard : Fintype.card R.Stub = n + 1) :
    R.contourStubWord.filter (fun s => decide (s ≠ R.contourStubEquiv hc ((Fin.last n).cast hcard.symm))) =
      List.ofFn (fun i : Fin n => R.contourStubEquiv hc (i.castSucc.cast hcard.symm)) := by
  rw [R.contourStubWord_eq_prefix_append_last hc hcard, List.filter_append]
  simp

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementContourForest
section
/-! # The forest involution of a numbered patch record

Each retained band pairs two numbered ports of an actual internal wire.
Its two ports contribute one to the drop in the number of vertex cycles.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

variable {K : ℕ} (R : PatchShape K)

private theorem opposite_sq : R.opposite * R.opposite = 1 :=
  Equiv.ext R.involutive

private theorem paired_of_mem_contourForest (ab : R.Dart × R.Dart) (h : ab ∈ R.contourForest) :
    R.opposite ab.1 = ab.2 :=
  ((R.mem_contourPairs).mp ((forestEdges_sublist _ _).subset h)).2.2

/-- The forest crosses a recorded internal wire or fixes the dart. -/
theorem contourForest_sub (x : R.Dart) :
    swaps R.contourForest x = x ∨ swaps R.contourForest x = R.opposite x :=
  PlanarSurgery.swaps_paired_sub R.opposite R.opposite_sq _ R.paired_of_mem_contourForest x

/-- The boundary port names are fixed by the forest involution. -/
@[simp] theorem contourForest_stub (x : R.Stub) : swaps R.contourForest x.val = x.val :=
  (R.contourForest_sub x.val).elim id (fun h => h.trans x.property)

/-- Crossing a retained band twice returns to the original numbered port. -/
theorem contourForest_sq : swaps R.contourForest * swaps R.contourForest = 1 :=
  PlanarSurgery.swaps_paired_sq R.opposite R.opposite_sq _ R.paired_of_mem_contourForest

/-- Every merger of two vertex cycles accounts for both ports of one retained band. -/
theorem contourForest_cycle_cost :
    2 * (cycles R.contourTurn - cycles R.contourPerm) = ((swaps R.contourForest).support.card : ℤ) := by
  have hs := PlanarSurgery.forest_support_card_of_sq R.contourTurn R.contourPairs R.contourForest_sq
  have hc := forestEdges_cycles R.contourTurn (SameCycle.setoid R.contourTurn) le_rfl R.contourPairs
  change (swaps R.contourForest).support.card = 2 * R.contourForest.length at hs
  change cycles R.contourPerm = cycles R.contourTurn - R.contourForest.length at hc
  omega

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarSurgery.PlanarReturnWord
section
/-! # The boundary word of a first-return permutation

Filter the oriented contour word to its named stubs. At every surviving
letter the next surviving letter is the first marked port reached after
a positive step. Rotating the word treats its closing gap in the same way.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarSurgery
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {D S : Type*} [DecidableEq D] [Fintype D]
    (p : Perm D) (j : S ↪ D) (hc : Covers p j)
    (read : D → Option S) (hr : Function.IsPartialInv j read)

include hr in
omit [DecidableEq D] [Fintype D] in
private theorem filter_nodup {w : List D} (hw : w.Nodup) : (w.filterMap read).Nodup :=
  hw.filterMap fun x y s hx hy => ((hr s x).mp hx).symm.trans ((hr s y).mp hy)

include hr in
/-- Along an arc ending at a marked dart, the scan stops at the first
surviving letter. The unscanned suffix closes the cyclic word. -/
private theorem firstStub_arc (s : S) (xs tail : List D)
    (h : IsBoundary p (xs ++ j s :: tail)) :
    firstStub p j hc (xs.headD (j s)) = (xs.filterMap read).headD s := by
  induction xs generalizing tail with
  | nil => simp
  | cons x xs ih =>
    rw [List.headD_cons]
    cases hx : read x with
    | some t =>
      obtain rfl := (hr t x).mp hx
      simp [hx]
    | none =>
      have hnot : x ∉ Set.range j := by
        rintro ⟨t,rfl⟩
        rw [hr.eq] at hx
        contradiction
      have step : p x = xs.headD (j s) := by
        cases xs with
        | nil => exact (h.turn x List.mem_cons_self).trans (List.formPerm_apply_head _ _ _ h.nodup)
        | cons y ys => exact (h.turn x List.mem_cons_self).trans (List.formPerm_apply_head _ _ _ h.nodup)
      have hturn : IsBoundary p (xs ++ j s :: (tail ++ [x])) := by
        simpa only [List.append_assoc, List.cons_append] using
          IsBoundary.rotate_append (l := [x]) (r := xs ++ j s :: tail) h
      rw [← firstStub_advance p j hc hnot, step, ih _ hturn]
      simp [hx]

variable [Fintype S] [DecidableEq S]

include hr in
omit [DecidableEq S] in
private theorem firstStub_after_head (s : S) (xs : List D) (h : IsBoundary p (j s :: xs)) :
    onStubs p j hc s = (xs.filterMap read).headD s := by
  rw [onStubs_apply]
  cases xs with
  | nil =>
    have hfix : p (j s) = j s := by simpa using h.turn (j s) List.mem_cons_self
    simp [hfix]
  | cons x xs =>
    have step := (h.turn (j s) List.mem_cons_self).trans (List.formPerm_apply_head _ _ _ h.nodup)
    rw [step]
    exact firstStub_arc p j hc read hr s (x::xs) []
      (IsBoundary.rotate_append (l := [j s]) (r := x::xs) h)

include hr in
/-- Reading just the named stubs gives a boundary of the first-return
permutation in the original orientation, including empty and singleton words. -/
theorem onStubs_boundary_of_read {w : List D} (h : IsBoundary p w) :
    IsBoundary (onStubs p j hc) (w.filterMap read) := by
  have hn := filter_nodup j read hr h.nodup
  refine ⟨hn, ?_⟩
  intro s hs
  obtain ⟨x,hx,hread⟩ := List.mem_filterMap.mp hs
  obtain rfl := (hr s x).mp hread
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hx
  let tail := r ++ l
  have hb : IsBoundary p (j s :: tail) :=
    IsBoundary.rotate_append (l := l) (r := j s :: r) h
  have rot : (List.filterMap read (l ++ j s :: r)) ~r (s :: tail.filterMap read) := by
    simp only [List.filterMap_append,List.filterMap_cons,hr.eq,tail]
    exact List.isRotated_append
  rw [List.formPerm_eq_of_isRotated hn rot, firstStub_after_head p j hc read hr s tail hb]
  have hnod := rot.nodup_iff.mp hn
  cases he : tail.filterMap read with
  | nil => simp
  | cons a as =>
    rw [he] at hnod
    exact (List.formPerm_apply_head _ _ _ hnod).symm

/-- Restricting an enumerated boundary along an embedding needs only its
partial inverse to read the surviving letters. -/
theorem onStubs_boundary {w : List D} (h : IsBoundary p w) :
    IsBoundary (onStubs p j hc) (w.filterMap (Function.partialInv (j : S → D))) :=
  onStubs_boundary_of_read p j hc _ j.injective.isPartialInv h

end PlanarSurgery

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CompleteMapLabelsPartition
section
/-! # Reading the canonical partition from the vertex labels

Taking the fiber of a reported patch name recovers the entire selected patch.
In particular each crossing edge is counted exactly as in the partition
inequality, including when different wires have the same pair of endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarPatch
open Finset

variable {V E : Type*} [DecidableEq V] [Fintype E]
variable (key : V ↪ ℕ) (tail head : E → V) (K : ℕ) (ε : ℝ)

/-- Membership in the union of the families of the first `N` rounds. -/
theorem mem_canonicalBlocks {R P : Finset V} {N : ℕ} :
    P ∈ canonicalBlocks key tail head K ε R N ↔ ∃ t < N,
      P ∈ roundSelected key (candidatesOn tail head K ε)
        (residual key (candidatesOn tail head K ε) R t) := by
  let C := candidatesOn tail head K ε
  have mem_union (L : List (Finset (Finset V))) :
      P ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ L, P ∈ B := by
    induction L with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [canonicalBlocks, mem_union]
  constructor
  · rintro ⟨B,hB,hP⟩
    obtain ⟨t,ht,rfl⟩ := (mem_patchRounds key C).mp hB
    exact ⟨t,ht,hP⟩
  · rintro ⟨t,ht,hP⟩
    exact ⟨_,(mem_patchRounds key C).mpr ⟨t,ht,rfl⟩,hP⟩

/-- On each block every recorded patch name is its least vertex name. -/
theorem patchName_eq_of_mem {R P : Finset V} {N : ℕ} {record : V → ℕ × ℕ}
    (h : RecordsValid key (candidatesOn tail head K ε) R N record)
    (hP : P ∈ canonicalBlocks key tail head K ε R N) {x : V} (hx : x ∈ P) :
    (record x).2 = leastName key P := by
  obtain ⟨t,_,ht⟩ := (mem_canonicalBlocks ..).mp hP
  exact congrArg Prod.snd (record_eq_of_valid key _ (fun _ _ h => ⟨(mem_candidatesOn.mp h).1,
    (mem_candidatesOn.mp h).2.1⟩) h ht hx)

omit [DecidableEq V] [Fintype E] in
private theorem exists_name_eq_leastName {P : Finset V} (hp : P.Nonempty) :
    ∃ v ∈ P, key v = leastName key P := by
  simpa [leastName, hp] using (Finset.mem_map.mp (Finset.min'_mem (P.map key) (hp.map)))

/-- Two blocks with the same reported minimum meet at that named vertex. -/
theorem eq_of_eq_leastName {blocks : Finset (Finset V)} (hd : (↑blocks : Set (Finset V)).PairwiseDisjoint id)
    {P Q : Finset V} (hP : P ∈ blocks) (hQ : Q ∈ blocks) (hp : P.Nonempty) (hq : Q.Nonempty)
    (he : leastName key P = leastName key Q) : P = Q := by
  obtain ⟨x,hx,hxn⟩ := exists_name_eq_leastName key hp
  obtain ⟨y,hy,hyn⟩ := exists_name_eq_leastName key hq
  obtain rfl : x = y := key.injective ((hxn.trans he).trans hyn.symm)
  by_contra hn
  exact Finset.disjoint_left.mp (hd hP hQ hn) hx hy

end PlanarPatch

namespace PortGraph.RootedMap

open PlanarPatch Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E) {N K : ℕ} {ε : ℝ} {c : Certificate V E}

/-- The partition specified by the label's minimum-name coordinate. -/
def patchFiber (id : V → ℕ) (v : V) : Finset V :=
  univ.filter (fun x => id x = id v)

/-- A patch-name fiber is one of the canonically selected blocks. -/
theorem CertificateChecks.patchFiber_mem (h : M.CertificateChecks N K ε c) (hc : M.HasCandidates K ε) (v : V) :
    patchFiber (fun x => (c.patch x).2) v ∈ canonicalBlocks ⟨c.name,h.tree.name_injective⟩
      M.graph.tail M.graph.head K ε univ N := by
  classical
  let key : V ↪ ℕ := ⟨c.name,h.tree.name_injective⟩
  let B := canonicalBlocks key M.graph.tail M.graph.head K ε univ N
  have hcard : Fintype.card V ≤ N := h.tree.size_root ▸ h.cap
  obtain ⟨hcov,hd,hb,-⟩ := (canonical_peeling key M.graph.tail M.graph.head K ε univ
    (fun R _ => hc R) (by simpa using hcard)).partition
  have cover (v : V) : ∃ P ∈ B, v ∈ P :=
    Finset.mem_biUnion.mp (hcov ▸ mem_univ v : v ∈ B.biUnion id)
  have name {P : Finset V} (hP : P ∈ B) {v : V} (hv : v ∈ P) : (c.patch v).2 = leastName key P :=
    patchName_eq_of_mem key M.graph.tail M.graph.head K ε h.patches hP hv
  have fiber {v : V} {P : Finset V} (hP : P ∈ B) (hv : v ∈ P) :
      patchFiber (fun x => (c.patch x).2) v = P := by
    ext x
    simp only [patchFiber, mem_filter, mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨Q,hQ,hxQ⟩ := cover x
      have he := (name hQ hxQ).symm.trans (hx.trans (name hP hv))
      exact eq_of_eq_leastName key hd hQ hP (hb Q hQ).1 (hb P hP).1 he ▸ hxQ
    · intro hx
      exact (name hP hx).trans (name hP hv).symm
  obtain ⟨P,hP,hv⟩ := cover v
  rwa [fiber hP hv]

/-- The actual name fibers are connected, have at most `K` vertices, and cut
at most `ε|V|` edge identifiers. -/
theorem CertificateChecks.partition (h : M.CertificateChecks N K ε c) (hc : M.HasCandidates K ε) :
    (∀ v, Connected M.graph.tail M.graph.head (patchFiber (fun x => (c.patch x).2) v) ∧
      (patchFiber (fun x => (c.patch x).2) v).card ≤ K) ∧
      ((univ.filter (fun e : E => (c.patch (M.graph.tail e)).2 ≠ (c.patch (M.graph.head e)).2)).card : ℝ) ≤
        ε * Fintype.card V := by
  classical
  let key : V ↪ ℕ := ⟨c.name,h.tree.name_injective⟩
  let B := canonicalBlocks key M.graph.tail M.graph.head K ε univ N
  have hcard : Fintype.card V ≤ N := h.tree.size_root ▸ h.cap
  obtain ⟨_,_,hb,hcut⟩ := (canonical_peeling key M.graph.tail M.graph.head K ε univ
    (fun R _ => hc R) (by simpa using hcard)).partition
  have name {P : Finset V} (hP : P ∈ B) {v : V} (hv : v ∈ P) : (c.patch v).2 = leastName key P :=
    patchName_eq_of_mem key M.graph.tail M.graph.head K ε h.patches hP hv
  have hfib := h.patchFiber_mem M hc
  refine ⟨fun v => (hb _ (hfib v)).2, ?_⟩
  have he : univ.filter (fun e : E => (c.patch (M.graph.tail e)).2 ≠ (c.patch (M.graph.head e)).2) =
        crossing M.graph.tail M.graph.head univ B := by
      ext e
      simp only [crossing, mem_filter, mem_univ, true_and]
      constructor
      · rintro hn ⟨P,hP,ht,hh⟩
        exact hn ((name hP ht).trans (name hP hh).symm)
      · intro hsep hsame
        exact hsep ⟨_,hfib (M.graph.tail e),mem_filter.mpr ⟨mem_univ _,rfl⟩,
          mem_filter.mpr ⟨mem_univ _,hsame.symm⟩⟩
  rw [he]
  simpa using hcut

end PortGraph.RootedMap

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0205
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarPatchRecordChecks
section
/-! # Verification of the extracted patch records -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {V E A : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {n K : ℕ} (M : RootedMap V E) (old : Fin n ↪ V)
  (z : V → A) (hn : 0 < n) (hk : n ≤ K)

/-- The wire denoted by a nonfixed outgoing dart in the old record. -/
def originalEdge (e : (ofSlots M old z hn hk).shape.Wire) : E := (actual M old e.val).1

theorem wire_darts (e : (ofSlots M old z hn hk).shape.Wire) (b : Bool) :
    actual M old ((ofSlots M old z hn hk).shape.read (.inl (e,b))) =
      (originalEdge M old z hn hk e,b) := by
  have ht : actual M old e.val = (originalEdge M old z hn hk e,false) := Prod.ext rfl e.property.2
  cases b with
  | false => exact ht
  | true => exact (actual_partner M old e.property.1).trans (congrArg cross ht)

theorem wire_incidence (e : (ofSlots M old z hn hk).shape.Wire) (b : Bool) :
    M.graph.vertex (originalEdge M old z hn hk e) b =
      old ((ofSlots M old z hn hk).toPiece.graph.vertex e b) := by
  let s := (ofSlots M old z hn hk).shape
  exact ((congrArg (fun d : E × Bool => M.graph.vertex d.1 d.2)
    (wire_darts M old z hn hk e b)).symm.trans (actual_owner M old _)).trans
    (congrArg old (s.read_internal_owner e b))

/-- Every internal wire has one record endpoint pair. This includes parallel
wires and the two differently numbered ends of a loop. -/
theorem existsUnique_wire (e : E) (ht : ∃ i, old i = M.graph.tail e)
    (hh : ∃ i, old i = M.graph.head e) :
    ∃! w, originalEdge M old z hn hk w = e := by
  obtain ⟨p,hp⟩ := (actual_range M old (e,false)).mpr ht
  obtain ⟨q,hq⟩ := (actual_range M old (e,true)).mpr hh
  have hc : actual M old q = cross (actual M old p) := by rw [hp,hq]; rfl
  have he : partner M old p ≠ p := fun h => (partner_fixed_iff M old p).1 h ⟨q,hc⟩
  refine ⟨⟨p,he,congrArg Prod.snd hp⟩,congrArg Prod.fst hp,?_⟩
  intro w hw
  exact Subtype.ext (actual_injective M old ((wire_darts M old z hn hk w false).trans
    ((congrArg (fun t => (t,false)) hw).trans hp.symm)))

/-- Read-back from the internal pair table has exactly the original oriented
edge incidences. -/
theorem exists_wire_iff (i j : Fin n) :
    (∃ w, (ofSlots M old z hn hk).toPiece.graph.tail w = i ∧
      (ofSlots M old z hn hk).toPiece.graph.head w = j) ↔
    ∃ e, M.graph.tail e = old i ∧ M.graph.head e = old j := by
  constructor
  · rintro ⟨w,rfl,rfl⟩
    exact ⟨_, wire_incidence M old z hn hk w false, wire_incidence M old z hn hk w true⟩
  · rintro ⟨e,ht,hh⟩
    obtain ⟨w,hw,_⟩ := existsUnique_wire M old z hn hk e ⟨i,ht.symm⟩ ⟨j,hh.symm⟩
    refine ⟨w,old.injective ?_,old.injective ?_⟩
    · exact (wire_incidence M old z hn hk w false).symm.trans (hw ▸ ht)
    · exact (wire_incidence M old z hn hk w true).symm.trans (hw ▸ hh)

/-- The internal graph of the record is the induced graph of the patch,
with its vertices in certified name order. -/
def inducedIso (P : Finset V) (name : V ↪ ℕ) (hn : P.Nonempty) (hk : P.card ≤ K) :
    let R := extract M z P name hn hk
    PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head ≃g
      (PlanarPatch.underlying M.graph.tail M.graph.head).induce (P : Set V) where
  toEquiv := slotOrder P name
  map_rel_iff' := by
    intro i j
    let f := slots P name
    let R := extract M z P name hn hk
    change (f i ≠ f j ∧ ∃ e, (M.graph.tail e = f i ∧ M.graph.head e = f j) ∨
      (M.graph.tail e = f j ∧ M.graph.head e = f i)) ↔
      i ≠ j ∧ ∃ w, (R.toPiece.graph.tail w = i ∧ R.toPiece.graph.head w = j) ∨
        (R.toPiece.graph.tail w = j ∧ R.toPiece.graph.head w = i)
    have hij := exists_wire_iff M f z (Finset.card_pos.mpr hn) hk i j
    have hji := exists_wire_iff M f z (Finset.card_pos.mpr hn) hk j i
    simp only [ne_eq, exists_or]
    exact Iff.and (not_congr f.injective.eq_iff) (hij.symm.or hji.symm)

theorem actual_slot (p : PatchDart (fun i => M.typeAt (old i))) :
    (M.slots _ ⟨actual M old p,rfl⟩).val = p.2.val := by
  let q := (M.num _).symm p.2
  have hslot {v w : V} (p : M.graph.Port v) (q : M.graph.Port w) (h : p.val = q.val) :
      (M.slots v p).val = (M.slots w q).val := by
    rcases p with ⟨p,rfl⟩
    rcases q with ⟨q,rfl⟩
    change p = q at h
    subst q
    rfl
  refine (hslot (⟨actual M old p,rfl⟩ : M.graph.Port _) q rfl).trans ?_
  change ((M.num _) ((M.num _).symm p.2)).val = p.2.val
  exact congrArg Fin.val ((M.num (old p.1)).apply_symm_apply p.2)

/-- An actual connected patch of a passing map, sorted by its certified
names and with one common identifier, passes every test inside its record. -/
theorem extract_valid {I : Type*} (T : MapLabelTests A) (pass : T.Pass M z)
    (P : Finset V) (hconn : PlanarPatch.Connected M.graph.tail M.graph.head P)
    (hn : P.Nonempty) (hk : P.card ≤ K) (readName : A → ℕ) (name : V ↪ ℕ)
    (hnames : ∀ v, readName (z v) = name v) (patch : A → I)
    (hpatch : ∀ v ∈ P, ∀ w ∈ P, patch (z v) = patch (z w)) :
    (extract M z P name hn hk).Valid readName patch T.vertex T.edge := by
  let f := slots P name
  let R := extract M z P name hn hk
  refine ⟨?_,?_,(inducedIso M z P name hn hk).connected_iff.mpr hconn,?_,?_,?_⟩
  · change StrictMono (fun i => readName (z (f i)))
    intro i j hij
    change readName (z (f i)) < readName (z (f j))
    rw [hnames (f i), hnames (f j)]
    exact slotOrder_strict P name hij
  · exact fun i j => hpatch _ (slotOrder P name i).property _ (slotOrder P name j).property
  · intro i j hi hj
    apply f.injective
    exact (of_decide_eq_true hi).trans (of_decide_eq_true hj).symm
  · exact fun i => pass.1 _
  · intro w
    let e := originalEdge M f z (Finset.card_pos.mpr hn) hk w
    have hd (b : Bool) := wire_darts M f z (Finset.card_pos.mpr hn) hk w b
    have hv (b : Bool) := wire_incidence M f z (Finset.card_pos.mpr hn) hk w b
    have hs (b : Bool) : (M.slots _ ⟨(e,b),rfl⟩).val = (R.shape.read (.inl (w,b))).2.val :=
      (congrArg (fun d : E × Bool => (M.slots _ ⟨d,rfl⟩).val) (hd b).symm).trans (actual_slot M f _)
    have h := pass.2 e
    change T.edge _ _ (z (f (R.toPiece.graph.tail w))) (z (f (R.toPiece.graph.head w)))
    convert h using 1
    · exact Fin.ext (hs false).symm
    · exact Fin.ext (hs true).symm
    · exact congrArg z (hv false).symm
    · exact congrArg z (hv true).symm

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarAssemblyIncidence
section
/-! # Darts of a glued ribbon graph

In occurrence coordinates each vertex rotation is computed in its own piece.
Internal wires switch their two sides in the piece. Exterior wires switch two
named stubs according to the common boundary pairing.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm

namespace PortGraph

private theorem finCongr_rotate {m n : ℕ} (h : m = n) (x : Fin m) :
    finCongr h (finRotate m x) = finRotate n (finCongr h x) := by subst n; rfl

namespace StubPairing

universe u
variable {J : Type u} {S : J → Type u} (C : StubPairing S) (P : ∀ j, OpenPiece (S j))

abbrev PieceDart (j : J) := ((P j).Edge × Bool) ⊕ S j

/-- The exterior partner of a named stub, including its destination occurrence. -/
def stubMate : Perm (Σ j, S j) := C.ends.permCongr PortGraph.cross

/-- Internal darts switch in place, exterior darts follow the boundary pairing. -/
def pairedDart : (Σ j, PieceDart P j) → Σ j, PieceDart P j
  | ⟨j,.inl q⟩ => ⟨j,.inl (PortGraph.cross q)⟩
  | ⟨j,.inr s⟩ => let t := C.stubMate ⟨j,s⟩; ⟨t.1, .inr t.2⟩

theorem dartEquiv_cross (p : C.Edge P × Bool) :
    C.dartEquiv P (PortGraph.cross p) = C.pairedDart P (C.dartEquiv P p) := by
  rcases p with ⟨e | ⟨j,e⟩, b⟩
  · let inj : (Σ j, S j) → Σ j, PieceDart P j := fun t => ⟨t.1,.inr t.2⟩
    exact congrArg inj (by simp [stubMate] :
      C.ends (PortGraph.cross (e,b)) = C.stubMate (C.ends (e,b)))
  · rfl

/-- Embed the two sides of each cut wire in the assembled set of darts. -/
def exteriorMark : C.Wire × Bool ↪ C.Edge P × Bool where
  toFun q := (.inl q.1,q.2)
  inj' := by rintro ⟨e,b⟩ ⟨e',b'⟩ h; simpa using h

/-- Embed a stub by recovering its cut wire and side through the pairing. -/
def stubMark : (Σ j, S j) ↪ C.Edge P × Bool :=
  C.ends.symm.toEmbedding.trans (C.exteriorMark P)

theorem dartEquiv_stubMark (s : Σ j, S j) :
    C.dartEquiv P (C.stubMark P s) = ⟨s.1, Sum.inr s.2⟩ := by
  obtain ⟨⟨e,b⟩,rfl⟩ := C.ends.surjective s
  change C.dartEquiv P (C.exteriorMark P (C.ends.symm (C.ends (e,b)))) = _
  rw [C.ends.symm_apply_apply]
  rfl

/-- Cross just the cut wires, fixing both sides of every internal wire. -/
def outsidePairing : Perm (C.Edge P × Bool) :=
  Function.Involutive.toPerm (fun q => match q with
    | (.inl e,b) => (.inl e,!b)
    | (.inr e,b) => (.inr e,b)) (by rintro ⟨e|e,b⟩ <;> cases b <;> rfl)

theorem outsidePairing_mark (q : C.Wire × Bool) :
    C.outsidePairing P (C.exteriorMark P q) = C.exteriorMark P (PortGraph.cross q) := rfl

theorem outsidePairing_off_mark (x : C.Edge P × Bool) (h : x ∉ Set.range (C.exteriorMark P)) :
    C.outsidePairing P x = x := by
  rcases x with ⟨e|e,b⟩
  · exact False.elim (h ⟨(e,b),rfl⟩)
  · rfl

theorem outsidePairing_apply (x : C.Edge P × Bool) :
    C.outsidePairing P x = if (C.dartEquiv P x).1 = (C.dartEquiv P (PortGraph.cross x)).1
      then x else PortGraph.cross x := by
  rcases x with ⟨e|⟨j,e⟩,b⟩
  · cases b
    · exact (ite_eq_right (C.cross e)).symm
    · exact (ite_eq_right (C.cross e).symm).symm
  · exact (ite_eq_left rfl).symm

theorem outsidePairing_support_card [Fintype J] :
    (C.outsidePairing P).support.card = Fintype.card (C.Wire × Bool) := by
  let a : C.Wire × Bool ≃ ↥(C.outsidePairing P).support :=
    { toFun := fun q => ⟨C.exteriorMark P q, mem_support.mpr (by
        rw [C.outsidePairing_mark]
        exact (C.exteriorMark P).injective.ne (by cases q with | mk e b => cases b <;> intro h; all_goals cases h))⟩
      invFun := by
        rintro ⟨⟨e|e,b⟩,h⟩
        · exact (e,b)
        · exact False.elim ((mem_support.mp h) rfl)
      left_inv := by rintro ⟨e,b⟩; rfl
      right_inv := by rintro ⟨⟨e|e,b⟩,h⟩; exact rfl; exact False.elim ((mem_support.mp h) rfl) }
  simpa only [Fintype.card_coe] using (Fintype.card_congr a).symm

/-- Apply independent permutations of the piece darts in global edge coordinates. -/
def liftPiecePerm (f : ∀ j, Perm (PieceDart P j)) : Perm (C.Edge P × Bool) :=
  (C.dartEquiv P).symm.permCongr (Equiv.sigmaCongrRight f)

theorem dartEquiv_liftPiecePerm (f : ∀ j, Perm (PieceDart P j)) (x : C.Edge P × Bool) :
    C.dartEquiv P (C.liftPiecePerm P f x) = Equiv.sigmaCongrRight f (C.dartEquiv P x) :=
  (C.dartEquiv P).apply_symm_apply _

/-- Cross the internal wires of this occurrence and fix its boundary stubs. -/
def insideMate (j : J) : Perm (PieceDart P j) := Equiv.sumCongr PortGraph.cross (Equiv.refl _)

theorem liftPiecePerm_subpairing (f : ∀ j, Perm (PieceDart P j))
    (hf : ∀ j d, f j d = d ∨ f j d = insideMate P j d) (x : C.Edge P × Bool) :
    C.liftPiecePerm P f x = x ∨ C.liftPiecePerm P f x = PortGraph.cross x := by
  let e := C.dartEquiv P
  rcases hf (e x).1 (e x).2 with h | h
  · left
    apply e.injective
    exact (C.dartEquiv_liftPiecePerm P f x).trans (congrArg (Sigma.mk _) h)
  · rcases x with ⟨a | ⟨j,a⟩,b⟩
    · exact Or.inl (e.injective ((C.dartEquiv_liftPiecePerm P f _).trans (congrArg (Sigma.mk _) h)))
    · exact Or.inr (e.injective ((C.dartEquiv_liftPiecePerm P f _).trans (congrArg (Sigma.mk _) h)))

theorem inside_disjoint_outside : (C.liftPiecePerm P (insideMate P)).Disjoint (C.outsidePairing P) := by
  rintro ⟨e|⟨j,e⟩, b⟩
  · left
    apply (C.dartEquiv P).injective
    exact C.dartEquiv_liftPiecePerm P _ _
  · exact Or.inr rfl

/-- Crossing all internal wires followed by the boundary matching gives the full edge pairing. -/
theorem inside_mul_outsidePairing :
    C.liftPiecePerm P (insideMate P) * C.outsidePairing P = PortGraph.cross := by
  apply Equiv.ext
  rintro ⟨e|⟨j,e⟩, b⟩
  all_goals
    apply (C.dartEquiv P).injective
    rw [mul_apply, dartEquiv_liftPiecePerm]
    rfl

/-- Collect the ports of a single piece at their vertices. -/
def piecePorts (j : J) : (Σ v, LocalPort P j v) ≃ PieceDart P j :=
  (Equiv.sigmaCongrRight fun v => (Equiv.subtypeSum
    (p := fun q => owner P j q = v)).symm).trans (Equiv.sigmaFiberEquiv (owner P j))

theorem dartEquiv_port (j : J) (v : (P j).Vertex) (p : (C.assemble P).Port ⟨j,v⟩) :
    C.dartEquiv P p.val = ⟨j, piecePorts P j ⟨v,C.portEquiv P j v p⟩⟩ := by
  obtain ⟨t,rfl⟩ := (C.portEquiv P j v).symm.surjective p
  rw [Equiv.apply_symm_apply]
  rcases t with x | x
  · exact (C.dartEquiv P).apply_symm_apply ⟨j,.inl x.val⟩
  · exact (C.dartEquiv P).apply_symm_apply ⟨j,.inr x.val⟩

variable [∀ j, Fintype (S j)]

abbrev PieceNumbering := ∀ j v, LocalPort P j v ≃ Fin (Fintype.card (LocalPort P j v))

/-- The permutation on a piece obtained by turning in its given port order. -/
def pieceTurn (num : PieceNumbering P) (j : J) : Perm (PieceDart P j) :=
  (piecePorts P j).permCongr (Equiv.sigmaCongrRight fun v =>
    (num j v).symm.permCongr (finRotate _))

theorem pieceTurn_port (num : PieceNumbering P) (j : J) (v : (P j).Vertex) (p : LocalPort P j v) :
    pieceTurn P num j (piecePorts P j ⟨v,p⟩) =
      piecePorts P j ⟨v, (num j v).symm (finRotate _ (num j v p))⟩ := by
  simp [pieceTurn]

variable [Fintype J]

private theorem portEquiv_successor (num : PieceNumbering P) (j : J) (v : (P j).Vertex)
    (p : (C.assemble P).Port ⟨j,v⟩) :
    C.portEquiv P j v ((C.assembleNumbering P num).successor ⟨j,v⟩ p) =
      (num j v).symm (finRotate _ (num j v (C.portEquiv P j v p))) := by
  let e := C.portEquiv P j v
  let n := num j v
  let a := finCongr (C.card_assemble_port P j v).symm
  change e (e.symm (n.symm (a.symm (finRotate _ (a (n (e p))))))) = n.symm _
  rw [e.apply_symm_apply, ← finCongr_rotate, Equiv.symm_apply_apply]

theorem dartEquiv_assemble_turn (num : PieceNumbering P) (p : C.Edge P × Bool) :
    C.dartEquiv P ((C.assembleNumbering P num).turn p) =
      Equiv.sigmaCongrRight (pieceTurn P num) (C.dartEquiv P p) := by
  suffices h : ∀ (v : Vertex P) (q : (C.assemble P).Port v),
      C.dartEquiv P ((C.assembleNumbering P num).turn q.val) =
        Equiv.sigmaCongrRight (pieceTurn P num) (C.dartEquiv P q.val) from h _ ⟨p,rfl⟩
  rintro ⟨j,v⟩ q
  rw [Numbering.turn_port, C.dartEquiv_port P j v q, C.dartEquiv_port, C.portEquiv_successor]
  exact congrArg (Sigma.mk j) (pieceTurn_port P num j v _).symm

omit [∀ j, Fintype (S j)]

/-- Rotate each vertex after switching along the edges of a local forest. -/
def turnAfterForest (num : (C.assemble P).Numbering) (f : ∀ j, Perm (PieceDart P j)) :
    Perm (C.Edge P × Bool) :=
  num.turn * (C.dartEquiv P).symm.permCongr (Equiv.sigmaCongrRight f)

theorem dartEquiv_turnAfterForest (num : (C.assemble P).Numbering)
    (t f : ∀ j, Perm (PieceDart P j))
    (ht : ∀ p, C.dartEquiv P (num.turn p) = Equiv.sigmaCongrRight t (C.dartEquiv P p))
    (p : C.Edge P × Bool) :
    C.dartEquiv P (C.turnAfterForest P num f p) =
      Equiv.sigmaCongrRight (fun j => t j * f j) (C.dartEquiv P p) := by
  simp only [turnAfterForest, mul_apply, ht, permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rfl

theorem card_vertices : Fintype.card (Vertex P) = ∑ j, Fintype.card (P j).Vertex :=
  Fintype.card_sigma

theorem card_edges : Fintype.card (C.Edge P) = Fintype.card C.Wire + ∑ j, Fintype.card (P j).Edge := by
  simp [Edge, Fintype.card_sigma]

section OccurrenceCycles

open HyperbolicObstruction.PictureSwitch

variable {D I : Type*} {L : I → Type*}
    (e : D ≃ Σ i, L i) (g : Perm D) (p : ∀ i, Perm (L i))
    (h : ∀ d, e (g d) = Equiv.sigmaCongrRight p (e d))

include h

/-- An assembled orbit is classified by its occurrence and its local orbit. -/
theorem sameCycle_iff_pieceClass (x y : D) :
    g.SameCycle x y ↔ (⟨(e x).1,Quotient.mk _ (e x).2⟩ : Σ i, VertexClasses (p i)) =
      ⟨(e y).1,Quotient.mk _ (e y).2⟩ := by
  let c : (Σ i, L i) → Σ i, VertexClasses (p i) := fun d => ⟨d.1, Quotient.mk _ d.2⟩
  constructor
  · intro hh
    apply sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (Σ i, VertexClasses (p i))))
      (j := fun d => c (e d)) ?_ hh)
    intro d
    rw [h]
    exact congrArg (Sigma.mk (e d).1) (Quotient.sound (SameCycle.rfl (f := p (e d).1)).apply_left)
  · have lift (i : I) (z : L i) : e.symm ⟨i,p i z⟩ = g (e.symm ⟨i,z⟩) := by
      apply e.injective
      simp only [h,Equiv.apply_symm_apply]
      rfl
    obtain ⟨⟨a,x⟩,rfl⟩ := e.symm.surjective x
    obtain ⟨⟨b,y⟩,rfl⟩ := e.symm.surjective y
    change c (e (e.symm ⟨a,x⟩)) = c (e (e.symm ⟨b,y⟩)) → _
    rw [e.apply_symm_apply, e.apply_symm_apply]
    intro he
    obtain rfl : a = b := congrArg Sigma.fst he
    exact semiconj_perm_sameCycle (j := fun z => e.symm ⟨a,z⟩) (lift a)
      (Quotient.exact (Sigma.mk.inj_iff.mp he).2.eq)

/-- When every local contour has a single orbit, two darts lie on the same
assembled contour precisely when their occurrences coincide. -/
theorem sameCycle_iff_piece (hc : ∀ i (x y : L i), (p i).SameCycle x y) (x y : D) :
    g.SameCycle x y ↔ (e x).1 = (e y).1 := by
  rw [sameCycle_iff_pieceClass e g p h]
  refine ⟨congrArg Sigma.fst, ?_⟩
  generalize e x = a; generalize e y = b
  rcases a with ⟨a,x⟩
  rcases b with ⟨b,y⟩
  rintro rfl
  exact congrArg (Sigma.mk a) (Quotient.sound (hc a x y))

variable [Fintype D] [Fintype I] [∀ i, Fintype (L i)] [DecidableEq D] [∀ i, DecidableEq (L i)]

/-- The assembly cycle count is additive over its occurrence permutations. -/
theorem cycles_of_piecePerm : cycles g = ∑ i, cycles (p i) := by
  let (i : I) := Fintype.ofFinite (VertexClasses (p i))
  let c : D → Σ i, VertexClasses (p i) := fun x => ⟨(e x).1, Quotient.mk _ (e x).2⟩
  have hs : Function.Surjective c := by
    rintro ⟨i,q⟩
    obtain ⟨d,rfl⟩ := Quotient.exists_rep q
    let cls : (Σ i, L i) → Σ i, VertexClasses (p i) := fun z => ⟨z.1, Quotient.mk _ z.2⟩
    exact ⟨e.symm ⟨i,d⟩, congrArg cls (e.apply_symm_apply _)⟩
  rw [cycles_of_classifier g c (sameCycle_iff_pieceClass e g p h) hs, Fintype.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cycles_eq_card_classes,Nat.card_eq_fintype_card]

/-- The support consists exactly of the moved darts in each piece. -/
theorem support_card_of_piecePerm : g.support.card = ∑ i, (p i).support.card := by
  let forget : (Σ i, ↥(p i).support) → Σ i, L i := fun z => ⟨z.1,z.2.val⟩
  have inj : Function.Injective forget := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    obtain rfl : i = j := congrArg Sigma.fst he
    exact congrArg (Sigma.mk i) (Subtype.ext (Sigma.mk.inj_iff.mp he).2.eq)
  let a : ↥g.support ≃ Σ i, ↥(p i).support :=
    { toFun := fun ⟨d,hd⟩ => ⟨(e d).1, (e d).2, mem_support.mpr fun hh =>
        mem_support.mp hd (e.injective ((h d).trans (congrArg (Sigma.mk _) hh)))⟩
      invFun := fun ⟨i,d⟩ => ⟨e.symm ⟨i,d.val⟩, mem_support.mpr fun he =>
        mem_support.mp d.property (by
          have ht := (h (e.symm ⟨i,d.val⟩)).symm.trans (congrArg e he)
          simp only [Equiv.apply_symm_apply] at ht
          exact (Sigma.mk.inj_iff.mp ht).2.eq)⟩
      left_inv := fun d => Subtype.ext (e.symm_apply_apply d.val)
      right_inv := by
        rintro ⟨i,⟨d,hd⟩⟩
        exact inj (e.apply_symm_apply _) }
  simpa only [Fintype.card_coe, Fintype.card_sigma] using Fintype.card_congr a

end OccurrenceCycles

end StubPairing

namespace PatchRecord

variable {J A : Type} {K : ℕ} (R : J → PatchRecord K A)
  (C : StubPairing (fun j => (R j).shape.Stub))

/-- The old records rotate by the successor in each recorded list of slots. -/
def recordTurn (j : J) : Perm (StubPairing.PieceDart (pieces R) j) :=
  (R j).shape.endEquiv.symm.permCongr (Equiv.sigmaCongrRight fun _ => finRotate _)

private theorem namedDarts_port (v : vertices R) (p : (graph R C).Port v) :
    namedDarts R C p.val = ⟨v, slotEquiv R C v p⟩ := by
  obtain ⟨w,i⟩ := v
  have ho := (namedDarts_owner R C p.val).trans p.property
  have hv := slotEquiv_val R C p
  generalize namedDarts R C p.val = q at ho hv ⊢
  obtain ⟨q,k⟩ := q
  obtain rfl : q = ⟨w,i⟩ := ho
  exact congrArg (Sigma.mk _) (Fin.ext hv.symm)

variable [Fintype J] (r : vertices R) (hc : (graph R C).ConnectedFrom r)

theorem namedDarts_asMap_turn (p : C.Edge (pieces R) × Bool) :
    namedDarts R C ((asMap R C r hc).num.turn p) =
      Equiv.sigmaCongrRight (fun _ => finRotate _) (namedDarts R C p) := by
  let M := asMap R C r hc
  suffices h : ∀ v (q : (graph R C).Port v), namedDarts R C (M.num.turn q.val) =
      Equiv.sigmaCongrRight (fun _ => finRotate _) (namedDarts R C q.val) from h _ ⟨p,rfl⟩
  intro v q
  rw [M.num.turn_port q, namedDarts_port R C v q, namedDarts_port R C v (M.num.successor v q)]
  apply congrArg (Sigma.mk v)
  have deg : ((R v.1).shape.typeAt v.2).degree.val = Fintype.card ((graph R C).Port v) := by
    rw [Fintype.card_congr (slotEquiv R C v), Fintype.card_fin]
  let e := slotEquiv R C v
  let a := finCongr deg
  change e (e.symm (a.symm (finRotate _ (a (e q))))) = _
  rw [e.apply_symm_apply, ← finCongr_rotate, Equiv.symm_apply_apply]

/-- In occurrence coordinates the old map turns entirely inside its record. -/
theorem dartEquiv_asMap_turn (p : C.Edge (pieces R) × Bool) :
    C.dartEquiv (pieces R) ((asMap R C r hc).num.turn p) =
      Equiv.sigmaCongrRight (recordTurn R) (C.dartEquiv (pieces R) p) := by
  let e := C.dartEquiv (pieces R)
  let n := namedDarts R C
  apply (e.symm.trans n).injective
  change n (e.symm (e _)) = n (e.symm _)
  rw [e.symm_apply_apply, namedDarts_asMap_turn]
  change _ = ((e.symm.trans n) (Equiv.sigmaCongrRight (recordTurn R) (e p)))
  suffices h : ∀ d, Equiv.sigmaCongrRight (fun _ => finRotate _) ((e.symm.trans n) d) =
      (e.symm.trans n) (Equiv.sigmaCongrRight (recordTurn R) d) by
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using h (e p)
  rintro ⟨j,d⟩
  dsimp only [e, n, namedDarts, Equiv.trans_apply]
  simp only [Equiv.apply_symm_apply]
  change (⟨⟨j,((R j).shape.endEquiv d).1⟩, finRotate _ ((R j).shape.endEquiv d).2⟩ :
      Σ v : vertices R, Fin ((R v.1).shape.typeAt v.2).degree.val) =
    ⟨⟨j, ((R j).shape.endEquiv (recordTurn R j d)).1⟩, ((R j).shape.endEquiv (recordTurn R j d)).2⟩
  have ht : (R j).shape.endEquiv (recordTurn R j d) = Equiv.sigmaCongrRight
      (fun _ => finRotate _) ((R j).shape.endEquiv d) := (R j).shape.endEquiv.apply_symm_apply _
  rw [ht]
  rfl

end PatchRecord
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarAssemblyReturn
section
/-! # Reading each patch's stub order in the glued map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.StubPairing

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch PlanarSurgery

universe u
variable {J : Type u} {S : J → Type u} (P : ∀ i, OpenPiece (S i)) [∀ i, Fintype (S i)]

/-- Local rotations and the selected spanning tree. The final two conditions
say that the selected bands merge the incident vertex disks into one disk. -/
structure PieceDiskData where
  turn : ∀ i, Perm (PieceDart P i)
  forest : ∀ i, Perm (PieceDart P i)
  subpair : ∀ i x, forest i x = x ∨ forest i x = insideMate P i x
  oneBoundary : ∀ i x y, (turn i * forest i).SameCycle x y
  cost : ∀ i, 2 * (cycles (turn i) - cycles (turn i * forest i)) = ((forest i).support.card : ℤ)

variable (C : StubPairing S) [Fintype J]

omit [Fintype J] in
theorem localCover (A : PieceDiskData P) (live : ∀ i, Nonempty (S i)) (i : J) :
    Covers (A.turn i * A.forest i) (Function.Embedding.inr : S i ↪ PieceDart P i) :=
  fun x => ⟨(live i).some, A.oneBoundary i x _⟩

/-- Return at a named stub inside its record or its replacement tree. -/
def PieceDiskData.stubTurn (A : PieceDiskData P) (live : ∀ i, Nonempty (S i)) (i : J) : Perm (S i) :=
  onStubs _ _ (localCover P A live i)

variable (num : (C.assemble P).Numbering) (A : PieceDiskData P)
  (hturn : ∀ x, C.dartEquiv P (num.turn x) = Equiv.sigmaCongrRight A.turn (C.dartEquiv P x))
  (live : ∀ i, Nonempty (S i))

private def pieceIn (i : J) (x : PieceDart P i) := (C.dartEquiv P).symm ⟨i,x⟩

include hturn in
private theorem pieceIn_turn (i : J) (x : PieceDart P i) :
    pieceIn P C i ((A.turn i * A.forest i) x) = C.turnAfterForest P num A.forest (pieceIn P C i x) := by
  apply (C.dartEquiv P).injective
  rw [C.dartEquiv_turnAfterForest P num A.turn A.forest hturn]
  simp only [pieceIn, Equiv.apply_symm_apply]
  rfl

omit [∀ i, Fintype (S i)] [Fintype J] in
private theorem pieceIn_mark (i : J) (s : S i) :
    pieceIn P C i (.inr s) = C.stubMark P ⟨i,s⟩ := by
  apply (C.dartEquiv P).injective
  rw [C.dartEquiv_stubMark]
  exact (C.dartEquiv P).apply_symm_apply _

omit [∀ i, Fintype (S i)] [Fintype J] in
private theorem pieceIn_reflect (i : J) (x : PieceDart P i)
    (h : pieceIn P C i x ∈ Set.range (C.stubMark P)) :
    x ∈ Set.range (Function.Embedding.inr : S i ↪ PieceDart P i) := by
  obtain ⟨⟨k,t⟩,h⟩ := h
  have hh := congrArg (C.dartEquiv P) h
  rw [C.dartEquiv_stubMark] at hh
  change (⟨k,.inr t⟩ : Σ i, PieceDart P i) = C.dartEquiv P ((C.dartEquiv P).symm ⟨i,x⟩) at hh
  rw [Equiv.apply_symm_apply] at hh
  cases hh
  exact ⟨_,rfl⟩

include hturn live in
theorem assembledCover : Covers (C.turnAfterForest P num A.forest) (C.stubMark P) := by
  intro x
  obtain ⟨⟨i,z⟩,rfl⟩ := (C.dartEquiv P).symm.surjective x
  let s := (live i).some
  refine ⟨⟨i,s⟩, ?_⟩
  rw [← pieceIn_mark]
  exact semiconj_perm_sameCycle (pieceIn_turn P C num A hturn i) (A.oneBoundary i z (.inr s))

include hturn in
theorem assembled_onStubs :
    onStubs _ _ (assembledCover P C num A hturn live) = Equiv.sigmaCongrRight (A.stubTurn P live) := by
  apply Equiv.ext
  rintro ⟨i,s⟩
  exact onStubs_map _ _ _ _ (localCover P A live i) (assembledCover P C num A hturn live)
    (pieceIn P C i) (Sigma.mk i) (pieceIn_turn P C num A hturn i)
    (pieceIn_mark P C i) (pieceIn_reflect P C i) s

include hturn in
/-- Once interpatch edges are restored, the entire face count is computed on
the common set of stubs, by alternating their pairing with the local rotations. -/
theorem closedFaceCount :
    cycles (C.turnAfterForest P num A.forest * C.outsidePairing P) =
      cycles (Equiv.sigmaCongrRight (A.stubTurn P live) * C.stubMate) := by
  let p := C.turnAfterForest P num A.forest
  have hc := assembledCover P C num A hturn live
  rw [← assembled_onStubs P C num A hturn live]
  apply cycles_close p (C.stubMark P) hc C.stubMate (p * C.outsidePairing P)
  · intro s
    apply congrArg p
    change C.outsidePairing P (C.exteriorMark P (C.ends.symm s)) =
      C.exteriorMark P (C.ends.symm (C.stubMate s))
    rw [C.outsidePairing_mark]
    simp [stubMate]
  · intro x hx
    change p (C.outsidePairing P x) = p x
    apply congrArg p
    apply C.outsidePairing_off_mark
    rintro ⟨q,rfl⟩
    exact hx ⟨C.ends q, by simp [stubMark]⟩

end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarAssemblyForest
section
/-! # Euler counts for an assembly of patch forests

A turn and a forest step preserve the occurrence coordinate. Their cycle
counts and the number of moved forest darts therefore sum over the pieces.
Each connected disk contour has one cycle in its occurrence.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.StubPairing

universe u
variable {J : Type u} {S : J → Type u} [Fintype J] [∀ i, Fintype (S i)]
    (C : StubPairing S) (P : ∀ i, OpenPiece (S i))
    (num : (C.assemble P).Numbering) (t f : ∀ i, Perm (PieceDart P i))
    (ht : ∀ x, C.dartEquiv P (num.turn x) = Equiv.sigmaCongrRight t (C.dartEquiv P x))

include ht in
/-- Each local tree contraction decreases its vertex count once per band.
The global forest accounts for exactly that many pairs of moved darts. -/
theorem assembly_forest_cost
    (hcost : ∀ i, 2 * (cycles (t i) - cycles (t i * f i)) = ((f i).support.card : ℤ)) :
    2 * (cycles num.turn - cycles (num.turn * C.liftPiecePerm P f)) =
      ((C.liftPiecePerm P f).support.card : ℤ) := by
  have h₁ : cycles num.turn = ∑ i, cycles (t i) := by
    simpa only [cycles_eq_card_classes] using cycles_of_piecePerm (C.dartEquiv P) num.turn t ht
  have h₂ : cycles (num.turn * C.liftPiecePerm P f) = ∑ i, cycles (t i * f i) := by
    simpa only [cycles_eq_card_classes] using cycles_of_piecePerm (C.dartEquiv P)
      (num.turn * C.liftPiecePerm P f) _ (C.dartEquiv_turnAfterForest P num t f ht)
  have h₃ : (C.liftPiecePerm P f).support.card = ∑ i, (f i).support.card := by
    convert! support_card_of_piecePerm (C.dartEquiv P) (C.liftPiecePerm P f) f
      (C.dartEquiv_liftPiecePerm P f) using 1
  rw [h₁,h₂,h₃,Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hcost i

variable (orbit : ∀ i (a b : PieceDart P i), (t i * f i).SameCycle a b)

include ht orbit in
omit [∀ i, Fintype (S i)] in
/-- The cycles after the forest step are exactly the occurrence fibers. -/
theorem assembly_forest_orbit (x y : C.Edge P × Bool) :
    (num.turn * C.liftPiecePerm P f).SameCycle x y ↔ (C.dartEquiv P x).1 = (C.dartEquiv P y).1 :=
  sameCycle_iff_piece (C.dartEquiv P) _ _ (C.dartEquiv_turnAfterForest P num t f ht) orbit x y

include ht orbit in
omit [∀ i, Fintype (S i)] in
/-- When every occurrence has a stub, no occurrence disappears from the
count of disk contours. -/
theorem assembly_forest_cycles (stubs : ∀ i, Nonempty (S i)) :
    cycles (num.turn * C.liftPiecePerm P f) = Fintype.card J := by
  apply cycles_of_classifier _ (fun x => (C.dartEquiv P x).1) (C.assembly_forest_orbit P num t f ht orbit)
  intro i
  exact ⟨C.stubMark P ⟨i,(stubs i).some⟩, congrArg Sigma.fst (C.dartEquiv_stubMark P _)⟩

include ht orbit in
/-- Euler's equation for a spherical assembly with the selected internal
forest and the original pairing of exterior stubs. -/
theorem assembly_forest_euler
    (sub : ∀ i d, f i d = d ∨ f i d = insideMate P i d)
    (hcost : ∀ i, 2 * (cycles (t i) - cycles (t i*f i)) = ((f i).support.card : ℤ))
    (hs : num.rotation.picture.GenusZero) :
    cycles (num.turn * C.liftPiecePerm P f) +
      cycles ((num.turn * C.liftPiecePerm P f) * C.outsidePairing P) -
      ((C.outsidePairing P).support.card : ℤ)/2 =
      2 * (Nat.card (Quotient num.rotation.picture.components) : ℤ) := by
  let M := num.rotation.picture
  have hv : M.vertex = num.turn := num.rotation.picture_vertex
  have cost := C.assembly_forest_cost P num t f ht hcost
  rw [← hv] at cost ⊢
  apply PlanarSurgery.forest_euler_of_fibers M (fun x => (C.dartEquiv P x).1)
    (C.liftPiecePerm P f) (C.outsidePairing P) (C.liftPiecePerm_subpairing P f sub) _ _
    (C.outsidePairing_apply P) _ (by omega) hs
  · intro x
    rw [hv,ht]
    rfl
  · intro x
    rw [C.dartEquiv_liftPiecePerm]
    rfl
  · rw [hv]
    exact C.assembly_forest_orbit P num t f ht orbit

include ht in
/-- When the pieces themselves are trees, the equality on contours is
equivalent to sphericity of the glued numbered map. -/
theorem assembly_inside_euler_iff
    (hcost : ∀ i, 2 * (cycles (t i) - cycles (t i * insideMate P i)) = ((insideMate P i).support.card : ℤ)) :
    (cycles (num.turn * C.liftPiecePerm P (insideMate P)) +
      cycles ((num.turn * C.liftPiecePerm P (insideMate P)) * C.outsidePairing P) -
      ((C.outsidePairing P).support.card : ℤ)/2 =
      2 * (Nat.card (Quotient num.rotation.picture.components) : ℤ)) ↔ num.rotation.picture.GenusZero := by
  let M := num.rotation.picture
  have hv : M.vertex = num.turn := num.rotation.picture_vertex
  have cost := C.assembly_forest_cost P num t (insideMate P) ht hcost
  rw [← hv] at cost ⊢
  apply PlanarSurgery.forest_euler_iff_of_full M _ _
    (C.liftPiecePerm_subpairing P _ fun _ _ => Or.inr rfl) _ (C.inside_mul_outsidePairing P) (by omega)
  rintro ⟨e | e,b⟩
  · left
    apply (C.dartEquiv P).injective
    rw [C.dartEquiv_liftPiecePerm]
    rfl
  · exact Or.inr rfl

end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentVertexCycles
section
/-! # Vertex cycles and internal darts of a trivalent replacement tree -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch
namespace PlanarPatch.TrivalentTree

variable {K V : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)

private theorem positivePosition_sameCycle (x y : Option Bool) :
    positivePosition.SameCycle x y := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

/-- The three positions at a branch form exactly one vertex cycle. -/
theorem cycles_positiveTurn (h : [] ∈ t.branchAddresses) :
    cycles (t.positiveTurn h) = Fintype.card t.Role := by
  let e := (t.treeEndEquiv h).trans (sigmaEquivProd t.Role (Option Bool)).symm
  have turn (a : t.TreeEnd) :
      e (t.positiveTurn h a) = Equiv.sigmaCongrRight (fun _ : t.Role => positivePosition) (e a) := by
    simp only [e, positiveTurn, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  apply cycles_of_classifier _ (fun a => (e a).1)
    (PortGraph.StubPairing.sameCycle_iff_piece e _ _ turn (fun _ => positivePosition_sameCycle))
  exact fun v => ⟨e.symm ⟨v,none⟩, congrArg Sigma.fst (e.apply_symm_apply _)⟩

/-- Each internal wire contributes both its darts to the support; every stub is fixed. -/
theorem internalPairing_support_card :
    t.internalPairing.support.card = 2 * Fintype.card t.InternalWire := by
  have hs : t.internalPairing.support =
      Finset.univ.map (Function.Embedding.inl : t.InternalWire × Bool ↪ t.TreeEnd) := by
    ext e
    rcases e with ⟨w, _ | _⟩ | s <;> simp [internalPairing, mem_support, Finset.mem_map]
  rw [hs, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarSingleOccurrence
section
/-! # Sphericity of a single replacement disk

There are no exterior wires when the assembly has just one occurrence. Its
tree contour is both the contracted vertex and its only face if any darts
exist. With no darts all terms of the picture Euler equation vanish.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.StubPairing

universe u
variable {J : Type u} {S : J → Type u} [Fintype J] [∀ i, Fintype (S i)]

theorem singleOccurrence_spherical [Subsingleton J] (C : StubPairing S) (P : ∀ i, OpenPiece (S i))
    (num : (C.assemble P).Numbering) (A : PieceDiskData P)
    (ht : ∀ x, C.dartEquiv P (num.turn x) = Equiv.sigmaCongrRight A.turn (C.dartEquiv P x))
    (r : Vertex P) (hc : (C.assemble P).ConnectedFrom r) (full : A.forest = insideMate P) :
    num.rotation.picture.GenusZero := by
  cases isEmpty_or_nonempty (C.Edge P) with
  | inl h => simp [PictureMap.GenusZero, PictureMap.euler, cycles_eq_card_classes]
  | inr h =>
    have hout : C.outsidePairing P = 1 := by
      apply Equiv.ext
      intro x
      exact (C.outsidePairing_apply P x).trans (ite_eq_left (Subsingleton.elim _ _))
    have orbits := C.assembly_forest_orbit P num A.turn A.forest ht A.oneBoundary
    rw [full] at orbits
    let p := num.turn * C.liftPiecePerm P (insideMate P)
    have horbit (x y : C.Edge P × Bool) : p.SameCycle x y := (orbits x y).mpr (Subsingleton.elim _ _)
    have hcycles : cycles p = 1 := by
      simpa only [Fintype.card_unit, Nat.cast_one] using cycles_of_classifier p (fun _ => ())
        (fun x y => ⟨fun _ => rfl, fun _ => horbit x y⟩) (fun _ => ⟨(h.some,false),rfl⟩)
    have hcomponent := num.rotation.picture_component_card (PlanarPatch.underlying_connected_of_connectedFrom _ _ hc)
    apply (C.assembly_inside_euler_iff P num A.turn ht (full ▸ A.cost)).mp
    change cycles p + cycles (p * C.outsidePairing P) - _ = _
    rw [hout, mul_one, hcycles, hcomponent]
    simp

end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarAssemblySpherical
section
/-! # Sphericity of a replacement glued along the same external wires

On the common stub set the vertex count is the number of occurrences, every
external wire contributes one edge, and the face permutation crosses a wire
then takes the next stub on the local tree boundary. Equality of those cyclic
orders identifies the Euler count of the two assembled numbered maps.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.StubPairing

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch PlanarSurgery

universe u
variable {J : Type u} {S : J → Type u} [Fintype J] [∀ i, Fintype (S i)]
    (C : StubPairing S) (P Q : ∀ i, OpenPiece (S i))
    (n : (C.assemble P).Numbering) (m : (C.assemble Q).Numbering)
    (A : PieceDiskData P) (B : PieceDiskData Q)
    (ht : ∀ x, C.dartEquiv P (n.turn x) = Equiv.sigmaCongrRight A.turn (C.dartEquiv P x))
    (hu : ∀ x, C.dartEquiv Q (m.turn x) = Equiv.sigmaCongrRight B.turn (C.dartEquiv Q x))

omit [∀ i, Fintype (S i)] in
/-- The component of every nonempty connected numbered assembly is intrinsic
to the incidence graph. -/
private theorem one_component [Nonempty C.Wire] (r : Vertex P) (h : (C.assemble P).ConnectedFrom r) :
    Nat.card (Quotient n.rotation.picture.components) = 1 := by
  let : Nonempty (C.Edge P) := ⟨Sum.inl (Classical.arbitrary C.Wire)⟩
  exact n.rotation.picture_component_card (PlanarPatch.underlying_connected_of_connectedFrom _ r h)

include ht hu in
theorem spherical_replacement_of_live (live : ∀ i, Nonempty (S i)) (r : Vertex P) (s : Vertex Q)
    (hr : (C.assemble P).ConnectedFrom r) (hs : (C.assemble Q).ConnectedFrom s)
    (full : B.forest = insideMate Q)
    (matchTurn : ∀ i, A.stubTurn P live i = B.stubTurn Q live i)
    (hG : n.rotation.picture.GenusZero) : m.rotation.picture.GenusZero := by
  let : Nonempty C.Wire := ⟨(C.ends.symm ⟨r.1,(live r.1).some⟩).1⟩
  have old := C.assembly_forest_euler P n A.turn A.forest ht A.oneBoundary A.subpair A.cost hG
  have c₁ := C.assembly_forest_cycles P n A.turn A.forest ht A.oneBoundary live
  have c₂ := C.assembly_forest_cycles Q m B.turn B.forest hu B.oneBoundary live
  have f₁ := closedFaceCount P C n A ht live
  have f₂ := closedFaceCount Q C m B hu live
  have ho := C.one_component P n r hr
  have hn := C.one_component Q m s hs
  have cost := B.cost
  rw [full] at cost
  apply (C.assembly_inside_euler_iff Q m B.turn hu cost).mp
  rw [← full, c₂, C.outsidePairing_support_card, hn]
  rw [c₁, C.outsidePairing_support_card, ho] at old
  change _ + cycles (C.turnAfterForest P n A.forest * C.outsidePairing P) - _ = _ at old
  change _ + cycles (C.turnAfterForest Q m B.forest * C.outsidePairing Q) - _ = _
  rw [f₁, funext matchTurn] at old
  rwa [f₂]

include ht hu in
/-- Replacing every connected patch by a disk tree with the specified cyclic
stub order preserves sphericity of the assembled map, including zero stubs. -/
theorem spherical_replacement (r : Vertex P) (s : Vertex Q)
    (hr : (C.assemble P).ConnectedFrom r) (hs : (C.assemble Q).ConnectedFrom s)
    (represented : ∀ i, Nonempty (P i).Vertex) (full : B.forest = insideMate Q)
    (matchTurn : ∀ (live : ∀ i, Nonempty (S i)) i, A.stubTurn P live i = B.stubTurn Q live i)
    (hG : n.rotation.picture.GenusZero) : m.rotation.picture.GenusZero := by
  cases subsingleton_or_nontrivial J with
  | inl h => exact C.singleOccurrence_spherical Q m B hu s hs full
  | inr h =>
    have live := C.nonempty_stub (C.occurrence_connected P hr represented)
    exact C.spherical_replacement_of_live P Q n m A B ht hu live r s hr hs full (matchTurn live) hG

end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabels
section
/-! # The unique, logarithmic-size local certificate for spherical maps

This is the map-labels lemma of the sharp planar restriction paper. The
vertex and edge predicates are fixed for the entire sum over maps. The
port positions at the two ends retain both incidences of a loop.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarCertSize PlanarPatch

universe u v

/-- Full certificate alphabet at cap `N` and patch-size cutoff `K`. -/
abbrev Label (N K : ℕ) := PortView (BaseAlphabet N) (2*K+2)

/-- The common predicate on a full view. -/
def viewTest {N : ℕ} (K : ℕ) (ε : ℝ) (z : Label N K) : Prop :=
  starTest (PortView.shorten (show 1 ≤ 2*K+2 by omega) z) ∧ patchValid K ε z

/-- The vertex predicate sees only the type and label. The edge predicate
sees the two endpoint slots and labels. -/
def tests (N K : ℕ) (ε : ℝ) : MapLabelTests (Label N K) :=
  MapLabelTests.views (2*K+1) (viewTest K ε)

def vertexName {N K : ℕ} (z : Label N K) : ℕ := vertexVal z.1 .preorderName
def patchName {N K : ℕ} (z : Label N K) : ℕ := vertexVal z.1 .patchName

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E) {N K : ℕ} {ε : ℝ}

/-- A passing label assignment is exactly the full encoding of a checked
certificate. This correspondence includes all padding and suffix fields. -/
theorem pass_iff_encode (hN : 1 ≤ N) (z : V → Label N K) :
    (tests N K ε).Pass M z ↔ ∃ c : RootedMap.Certificate V E, ∃ h : M.CertificateChecks N K ε c,
      z = PortView.actual M.slots (M.encodeBase hN h) (2*K+2) := by
  rw [tests, MapLabelTests.pass_views_iff]
  constructor
  · rintro ⟨hz,hv⟩
    let b := fun v => (z v).1
    have he : z = PortView.actual M.slots b (2*K+2) := hz
    have ht : TypesAgree M b := fun v => (hv v).2
    have hs (v : V) : starTest (PortView.actual M.slots b 1 v) := by
      have h := (hv v).1.1
      rw [he, PortView.shorten_actual] at h
      exact h
    obtain ⟨hn,hcheck⟩ := unpack_checked M b ht hs
    have hp := (patchValid_actual_iff M b hn.name_injective K ε).mp
      (fun v => he ▸ (hv v).1.2)
    have hc := hcheck K ε hp
    exact ⟨unpack M b, hc, by rw [encode_unpack_eq M b hN ht hs hc]; exact he⟩
  · rintro ⟨c,h,rfl⟩
    let b := M.encodeBase hN h
    have hp := (patchValid_actual_iff M b h.tree.name_injective K ε).mpr h.patches
    refine ⟨rfl,fun v => ⟨⟨?_,hp v⟩,rfl,rfl⟩⟩
    change starTest (PortView.shorten _ (PortView.actual M.slots b (2*K+2) v))
    rw [PortView.shorten_actual]
    exact encode_starTest M hN h v

/-- The patch identifier and vertex name are visible at the center of every view. -/
theorem pass_partition (hN : 1 ≤ N) (z : V → Label N K) (hz : (tests N K ε).Pass M z)
    (hcand : M.HasCandidates K ε) :
    Function.Injective (fun v => vertexName (z v)) ∧
    (∀ v, Connected M.graph.tail M.graph.head (RootedMap.patchFiber (fun x => patchName (z x)) v) ∧
      (RootedMap.patchFiber (fun x => patchName (z x)) v).card ≤ K) ∧
    ((Finset.univ.filter (fun e : E => patchName (z (M.graph.tail e)) ≠
        patchName (z (M.graph.head e)))).card : ℝ) ≤ ε * Fintype.card V := by
  obtain ⟨c,h,rfl⟩ := (pass_iff_encode M hN z).mp hz
  exact ⟨h.tree.name_injective, h.partition M hcand⟩

variable [DecidableEq E]

/-- A passing label forces the vertex cap and the exact genus-zero condition. -/
theorem pass_member (hN : 1 ≤ N) (z : V → Label N K) (hz : (tests N K ε).Pass M z) :
    Fintype.card V ≤ N ∧ M.Spherical := by
  obtain ⟨_,h,_⟩ := (pass_iff_encode M hN z).mp hz
  exact h.member M

/-- On a member of the family, even the numerical records and their padded
views admit exactly one assignment. -/
theorem existsUnique_passing (hN : 1 ≤ N) (hs : M.Spherical) (hcap : Fintype.card V ≤ N)
    (hcand : M.HasCandidates K ε) : ∃! z : V → Label N K, (tests N K ε).Pass M z := by
  obtain ⟨c,h,hu⟩ := M.existsUnique_certificate hcap hs hcand
  refine ⟨_,(pass_iff_encode M hN _).mpr ⟨c,h,rfl⟩,fun y hy => ?_⟩
  obtain ⟨c',h',rfl⟩ := (pass_iff_encode M hN y).mp hy
  cases hu c' h'
  rfl

/-- Sharp map-labels lemma. The patch bound depends only on the positive edge
budget. The verifier is uniform over all finite connected rooted port graphs,
and the logarithmic bit bound applies to its entire label. -/
theorem map_labels (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N : ℕ, 1 ≤ N →
      Nonempty (Label N K ↪ (Fin ((80*5^(2*K+2))*Nat.clog 2 (2*N)) → Bool)) ∧
      ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (M : RootedMap V E),
        ((∃ z, (tests N K ε).Pass M z) ↔ Fintype.card V ≤ N ∧ M.Spherical) ∧
        (Fintype.card V ≤ N → M.Spherical → ∃! z, (tests N K ε).Pass M z) ∧
        ∀ z, (tests N K ε).Pass M z →
          Function.Injective (fun v => vertexName (z v)) ∧
          (∀ v, Connected M.graph.tail M.graph.head (RootedMap.patchFiber (fun x => patchName (z x)) v) ∧
            (RootedMap.patchFiber (fun x => patchName (z x)) v).card ≤ K) ∧
          ((Finset.univ.filter (fun e : E => patchName (z (M.graph.tail e)) ≠
            patchName (z (M.graph.head e)))).card : ℝ) ≤ ε * Fintype.card V := by
  obtain ⟨K,hK⟩ := uniform_spherical_candidates.{u,v} ε hε
  refine ⟨K,fun N hN => ⟨exists_full_view_encoding hN K,?_⟩⟩
  intro V E _ _ _ _ M
  have cand (hs : M.Spherical) : M.HasCandidates K ε :=
    hK V E M.graph M.num.rotation (underlying_connected_of_connectedFrom _ _ M.connected) hs M.degree
  have uniq (hcap : Fintype.card V ≤ N) (hs : M.Spherical) := existsUnique_passing M hN hs hcap (cand hs)
  exact ⟨⟨fun ⟨z,hz⟩ => pass_member M hN z hz, fun ⟨hcap,hs⟩ => (uniq hcap hs).exists⟩,uniq,
    fun z hz => pass_partition M hN z hz (cand (pass_member M hN z hz).2)⟩

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementPatchIds
section
/-! # Recovering the canonical old patches after expansion

Labels in a copied old record give all its vertices one patch identifier.
Different records might initially advertise the same identifier. On the
assembled graph, every boundary edge changes identifier. A walk inside a
certified identifier class must therefore stay in one occurrence.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.StubPairing

universe u
variable {J : Type u} {S : J → Type u} (C : StubPairing S) (P : ∀ j, OpenPiece (S j))
  {I : Type*} (patchId : J → I)
  (crossId : ∀ e, patchId (C.ends (e,false)).1 ≠ patchId (C.ends (e,true)).1)

include crossId in
private theorem same_occurrence_on_edge {x y : Vertex P}
    (h : (PlanarPatch.underlying (C.assemble P).tail (C.assemble P).head).Adj x y)
    (hid : patchId x.1 = patchId y.1) : x.1 = y.1 := by
  obtain ⟨_, e, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
  · rcases e with e | ⟨j,d⟩
    · exact (crossId e hid).elim
    · rfl
  · rcases e with e | ⟨j,d⟩
    · exact (crossId e hid.symm).elim
    · rfl

variable [Fintype J]

/-- The certified class containing a given old vertex. -/
def idFiber (report : Vertex P → I) (v : Vertex P) : Finset (Vertex P) :=
  Finset.univ.filter fun w => report w = report v

/-- The vertex set of the old occurrence inserted from a single record. -/
def occurrenceBlock (j : J) : Finset (Vertex P) := Finset.univ.filter fun x => x.1 = j

variable (report : Vertex P → I) (saved : ∀ v, report v = patchId v.1)
  (connected : ∀ v, PlanarPatch.Connected (C.assemble P).tail (C.assemble P).head (idFiber P report v))

include saved crossId connected in
/-- Connectedness of an identifier class and the unequal-identifier check
on exterior edges force two vertices of that class into the same occurrence. -/
theorem same_occurrence_iff (v w : Vertex P) : report v = report w ↔ v.1 = w.1 := by
  constructor
  · intro h
    let B := idFiber P report v
    let G := (PlanarPatch.underlying (C.assemble P).tail (C.assemble P).head).induce (B : Set (Vertex P))
    have mem (x : B) : report x.val = report v := (Finset.mem_filter.mp x.property).2
    have localEq {a b : B} (edge : G.Adj a b) : a.val.1 = b.val.1 := by
      apply same_occurrence_on_edge C P patchId crossId edge
      exact ((saved a.val).symm.trans (mem a)).trans ((mem b).symm.trans (saved b.val))
    let a : B := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let b : B := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩⟩
    have walk : G.Reachable a b := (connected v).preconnected a b
    rw [SimpleGraph.reachable_eq_reflTransGen] at walk
    have same {x y : B} (p : Relation.ReflTransGen G.Adj x y) : x.val.1 = y.val.1 := by
      induction p with
      | refl => rfl
      | tail _ e ih => exact ih.trans (localEq e)
    exact same walk
  · intro h
    rw [saved, saved, h]

include saved crossId connected in
/-- An actual vertex in each old record lets us conclude global injectivity
of the occurrence identifiers. -/
theorem patchId_injective (nonempty : ∀ j, Nonempty (P j).Vertex) : Function.Injective patchId := by
  intro i j h
  let v : Vertex P := ⟨i,(nonempty i).some⟩
  let w : Vertex P := ⟨j,(nonempty j).some⟩
  exact (same_occurrence_iff C P patchId crossId report saved connected v w).mp
    ((saved v).trans (h.trans (saved w).symm))

include saved crossId connected in
/-- Every certified patch fibre equals the full advertised occurrence. -/
theorem idFiber_eq_occurrenceBlock (v : Vertex P) :
    idFiber P report v = occurrenceBlock P v.1 := by
  ext w
  simp [idFiber, occurrenceBlock, same_occurrence_iff C P patchId crossId report saved connected]

include saved crossId connected in
/-- If the certified fibres belong to the canonical partition, its entire
family is exactly the advertised old occurrences. -/
theorem blocks_eq_occurrences [DecidableEq (Vertex P)] (nonempty : ∀ j, Nonempty (P j).Vertex)
    (blocks : Finset (Finset (Vertex P)))
    (disjoint : (↑blocks : Set (Finset (Vertex P))).PairwiseDisjoint id)
    (inhabited : ∀ B ∈ blocks, B.Nonempty) (fibres : ∀ v, idFiber P report v ∈ blocks) :
    blocks = Finset.univ.image (occurrenceBlock P) := by
  have occurs (i : J) : occurrenceBlock P i ∈ blocks := by
    let v : Vertex P := ⟨i,(nonempty i).some⟩
    exact (idFiber_eq_occurrenceBlock C P patchId crossId report saved connected v) ▸ fibres v
  ext B
  constructor
  · intro hB
    obtain ⟨v,hv⟩ := inhabited B hB
    have hv' : v ∈ occurrenceBlock P v.1 := by simp [occurrenceBlock]
    refine Finset.mem_image.mpr ⟨v.1, Finset.mem_univ _, ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (disjoint (occurs v.1) hB hne) hv' hv
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact occurs j

section Certificate
open PlanarPatch

variable [DecidableEq (Vertex P)] [DecidableEq (C.Edge P)]

/-- Applying the canonical old certificate to the expanded graph identifies
each occurrence injectively and recovers precisely its canonical vertex block.
The old patch records only have to agree locally on their identifier. -/
theorem certificate_recovers_occurrences (M : RootedMap (Vertex P) (C.Edge P))
    (assembled : M.graph = C.assemble P) {N K : ℕ} {ε : ℝ}
    {c : RootedMap.Certificate (Vertex P) (C.Edge P)} (pass : M.CertificateChecks N K ε c)
    (candidates : M.HasCandidates K ε) (name : J → ℕ)
    (boundary : ∀ e, name (C.ends (e,false)).1 ≠ name (C.ends (e,true)).1)
    (agree : ∀ v : Vertex P, (c.patch v).2 = name v.1) (nonempty : ∀ j, Nonempty (P j).Vertex) :
    Function.Injective name ∧
      canonicalBlocks ⟨c.name,pass.tree.name_injective⟩ M.graph.tail M.graph.head K ε Finset.univ N =
        Finset.univ.image (occurrenceBlock P) := by
  let n := fun v : Vertex P => (c.patch v).2
  have hf (v : Vertex P) : idFiber P n v = RootedMap.patchFiber n v := by
    ext x
    simp [idFiber, RootedMap.patchFiber]
  have hconn (v : Vertex P) : Connected (C.assemble P).tail (C.assemble P).head (idFiber P n v) := by
    rw [← assembled, hf]
    exact ((pass.partition M candidates).1 v).1
  refine ⟨patchId_injective C P name boundary n agree hconn nonempty, ?_⟩
  let key : Vertex P ↪ ℕ := ⟨c.name,pass.tree.name_injective⟩
  have cap : (Finset.univ : Finset (Vertex P)).card ≤ N := by simpa using (pass.member M).1
  obtain ⟨_, hd, hb, _⟩ := (canonical_peeling key M.graph.tail M.graph.head K ε Finset.univ
    (fun R _ => candidates R) cap).partition
  apply blocks_eq_occurrences C P name boundary n agree hconn nonempty _ hd (fun B h => (hb B h).1)
  intro v
  rw [hf]
  exact pass.patchFiber_mem M candidates v

/-- For the actual finite alphabet, the old vertex and edge tests alone
supply the decoded certificate, its spherical-map membership, and the
canonical partition asserted above. -/
theorem passing_recovers_occurrences (M : RootedMap (Vertex P) (C.Edge P))
    (assembled : M.graph = C.assemble P) {N K : ℕ} {ε : ℝ} (hN : 1 ≤ N)
    (labels : Vertex P → MapLabels.Label N K) (pass : (MapLabels.tests N K ε).Pass M labels)
    (candidates : M.HasCandidates K ε) (name : J → ℕ)
    (boundary : ∀ e, name (C.ends (e,false)).1 ≠ name (C.ends (e,true)).1)
    (agree : ∀ v : Vertex P, MapLabels.patchName (labels v) = name v.1)
    (nonempty : ∀ j, Nonempty (P j).Vertex) :
    (Fintype.card (Vertex P) ≤ N ∧ M.Spherical) ∧ Function.Injective name ∧
      canonicalBlocks ⟨fun v => MapLabels.vertexName (labels v),
        (MapLabels.pass_partition M hN labels pass candidates).1⟩
        M.graph.tail M.graph.head K ε Finset.univ N = Finset.univ.image (occurrenceBlock P) := by
  refine ⟨MapLabels.pass_member M hN labels pass,?_⟩
  obtain ⟨c,h,rfl⟩ := (MapLabels.pass_iff_encode M hN labels).mp pass
  exact certificate_recovers_occurrences C P M assembled h candidates name boundary agree nonempty

end Certificate
end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end
end
