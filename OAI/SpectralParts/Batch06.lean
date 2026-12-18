module
-- Split at an original section boundary. See NOTICE and audit/line-limits.md.
public import OAI.SpectralParts.Batch06First

@[expose] public section
-- PART OAI.SpectralParts.P23
section


-- MODULE OAI.Fused.B0052
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionMatrix
section
/-! # Endpoint matrices and their two wire bounds

A matrix on two occupied slots is obtained by applying its columns or its rows
to one end of an identity wire. All other tensor sites have trivial factors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace SiteTensor.Raw

variable {I K : Type*}

/-- A matrix placed at two named slots. The equality witnesses index exactly the
local factors present at a site. -/
def endpointMatrix (a b : I) (A B : Type) [Fintype A] [Fintype B] (M : A → B → K) :
    Raw.{0} I K :=
  ⟨fun i ↦ (i = a → A) × (i = b → B), fun _ ↦ Fintype.ofFinite _,
    fun x ↦ M ((x a).1 rfl) ((x b).2 rfl)⟩

variable [Fintype I] [Field K]

private theorem grouped_diagonal_coeff_basis (a b : I) (D : Type) [Fintype D] :
    ((diagonal (Fin 2) K D).group ![a,b]).coeff =
      Crossing.basisTensor (F := K)
        (fun (d : D) (i : I) (_ : {j : Fin 2 // ![a,b] j = i}) ↦ d) := by
  funext x
  apply Finset.sum_congr rfl
  intro d _
  let z (j : Fin 2) : D := x (![a,b] j) ⟨j, rfl⟩
  have he : (z = fun _ ↦ d) ↔ x = fun _ _ ↦ d := by
    constructor
    · intro h
      funext i ⟨j, hj⟩
      subst i
      exact congrFun h j
    · rintro rfl
      rfl
  by_cases h : z = fun _ ↦ d
  · exact (ite_eq_left h).trans (ite_eq_left (he.mp h)).symm
  · exact (ite_eq_right h).trans (ite_eq_right (h ∘ he.mpr)).symm

private theorem endpointMatrix_restricts_factor (a b : I) {A B D : Type}
    [Fintype A] [Fintype B] [Fintype D] (M : A → B → K) (L : A → D → K) (R : B → D → K)
    (hM : ∀ x y, M x y = ∑ d, L x d * R y d) :
    (endpointMatrix a b A B M).Restricts ((diagonal (Fin 2) K D).group ![a,b]) := by
  unfold Restricts
  rw [grouped_diagonal_coeff_basis]
  apply (Crossing.restriction_basisTensor_iff _ _).mpr
  refine ⟨fun i x y ↦
    (if h : i = a then L (x.1 h) (y ⟨0,h.symm⟩) else 1) *
    (if h : i = b then R (x.2 h) (y ⟨1,h.symm⟩) else 1), fun x ↦ ?_⟩
  change M ((x a).1 rfl) ((x b).2 rfl) = _
  rw [hM]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_eq_single a] <;> simp_all
  · rw [Finset.prod_eq_single b] <;> simp_all

/-- The identity wire on row labels restricts to the matrix. -/
theorem endpointMatrix_restricts_leftWire (a b : I) {A B : Type} [Fintype A] [Fintype B]
    (M : A → B → K) :
    (endpointMatrix a b A B M).Restricts ((diagonal (Fin 2) K A).group ![a,b]) := by
  apply endpointMatrix_restricts_factor a b M (fun x d ↦ if d = x then 1 else 0)
    (fun y d ↦ M d y)
  intro x y
  simp [ite_mul]

/-- The identity wire on column labels restricts to the matrix. -/
theorem endpointMatrix_restricts_rightWire (a b : I) {A B : Type} [Fintype A] [Fintype B]
    (M : A → B → K) :
    (endpointMatrix a b A B M).Restricts ((diagonal (Fin 2) K B).group ![a,b]) := by
  apply endpointMatrix_restricts_factor a b M (fun x d ↦ M x d)
    (fun y d ↦ if d = y then 1 else 0)
  intro x y
  simp [mul_ite]

private def endpointLegEquiv (a b i : I) (D : Type) :
    ({j : Fin 2 // ![a,b] j = i} → D) ≃ ((i = a → D) × (i = b → D)) where
  toFun x := (fun h ↦ x ⟨0,h.symm⟩, fun h ↦ x ⟨1,h.symm⟩)
  invFun x t := by
    obtain ⟨t,ht⟩ := t
    by_cases h : t = 0
    · exact x.1 ((h ▸ ht : ![a,b] (0 : Fin 2) = i).symm)
    · have h1 : t = 1 := by omega
      exact x.2 ((h1 ▸ ht : ![a,b] (1 : Fin 2) = i).symm)
  left_inv x := by
    funext ⟨t,ht⟩
    fin_cases t <;> rfl
  right_inv x := by rfl

/-- An identity endpoint matrix is the placed two-slot diagonal. -/
theorem ofRaw_endpointMatrix_diagonal (a b : I) (A : Type) [Fintype A] :
    ofRaw (endpointMatrix a b A A (fun x y ↦ if x = y then (1 : K) else 0)) =
      ofRaw ((diagonal (Fin 2) K A).group ![a,b]) := by
  symm
  apply ofRaw_eq_iff.mpr (reindex_equivalent (fun i ↦ endpointLegEquiv a b i A) ?_)
  intro x
  let z (j : Fin 2) : A := x (![a,b] j) ⟨j,rfl⟩
  change (diagonal (Fin 2) K A).coeff z = if z 0 = z 1 then 1 else 0
  rw [diagonal_coeff_at (1 : Fin 2)]
  simp [Fin.forall_fin_two]

end SiteTensor.Raw

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GeodesicExtensionTower
section
/-! # Iterating finite midpoint extensions of spectral spaces

Starting from one-point extensions preserving all old prices, insert
midpoints for every pair of sites in a finite configuration. Iterating
these finite enlargements gives a countable system of spectral spaces.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open SiteTensor

variable {K : Type*} [Field K]

/-- An isometry that preserves the price of every finite placement. -/
structure PriceEmbedding {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (P : SpectralPlacementPrices K X) (Q : SpectralPlacementPrices K Y) where
  map : X → Y
  isometry : Isometry map
  price {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → X) :
    Q.price T (map ∘ p) = P.price T p

namespace PriceEmbedding

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}
  {R : SpectralPlacementPrices K Z}

/-- Identity price embedding. -/
def refl (P : SpectralPlacementPrices K X) : PriceEmbedding P P :=
  ⟨id, isometry_id, fun _ _ ↦ rfl⟩

/-- Successive price-preserving embeddings. -/
def trans (f : PriceEmbedding P Q) (g : PriceEmbedding Q R) : PriceEmbedding P R :=
  ⟨g.map ∘ f.map, g.isometry.comp f.isometry, fun T p ↦
    (g.price T (f.map ∘ p)).trans (f.price T p)⟩

end PriceEmbedding

/-- The two distances prescribing an exact midpoint. -/
def IsWireMidpoint {X : Type*} [PseudoMetricSpace X] (a b m : X) : Prop :=
  dist a m = dist a b / 2 ∧ dist b m = dist a b / 2

theorem IsWireMidpoint.map {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {a b m : X} (h : IsWireMidpoint a b m) {f : X → Y} (hf : Isometry f) :
    IsWireMidpoint (f a) (f b) (f m) := by
  simpa only [IsWireMidpoint, hf.dist_eq] using h

/-- Finite metric realizations of spectral prices over the fixed field. -/
structure FinitePriceSpace (K : Type*) [Field K] where
  carrier : Type
  metric : MetricSpace carrier
  finite : Finite carrier
  prices : @SpectralPlacementPrices K _ carrier metric.toPseudoMetricSpace

attribute [instance] FinitePriceSpace.metric FinitePriceSpace.finite

/-- Finite one-new-party interpolation in a metric realization. -/
def HasFiniteMidpointExtensions (K : Type*) [Field K] : Prop :=
  ∀ (A : FinitePriceSpace K) (a b : A.carrier), ∃ (B : FinitePriceSpace K)
    (f : PriceEmbedding A.prices B.prices) (m : B.carrier), IsWireMidpoint (f.map a) (f.map b) m

private theorem insert_finite_midpoints (h : HasFiniteMidpointExtensions K) (A : FinitePriceSpace K)
    (s : Finset (A.carrier × A.carrier)) :
    ∃ (B : FinitePriceSpace K) (f : PriceEmbedding A.prices B.prices),
      ∀ p ∈ s, ∃ m, IsWireMidpoint (f.map p.1) (f.map p.2) m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨A, PriceEmbedding.refl _, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨B, f, hs⟩ := ih
    obtain ⟨C, g, m, hm⟩ := h B (f.map p.1) (f.map p.2)
    refine ⟨C, f.trans g, fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨m, hm⟩
    obtain ⟨n, hn⟩ := hs q hq
    exact ⟨g.map n, hn.map g.isometry⟩

/-- One finite enlargement inserts midpoints for every pair of old sites. -/
theorem HasFiniteMidpointExtensions.all_pairs (h : HasFiniteMidpointExtensions K)
    (A : FinitePriceSpace K) :
    ∃ (B : FinitePriceSpace K) (f : PriceEmbedding A.prices B.prices),
      ∀ a b, ∃ m, IsWireMidpoint (f.map a) (f.map b) m := by
  classical
  let := Fintype.ofFinite A.carrier
  obtain ⟨B, f, hf⟩ := insert_finite_midpoints h A Finset.univ
  exact ⟨B, f, fun a b ↦ hf (a,b) (Finset.mem_univ _)⟩

/-- A sequence in which the next finite spectral space realizes all midpoints
of the previous one. -/
structure MidpointTower (K : Type*) [Field K] where
  stage : ℕ → FinitePriceSpace K
  step n : PriceEmbedding (stage n).prices (stage (n + 1)).prices
  midpoint n (a b : (stage n).carrier) :
    ∃ m, IsWireMidpoint ((step n).map a) ((step n).map b) m

/-- Any finite spectral space starts a midpoint tower. -/
theorem HasFiniteMidpointExtensions.tower (h : HasFiniteMidpointExtensions K)
    (A : FinitePriceSpace K) :
    ∃ T : MidpointTower K, Nonempty (PriceEmbedding A.prices (T.stage 0).prices) := by
  classical
  choose next embed mid using h.all_pairs
  let stage : ℕ → FinitePriceSpace K := Nat.rec A (fun _ B ↦ next B)
  let T : MidpointTower K := ⟨stage, fun n ↦ embed (stage n), fun n ↦ mid (stage n)⟩
  exact ⟨T, ⟨PriceEmbedding.refl _⟩⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PriceMetricQuotient
section
/-! # Removing zero distances from spectral placements

The transport inequality makes finite tensor prices independent of the choice
of representatives of points of the metric separation quotient.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SpectralPlacementPrices

open SiteTensor

variable {X K : Type*} [PseudoMetricSpace X] [Field K]

noncomputable def representative (x : SeparationQuotient X) : X :=
  (SeparationQuotient.surjective_mk x).choose

private theorem mk_representative (x : SeparationQuotient X) :
    SeparationQuotient.mk (representative x) = x :=
  (SeparationQuotient.surjective_mk x).choose_spec

theorem isometry_representative : Isometry (representative (X := X)) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [← SeparationQuotient.dist_mk, mk_representative, mk_representative]

/-- Every pseudometric spectral placement descends to the metric quotient. -/
noncomputable def separationQuotient (P : SpectralPlacementPrices K X) :
    SpectralPlacementPrices K (SeparationQuotient X) :=
  P.pullback representative isometry_representative

/-- The quotient projection preserves the price of every finite placed tensor. -/
theorem separationQuotient_price (P : SpectralPlacementPrices K X)
    {I : Type} [Fintype I] (T : Raw.{0} I K) (x : I → X) :
    P.separationQuotient.price T (SeparationQuotient.mk ∘ x) = P.price T x := by
  let y := representative ∘ SeparationQuotient.mk ∘ x
  have hdist (i : I) : dist (y i) (x i) = 0 := by
    change dist (representative _) _ = 0
    rw [← SeparationQuotient.dist_mk, mk_representative]
    exact dist_self _
  have h := P.transport T y x
  change P.price T y = P.price T x
  simpa [hdist] using h

end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookFiber
section
/-! # Local coordinates in singleton and empty placement fibers -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Reading the unique occupied tensor coordinate in a placement fiber. -/
def fiberAtEquiv {I J : Type} (σ : I → J) (A : I → Type) (i : I)
    (h : ∀ k, σ k = σ i → k = i) : ((k : {k // σ k = σ i}) → A k.val) ≃ A i where
  toFun f := f ⟨i, rfl⟩
  invFun x k := (h k.val k.property).symm ▸ x
  left_inv f := by
    funext ⟨k, hk⟩
    obtain rfl := h k hk
    rfl
  right_inv _ := rfl

/-- A tensor with an empty placement fiber has a one-dimensional leg there. -/
def fiberEmptyEquiv {I J : Type} (σ : I → J) (A : I → Type) (j : J)
    (h : ∀ i, σ i ≠ j) : ((k : {k // σ k = j}) → A k.val) ≃ Unit where
  toFun _ := ()
  invFun _ k := (h k.val k.property).elim
  left_inv _ := funext fun k => (h k.val k.property).elim
  right_inv _ := rfl

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookGroupSupport
section
/-! # Grouping a tensor inside its set of occupied sites -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

variable {I S : Type} {K : Type*} [Fintype I] [Fintype S] [CommSemiring K]

private def supportFiber (σ : I → S) (A : I → Type) (O : Type) (s : S) :
    ((k : {i // (Sum.inl (σ i) : S ⊕ O) = Sum.inl s}) → A k.val) ≃
      ((k : {i // σ i = s}) → A k.val) where
  toFun f k := f ⟨k.val, congrArg Sum.inl k.property⟩
  invFun f k := f ⟨k.val, Sum.inl.inj k.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Grouping into a summand of the entire site set gives the grouped tensor
on that summand with a one-dimensional slot at every other site. -/
theorem group_support_equivalent (T : Raw.{0} I K) (σ : I → S) (O : Type) [Fintype O] :
    (T.group (fun i => (Sum.inl (σ i) : S ⊕ O))).Equivalent (withTrivial O (T.group σ)) := by
  let e (j : S ⊕ O) : (T.group (fun i => (Sum.inl (σ i) : S ⊕ O))).Leg j ≃
      (withTrivial O (T.group σ)).Leg j := match j with
    | .inl s => supportFiber σ T.Leg O s
    | .inr o => fiberEmptyEquiv (fun i => (Sum.inl (σ i) : S ⊕ O)) T.Leg (.inr o) (fun _ => Sum.inl_ne_inr)
  exact reindex_equivalent e (fun _ => rfl)

/-- Placing the sites by inclusion into a larger set is equivalent to
extending the original tensor by trivial slots. -/
theorem group_inl_equivalent (T : Raw.{0} S K) (O : Type) [Fintype O] :
    (T.group (Sum.inl : S → S ⊕ O)).Equivalent (withTrivial O T) := by
  let e (j : S ⊕ O) : (T.group (Sum.inl : S → S ⊕ O)).Leg j ≃
      (withTrivial O T).Leg j := match j with
    | .inl s => fiberAtEquiv (Sum.inl : S → S ⊕ O) T.Leg s (fun _ => Sum.inl.inj)
    | .inr o => fiberEmptyEquiv (Sum.inl : S → S ⊕ O) T.Leg (.inr o) (fun _ => Sum.inl_ne_inr)
  exact reindex_equivalent e (fun _ => rfl)

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CopyLabelTensor
section
/-! # Appending a shared basis label

The extra index at its receiving site is given by the fiber of a one-element
placement. This keeps the original tensor format visible even when two
designated sites coincide.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] {K : Type*} [CommSemiring K]

/-- Append at `s` the specified label of each old coefficient. -/
def appendLabel (T : Raw.{0} I K) (s : I) (D : Type) [Fintype D] (label : (∀ i, T.Leg i) → D) :
    Raw.{0} I K where
  Leg i := T.Leg i × ({_u : Unit // s = i} → D)
  finiteLeg _ := inferInstance
  coeff x := if (x s).2 ⟨(), rfl⟩ = label (fun i => (x i).1)
    then T.coeff (fun i => (x i).1) else 0

/-- The output of the copying degeneration: an independent equal pair of
labels at the first two sites, with a copy of the old label at the third. -/
def copyOutput (T : Raw.{0} I K) (σ : Fin 3 → I) {q : ℕ} (hA : T.Leg (σ 0) → Fin q) :
    Raw.{0} I K where
  Leg i := T.Leg i × ({r : Fin 3 // σ r = i} → Fin q)
  finiteLeg _ := inferInstance
  coeff x := T.coeff (fun i => (x i).1) *
    (if (x (σ 0)).2 ⟨0, rfl⟩ = (x (σ 1)).2 ⟨1, rfl⟩ ∧
        (x (σ 2)).2 ⟨2, rfl⟩ = hA (x (σ 0)).1 then 1 else 0)

end
end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CopyLabelOutput
section
/-! # Factoring the output of label copying

The free equal pair of labels forms a wire. The third label augments the old
tensor at its receiving site. Separating the marked factors in each fiber
gives this factorization even when several marked sites agree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] {K : Type*} [CommSemiring K]

omit [Fintype I] in
/-- Appending a uniquely prescribed label preserves nonzero coefficients. -/
theorem appendLabel_nonzero_iff (T : Raw.{0} I K) (s : I) (D : Type) [Fintype D]
    (label : (∀ i, T.Leg i) → D) :
    (T.appendLabel s D label).coeff ≠ 0 ↔ T.coeff ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    funext x
    let y (i : I) : (T.appendLabel s D label).Leg i := (x i, fun _ => label x)
    simpa [y, appendLabel] using congrFun h y
  · intro h
    funext y
    simp [appendLabel, h]

private def copyLegEquiv {D : Type} (σ : Fin 3 → I) (i : I) :
    ({t : Fin 3 // σ t = i} → D) ≃
      ({_u : Unit // σ 2 = i} → D) × ({r : Fin 2 // ![σ 0, σ 1] r = i} → D) where
  toFun x := (fun u => x ⟨2, u.property⟩, fun r =>
    x ⟨r.val.castSucc, (show σ r.val.castSucc = ![σ 0, σ 1] r.val by
      obtain ⟨k,hk⟩ := r
      fin_cases k <;> rfl).trans r.property⟩)
  invFun y t := by
    obtain ⟨k,hk⟩ := t
    by_cases h₀ : k = 0
    · exact y.2 ⟨0, h₀ ▸ hk⟩
    by_cases h₁ : k = 1
    · exact y.2 ⟨1, h₁ ▸ hk⟩
    have h₂ : k = 2 := by omega
    exact y.1 ⟨(), h₂ ▸ hk⟩
  left_inv x := by
    funext ⟨k,hk⟩
    fin_cases k <;> rfl
  right_inv y := by
    apply Prod.ext
    · funext u
      rfl
    · funext ⟨k,hk⟩
      fin_cases k <;> rfl

/-- The copying output is the tensor with its label appended, tensored with
the independent wire between the first two marked slots. -/
theorem copyOutput_equivalent (T : Raw.{0} I K) (σ : Fin 3 → I) {q : ℕ}
    (hA : T.Leg (σ 0) → Fin q) :
    (T.copyOutput σ hA).Equivalent
      ((T.appendLabel (σ 2) (Fin q) (fun t => hA (t (σ 0)))).mul
        ((diagonal (Fin 2) K (Fin q)).group ![σ 0, σ 1])) := by
  let e (i : I) := ((Equiv.refl (T.Leg i)).prodCongr (copyLegEquiv (D := Fin q) σ i)).trans
    (Equiv.prodAssoc _ _ _).symm
  apply reindex_equivalent e
  intro x
  let z (r : Fin 2) : Fin q := (e (![σ 0, σ 1] r) (x _)).2 ⟨r, rfl⟩
  have hd : (diagonal (Fin 2) K (Fin q)).coeff z = if z 0 = z 1 then 1 else 0 := by
    rw [diagonal_coeff_at (1 : Fin 2)]
    simp [Fin.forall_fin_two]
  change _ = _ * (diagonal (Fin 2) K (Fin q)).coeff z
  rw [hd]
  have z₀ : z 0 = (x (σ 0)).2 ⟨0,rfl⟩ := rfl
  have z₁ : z 1 = (x (σ 1)).2 ⟨1,rfl⟩ := rfl
  rw [z₀,z₁]
  change T.coeff (fun i => (x i).1) *
    (if (x (σ 0)).2 ⟨0,rfl⟩ = (x (σ 1)).2 ⟨1,rfl⟩ ∧
      (x (σ 2)).2 ⟨2,rfl⟩ = hA (x (σ 0)).1 then 1 else 0) =
    @ite K ((x (σ 2)).2 ⟨2,rfl⟩ = hA (x (σ 0)).1) (Classical.propDecidable _)
      (T.coeff (fun i => (x i).1)) 0 *
      (if (x (σ 0)).2 ⟨0,rfl⟩ = (x (σ 1)).2 ⟨1,rfl⟩ then 1 else 0)
  split_ifs <;> simp_all

end
end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CopyLabelContraction
section
/-! # Local maps controlled by an existing basis index

At each occupied site, retain the old basis index and act on every auxiliary
leg in its fiber using a matrix selected by that index.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators Classical

namespace SiteTensor.Raw

variable {H J : Type} {K : Type*} [Fintype H] [Fintype J] [CommSemiring K]

/-- Apply the auxiliary matrices, retaining the controlling coordinate. -/
def controlledContraction (f : H → J) (T : Raw.{0} J K) (U : Raw.{0} H K)
    (D : H → Type) [∀ h, Fintype (D h)]
    (M : ∀ h, T.Leg (f h) → D h → U.Leg h → K) : Raw.{0} J K where
  Leg j := T.Leg j × ((h : {h // f h = j}) → D h.1)
  finiteLeg _ := inferInstance
  coeff y := T.coeff (fun j => (y j).1) *
    ∑ z, U.coeff z * ∏ h, M h (y (f h)).1 ((y (f h)).2 ⟨h, rfl⟩) (z h)

/-- The controlled contraction is a restriction of the old tensor times the
grouped auxiliary tensor, including when the placement has collisions. -/
theorem restrict_controlled_contraction (f : H → J) (T : Raw.{0} J K) (U : Raw.{0} H K)
    (D : H → Type) [∀ h, Fintype (D h)]
    (M : ∀ h, T.Leg (f h) → D h → U.Leg h → K) :
    (controlledContraction f T U D M).Restricts (T.mul (U.group f)) := by
  classical
  let localMap (j : J) (b : T.Leg j) (d : (h : {h // f h = j}) → D h.1)
      (u : (h : {h // f h = j}) → U.Leg h.1) :=
    ∏ h, M h.1 (h.2.symm ▸ b) (d h) (u h)
  refine ⟨fun j y x => (if x.1 = y.1 then 1 else 0) * localMap j y.1 y.2 x.2, fun y => ?_⟩
  let old : ∀ j, T.Leg j := fun j => (y j).1
  let factor (z : ∀ h, U.Leg h) := ∏ h, M h (old (f h)) ((y (f h)).2 ⟨h, rfl⟩) (z h)
  let e := (Equiv.arrowProdEquivProdArrow J T.Leg (U.group f).Leg).trans
    (Equiv.prodCongr (Equiv.refl _) (groupIndexEquiv f U.Leg).symm)
  have hf (z : ∀ h, U.Leg h) :
      (∏ j, localMap j (old j) (y j).2 (groupIndexEquiv f U.Leg z j)) = factor z := by
    let w (p : Σ j, {h // f h = j}) :=
      M p.2.1 (p.2.2.symm ▸ old p.1) ((y p.1).2 p.2) (z p.2.1)
    calc
      _ = ∏ p, w p := (Fintype.prod_sigma w).symm
      _ = _ := (Fintype.prod_equiv (Equiv.sigmaFiberEquiv f).symm _ _ (fun _ => rfl)).symm
  change T.coeff old * ∑ z, U.coeff z * factor z = _
  symm
  calc
    _ = ∑ p : (∀ j, T.Leg j) × (∀ h, U.Leg h),
        T.coeff p.1 * U.coeff p.2 *
          (∏ j, (if p.1 j = old j then 1 else 0) *
            localMap j (old j) (y j).2 (groupIndexEquiv f U.Leg p.2 j)) := by
      apply Fintype.sum_equiv e
      intro x
      have hz : groupIndexEquiv f U.Leg (e x).2 = fun j => (x j).2 :=
        (groupIndexEquiv f U.Leg).apply_symm_apply _
      rw [hz]
      rfl
    _ = _ := by
      simp_rw [Finset.prod_mul_distrib, Fintype.prod_boole, ← funext_iff, hf]
      rw [Fintype.sum_prod_type]
      simp_rw [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
      simp [Finset.mul_sum, mul_assoc]

/-- Retain the old labels and apply local matrices to a common auxiliary label. -/
def controlledDiagonal (f : H → J) (T : Raw.{0} J K)
    (D : H → Type) [∀ h, Fintype (D h)] (L : ℕ)
    (M : ∀ h, T.Leg (f h) → D h → Fin L → K) : Raw.{0} J K where
  Leg j := T.Leg j × ((h : {h // f h = j}) → D h.1)
  finiteLeg _ := inferInstance
  coeff y := T.coeff (fun j => (y j).1) *
    ∑ l, ∏ h, M h (y (f h)).1 ((y (f h)).2 ⟨h, rfl⟩) l

/-- A single grouped diagonal supplies the common summation label. -/
theorem restrict_controlled_diagonal (f : H → J) (T : Raw.{0} J K)
    (D : H → Type) [∀ h, Fintype (D h)] (L : ℕ)
    (M : ∀ h, T.Leg (f h) → D h → Fin L → K) :
    (controlledDiagonal f T D L M).Restricts (T.mul ((diagonal H K (Fin L)).group f)) := by
  have he : (controlledDiagonal f T D L M).coeff =
      (controlledContraction f T (diagonal H K (Fin L)) D M).coeff := by
    funext y
    simp only [controlledDiagonal, controlledContraction, diagonal]
    congr 1
    simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  unfold Restricts
  rw [he]
  exact restrict_controlled_contraction f T (diagonal H K (Fin L)) D M

end SiteTensor.Raw

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TensorGroupCompose
section
/-! # Identity and composition of tensor groupings -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

universe u v
variable {I J : Type u} {D K : Type*} [Fintype I] [Fintype J] [Fintype D] [CommSemiring K]

/-- Grouping first over the fibers of `p` and then of `q` reindexes the local
basis of the tensor grouped directly along their composite. -/
theorem group_group_equivalent (T : Raw.{max u v} I K) (p : I → J) (q : J → D) :
    ((T.group p).group q).Equivalent (T.group (q ∘ p)) := by
  apply reindex_equivalent (X := (T.group p).group q) (Y := T.group (q ∘ p)) (fun d => {
    toFun := fun f t => f ⟨p t.1, t.2⟩ ⟨t.1, rfl⟩
    invFun := fun f j i => f ⟨i.1, (congrArg q i.2).trans j.2⟩
    left_inv := by
      intro f
      funext ⟨j, hj⟩ ⟨i, hi⟩
      change p i = j at hi
      subst j
      rfl
    right_inv := fun _ => rfl })
  intro x
  rfl

/-- Each fiber of the identity has a canonical coordinate, so grouping along
the identity preserves the tensor up to mutual restriction. -/
theorem group_id_equivalent (T : Raw.{max u v} I K) : (T.group id).Equivalent T := by
  apply reindex_equivalent (X := T.group id) (Y := T) (fun i => {
    toFun := fun f => f ⟨i, rfl⟩
    invFun := fun x j => cast (congrArg T.Leg (show i = j.1 from j.2.symm)) x
    left_inv := by
      intro f
      funext ⟨j, hj⟩
      change j = i at hj
      subst j
      rfl
    right_inv := fun _ => rfl })
  intro x
  rfl

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0069
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.Tensor
section
/-!
# Rectangular matrix multiplication over a field

We use the finite coefficient tensors and Kronecker powers from the matrix
multiplication library. The dimensions are the shared wire sizes, in the
paper's order `12, 23, 31`. The first site's coordinates are consequently
indexed by `Fin n31 × Fin n12`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped BigOperators

section

section Rank

variable {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y]

/-- Expanding in the coordinate bases of the first two sites gives a finite
decomposition into simple tensors. -/
theorem exists_rankAtMost (T : Tensor F X Y Z) : ∃ r, Tensor.RankAtMost T r := by
  classical
  let a : X × Y → X → F := fun p x => if p.1 = x then 1 else 0
  let b : X × Y → Y → F := fun p y => if p.2 = y then 1 else 0
  let c : X × Y → Z → F := fun p => T p.1 p.2
  refine ⟨Fintype.card (X × Y), ?_⟩
  have h : T = fun x y z => ∑ p, Tensor.rankOne (a p) (b p) (c p) x y z := by
    funext x y z
    simp [a, b, c, Tensor.rankOne, Fintype.sum_prod_type, ite_mul, mul_ite]
  rw [h]
  exact Tensor.rankAtMost_sum_rankOne a b c

/-- The least number of simple tensors in a decomposition over the ground field. -/
def tensorRank (T : Tensor F X Y Z) : ℕ := by
  classical
  exact Nat.find (exists_rankAtMost T)

theorem rankAtMost_tensorRank (T : Tensor F X Y Z) : Tensor.RankAtMost T (tensorRank T) := by
  classical
  exact Nat.find_spec (exists_rankAtMost T)

theorem tensorRank_le_of_rankAtMost {T : Tensor F X Y Z} {r : ℕ}
    (h : Tensor.RankAtMost T r) : tensorRank T ≤ r := by
  classical
  exact Nat.find_min' (exists_rankAtMost T) h

/-- The infimum of the positive tensor-power rank roots. -/
def asymptoticRank (T : Tensor F X Y Z) : ℝ :=
  ⨅ n : ℕ, (tensorRank (Tensor.power T (n + 1)) : ℝ) ^ ((n + 1 : ℝ)⁻¹)

theorem asymptoticRank_nonneg (T : Tensor F X Y Z) : 0 ≤ asymptoticRank T :=
  le_ciInf (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem asymptoticRank_le_tensorRank (T : Tensor F X Y Z) :
    asymptoticRank T ≤ tensorRank T := by
  have hu := ciInf_le ⟨(0 : ℝ), by rintro _ ⟨n, rfl⟩; positivity⟩ (0 : ℕ)
    (f := fun n : ℕ => (tensorRank (Tensor.power T (n + 1)) : ℝ) ^ ((n + 1 : ℝ)⁻¹))
  have h₁ := tensorRank_le_of_rankAtMost ((rankAtMost_tensorRank T).power 1)
  simp only [pow_one] at h₁
  apply le_trans _ (Nat.cast_le (α := ℝ) |>.mpr h₁)
  simpa [asymptoticRank] using hu

end Rank

/-- The coefficient of the cyclic pattern `e_{ki} ⊗ e_{ij} ⊗ e_{jk}` is one. -/
abbrev matrixTensor (F : Type*) [Field F] (n12 n23 n31 : ℕ) :=
  Tensor.matrixCoefficients (K := F) (Fin n31) (Fin n12) (Fin n23)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Flattening
section
/-! # Flattening lower bounds in finite rectangular formats

Each flattening contains an identity minor. Applying the argument to powers,
whose wire indices are tuples, preserves the lower bound on taking roots.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open MatrixMultiplication.Foundation

section Finite

variable {F A B C : Type*} [Field F] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Fintype B] in
private theorem card_last_le_rank {r : ℕ} (b : B)
    (h : Tensor.RankAtMost (Tensor.matrixCoefficients (K := F) A B C) r) :
    Fintype.card C * Fintype.card A ≤ r := by
  rw [← Fintype.card_prod]
  apply h.card_le_of_identity (fun i : C × A => (i.2, b)) (fun i => (b, i.1)) id
  intro i j
  have hh := congrFun (congrFun (matrixMinor₃ (K := F) (A := A) (C := C) b) j) i
  simpa [Matrix.one_apply, eq_comm] using hh

/-- A rank decomposition bounds the cardinalities of all three local bases. -/
theorem matrixCoefficients_flattenings {r : ℕ} (a : A) (b : B) (c : C)
    (h : Tensor.RankAtMost (Tensor.matrixCoefficients (K := F) A B C) r) :
    max (Fintype.card A * Fintype.card B)
      (max (Fintype.card B * Fintype.card C) (Fintype.card C * Fintype.card A)) ≤ r := by
  exact max_le (card_last_le_rank c (Tensor.matrixCoefficients_cyclic_rank h))
    (max_le (card_last_le_rank a
      (Tensor.matrixCoefficients_cyclic_rank (Tensor.matrixCoefficients_cyclic_rank h)))
      (card_last_le_rank b h))

end Finite

variable (F : Type*) [Field F] {n12 n23 n31 : ℕ}

/-- Reindexing the three sites of a tensor power by tuples of wire indices
turns it into a single larger matrix multiplication tensor. -/
theorem matrix_power_rankAtMost (s : ℕ) :
    Tensor.RankAtMost (Tensor.matrixCoefficients (K := F)
      (Fin s → Fin n31) (Fin s → Fin n12) (Fin s → Fin n23))
      (tensorRank (Tensor.power (matrixTensor F n12 n23 n31) s)) := by
  have h := (rankAtMost_tensorRank (Tensor.power (matrixTensor F n12 n23 n31) s)).pullback
    (fun x : (Fin s → Fin n31) × (Fin s → Fin n12) => fun i => (x.1 i, x.2 i))
    (fun y : (Fin s → Fin n12) × (Fin s → Fin n23) => fun i => (y.1 i, y.2 i))
    (fun z : (Fin s → Fin n23) × (Fin s → Fin n31) => fun i => (z.1 i, z.2 i))
  convert h using 1
  funext x y z
  exact (Tensor.matrixCoefficients_power s x y z).symm

/-- The largest local dimension bounds ordinary rank from below. -/
theorem matrix_flattening_le_tensorRank (h12 : 0 < n12) (h23 : 0 < n23) (h31 : 0 < n31) :
    max (n31 * n12) (max (n12 * n23) (n23 * n31)) ≤
      tensorRank (matrixTensor F n12 n23 n31) := by
  simpa using matrixCoefficients_flattenings
    (F := F) (⟨0, h31⟩ : Fin n31) (⟨0, h12⟩ : Fin n12) (⟨0, h23⟩ : Fin n23)
    (rankAtMost_tensorRank (matrixTensor F n12 n23 n31))

/-- The largest local dimension bounds asymptotic rank from below over every field. -/
theorem matrix_flattening_le_asymptoticRank (h12 : 0 < n12) (h23 : 0 < n23) (h31 : 0 < n31) :
    (max (n31 * n12) (max (n12 * n23) (n23 * n31)) : ℕ) ≤
      asymptoticRank (matrixTensor F n12 n23 n31) := by
  apply le_ciInf
  intro s
  have h := matrixCoefficients_flattenings
    (fun _ => (⟨0, h31⟩ : Fin n31)) (fun _ => (⟨0, h12⟩ : Fin n12))
    (fun _ => (⟨0, h23⟩ : Fin n23)) (matrix_power_rankAtMost F (s + 1))
  simp only [Fintype.card_pi_const, Fintype.card_fin, ← mul_pow] at h
  apply (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (show 0 < (s : ℝ) + 1 by positivity)).mpr
  rw [← Nat.cast_succ, Real.rpow_natCast]
  have hm (a b : ℕ) : max a b ^ (s+1) = max (a ^ (s+1)) (b ^ (s+1)) :=
    (pow_left_mono (n := s+1)).map_max
  have hh : max (n31 * n12) (max (n12 * n23) (n23 * n31)) ^ (s+1) ≤
      tensorRank (Tensor.power (matrixTensor F n12 n23 n31) (s+1)) := by
    simpa only [hm] using h
  exact_mod_cast hh

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.RankLimit
section
/-! # The limit defining asymptotic tensor rank

Splitting Kronecker powers gives a submultiplicative sequence of natural
ranks. Applying Fekete's lemma to their logarithms identifies the manuscript's
limit with the infimum of the positive-index rank roots.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Filter MatrixMultiplication.Foundation
open scoped Topology

section

/-- The positive-index root infimum is the limit for a natural-valued
submultiplicative sequence, including sequences with a zero term. -/
theorem tendsto_root_of_submultiplicative (r : ℕ → ℕ)
    (hmul : ∀ m n, r (m + n) ≤ r m * r n) :
    Tendsto (fun n : ℕ => (r (n + 1) : ℝ) ^ ((n + 1 : ℝ)⁻¹)) atTop
      (𝓝 (⨅ n : ℕ, (r (n + 1) : ℝ) ^ ((n + 1 : ℝ)⁻¹))) := by
  let root (n : ℕ) := (r (n + 1) : ℝ) ^ ((n + 1 : ℝ)⁻¹)
  change Tendsto root atTop (𝓝 (⨅ n, root n))
  have hnonneg n : 0 ≤ root n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hbdd : BddBelow (Set.range root) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hnonneg n
  by_cases hz : ∃ k, r k = 0
  · obtain ⟨k, hk⟩ := hz
    have heq (n : ℕ) (hn : k ≤ n) : root n = 0 := by
      have h := hmul k (n + 1 - k)
      rw [show k + (n + 1 - k) = n + 1 by omega, hk, zero_mul, Nat.le_zero] at h
      simp [root, h, Real.zero_rpow (by positivity : ((n + 1 : ℝ)⁻¹) ≠ 0)]
    have hinf : (⨅ n, root n) = 0 :=
      le_antisymm ((ciInf_le hbdd k).trans_eq (heq k le_rfl)) (le_ciInf hnonneg)
    rw [hinf]
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k, fun n hn => (heq n hn).symm⟩)
  · push Not at hz
    have hpos (n : ℕ) : (0 : ℝ) < r n := by exact_mod_cast Nat.pos_of_ne_zero (hz n)
    let u (n : ℕ) := Real.log (r n)
    have hsub : Subadditive u := by
      intro m n
      dsimp [u]
      rw [← Real.log_mul (hpos m).ne' (hpos n).ne']
      apply Real.log_le_log (hpos _)
      exact_mod_cast hmul m n
    have hu : BddBelow (Set.range fun n : ℕ => u n / n) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (hz n))) (Nat.cast_nonneg _)
    have hroot n : root n = Real.exp (u (n + 1) / (n + 1)) := by
      dsimp only [root]
      rw [Real.rpow_def_of_pos (hpos _)]
      rfl
    have hlim : Tendsto root atTop (𝓝 (Real.exp hsub.lim)) := by
      have h := (Real.continuous_exp.continuousAt.tendsto.comp
        ((hsub.tendsto_lim hu).comp (tendsto_add_atTop_nat 1)))
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, ← hroot] using h
    have hinf : (⨅ n, root n) = Real.exp hsub.lim := by
      refine le_antisymm (ge_of_tendsto' hlim (ciInf_le hbdd)) (le_ciInf fun n => ?_)
      rw [hroot, Real.exp_le_exp]
      simpa only [Nat.cast_succ] using
        hsub.lim_le_div hu (Nat.succ_ne_zero n)
    rwa [hinf]

variable {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y]

private def splitPowerWord {A : Type*} (m n : ℕ) (x : Fin (m + n) → A) :
    (Fin m → A) × (Fin n → A) :=
  (x ∘ Fin.castAdd n, x ∘ Fin.natAdd m)

/-- Splitting each site's words into a prefix and suffix shows that the
rank of Kronecker powers is submultiplicative. -/
theorem tensorRank_power_add_le (T : Tensor F X Y Z) (m n : ℕ) :
    tensorRank (Tensor.power T (m + n)) ≤
      tensorRank (Tensor.power T m) * tensorRank (Tensor.power T n) := by
  have h := ((rankAtMost_tensorRank (Tensor.power T m)).product
    (rankAtMost_tensorRank (Tensor.power T n))).pullback
    (splitPowerWord m n) (splitPowerWord m n) (splitPowerWord m n)
  apply tensorRank_le_of_rankAtMost
  have heq : Tensor.power T (m + n) = Tensor.pullback
      (splitPowerWord m n) (splitPowerWord m n) (splitPowerWord m n)
      (Tensor.product (Tensor.power T m) (Tensor.power T n)) := by
    funext x y z
    exact Fin.prod_univ_add (fun i => T (x i) (y i) (z i))
  rw [heq]
  exact h

/-- The tensor-power rank roots converge to asymptotic rank. -/
theorem tendsto_tensorRank_power_root (T : Tensor F X Y Z) :
    Tendsto (fun n : ℕ => (tensorRank (Tensor.power T n) : ℝ) ^ ((n : ℝ)⁻¹)) atTop
      (𝓝 (asymptoticRank T)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [Nat.cast_add, Nat.cast_one, asymptoticRank] using
    tendsto_root_of_submultiplicative (fun n => tensorRank (Tensor.power T n))
      (tensorRank_power_add_le T)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.RankProfiles
section
/-!
# Type-count expansion of bounded-rank tensors

In the expansion of a tensor power, the product of the first-site factors depends
only on the histogram of rank summands and first-site letters. Grouping all three
sites by their histograms gives a fixed spanning family over the ground field.
Each member is itself a sum indexed by the words of rank summands.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

section

noncomputable section

variable {F X Y Z : Type*} [Field F] {r n : ℕ}

/-- Joint multiplicities of a rank summand and a letter in a word of length `n`. -/
abbrev RankProfile (r n : ℕ) (X : Type*) := Fin r × X → Fin (n + 1)

/-- One local histogram at each site of a three-tensor. -/
abbrev TripleRankProfile (r n : ℕ) (X Y Z : Type*) :=
  RankProfile r n X × RankProfile r n Y × RankProfile r n Z

/-- An indicator vector for words of a prescribed joint histogram with `s`. -/
def rankProfileIndicator (s : Fin n → Fin r) (a : RankProfile r n X) (x : Fin n → X) : F := by
  classical
  exact if rankProfileHistogram s x = a then 1 else 0

/-- The tensor counting all rank-summand words with the given three site histograms. -/
def rankProfileTensor (a : RankProfile r n X) (b : RankProfile r n Y) (c : RankProfile r n Z) :
    Tensor F (Fin n → X) (Fin n → Y) (Fin n → Z) :=
  fun x y z => ∑ s : Fin n → Fin r, Tensor.rankOne
    (rankProfileIndicator s a) (rankProfileIndicator s b) (rankProfileIndicator s c) x y z

theorem rankProfileTensor_rankAtMost (a : RankProfile r n X) (b : RankProfile r n Y)
    (c : RankProfile r n Z) : Tensor.RankAtMost (rankProfileTensor (F := F) a b c) (r ^ n) := by
  unfold rankProfileTensor
  simpa only [rankProfileTensor, Fintype.card_pi_const, Fintype.card_fin] using Tensor.rankAtMost_sum_rankOne
    (fun s => rankProfileIndicator (F := F) s a) (fun s => rankProfileIndicator s b)
    (fun s => rankProfileIndicator s c)

variable [Fintype X] [Fintype Y] [Fintype Z]

/-- The expansion of a rank formula as a linear combination of the profile tensors. -/
theorem power_eq_sum_rankProfileTensors (n : ℕ) (L : Fin r → X → F) (M : Fin r → Y → F)
    (N : Fin r → Z → F) :
    Tensor.power (fun x y z => ∑ i, Tensor.rankOne (L i) (M i) (N i) x y z) n =
      ∑ p : TripleRankProfile r n X Y Z,
        (rankProfileWeight L p.1 * rankProfileWeight M p.2.1 * rankProfileWeight N p.2.2) •
          rankProfileTensor p.1 p.2.1 p.2.2 := by
  classical
  funext x y z
  simp only [Tensor.power, Fintype.prod_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    rankProfileTensor, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun (p : TripleRankProfile r n X Y Z) (s : Fin n → Fin r) => _)]
  apply Finset.sum_congr rfl
  intro s _
  let p : TripleRankProfile r n X Y Z :=
    (rankProfileHistogram s x, rankProfileHistogram s y, rankProfileHistogram s z)
  rw [Finset.sum_eq_single p]
  · simp [p, rankProfileWeight_histogram, Tensor.rankOne, rankProfileIndicator,
      Finset.prod_mul_distrib]
  · rintro ⟨a, b, c⟩ _ hne
    by_cases ha : rankProfileHistogram s x = a <;> by_cases hb : rankProfileHistogram s y = b
    · have hc : rankProfileHistogram s z ≠ c := fun hc => hne (by simp [p, ha, hb, hc])
      simp [Tensor.rankOne, rankProfileIndicator, hc]
    all_goals simp [Tensor.rankOne, rankProfileIndicator, *]
  · simp

/-- Powers of all tensors of rank at most `r` lie in the same profile span. -/
theorem power_mem_span_rankProfileTensors {U : Tensor F X Y Z} {r : ℕ}
    (hU : Tensor.RankAtMost U r) (n : ℕ) : Tensor.power U n ∈ Submodule.span F
      (Set.range (fun p : TripleRankProfile r n X Y Z =>
        rankProfileTensor (F := F) p.1 p.2.1 p.2.2)) := by
  classical
  rcases hU with ⟨L, M, N, rfl⟩
  rw [power_eq_sum_rankProfileTensors]
  exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.RankCoefficients
section
/-! # Finite fields of definition for rank decompositions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

section

/-- A rank decomposition of a finite tensor over an algebraic extension is
already defined over a finite-dimensional intermediate field. -/
theorem exists_finiteDimensional_rankAtMost {F K X Y Z : Type*}
    [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    [Finite X] [Finite Y] [Finite Z] {T : Tensor F X Y Z} {r : ℕ}
    (h : Tensor.RankAtMost (fun x y z => algebraMap F K (T x y z)) r) :
    ∃ S : IntermediateField F K, FiniteDimensional F S ∧
      Tensor.RankAtMost (fun x y z => algebraMap F S (T x y z)) r := by
  rcases h with ⟨a, b, c, h⟩
  let coeff : Fin r × (X ⊕ Y ⊕ Z) → K :=
    fun p => p.2.elim (a p.1) (Sum.elim (b p.1) (c p.1))
  let S := IntermediateField.adjoin F (Set.range coeff)
  have hmem (i : Fin r) (j : X ⊕ Y ⊕ Z) : coeff (i, j) ∈ S :=
    IntermediateField.subset_adjoin F _ ⟨(i, j), rfl⟩
  refine ⟨S, IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral), ?_⟩
  refine ⟨fun i x => ⟨a i x, hmem i (.inl x)⟩,
    fun i y => ⟨b i y, hmem i (.inr (.inl y))⟩,
    fun i z => ⟨c i z, hmem i (.inr (.inr z))⟩, ?_⟩
  funext x y z
  apply Subtype.ext
  simpa [Tensor.rankOne, IntermediateField.coe_sum] using congrFun (congrFun (congrFun h x) y) z

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BorderRank
section
/-! # Geometric border rank

We use equations of the affine Zariski closure in a fixed tensor format. Both
the polynomials and the rank decompositions tested by their equations are
taken over the algebraic closure of the ground field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

noncomputable section

variable {F X Y Z : Type*} [Field F]

/-- The scalar extension of a tensor, entry by entry. -/
def toAlgebraicClosure (T : Tensor F X Y Z) : Tensor (AlgebraicClosure F) X Y Z :=
  fun x y z => algebraMap F (AlgebraicClosure F) (T x y z)

/-- Evaluate a polynomial in the tensor entries. -/
def tensorEval (T : Tensor F X Y Z) : MvPolynomial (X × Y × Z) F →+* F :=
  MvPolynomial.eval (fun p => T p.1 p.2.1 p.2.2)

/-- Membership in the Zariski closure of the rank-at-most-`r` locus after scalar extension. -/
def GeometricBorderRankAtMost (T : Tensor F X Y Z) (r : ℕ) : Prop :=
  ∀ p : MvPolynomial (X × Y × Z) (AlgebraicClosure F),
    (∀ S : Tensor (AlgebraicClosure F) X Y Z, S.RankAtMost r → tensorEval S p = 0) →
      tensorEval (toAlgebraicClosure T) p = 0

theorem geometricBorderRankAtMost_of_rankAtMost {T : Tensor F X Y Z} {r : ℕ}
    (h : T.RankAtMost r) : GeometricBorderRankAtMost T r := by
  exact fun p hp => hp _ (h.map (algebraMap F (AlgebraicClosure F)))

/-- A determinant of coordinate entries is a polynomial in the tensor. -/
private theorem eval_minor {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (S : Tensor K X Y Z) (entry : I → I → X × Y × Z) :
    tensorEval S (Matrix.of (fun i j =>
      MvPolynomial.X (entry i j) : I → I → MvPolynomial (X × Y × Z) K)).det =
    (Matrix.of fun i j => S (entry i j).1 (entry i j).2.1 (entry i j).2.2).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [tensorEval]

variable [Fintype X] [Fintype Y]

theorem exists_geometricBorderRankAtMost (T : Tensor F X Y Z) :
    ∃ r, GeometricBorderRankAtMost T r :=
  ⟨_, geometricBorderRankAtMost_of_rankAtMost (rankAtMost_tensorRank T)⟩

/-- The least rank whose locus has the scalar-extended tensor in its Zariski closure. -/
def geometricBorderRank (T : Tensor F X Y Z) : ℕ := by
  classical
  exact Nat.find (exists_geometricBorderRankAtMost T)

theorem geometricBorderRankAtMost_geometricBorderRank (T : Tensor F X Y Z) :
    GeometricBorderRankAtMost T (geometricBorderRank T) := by
  classical
  exact Nat.find_spec (exists_geometricBorderRankAtMost T)

theorem geometricBorderRank_le_of_atMost {T : Tensor F X Y Z} {r : ℕ}
    (h : GeometricBorderRankAtMost T r) : geometricBorderRank T ≤ r := by
  classical
  exact Nat.find_min' (exists_geometricBorderRankAtMost T) h

theorem geometricBorderRank_le_tensorRank (T : Tensor F X Y Z) :
    geometricBorderRank T ≤ tensorRank T :=
  geometricBorderRank_le_of_atMost (geometricBorderRankAtMost_of_rankAtMost (rankAtMost_tensorRank T))

/-- A nonzero minor whose determinant vanishes on tensors of insufficient
rank supplies a lower bound on geometric border rank. -/
theorem card_le_geometricBorderRank_of_minor {I : Type*} [Fintype I] [DecidableEq I]
    (T : Tensor F X Y Z) (entry : I → I → X × Y × Z)
    (hne : (Matrix.of fun i j => T (entry i j).1 (entry i j).2.1 (entry i j).2.2).det ≠ 0)
    (hvanish : ∀ (S : Tensor (AlgebraicClosure F) X Y Z) (r : ℕ), S.RankAtMost r →
      r < Fintype.card I →
      (Matrix.of fun i j => S (entry i j).1 (entry i j).2.1 (entry i j).2.2).det = 0) :
    Fintype.card I ≤ geometricBorderRank T := by
  by_contra! hlt
  let p := (Matrix.of (fun i j => MvPolynomial.X (entry i j) :
    I → I → MvPolynomial (X × Y × Z) (AlgebraicClosure F))).det
  have he := geometricBorderRankAtMost_geometricBorderRank T p (fun S hS => by
    rw [show tensorEval S p = _ from eval_minor S entry]
    exact hvanish S _ hS hlt)
  rw [show tensorEval (toAlgebraicClosure T) p = _ from eval_minor _ entry] at he
  let A : Matrix I I F := Matrix.of fun i j => T (entry i j).1 (entry i j).2.1 (entry i j).2.2
  change ((algebraMap F (AlgebraicClosure F)).mapMatrix A).det = 0 at he
  rw [← RingHom.map_det] at he
  exact hne ((map_eq_zero _).mp he)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralPoint
section
/-! # Spectral evaluation and tensor rank

We record the properties of a normalized spectral point needed for a rank lower
bound. All local maps act on actual three-site coefficient tensors. The
comparison with asymptotic rank follows by applying the exact rank comparison
to every positive tensor power.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped NNReal

section

/-- The normalized, multiplicative, restriction-monotone evaluation underlying a
three-site spectral point. Only its laws used in the rank comparison are required. -/
structure RankFunctional (F : Type*) [Field F] where
  value {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] : Tensor F X Y Z → ℝ≥0
  diagonal (r : ℕ) : value (Tensor.diagonal (K := F) (Fin r)) = r
  product {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z]
      [Fintype U] [Fintype V] [Fintype W] (T : Tensor F X Y Z) (S : Tensor F U V W) :
    value (Tensor.product T S) = value T * value S
  restrict_le {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z]
      [Fintype U] [Fintype V] [Fintype W] (T : Tensor F X Y Z)
      (A : U → X → F) (B : V → Y → F) (C : W → Z → F) :
    value (Tensor.restrict A B C T) ≤ value T

namespace RankFunctional

variable {F : Type*} [Field F] (φ : RankFunctional F)
variable {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype U] [Fintype V] [Fintype W]

theorem pullback_le (T : Tensor F X Y Z) (a : U → X) (b : V → Y) (c : W → Z) :
    φ.value (Tensor.pullback a b c T) ≤ φ.value T := by
  classical
  convert φ.restrict_le T
      (fun u x => if x = a u then 1 else 0)
      (fun v y => if y = b v then 1 else 0)
      (fun w z => if z = c w then 1 else 0) using 2
  funext u v w
  simp [Tensor.pullback, Tensor.restrict, ite_mul, mul_ite]

theorem pullback_equiv (T : Tensor F X Y Z) (a : U ≃ X) (b : V ≃ Y) (c : W ≃ Z) :
    φ.value (Tensor.pullback a b c T) = φ.value T := by
  refine le_antisymm (φ.pullback_le T a b c) ?_
  have h := φ.pullback_le (Tensor.pullback a b c T) a.symm b.symm c.symm
  have heq : Tensor.pullback a.symm b.symm c.symm (Tensor.pullback a b c T) = T := by
    funext x y z
    simp [Tensor.pullback]
  rwa [heq] at h

theorem le_of_rankAtMost {T : Tensor F X Y Z} {r : ℕ} (hr : Tensor.RankAtMost T r) :
    φ.value T ≤ r := by
  obtain ⟨a,b,c,ht⟩ := hr
  have heq : Tensor.restrict (fun x i => a i x) (fun y j => b j y)
      (fun z k => c k z) (Tensor.diagonal (K := F) (Fin r)) = T := by
    rw [ht]
    funext x y z
    simp [Tensor.restrict, Tensor.diagonal, Tensor.rankOne, mul_ite, ite_and]
  rw [← φ.diagonal, ← heq]
  apply φ.restrict_le

theorem le_tensorRank (T : Tensor F X Y Z) : φ.value T ≤ tensorRank T :=
  φ.le_of_rankAtMost (rankAtMost_tensorRank T)

/-- An entry equal to one supplies the one-dimensional unit tensor. -/
theorem one_le_of_entry_one {T : Tensor F X Y Z} {x : X} {y : Y} {z : Z}
    (h : T x y z = 1) : 1 ≤ φ.value T := by
  have heq : Tensor.pullback (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) (fun _ : Fin 1 => z) T =
      Tensor.diagonal (K := F) (Fin 1) := by
    funext i j k
    simp [Tensor.pullback, Tensor.diagonal, h, Subsingleton.elim i j, Subsingleton.elim j k]
  have hh := φ.pullback_le T (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) (fun _ : Fin 1 => z)
  simpa only [heq, φ.diagonal, Nat.cast_one] using hh

private def uncons {A : Type} (n : ℕ) : (Fin (n + 1) → A) ≃ A × (Fin n → A) where
  toFun f := (f 0, fun i => f i.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv f := by funext i; induction i using Fin.cases <;> simp
  right_inv x := by ext <;> simp

theorem power_succ (T : Tensor F X Y Z) (n : ℕ) :
    φ.value (Tensor.power T (n + 1)) = φ.value T ^ (n + 1) := by
  induction n with
  | zero =>
    let e (A : Type) : (Fin 1 → A) ≃ A := Equiv.funUnique (Fin 1) A
    have ht : Tensor.power T 1 = Tensor.pullback (e X) (e Y) (e Z) T := by
      funext x y z
      simp [Tensor.power, Tensor.pullback, e, Equiv.funUnique, Subsingleton.elim (default : Fin 1) 0]
    rw [ht, φ.pullback_equiv, pow_one]
  | succ n ih =>
    have ht : Tensor.power T (n + 1 + 1) =
        Tensor.pullback (uncons (n + 1)) (uncons (n + 1)) (uncons (n + 1))
          (Tensor.product T (Tensor.power T (n + 1))) := by
      funext x y z
      exact Fin.prod_univ_succ _
    rw [ht, φ.pullback_equiv, φ.product, ih, pow_succ' _ (n + 1)]

/-- A normalized spectral evaluation is bounded by the infimum of the
positive power rank roots, in the ground field. -/
theorem le_asymptoticRank (T : Tensor F X Y Z) : (φ.value T : ℝ) ≤ asymptoticRank T := by
  apply le_ciInf
  intro n
  have h := φ.le_tensorRank (Tensor.power T (n + 1))
  rw [φ.power_succ] at h
  have hr : (φ.value T : ℝ) ^ (n + 1) ≤ tensorRank (Tensor.power T (n + 1)) := by
    exact_mod_cast h
  have hroot := Real.rpow_le_rpow (by positivity) hr (by positivity : 0 ≤ ((n + 1 : ℝ)⁻¹))
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg _), Nat.cast_succ,
    mul_inv_cancel₀ (by positivity : (n + 1 : ℝ) ≠ 0), Real.rpow_one] at hroot

end RankFunctional
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.WireProduct
section
/-! # Matrix multiplication as a product of wires

Each shared wire is an identity matrix at its two endpoints and has a
one-dimensional slot at the remaining site. After grouping the two nontrivial
legs at each site in cyclic order, the three wires give the coefficient tensor
of rectangular matrix multiplication.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

section

/-- The identity wire between sites one and two. -/
def wire12 (F : Type*) [Zero F] [One F] (n : ℕ) : Tensor F (Fin n) (Fin n) Unit :=
  fun i j _ ↦ if i = j then 1 else 0

/-- The identity wire between sites two and three. -/
def wire23 (F : Type*) [Zero F] [One F] (n : ℕ) : Tensor F Unit (Fin n) (Fin n) :=
  fun _ i j ↦ if i = j then 1 else 0

/-- The identity wire between sites three and one. -/
def wire31 (F : Type*) [Zero F] [One F] (n : ℕ) : Tensor F (Fin n) Unit (Fin n) :=
  fun i _ j ↦ if j = i then 1 else 0

/-- Group the two incident wire legs at the first site. -/
def wireSite1Equiv (n12 n31 : ℕ) :
    Fin n31 × Fin n12 ≃ (Fin n12 × Unit) × Fin n31 where
  toFun x := ((x.2, ()), x.1)
  invFun x := (x.2, x.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Group the two incident wire legs at the second site. -/
def wireSite2Equiv (n12 n23 : ℕ) :
    Fin n12 × Fin n23 ≃ (Fin n12 × Fin n23) × Unit where
  toFun x := (x, ())
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Group the two incident wire legs at the third site. -/
def wireSite3Equiv (n23 n31 : ℕ) :
    Fin n23 × Fin n31 ≃ (Unit × Fin n23) × Fin n31 where
  toFun x := (((), x.1), x.2)
  invFun x := (x.1.2, x.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Matrix multiplication is the product of its three two-site diagonals,
up to local bijections of the coordinate bases. -/
theorem matrixTensor_eq_wireProduct (F : Type*) [Field F] (n12 n23 n31 : ℕ) :
    matrixTensor F n12 n23 n31 =
      Tensor.pullback (wireSite1Equiv n12 n31) (wireSite2Equiv n12 n23) (wireSite3Equiv n23 n31)
        (Tensor.product (Tensor.product (wire12 F n12) (wire23 F n23)) (wire31 F n31)) := by
  funext x y z
  simp only [matrixTensor, Tensor.matrixCoefficients, Tensor.pullback, Tensor.product,
    wire12, wire23, wire31, wireSite1Equiv, wireSite2Equiv, wireSite3Equiv,
    Equiv.coe_fn_mk]
  by_cases h12 : x.2 = y.1 <;> by_cases h23 : y.2 = z.1 <;>
    by_cases h31 : z.2 = x.1 <;> simp [h12, h23, h31]

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.WireEvaluation
section
/-! # The price of each matrix multiplication wire

A normalized spectral evaluation on three sites gives a monotone multiplicative
function of the dimension on each of the three wires. Hence its logarithmic
wire price is its binary wire price times the logarithm of the dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open MatrixMultiplication.Foundation
open scoped NNReal
namespace RankFunctional

variable {F : Type*} [Field F] (φ : RankFunctional F)

/-- The normalized values of the three wires in cyclic order. -/
def wireValue (e : Fin 3) (n : ℕ) : ℝ≥0 :=
  ![φ.value (wire12 F n), φ.value (wire23 F n), φ.value (wire31 F n)] e

theorem wireValue_mono (e : Fin 3) : Monotone (φ.wireValue e) := by
  intro m n h
  let f := Fin.castLE h
  have hf : Function.Injective f := Fin.castLE_injective h
  fin_cases e
  · have hp : Tensor.pullback f f id (wire12 F n) = wire12 F m := by
      funext i j k
      simp [Tensor.pullback, wire12, hf.eq_iff]
    change φ.value (wire12 F m) ≤ _
    rw [← hp]
    exact φ.pullback_le _ _ _ _
  · have hp : Tensor.pullback id f f (wire23 F n) = wire23 F m := by
      funext i j k
      simp [Tensor.pullback, wire23, hf.eq_iff]
    change φ.value (wire23 F m) ≤ _
    rw [← hp]
    exact φ.pullback_le _ _ _ _
  · have hp : Tensor.pullback f id f (wire31 F n) = wire31 F m := by
      funext i j k
      simp [Tensor.pullback, wire31, hf.eq_iff]
    change φ.value (wire31 F m) ≤ _
    rw [← hp]
    exact φ.pullback_le _ _ _ _

theorem wireValue_one (e : Fin 3) : φ.wireValue e 1 = 1 := by
  let f : Unit ≃ Fin 1 := Equiv.ofUnique _ _
  let D := Tensor.diagonal (K := F) (Fin 1)
  fin_cases e
  · have hp : Tensor.pullback (Equiv.refl (Fin 1)) (Equiv.refl (Fin 1)) f D = wire12 F 1 := by
      funext i j k
      have heq : ∀ u v : Fin 1, u = v := fun _ _ => Subsingleton.elim _ _
      simp [Tensor.pullback, wire12, D, Tensor.diagonal]
      grind
    change φ.value (wire12 F 1) = 1
    rw [← hp, φ.pullback_equiv, φ.diagonal, Nat.cast_one]
  · have hp : Tensor.pullback f (Equiv.refl (Fin 1)) (Equiv.refl (Fin 1)) D = wire23 F 1 := by
      funext i j k
      have heq : ∀ u v : Fin 1, u = v := fun _ _ => Subsingleton.elim _ _
      simp [Tensor.pullback, wire23, D, Tensor.diagonal]
      grind
    change φ.value (wire23 F 1) = 1
    rw [← hp, φ.pullback_equiv, φ.diagonal, Nat.cast_one]
  · have hp : Tensor.pullback (Equiv.refl (Fin 1)) f (Equiv.refl (Fin 1)) D = wire31 F 1 := by
      funext i j k
      have heq : ∀ u v : Fin 1, u = v := fun _ _ => Subsingleton.elim _ _
      simp [Tensor.pullback, wire31, D, Tensor.diagonal]
      grind
    change φ.value (wire31 F 1) = 1
    rw [← hp, φ.pullback_equiv, φ.diagonal, Nat.cast_one]

theorem wireValue_mul (e : Fin 3) (m n : ℕ) :
    φ.wireValue e (m * n) = φ.wireValue e m * φ.wireValue e n := by
  let f : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let u : Unit × Unit ≃ Unit := Equiv.prodUnique Unit Unit
  fin_cases e
  · have hp : Tensor.pullback f f u (wire12 F (m * n)) =
        Tensor.product (wire12 F m) (wire12 F n) := by
      funext i j k
      simp [Tensor.pullback, Tensor.product, wire12, Prod.ext_iff, ite_and, mul_ite]
      grind
    change φ.value (wire12 F (m * n)) = φ.value (wire12 F m) * φ.value (wire12 F n)
    rw [← φ.product, ← hp, φ.pullback_equiv]
  · have hp : Tensor.pullback u f f (wire23 F (m * n)) =
        Tensor.product (wire23 F m) (wire23 F n) := by
      funext i j k
      simp [Tensor.pullback, Tensor.product, wire23, Prod.ext_iff, ite_and, mul_ite]
      grind
    change φ.value (wire23 F (m * n)) = φ.value (wire23 F m) * φ.value (wire23 F n)
    rw [← φ.product, ← hp, φ.pullback_equiv]
  · have hp : Tensor.pullback f u f (wire31 F (m * n)) =
        Tensor.product (wire31 F m) (wire31 F n) := by
      funext i j k
      simp [Tensor.pullback, Tensor.product, wire31, Prod.ext_iff, ite_and, mul_ite]
      grind
    change φ.value (wire31 F (m * n)) = φ.value (wire31 F m) * φ.value (wire31 F n)
    rw [← φ.product, ← hp, φ.pullback_equiv]

/-- The value of a wire of arbitrary positive order is determined by its
binary value at the same placement. -/
theorem wireValue_eq_rpow (e : Fin 3) {n : ℕ} (hn : 0 < n) :
    (φ.wireValue e n : ℝ) = (n : ℝ) ^ Real.logb 2 (φ.wireValue e 2) := by
  exact dimension_value_eq_rpow (v := fun q => (φ.wireValue e q : ℝ))
    (fun _ _ hij => by exact_mod_cast φ.wireValue_mono e hij)
    (by simp [φ.wireValue_one]) (fun m q => by simp [φ.wireValue_mul]) hn

/-- Formula for the logarithmic price of a wire on any of the three edges. -/
theorem logb_wireValue (e : Fin 3) {n : ℕ} (hn : 0 < n) :
    Real.logb 2 (φ.wireValue e n) = Real.logb 2 (φ.wireValue e 2) * Real.logb 2 n := by
  rw [φ.wireValue_eq_rpow e hn, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]

end RankFunctional

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteRankFunctional
section
/-! # Evaluating three-site tensors at a finite-site spectral point

The site-indexed coefficient convention and the curried convention used by
matrix multiplication describe the same three-index arrays. In particular,
their products, diagonals, and three local restricting maps agree after
relabeling coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

open MatrixMultiplication.Foundation
open scoped BigOperators Classical NNReal
noncomputable section

def tuple {A : Fin 3 → Type*} (x : A 0) (y : A 1) (z : A 2) : ∀ i, A i :=
  Fin.cons x (Fin.cons y (Fin.cons z (fun i => i.elim0)))

private def coords (A : Fin 3 → Type*) : (∀ i, A i) ≃ A 0 × A 1 × A 2 :=
  (Fin.consEquiv A).symm.trans ((Equiv.refl _).prodCongr (piFinTwoEquiv _))

variable {F : Type*} [CommSemiring F] {X Y Z U V W : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]

/-- Regard a matrix-multiplication coefficient array as a tensor on three sites. -/
def ofThree (T : Tensor F X Y Z) : Raw (Fin 3) F where
  Leg := ![X, Y, Z]
  finiteLeg := tuple (inferInstanceAs (Fintype X)) (inferInstanceAs (Fintype Y)) (inferInstanceAs (Fintype Z))
  coeff := fun x => T (x 0) (x 1) (x 2)

/-- Local restriction agrees in the curried and site-indexed conventions. -/
theorem ofThree_restrict (T : Tensor F X Y Z) (A : U → X → F) (B : V → Y → F) (C : W → Z → F) :
    (ofThree (Tensor.restrict A B C T)).Restricts (ofThree T) := by
  let : DecidableEq (Fin 3) := fun i j => Classical.propDecidable (i = j)
  let M : ∀ i, (ofThree (Tensor.restrict A B C T)).Leg i → (ofThree T).Leg i → F := tuple A B C
  refine ⟨M, fun p => ?_⟩
  change (∑ x, ∑ y, ∑ z, A (p 0) x * B (p 1) y * C (p 2) z * T x y z) =
    ∑ q : (i : Fin 3) → (ofThree T).Leg i, T (q 0) (q 1) (q 2) * ∏ i, M i (p i) (q i)
  let e := coords (ofThree T).Leg
  calc
    _ = ∑ q : X × Y × Z, A (p 0) q.1 * B (p 1) q.2.1 * C (p 2) q.2.2 * T q.1 q.2.1 q.2.2 := by
      simp only [Fintype.sum_prod_type]
    _ = _ := by
      apply Fintype.sum_equiv e.symm
      intro q
      simp only [Fin.prod_univ_three]
      change A (p 0) q.1 * B (p 1) q.2.1 * C (p 2) q.2.2 * T q.1 q.2.1 q.2.2 =
        T q.1 q.2.1 q.2.2 * (A (p 0) q.1 * B (p 1) q.2.1 * C (p 2) q.2.2)
      ac_rfl

/-- The grouped tensor product in both coordinate conventions pairs the same three indices. -/
theorem ofThree_product (T : Tensor F X Y Z) (S : Tensor F U V W) :
    (ofThree (Tensor.product T S)).Equivalent ((ofThree T).mul (ofThree S)) := by
  let e : ∀ i, (ofThree (Tensor.product T S)).Leg i ≃ ((ofThree T).mul (ofThree S)).Leg i :=
    tuple (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  apply Raw.reindex_equivalent e
  intro p
  rfl

private theorem diagonal_eq_sum {α : Type} [Fintype α] [DecidableEq α] (q : Fin 3 → α) :
    (if q 0 = q 1 ∧ q 0 = q 2 then (1 : F) else 0) =
      ∑ a : α, @ite F (q = fun _ => a) (Classical.propDecidable _) 1 0 := by
  have eq (a : α) : q = (fun _ => a) ↔ q 0 = a ∧ q 1 = a ∧ q 2 = a := by
    simp [funext_iff, Fin.forall_fin_succ]
  simp_rw [eq]
  rw [Finset.sum_eq_single (q 0)]
  · simp [eq_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- The full diagonal in the rank model is the common-label site diagonal. -/
theorem ofThree_diagonal (α : Type) [Fintype α] [DecidableEq α] :
    (ofThree (Tensor.diagonal (K := F) α)).Equivalent (Raw.diagonal (Fin 3) F α) := by
  let e : ∀ i, (ofThree (Tensor.diagonal (K := F) α)).Leg i ≃ α :=
    tuple (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  apply Raw.reindex_equivalent e
  intro x
  exact diagonal_eq_sum (F := F) (fun i => e i (x i))

/-- Evaluation at a normalized three-site spectral point gives the multiplicative,
restriction-monotone functional used for the rectangular rank bounds. -/
def rankFunctionalOfSpectrum {K : Type*} [Field K]
    (f : normalizedSpectrum (fun x y : TensorClass.{0} (Fin 3) K => x ≤ y)) : RankFunctional K where
  value T := f.1 (ofRaw (ofThree T))
  diagonal r := by
    rw [ofRaw_eq_iff.mpr (ofThree_diagonal (F := K) (Fin r)), ofRaw_diagonal_fin_eq_natCast]
    exact map_natCast (normalizedSpectrum.toRingHom f) r
  product T S := by
    rw [ofRaw_eq_iff.mpr (ofThree_product T S), ofRaw_mul]
    exact f.2.2.2.2.1 _ _
  restrict_le T A B C := f.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr (ofThree_restrict T A B C))

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PowerClosure
section
/-! # Closure of the tensor-power span

Every linear equation on a tensor power pulls back to a polynomial equation
on the original tensor. Thus membership in a fixed linear span extends to the
Zariski closure of a rank locus.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

variable {K X Y Z : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype Z]

private theorem power_dual_is_polynomial (n : ℕ)
    (f : Module.Dual K (Tensor K (Fin n → X) (Fin n → Y) (Fin n → Z))) :
    ∃ p : MvPolynomial (X × Y × Z) K, ∀ S : Tensor K X Y Z,
      tensorEval S p = f (Tensor.power S n) := by
  classical
  let e (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) :
      Tensor K (Fin n → X) (Fin n → Y) (Fin n → Z) :=
    fun x' y' z' => if x = x' ∧ y = y' ∧ z = z' then 1 else 0
  refine ⟨∑ x, ∑ y, ∑ z, MvPolynomial.C (f (e x y z)) *
    ∏ i : Fin n, MvPolynomial.X (x i, y i, z i), ?_⟩
  intro S
  have he : Tensor.power S n =
      ∑ x, ∑ y, ∑ z, (Tensor.power S n x y z) • e x y z := by
    funext x' y' z'
    simp [e, Finset.sum_apply, Pi.smul_apply, ite_and]
  rw [he]
  simp [tensorEval, Tensor.power, mul_comm]

/-- A linear span containing all powers of tensors of rank at most `r`
contains the powers of tensors in the Zariski closure of that rank locus. -/
theorem power_mem_span_of_closure {ι : Type*} {r n : ℕ} {T : Tensor K X Y Z}
    (hT : ∀ p : MvPolynomial (X × Y × Z) K,
      (∀ S : Tensor K X Y Z, S.RankAtMost r → tensorEval S p = 0) → tensorEval T p = 0)
    (W : ι → Tensor K (Fin n → X) (Fin n → Y) (Fin n → Z))
    (hW : ∀ S : Tensor K X Y Z, S.RankAtMost r →
      Tensor.power S n ∈ Submodule.span K (Set.range W)) :
    Tensor.power T n ∈ Submodule.span K (Set.range W) := by
  by_contra hn
  obtain ⟨f, hf, hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨p, hp⟩ := power_dual_is_polynomial n f
  apply hf
  rw [← hp]
  apply hT
  intro S hS
  rw [hp, ← Submodule.mem_bot K, ← hker]
  exact ⟨_, hW S hS, rfl⟩

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpanDescent
section
/-! # Descent of a linear span in a fixed tensor format

A linear retraction from the algebraic closure onto the ground field recovers
a ground-field expansion from a linear combination of scalar-extended tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

variable {F X Y Z I : Type*} [Field F] [Fintype I]

/-- A linear dependence expressing a ground tensor in the span of ground
tensors descends from the algebraic closure. -/
theorem mem_span_of_toAlgebraicClosure_mem_span (T : Tensor F X Y Z)
    (W : I → Tensor F X Y Z)
    (h : toAlgebraicClosure T ∈
      Submodule.span (AlgebraicClosure F) (Set.range (fun i => toAlgebraicClosure (W i)))) :
    T ∈ Submodule.span F (Set.range W) := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap F (AlgebraicClosure F)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F (AlgebraicClosure F)).injective)
  have retract (t : F) : l (algebraMap F (AlgebraicClosure F) t) = t :=
    LinearMap.congr_fun hl t
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨fun i => l (a i), ?_⟩
  funext x y z
  have ha' := congrArg (fun S : Tensor (AlgebraicClosure F) X Y Z => S x y z) ha
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toAlgebraicClosure] at ha' ⊢
  obtain he := congrArg l ha'
  rw [map_sum, retract] at he
  convert he using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (a i), ← Algebra.smul_def, l.map_smul]
  exact mul_comm _ _

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.RankGrowth
section
/-! # Polynomial factors in tensor-power rank bounds -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Filter MatrixMultiplication.Foundation
open scoped Topology

section

variable {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y]

/-- A polynomial overhead in a uniform tensor-power algorithm disappears
on taking the asymptotic rank. -/
theorem asymptoticRank_le_of_polynomial_power_bound (T : Tensor F X Y Z) (r D : ℕ)
    (h : ∀ n : ℕ, tensorRank (Tensor.power T n) ≤ (n + 1)^D * r^n) :
    asymptoticRank T ≤ r := by
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hpoly : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ ((D : ℝ) / n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_div_mul_add D 1 (-1) zero_ne_one).comp hbase
  have hlim := hpoly.mul_const (r : ℝ)
  rw [one_mul] at hlim
  apply le_of_tendsto_of_tendsto (tendsto_tensorRank_power_root T) hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hcast : (tensorRank (Tensor.power T n) : ℝ) ≤ ((n : ℝ) + 1)^D * (r : ℝ)^n := by
    exact_mod_cast h n
  calc
    _ ≤ (((n : ℝ) + 1)^D * (r : ℝ)^n) ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) hcast (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.pow_rpow_inv_natCast (by positivity) hn.ne',
        ← Real.rpow_natCast_mul (by positivity), div_eq_mul_inv]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FiniteExtensionRank
section
/-! # Tensor rank under finite scalar extension

Expand two sites of a decomposition in a fixed basis of the extension.
A linear retraction of the field inclusion contracts the third site.
The dimension cost is constant across tensor powers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation Filter
open scoped Topology

section

variable {F K X Y Z : Type*} [Field F] [Field K] [Algebra F K]

/-- Kronecker powers commute with entrywise scalar extension. -/
theorem power_scalarExtension (T : Tensor F X Y Z) (n : ℕ) :
    Tensor.power (fun x y z => algebraMap F K (T x y z)) n =
      fun x y z => algebraMap F K (Tensor.power T n x y z) := by
  funext x y z
  simp [Tensor.power]

/-- A finite extension of degree `d` saves at most a factor of `d²` in tensor rank. -/
theorem rankAtMost_of_finiteExtension [FiniteDimensional F K] {T : Tensor F X Y Z}
    {r : ℕ} (h : Tensor.RankAtMost (fun x y z => algebraMap F K (T x y z)) r) :
    Tensor.RankAtMost T (r * (Module.finrank F K) ^ 2) := by
  classical
  let d := Module.finrank F K
  let b := Module.finBasis F K
  obtain ⟨P, hP⟩ := (Algebra.linearMap F K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective F K))
  obtain ⟨A, B, C, hABC⟩ := h
  let a (j : Fin r × Fin d × Fin d) (x : X) := b.repr (A j.1 x) j.2.1
  let a' (j : Fin r × Fin d × Fin d) (y : Y) := b.repr (B j.1 y) j.2.2
  let c (j : Fin r × Fin d × Fin d) (z : Z) := P (b j.2.1 * b j.2.2 * C j.1 z)
  have hterm (i : Fin r) (x : X) (y : Y) (z : Z) :
      P (Tensor.rankOne (A i) (B i) (C i) x y z) =
      ∑ j : Fin d, ∑ k : Fin d, Tensor.rankOne (a (i,j,k)) (a' (i,j,k)) (c (i,j,k)) x y z := by
    unfold Tensor.rankOne
    conv_lhs => rw [← b.sum_repr (A i x), ← b.sum_repr (B i y)]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, a, a', c,
      smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
    rfl
  have heq : T = fun x y z => ∑ j, Tensor.rankOne (a j) (a' j) (c j) x y z := by
    funext x y z
    have he := LinearMap.congr_fun hP (T x y z)
    change P (algebraMap F K (T x y z)) = T x y z at he
    rw [← he, congrFun (congrFun (congrFun hABC x) y) z, map_sum]
    simp only [Fintype.sum_prod_type, hterm]
  rw [heq]
  simpa only [Fintype.card_prod, Fintype.card_fin, sq, d] using
    Tensor.rankAtMost_sum_rankOne a a' c

variable [Fintype X] [Fintype Y]

/-- A constant factor in a tensor-power rank bound disappears under roots. -/
theorem asymptoticRank_le_of_power_bound (T : Tensor F X Y Z) {C r : ℕ}
    (hC : 0 < C) (h : ∀ n : ℕ, tensorRank (Tensor.power T n) ≤ C * r ^ n) :
    asymptoticRank T ≤ r := by
  have hc : Tendsto (fun n : ℕ => (C : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hcont := Real.continuousAt_const_rpow (a := (C : ℝ)) (b := 0) (by positivity)
    simpa only [Real.rpow_zero, Function.comp_def] using
      hcont.tendsto.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hlim := hc.mul_const (r : ℝ)
  rw [one_mul] at hlim
  apply le_of_tendsto_of_tendsto (tendsto_tensorRank_power_root T) hlim
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  calc
    (tensorRank (Tensor.power T n) : ℝ) ^ ((n : ℝ)⁻¹) ≤
        ((C : ℝ) * (r : ℝ) ^ n) ^ ((n : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast h n) (by positivity)
    _ = (C : ℝ) ^ ((n : ℝ)⁻¹) * r := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.pow_rpow_inv_natCast (by positivity) hn]

/-- Any exact decomposition over a finite extension bounds the asymptotic rank
over the original field. -/
theorem asymptoticRank_le_of_finiteExtension [FiniteDimensional F K] {T : Tensor F X Y Z}
    {r : ℕ} (h : Tensor.RankAtMost (fun x y z => algebraMap F K (T x y z)) r) :
    asymptoticRank T ≤ r := by
  apply asymptoticRank_le_of_power_bound T (C := (Module.finrank F K) ^ 2)
    (pow_pos Module.finrank_pos 2)
  intro n
  have hpow := h.power n
  rw [power_scalarExtension] at hpow
  simpa only [mul_comm] using tensorRank_le_of_rankAtMost (rankAtMost_of_finiteExtension hpow)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PowerRank
section
/-! # Powers of asymptotic tensor rank

Flattening a rectangular array of indices identifies iterated powers with a
single Kronecker power. The rank-root limit along the multiples of a positive
integer then gives the corresponding power of asymptotic rank.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Filter MatrixMultiplication.Foundation
open scoped Topology

section

variable {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y]

private def flattenWord {A : Type*} (k n : ℕ) :
    (Fin k → Fin n → A) ≃ (Fin (k * n) → A) where
  toFun x i := x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun x i j := x (finProdFinEquiv (i, j))
  left_inv x := by funext i j; simp
  right_inv x := by funext i; exact congrArg x (finProdFinEquiv.apply_symm_apply i)

/-- Iterated tensor powers have the rank of the power at the product of their indices. -/
theorem tensorRank_power_power (T : Tensor F X Y Z) (n k : ℕ) :
    tensorRank (Tensor.power (Tensor.power T n) k) = tensorRank (Tensor.power T (k * n)) := by
  have heq : Tensor.power (Tensor.power T n) k = Tensor.pullback
      (flattenWord k n) (flattenWord k n) (flattenWord k n) (Tensor.power T (k * n)) := by
    funext x y z
    simp only [Tensor.power, Tensor.pullback]
    rw [← Fintype.prod_prod_type']
    exact finProdFinEquiv.symm.prod_comp
      (fun i : Fin k × Fin n => T (x i.1 i.2) (y i.1 i.2) (z i.1 i.2)) |>.symm
  apply le_antisymm
  · rw [heq]
    exact tensorRank_le_of_rankAtMost ((rankAtMost_tensorRank _).pullback _ _ _)
  · apply tensorRank_le_of_rankAtMost
    have h := (rankAtMost_tensorRank (Tensor.power (Tensor.power T n) k)).pullback
      (flattenWord k n).symm (flattenWord k n).symm (flattenWord k n).symm
    convert h using 1
    funext x y z
    simp [heq, Tensor.pullback]

private theorem tensorRank_power_zero (T : Tensor F X Y Z) :
    tensorRank (Tensor.power T 0) = 1 := by
  apply le_antisymm
  · apply tensorRank_le_of_rankAtMost
    convert Tensor.rankOne_rankAtMost (fun _ => (1 : F)) (fun _ => (1 : F)) (fun _ => (1 : F))
      using 1
    funext x y z
    simp [Tensor.rankOne, Tensor.power]
  · by_contra! h
    have hz := rankAtMost_tensorRank (Tensor.power T 0)
    rw [show tensorRank (Tensor.power T 0) = 0 by omega] at hz
    obtain ⟨_, _, _, hzero⟩ := hz
    have he := congrFun (congrFun (congrFun hzero Fin.elim0) Fin.elim0) Fin.elim0
    simp [Tensor.power] at he

/-- Asymptotic rank is multiplicative on powers, including the zeroth power. -/
theorem asymptoticRank_power (T : Tensor F X Y Z) (n : ℕ) :
    asymptoticRank (Tensor.power T n) = asymptoticRank T ^ n := by
  apply tendsto_nhds_unique (tendsto_tensorRank_power_root _)
  by_cases hn : n = 0
  · subst n
    simp [tensorRank_power_power, tensorRank_power_zero]
  · have hseq : Tendsto (fun k : ℕ => k * n) atTop atTop := by
      apply tendsto_atTop_mono (f := id) _ tendsto_id
      intro k
      exact Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hn)
    apply (((tendsto_tensorRank_power_root T).comp hseq).pow n).congr
    intro k
    simp only [Function.comp_apply, tensorRank_power_power, Nat.cast_mul]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    congr 1
    rw [mul_inv_rev]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.AlgebraicExtensionRank
section
/-! # Asymptotic rank is invariant under algebraic scalar extension

A decomposition of a fixed power has only finitely many coefficients.
Over an algebraic extension they lie in a finite-dimensional intermediate
field, so the finite-extension estimate applies to that power.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

section

variable {F K X Y Z : Type*} [Field F] [Field K] [Algebra F K]

variable [Fintype X] [Fintype Y]

/-- Exact rank does not increase under extension, hence neither does
asymptotic rank. -/
theorem asymptoticRank_map_le (T : Tensor F X Y Z) :
    asymptoticRank (fun x y z => algebraMap F K (T x y z)) ≤ asymptoticRank T := by
  let U := fun x y z => algebraMap F K (T x y z)
  apply le_ciInf
  intro n
  have h := tensorRank_le_of_rankAtMost
    ((rankAtMost_tensorRank (Tensor.power T (n+1))).map (algebraMap F K))
  rw [← power_scalarExtension] at h
  apply (ciInf_le (f := fun k : ℕ => (tensorRank (Tensor.power U (k+1)) : ℝ) ^ ((k+1:ℝ)⁻¹))
    ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩ n).trans
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact_mod_cast h

/-- An algebraic extension leaves the asymptotic rank of every finite tensor unchanged. -/
theorem asymptoticRank_map_eq_of_isAlgebraic [Algebra.IsAlgebraic F K] [Finite Z]
    (T : Tensor F X Y Z) :
    asymptoticRank (fun x y z => algebraMap F K (T x y z)) = asymptoticRank T := by
  apply le_antisymm (asymptoticRank_map_le T)
  apply le_ciInf
  intro n
  let U := fun x y z => algebraMap F K (T x y z)
  let r := tensorRank (Tensor.power U (n+1))
  have h : Tensor.RankAtMost (fun x y z => algebraMap F K (Tensor.power T (n+1) x y z)) r := by
    rw [← power_scalarExtension]
    exact rankAtMost_tensorRank _
  obtain ⟨S, hS, hfin⟩ := exists_finiteDimensional_rankAtMost h
  have hle := asymptoticRank_le_of_finiteExtension hfin
  rw [asymptoticRank_power] at hle
  have hroot := Real.rpow_le_rpow (pow_nonneg (asymptoticRank_nonneg T) (n+1)) hle
    (inv_nonneg.mpr (Nat.cast_nonneg (n+1)))
  rw [Real.pow_rpow_inv_natCast (asymptoticRank_nonneg _) (Nat.succ_ne_zero n)] at hroot
  simpa only [Nat.cast_add, Nat.cast_one] using hroot

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0088
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteFlatteningOperations
section
/-! # Additivity of bipartite flattening rank

Rows and columns of a tensor direct sum have tags at each site. Across a proper
cut the two homogeneous tags on each side select a block diagonal submatrix.
All remaining rows and columns vanish.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

noncomputable section

section

/-- Deleting all-zero rows and columns preserves the rank. -/
private theorem rank_eq_rank_on_support {K R C R' C' : Type*} [Field K]
    [Fintype R'] [Fintype C'] [Fintype C] (M : Matrix R C K)
    (r : R' ↪ R) (c : C' ↪ C)
    (hr : ∀ x ∉ Set.range r, ∀ y, M x y = 0)
    (hc : ∀ y ∉ Set.range c, ∀ x, M x y = 0) :
    M.rank = (M.submatrix r c).rank := by
  classical
  let P : Matrix R R' K := fun i a => if i = r a then 1 else 0
  let Q : Matrix C' C K := fun b j => if c b = j then 1 else 0
  have left (x : R) (b : C') : (P * M.submatrix r c) x b = M x (c b) := by
    rw [Matrix.mul_apply]
    by_cases hx : x ∈ Set.range r
    · obtain ⟨a, rfl⟩ := hx
      simp [P, Matrix.submatrix, r.injective.eq_iff, ite_mul]
    · have h (a : R') : x ≠ r a := fun e => hx ⟨a, e.symm⟩
      simp [P, h, hr _ hx]
  have eq : M = P * M.submatrix r c * Q := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [left]
    by_cases hy : y ∈ Set.range c
    · obtain ⟨b, rfl⟩ := hy
      simp [Q, c.injective.eq_iff, mul_ite]
    · have h (b : C') : c b ≠ y := fun e => hy ⟨b, e⟩
      simp [Q, h, hc _ hy]
  exact le_antisymm (calc
    M.rank = (P * M.submatrix r c * Q).rank := congrArg Matrix.rank eq
    _ ≤ (P * M.submatrix r c).rank := Matrix.rank_mul_le_left _ _
    _ ≤ _ := Matrix.rank_mul_le_right _ _) (Matrix.rank_submatrix_le M r c)

namespace SiteTensor

/-- Include the two homogeneous tag assignments in all assignments on one side. -/
private def homogeneousTags {J : Type*} [Nonempty J] (A B : J → Type*) :
    ((∀ j, A j) ⊕ (∀ j, B j)) ↪ (∀ j, A j ⊕ B j) where
  toFun := Sum.elim (fun a j => Sum.inl (a j)) (fun b j => Sum.inr (b j))
  inj' := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (funext fun j => Sum.inl.inj (congrFun h j))
    · cases congrFun h (Classical.arbitrary J)
    · cases congrFun h (Classical.arbitrary J)
    · exact congrArg Sum.inr (funext fun j => Sum.inr.inj (congrFun h j))

@[simp] private theorem homogeneousTags_inl {J : Type*} [Nonempty J] (A B : J → Type*)
    (a : ∀ j, A j) (j : J) : homogeneousTags A B (Sum.inl a) j = Sum.inl (a j) := rfl

@[simp] private theorem homogeneousTags_inr {J : Type*} [Nonempty J] (A B : J → Type*)
    (b : ∀ j, B j) (j : J) : homogeneousTags A B (Sum.inr b) j = Sum.inr (b j) := rfl

variable {I K : Type*} {A B : I → Type*}
variable (s : I → Prop) [DecidablePred s] [Fintype I] [Field K]
variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

open Crossing

/-- Across a cut with sites on each side the two summands give independent
diagonal blocks. -/
theorem cutMatrix_rank_sumCoeff [Nonempty {i // s i}] [Nonempty {i // ¬ s i}]
    (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) :
    (cutMatrix s (sumCoeff T U)).rank = (cutMatrix s T).rank + (cutMatrix s U).rank := by
  classical
  let : Nonempty I := ⟨(Classical.arbitrary {i // s i}).val⟩
  let r := homogeneousTags (fun i : {i // s i} => A i) (fun i => B i)
  let c := homogeneousTags (fun i : {i // ¬ s i} => A i) (fun i => B i)
  let M := cutMatrix s (sumCoeff T U)
  have support (x y) (h : x ∉ Set.range r ∨ y ∉ Set.range c) : M x y = 0 := by
    apply sumCoeff_mixed
    · intro a he
      have e := (cutEquiv s (fun i => A i ⊕ B i)).apply_symm_apply (x,y)
      rw [← he] at e
      exact h.elim (fun hx => hx ⟨Sum.inl (fun i => a i), congrArg Prod.fst e⟩)
        (fun hy => hy ⟨Sum.inl (fun i => a i), congrArg Prod.snd e⟩)
    · intro b he
      have e := (cutEquiv s (fun i => A i ⊕ B i)).apply_symm_apply (x,y)
      rw [← he] at e
      exact h.elim (fun hx => hx ⟨Sum.inr (fun i => b i), congrArg Prod.fst e⟩)
        (fun hy => hy ⟨Sum.inr (fun i => b i), congrArg Prod.snd e⟩)
  have block : M.submatrix r c = Matrix.fromBlocks (cutMatrix s T) 0 0 (cutMatrix s U) := by
    ext x y
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        change sumCoeff T U _ = T _
        convert sumCoeff_inl T U ((cutEquiv s A).symm (x,y)) using 1
        congr 1
        funext i
        by_cases hi : s i <;> simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
          r, c, hi]
      | inr y =>
        apply sumCoeff_mixed
        · intro a he
          have h := congrFun he (Classical.arbitrary {i // ¬ s i}).val
          simp [r, c, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
            (Classical.arbitrary {i // ¬ s i}).property] at h
        · intro b he
          have h := congrFun he (Classical.arbitrary {i // s i}).val
          simp [r, c, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
            (Classical.arbitrary {i // s i}).property] at h
    | inr x =>
      cases y with
      | inl y =>
        apply sumCoeff_mixed
        · intro a he
          have h := congrFun he (Classical.arbitrary {i // s i}).val
          simp [r, c, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
            (Classical.arbitrary {i // s i}).property] at h
        · intro b he
          have h := congrFun he (Classical.arbitrary {i // ¬ s i}).val
          simp [r, c, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
            (Classical.arbitrary {i // ¬ s i}).property] at h
      | inr y =>
        change sumCoeff T U _ = U _
        convert sumCoeff_inr T U ((cutEquiv s B).symm (x,y)) using 1
        congr 1
        funext i
        by_cases hi : s i <;> simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
          r, c, hi]
  change M.rank = _
  rw [rank_eq_rank_on_support M r c (fun x hx y => support x y (Or.inl hx))
    (fun y hy x => support x y (Or.inr hy)), block, rank_fromBlocks_diagonal]

namespace Raw

universe v

/-- The zero tensor gives the zero matrix across every cut. -/
theorem cutMatrix_rank_zero (F : Type*) [Field F] :
    (cutMatrix s (zero.{v} I F).coeff).rank = 0 :=
  Matrix.rank_zero

/-- Each side of the scalar unit has just one coordinate tuple. -/
theorem cutMatrix_rank_one (F : Type*) [Field F] :
    (cutMatrix s (one.{v} I F).coeff).rank = 1 := by
  classical
  let r : ({i // s i} → PUnit.{v+1}) ≃ Unit := Equiv.ofUnique _ _
  let c : ({i // ¬s i} → PUnit.{v+1}) ≃ Unit := Equiv.ofUnique _ _
  have eq : cutMatrix s (one.{v} I F).coeff = (1 : Matrix Unit Unit F).submatrix r c := by
    ext x y
    change 1 = (1 : Matrix Unit Unit F) (r x) (c y)
    simp
  rw [eq]
  exact (Matrix.rank_submatrix (1 : Matrix Unit Unit F) r c).trans
    ((Matrix.rank_one (R := F)).trans Fintype.card_unit)

end Raw

end SiteTensor

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteFlatteningProduct
section
/-! # Multiplicativity of matrix rank across a cut of tensor sites -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical Kronecker
noncomputable section

namespace SiteTensor

open Crossing

variable {I K : Type*} (s : I → Prop) [DecidablePred s]
  {A B : I → Type*}

/-- Flattening a sitewise tensor product pairs the row coordinates of its two
factors, and likewise pairs their column coordinates. -/
theorem cutMatrix_product [Mul K] (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) :
    cutMatrix s (fun z : ∀ i, A i × B i ↦ T (fun i ↦ (z i).1) * U (fun i ↦ (z i).2)) =
      ((cutMatrix s T) ⊗ₖ (cutMatrix s U)).submatrix
        (Equiv.arrowProdEquivProdArrow {i // s i} (fun i ↦ A i.val) (fun i ↦ B i.val))
        (Equiv.arrowProdEquivProdArrow {i // ¬s i} (fun i ↦ A i.val) (fun i ↦ B i.val)) := by
  ext r c
  change T _ * U _ = T _ * U _
  apply congrArg₂ (· * ·)
  · apply congrArg T
    funext i
    by_cases h : s i <;> simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, h,
      Equiv.arrowProdEquivProdArrow]
  · apply congrArg U
    funext i
    by_cases h : s i <;> simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, h,
      Equiv.arrowProdEquivProdArrow]

/-- The flattening rank across any fixed cut is multiplicative under sitewise
tensor product. -/
theorem cutMatrix_rank_product [Field K] [Fintype I] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) :
    (cutMatrix s (fun z : ∀ i, A i × B i ↦ T (fun i ↦ (z i).1) * U (fun i ↦ (z i).2))).rank =
      (cutMatrix s T).rank * (cutMatrix s U).rank := by
  rw [cutMatrix_product, Matrix.rank_submatrix, rank_kronecker]

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CutSpectrum
section
/-! # Spectral points from proper bipartitions of the sites

The flattening rank depends only on the mutual-restriction class. Each proper
bipartition gives a normalized spectral point over any field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal Classical

noncomputable section

namespace SiteTensor

universe v u w

open Crossing

variable {I : Type u} (s : I → Prop) [DecidablePred s] [Fintype I] (K : Type w) [Field K]

/-- The matrix rank across the cut of a tensor class. -/
def cutRank : TensorClass.{v} I K → ℕ :=
  Quotient.lift (fun X : Raw.{v} I K => (cutMatrix s X.coeff).rank) fun X Y h =>
    le_antisymm (cutMatrix_rank_le_of_restriction s X.coeff Y.coeff h.1)
      (cutMatrix_rank_le_of_restriction s Y.coeff X.coeff h.2)

@[simp] theorem cutRank_ofRaw (X : Raw.{v} I K) :
    cutRank s K (ofRaw X) = (cutMatrix s X.coeff).rank := rfl

/-- Across every cut restriction induces a matrix rank comparison. -/
theorem monotone_cutRank : Monotone (cutRank.{v} s K) := by
  intro x y
  refine Quotient.inductionOn₂ x y fun X Y h => ?_
  exact cutMatrix_rank_le_of_restriction s X.coeff Y.coeff h

variable [Nonempty I] [Nonempty {i // s i}] [Nonempty {i // ¬ s i}]

/-- The normalized spectral point associated to a proper cut. -/
def cutSpectrum : normalizedSpectrum (fun x y : TensorClass.{v} I K => x ≤ y) := by
  refine ⟨fun x => (cutRank s K x : ℝ≥0), ?_, ?_, ?_, ?_, ?_⟩
  · change ((cutMatrix s (Raw.zero.{v} I K).coeff).rank : ℝ≥0) = 0
    rw [Raw.cutMatrix_rank_zero, Nat.cast_zero]
  · change ((cutMatrix s (Raw.one.{v} I K).coeff).rank : ℝ≥0) = 1
    rw [Raw.cutMatrix_rank_one, Nat.cast_one]
  · intro x y
    refine Quotient.inductionOn₂ x y fun X Y => ?_
    change ((cutMatrix s (sumCoeff X.coeff Y.coeff)).rank : ℝ≥0) =
      ((cutMatrix s X.coeff).rank : ℝ≥0) + (cutMatrix s Y.coeff).rank
    exact_mod_cast cutMatrix_rank_sumCoeff s X.coeff Y.coeff
  · intro x y
    refine Quotient.inductionOn₂ x y fun X Y => ?_
    change ((cutMatrix s (X.mul Y).coeff).rank : ℝ≥0) =
      ((cutMatrix s X.coeff).rank : ℝ≥0) * (cutMatrix s Y.coeff).rank
    exact_mod_cast cutMatrix_rank_product s X.coeff Y.coeff
  · exact fun x y h => Nat.cast_le.mpr ((monotone_cutRank s K) h)

@[simp] theorem cutSpectrum_ofRaw (X : Raw.{v} I K) :
    (cutSpectrum s K).val (ofRaw X) = ((cutMatrix s X.coeff).rank : ℝ≥0) := rfl

/-- Every site set with at least two sites admits a normalized spectral point. -/
theorem spectrum_nonempty (I : Type u) [Fintype I] [Nontrivial I] (K : Type w) [Field K] :
    (normalizedSpectrum (fun x y : TensorClass.{v} I K => x ≤ y)).Nonempty := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  let s (x : I) := x = i
  let : Nonempty {x // s x} := ⟨⟨i, rfl⟩⟩
  let : Nonempty {x // ¬ s x} := ⟨⟨j, Ne.symm hij⟩⟩
  exact Set.nonempty_of_mem (cutSpectrum.{v} s K).property

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.WireCutRank
section
/-! # Matrix rank of a wire across a cut -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical NNReal
noncomputable section

namespace Crossing

variable {I K : Type*} [Fintype I] [Field K] (s : I → Prop) [DecidablePred s]

/-- The cut matrix of a sum of basis tensors factors through a matrix index for
the labels of the summands. -/
theorem cutMatrix_rank_basisTensor_le {A : I → Type*} [∀ i, Fintype (A i)]
    {L : Type*} [Fintype L] (term : L → ∀ i, A i) :
    (cutMatrix s (basisTensor (F := K) term)).rank ≤ Fintype.card L := by
  classical
  let P : Matrix (∀ i : {i // s i}, A i) L K := fun x a ↦
    if x = (cutEquiv s A (term a)).1 then 1 else 0
  let Q : Matrix L (∀ i : {i // ¬ s i}, A i) K := fun a y ↦
    if y = (cutEquiv s A (term a)).2 then 1 else 0
  have fac : cutMatrix s (basisTensor (F := K) term) = P * Q := by
    ext x y
    simp only [Matrix.mul_apply, cutMatrix, basisTensor]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hx : x = (cutEquiv s A (term a)).1 <;>
      simp only [Equiv.symm_apply_eq, Prod.ext_iff, P, Q, hx] <;> simp
  rw [fac]
  exact (Matrix.rank_mul_le_left _ _).trans P.rank_le_card_width

namespace Wire

variable (e : Wire I)

private def sideTerm (a : Fin e.width → Bool) (j : {i // s i}) : e.Leg j :=
  e.basisTerm a j

omit [Fintype I] [DecidablePred s] in
private theorem sideTerm_injective (h : s e.left ∨ s e.right) :
    Function.Injective (sideTerm s e) := by
  intro a b he
  funext t
  rcases h with hl | hr
  · exact congrFun (congrFun he ⟨e.left, hl⟩) ⟨t, Or.inl rfl⟩
  · exact congrFun (congrFun he ⟨e.right, hr⟩) ⟨t, Or.inr rfl⟩

private theorem side_card_le_one (hl : ¬ s e.left) (hr : ¬ s e.right) :
    Fintype.card (∀ i : {i // s i}, e.Leg i) ≤ 1 := by
  apply Fintype.card_le_one_iff.mpr
  intro a b
  funext j t
  rcases t.property with h | h
  · exact (hl (h ▸ j.property)).elim
  · exact (hr (h ▸ j.property)).elim

/-- A wire on the same side of a cut has flattening rank one. A cut separating
the endpoints has one independent row and column for every bit string. -/
theorem cutMatrix_rank_basisTensor :
    (cutMatrix s (basisTensor (F := K) e.basisTerm)).rank =
      if (s e.left ↔ s e.right) then 1 else 2 ^ e.width := by
  classical
  let M := cutMatrix s (basisTensor (F := K) e.basisTerm)
  let row := sideTerm s e
  let col := sideTerm (fun i ↦ ¬ s i) e
  have entry (a b : Fin e.width → Bool) :
      M (row a) (col b) = ∑ c, if row a = row c ∧ col b = col c then 1 else (0 : K) := by
    simp only [M, cutMatrix, basisTensor]
    apply Finset.sum_congr rfl
    intro c _
    simp only [Equiv.symm_apply_eq, Prod.ext_iff]
    rfl
  have nz (a : Fin e.width → Bool) : M (row a) (col a) = 1 := by
    have inj (b : Fin e.width → Bool) : row a = row b ∧ col a = col b ↔ a = b := by
      constructor
      · rintro ⟨h, h'⟩
        by_cases hl : s e.left
        · exact sideTerm_injective s e (Or.inl hl) h
        · exact sideTerm_injective (fun i ↦ ¬s i) e (Or.inl hl) h'
      · rintro rfl
        exact ⟨rfl, rfl⟩
    simp [entry, inj]
  change M.rank = _
  split_ifs with same
  · apply le_antisymm
    · by_cases hl : s e.left
      · exact M.rank_le_card_width.trans (side_card_le_one (fun i ↦ ¬s i) e
          (not_not.mpr hl) (not_not.mpr (same.mp hl)))
      · exact M.rank_le_card_height.trans (side_card_le_one s e hl (hl ∘ same.mpr))
    · let a : Fin e.width → Bool := fun _ ↦ false
      have one : M.submatrix (fun _ : Unit ↦ row a) (fun _ : Unit ↦ col a) = 1 := by
        ext x y
        cases x
        cases y
        simpa [Matrix.one_apply, Matrix.submatrix] using nz a
      have h := M.rank_submatrix_le (fun _ : Unit ↦ row a) (fun _ : Unit ↦ col a)
      simpa [one] using h
  · have hr : Function.Injective row := sideTerm_injective s e (by tauto)
    have hc : Function.Injective col := sideTerm_injective (fun i ↦ ¬s i) e (by tauto)
    have diag : M.submatrix row col = 1 := by
      ext a b
      by_cases h : a = b
      · subst b
        simpa [Matrix.submatrix, Matrix.one_apply] using nz a
      · have off (c) : ¬(row a = row c ∧ col b = col c) :=
          fun hc' ↦ h ((hr hc'.1).trans (hc hc'.2).symm)
        simp [Matrix.submatrix, entry, off, h]
    apply le_antisymm
    · simpa using cutMatrix_rank_basisTensor_le (K := K) s e.basisTerm
    · simpa [diag] using M.rank_submatrix_le row col

open SiteTensor

/-- The width-bit equality tensor on the two endpoints, with scalar legs elsewhere. -/
def raw (K : Type*) [CommSemiring K] (e : Wire I) : Raw.{0} I K :=
  ⟨e.Leg, fun _ ↦ inferInstance, basisTensor e.basisTerm⟩

variable [Nonempty I] [Nonempty {i // s i}] [Nonempty {i // ¬s i}]

/-- A proper cut evaluates an internal wire to one and a crossing wire to its dimension. -/
theorem cutSpectrum_raw :
    (cutSpectrum s K).val (ofRaw (e.raw K)) =
      if (s e.left ↔ s e.right) then 1 else (2 : ℝ≥0) ^ e.width := by
  rw [cutSpectrum_ofRaw]
  change ((cutMatrix s (basisTensor (F := K) e.basisTerm)).rank : ℝ≥0) = _
  rw [cutMatrix_rank_basisTensor]
  split_ifs <;> simp

/-- The logarithmic cut price counts the number of bits crossing the cut at the given scale. -/
theorem rawLogPrice_cutSpectrum (c : ℝ) :
    rawLogPrice (cutSpectrum s K) c (e.raw K) =
      if (s e.left ↔ s e.right) then 0 else c * e.width := by
  rw [rawLogPrice, cutSpectrum_raw]
  split_ifs <;> simp [Real.logb_pow]

end Wire
end Crossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TensorFiniteDescent
section
/-! # Descending tensor restriction along finite scalar extensions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v
open scoped Classical
variable {I K L : Type*} [Fintype I] [Field K] [Field L] [Algebra K L]

/-- Expand a product of extension-field matrix entries in a fixed ground-field
basis and project its output back to the ground field. -/
private theorem retract_prod {D : Type*} [Fintype D] (b : Module.Basis D K L)
    (P : L →ₗ[K] K) (m : I → L) :
    P (∏ i, m i) = ∑ j : I → D, P (∏ i, b (j i)) * ∏ i, b.repr (m i) (j i) := by
  classical
  have hm (i : I) : m i = ∑ j, algebraMap K L (b.repr (m i) j) * b j := by
    simpa only [Algebra.smul_def] using (b.sum_repr (m i)).symm
  conv_lhs => arg 2; arg 2; ext i; rw [hm i]
  rw [Fintype.prod_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_mul_distrib, ← map_prod, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Multiplying by a ground scalar before retraction multiplies the output by
the same scalar. -/
private theorem retract_mul (P : L →ₗ[K] K) (a : K) (b : L) :
    P (algebraMap K L a * b) = a * P b := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- A restriction over a degree-`d` extension expands in a basis into at
most `d ^ card I` restrictions over the ground field. -/
private theorem descend_coefficients [Nonempty I] [FiniteDimensional K L]
    {X Y : Raw.{v} I K}
    (h : (X.mapScalars (algebraMap K L)).Restricts (Y.mapScalars (algebraMap K L))) :
    let D := Fin (Module.finrank K L)
    ∃ M : ∀ (_ : I → D) i, X.Leg i → Y.Leg i → K, ∀ x, X.coeff x =
      ∑ j : I → D, ∑ y, Y.coeff y * ∏ i, M j i (x i) (y i) := by
  classical
  let D := Fin (Module.finrank K L)
  let b := Module.finBasis K L
  obtain ⟨P, hP⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective K L))
  obtain ⟨N, hN⟩ := h
  let t := Classical.arbitrary I
  let M (j : I → D) (i : I) (x : X.Leg i) (y : Y.Leg i) :=
    (if t = i then P (∏ k, b (j k)) else 1) * b.repr (N i x y) (j i)
  refine ⟨M, fun x => ?_⟩
  have hx := LinearMap.congr_fun hP (X.coeff x)
  change P (algebraMap K L (X.coeff x)) = X.coeff x at hx
  have heq := hN x
  change algebraMap K L (X.coeff x) =
    ∑ y, algebraMap K L (Y.coeff y) * ∏ i, N i (x i) (y i) at heq
  rw [← hx, heq, map_sum]
  have hterm (y : ∀ i, Y.Leg i) := retract_prod b P (fun i => N i (x i) (y i))
  simp_rw [retract_mul, hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro y _
  simp only [M, Finset.prod_mul_distrib, Fintype.prod_ite_eq]

/-- A restriction after a finite field extension descends at a uniform
cost of at most the extension degree to the number of sites. -/
theorem le_nat_mul_of_finite_baseChange [Nonempty I] [FiniteDimensional K L]
    {X Y : TensorClass.{v} I K}
    (h : mapScalars (algebraMap K L) X ≤ mapScalars (algebraMap K L) Y) :
    X ≤ ((Module.finrank K L ^ Fintype.card I : ℕ) : TensorClass.{v} I K) * Y := by
  classical
  induction X using Quotient.inductionOn with | _ X
  induction Y using Quotient.inductionOn with | _ Y
  change (X.mapScalars (algebraMap K L)).Restricts (Y.mapScalars (algebraMap K L)) at h
  obtain ⟨M, hM⟩ := descend_coefficients h
  let W := I → Fin (Module.finrank K L)
  let A := ULift.{v} (Fin (Fintype.card W))
  let e : A ≃ W := Equiv.ulift.trans (Fintype.equivFin W).symm
  have hc : X.Restricts ((Raw.diagonal I K A).mul Y) := by
    apply Raw.restricts_diagonal_mul_of_coefficients
    refine ⟨fun a => M (e a), fun x => ?_⟩
    rw [hM]
    exact (e.sum_comp _).symm
  change ofRaw X ≤ _ * ofRaw Y
  simpa only [ofRaw_mul, ofRaw_diagonal_eq_natCast, A, W, Fintype.card_ulift,
    Fintype.card_fin, Fintype.card_fun] using ofRaw_le_iff.mpr hc

/-- Every ground spectral point respects restrictions between ground tensors
established over a finite extension. The degree cost is independent of the
power, and therefore disappears after taking roots. -/
theorem spectral_le_of_finite_baseChange [Nonempty I] [FiniteDimensional K L]
    (φ : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·))
    {X Y : TensorClass.{v} I K}
    (h : mapScalars (algebraMap K L) X ≤ mapScalars (algebraMap K L) Y) :
    φ.val X ≤ φ.val Y := by
  let ψ := normalizedSpectrum.toRingHom φ
  let C := Module.finrank K L ^ Fintype.card I
  have hpow (n : ℕ) : mapScalars (algebraMap K L) (X ^ n) ≤ mapScalars (algebraMap K L) (Y ^ n) := by
    simp only [map_pow]
    induction n with
    | zero => simp
    | succ n ih => simpa only [pow_succ] using mul_mono ih h
  apply nnreal_le_of_pow_le_polynomial_mul_pow C
  intro n hn
  have hh : ψ (X ^ n) ≤ ψ ((C : TensorClass.{v} I K) * Y ^ n) :=
    φ.property.2.2.2.2 _ _ (le_nat_mul_of_finite_baseChange (hpow n))
  rw [map_mul, map_pow, map_pow, map_natCast] at hh
  have hC : C ≤ (n + 1) ^ C :=
    C.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity))

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.TensorGroupAdd
section
/-! # Grouping a direct sum over occupied sites -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical

namespace SiteTensor.Raw

universe v

variable {I J K : Type*} [Fintype I] [Fintype J] [CommSemiring K]

/-- Grouping sends uniform summand tags to uniform tags at every old site in a fiber.
Surjectivity ensures at least one old site is available to distinguish the tags. -/
private def groupedTags (σ : I → J) (hs : Function.Surjective σ) (A B : I → Type v) (j : J) :
    ((∀ t : {i // σ i = j}, A t.1) ⊕ (∀ t : {i // σ i = j}, B t.1)) ↪
      (∀ t : {i // σ i = j}, A t.1 ⊕ B t.1) where
  toFun := Sum.elim (fun a t => Sum.inl (a t)) (fun b t => Sum.inr (b t))
  inj' := by
    obtain ⟨i, hi⟩ := hs j
    intro a b h
    cases a <;> cases b
    · congr 1
      funext t
      exact Sum.inl.inj (congrFun h t)
    · cases congrFun h ⟨i, hi⟩
    · cases congrFun h ⟨i, hi⟩
    · congr 1
      funext t
      exact Sum.inr.inj (congrFun h t)

omit [Fintype J] in
private theorem group_eq_push (σ : I → J) (X : Raw.{v} I K) :
    (X.group σ).coeff = pushCoeff (groupIndexEquiv σ X.Leg) X.coeff := by
  funext x
  exact (pushCoeff_equiv (groupIndexEquiv σ X.Leg) X.coeff x).symm

/-- Grouping sites along a surjection preserves direct sums up to local restriction. -/
theorem group_add_equivalent (σ : I → J) (hs : Function.Surjective σ) (X Y : Raw.{v} I K) :
    ((X.add Y).group σ).Equivalent ((X.group σ).add (Y.group σ)) := by
  let g := groupedTags σ hs X.Leg Y.Leg
  let e := groupIndexEquiv σ (fun i => X.Leg i ⊕ Y.Leg i)
  let S := (X.group σ).add (Y.group σ)
  have h : ((X.add Y).group σ).coeff = pushCoeff (fun x j => g j (x j)) S.coeff := by
    rw [group_eq_push]
    change pushCoeff e (pushCoeff (fun x i => Sum.inl (x i)) X.coeff +
      pushCoeff (fun y i => Sum.inr (y i)) Y.coeff) =
      pushCoeff (fun (x : ∀ j, (X.group σ).Leg j ⊕ (Y.group σ).Leg j) j => g j (x j)) (pushCoeff (fun x j => Sum.inl (x j)) (X.group σ).coeff +
        pushCoeff (fun y j => Sum.inr (y j)) (Y.group σ).coeff)
    rw [group_eq_push, group_eq_push, pushCoeff_add, pushCoeff_add]
    congr 1 <;> (erw [pushCoeff_comp, pushCoeff_comp, pushCoeff_comp]) <;> rfl
  have hg := equivalent_pushCoeff g S.coeff
  unfold Equivalent Restricts
  rw [h]
  exact ⟨hg.2, hg.1⟩

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.WireTransport
section
/-!
# Moving one index along an identity wire

For two placements differing only at one index, its old site contracts that
index with the first end of a wire of the same dimension. Its new site reads
the second end of the wire. The equality of the two wire labels recovers
exactly the coefficients of the original tensor at the new placement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

open scoped Classical BigOperators

variable {I J K : Type*} [Fintype I] [Fintype J] [CommSemiring K]

private theorem diagonal_pair_coeff {D : Type*} [Fintype D] (z : Fin 2 → D) :
    (diagonal (Fin 2) K D).coeff z = if z 0 = z 1 then 1 else 0 := by
  classical
  have he (a : D) : (z = fun _ => a) ↔ z 0 = a ∧ z 1 = a := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · intro h
      funext i
      fin_cases i <;> simp [h]
  unfold diagonal
  dsimp only
  rw [Finset.sum_eq_single (z 0)]
  · simp only [he, true_and, eq_comm]
  · intro a _ ha
    exact ite_eq_right (fun h => ha ((he a).mp h).1.symm)
  · simp

/-- Moving a single index between two placed tensors is a local restriction
after tensoring with the two-site diagonal of that index dimension. -/
theorem move_restricts_with_wire (T : Raw I K) (p q : I → J) (i₀ : I)
    (hagree : ∀ i, i ≠ i₀ → p i = q i) :
    (T.group q).Restricts ((T.group p).mul ((diagonal (Fin 2) K (T.Leg i₀)).group
      ![p i₀, q i₀])) := by
  classical
  let loc : Fin 2 → J := ![p i₀, q i₀]
  let W := (diagonal (Fin 2) K (T.Leg i₀)).group loc
  let S := (T.group p).mul W
  let ok (j : J) (x : (T.group q).Leg j) (y : S.Leg j) : Prop :=
    (∀ (i : I), i ≠ i₀ → ∀ (h : p i = j) (h' : q i = j),
      y.1 ⟨i, h⟩ = x ⟨i, h'⟩) ∧
    (∀ h : p i₀ = j, y.1 ⟨i₀, h⟩ = y.2 ⟨0, h⟩) ∧
    (∀ h : q i₀ = j, y.2 ⟨1, h⟩ = x ⟨i₀, h⟩)
  refine ⟨fun j x y => if ok j x y then 1 else 0, ?_⟩
  intro x
  let v (i : I) := x (q i) ⟨i, rfl⟩
  let keep (j : J) : S.Leg j := (fun i => v i.val, fun _ => v i₀)
  have hok (j : J) : ok j (x j) (keep j) := by
    refine ⟨?_, fun _ => rfl, ?_⟩
    · rintro i _ h rfl
      rfl
    · rintro rfl
      rfl
  have hcoeff (y : ∀ j, S.Leg j) : S.coeff y =
      T.coeff (fun i => (y (p i)).1 ⟨i, rfl⟩) *
        (if (y (p i₀)).2 ⟨0, rfl⟩ = (y (q i₀)).2 ⟨1, rfl⟩ then 1 else 0) :=
    congrArg (_ * ·) (diagonal_pair_coeff (fun k => (y (loc k)).2 ⟨k, rfl⟩))
  change T.coeff v = ∑ y : ∀ j, S.Leg j, S.coeff y * ∏ j, if ok j (x j) (y j) then 1 else 0
  have hp (y : ∀ j, S.Leg j) : (∏ j, if ok j (x j) (y j) then (1 : K) else 0) =
      if ∀ j, ok j (x j) (y j) then 1 else 0 := Fintype.prod_boole
  simp_rw [hp]
  rw [Finset.sum_eq_single keep]
  · rw [hcoeff keep]
    have hw : (keep (p i₀)).2 ⟨0, rfl⟩ = (keep (q i₀)).2 ⟨1, rfl⟩ := rfl
    rw [ite_eq_left hw, ite_eq_left hok, mul_one, mul_one]
  · intro y _ hy
    by_cases hc : ∀ j, ok j (x j) (y j)
    · by_cases hw : (y (p i₀)).2 ⟨0, rfl⟩ = (y (q i₀)).2 ⟨1, rfl⟩
      · exfalso
        apply hy
        have hright : (y (q i₀)).2 ⟨1,rfl⟩ = v i₀ := (hc _).2.2 rfl
        have hleft := hw.trans hright
        funext j
        apply Prod.ext
        · funext ⟨i, hi⟩
          subst j
          by_cases h : i = i₀
          · subst i
            exact ((hc _).2.1 rfl).trans hleft
          · have transport (j : J) (hj : q i = j) : x j ⟨i, hj⟩ = v i := by
              subst j
              rfl
            exact ((hc _).1 i h rfl (hagree i h).symm).trans (transport _ _)
        · funext ⟨k, hk⟩
          subst j
          fin_cases k
          · exact hleft
          · exact hright
      · simp [hcoeff, hw]
    · simp [hc]
  · simp

/-- The same wire transports the index in either direction. -/
theorem move_restricts_with_wire_reverse (T : Raw I K) (p q : I → J) (i₀ : I)
    (hagree : ∀ i, i ≠ i₀ → p i = q i) :
    (T.group p).Restricts ((T.group q).mul ((diagonal (Fin 2) K (T.Leg i₀)).group
      ![p i₀, q i₀])) := by
  apply restrict_trans (move_restricts_with_wire T q p i₀ (fun i hi => (hagree i hi).symm))
  exact mul_restricts (restrict_refl _) (grouped_wire_symm K (T.Leg i₀) _ _).1

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- PART OAI.SpectralParts.P24
section


-- MODULE OAI.Fused.B0189
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsEncoding
section
/-! # The bounded numeric alphabet of simultaneous map records -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.RootedMap

open PlanarPatch PlanarCertSize

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E) {N K : ℕ} {ε : ℝ} {c : Certificate V E}

/-- A zero parent field at the root and the one-based parent port elsewhere. -/
def parentField (ht : M.NameChecks c.toTreeNameRecord) (v : V) : ℕ :=
  if h : v = M.root then 0 else
    M.slotNat v (canonicalParentPort M.graph M.slotNat M.slotNat_injective ht.distances v h) + 1

/-- The exact eight coordinates recorded once at each vertex. -/
def vertexField (ht : M.NameChecks c.toTreeNameRecord) (v : V) : VertexField → ℕ
  | .distance => c.distance v
  | .parentPort => M.parentField ht v
  | .subtreeSize => c.size v
  | .preorderName => c.name v
  | .subtreeEdges => c.edges v
  | .subtreeFaces => c.faces v
  | .removalRound => (c.patch v).1
  | .patchName => (c.patch v).2

/-- The three fields at a slot, with the all-zero report on unused positions. -/
def portField (v : V) (i : Fin 4) : PortField → ℕ :=
  let z := slotFace M.graph M.slots c.name c.face v i
  fun f => match f with
    | .minimumVertex => z.1
    | .minimumPort => z.2.1
    | .forwardDistance => z.2.2

theorem vertexField_le (hN : 1 ≤ N) (h : M.CertificateChecks N K ε c) (v : V) (i : VertexField) :
    M.vertexField h.tree v i ≤ 4*N := by
  have hcard : Fintype.card V ≤ N := h.tree.size_root ▸ h.cap
  have hd := canonicalParent_depth_lt M.graph M.slotNat M.slotNat_injective h.tree.distances
  have hkey (w : V) : c.name w ≤ N := (h.tree.name_le_card w).trans hcard
  have hpatch := patchRecord_le ⟨c.name,h.tree.name_injective⟩ _ hkey h.patches (Finset.mem_univ v)
  let := M.graph.namedPortOrder ⟨c.name,h.tree.name_injective⟩ M.slots
  cases i with
  | distance => exact (h.tree.distance_lt_card M.connected v).le.trans (by omega)
  | parentPort =>
    change M.parentField h.tree v ≤ _
    unfold parentField
    split
    · omega
    · rename_i hn
      have hslot := (M.num v (canonicalParentPort M.graph M.slotNat M.slotNat_injective h.tree.distances v hn)).isLt
      change (M.num v _).val + 1 ≤ _
      have := M.degree v
      omega
  | subtreeSize => exact (subtreeSize_le_card hd h.tree.sizes v).trans (by omega)
  | preorderName => exact (hkey v).trans (by omega)
  | subtreeEdges =>
    exact (edgeTotal_le_card M.graph hd h.edges v).trans
        ((card_edges_le M.graph hcard M.degree).trans (by omega))
  | subtreeFaces =>
    exact (rawFaceTotal_le_card M.graph _ hd h.faces v).trans
        (card_ports_le M.graph hcard M.degree)
  | removalRound => exact hpatch.1.trans (by omega)
  | patchName => exact hpatch.2.trans (by omega)

theorem portField_le (hN : 1 ≤ N) (h : M.CertificateChecks N K ε c) (v : V) (i : Fin 4)
    (j : PortField) : M.portField (c := c) v i j ≤ 4*N := by
  classical
  have hcard : Fintype.card V ≤ N := h.tree.size_root ▸ h.cap
  by_cases hi : ∃ p, M.slots v p = i
  · obtain ⟨p,rfl⟩ := hi
    let := M.graph.namedPortOrder ⟨c.name,h.tree.name_injective⟩ M.slots
    cases j with
    | minimumVertex =>
      simp only [portField, slotFace_port, dartCode]
      exact (h.tree.name_le_card _).trans (by omega)
    | minimumPort =>
      simp only [portField, slotFace_port, dartCode]
      have := (M.slots _ ⟨(c.face p.val).1,rfl⟩).isLt
      omega
    | forwardDistance =>
      simp only [portField, slotFace_port]
      exact faceDistance_le _ hcard M.degree _ h.face _
  · cases j <;> simp [portField, slotFace_none _ _ _ _ _ _ hi]

/-- The type is copied at each walk endpoint. Vacant slots carry no direction. -/
def paddedDirection (θ : MapType) (i : Fin 4) : Option Bool :=
  if h : i.val < θ.degree.val then some (θ.direction ⟨i.val,h⟩) else none

/-- Pack the record into the single polynomial-size alphabet used at all maps. -/
def encodeBase (hN : 1 ≤ N) (h : M.CertificateChecks N K ε c) (v : V) : BaseAlphabet N :=
  ((M.typeAt v).root, paddedDirection (M.typeAt v), fun f => match f with
    | .inl s => ⟨M.vertexField h.tree v s, Nat.lt_succ_of_le (M.vertexField_le hN h v s)⟩
    | .inr (i,j) => ⟨M.portField (c := c) v i j, Nat.lt_succ_of_le (M.portField_le hN h v i j)⟩)

end PortGraph.RootedMap

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsViews
section
/-! # Uniform type and edge tables for port-walk certificates

At each vertex a test reads its complete claimed view. Every occupied slot
compares its suffix with the truncated view at its opposite endpoint.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph
open PlanarCertSize
open RootedMap (paddedDirection)

namespace MapLabels

variable {N : ℕ}

def vertexVal (b : BaseAlphabet N) (f : VertexField) : ℕ := (b.2.2 (.inl f)).val
def portVal (b : BaseAlphabet N) (i : Fin 4) (f : PortField) : ℕ := (b.2.2 (.inr (i,f))).val

end MapLabels

namespace PortView

def center {A : Type*} : (r : ℕ) → PortView A r → A
  | 0, z => z
  | _+1, z => z.1

def shorten {A : Type*} : {r s : ℕ} → (s ≤ r) → PortView A r → PortView A s
  | 0, 0, _, z => z
  | r+1, s, h, z => if h' : s ≤ r then shorten h' (truncate r z)
      else cast (congrArg (PortView A) (by omega : r+1 = s)) z

variable {A : Type*}
variable {V E : Type*} {G : PortGraph V E} (num : G.FourPortNumbering) (b : V → A)

theorem center_actual (r : ℕ) (v : V) : center r (actual num b r v) = b v := by
  cases r <;> rfl

theorem shorten_actual {r s : ℕ} (h : s ≤ r) (v : V) :
    shorten h (actual num b r v) = actual num b s v := by
  induction r generalizing s with
  | zero =>
    obtain rfl : s = 0 := by omega
    rfl
  | succ r ih =>
    unfold shorten
    split
    · rename_i hs
      have trunc : ∀ (n : ℕ) (x : V), truncate n (actual num b (n+1) x) = actual num b n x := by
        intro n
        induction n with
        | zero => exact fun _ => rfl
        | succ n ih' =>
          intro x
          apply Prod.ext
          · rfl
          funext i
          simp only [actual, truncate, Option.map_map]
          cases G.portStep num x i with
          | none => rfl
          | some w => exact congrArg (fun t => some (w.2,t)) (ih' w.1)
      rw [trunc, ih hs]
    · obtain rfl : s = r + 1 := by omega
      rfl

end PortView

/-- A local verifier is one vertex predicate and one predicate per ordered
pair of port positions, independent of the underlying map. -/
structure MapLabelTests (A : Type*) where
  vertex : MapType → A → Prop
  edge : Fin 4 → Fin 4 → A → A → Prop

namespace MapLabelTests

variable {V E A : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (T : MapLabelTests A) (M : RootedMap V E)

/-- Evaluate the same two tables on a presentation of a rooted map. -/
def Pass (z : V → A) : Prop :=
  (∀ v, T.vertex (M.typeAt v) (z v)) ∧
    ∀ e, T.edge (M.slots _ ⟨(e,false),rfl⟩) (M.slots _ ⟨(e,true),rfl⟩)
      (z (M.graph.tail e)) (z (M.graph.head e))

/-- Adjoin the exact local consistency checks for a view of positive radius. -/
def views {N : ℕ} (r : ℕ) (valid : PortView (BaseAlphabet N) (r+1) → Prop) :
    MapLabelTests (PortView (BaseAlphabet N) (r+1)) where
  vertex θ z := valid z ∧ z.1.1 = θ.root ∧ z.1.2.1 = paddedDirection θ ∧
    ∀ i : Fin 4, θ.degree.val ≤ i.val → z.2 i = none
  edge i j z w := z.2 i = some (j, PortView.truncate r w) ∧
    w.2 j = some (i, PortView.truncate r z)

private theorem slot_exists (v : V) (i : Fin 4) :
    (∃ p, M.slots v p = i) ↔ i.val < (M.typeAt v).degree.val := by
  constructor
  · rintro ⟨p,rfl⟩
    exact (M.num v p).isLt
  · intro h
    refine ⟨(M.num v).symm ⟨i.val,h⟩, Fin.ext ?_⟩
    change ((M.num v) ((M.num v).symm _) : ℕ) = _
    simp

/-- Passing the two finite tables forces every label to be the true walk view
of its own base fields. Conversely genuine views pass exactly when their types
and local predicates do. -/
theorem pass_views_iff {N : ℕ} (r : ℕ) (valid : PortView (BaseAlphabet N) (r+1) → Prop)
    (z : V → PortView (BaseAlphabet N) (r+1)) :
    (views r valid).Pass M z ↔
      z = PortView.actual M.slots (fun v => (z v).1) (r+1) ∧
      ∀ v, valid (z v) ∧ (z v).1.1 = (M.typeAt v).root ∧
        (z v).1.2.1 = paddedDirection (M.typeAt v) := by
  let b := fun v => (z v).1
  have loc := PortView.localTests_iff_vertex_edge M.slots b (r+1) z
  rw [← PortView.localTests_iff, loc]
  constructor
  · rintro ⟨hv,he⟩
    exact ⟨⟨fun v => ⟨rfl,fun i hi => (hv v).2.2.2 i
      (Nat.le_of_not_gt (fun h => hi ((slot_exists M v i).mpr h)))⟩, he⟩,
      fun v => ⟨(hv v).1,(hv v).2.1,(hv v).2.2.1⟩⟩
  · rintro ⟨⟨hv,he⟩,ht⟩
    refine ⟨fun v => ⟨(ht v).1,(ht v).2.1,(ht v).2.2,fun i hi => ?_⟩,he⟩
    exact (hv v).2 i (fun h => (Nat.not_lt_of_ge hi) ((slot_exists M v i).mp h))

end MapLabelTests
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsTreeDistance
section
/-! # Radius-one distance and parent-port tests -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {N : ℕ}

/-- An occupied departure slot leads to a closer reported distance. -/
def closerSlot (z : PortView (BaseAlphabet N) 1) (i : Fin 4) : Prop :=
  ∃ j a, z.2 i = some (j,a) ∧ vertexVal a .distance < vertexVal z.1 .distance

def distanceParentTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  (vertexVal z.1 .distance = 0 ↔ z.1.1 = true) ∧
  (∀ i j a, z.2 i = some (j,a) → vertexVal z.1 .distance ≤ vertexVal a .distance + 1) ∧
  (if z.1.1 then vertexVal z.1 .parentPort = 0 else
    ∃ i, closerSlot z i ∧ vertexVal z.1 .parentPort = i.val + 1 ∧
      ∀ k, closerSlot z k → i ≤ k)

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E) (b : V → BaseAlphabet N)

theorem treeView_port {v : V} (p : M.graph.Port v) :
    (PortView.actual M.slots b 1 v).2 (M.slots v p) =
      some (M.slots _ (reversePort M.graph p), b (otherEnd M.graph p)) := by
  simp only [PortView.actual, portStep_port, Option.map_some]
  rfl

theorem treeView_slot {v : V} {i j : Fin 4} {a : BaseAlphabet N}
    (h : (PortView.actual M.slots b 1 v).2 i = some (j,a)) :
    ∃ p : M.graph.Port v, M.slots v p = i ∧ M.slots _ (reversePort M.graph p) = j ∧
      b (otherEnd M.graph p) = a := by
  classical
  by_cases hi : ∃ p : M.graph.Port v, M.slots v p = i
  · obtain ⟨p,rfl⟩ := hi
    rw [treeView_port] at h
    exact ⟨p,rfl, congrArg Prod.fst (Option.some.inj h), congrArg Prod.snd (Option.some.inj h)⟩
  · simp [PortView.actual, portStep_missing _ _ _ _ hi] at h

private theorem closerSlot_port {v : V} (p : M.graph.Port v) :
    closerSlot (PortView.actual M.slots b 1 v) (M.slots v p) ↔
      vertexVal (b (otherEnd M.graph p)) .distance < vertexVal (b v) .distance := by
  constructor
  · rintro ⟨j,a,h,ha⟩
    rw [treeView_port] at h
    obtain rfl : b (otherEnd M.graph p) = a := congrArg Prod.snd (Option.some.inj h)
    exact ha
  · exact fun h => ⟨_,_,treeView_port M b p,h⟩

private theorem port_of_adjacency {v w : V} (h : (underlying M.graph.tail M.graph.head).Adj v w) :
    ∃ p : M.graph.Port v, otherEnd M.graph p = w := by
  obtain ⟨_, e, ⟨ht, hh⟩ | ⟨hh, ht⟩⟩ := h
  · exact ⟨⟨(e,false),ht⟩,hh⟩
  · exact ⟨⟨(e,true),ht⟩,hh⟩

private theorem adjacency_of_port {v : V} (p : M.graph.Port v) (hne : v ≠ otherEnd M.graph p) :
    (underlying M.graph.tail M.graph.head).Adj v (otherEnd M.graph p) := by
  obtain ⟨⟨e, s⟩, rfl⟩ := p
  exact ⟨hne,e,by cases s <;> simp [otherEnd, PortGraph.vertex]⟩

@[reducible] def parentCode (d : V → ℕ)
    (hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root d) (v : V) : ℕ :=
  if h : v = M.root then 0 else
    M.slotNat v (canonicalParentPort M.graph M.slotNat M.slotNat_injective hd v h) + 1

theorem distanceParentTest_iff (hroot : ∀ v, (b v).1 = (M.typeAt v).root) :
    (∀ v, distanceParentTest (PortView.actual M.slots b 1 v)) ↔
      ∃ hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root
        (fun v => vertexVal (b v) .distance),
        ∀ v, vertexVal (b v) .parentPort = parentCode M _ hd v := by
  classical
  have hr (v : V) : (b v).1 = decide (v = M.root) := hroot v
  let d := fun v => vertexVal (b v) .distance
  constructor
  · intro h
    have zero (v : V) : d v = 0 ↔ v = M.root := by
      simpa [d,hr] using (show vertexVal (b v) .distance = 0 ↔ (b v).1 = true from (h v).1)
    have step {v w : V} (adj : (underlying M.graph.tail M.graph.head).Adj v w) : d v ≤ d w + 1 := by
      obtain ⟨p,rfl⟩ := port_of_adjacency M adj
      exact (h v).2.1 _ _ _ (treeView_port M b p)
    have select (v : V) (hv : v ≠ M.root) : ∃ p : M.graph.Port v,
        IsParentPort M.graph M.slotNat d v p ∧ vertexVal (b v) .parentPort = M.slotNat v p + 1 := by
      have hc := (h v).2.2
      change (if (b v).1 then _ else _) at hc
      rw [hr,decide_eq_false hv] at hc
      obtain ⟨i,⟨j,a,hij,hlt⟩, hcode, hmin⟩ := hc
      obtain ⟨p,rfl,-,rfl⟩ := treeView_slot M b hij
      exact ⟨p,⟨hlt,fun q hq => hmin _ ((closerSlot_port M b q).mpr hq)⟩, hcode⟩
    have hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root d :=
      ⟨zero,fun ⦃_ _⦄ h => step h,fun v hv => by
        obtain ⟨p,⟨hlt,-⟩,-⟩ := select v hv
        exact ⟨_,adjacency_of_port M p (fun e => (ne_of_lt hlt) (congrArg d e.symm)),hlt⟩⟩
    refine ⟨hd, fun v => ?_⟩
    by_cases hv : v = M.root
    · have hc := (h v).2.2
      change (if (b v).1 then _ else _) at hc
      simpa [parentCode,hr,hv,PortView.actual] using hc
    · obtain ⟨p,hp,hc⟩ := select v hv
      rw [eq_canonicalParentPort _ _ _ hd _ hv p hp] at hc
      simpa [parentCode,hv] using hc
  · rintro ⟨hd,hp⟩ v
    refine ⟨?_,?_,?_⟩
    · change vertexVal (b v) .distance = 0 ↔ (b v).1 = true
      simpa [hr] using hd.zero v
    · intro i j a hij
      obtain ⟨p,-,-,rfl⟩ := treeView_slot M b hij
      by_cases he : v = otherEnd M.graph p
      · change d v ≤ d (otherEnd M.graph p) + 1
        rw [← he]
        omega
      · exact hd.step (adjacency_of_port M p he)
    · change (if (b v).1 then _ else _)
      rw [hr]
      split
      · rename_i hv
        have he : v = M.root := of_decide_eq_true hv
        simpa [parentCode,he,PortView.actual] using hp v
      · rename_i hv
        have he : v ≠ M.root := by simpa using hv
        let p := canonicalParentPort M.graph M.slotNat M.slotNat_injective hd v he
        have hs := canonicalParentPort_spec M.graph M.slotNat M.slotNat_injective hd v he
        refine ⟨M.slots v p,(closerSlot_port M b p).mpr hs.1,?_,?_⟩
        · change vertexVal (b v) .parentPort = M.slotNat v p + 1
          simpa [parentCode,he,p] using hp v
        · rintro k ⟨j,a,hka,hlt⟩
          obtain ⟨q,rfl,-,rfl⟩ := treeView_slot M b hka
          exact hs.2 q hlt

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsTreeChildren
section
/-! # Reading children from the two port numbers on a wire -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize PortView
open scoped Classical

/-- The arrival slot belongs to a tree child precisely when the child designates it as its parent. -/
def childAt {N : ℕ} (z : PortView (BaseAlphabet N) 1) (i : Fin 4) : Option (BaseAlphabet N) :=
  (z.2 i).bind fun (j,w) => if vertexVal w .parentPort = j.val+1 then some w else none

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)

theorem portStep_reverse {v w : V} {i j : Fin 4}
    (h : M.graph.portStep M.slots v i = some (w,j)) : M.graph.portStep M.slots w j = some (v,i) := by
  by_cases hi : ∃ p, M.slots v p = i
  · obtain ⟨⟨⟨e,s⟩,rfl⟩,rfl⟩ := hi
    rw [portStep_port, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    cases s <;> exact M.graph.portStep_port M.slots _
  · rw [portStep_missing _ _ _ _ hi] at h
    contradiction

variable {N : ℕ} (b : V → BaseAlphabet N)
  (hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root (fun v => vertexVal (b v) .distance))
  (hp : ∀ v, vertexVal (b v) .parentPort = if h : v=M.root then 0 else
    M.slotNat v (canonicalParentPort M.graph M.slotNat M.slotNat_injective hd v h)+1)

private theorem childAt_iff_step (v : V) (i : Fin 4) (a : BaseAlphabet N) :
    childAt (actual M.slots b 1 v) i = some a ↔
      ∃ w j, M.graph.portStep M.slots v i = some (w,j) ∧ vertexVal (b w) .parentPort = j.val+1 ∧ b w=a := by
  cases he : M.graph.portStep M.slots v i with
  | none => simp [childAt, actual, he]
  | some p =>
    rcases p with ⟨w,j⟩
    by_cases eq : vertexVal (b w) .parentPort = j.val + 1 <;> simp [childAt, actual, he, eq]

include hp in
/-- Slots accepted by the local parent test recover exactly the children in the canonical
tree, retaining their parent's port order. -/
theorem childAt_actual_iff (v : V) (i : Fin 4) (a : BaseAlphabet N) :
    childAt (actual M.slots b 1 v) i = some a ↔
      ∃ w ∈ treeChildren M.root (canonicalParent M.graph M.slotNat M.slotNat_injective hd) v,
        canonicalSiblingSlot M.graph M.slotNat M.slotNat_injective hd w = i.val ∧ b w = a := by
  rw [childAt_iff_step]
  constructor
  · rintro ⟨w,j,he,hj,rfl⟩
    have hn : w ≠ M.root := by
      rintro rfl
      simp [hp] at hj
    let p := canonicalParentPort M.graph M.slotNat M.slotNat_injective hd w hn
    have hj' : M.slots w p = j := Fin.ext (by
      rw [hp, dite_eq_right hn] at hj
      exact Nat.add_right_cancel hj)
    have hrev := portStep_reverse M he
    rw [← hj', portStep_port, Option.some.injEq, Prod.mk.injEq] at hrev
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn,
      (canonicalParent_eq_otherEnd _ _ _ hd w hn).trans hrev.1⟩,
      (canonicalSiblingSlot_eq _ _ _ hd w hn).trans (congrArg Fin.val hrev.2), rfl⟩
  · rintro ⟨w,hw,hs,rfl⟩
    obtain ⟨hn, hv⟩ := (Finset.mem_filter.mp hw).2
    let p := canonicalParentPort M.graph M.slotNat M.slotNat_injective hd w hn
    have hdst : otherEnd M.graph p = v := (canonicalParent_eq_otherEnd _ _ _ hd w hn).symm.trans hv
    have hslot : M.slots _ (reversePort M.graph p) = i :=
      Fin.ext ((canonicalSiblingSlot_eq _ _ _ hd w hn).symm.trans hs)
    have he := M.graph.portStep_port M.slots p
    change M.graph.portStep M.slots w (M.slots w p) =
      some (otherEnd M.graph p, M.slots _ (reversePort M.graph p)) at he
    rw [hslot, hdst] at he
    exact ⟨w, M.slots w p, portStep_reverse M he, (hp w).trans (dite_eq_right hn), rfl⟩

end PortGraph.MapLabels

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsFace
section
/-! # Uniform one-edge tests for the face records

The proposed minimum is a pair of integers. Descent of the stated distance
forces it to be the code of an actual dart even on a malformed input.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarCertSize

variable {N : ℕ} {A D : Type*}

abbrev FaceKey := ℕ ×ₗ ℕ

/-- Current and reported dart identifiers are compared in lexicographic order. -/
def selfKey (b : BaseAlphabet N) (i : Fin 4) : FaceKey :=
  toLex (vertexVal b .preorderName, i.val + 1)

def faceKey (b : BaseAlphabet N) (i : Fin 4) : FaceKey :=
  toLex (portVal b i .minimumVertex, portVal b i .minimumPort)

def baseDegree (b : BaseAlphabet N) : ℕ :=
  (Finset.univ.filter (fun i => (b.2.1 i).isSome)).card

/-- Cyclically turn at the arrival end, using the type carried by that vertex. -/
def nextSlot (degree : ℕ) (i : Fin 4) : Fin 4 :=
  if h : i.val < degree ∧ degree ≤ 4 then
    Fin.castLE h.2 (finRotate degree ⟨i.val,h.1⟩) else 0

/-- Face equations at one port and at the successor at the opposite vertex. -/
def faceStep (b : BaseAlphabet N) (i : Fin 4) (w : BaseAlphabet N) (j : Fin 4) : Prop :=
  faceKey w j = faceKey b i ∧ faceKey b i ≤ selfKey b i ∧
    (faceKey b i = selfKey b i → portVal b i .forwardDistance = 0) ∧
    (faceKey b i ≠ selfKey b i →
      portVal b i .forwardDistance = portVal w j .forwardDistance + 1)

/-- At vacant slots all three face fields are zero. -/
def faceTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  ∀ i : Fin 4, match z.2 i with
    | none => ∀ f, portVal z.1 i f = 0
    | some (j,w) => faceStep z.1 i w (nextSlot (baseDegree w) j)

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable (b : V → BaseAlphabet N)

/-- Dart codes read relative to a tentative base labeling. -/
def atDart (g : BaseAlphabet N → Fin 4 → A) (p : E × Bool) : A :=
  g (b (M.graph.vertex p.1 p.2)) (M.slots _ ⟨p,rfl⟩)

theorem baseDegree_eq (x : BaseAlphabet N) (θ : MapType)
    (hx : x.2.1 = RootedMap.paddedDirection θ) : baseDegree x = θ.degree.val := by
  unfold baseDegree
  rw [hx]
  let u : Fin θ.degree.val ↪ Fin 4 := Fin.castLEEmb (Nat.le_of_lt_succ θ.degree.isLt)
  have he : Finset.univ.filter (fun i => (RootedMap.paddedDirection θ i).isSome) =
      Finset.univ.map u := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    by_cases hi : i.val < θ.degree.val
    · exact ⟨fun _ => ⟨⟨i.val,hi⟩,Fin.ext rfl⟩,
        fun _ => by simp [RootedMap.paddedDirection, hi]⟩
    · simp only [RootedMap.paddedDirection, hi, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true,
        false_iff, not_exists]
      intro j hj
      exact hi (hj ▸ j.isLt)
  rw [he]
  simp

theorem nextSlot_port {v : V} (p : M.graph.Port v) :
    nextSlot (M.typeAt v).degree.val (M.slots v p) = M.slots v (M.num.successor v p) := by
  have h : (M.slots v p).val < (M.typeAt v).degree.val ∧ (M.typeAt v).degree.val ≤ 4 :=
    ⟨(M.num v p).isLt, M.degree v⟩
  apply Fin.ext
  simp only [nextSlot, dite_eq_left h, Fin.val_castLE]
  change _ = ((M.num v) ((M.num v).symm (finRotate _ ((M.num v) p)))).val
  simp
  rfl

theorem atDart_val {v : V} (p : M.graph.Port v) (g : BaseAlphabet N → Fin 4 → A) :
    atDart M b g p.val = g (b v) (M.slots v p) := by
  rcases p with ⟨p,rfl⟩
  rfl

/-- The coordinate form of the face recurrence; the comparison is between codes. -/
def CodedFaceEquations (φ : Equiv.Perm D) (own claim : D → FaceKey) (dist : D → ℕ) : Prop :=
  ∀ d, claim (φ d) = claim d ∧ claim d ≤ own d ∧
    (claim d = own d → dist d = 0) ∧ (claim d ≠ own d → dist d = dist (φ d) + 1)

theorem faceTest_iff (ht : ∀ v, (b v).2.1 = RootedMap.paddedDirection (M.typeAt v)) :
    (∀ v, faceTest (PortView.actual M.slots b 1 v)) ↔
      CodedFaceEquations M.num.rotation.picture.face (atDart M b selfKey)
        (atDart M b faceKey) (atDart M b (fun x i => portVal x i .forwardDistance)) ∧
      ∀ v i, (¬∃ p, M.slots v p = i) → ∀ f, portVal (b v) i f = 0 := by
  let check (v : V) (p : M.graph.Port v) :=
    faceStep (b v) (M.slots v p) (b (M.graph.vertex p.val.1 (!p.val.2))) (M.slots _ (M.num.successor _ (M.graph.pairedPort p)))
  have hact (v : V) (p : M.graph.Port v) :
      (PortView.actual M.slots b 1 v).2 (M.slots v p) =
        some (M.slots _ (M.graph.pairedPort p), b (M.graph.vertex p.val.1 (!p.val.2))) := by
    simp [PortView.actual]
    rfl
  have hn (v : V) (i : Fin 4) (hi : ¬∃ p, M.slots v p = i) :
      (PortView.actual M.slots b 1 v).2 i = none := by simp [PortView.actual, hi]
  have hc : (∀ v (p : M.graph.Port v), check v p) ↔
      CodedFaceEquations M.num.rotation.picture.face (atDart M b selfKey)
        (atDart M b faceKey) (atDart M b (fun x i => portVal x i .forwardDistance)) := by
    have hφ {v : V} (p : M.graph.Port v) :
        M.num.rotation.picture.face p.val = (M.num.successor _ (M.graph.pairedPort p)).val :=
      M.num.turn_port (M.graph.pairedPort p)
    let eqn := fun d => atDart M b faceKey (M.num.rotation.picture.face d) = atDart M b faceKey d ∧
      atDart M b faceKey d ≤ atDart M b selfKey d ∧
      (atDart M b faceKey d = atDart M b selfKey d →
        atDart M b (fun x i => portVal x i .forwardDistance) d = 0) ∧
      (atDart M b faceKey d ≠ atDart M b selfKey d →
        atDart M b (fun x i => portVal x i .forwardDistance) d =
        atDart M b (fun x i => portVal x i .forwardDistance) (M.num.rotation.picture.face d) + 1)
    have iff_at {v : V} (p : M.graph.Port v) : eqn p.val ↔ check v p := by
      simp only [eqn, hφ, atDart_val, check, faceStep]
    exact ⟨fun hh d => (iff_at (⟨d,rfl⟩ : M.graph.Port _)).mpr (hh _ _),
      fun hh v p => (iff_at p).mp (hh p.val)⟩
  rw [← hc]
  constructor
  · intro h
    refine ⟨fun v p => ?_, fun v i hi => ?_⟩
    · have hp := h v (M.slots v p)
      rw [hact] at hp
      simpa [PortView.actual, check, baseDegree_eq _ _ (ht _), nextSlot_port] using hp
    · have hp := h v i
      rwa [hn _ _ hi] at hp
  · rintro ⟨h,hnone⟩ v i
    by_cases hi : ∃ p, M.slots v p = i
    · obtain ⟨p,rfl⟩ := hi
      rw [hact]
      simpa [PortView.actual, check, baseDegree_eq _ _ (ht _), nextSlot_port] using h v p
    · rw [hn _ _ hi]
      exact hnone v i hi

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsPatchObservation
section
/-! # One-step records throughout the ball observed by a map label -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)

/-- Adjacency of distinct vertices is witnessed by a departure and an arrival slot. -/
theorem adj_iff_step {v w : V} :
    (underlying M.graph.tail M.graph.head).Adj v w ↔
      v ≠ w ∧ ∃ i j, M.graph.portStep M.slots v i = some (w,j) := by
  constructor
  · rintro ⟨hne,e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨hne, _, _, portStep_port _ _ (v := M.graph.tail e) ⟨(e,false),rfl⟩⟩
    · exact ⟨hne, _, _, portStep_port _ _ (v := M.graph.head e) ⟨(e,true),rfl⟩⟩
  · rintro ⟨hne,i,j,h⟩
    by_cases hp : ∃ p, M.slots v p = i
    · obtain ⟨⟨⟨e,s⟩,rfl⟩,rfl⟩ := hp
      rw [portStep_port] at h
      have hh := congrArg Prod.fst (Option.some.inj h)
      cases s
      · exact ⟨hne, e, Or.inl ⟨rfl,hh⟩⟩
      · exact ⟨hne, e, Or.inr ⟨hh,rfl⟩⟩
    · rw [portStep_missing _ _ _ _ hp] at h
      contradiction

variable {A : Type*}

/-- Keep the centered one-step view of every vertex reached in at most `r` steps. -/
def patchRows : (r : ℕ) → PortView A (r+1) → Finset (PortView A 1)
  | 0, z => {z}
  | r+1, z => by
      classical
      exact insert (PortView.shorten (show 1 ≤ r+1+1 by omega) z)
        (Finset.univ.biUnion fun i : Fin 4 =>
          match z.2 i with
          | none => ∅
          | some (_,s) => patchRows r s)

theorem patchRows_actual (b : V → A) (r : ℕ) (v : V) (s : PortView A 1) :
    s ∈ patchRows r (PortView.actual M.slots b (r+1) v) ↔
      ∃ w, (underlying M.graph.tail M.graph.head).edist v w ≤ r ∧
        PortView.actual M.slots b 1 w = s := by
  classical
  let G := underlying M.graph.tail M.graph.head
  induction r generalizing v with
  | zero =>
    simp [patchRows, eq_comm (a := s)]
  | succ r ih =>
    have mem : s ∈ patchRows (r+1) (PortView.actual M.slots b (r+1+1) v) ↔
        PortView.actual M.slots b 1 v = s ∨
          ∃ w i j, M.graph.portStep M.slots v i = some (w,j) ∧
            s ∈ patchRows r (PortView.actual M.slots b (r+1) w) := by
      rw [patchRows, Finset.mem_insert, PortView.shorten_actual]
      apply or_congr eq_comm
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        change s ∈ (match (M.graph.portStep M.slots v i).map (fun a => (a.2, PortView.actual M.slots b (r+1) a.1)) with
          | none => ∅ | some (_,z) => patchRows r z) at hi
        cases h : M.graph.portStep M.slots v i with
        | none => simp [h] at hi
        | some p => exact ⟨p.1, i, p.2, h, by simpa [h] using hi⟩
      · rintro ⟨w,i,j,h,hs⟩
        exact ⟨i, by simpa [PortView.actual,h] using hs⟩
    rw [mem]
    constructor
    · rintro (hc | ⟨w,i,j,h,hw⟩)
      · exact ⟨v, by simp, hc⟩
      · obtain ⟨y,hy,hys⟩ := (ih w).mp hw
        have hd : G.edist v w ≤ 1 := SimpleGraph.edist_le_one_iff_adj_or_eq.mpr <| by
          by_cases hv : v = w
          · exact Or.inr hv
          · exact Or.inl ((adj_iff_step M).mpr ⟨hv,i,j,h⟩)
        exact ⟨y, SimpleGraph.edist_triangle.trans
          (by simpa [add_comm] using add_le_add hd hy), hys⟩
    · rintro ⟨y,hy,hys⟩
      have hc : G.Connected := underlying_connected_of_connectedFrom _ _ M.connected
      obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_edist v y
      have hp' : p.length ≤ r+1 := by exact_mod_cast hp.trans_le hy
      cases p with
      | nil => exact Or.inl hys
      | @cons _ w _ a p =>
        obtain ⟨_, i,j,hs⟩ := (adj_iff_step M).mp a
        refine Or.inr ⟨w,i,j,hs,(ih w).mpr ⟨y,p.edist_le.trans ?_,hys⟩⟩
        exact_mod_cast Nat.le_of_succ_le_succ hp'

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsPatchBoundary
section
/-! # Counting the distinct boundary wires from local numbered slots -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph.MapLabels

open PlanarPatch Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)

private theorem local_card (R P : Finset V) (v : V) :
    (univ.filter (fun p : M.graph.Port v => otherEnd M.graph p ∈ R \ P)).card =
    (univ.filter (fun i : Fin 4 => ∃ w j, M.graph.portStep M.slots v i = some (w,j) ∧
      w ∈ R ∧ w ∉ P)).card := by
  apply card_nbij (M.slots v)
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, _, _, M.graph.portStep_port M.slots p,
      mem_sdiff.mp (mem_filter.mp hp).2⟩
  · exact (M.slots v).injective.injOn
  · intro i hi
    obtain ⟨w,j,hs,hw⟩ := (mem_filter.mp hi).2
    by_cases h : ∃ p, M.slots v p = i
    · obtain ⟨p,rfl⟩ := h
      rw [portStep_port, Option.some.injEq, Prod.mk.injEq] at hs
      rw [← hs.1] at hw
      exact ⟨p, mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr hw⟩, rfl⟩
    · rw [portStep_missing _ _ _ _ h] at hs
      contradiction

/-- The boundary counts wire identifiers. Each boundary wire has exactly one numbered
slot in the patch leading to another vertex of the remaining set outside the patch. -/
theorem boundary_card_eq_slots (R P : Finset V) :
    (boundary M.graph.tail M.graph.head R P).card = ∑ v ∈ P,
      (univ.filter (fun i : Fin 4 => ∃ w j, M.graph.portStep M.slots v i = some (w,j) ∧
        w ∈ R ∧ w ∉ P)).card := by
  classical
  let f (d : E × Bool) : ℕ := if M.graph.vertex d.1 d.2 ∈ P ∧
    M.graph.vertex d.1 (!d.2) ∈ R \ P then 1 else 0
  let e := Equiv.sigmaFiberEquiv (fun d : E × Bool => M.graph.vertex d.1 d.2)
  calc
    _ = ∑ d : E × Bool, f d := by
      rw [boundary, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro d _
      rw [Fintype.sum_bool]
      by_cases ht : M.graph.tail d ∈ P <;> by_cases hh : M.graph.head d ∈ P <;>
        simp [f, vertex, ht, hh]
    _ = ∑ v, ∑ p : M.graph.Port v, f p.val := by
      rw [← e.sum_comp f]
      exact Fintype.sum_sigma _
    _ = ∑ v, if v ∈ P then (univ.filter (fun p : M.graph.Port v =>
        otherEnd M.graph p ∈ R \ P)).card else 0 := by
      apply sum_congr rfl
      intro v _
      have src (p : M.graph.Port v) : M.graph.vertex p.val.1 p.val.2 = v := p.property
      simp only [f, src, otherEnd]
      by_cases hv : v ∈ P <;> simp [hv]
    _ = _ := by
      rw [← sum_filter]
      simp only [filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl (fun v _ => local_card M R P v)

end PortGraph.MapLabels

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementOldMap
section
/-! # Expanding local patch records to a certified old map

The saved slots on the records give a consecutive numbering on the expanded
graph. A passing exterior edge reads the named stubs at both endpoints.
Together with the internal checks in each record these are exactly the old
map verifier on the glued graph, including both ends of internal loops.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {J A : Type} {K : ℕ} (R : J → PatchRecord K A)
  (C : StubPairing (fun j => (R j).shape.Stub))

abbrev pieces (j : J) := (R j).toPiece
abbrev vertices := StubPairing.Vertex (pieces R)
abbrev graph := C.assemble (pieces R)

def reassoc :
    (Σ j, (R j).shape.Dart) ≃ Σ v : vertices R, Fin ((R v.1).shape.typeAt v.2).degree.val where
  toFun q := ⟨⟨q.1,q.2.1⟩, q.2.2⟩
  invFun q := ⟨q.1.1, q.1.2, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- At an assembled dart, read its old occurrence, old vertex and numbered
port. Every original numbered port occurs once. -/
def namedDarts : C.Edge (pieces R) × Bool ≃
    Σ v : vertices R, Fin ((R v.1).shape.typeAt v.2).degree.val :=
  ((C.dartEquiv (pieces R)).trans (Equiv.sigmaCongrRight (fun j => (R j).shape.endEquiv))).trans (reassoc R)

theorem namedDarts_owner (q : C.Edge (pieces R) × Bool) :
    (namedDarts R C q).1 = (graph R C).vertex q.1 q.2 := by
  rcases q with ⟨(e | ⟨j,d⟩),(_|_)⟩ <;> rfl

variable (orient : ∀ (e : C.Wire) (b : Bool), (C.ends (e,b)).2.val.side = b)

include orient in
theorem namedDarts_side (q : C.Edge (pieces R) × Bool) :
    ((R (namedDarts R C q).1.1).shape.typeAt (namedDarts R C q).1.2).direction
      (namedDarts R C q).2 = q.2 := by
  rcases q with ⟨e | ⟨j,d⟩,b⟩
  · exact orient e b
  · exact (R j).shape.read_internal_side d b

def fiberSlot {V : Type} {F : V → Type} (v : V) :
    {q : Σ v, F v // q.1 = v} ≃ F v where
  toFun := fun ⟨⟨_,i⟩,h⟩ => h ▸ i
  invFun i := ⟨⟨v,i⟩, rfl⟩
  left_inv := by rintro ⟨⟨_,i⟩,rfl⟩; rfl
  right_inv _ := rfl

private theorem fiberSlot_val {V : Type} {F : V → ℕ} (v : V)
    (q : {q : Σ v, Fin (F v) // q.1 = v}) : (fiberSlot v q).val = q.val.2.val := by
  rcases q with ⟨⟨_,i⟩,rfl⟩
  rfl

/-- The actual ports at an old vertex are exactly the slots listed for it in
its record. -/
def slotEquiv (v : vertices R) :
    (graph R C).Port v ≃ Fin ((R v.1).shape.typeAt v.2).degree.val :=
  ((namedDarts R C).subtypeEquiv (fun q => by rw [namedDarts_owner])).trans (fiberSlot v)

theorem slotEquiv_val {v : vertices R} (d : (graph R C).Port v) :
    (slotEquiv R C v d).val = (namedDarts R C d.val).2.val := by
  let a := namedDarts R C d.val
  have h : a.1 = v := (namedDarts_owner R C d.val).trans d.property
  change (fiberSlot v ⟨a,h⟩).val = a.2.val
  exact fiberSlot_val v _

theorem card_ports [Fintype J] (v : vertices R) :
    Fintype.card ((graph R C).Port v) = ((R v.1).shape.typeAt v.2).degree.val := by
  rw [Fintype.card_congr (slotEquiv R C v), Fintype.card_fin]

variable [Fintype J] (r : vertices R) (hc : (graph R C).ConnectedFrom r)

/-- The reconstructed rooted numbered graph carries exactly the port orders
advertised in its records. -/
def asMap : RootedMap (vertices R) (C.Edge (pieces R)) where
  graph := graph R C
  root := r
  connected := hc
  num v := (slotEquiv R C v).trans (finCongr (card_ports R C v).symm)
  degree v := (card_ports R C v).le.trans (Nat.le_of_lt_succ ((R v.1).shape.typeAt v.2).degree.isLt)

theorem asMap_portNumber (e : C.Edge (pieces R)) (b : Bool) :
    (asMap R C r hc).portNumber e b = (namedDarts R C (e,b)).2.val :=
  slotEquiv_val R C _

variable (hr : ∀ v : vertices R, ((R v.1).shape.typeAt v.2).root = decide (v = r))

include orient hr in
/-- Directions, root flag, and degree all coincide with the listed old type. -/
theorem asMap_typeAt (v : vertices R) : (asMap R C r hc).typeAt v = (R v.1).shape.typeAt v.2 := by
  have map_ext {t s : MapType} (hd : t.degree.val = s.degree.val) (hf : t.root = s.root)
      (ha : ∀ a b, a.val = b.val → t.direction a = s.direction b) : t = s := by
    obtain ⟨d,f,i⟩ := t
    obtain ⟨d',f',i'⟩ := s
    obtain rfl : d = d' := Fin.ext hd
    obtain rfl : f = f' := hf
    exact congrArg (MapType.mk d f) (funext fun a => ha a a rfl)
  apply map_ext (card_ports R C v) (hr v).symm
  intro a b hab
  let p := ((asMap R C r hc).num v).symm a
  have hp : (slotEquiv R C v p).val = b.val := by
    exact (congrArg Fin.val (((asMap R C r hc).num v).apply_symm_apply a)).trans hab
  have hd := namedDarts_side R C orient p.val
  have ho : (namedDarts R C p.val).1 = v := (namedDarts_owner R C p.val).trans p.property
  have hn : (namedDarts R C p.val).2.val = b.val := (slotEquiv_val R C p).symm.trans hp
  change p.val.2 = _
  generalize namedDarts R C p.val = x at ho hn hd
  obtain ⟨y,i⟩ := x
  dsimp only at ho hn hd
  subst y
  rw [Fin.ext hn] at hd
  exact hd.symm

/-- Old certificate fields on expanded vertices are read unchanged. -/
def labels (v : vertices R) := (R v.1).label v.2

/-- Test the numbered old ports and their full certificates at a pair of stubs. -/
def stubTest (T : MapLabelTests A) (d t : Σ j, (R j).shape.Stub) : Prop :=
  let p := d.2.val
  let q := t.2.val
  T.edge (p.2.castLE (Nat.le_of_lt_succ ((R d.1).shape.typeAt p.1).degree.isLt))
    (q.2.castLE (Nat.le_of_lt_succ ((R t.1).shape.typeAt q.1).degree.isLt))
    ((R d.1).label p.1) ((R t.1).label q.1)

include orient hr in
/-- Each old vertex test and each old edge test passes on the single expanded
map, verifying the hypotheses of the old map-label theorem. -/
theorem asMap_pass {I : Type*} (T : MapLabelTests A) (name : A → ℕ) (id : A → I)
    (valid : ∀ j, (R j).Valid name id T.vertex T.edge)
    (external : ∀ e, stubTest R T (C.ends (e,false)) (C.ends (e,true))) :
    T.Pass (asMap R C r hc) (labels R) := by
  constructor
  · intro v
    rw [asMap_typeAt R C orient r hc hr]
    exact (valid v.1).vertexTests v.2
  · have hs (e : C.Edge (pieces R)) (b : Bool) :
        (asMap R C r hc).slots _ ⟨(e,b),rfl⟩ =
        (namedDarts R C (e,b)).2.castLE (Nat.le_of_lt_succ
          ((R (namedDarts R C (e,b)).1.1).shape.typeAt (namedDarts R C (e,b)).1.2).degree.isLt) :=
      Fin.ext (asMap_portNumber R C r hc e b)
    rintro (e | ⟨j,e⟩)
    · rw [hs, hs]
      exact external e
    · rw [hs, hs]
      exact (valid j).edgeTests e

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsTree
section
/-! # Local verification of subtree sums and preorder names

At a parent, the one-based port reported by each neighbor identifies the child
slots. A prefix sum over these slots gives the preorder offset for each child.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize
open scoped Classical BigOperators

variable {N : ℕ}

/-- Read the three fields determining the named spanning tree. -/
def treeRecord {V : Type*} (b : V → BaseAlphabet N) : TreeNameRecord V where
  distance v := vertexVal (b v) .distance
  size v := vertexVal (b v) .subtreeSize
  name v := vertexVal (b v) .preorderName

def childSum (z : PortView (BaseAlphabet N) 1) (keep : ℕ → Bool) (f : VertexField) : ℕ :=
  ∑ i : Fin 4, (childAt z i).elim 0 (fun a => if keep i.val then vertexVal a f else 0)

def subtreeTest (f : VertexField) (weight : ℕ) (z : PortView (BaseAlphabet N) 1) : Prop :=
  vertexVal z.1 f = weight + childSum z (fun _ => true) f

def namesTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  (z.1.1 = true → vertexVal z.1 .preorderName = 1) ∧
  ∀ i a, childAt z i = some a →
    vertexVal a .preorderName = vertexVal z.1 .preorderName + 1 +
      childSum z (fun j => decide (j < i.val)) .subtreeSize

def treeTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  distanceParentTest z ∧ subtreeTest .subtreeSize 1 z ∧ namesTest z ∧
    (z.1.1 = true → vertexVal z.1 .subtreeSize ≤ N)

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
  (b : V → BaseAlphabet N)
  (hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root (treeRecord b).distance)
  (hp : ∀ v, vertexVal (b v) .parentPort = parentCode M _ hd v)

local notation "P" => canonicalParent M.graph M.slotNat M.slotNat_injective hd
local notation "S" => canonicalSiblingSlot M.graph M.slotNat M.slotNat_injective hd

private theorem childSlot_lt {w : V} (hw : w ≠ M.root) : S w < 4 := by
  rw [canonicalSiblingSlot_eq _ _ _ hd _ hw]
  exact (M.slots _ _).isLt

include hp in
private theorem childSum_actual (v : V) (keep : ℕ → Bool) (f : VertexField) :
    childSum (PortView.actual M.slots b 1 v) keep f =
      ∑ w ∈ (treeChildren M.root P v).filter (fun w => keep (S w)), vertexVal (b w) f := by
  let kids := treeChildren M.root P v
  let value (w : V) := vertexVal (b w) f
  let z := PortView.actual M.slots b 1 v
  have oneSlot (i : Fin 4) : (childAt z i).elim 0 (fun a => if keep i.val then vertexVal a f else 0) =
      ∑ w ∈ kids, if S w = i.val then (if keep i.val then value w else 0) else 0 := by
    cases hc : childAt z i with
    | none =>
      symm
      apply Finset.sum_eq_zero
      intro w hw
      have hne : S w ≠ i.val := fun eq => by
        have := (childAt_actual_iff M b hd hp v i (b w)).mpr ⟨w,hw,eq,rfl⟩
        rw [hc] at this
        contradiction
      simp [hne]
    | some a =>
      obtain ⟨w,hw,hs,rfl⟩ := (childAt_actual_iff M b hd hp v i a).mp hc
      change S w = i.val at hs
      change w ∈ kids at hw
      rw [Finset.sum_eq_single w]
      · rw [ite_eq_left hs]
        rfl
      · intro u hu hne
        have hnu : S u ≠ i.val := by
          intro he
          obtain ⟨hu',hpu⟩ := (Finset.mem_filter.mp hu).2
          obtain ⟨hw',hpw⟩ := (Finset.mem_filter.mp hw).2
          exact hne (canonicalSiblingSlot_injective _ _ _ hd hu' hw' (hpu.trans hpw.symm) (he.trans hs.symm))
        simp [hnu]
      · exact fun h => False.elim (h hw)
  change (∑ i : Fin 4, (childAt z i).elim 0 (fun a => if keep i.val then vertexVal a f else 0)) = _
  simp_rw [oneSlot]
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w hw
  let i : Fin 4 := ⟨S w,childSlot_lt M b hd (Finset.mem_filter.mp hw).2.1⟩
  rw [Finset.sum_eq_single i]
  · simp [i,value]
  · intro j _ hj
    have hn : S w ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [hn]
  · simp

include hp in
theorem subtreeTest_iff (f : VertexField) (weight : V → ℕ) :
    (∀ v, subtreeTest f (weight v) (PortView.actual M.slots b 1 v)) ↔
      SubtreeTotals M.root P weight (fun v => vertexVal (b v) f) := by
  simp only [subtreeTest, childSum_actual M b hd hp, SubtreeTotals]
  simp [PortView.actual]

include hp in
private theorem namesTest_iff (hroot : ∀ v, (b v).1 = (M.typeAt v).root) :
    (∀ v, namesTest (PortView.actual M.slots b 1 v)) ↔
      PreorderNames M.root P S (treeRecord b).size (treeRecord b).name := by
  have hr (v : V) : (b v).1 = true ↔ v = M.root := by
    rw [hroot]
    exact decide_eq_true_iff
  have he (v : V) (i : Fin 4) :
      childSum (PortView.actual M.slots b 1 v) (fun j => decide (j < i.val)) .subtreeSize =
      ∑ w ∈ (treeChildren M.root P v).filter (fun w => S w < i.val), (treeRecord b).size w := by
    rw [childSum_actual M b hd hp]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext w
    simp
  constructor
  · intro h
    refine ⟨(h _).1 ((hr _).mpr rfl),fun w hw => ?_⟩
    let i : Fin 4 := ⟨S w,childSlot_lt M b hd hw⟩
    have hc := (childAt_actual_iff M b hd hp (P w) i (b w)).mpr
      ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw,rfl⟩,rfl,rfl⟩
    have hn := (h _).2 i _ hc
    rw [he] at hn
    exact hn
  · intro h v
    refine ⟨fun hv => ?_,fun i a hc => ?_⟩
    · obtain rfl := (hr _).mp hv
      exact h.1
    · obtain ⟨w,hw,hs,rfl⟩ := (childAt_actual_iff M b hd hp v i a).mp hc
      obtain ⟨hn,rfl⟩ := (Finset.mem_filter.mp hw).2
      rw [he,← hs]
      exact h.2 w hn

omit hd hp in
theorem treeTest_iff (hroot : ∀ v, (b v).1 = (M.typeAt v).root) :
    (∀ v, treeTest (PortView.actual M.slots b 1 v)) ↔
      ∃ ht : M.NameChecks (treeRecord b),
        (∀ v, vertexVal (b v) .parentPort = parentCode M _ ht.distances v) ∧
        (treeRecord b).size M.root ≤ N := by
  constructor
  · intro h
    obtain ⟨hd,hp⟩ := (distanceParentTest_iff M b hroot).mp (fun v => (h v).1)
    have hs := (subtreeTest_iff M b hd hp .subtreeSize (fun _ => 1)).mp (fun v => (h v).2.1)
    have hn := (namesTest_iff M b hd hp hroot).mp (fun v => (h v).2.2.1)
    have hr : (b M.root).1 = true := by simp [hroot,RootedMap.typeAt]
    exact ⟨⟨hd,hs,hn⟩,hp,(h M.root).2.2.2 hr⟩
  · rintro ⟨ht,hp,hcap⟩
    have hdist := (distanceParentTest_iff M b hroot).mpr ⟨ht.distances,hp⟩
    have hs := (subtreeTest_iff M b ht.distances hp .subtreeSize (fun _ => 1)).mpr ht.sizes
    have hn := (namesTest_iff M b ht.distances hp hroot).mpr ht.names
    refine fun v => ⟨hdist v,hs v,hn v,fun hv => ?_⟩
    change (b v).1 = true at hv
    obtain rfl : v = M.root := by simpa [hroot,RootedMap.typeAt] using hv
    exact hcap

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsDecode
section
/-! # Decoding the minimum on each face from the one-edge equations -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarCertSize Equiv.Perm

variable {N : ℕ}

variable {D : Type*} (φ : Equiv.Perm D) (own claim : D → FaceKey) (dist : D → ℕ)

/-- Decode by actually walking forward the reported number of steps. -/
def decodeFace (d : D) : D × ℕ := ((φ ^ dist d) d, dist d)

theorem CodedFaceEquations.hit (h : CodedFaceEquations φ own claim dist) (d : D) :
    own ((φ ^ dist d) d) = claim d := by
  induction d using (measure dist).wf.induction with
  | h d ih =>
    by_cases he : claim d = own d
    · rw [(h d).2.2.1 he, pow_zero, one_apply, he]
    · have hs := (h d).2.2.2 he
      have hh := ih (φ d) (by change dist (φ d) < dist d; omega)
      rw [hs, pow_succ, mul_apply, hh, (h d).1]

theorem decodeFace_valid [LinearOrder D] (ho : StrictMono own)
    (h : CodedFaceEquations φ own claim dist) : PlanarFace.Valid φ (decodeFace φ dist) where
  constant d := ho.injective (by
    change own ((φ ^ dist (φ d)) (φ d)) = own ((φ ^ dist d) d)
    rw [h.hit, h.hit, (h d).1])
  lower d := ho.le_iff_le.mp (by
    change own ((φ ^ dist d) d) ≤ own d
    rw [h.hit]
    exact (h d).2.1)
  zero d hd := (h d).2.2.1 ((h.hit φ own claim dist d).symm.trans (congrArg own hd))
  step d hd := (h d).2.2.2 (fun he => hd (ho.injective ((h.hit φ own claim dist d).trans he)))

theorem codedFaceEquations_of_valid [LinearOrder D] (ho : StrictMono own)
    {f : D → D × ℕ} (hf : PlanarFace.Valid φ f) :
    CodedFaceEquations φ own (fun d => own (f d).1) (fun d => (f d).2) :=
  fun d => ⟨congrArg own (hf.constant d), ho.monotone (hf.lower d),
    fun he => hf.zero d (ho.injective he), fun he => hf.step d (fun hh => he (congrArg own hh))⟩

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable (b : V → BaseAlphabet N)

/-- The dart order is the lexicographic order on the two encoded coordinates. -/
theorem selfKey_strictMono (hinj : Function.Injective (fun v => vertexVal (b v) .preorderName)) :
    letI := M.graph.namedPortOrder ⟨_,hinj⟩ M.slots
    StrictMono (atDart M b selfKey) := by
  let key : V ↪ ℕ := ⟨_,hinj⟩
  let := M.graph.namedPortOrder key M.slots
  intro a d h
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases (M.graph.namedPortOrder_lt key M.slots a d).mp h with hl | ⟨he,hl⟩
  · exact Or.inl hl
  · exact Or.inr ⟨he, Nat.succ_lt_succ hl⟩

/-- The marked-port weight, computed solely from the four labels. -/
def markedCount (x : BaseAlphabet N) : ℕ :=
  (Finset.univ.filter (fun i : Fin 4 => (x.2.1 i).isSome ∧ faceKey x i = selfKey x i)).card

/-- The edge weight is the number of outgoing slots, including the outgoing
end of a loop. -/
def tailCount (x : BaseAlphabet N) : ℕ :=
  (Finset.univ.filter (fun i : Fin 4 => x.2.1 i = some false)).card

theorem card_slots_filter (v : V) (P : Fin 4 → Prop) [DecidablePred P]
    (hP : ∀ i, P i → ∃ p, M.slots v p = i) :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun p : M.graph.Port v => P (M.slots v p))).card := by
  symm
  apply Finset.card_bij (fun p _ => M.slots v p)
  · exact fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
  · exact fun _ _ _ _ he => (M.slots v).injective he
  · intro i hi
    obtain ⟨p,rfl⟩ := hP i (Finset.mem_filter.mp hi).2
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,rfl⟩

theorem padded_at_port {v : V} (p : M.graph.Port v) :
    RootedMap.paddedDirection (M.typeAt v) (M.slots v p) = some p.val.2 := by
  unfold RootedMap.paddedDirection
  have hi : (M.slots v p).val < (M.typeAt v).degree.val := (M.num v p).isLt
  rw [dite_eq_left hi]
  change some (((M.num v).symm (M.num v p)).val.2) = _
  simp

theorem exists_port_of_padded {v : V} (i : Fin 4)
    (hi : (RootedMap.paddedDirection (M.typeAt v) i).isSome) : ∃ p, M.slots v p = i := by
  unfold RootedMap.paddedDirection at hi
  split at hi
  · rename_i h
    exact ⟨(M.num v).symm ⟨i.val,h⟩, Fin.ext (by simp [RootedMap.slots])⟩
  · cases hi

theorem tailCount_eq (ht : ∀ v, (b v).2.1 = RootedMap.paddedDirection (M.typeAt v)) (v : V) :
    tailCount (b v) = PlanarPatch.edgeWeight M.graph v := by
  classical
  unfold tailCount
  rw [card_slots_filter M v _ (fun i hi => exists_port_of_padded M i (by rw [← ht v, hi]; rfl))]
  simp [PlanarPatch.edgeWeight, ht, padded_at_port]

theorem markedCount_eq (ht : ∀ v, (b v).2.1 = RootedMap.paddedDirection (M.typeAt v))
    {f : E × Bool → (E × Bool) × ℕ} [LinearOrder (E × Bool)]
    (hinj : Function.Injective (atDart M b selfKey))
    (hf : ∀ p, atDart M b faceKey p = atDart M b selfKey (f p).1) (v : V) :
    markedCount (b v) = PlanarPatch.faceWeight M.graph f v := by
  classical
  unfold markedCount
  rw [card_slots_filter M v _ (fun i hi => exists_port_of_padded M i (by rw [← ht v]; exact hi.1))]
  unfold PlanarPatch.faceWeight
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht, padded_at_port,
    Option.isSome_some, eq_self, true_and]
  rw [← atDart_val M b p faceKey, ← atDart_val M b p selfKey, hf, hinj.eq_iff]

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsPatchCandidates
section
/-! # Reconstructing the candidate tests on the named vertices of a port view -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

abbrev PatchRow (N : ℕ) := PortView (BaseAlphabet N) 1

variable {N : ℕ}

def rowName (s : PatchRow N) := vertexVal s.1 .preorderName
def rowRound (s : PatchRow N) := vertexVal s.1 .removalRound

def rowTarget (s : PatchRow N) (i : Fin 4) : Option ℕ :=
  (s.2 i).map fun p => vertexVal p.2 .preorderName

def namedStep (rows : Finset (PatchRow N)) (x : ℕ) (i : Fin 4) (y : ℕ) : Prop :=
  ∃ s ∈ rows, rowName s = x ∧ rowTarget s i = some y

def namedGraph (rows : Finset (PatchRow N)) : SimpleGraph ℕ where
  Adj x y := x ≠ y ∧ ((∃ i, namedStep rows x i y) ∨ (∃ i, namedStep rows y i x))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def namedRemaining (rows : Finset (PatchRow N)) (t : ℕ) : Finset ℕ :=
  (rows.filter fun s => t < rowRound s).image rowName

def namedBoundary (rows : Finset (PatchRow N)) (R P : Finset ℕ) : ℕ := by
  classical
  exact ∑ x ∈ P, (Finset.univ.filter (fun i : Fin 4 => ∃ y ∈ R \ P, namedStep rows x i y)).card

def namedCandidates (rows : Finset (PatchRow N)) (K : ℕ) (ε : ℝ) (R : Finset ℕ) :
    Finset (Finset ℕ) := by
  classical
  exact R.powerset.filter fun P => P.Nonempty ∧ ((namedGraph rows).induce (P : Set ℕ)).Connected ∧
    P.card ≤ K ∧ (namedBoundary rows R P : ℝ) ≤ ε * P.card

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable (b : V → BaseAlphabet N) (key : V ↪ ℕ) (hk : ∀ v, vertexVal (b v) .preorderName = key v)
variable (r : ℕ) (v : V)

abbrev observedRows := patchRows r (PortView.actual M.slots b (r+1) v)

def reportedBall (t : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun w =>
    t < vertexVal (b w) .removalRound ∧ (underlying M.graph.tail M.graph.head).edist v w ≤ r

include hk in
theorem namedRemaining_actual (t : ℕ) :
    namedRemaining (observedRows M b r v) t = (reportedBall M b r v t).map key := by
  classical
  ext x
  simp only [namedRemaining, Finset.mem_image, Finset.mem_filter, observedRows, patchRows_actual,
    Finset.mem_map, reportedBall, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s,⟨⟨w,hw,rfl⟩,ht⟩,rfl⟩
    exact ⟨w,⟨ht,hw⟩,(hk w).symm⟩
  · rintro ⟨w,⟨ht,hw⟩,rfl⟩
    exact ⟨_,⟨⟨w,hw,rfl⟩,ht⟩,hk w⟩

include hk in
theorem namedStep_actual {x y : V} (i : Fin 4)
    (hx : (underlying M.graph.tail M.graph.head).edist v x ≤ r) :
    namedStep (observedRows M b r v) (key x) i (key y) ↔
      ∃ j, M.graph.portStep M.slots x i = some (y,j) := by
  classical
  have target (a : V) : rowTarget (PortView.actual M.slots b 1 a) i =
      (M.graph.portStep M.slots a i).map (fun p => key p.1) := by
    cases h : M.graph.portStep M.slots a i <;> simp [rowTarget,PortView.actual,h,hk]
  constructor
  · rintro ⟨s,hs,hn,ht⟩
    obtain ⟨a,_,rfl⟩ := (patchRows_actual M b r v s).mp hs
    obtain rfl : a = x := key.injective ((hk a).symm.trans hn)
    rw [target] at ht
    cases h : M.graph.portStep M.slots a i with
    | none => simp [h] at ht
    | some p =>
      have he : p.1 = y := key.injective (by simpa [h] using ht)
      exact ⟨p.2, by simp [← he]⟩
  · rintro ⟨j,h⟩
    refine ⟨_, (patchRows_actual M b r v _).mpr ⟨x,hx,rfl⟩,hk x,?_⟩
    rw [target,h]
    rfl

include hk in
theorem namedConnected_actual {t : ℕ} {P : Finset V} (hP : P ⊆ reportedBall M b r v t) :
    ((namedGraph (observedRows M b r v)).induce (P.map key : Set ℕ)).Connected ↔
      Connected M.graph.tail M.graph.head P := by
  classical
  have hball {x : V} (hx : x ∈ P) :=
    (Finset.mem_filter.mp (hP hx)).2.2
  let iso : (underlying M.graph.tail M.graph.head).induce (P : Set V) ≃g
      (namedGraph (observedRows M b r v)).induce (P.map key : Set ℕ) :=
    { toEquiv := Finset.equivMap key P
      map_rel_iff' := by
        intro x y
        change (key x.val ≠ key y.val ∧ _) ↔ (underlying M.graph.tail M.graph.head).Adj x y
        simp only [ne_eq, key.injective.eq_iff]
        constructor
        · rintro ⟨hne,⟨i,hs⟩ | ⟨i,hs⟩⟩
          · exact (adj_iff_step M).mpr ⟨hne,i,(namedStep_actual M b key hk r v i (hball x.property)).mp hs⟩
          · exact ((adj_iff_step M).mpr ⟨Ne.symm hne,i,(namedStep_actual M b key hk r v i (hball y.property)).mp hs⟩).symm
        · intro h
          obtain ⟨hne,i,hs⟩ := (adj_iff_step M).mp h
          exact ⟨hne, Or.inl ⟨i, (namedStep_actual M b key hk r v i (hball x.property)).mpr hs⟩⟩ }
  exact iso.connected_iff.symm

include hk in
theorem namedBoundary_actual_slots {t : ℕ} {P : Finset V} (hP : P ⊆ reportedBall M b r v t) :
    namedBoundary (observedRows M b r v) ((reportedBall M b r v t).map key) (P.map key) =
      ∑ x ∈ P, (Finset.univ.filter (fun i : Fin 4 =>
        ∃ y j, M.graph.portStep M.slots x i = some (y,j) ∧ y ∈ reportedBall M b r v t ∧ y ∉ P)).card := by
  classical
  rw [namedBoundary, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x hx
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  have hball := (Finset.mem_filter.mp (hP hx)).2.2
  constructor
  · rintro ⟨a,⟨ha,hp⟩,hs⟩
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,hj⟩ := (namedStep_actual M b key hk r v i hball).mp hs
    exact ⟨y,j,hj,hy,fun h => hp (Finset.mem_map_of_mem _ h)⟩
  · rintro ⟨y,j,hj,hy,hp⟩
    exact ⟨key y,⟨Finset.mem_map_of_mem _ hy, fun h => hp ((Finset.mem_map' _).mp h)⟩,
      (namedStep_actual M b key hk r v i hball).mpr ⟨j,hj⟩⟩

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsPatch
section
/-! # The removal-round test on a single labeled port view

The last layer supplies all boundary incidences of the named vertices in the
closed ball of radius `2*K+1`. Selection there agrees with selection in the
full remainder for each candidate containing the center.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {N : ℕ}

/-- The same bounded-view test is used on every rooted map. -/
def patchValid (K : ℕ) (ε : ℝ) (z : PortView (BaseAlphabet N) (2*K+2)) : Prop :=
  let rows := patchRows (2*K+1) z
  let d := vertexVal z.1 .removalRound
  let x := vertexVal z.1 .preorderName
  0 < d ∧ d ≤ N ∧ ∀ t < d,
    let B := selected (Function.Embedding.refl ℕ) (namedCandidates rows K ε (namedRemaining rows t))
    (d = t+1 ↔ ∃ P ∈ B, x ∈ P) ∧
      ∀ P ∈ B, x ∈ P → vertexVal z.1 .patchName = leastName (Function.Embedding.refl ℕ) P

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable (b : V → BaseAlphabet N) (key : V ↪ ℕ) (hk : ∀ v, vertexVal (b v) .preorderName = key v)

include hk in
private theorem namedCandidates_actual (K r t : ℕ) (ε : ℝ) (v : V) :
    namedCandidates (observedRows M b r v) K ε (namedRemaining (observedRows M b r v) t) =
      (candidatesOn M.graph.tail M.graph.head K ε (reportedBall M b r v t)).image (Finset.map key) := by
  classical
  let R := reportedBall M b r v t
  let rows := observedRows M b r v
  have hc (P : Finset V) (hP : P ⊆ R) :
      P.map key ∈ namedCandidates rows K ε (R.map key) ↔ Candidate M.graph.tail M.graph.head K ε R P := by
    have hb : namedBoundary rows (R.map key) (P.map key) = (boundary M.graph.tail M.graph.head R P).card := by
      refine (namedBoundary_actual_slots M b key hk r v hP).trans ?_
      convert! (boundary_card_eq_slots M R P).symm using 3
    have hconn : ((namedGraph rows).induce (P.map key : Set ℕ)).Connected ↔
        Connected M.graph.tail M.graph.head P := namedConnected_actual M b key hk r v hP
    simp only [namedCandidates, Finset.mem_filter, Finset.mem_powerset, Finset.map_subset_map,
      Finset.map_nonempty, Finset.card_map, hconn, hb, Candidate]
    tauto
  rw [namedRemaining_actual M b key hk r v]
  ext Q
  constructor
  · intro h
    have hQ := Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
    obtain ⟨P,hP,rfl⟩ := Finset.subset_map_iff.mp hQ
    exact Finset.mem_image.mpr ⟨P,mem_candidatesOn.mpr ((hc P hP).mp h),rfl⟩
  · intro h
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp h
    have hm := mem_candidatesOn.mp hP
    exact (hc P hm.2.1).mpr hm

def patchRecord (v : V) : ℕ × ℕ := (vertexVal (b v) .removalRound, vertexVal (b v) .patchName)

include hk in
private theorem centeredSelected_actual (K t : ℕ) (ε : ℝ) (v : V) (Q : Finset ℕ) :
    let rows := observedRows M b (2*K+1) v
    let C := candidatesOn M.graph.tail M.graph.head K ε
    let R := reportedRemaining Finset.univ (patchRecord b) t
    (Q ∈ selected (Function.Embedding.refl ℕ) (namedCandidates rows K ε (namedRemaining rows t)) ∧ key v ∈ Q) ↔
      ∃ P ∈ roundSelected key C R, v ∈ P ∧ P.map key = Q := by
  classical
  dsimp only
  rw [namedCandidates_actual M b key hk]
  have restrict (P : Finset V) (hv : v ∈ P) :
      P ∈ roundSelected key (candidatesOn M.graph.tail M.graph.head K ε)
          (reportedBall M b (2*K+1) v t) ↔
        P ∈ roundSelected key (candidatesOn M.graph.tail M.graph.head K ε)
          (reportedRemaining Finset.univ (patchRecord b) t) := by
    apply roundSelected_congr_of_agreeOnBall key hv
    intro u hu
    change (u ∈ Finset.univ.filter fun w => _ ∧ _) ↔ u ∈ Finset.univ.filter _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_iff_left hu
  constructor
  · rintro ⟨hs,hv⟩
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp ((mem_selected _).mp hs).1
    have hv' := (Finset.mem_map' key).mp hv
    exact ⟨P,(restrict P hv').mp ((mem_selected_map_iff key).mp hs),hv',rfl⟩
  · rintro ⟨P,hP,hv,rfl⟩
    exact ⟨(mem_selected_map_iff key).mpr ((restrict P hv).mpr hP), Finset.mem_map_of_mem _ hv⟩

/-- Under the injective preorder names enforced by the tree checks, the true
views pass the patch tables precisely for the valid reported rounds and names. -/
theorem patchValid_actual_iff (hk' : Function.Injective (fun v => vertexVal (b v) .preorderName))
    (K : ℕ) (ε : ℝ) :
    (∀ v, patchValid K ε (PortView.actual M.slots b (2*K+2) v)) ↔
      RecordsValid ⟨_,hk'⟩ (candidatesOn M.graph.tail M.graph.head K ε) Finset.univ N (patchRecord b) := by
  classical
  let key : V ↪ ℕ := ⟨_,hk'⟩
  let C := candidatesOn M.graph.tail M.graph.head K ε
  let R := fun t => reportedRemaining Finset.univ (patchRecord b) t
  have checks (v : V) (t : ℕ) :
      let rows := observedRows M b (2*K+1) v
      let B := selected (Function.Embedding.refl ℕ) (namedCandidates rows K ε (namedRemaining rows t))
      (((patchRecord b v).1 = t+1 ↔ ∃ Q ∈ B, key v ∈ Q) ∧
        ∀ Q ∈ B, key v ∈ Q → (patchRecord b v).2 = leastName (Function.Embedding.refl ℕ) Q) ↔
      (((patchRecord b v).1 = t+1 ↔ ∃ P ∈ roundSelected key C (R t), v ∈ P) ∧
        ∀ P ∈ roundSelected key C (R t), v ∈ P → (patchRecord b v).2 = leastName key P) := by
    dsimp only
    have equiv := centeredSelected_actual M b key (fun _ => rfl) K t ε v
    have hex :
        (∃ Q ∈ selected (Function.Embedding.refl ℕ) (namedCandidates (observedRows M b (2*K+1) v) K ε (namedRemaining (observedRows M b (2*K+1) v) t)), key v ∈ Q) ↔
        ∃ P ∈ roundSelected key C (R t), v ∈ P := by
      constructor
      · rintro ⟨Q,hQ,hv⟩
        obtain ⟨P,hP,hv',_⟩ := (equiv Q).mp ⟨hQ,hv⟩
        exact ⟨P,hP,hv'⟩
      · rintro ⟨P,hP,hv⟩
        have hh := (equiv (P.map key)).mpr ⟨P,hP,hv,rfl⟩
        exact ⟨_,hh.1,hh.2⟩
    rw [hex]
    apply and_congr_right
    intro _
    constructor
    · intro h P hP hv
      have hh := (equiv (P.map key)).mpr ⟨P,hP,hv,rfl⟩
      simpa only [leastName_map] using h _ hh.1 hh.2
    · intro h Q hQ hv
      obtain ⟨P,hP,hv',rfl⟩ := (equiv Q).mp ⟨hQ,hv⟩
      simpa only [leastName_map] using h _ hP hv'
  constructor
  · intro h
    exact ⟨fun v _ => ⟨(h v).1,(h v).2.1⟩, fun v _ t ht => (checks v t).mp ((h v).2.2 t ht)⟩
  · intro h v
    have hv := h.1 v (Finset.mem_univ _)
    exact ⟨hv.1,hv.2,fun t ht => (checks v t).mpr (h.2 v (Finset.mem_univ _) t ht)⟩

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsStar
section
/-! # The tree and Euler part of the uniform vertex table -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize
open RootedMap (Certificate)

variable {N : ℕ}

/-- Euler's integer equation, read on the root label. The one-vertex map has
one exterior face. -/
def eulerTest (x : BaseAlphabet N) : Prop :=
  x.1 = true → (vertexVal x .subtreeSize : ℤ) - vertexVal x .subtreeEdges +
    (if baseDegree x = 0 then 1 else vertexVal x .subtreeFaces : ℕ) = 2

/-- The tests which use only the centered one-step view. -/
def starTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  treeTest z ∧ faceTest z ∧ subtreeTest .subtreeEdges (tailCount z.1) z ∧
    subtreeTest .subtreeFaces (markedCount z.1) z ∧ eulerTest z.1

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable {K : ℕ} {ε : ℝ} (b : V → BaseAlphabet N)

/-- Unpack all numerical fields. Walking to a claimed minimum is defined for
any input, and the face tests ensure that it reaches the claimed coordinates. -/
def unpack : Certificate V E where
  toTreeNameRecord := treeRecord b
  face := decodeFace M.num.rotation.picture.face (atDart M b (fun x i => portVal x i .forwardDistance))
  edges v := vertexVal (b v) .subtreeEdges
  faces v := vertexVal (b v) .subtreeFaces
  patch v := (vertexVal (b v) .removalRound,vertexVal (b v) .patchName)

def TypesAgree : Prop :=
  ∀ v, (b v).1 = (M.typeAt v).root ∧ (b v).2.1 = RootedMap.paddedDirection (M.typeAt v)

/-- Decoding valid star records leaves only the bounded-neighborhood patch
predicate to complete the certificate. -/
theorem unpack_checked (ht : TypesAgree M b)
    (hs : ∀ v, starTest (PortView.actual M.slots b 1 v)) :
    ∃ hn : M.NameChecks (treeRecord b),
      ∀ K ε, RecordsValid ⟨_,hn.name_injective⟩ (candidatesOn M.graph.tail M.graph.head K ε)
        Finset.univ N (unpack M b).patch → M.CertificateChecks N K ε (unpack M b) := by
  obtain ⟨hn,hp,hcap⟩ := (treeTest_iff M b (fun v => (ht v).1)).mp (fun v => (hs v).1)
  refine ⟨hn, fun K ε patch => ?_⟩
  obtain ⟨hf,-⟩ := (faceTest_iff M b (fun v => (ht v).2)).mp (fun v => (hs v).2.1)
  let := M.graph.namedPortOrder ⟨_,hn.name_injective⟩ M.slots
  have ho := selfKey_strictMono M b hn.name_injective
  have valid := decodeFace_valid _ _ _ _ ho hf
  have he (v : V) := tailCount_eq M b (fun w => (ht w).2) v
  have hm (v : V) := markedCount_eq M b (fun w => (ht w).2) ho.injective
    (f := (unpack M b).face) (fun p => (hf.hit _ _ _ _ p).symm) v
  have hE := (subtreeTest_iff M b hn.distances hp .subtreeEdges _).mp (fun v => (hs v).2.2.1)
  have hF := (subtreeTest_iff M b hn.distances hp .subtreeFaces _).mp (fun v => (hs v).2.2.2.1)
  have hr : (b M.root).1 = true := by rw [(ht _).1]; simp [RootedMap.typeAt]
  have heu := (hs M.root).2.2.2.2 hr
  refine ⟨hn,hcap,valid,?_,?_,?_,patch⟩
  · intro v
    simpa only [PortView.actual,he,unpack] using hE v
  · intro v
    simpa only [PortView.actual,hm,unpack] using hF v
  · change (vertexVal (b M.root) .subtreeSize : ℤ) - vertexVal (b M.root) .subtreeEdges +
      (if Fintype.card (M.graph.Port M.root) = 0 then 1 else vertexVal (b M.root) .subtreeFaces : ℕ) = 2
    change (vertexVal (b M.root) .subtreeSize : ℤ) - vertexVal (b M.root) .subtreeEdges +
      (if baseDegree (b M.root) = 0 then 1 else vertexVal (b M.root) .subtreeFaces : ℕ) = 2 at heu
    rwa [baseDegree_eq _ _ (ht _).2] at heu

/-- Packing after a successful decode reproduces every field, including the
three padded zeros at each vacant slot. -/
theorem encode_unpack_eq (hN : 1 ≤ N) (ht : TypesAgree M b)
    (hs : ∀ v, starTest (PortView.actual M.slots b 1 v))
    (h : M.CertificateChecks N K ε (unpack M b)) : M.encodeBase hN h = b := by
  obtain ⟨_,hp,_⟩ := (treeTest_iff M b (fun v => (ht v).1)).mp (fun v => (hs v).1)
  obtain ⟨hf,hvac⟩ := (faceTest_iff M b (fun v => (ht v).2)).mp (fun v => (hs v).2.1)
  funext v
  apply Prod.ext (ht v).1.symm
  apply Prod.ext (ht v).2.symm
  funext f
  apply Fin.ext
  cases f with
  | inl s =>
    cases s with
    | parentPort => exact (hp v).symm
    | _ => rfl
  | inr s =>
    rcases s with ⟨i,j⟩
    change M.portField (c := unpack M b) v i j = portVal (b v) i j
    by_cases hi : ∃ p, M.slots v p = i
    · obtain ⟨p,rfl⟩ := hi
      rcases p with ⟨d,rfl⟩
      have he := hf.hit _ _ _ _ d
      cases j with
      | minimumVertex =>
        simpa [RootedMap.portField, slotFace_port, dartCode, unpack, decodeFace,
          atDart, selfKey, faceKey, treeRecord] using congrArg (fun k : FaceKey => (ofLex k).1) he
      | minimumPort =>
        simp only [RootedMap.portField, slotFace_port]
        exact congrArg (fun k : FaceKey => (ofLex k).2) he
      | forwardDistance =>
        simp only [RootedMap.portField, slotFace_port, unpack, decodeFace]
        rfl
    · cases j <;> simp [RootedMap.portField, slotFace_none _ _ _ _ _ _ hi, hvac _ _ hi]

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsStarEncoding
section
/-! # Completeness of the tree, face, and Euler checks on encoded records -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable {N K : ℕ} {ε : ℝ} {c : RootedMap.Certificate V E}

/-- A simultaneous certificate satisfies every one-step vertex test after its
named darts and tree fields have been packed in the common bounded alphabet. -/
theorem encode_starTest (hN : 1 ≤ N) (h : M.CertificateChecks N K ε c) (v : V) :
    starTest (PortView.actual M.slots (M.encodeBase hN h) 1 v) := by
  let b := M.encodeBase hN h
  have ht : TypesAgree M b := fun _ => ⟨rfl,rfl⟩
  have hn : M.NameChecks (treeRecord b) := h.tree
  have hp (w : V) : vertexVal (b w) .parentPort = parentCode M _ hn.distances w := rfl
  have tree := (treeTest_iff M b (fun w => (ht w).1)).mpr ⟨hn,hp,h.cap⟩
  let := M.graph.namedPortOrder ⟨c.name,h.tree.name_injective⟩ M.slots
  have ho := selfKey_strictMono M b hn.name_injective
  have hclaim (d : E × Bool) : atDart M b faceKey d = atDart M b selfKey (c.face d).1 := by
    change toLex (M.portField (c := c) _ _ .minimumVertex, M.portField (c := c) _ _ .minimumPort) = _
    simp only [RootedMap.portField,slotFace_port]
    rfl
  have hdist (d : E × Bool) :
      atDart M b (fun x i => portVal x i .forwardDistance) d = (c.face d).2 := by
    change M.portField (c := c) _ _ .forwardDistance = _
    simp only [RootedMap.portField,slotFace_port]
  have face : ∀ w, faceTest (PortView.actual M.slots b 1 w) := by
    apply (faceTest_iff M b (fun w => (ht w).2)).mpr
    refine ⟨?_,?_⟩
    · rw [funext hclaim,funext hdist]
      exact codedFaceEquations_of_valid _ _ ho h.face
    · intro w i hi f
      change M.portField (c := c) w i f = 0
      cases f <;> simp [RootedMap.portField,slotFace_none _ _ _ _ _ _ hi]
  have edgeWeights := tailCount_eq M b (fun w => (ht w).2)
  have faceWeights := markedCount_eq M b (fun w => (ht w).2) ho.injective hclaim
  refine ⟨tree v,face v,?_,?_,?_⟩
  · change subtreeTest .subtreeEdges (tailCount (b v)) (PortView.actual M.slots b 1 v)
    rw [edgeWeights]
    exact (subtreeTest_iff M b hn.distances hp .subtreeEdges (edgeWeight M.graph)).mpr h.edges v
  · change subtreeTest .subtreeFaces (markedCount (b v)) (PortView.actual M.slots b 1 v)
    rw [faceWeights]
    exact (subtreeTest_iff M b hn.distances hp .subtreeFaces (faceWeight M.graph c.face)).mpr h.faces v
  · intro hr
    have hroot : v = M.root := decide_eq_true_iff.mp hr
    subst v
    change (c.size M.root : ℤ) - c.edges M.root +
      (if baseDegree (b M.root) = 0 then 1 else c.faces M.root : ℕ) = 2
    rw [baseDegree_eq _ _ (ht _).2]
    exact h.euler

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchRoleHeader
section
/-! # Header bits and gates for the patch replacement catalogue -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace PortGraph


/-- Encode the actual dependent family of record/list-position/role triples.
The factor for the list position contributes exactly one copy of the old
width to each endpoint's header. -/
theorem card_replacement_roles {R : Type*} [Fintype R] {n w tokens c b : ℕ}
    (hn : 0 < n) (hr : Fintype.card R ≤ (2*n)^tokens)
    (L : R → ℕ) (hL : ∀ r, L r ≤ 2^(w+c))
    (roles : (j : (r : R) × Fin (L r)) → Type*) [∀ j, Fintype (roles j)]
    (hroles : ∀ j, Fintype.card (roles j) ≤ b) :
    Fintype.card ((j : (r : R) × Fin (L r)) × roles j) ≤
      2^(w + (tokens+c+b)*Nat.clog 2 (2*n)) := by
  let ℓ := Nat.clog 2 (2*n)
  have hℓ : 1 ≤ ℓ := Nat.clog_pos (by decide) (by omega)
  have hr' : Fintype.card R ≤ 2^(tokens*ℓ) :=
    hr.trans (by
      rw [mul_comm tokens, pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have hJ : Fintype.card ((r : R) × Fin (L r)) ≤ Fintype.card R * 2^(w+c) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _r : R, 2^(w+c) := Finset.sum_le_sum fun r _ => by simpa using hL r
      _ = _ := by simp
  calc
    _ = ∑ j, Fintype.card (roles j) := Fintype.card_sigma
    _ ≤ ∑ _j : (r : R) × Fin (L r), b := Finset.sum_le_sum fun j _ => hroles j
    _ = Fintype.card ((r : R) × Fin (L r)) * b := by simp
    _ ≤ (2^(tokens*ℓ) * 2^(w+c)) * 2^b :=
      Nat.mul_le_mul (hJ.trans (Nat.mul_le_mul_right _ hr')) Nat.lt_two_pow_self.le
    _ ≤ _ := by
      simp only [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      change tokens * ℓ + (w+c) + b ≤ w+(tokens+c+b)*ℓ
      nlinarith only [Nat.mul_le_mul_left c hℓ, Nat.mul_le_mul_left b hℓ]

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end
end
