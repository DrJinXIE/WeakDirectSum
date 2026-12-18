module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Source sections preserved. Import the prerequisites for this group once.
public import OAI.SpectralParts.Batch01
public import OAI.SpectralParts.Batch07
public import OAI.SpectralParts.Batch03
public import OAI.SpectralParts.Batch06
public import OAI.Grouped.G004
public import OAI.SpectralParts.Batch02
public import OAI.SpectralParts.Batch04
public import OAI.SpectralParts.Batch05
public import Mathlib.Analysis.Convex.Function
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

-- PART OAI.SpectralParts.P30
section


-- MODULE OAI.Fused.B0114x3
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PortWiringClass
section
/-! # The tensor class of an arbitrary finite port wiring -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph

open SiteTensor
open scoped Classical BigOperators

variable {V E : Type} (G : PortGraph V E) (K : Type*) [Field K] [Fintype V] [Nonempty V]
    [Fintype E] (A : E → Type) [∀ e, Fintype (A e)]

/-- One leg per vertex records exactly the wire values at all of its ports. -/
def rawWiring : Raw.{0} V K where
  Leg := G.State A
  finiteLeg _ := inferInstance
  coeff := G.wiring A

/-- An individual wire is the common-label diagonal on its two endpoints. -/
def edgeRaw (e : E) : Raw.{0} V K :=
  (Raw.diagonal (Fin 2) K (A e)).group ![G.tail e, G.head e]

private def endBit (j : Fin 2) : Bool := j != 0

private def endIndex : Bool → Fin 2
  | false => 0
  | true => 1

private theorem bit_index (b : Bool) : endBit (endIndex b) = b := by cases b <;> rfl

private theorem index_bit (j : Fin 2) : endIndex (endBit j) = j := by fin_cases j <;> rfl

omit [Fintype V] [Nonempty V] [Fintype E] in
private theorem vertex_bit (e : E) (j : Fin 2) :
    G.vertex e (endBit j) = ![G.tail e, G.head e] j := by fin_cases j <;> rfl

private def splitPorts (v : V) : G.State A v ≃ ((e : E) → (G.edgeRaw K A e).Leg v) where
  toFun x e j := x ⟨(e,endBit j.val),(G.vertex_bit e j.val).trans j.property⟩
  invFun y p := y p.val.1 ⟨endIndex p.val.2, by
    rw [← G.vertex_bit, bit_index]; exact p.property⟩
  left_inv x := by
    funext ⟨⟨e,b⟩,h⟩
    cases b <;> rfl
  right_inv x := by
    funext e j
    dsimp
    exact congrArg (x e) (Subtype.ext (index_bit _))

omit [Fintype V] [Nonempty V] [Fintype E] in
private theorem edgeRaw_split_coeff (x : (i : V) → G.State A i) (e : E) :
    (G.edgeRaw K A e).coeff (fun i => G.splitPorts K A i (x i) e) =
      if x (G.tail e) ⟨(e,false),rfl⟩ = x (G.head e) ⟨(e,true),rfl⟩ then 1 else 0 := by
  let s : Fin 2 → A e := ![x (G.tail e) ⟨(e,false),rfl⟩, x (G.head e) ⟨(e,true),rfl⟩]
  have he : (G.edgeRaw K A e).coeff (fun i => G.splitPorts K A i (x i) e) =
      (Raw.diagonal (Fin 2) K (A e)).coeff s := by
    apply congrArg (Raw.diagonal (Fin 2) K (A e)).coeff
    funext i
    fin_cases i <;> rfl
  rw [he, Raw.diagonal_coeff_at (0 : Fin 2)]
  simp [s, Fin.forall_fin_two, eq_comm]

/-- The local port test tensor is exactly the tensor product of the independent
wires, including loops and parallel edges. -/
theorem ofRaw_rawWiring :
    ofRaw (G.rawWiring K A) = ∏ e, ofRaw (G.edgeRaw K A e) := by
  let j := (Fintype.equivFin E).symm
  rw [← Equiv.prod_comp j (fun e => ofRaw (G.edgeRaw K A e)), ← ofRaw_finProduct]
  apply ofRaw_eq_iff.mpr
  let eqv (v : V) := (G.splitPorts K A v).trans (Equiv.piCongrLeft' _ j.symm)
  apply Raw.reindex_equivalent (X := G.rawWiring K A)
    (Y := Raw.finProduct (fun i => G.edgeRaw K A (j i))) eqv
  intro (x : (i : V) → G.State A i)
  change G.wiring A x = ∏ i, (G.edgeRaw K A (j i)).coeff (fun v => G.splitPorts K A v (x v) (j i))
  simp_rw [edgeRaw_split_coeff]
  rw [Equiv.prod_comp j (fun e => if x (G.tail e) ⟨(e,false),rfl⟩ = x (G.head e) ⟨(e,true),rfl⟩ then (1:K) else 0)]
  simp only [wiring, Fintype.prod_boole]
  split_ifs <;> trivial

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TriangleAPComparison
section
/-! # The comparison between the triangle of wires and the common pair of labels -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SiteTensor

/-- The pair diagonal is a degeneration of the triangle of wires of dimension `2r`. -/
theorem diagonal_mem_triangleWireClosure (K : Type*) [Field K] [Infinite K] (r : ℕ) :
    (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff ∈
      affineZariskiClosure {Y | Crossing.IsRestriction Y
        (Crossing.basisTensor (F := K) (triangleWireTerm (2*r)))} :=
  mem_restrictionClosure_of_isRestriction (diagonal_restricts_triangleAPTensor K r)
    (triangleAPTensor_mem_restrictionClosure K (2*r))

/-- Each ground-field spectral point values the common pair of labels at most
as highly as the three wires of twice the label dimension. -/
theorem triangleDiagonal_value_le (K : Type*) [Field K] (r : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop)) :
    coeffValue φ (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff ≤
      coeffValue φ (Crossing.basisTensor (F := K) (triangleWireTerm (2*r))) :=
  (φ.2.2.2.2.2 _ _ (show ofCoeffs (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff ≤
    ofCoeffs (triangleAPTensor K (2*r)) from diagonal_restricts_triangleAPTensor K r)).trans
    (triangleAPTensor_value_le_wire K (2*r) φ)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FinitePlacementNormalization
section
/-! # Normalization of prices along finite placements

Append a scalar leg at each ambient site. The resulting placement is surjective,
so grouping pulls the ambient spectral point back to the enlarged set of sites.
Normalizing on the original sites expresses every placed price in terms of the
price of the placed binary diagonal.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section

variable {I J : Type} {F : Type*} [Fintype I] [Fintype J] [Field F]

/-- Scalar legs appended before grouping contribute one basis choice at each site. -/
theorem Raw.group_withTrivial_equivalent (σ : I → J) (T : Raw.{0} I F) :
    ((T.withTrivial J).group (Sum.elim σ id)).Equivalent (T.group σ) := by
  let e (j : J) : (((T.withTrivial J).group (Sum.elim σ id)).Leg j) ≃ (T.group σ).Leg j :=
    { toFun := fun x i => x ⟨.inl i.val, i.property⟩
      invFun := fun y i => match i with
        | ⟨.inl k, h⟩ => y ⟨k, h⟩
        | ⟨.inr _, _⟩ => PUnit.unit
      left_inv := by
        intro x
        funext i
        rcases i with ⟨k | k, h⟩ <;> rfl
      right_inv := fun _ => rfl }
  exact Raw.reindex_equivalent e (fun _ => rfl)

variable [Nontrivial I] [Nonempty J]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J F → _ → Prop))

/-- Restricting the price to a finite placement gives a single normalized point
on the original sites, scaled by the price of the placed binary diagonal. -/
theorem rawLogPrice_group_placement (σ : I → J) (c : ℝ) :
    ∃ ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I F → _ → Prop),
      ∀ T : Raw.{0} I F, rawLogPrice φ c (T.group σ) =
        rawLogPrice φ c ((Raw.diagonal I F (Fin 2)).group σ) *
          Real.logb 2 (ψ.val (ofRaw T) : ℝ) := by
  let f : I ⊕ J → J := Sum.elim σ id
  have hf : Function.Surjective f := fun j => ⟨Sum.inr j, rfl⟩
  let χ := groupSpectralPoint f hf φ
  have eval (T : Raw.{0} I F) :
      χ.val (withTrivialHom J (ofRaw T)) = φ.val (ofRaw (T.group σ)) :=
    congrArg φ.val (ofRaw_eq_iff.mpr (Raw.group_withTrivial_equivalent σ T))
  have hd : c * subsetDiagonalExponent χ =
      rawLogPrice φ c ((Raw.diagonal I F (Fin 2)).group σ) :=
    congrArg (fun z : NNReal => c * Real.logb 2 (z : ℝ)) (eval (Raw.diagonal I F (Fin 2)))
  have hp : 0 ≤ subsetDiagonalExponent χ := by
    simpa only [rawLogPrice, one_mul, subsetDiagonalExponent] using
      rawLogPrice_nonneg χ (c := 1) (by norm_num) (Raw.supportDiagonal I J F (Fin 2))
  rcases hp.eq_or_lt with hz | hpos
  · obtain ⟨ψ, hψ⟩ := spectrum_nonempty I F
    refine ⟨⟨ψ, hψ⟩, fun T => ?_⟩
    rw [← hd, ← hz, mul_zero, zero_mul, rawLogPrice, ← eval]
    rw [subset_log_price_eq_zero_of_diagonal χ hz.symm, mul_zero]
  · refine ⟨normalizedSubsetPoint χ hpos, fun T => ?_⟩
    rw [← hd, rawLogPrice, ← eval]
    exact normalizedSubsetPoint_price χ hpos (ofRaw T) c

/-- The normalization formula for an embedded finite set of sites. -/
theorem rawLogPrice_group_embedding (e : I ↪ J) (c : ℝ) :
    ∃ ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I F → _ → Prop),
      ∀ T : Raw.{0} I F, rawLogPrice φ c (T.group e) =
        rawLogPrice φ c ((Raw.diagonal I F (Fin 2)).group e) *
          Real.logb 2 (ψ.val (ofRaw T) : ℝ) :=
  rawLogPrice_group_placement φ e c

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FinitePriceSpace
section
/-! # A finite spectral price as a metric spectral space

The distance of two sites is the price of their binary wire. After quotienting
by distance zero, the metric space still realizes every original tensor price,
including placements with repeated sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section

open scoped NNReal
variable {J : Type} [Fintype J] [Nonempty J] {K : Type*} [Field K]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
  (c : ℝ) (hc : 0 ≤ c)

/-- Binary wire distance gives a pseudometric on the original sites. -/
@[instance_reducible] def wirePseudoMetric : PseudoMetricSpace J where
  dist := rawWireDistance φ c
  dist_self := rawWireDistance_self φ c hc
  dist_comm := rawWireDistance_symm φ c
  dist_triangle := rawWireDistance_triangle φ c hc

/-- On the finite set of sites the price of each placement is the price of
the tensor obtained by grouping its indices. -/
def finitePlacementPrices : letI := wirePseudoMetric φ c hc; SpectralPlacementPrices K J := by
  letI := wirePseudoMetric φ c hc
  refine {
    price := fun T x => rawLogPrice φ c (T.group x)
    zero_tensor := fun T h x => rawLogPrice_zero φ c _ (by
      exact funext fun y => congrFun h _)
    collapsed := fun T s => rawLogPrice_const φ c hc T s
    group := fun T σ x => ?_
    wire := fun x => ?_
    transport := fun T x y => ?_
    dist_le_diagonal := fun x i j => rawWireDistance_le_group_diagonal φ hc x i j
    normalized := fun e => ?_
  }
  · unfold rawLogPrice
    rw [ofRaw_eq_iff.mpr (Raw.group_group_equivalent T σ x)]
  · show rawLogPrice φ c ((Raw.diagonal (Fin 2) K (Fin 2)).group x) =
      rawLogPrice φ c ((Raw.diagonal (Fin 2) K (Fin 2)).group ![x 0, x 1])
    have h : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
    rw [h]
  · rw [Real.dist_eq]
    exact rawLogPrice_transport φ c hc T x y
  · obtain ⟨ψ, hψ⟩ := rawLogPrice_group_embedding φ e c
    exact ⟨ψ, fun T _ => hψ T⟩

include hc in
/-- Every finite spectral price over the field has a metric realization over
that same field, preserving all placed tensor prices and the binary wire distances. -/
theorem exists_metric_price_realization :
    ∃ (X : Type) (_ : MetricSpace X) (P : SpectralPlacementPrices K X) (ι : J → X),
      Function.Surjective ι ∧
      (∀ s t, dist (ι s) (ι t) = rawWireDistance φ c s t) ∧
      ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → J),
        P.price T (ι ∘ p) = rawLogPrice φ c (T.group p) := by
  let := wirePseudoMetric φ c hc
  let P := finitePlacementPrices φ c hc
  refine ⟨SeparationQuotient J, inferInstance, P.separationQuotient,
    SeparationQuotient.mk, SeparationQuotient.surjective_mk, SeparationQuotient.dist_mk, ?_⟩
  intro I _ T p
  exact P.separationQuotient_price T p

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0116x2
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.MarkedPower
section
/-! # A finite marked basis for tensor powers

Writing the powered marked leg as a single finite type supplies precisely
the basis labels used by the exterior operators.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

variable {I J Q : Type} {A : I → Type} [Fintype I] [Fintype J] [Fintype Q]
variable [∀ i, Fintype (A i)] {K : Type*} [Field K]

/-- Coefficients of a tensor power in background and marked coordinates. -/
def powerCoeff (n : ℕ) (T : (∀ i, A i) → Q → K) (x : ∀ i, Fin n → A i) (q : Fin n → Q) : K :=
  ∏ k, T (fun i => x i k) (q k)

/-- Enumerate the powered marked basis. -/
def powerMarkEquiv (Q : Type) [Fintype Q] (n : ℕ) : Fin ((Fintype.card Q)^n) ≃ (Fin n → Q) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Coefficients of the marked power with its marked basis enumerated. -/
def finPowerCoeff (n : ℕ) (T : (∀ i, A i) → Q → K) (x : ∀ i, Fin n → A i)
    (q : Fin ((Fintype.card Q)^n)) : K :=
  powerCoeff n T x (powerMarkEquiv Q n q)

variable (n : ℕ) (T : (∀ i, A i) → Q → K)

/-- The marked power with any equivalent marking basis has the tensor power's class. -/
theorem marked_power_equivalent {D : Type} [Fintype D] (e : D ≃ (Fin n → Q)) :
    (marked (fun i => Fin n → A i) D (fun x q => powerCoeff n T x (e q))).Equivalent
      ((marked A Q T).powerTensor n) := by
  let f (i : I ⊕ Unit) :
      (marked (fun i => Fin n → A i) D (fun x q => powerCoeff n T x (e q))).Leg i ≃
        ((marked A Q T).powerTensor n).Leg i := by
    rcases i with i | ⟨⟩
    · exact Equiv.refl _
    · exact e
  apply Raw.reindex_equivalent f
  intro x
  rfl

variable [Nonempty J] (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)

private theorem price_power_basis {D : Type} [Fintype D] (e : D ≃ (Fin n → Q)) (σ : I ⊕ Unit → J) :
    rawLogPrice φ c ((marked (fun i => Fin n → A i) D (fun x q => powerCoeff n T x (e q))).group σ) =
      n * rawLogPrice φ c ((marked A Q T).group σ) := by
  have h := congrArg (groupClass (K := K) σ) (ofRaw_eq_iff.mpr (marked_power_equivalent n T e))
  change ofRaw _ = ofRaw _ at h
  rw [← rawLogPrice_group_powerTensor φ c (marked A Q T) σ n]
  exact congrArg (fun S => c * Real.logb 2 (φ.val S : ℝ)) h

/-- The price of the powered coefficient array at any placement. -/
theorem rawLogPrice_marked_power (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (n : ℕ) (T : (∀ i, A i) → Q → K) (σ : I ⊕ Unit → J) :
    rawLogPrice φ c ((marked (fun i => Fin n → A i) (Fin n → Q) (powerCoeff n T)).group σ) =
      n * rawLogPrice φ c ((marked A Q T).group σ) :=
  price_power_basis n T φ c (Equiv.refl _) σ

/-- Enumerating the powered marked basis preserves the price at every placement. -/
theorem rawLogPrice_marked_finPower (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (n : ℕ) (T : (∀ i, A i) → Q → K) (σ : I ⊕ Unit → J) :
    rawLogPrice φ c ((marked (fun i => Fin n → A i) (Fin ((Fintype.card Q)^n))
      (finPowerCoeff n T)).group σ) = n * rawLogPrice φ c ((marked A Q T).group σ) :=
  price_power_basis n T φ c (powerMarkEquiv Q n) σ

/-- The enumerated marked power of a nonzero tensor is nonzero. -/
theorem marked_finPower_ne_zero (hT : (marked A Q T).coeff ≠ 0) :
    (marked (fun i => Fin n → A i) (Fin ((Fintype.card Q)^n)) (finPowerCoeff n T)).coeff ≠ 0 := by
  have h := ofRaw_eq_iff.mpr (marked_power_equivalent n T (powerMarkEquiv Q n))
  intro hz
  have he := (ofRaw_eq_zero_iff _).mpr hz
  exact (Raw.powerTensor_ne_zero _ hT n) ((ofRaw_eq_zero_iff _).mp (h.symm.trans he))

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.MarkedRelocation
section
/-! # Separating a distinguished factor of a placed tensor

Splitting off an arbitrary index preserves the restriction class after grouping
at the occupied sites. This allows the exterior factorizations to apply to an
update of any single index in a placement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

variable {I J : Type} {K : Type*} [Fintype I] [Fintype J]

/-- Coefficients of the tensor with factor `i` separated from its complement. -/
def markCoeff (T : Raw.{0} I K) (i : I)
    (x : ∀ j : {j // j ≠ i}, T.Leg j.1) (q : T.Leg i) : K :=
  T.coeff (fun j => if h : j = i then h.symm ▸ q else x ⟨j,h⟩)

/-- Placing the separated factor back at its original index restores the tensor. -/
theorem marked_group_equivalent [DecidableEq I] [CommSemiring K] (T : Raw.{0} I K) (i : I) :
    ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)).group
      (placeMark Subtype.val i)).Equivalent T := by
  classical
  let U := marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)
  let p := placeMark (Subtype.val : {j // j ≠ i} → I) i
  let e (j : I) : (U.group p).Leg j ≃ T.Leg j := {
    toFun := fun z => if h : j = i then h.symm ▸ z ⟨.inr (), h.symm⟩
      else z ⟨.inl ⟨j,h⟩, rfl⟩
    invFun := fun x t => match t with
      | ⟨.inl ⟨k,_⟩,h⟩ => cast (congrArg T.Leg (show j = k from h.symm)) x
      | ⟨.inr (),h⟩ => cast (congrArg T.Leg (show j = i from h.symm)) x
    left_inv := by
      intro z
      funext t
      rcases t with ⟨⟨k,hk⟩ | ⟨⟩,h⟩
      · change k = j at h
        subst j
        simp [hk]
        rfl
      · change i = j at h
        subst j
        simp
        rfl
    right_inv := by
      intro x
      by_cases h : j = i
      · subst j
        simp
        rfl
      · simp [h]
        rfl }
  apply Raw.reindex_equivalent (X := U.group p) (Y := T) e
  intro x
  apply congrArg T.coeff
  funext j
  by_cases h : j = i
  · subst j
    simp [e]
    rfl
  · simp [e,h]
    rfl

/-- The two groupings have the same class at any update of the marked index. -/
theorem ofRaw_update_eq_mark [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I)
    (σ : I → J) (p : J) :
    ofRaw (T.group (Function.update σ i p)) =
      ofRaw ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)).group
        (placeMark (σ ∘ Subtype.val) p)) := by
  classical
  let U := marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)
  let q := placeMark (Subtype.val : {j // j ≠ i} → I) i
  have hp : (Function.update σ i p) ∘ q = placeMark (σ ∘ Subtype.val) p := by
    funext j
    rcases j with ⟨j,h⟩ | ⟨⟩
    · exact Function.update_of_ne h _ _
    · exact Function.update_self ..
  let f := groupClass (K := K) (Function.update σ i p)
  have h : f (ofRaw (U.group q)) = f (ofRaw T) := congrArg f
    (ofRaw_eq_iff.mpr (marked_group_equivalent T i))
  calc
    _ = f (ofRaw (U.group q)) := h.symm
    _ = ofRaw (U.group ((Function.update σ i p) ∘ q)) :=
      ofRaw_eq_iff.mpr (Raw.group_group_equivalent U q (Function.update σ i p))
    _ = _ := congrArg (fun s => ofRaw (U.group s)) hp

/-- Log price at an updated placement, expressed using a separate marked leg. -/
theorem rawLogPrice_update_eq_mark [DecidableEq I] [Nonempty J] [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)
    (T : Raw.{0} I K) (i : I) (σ : I → J) (p : J) :
    rawLogPrice φ c (T.group (Function.update σ i p)) =
      rawLogPrice φ c ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i)
        (markCoeff T i)).group (placeMark (σ ∘ Subtype.val) p)) := by
  simp only [rawLogPrice, ofRaw_update_eq_mark T i σ p]

/-- Changing the basis of the marked leg alone preserves mutual restriction. -/
theorem marked_reindex {A : I → Type} [∀ j, Fintype (A j)] {Q D : Type}
    [Fintype Q] [Fintype D] [CommSemiring K] (T : (∀ j, A j) → Q → K) (e : Q ≃ D) :
    (marked A Q T).Equivalent (marked A D (fun x d => T x (e.symm d))) := by
  let f (k : I ⊕ Unit) : (marked A Q T).Leg k ≃ (marked A D (fun x d => T x (e.symm d))).Leg k := by
    rcases k with k | ⟨⟩
    · exact Equiv.refl _
    · exact e
  apply Raw.reindex_equivalent f
  intro x
  exact congrArg (T (fun j => x (.inl j))) (e.symm_apply_apply _).symm

/-- For any placement, enumerate the selected factor with a finite ordinal. -/
theorem ofRaw_group_eq_markFin [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I)
    {n : ℕ} (e : T.Leg i ≃ Fin n) (σ : I → J) :
    ofRaw (T.group σ) =
      ofRaw ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (Fin n)
        (fun x q => markCoeff T i x (e.symm q))).group (placeMark (σ ∘ Subtype.val) (σ i))) := by
  have h := ofRaw_update_eq_mark T i σ (σ i)
  rw [Function.update_eq_self] at h
  exact h.trans (congrArg (groupClass (K := K) (placeMark (σ ∘ Subtype.val) (σ i)))
    (ofRaw_eq_iff.mpr (marked_reindex (markCoeff T i) e)))

/-- Separating the marked leg preserves nonvanishing. -/
theorem marked_ne_zero [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I) (hT : T.coeff ≠ 0) :
    (marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)).coeff ≠ 0 := by
  let : Nonempty I := ⟨i⟩
  let U := marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)
  let q := placeMark (Subtype.val : {j // j ≠ i} → I) i
  apply (U.group_ne_zero_iff q).mp
  intro hz
  exact hT ((ofRaw_eq_zero_iff T).mp ((ofRaw_eq_iff.mpr (marked_group_equivalent T i)).symm.trans
    ((ofRaw_eq_zero_iff _).mpr hz)))

/-- Enumerating a marked factor preserves nonvanishing. -/
theorem marked_fin_ne_zero [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I) {n : ℕ}
    (e : T.Leg i ≃ Fin n) (hT : T.coeff ≠ 0) :
    (marked (fun j : {j // j ≠ i} => T.Leg j.1) (Fin n)
      (fun x q => markCoeff T i x (e.symm q))).coeff ≠ 0 := by
  intro hz
  exact marked_ne_zero T i hT ((ofRaw_eq_zero_iff _).mp
    ((ofRaw_eq_iff.mpr (marked_reindex (markCoeff T i) e)).trans ((ofRaw_eq_zero_iff _).mpr hz)))

/-- One enumerated marked power gives the powered prices for all placements of
the selected leg, while the background placement stays fixed. -/
theorem exists_finPower_update [DecidableEq I] [Nonempty J] [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)
    (T : Raw.{0} I K) (hT : T.coeff ≠ 0) (i : I) (x : I → J) (n : ℕ) :
    ∃ S : (∀ j : {j // j ≠ i}, Fin n → T.Leg j.1) → Fin ((Fintype.card (T.Leg i))^n) → K,
      (marked _ _ S).coeff ≠ 0 ∧ ∀ p : J,
        rawLogPrice φ c ((marked _ _ S).group (placeMark (x ∘ Subtype.val) p)) =
          n * rawLogPrice φ c (T.group (Function.update x i p)) := by
  refine ⟨finPowerCoeff n (markCoeff T i), marked_finPower_ne_zero n _ (marked_ne_zero T i hT), ?_⟩
  intro p
  rw [rawLogPrice_marked_finPower, rawLogPrice_update_eq_mark φ c T i x p]

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.MovingTensor
section
/-! # Fixed movable indices in an exterior splitting tree

Each mark occupies one tensor index. Every other index has a fixed placement.
Splitting one marked index creates a new copy of that mark and two fixed
exterior indices. The other marks keep their original coordinate dimensions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

/-- A tensor with `r` movable indices of prescribed dimensions and any number of
fixed auxiliary indices. The total index type may change at each exterior split. -/
structure MovingTensor (J : Type) (K : Type*) {r : ℕ} (q : Fin r → ℕ) where
  I : Type
  finiteI : Fintype I
  T : Raw.{0} I K
  mark : Fin r → I
  slot : I → Fin r ⊕ J
  slot_mark : ∀ i, slot (mark i) = .inl i
  eq_mark : ∀ k i, slot k = .inl i → k = mark i
  markEquiv : ∀ i, T.Leg (mark i) ≃ Fin (q i)

attribute [instance] MovingTensor.finiteI

namespace MovingTensor

variable {r : ℕ} {q : Fin r → ℕ} {J : Type} {K : Type*}

/-- Begin with the given movable raw tensor and no auxiliary indices. -/
def ofRaw (T : Raw.{0} (Fin r) K) (e : ∀ i, T.Leg i ≃ Fin (q i)) : MovingTensor J K q where
  I := Fin r
  finiteI := inferInstance
  T := T
  mark := id
  slot := Sum.inl
  slot_mark _ := rfl
  eq_mark _ _ h := Sum.inl.inj h
  markEquiv := e

/-- The root for an `n`th tensor power. Its moving dimensions are the powers
of the original dimensions. -/
def ofPower [Field K] (T : Raw.{0} (Fin r) K) (n : ℕ) :
    MovingTensor J K (fun i ↦ Fintype.card (T.Leg i) ^ n) :=
  ofRaw (T.powerTensor n) fun i ↦ Fintype.equivFinOfCardEq (by
    change Fintype.card (Fin n → T.Leg i) = _
    simp)

variable (s : MovingTensor J K q)

theorem mark_injective : Function.Injective s.mark := by
  intro i j hij
  exact Sum.inl.inj ((s.slot_mark i).symm.trans ((congrArg s.slot hij).trans (s.slot_mark j)))

/-- Fill the movable slots of a state with their new sites. -/
def placement (p : Fin r → J) (k : s.I) : J := (s.slot k).elim p id

@[simp] theorem placement_mark (p : Fin r → J) (i : Fin r) : s.placement p (s.mark i) = p i := by
  simp [placement, s.slot_mark]

/-- Tensor evaluated at a movable placement, including all fixed auxiliary sites. -/
def grouped (p : Fin r → J) : Raw.{0} J K := s.T.group (s.placement p)

@[simp] theorem ofRaw_grouped (T : Raw.{0} (Fin r) K) (e : ∀ i, T.Leg i ≃ Fin (q i))
    (p : Fin r → J) : (ofRaw T e).grouped p = T.group p := rfl

@[simp] theorem ofPower_grouped [Field K] (T : Raw.{0} (Fin r) K) (n : ℕ)
    (p : Fin r → J) : (ofPower T n).grouped p = (T.powerTensor n).group p := rfl

/-- Placement of all indices except the particular mark being split. -/
def background (i : Fin r) (p : Fin r → J) : {k // k ≠ s.mark i} → J :=
  s.placement p ∘ Subtype.val

@[simp] theorem background_update_same (i : Fin r) (p : Fin r → J) (a : J) :
    s.background i (Function.update p i a) = s.background i p := by
  funext k
  change (s.slot k.val).elim _ _ = (s.slot k.val).elim _ _
  cases hs : s.slot k.val with
  | inl j =>
    have hji : j ≠ i := fun heq ↦ k.property (s.eq_mark k.val i (heq ▸ hs))
    exact Function.update_of_ne hji _ _
  | inr _ => rfl

/-- Basis family at the complementary indices of a marked split. -/
abbrev backgroundLeg (i : Fin r) (k : {k // k ≠ s.mark i}) := s.T.Leg k.val

/-- Original coefficients with the chosen mark separated and labeled by its
fixed set of indices `Fin (q i)`. -/
def markedCoeff (i : Fin r) (x : ∀ k, s.backgroundLeg i k) (t : Fin (q i)) : K :=
  markCoeff s.T (s.mark i) x ((s.markEquiv i).symm t)

/-- Splitting off the marked index preserves the grouped restriction class. -/
theorem ofRaw_grouped_eq_marked [Fintype J] [Field K] (i : Fin r) (p : Fin r → J) :
    SiteTensor.ofRaw (s.grouped p) =
      SiteTensor.ofRaw ((marked (s.backgroundLeg i) (Fin (q i)) (s.markedCoeff i)).group
        (placeMark (s.background i p) (p i))) := by
  rw [← s.placement_mark p i]
  exact ofRaw_group_eq_markFin s.T (s.mark i) (s.markEquiv i) (s.placement p)

/-- Nonzero states stay nonzero when the distinguished index is pulled out. -/
theorem marked_ne_zero [Field K] (i : Fin r) (hs : s.T.coeff ≠ 0) :
    (marked (s.backgroundLeg i) (Fin (q i)) (s.markedCoeff i)).coeff ≠ 0 :=
  marked_fin_ne_zero s.T (s.mark i) (s.markEquiv i) hs

def childMark (i j : Fin r) : {k // k ≠ s.mark i} ⊕ Fin 3 :=
  if h : j = i then .inr 0 else .inl ⟨s.mark j, fun hk ↦ h (s.mark_injective hk)⟩

def childSlot (i : Fin r) (a b : J) : {k // k ≠ s.mark i} ⊕ Fin 3 → Fin r ⊕ J :=
  Sum.elim (s.slot ∘ Subtype.val) ![Sum.inl i, Sum.inr a, Sum.inr b]

/-- Make a new state from either exterior factorization. The first new index is
the replacement mark and the column and row remain at fixed sites `a` and `b`. -/
def child (i : Fin r) (H : Type) [Fintype H] (a b : J)
    (S : (∀ k, s.backgroundLeg i k) → Fin (q i) → H → H → K) : MovingTensor J K q where
  I := {k // k ≠ s.mark i} ⊕ Fin 3
  finiteI := inferInstance
  T := split (s.backgroundLeg i) (Fin (q i)) H S
  mark := s.childMark i
  slot := s.childSlot i a b
  slot_mark j := by
    by_cases h : j = i
    · subst j
      simp [childMark, childSlot]
    · simp [childMark, childSlot, h, s.slot_mark]
  eq_mark k j hk := by
    rcases k with k | k
    · change s.slot k.val = .inl j at hk
      have heq := s.eq_mark k.val j hk
      have hji : j ≠ i := fun h ↦ k.property (heq.trans (congrArg s.mark h))
      simp only [childMark, dite_eq_right hji, Sum.inl.injEq]
      exact Subtype.ext heq
    · fin_cases k <;> simp [childSlot] at hk
      subst j
      simp [childMark]
  markEquiv j := by
    by_cases h : j = i
    · subst j
      simp only [childMark]
      exact Equiv.refl _
    · simp only [childMark, dite_eq_right h]
      exact s.markEquiv j

/-- Evaluation of a child is precisely evaluation of the exterior split at its
moving mark and its two fixed exterior sites, for every placement of every mark. -/
theorem grouped_child (i : Fin r) (H : Type) [Fintype H] (a b : J)
    (S : (∀ k, s.backgroundLeg i k) → Fin (q i) → H → H → K) (p : Fin r → J) :
    (s.child i H a b S).grouped p =
      (split (s.backgroundLeg i) (Fin (q i)) H S).group (placeSplit (s.background i p) (p i) a b) := by
  apply congrArg ((split (s.backgroundLeg i) (Fin (q i)) H S).group)
  funext k
  rcases k with _ | k
  · rfl
  · fin_cases k <;> rfl

end MovingTensor
end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.Select
section
/-! # Following a nonzero child of an exterior split

At a chosen placement, ordinary addition selects a nonzero child within one
scale factor of the parent tensored with the exterior-level wire.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace SiteTensor.Relocation

open Exterior

variable {I J : Type} {K : Type*} {A : I → Type} [Fintype I] [Fintype J]
  [Nonempty J] [∀ i, Fintype (A i)] [Field K] {Q b : ℕ}

/-- A winning child is nonzero before grouping, so it may be used at any
subsequent placement in the splitting recursion. -/
theorem select_split (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    {scale : ℝ} (hscale : 0 ≤ scale) (T : (∀ i, A i) → Fin Q → K)
    (hT : (marked A (Fin Q) T).coeff ≠ 0) [Nonempty (Level Q (b + 1))]
    (σ : I → J) (c a d : J) :
    let parent := (marked A (Fin Q) T).group (placeMark σ c)
    let W := wire K (Level Q (b + 1)) a d
    let upper := split A (Fin Q) (Level Q (b + 1)) (plusCoeff T (create K) (contract K))
    let lower := split A (Fin Q) (Level Q (b + 1)) (minusCoeff T (contract K) (create K))
    (upper.coeff ≠ 0 ∧ rawLogPrice φ scale parent + rawLogPrice φ scale W ≤
      rawLogPrice φ scale (upper.group (placeSplit σ c a d)) + scale) ∨
    (lower.coeff ≠ 0 ∧ rawLogPrice φ scale parent + rawLogPrice φ scale W ≤
      rawLogPrice φ scale (lower.group (placeSplit σ c a d)) + scale) := by
  let H := Level Q (b + 1)
  let f := placeSplit σ c a d
  let V (v : (∀ i, A i) → Fin Q → H → H → K) := (split A (Fin Q) H v).group f
  let P := V (fun x i α β => T x i * if α = β then 1 else 0)
  let U := (marked A (Fin Q) T).group (placeMark σ c)
  let W := wire K H a d
  have hw : W.coeff ≠ 0 := by
    apply (Raw.group_ne_zero_iff ..).mpr
    intro h
    have hz := congrFun h (fun _ => Classical.arbitrary H)
    change (Raw.diagonal (Fin 2) K H).coeff (fun _ => Classical.arbitrary H) = 0 at hz
    simp [Raw.diagonal_coeff_at (0 : Fin 2)] at hz
  have hu : U.coeff ≠ 0 := (Raw.group_ne_zero_iff ..).mpr hT
  have hp : ofRaw P = ofRaw U * ofRaw W := grouped_split_eq_mul T H σ c a d
  have hpn : P.coeff ≠ 0 := by
    apply (ofRaw_eq_zero_iff P).not.mp
    rw [hp]
    exact mul_ne_zero ((ofRaw_eq_zero_iff U).not.mpr hu) ((ofRaw_eq_zero_iff W).not.mpr hw)
  have hpprice : rawLogPrice φ scale P = rawLogPrice φ scale U + rawLogPrice φ scale W := by
    rw [← rawLogPrice_mul φ scale U W hu hw]
    simp only [rawLogPrice, ofRaw_mul, hp]
  let s : (∀ j, P.Leg j) → K := (V (plusCoeff T (create K) (contract K))).coeff
  let t : (∀ j, P.Leg j) → K := (V (minusCoeff T (contract K) (create K))).coeff
  have he : P.coeff = s + t := funext fun _ => (plus_add_minus_eq T _ _ _ _).symm
  have hval : rawLogPrice φ scale ⟨P.Leg, P.finiteLeg, s + t⟩ = rawLogPrice φ scale P := by
    rw [← he]
  rcases rawLogPrice_add_select φ scale hscale s t (he ▸ hpn) with ⟨hs, hb⟩ | ⟨ht, hb⟩
  · rw [hval, hpprice] at hb
    exact Or.inl ⟨(Raw.group_ne_zero_iff ..).mp hs, hb⟩
  · rw [hval, hpprice] at hb
    exact Or.inr ⟨(Raw.group_ne_zero_iff ..).mp ht, hb⟩

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.OneIndexRelocation
section
/-! # Relocating one tensor index along a spectral interval

Powers of a marked tensor factor through the neighboring exterior levels. The
transport estimates bound the difference of endpoint prices and thereby select
the exterior degree for which the two branches have equal limiting cost.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Topology Classical
open Real Filter

namespace SiteTensor

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty J] [DecidableEq I] {K : Type*} [Field K]

/-- The one-index relocation inequality over any field, including degenerate
intervals, coincident sites and one-dimensional marked legs. -/
theorem rawLogPrice_relocate
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c)
    (T : Raw.{0} I K) (x : I → J) (i : I) (a z b : J) (u : ℝ) (hu : u ∈ Set.Icc 0 1)
    (hza : rawWireDistance φ c z a = u * rawWireDistance φ c a b)
    (hzb : rawWireDistance φ c z b = (1 - u) * rawWireDistance φ c a b) :
    rawLogPrice φ c (T.group (Function.update x i z)) ≤
      (1 - u) * rawLogPrice φ c (T.group (Function.update x i a)) +
      u * rawLogPrice φ c (T.group (Function.update x i b)) := by
  let w (p : J) := rawLogPrice φ c (T.group (Function.update x i p))
  let d := rawWireDistance φ c a b
  let q := Fintype.card (T.Leg i)
  change w z ≤ (1 - u) * w a + u * w b
  by_cases hT : T.coeff = 0
  · have hw (p : J) : w p = 0 := rawLogPrice_zero φ c _ (funext fun _ => congrFun hT _)
    simp [hw]
  have hm (p r : J) : w p ≤ w r + rawWireDistance φ c p r * logb 2 q := by
    have h := rawLogPrice_move_le φ c hc T hT (Function.update x i r) (Function.update x i p) i
      (fun j hj => by simp [Function.update_of_ne hj])
    simpa only [Function.update_self, rawWireDistance_symm φ c r p] using h
  have ha := hm z a
  have hb := hm z b
  rw [hza] at ha
  rw [hzb] at hb
  change w z ≤ w a + (u * d) * logb 2 q at ha
  change w z ≤ w b + ((1 - u) * d) * logb 2 q at hb
  have hdeg (hdl : d * logb 2 q = 0) : w z ≤ (1 - u) * w a + u * w b := by
    rw [mul_assoc, hdl, mul_zero, add_zero] at ha hb
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu.2),
      mul_le_mul_of_nonneg_left hb hu.1]
  by_cases hd : 0 < d
  · by_cases hq : 2 ≤ q
    · apply relocation_le_of_two_bounds (d := d) (q := q) (c := c) hd hq
      · have hab := hm a b
        have hba := hm b a
        rw [rawWireDistance_symm φ c b a] at hba
        exact abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
      · intro s hs
        obtain ⟨l, hl, hp, hm⟩ := relocation_level_limits hq hs
        refine ⟨_, _, hp, hm, ?_⟩
        filter_upwards [hl] with n hn
        obtain ⟨S, hS, hw⟩ := Relocation.exists_finPower_update φ c T hT i x n
        have h := Relocation.marked_finite_price_bound φ hn S hS (x ∘ Subtype.val) a z b u d c
          hc rfl hza hzb
        dsimp only [w]
        rw [← hw z, ← hw b, ← hw a]
        exact h
    · have he : q = 0 ∨ q = 1 := by omega
      rcases he with hz | ho <;> apply hdeg <;> simp [*]
  · exact hdeg (by have hz : d = 0 := le_antisymm (le_of_not_gt hd) (rawLogPrice_nonneg φ hc _); rw [hz, zero_mul])

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.NodeChild
section
/-! # Reindexing an exterior child as a new two-mark node -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation
namespace WireNode

variable {K : Type*} [Field K] {J : Type} [Fintype J] [Nonempty J] {Q : ℕ}

/-- Treat the exterior row and column of a split array as new background
coordinates, fixing their sites. The fresh mark replaces the old one. -/
def child {H : Type} [Fintype H] (N : WireNode K J Q)
    (S : (∀ i, N.A i) → Fin Q → H → H → K)
    (hS : (split N.A (Fin Q) H S).coeff ≠ 0) (a b : J) (loss : ℝ) :
    WireNode K J Q := by
  let W := split N.A (Fin Q) H S
  let m : N.I ⊕ Fin 3 := .inr 0
  let σ := placeSplit N.site a a b
  let A' := fun i : {i : N.I ⊕ Fin 3 // i ≠ m} => W.Leg i.1
  let S' := markCoeff W m
  refine { I := {i : N.I ⊕ Fin 3 // i ≠ m}, A := A', other := ⟨.inl N.other, by simp [m]⟩,
           site := σ ∘ Subtype.val, T := S', nonzero := ?_, offset := N.offset + loss }
  exact marked_ne_zero W m hS

theorem cost_child {H : Type} [Fintype H]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)
    (N : WireNode K J Q) (S : (∀ i, N.A i) → Fin Q → H → H → K)
    (hS : (split N.A (Fin Q) H S).coeff ≠ 0) (a b : J) (loss : ℝ) (p v : J) :
    cost φ c (N.child S hS a b loss) p v =
      rawLogPrice φ c ((split N.A (Fin Q) H S).group
        (placeSplit (Function.update N.site N.other v) p a b)) - (N.offset + loss) := by
  classical
  let W := split N.A (Fin Q) H S
  let m : N.I ⊕ Fin 3 := .inr 0
  let σ := placeSplit (Function.update N.site N.other v) p a b
  have hp : Function.update σ m p = σ := by
    apply Function.update_eq_self_iff.mpr
    rfl
  have h := rawLogPrice_update_eq_mark φ c W m σ p
  rw [hp] at h
  unfold cost
  apply congrArg (· - (N.offset + loss))
  refine Eq.trans ?_ h.symm
  apply congrArg (fun s => rawLogPrice φ c ((marked _ _ (markCoeff W m)).group (placeMark s p)))
  let o : {i : N.I ⊕ Fin 3 // i ≠ m} := ⟨.inl N.other, by simp [m]⟩
  let : DecidableEq {i : N.I ⊕ Fin 3 // i ≠ m} := fun _ _ => Classical.propDecidable _
  change Function.update (placeSplit N.site a a b ∘ Subtype.val) o v = σ ∘ Subtype.val
  funext i
  rcases i with ⟨i | k, hi⟩
  · by_cases he : i = N.other
    · subst i
      change Function.update (placeSplit N.site a a b ∘ Subtype.val) o v o = Function.update N.site N.other v N.other
      simp
    · have hne : (⟨Sum.inl i, hi⟩ : {i : N.I ⊕ Fin 3 // i ≠ m}) ≠ o :=
        fun h => he (Sum.inl.inj (congrArg Subtype.val h))
      rw [Function.update_of_ne hne]
      exact (Function.update_of_ne he _ _).symm
  · have hne : (⟨Sum.inr k, hi⟩ : {i : N.I ⊕ Fin 3 // i ≠ m}) ≠ o := by
      intro h
      have hv := congrArg Subtype.val h
      cases hv
    rw [Function.update_of_ne hne]
    fin_cases k
    · exact (hi rfl).elim
    all_goals rfl

end WireNode
end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.NodeSplit
section
/-! # A splitting step for actual spectral prices

A single selected exterior summand works for both placements of the second
mark. At each crossed endpoint its extra cost is bounded by the chosen
threshold. The middle wire's cost is included in the new node offset.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation.WireNode

open Exterior

variable {K : Type*} [Field K] {J : Type} [Fintype J] [Nonempty J]

private theorem sub_wire_offset {x y h o : ℝ} (hx : x ≤ y + h) :
    x - (o + h) ≤ y - o := by linarith

/-- The finite branching estimate with a dimension-independent loss, for
every actual spectral point and all placements of the two marked indices. -/
theorem hasSplit (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (hn : 1 ≤ n) (A B : Fin 2 → J) (z w : J) :
    EndpointTable.HasSplit (fun (N : WireNode K J (2^n)) i j => cost φ c N (A i) (B j))
      (fun N => cost φ c N z w) (n * rawWireDistance φ c (A 0) (A 1)) c := by
  intro N s hs
  let t := rawWireDistance φ c (A 0) (A 1)
  have ht : 0 ≤ t := rawLogPrice_nonneg φ hc _
  obtain ⟨b, hb, hplus, hminus⟩ := relocation_level_bounds_for_threshold hn ht hs
  let Q := 2^n
  let σ (v : J) := Function.update N.site N.other v
  let H := Level Q (b + 1)
  have ex (k : ℕ) (hk : k ≤ Q) : Nonempty (Level Q k) := by
    apply Fintype.card_pos_iff.mp
    rw [card_level]
    exact Nat.choose_pos hk
  let : Nonempty (Level Q b) := ex b (by dsimp [Q]; omega)
  let : Nonempty (Level Q (b + 1)) := ex (b+1) (by dsimp [Q]; omega)
  let : Nonempty (Level Q (b + 2)) := ex (b+2) hb
  let loss := t * Real.logb 2 (Fintype.card H)
  have wire_eq : rawLogPrice φ c (wire K H (A 0) (A 1)) = loss :=
    rawLogPrice_group_diagonal φ ![A 0,A 1] c
  let U := plusCoeff N.T (create K) (contract K) (H := H)
  let V := minusCoeff N.T (contract K) (create K) (H := H)
  have up (j : Fin 2) := plus_endpoint_prices φ hc N.T (create (b := b+1) K) (contract K)
    (σ (B j)) (A 0) (A 1)
  have down (j : Fin 2) := minus_endpoint_prices φ hc N.T (contract (b := b) K) (create K)
    (σ (B j)) (A 0) (A 1)
  have hp : t * Real.logb 2 (Fintype.card (Level Q (b+2))) - loss ≤ s := by
    simpa only [loss, H, card_level, ← mul_sub] using hplus
  have hm : t * Real.logb 2 (Fintype.card (Level Q b)) - loss ≤ -s := by
    simpa only [loss, H, card_level, ← mul_sub] using hminus
  have selected := select_split (b := b) φ hc N.T N.nonzero (σ w) z (A 0) (A 1)
  rcases selected with ⟨hne, hcost⟩ | ⟨hne, hcost⟩
  · refine ⟨N.child U hne (A 0) (A 1) loss, ?_, ?_, Or.inl ?_⟩
    · simp only [cost_child]
      change rawLogPrice φ c ((marked N.A (Fin Q) N.T).group (placeMark (σ w) z)) - N.offset ≤ _
      rw [wire_eq] at hcost
      linarith only [hcost]
    · intro i j
      simp only [cost_child]
      fin_cases i
      · have h := (up j).1
        change _ ≤ _ + loss at h
        exact sub_wire_offset h
      · have h := (up j).2.1
        change _ ≤ _ + loss at h
        exact sub_wire_offset h
    · intro j
      simp only [cost_child]
      have h := (up j).2.2
      unfold cost
      linarith only [h, hp, hc]
  · refine ⟨N.child V hne (A 0) (A 1) loss, ?_, ?_, Or.inr ?_⟩
    · simp only [cost_child]
      change rawLogPrice φ c ((marked N.A (Fin Q) N.T).group (placeMark (σ w) z)) - N.offset ≤ _
      rw [wire_eq] at hcost
      linarith only [hcost]
    · intro i j
      simp only [cost_child]
      fin_cases i
      · have h := (down j).1
        change _ ≤ _ + loss at h
        exact sub_wire_offset h
      · have h := (down j).2.1
        change _ ≤ _ + loss at h
        exact sub_wire_offset h
    · intro j
      simp only [cost_child]
      have h := (down j).2.2
      unfold cost
      linarith only [h, hm, hc]

end SiteTensor.Relocation.WireNode

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0132x0
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickContractionApprox
section
/-! # Pole approximation for a single contraction

At $(1,X)$ the forward contraction and the negative reversed contraction
give the two Laurent expansions of the same differentiated propagator.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

/-- Both orientations of the finite-mode contraction approximate the pole
of order `i+j+1` and numerator `kernelNumerator i j`. -/
theorem poleApprox_contractionPolynomial (rev : Bool) (i j : ℕ) :
    PoleApprox rev (i+j+1) (kernelNumerator i j)
      (fun N ↦ if rev then -contractionPolynomial N (true,j) (false,i)
        else contractionPolynomial N (false,i) (true,j)) := by
  cases rev
  · simpa only [Bool.false_eq_true, ite_false, contractionPolynomial_forward, trimPole] using
      PoleApprox.trim false (i+j+1) (kernelNumerator i j) j
  · simpa only [ite_true, neg_contractionPolynomial_reverse, trimPole, Nat.cast_add, Nat.cast_one,
      sub_add_eq_sub_sub] using PoleApprox.trim true (i+j+1) (kernelNumerator i j) i

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickMatchingApprox
section
/-!
# Laurent approximations for individual Wick matchings

Reversing the block order changes the sign of every scalar contraction.
After accounting for those signs, the forward and reverse kernels have the
same pole order and numerator. The estimate holds at every fixed coefficient
once the mode cutoff is sufficiently large.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion.Matching

theorem weightPoleApprox (rev : Bool) (l r : List FieldLabel) (p : Matching l r)
    (hl : ∀ f ∈ l, f.1 = false) (hr : ∀ g ∈ r, g.1 = true) :
    PoleApprox rev (p.poleOrder Prod.snd) (p.weight (fun x y ↦ kernelNumerator x.2 y.2))
      (fun N ↦ p.weight (fun x y ↦ if rev then -contractionPolynomial N y x
        else contractionPolynomial N x y)) := by
  apply weight_product_estimate Prod.snd (PoleApprox rev) (PoleApprox.constant rev)
    (fun h g ↦ PoleApprox.mul h g)
  intro x hx y hy
  have hxy := poleApprox_contractionPolynomial rev x.2 y.2
  obtain ⟨side, i⟩ := x
  obtain ⟨other, j⟩ := y
  have hs : side = false := hl _ hx
  have ht : other = true := hr _ hy
  subst side other
  exact hxy

end Fermion.Matching

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickClearTerm
section
/-! # Cancellation of individual forward and reverse fermionic contractions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open LaurentPolynomial Filter

/-- After coefficientwise stabilization and clearing, exactly the full matchings
remain. Their integral numerators multiply the identity on the input state. -/
theorem Matching.eventually_clear_term {l r : List FieldLabel} (p : Matching l r)
    (hlen : l.length = r.length) (hne : l ≠ [])
    (hl : ∀ f ∈ l, f.1 = false) (hr : ∀ g ∈ r, g.1 = true) (α β : State) (s : ℤ) :
    let L := order (wordWeight Prod.snd l) (wordWeight Prod.snd r)
    let P := mixedNormal p.residual α β
    ∀ᶠ N in atTop, ((1-T 1)^L * (p.weight (contractionPolynomial N) * P)).coeff s -
      ((1-T 1)^L * (p.weight (fun x y => -contractionPolynomial N y x) * P)).coeff s =
      if p.residual = [] then p.weight (fun x y => kernelNumerator x.2 y.2) *
        (if α = β then 1 else 0) else 0 := by
  apply p.eventually_clear_of_coeff hlen hne
  · intro t
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      (Matching.weightPoleApprox false l r p hl hr).coeff t
  · intro t
    simpa only [↓reduceIte] using (Matching.weightPoleApprox true l r p hl hr).coeff t

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickIdentity
section
/-! # The integral shifted coefficient identity

At a fixed Laurent coefficient, all non-full matchings have their poles
cleared. The surviving full matchings contribute the signed Pascal determinant
times the identity in the input and output states.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Filter LaurentPolynomial

theorem laurentCrossingIdentity : LaurentCrossingIdentity := by
  intro i j a b hi hij _ s
  have hl {x : State} (c : Bool) : (fieldWord c x).length = x.card := by simp [fieldWord]
  have htag (x : State) (c : Bool) : ∀ f ∈ fieldWord c x, f.1 = c := by
    intro f hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
    rfl
  have hne : fieldWord false i ≠ [] := by
    intro h
    have h' := hl (x := i) false
    rw [h, List.length_nil] at h'
    exact hi.card_pos.ne h'
  have het := eventually_cleared_wick_sum i j a b hij s (order (weight i) (weight j)) fun p ↦ by
    have h := p.eventually_clear_term (by simpa only [hl] using hij) hne (htag i false)
      (htag j true) a b s
    by_cases hp : p.residual = [] <;> simpa [hp, wordWeight_fieldWord] using h
  filter_upwards [het] with N hN
  intro α β ha hb
  rw [fieldMatrix_commutator_apply N i j α β]
  simpa only [ha, hb] using hN

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ShiftedCrossing.ShortenFinite
section
/-! # The finite two-center estimate for shifted crossing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace ShiftedCrossing

open SiteTensor

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Field K]

private def ends (v : E) : Fin 2 → E := ![v,-v]

private def terminals (x y : E) : Site → E := Sum.elim (ends x) (ends y)

private theorem dist_opposite (v : E) : dist v (-v) = 2 * ‖v‖ := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul]
  norm_num

private theorem cost_of_term {dx dy r : ℕ} (P : SpectralPlacementPrices K E)
    (x y z : E) (b : Bool) (W : Fin 2 → Fin dx → Fin dy → Fin r → K) :
    P.price (term b W) (terminals x y) ≤
      2 * (Real.logb 2 dx * ‖x-z‖ + Real.logb 2 dy * ‖(if b then -y else y)-z‖ +
        ‖z‖ * Real.logb 2 r) := by
  let T := term b W
  have hr := P.placed_mono (ends z) (term_group_restricts b W)
  rw [P.placed_diagonal_pair] at hr
  have ht := P.transport T (terminals x y) (ends z ∘ cut b)
  rw [Real.dist_eq, P.group] at ht
  have hu := (abs_le.mp ht).2
  have hd : dist (ends z 0) (ends z 1) = 2 * ‖z‖ := dist_opposite z
  rw [hd] at hr
  have hsum : (∑ i : Site, dist (terminals x y i) ((ends z ∘ cut b) i) *
      Real.logb 2 (Fintype.card (T.Leg i))) =
      2 * (Real.logb 2 dx * ‖x-z‖ + Real.logb 2 dy * ‖(if b then -y else y)-z‖) := by
    have cardX (j : Fin 2) : Fintype.card (T.Leg (.inl j)) = dx := Fintype.card_fin dx
    have cardY (j : Fin 2) : Fintype.card (T.Leg (.inr j)) = dy := Fintype.card_fin dy
    have hd (v w : E) : dist v (-w) = dist (-v) w := by rw [← dist_neg_neg v (-w), neg_neg]
    cases b <;> simp [Fintype.sum_sum_type, Fin.sum_univ_two, terminals, cut, partner, ends,
      cardX, cardY, ← dist_eq_norm, hd y z] <;> ring
  rw [hsum] at hu
  dsimp only [T] at hu
  linarith

/-- The two cut costs bound the original wires up to one placement-dependent
constant. The same constant works for every choice of dimensions and factors. -/
theorem exists_finite_placement_bound (P : SpectralPlacementPrices K E) (x y p m : E)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ C : ℝ, ∀ {dx dy rp rm : ℕ}, 0 < dx → 0 < dy → Factorization K dx dy rp rm →
    2 * (Real.logb 2 dx + Real.logb 2 dy) ≤
      max (2 * (Real.logb 2 dx * ‖x-p‖ + Real.logb 2 dy * ‖y-p‖ + ‖p‖ * Real.logb 2 rp))
        (2 * (Real.logb 2 dx * ‖x-m‖ + Real.logb 2 dy * ‖-y-m‖ + ‖m‖ * Real.logb 2 rm)) + C := by
  obtain ⟨C, hC⟩ := P.exists_binary_sum_overhead (terminals x y)
  refine ⟨C, ?_⟩
  intro dx dy rp rm hdx hdy F
  let U : (∀ i, Leg dx dy i) → K := (term false F.plus).coeff
  let V : (∀ i, Leg dx dy i) → K := (term true F.minus).coeff
  have hid : (target K dx dy).coeff = U + V := funext F.identity
  have hs := hC U V (hid ▸ target_ne_zero hdx hdy)
  have heq : (⟨Leg dx dy, inferInstance, U + V⟩ :
      Raw Site K) = target K dx dy := by
    exact congrArg (fun f => (⟨Leg dx dy, inferInstance, f⟩ : Raw Site K)) hid.symm
  rw [heq, target_price P _ hdx hdy] at hs
  change dist x (-x) * _ + dist y (-y) * _ ≤
    max (P.price (term false F.plus) _) (P.price (term true F.minus) _) + C at hs
  rw [dist_opposite, dist_opposite, hx, hy, mul_one, ← mul_add] at hs
  exact hs.trans <| add_le_add_left (max_le_max (cost_of_term P x y p false F.plus)
    (cost_of_term P x y m true F.minus)) C

end ShiftedCrossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ShiftedCrossing.ShiftedCost
section
/-! # The limiting shifted crossing in a normed spectral space -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace ShiftedCrossing

open Real Filter
open scoped Topology

/-- Apply the two-cut tensor bound at each admissible size and take normalized
logarithmic rates. The sum overhead depends only on the placement. -/
theorem AsymptoticFactorizations.shiftedCrossingCost {K E : Type*} [Field K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (h : AsymptoticFactorizations K) (P : SpectralPlacementPrices K E) :
    ShiftedCrossingCost E := by
  intro x y hx hy t u δ ht hu hlo hhi p m
  obtain ⟨dx, dy, rp, rm, bp, bm, hfac, hdx, hdy, hr, hbp, hbm⟩ :=
    h t u δ ht hu hlo hhi
  obtain ⟨C, finite⟩ := exists_finite_placement_bound P x y p m hx hy
  apply cost_limit (C := C) (Rp := fun n => Real.logb 2 (rp n))
    (Rm := fun n => Real.logb 2 (rm n)) (norm_nonneg p) (norm_nonneg m) hdx hdy hbp hbm hr
  filter_upwards [hfac] with n hn
  obtain ⟨hx, hy, ⟨F⟩⟩ := hn
  exact finite hx hy F

end ShiftedCrossing

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0132x2
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.CopyLabelPower
section
/-! # Copying a coefficient label in a tensor power

Grouping the powers of a tensor with a copied label gives the same restriction
class as copying the entire label word after grouping.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor.Raw

open scoped Classical

variable {I : Type} {K : Type*} [Fintype I] [Nonempty I] [Field K]

theorem ofRaw_powerTensor (T : Raw.{0} I K) (m : ℕ) :
    ofRaw (T.powerTensor m) = ofRaw T ^ m :=
  ofRaw_groupedPower m T.coeff

omit [Fintype I] [Nonempty I] in
/-- If two local labels agree on the support, their words also agree on
the support of any power, including after encoding the word. -/
theorem powerTensor_labels_match (T : Raw.{0} I K) {a b : I} {D E : Type*}
    (ha : T.Leg a → D) (hb : T.Leg b → D)
    (hmatch : ∀ x, T.coeff x ≠ 0 → ha (x a) = hb (x b))
    (m : ℕ) (encode : (Fin m → D) → E) (x : ∀ i, (T.powerTensor m).Leg i)
    (hx : (T.powerTensor m).coeff x ≠ 0) :
    encode (fun j => ha (x a j)) = encode (fun j => hb (x b j)) := by
  apply congrArg encode
  funext j
  apply hmatch (fun i => x i j)
  intro hj
  exact hx (Finset.prod_eq_zero (Finset.mem_univ j) hj)

private def wordCopyEquiv {A B D E : Type} {m : ℕ} (e : (Fin m → D) ≃ E) :
    (Fin m → A × (B → D)) ≃ (Fin m → A) × (B → E) where
  toFun x := (fun j => (x j).1, fun u => e (fun j => (x j).2 u))
  invFun x := fun j => (x.1 j, fun u => e.symm (x.2 u) j)
  left_inv x := by simp
  right_inv x := by simp

/-- The entire copied word may use any alphabet in bijection with words of
length `m`. Taking `D = Fin q` and `E = Fin (q ^ m)` gives the CD power step. -/
theorem ofRaw_appendLabel_power (T : Raw.{0} I K) (s : I) {D E : Type} [Fintype D] [Fintype E]
    (label : (∀ i, T.Leg i) → D) (m : ℕ) (e : (Fin m → D) ≃ E) :
    ofRaw ((T.powerTensor m).appendLabel s E (fun x => e (fun j => label (fun i => x i j)))) =
      ofRaw (T.appendLabel s D label) ^ m := by
  classical
  rw [← ofRaw_powerTensor]
  symm
  apply Quotient.sound
  apply reindex_equivalent (fun _ => wordCopyEquiv e)
  intro x
  let w : Fin m → D := fun j => (x s j).2 ⟨(), rfl⟩
  let l : Fin m → D := fun j => label (fun i => (x i j).1)
  let t : Fin m → K := fun j => T.coeff (fun i => (x i j).1)
  change (∏ j, if w j = l j then t j else 0) = if e w = e l then ∏ j, t j else 0
  by_cases h : w = l
  · simp [h]
  · rw [ite_eq_right (fun he => h (e.injective he))]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CopyLabelLimit
section
/-! # Removing the bounded overhead in the copying degeneration

On a tensor power the shared word has `q ^ m` labels. The logarithm of the
auxiliary diagonal is at most `m * log₂ q + 2`; only its linear term survives
when dividing the price estimate by `m`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [Nonempty I] {K : Type*} [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (c : ℝ)

private theorem rawLogPrice_of_power {X Y : Raw.{0} I K} {m : ℕ}
    (h : ofRaw Y = ofRaw X ^ m) : rawLogPrice φ c Y = m * rawLogPrice φ c X := by
  let f := normalizedSpectrum.toRingHom φ
  change c * Real.logb 2 (f (ofRaw Y) : ℝ) = m * (c * Real.logb 2 (f (ofRaw X) : ℝ))
  rw [h, map_pow, NNReal.coe_pow, Real.logb_pow]
  ring

private theorem logb_copy_overhead (q m : ℕ) (hq : 0 < q) :
    Real.logb 2 (4 * (q ^ m - 1) + 1 : ℕ) ≤ 2 + m * Real.logb 2 q := by
  have hp : 0 < q ^ m := pow_pos hq m
  have hsize : 4 * (q ^ m - 1) + 1 ≤ 4 * q ^ m := by omega
  have hlog4 : Real.logb 2 4 = 2 := by
    convert Real.logb_pow 2 (2 : ℝ) 2 using 1 <;> norm_num [Real.logb_self_eq_one]
  calc
    _ ≤ Real.logb 2 (4 * (q : ℝ) ^ m) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      exact_mod_cast hsize
    _ = _ := by rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, hlog4]

variable [Infinite K]

/-- The infinite-field copying bound for any placement of the three sites.
The labels at the two original recipients need only agree on the support
of the original tensor. -/
theorem rawLogPrice_copy_infinite (hc : 0 ≤ c) (T : Raw.{0} I K) (σ : Fin 3 → I)
    {q : ℕ} (hq : 0 < q) (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q)
    (hmatch : ∀ x, T.coeff x ≠ 0 → hA (x (σ 0)) = hB (x (σ 1))) (hT : T.coeff ≠ 0) :
    rawLogPrice φ c (T.appendLabel (σ 2) (Fin q) (fun z => hA (z (σ 0)))) ≤
      rawLogPrice φ c T + (rawLogPrice φ c ((Raw.diagonal (Fin 3) K (Fin 2)).group σ) -
        rawWireDistance φ c (σ 0) (σ 1)) * Real.logb 2 q := by
  let a := rawLogPrice φ c T
  let b := rawLogPrice φ c (T.appendLabel (σ 2) (Fin q) (fun z => hA (z (σ 0))))
  let d := rawWireDistance φ c (σ 0) (σ 1)
  let δ := rawLogPrice φ c ((Raw.diagonal (Fin 3) K (Fin 2)).group σ)
  let l := Real.logb 2 q
  have hδ : 0 ≤ δ := rawLogPrice_nonneg φ hc _
  change b ≤ a + (δ - d) * l
  by_contra! h
  have hgap : 0 < b - (a + (δ - d) * l) := sub_pos.mpr h
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * δ / (b - (a + (δ - d) * l)))
  let e : (Fin m → Fin q) ≃ Fin (q ^ m) := Fintype.equivFinOfCardEq (by simp)
  let A (x : (T.powerTensor m).Leg (σ 0)) := e (fun j => hA (x j))
  let B (x : (T.powerTensor m).Leg (σ 1)) := e (fun j => hB (x j))
  have finite := rawLogPrice_copy_one_shot φ c hc (T.powerTensor m) σ (pow_pos hq m) A B
    (T.powerTensor_labels_match hA hB hmatch m e) (T.powerTensor_ne_zero hT m)
  have hbase := rawLogPrice_of_power φ c (T.ofRaw_powerTensor m)
  have hcopy := rawLogPrice_of_power φ c
    (T.ofRaw_appendLabel_power (σ 2) (fun z => hA (z (σ 0))) m e)
  change rawLogPrice φ c ((T.powerTensor m).appendLabel (σ 2) (Fin (q ^ m))
    (fun x => A (x (σ 0)))) = m * b at hcopy
  rw [hcopy, hbase, Nat.cast_pow, Real.logb_pow] at finite
  have overhead := mul_le_mul_of_nonneg_left (logb_copy_overhead q m hq) hδ
  have hh : (m : ℝ) * b + d * (m * l) ≤ m * a + δ * (2 + m * l) :=
    finite.trans (add_le_add_right overhead _)
  have large := (div_lt_iff₀ hgap).mp hm
  linarith

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0144x0
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralCrossingShortening
section
/-! # Shortening the actual crossing from a spectral price gap -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators NNReal Classical
noncomputable section

namespace Crossing

open SiteTensor

variable {F : Type*} [Field F]

/-- A semiring inequality with a sum of wires on the right gives ordinary
matrix restriction in the coordinate format used by the network expansion. -/
theorem restrictsWirePower_of_le {I : Type*} [Fintype I] [Nonempty I] {E : Type} [Fintype E]
    (R : Raw.{0} I F) (wires : E → Wire I) (k j : ℕ)
    (h : ofRaw R ≤ k • (∑ e, ofRaw ((wires e).raw F)) ^ j) :
    RestrictsWirePower R.coeff wires k j := by
  rw [← ofRaw_copiesOfWirePower F wires k j] at h
  exact ofRaw_le_iff.mp h

/-- Normalized spectral evaluations on the concrete `2D+1`-site tensor semiring. -/
abbrev AxisSpectrum (F : Type*) [Field F] (D : ℕ) :=
  normalizedSpectrum (S := TensorClass.{0} (AxisSite D) F) (· ≤ ·)

/-- The log price of a binary identity wire at the indicated pair of sites. -/
def pairLogPrice {D : ℕ} (e : AxisPair D) (φ : AxisSpectrum F D) : ℝ :=
  Real.logb 2 (φ.val (ofRaw ((axisWire e 1).raw F)) : ℝ)

/-- The log price of the crossing with one bit on every diameter. -/
def crossingLogPrice {D : ℕ} (φ : AxisSpectrum F D) : ℝ :=
  Real.logb 2 (φ.val (ofRaw (crossingRaw F D 1)) : ℝ)

/-- Strict comparison on the normalized spectrum supplies the concrete copy/power
restriction once the integral widths give a price gap. -/
theorem wirePower_restriction_of_log_cover {D : ℕ} [Nonempty (AxisPair D)]
    (m : ℕ) (b : AxisPair D → ℕ)
    (hcover : ∀ φ : AxisSpectrum F D, ∃ e, (m : ℝ) * crossingLogPrice φ < b e * pairLogPrice e φ) :
    ∃ k : ℕ, 0 < k ∧ ∀ j : ℕ, 0 < j →
      RestrictsWirePower (crossingTensor F D (m * j)) (fun e => axisWire e (b e)) k j := by
  have hn : ofRaw (crossingRaw F D 1) ≠ 0 :=
    fun h => crossingRaw_coeff_ne_zero F D 1 ((ofRaw_eq_zero_iff _).mp h)
  have hw (e : AxisPair D) : ofRaw ((axisWire e 1).raw F) ≠ 0 :=
    fun h => Wire.raw_coeff_ne_zero F _ ((ofRaw_eq_zero_iff _).mp h)
  obtain ⟨k, hk, h⟩ := strict_comparison_of_log_power_cover
    (strictSpectralComparison (AxisSite D) F) _ hn hw m b hcover
  refine ⟨k, hk, fun j hj => restrictsWirePower_of_le (crossingRaw F D (m * j)) _ k j ?_⟩
  have he (e : AxisPair D) : ofRaw ((axisWire e (b e)).raw F) =
      ofRaw ((axisWire e 1).raw F) ^ b e := Wire.ofRaw_setWidth_eq_pow F (axisWire e 1) _
  simpa only [ofRaw_crossingRaw_mul_width, ofRaw_crossingRaw_eq_pow F D m, he] using h j hj

/-- The shortening half of the missing-flat construction needs only strict
spectral comparison and the stated geometric gap at every normalized point. -/
theorem exists_shortenedCrossing_of_spectral_gap {D : ℕ} (hD : 2 ≤ D)
    (gap : ∀ φ : AxisSpectrum F D, ∃ e, crossingLogPrice φ < (2 * D / axisLength e) * pairLogPrice e φ) :
    ∃ n : ℕ, 0 < n ∧ ShortenedCrossing F D n := by
  let _ : CompactSpace (AxisSpectrum F D) := isCompact_iff_compactSpace.mp isCompact_spectrum
  let i : Fin D := ⟨0, by omega⟩
  have : Nonempty (AxisPair D) := ⟨⟨Sym2.mk none (some (i, true)), by simp⟩⟩
  apply exists_shortenedCrossing hD pairLogPrice crossingLogPrice _ _ _ gap
  · exact fun m _ b _ => wirePower_restriction_of_log_cover m b
  · exact fun e => continuous_log_price (ofRaw_one_le_of_nonzero _ (Wire.raw_coeff_ne_zero F _))
  · exact continuous_log_price (ofRaw_one_le_of_nonzero _ (crossingRaw_coeff_ne_zero F D 1))
  · intro e φ
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast one_le_raw_spectralValue φ _ (Wire.raw_coeff_ne_zero F _)

end Crossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0156x1
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.CompanionBorderSize
section
/-! # Transfer of the companion degree-component circuit lower bound -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial OAI.Computability.BorderVNP.Homogenize

variable {F σ : Type*} [Field F]

/-- One shared gate list makes every original register available. Scalar and
variable registers are free references in the companion model. -/
private theorem companion_program_wires {r : ℕ} (p : Program F σ r) :
    ∃ q : OAI.Computability.VPVNP.Program F σ p.cost, ∀ i, HasWire q (registerPolynomial p i) := by
  induction p with
  | nil => exact ⟨.nil, fun i => i.elim0⟩
  | @step r p gate ih =>
    obtain ⟨q, wires⟩ := ih
    cases gate with
    | constant a => exact ⟨q, Fin.cases (hasWire_const q a) wires⟩
    | input x => exact ⟨q, Fin.cases (hasWire_var q x) wires⟩
    | add a b =>
      obtain ⟨q', old, new⟩ := append_binary q .add (wires a) (wires b)
      exact ⟨q', Fin.cases new (fun i => old _ (wires i))⟩
    | sub a b =>
      obtain ⟨q', old, new⟩ := append_binary q .sub (wires a) (wires b)
      exact ⟨q', Fin.cases new (fun i => old _ (wires i))⟩
    | mul a b =>
      obtain ⟨q', old, new⟩ := append_binary q .mul (wires a) (wires b)
      exact ⟨q', Fin.cases new (fun i => old _ (wires i))⟩

private theorem circuitCoefficientVectors_subset_companion (d s : ℕ) :
    circuitCoefficientVectors F σ d s ⊆ OAI.Computability.BorderVNP.circuitImage F σ d s := by
  rintro _ ⟨r, p, o, bound, rfl⟩
  obtain ⟨q, available⟩ := companion_program_wires p
  obtain ⟨wire, hwire⟩ := available o
  exact ⟨p.cost, bound, ⟨q,wire⟩, congrArg (OAI.Computability.BorderVNP.coeffVector d) hwire⟩

/-- Over an arbitrary field, a degree-component circuit approximation transfers
to the companion geometric model at the identical gate count and degree. -/
theorem companion_borderSize_le_degreeBorderSize (d : ℕ) (f : MvPolynomial σ F) :
    OAI.Computability.BorderVNP.borderSize d f ≤ degreeBorderSize d f := by
  apply OAI.Computability.BorderVNP.borderSize_le_iff.mpr
  exact OAI.Computability.BorderVNP.imageClosure_mono (circuitCoefficientVectors_subset_companion d _)
    ((degreeBorderSize_le_iff d _ f).mp le_rfl)

/-- The same comparison holds for the actual ground-field circuit image over
an infinite field. -/
theorem companion_groundBorderSize_le_degreeBorderSize [Infinite F] (d : ℕ) (f : MvPolynomial σ F) :
    OAI.Computability.BorderVNP.groundBorderSize d f ≤ degreeBorderSize d f := by
  rw [← OAI.Computability.BorderVNP.borderSize_eq_groundBorderSize]
  exact companion_borderSize_le_degreeBorderSize d f

/-- The companion's ground-field size bound on an infinite field gives the
same degree-component lower bound with no loss in its real threshold. -/
theorem degreeBorderSizeAtLeast_of_companion_ground [Infinite F]
    (d : ℕ) (b : ℝ) (f : MvPolynomial σ F) (lower : b ≤ (OAI.Computability.BorderVNP.groundBorderSize d f : ℝ)) :
    DegreeBorderSizeAtLeast d b f :=
  lower.trans (Nat.cast_le.mpr (companion_groundBorderSize_le_degreeBorderSize d f))

/-- A prime-field algebraic-closure bound on an integral polynomial works over
every field of that characteristic, including finite fields. -/
theorem degreeBorderSizeAtLeast_intCast_of_companion {K : Type*} [Field K]
    (p d : ℕ) [CharP K p] [CharP F p] (b : ℝ) (f : MvPolynomial σ ℤ)
    (lower : b ≤ (OAI.Computability.BorderVNP.groundBorderSize d (map (Int.castRingHom (AlgebraicClosure K)) f) : ℝ)) :
    DegreeBorderSizeAtLeast d b (map (Int.castRingHom F) f) := by
  have atClosure := degreeBorderSizeAtLeast_of_companion_ground d b _ lower
  unfold DegreeBorderSizeAtLeast at atClosure ⊢
  rw [degreeBorderSize_eq_of_charP F (AlgebraicClosure K) p d f]
  exact atClosure

/-- A degree-by-length profile bound has the same threshold lengths and
exponent after changing to the native circuit model and coefficient field. -/
theorem eventually_degreeBorderSizeAtLeast_intCast_of_companion
    {K : Type*} [Field K] (p : ℕ) [CharP K p] [CharP F p]
    {ι : ℕ → Type*} (f : ∀ n, MvPolynomial (ι n) ℤ) (bound : ℕ → ℝ)
    (lower : ∀ᶠ n in Filter.atTop, bound n ≤
      (OAI.Computability.BorderVNP.groundBorderSize n (map (Int.castRingHom (AlgebraicClosure K)) (f n)) : ℝ)) :
    ∀ᶠ n in Filter.atTop, DegreeBorderSizeAtLeast n (bound n) (map (Int.castRingHom F) (f n)) :=
  lower.mono fun n hn => degreeBorderSizeAtLeast_intCast_of_companion p n (bound n) (f n) hn

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookDilation
section
/-!
# Blowing up a bounded three-page book

The central unit ball in the spine, together with the unit depth of each
page, suffices to realize every finite configuration after shrinking by the
same factor. At integer magnifications every fixed pair of points eventually
has exactly its original distance. Thus any isometric copy of this bounded
book gives a copy of the whole book in a pointed metric ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter HyperbolicObstruction WithLp
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multiply all heights and horizontal coordinates by the same factor. -/
def bookDilate (c : ℝ≥0) (x : Book E) : Book E :=
  toLp 2 (⟨(c : ℝ) • x.fst.val, by
    obtain ⟨i, r, hr⟩ := x.fst.property
    refine ⟨i, c * r, ?_⟩
    rw [hr]
    apply PiLp.ext
    intro j
    by_cases hj : j = i <;> simp [hj]⟩, (c : ℝ) • x.snd)

theorem bookDilate_dist (c : ℝ≥0) (x y : Book E) :
    dist (bookDilate c x) (bookDilate c y) = (c : ℝ) * dist x y := by
  have formula (a b : Book E) : dist a b =
      Real.sqrt (dist a.fst b.fst ^ 2 + dist a.snd b.snd ^ 2) := by
    rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal), Real.sqrt_eq_rpow]
    norm_num
  rw [formula, formula x y]
  change Real.sqrt (dist ((c : ℝ) • x.fst.val) ((c : ℝ) • y.fst.val) ^ 2 +
    dist ((c : ℝ) • x.snd) ((c : ℝ) • y.snd) ^ 2) = _
  rw [dist_smul₀, dist_smul₀, Real.norm_eq_abs, NNReal.abs_eq, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, NNReal.abs_eq]
  rfl

/-- The unit-depth slabs over the central closed unit ball in the spine. -/
def boundedBook (E : Type*) [NormedAddCommGroup E] : Set (Book E) :=
  {x | ‖x.fst.val‖ ≤ 1 ∧ ‖x.snd‖ ≤ 1}

omit [NormedSpace ℝ E] in
theorem bookPoint_mem_boundedBook (i : Fin 3) (r : ℝ≥0) (p : E) :
    bookPoint i r p ∈ boundedBook E ↔ r ≤ 1 ∧ ‖p‖ ≤ 1 := by
  change ‖PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i (r : ℝ)‖ ≤ 1 ∧ ‖p‖ ≤ 1 ↔ _
  simp

/-- The common origin of the three bounded pages. -/
def boundedBookOrigin : boundedBook E :=
  ⟨bookPoint 0 0 0, (bookPoint_mem_boundedBook _ _ _).2 (by simp)⟩

private theorem bookDilate_origin (c : ℝ≥0) :
    bookDilate c (boundedBookOrigin : boundedBook E).val = boundedBookOrigin.val := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · apply Subtype.ext
    apply PiLp.ext
    intro j
    change (c : ℝ) • (PiLp.single (β := fun _ : Fin 3 => ℝ) 1 0 0 j) =
      PiLp.single (β := fun _ : Fin 3 => ℝ) 1 0 0 j
    simp
  · exact smul_zero _

def bookShrink (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹

private theorem bookShrink_cancel (n : ℕ) : ((n : ℝ) + 1) * (bookShrink n : ℝ) = 1 := by
  simp [bookShrink, show (n : ℝ) + 1 ≠ 0 by positivity]

private theorem eventually_bookDilate_mem (x : Book E) :
    ∀ᶠ n in atTop, bookDilate (bookShrink n) x ∈ boundedBook E := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max ‖x.fst.val‖ ‖x.snd‖)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : max ‖x.fst.val‖ ‖x.snd‖ ≤ (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  change ‖(bookShrink n : ℝ) • x.fst.val‖ ≤ 1 ∧ ‖(bookShrink n : ℝ) • x.snd‖ ≤ 1
  simp only [norm_smul, Real.norm_eq_abs, NNReal.abs_eq]
  simp only [bookShrink, NNReal.coe_inv,
    NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, inv_mul_eq_div]
  constructor <;> apply (div_le_one (by positivity)).2
  · exact (le_max_left _ _).trans hle
  · exact (le_max_right _ _).trans hle

/-- Every finite set of book points fits into the unit slabs after one common
positive dilation. The distance law applies simultaneously to all its pairs. -/
theorem exists_bookDilate_finset (s : Finset (Book E)) :
    ∃ c : ℝ≥0, 0 < c ∧ (∀ x ∈ s, bookDilate c x ∈ boundedBook E) ∧
      ∀ x y : Book E, dist (bookDilate c x) (bookDilate c y) = (c : ℝ) * dist x y := by
  obtain ⟨n, hn⟩ := ((s.eventually_all).2 fun x _ ↦ eventually_bookDilate_mem x).exists
  exact ⟨bookShrink n, by dsimp [bookShrink]; positivity, hn, bookDilate_dist _⟩

/-- At magnification `n+1`, use the point shrunk by `1/(n+1)` whenever it
belongs to the unit slabs. The fallback affects only finitely many indices. -/
def bookApprox (n : ℕ) (x : Book E) : boundedBook E := by
  classical
  exact if h : bookDilate (bookShrink n) x ∈ boundedBook E then ⟨_, h⟩ else boundedBookOrigin

theorem eventually_bookApprox_dist (x y : Book E) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) * dist (bookApprox n x) (bookApprox n y) = dist x y := by
  filter_upwards [eventually_bookDilate_mem x, eventually_bookDilate_mem y] with n hx hy
  simp only [bookApprox, dite_eq_left hx, dite_eq_left hy, Subtype.dist_eq, bookDilate_dist, ← mul_assoc,
    bookShrink_cancel, one_mul]

private theorem bookApprox_bound (n : ℕ) (x : Book E) :
    ((n : ℝ) + 1) * dist boundedBookOrigin (bookApprox n x) ≤ dist boundedBookOrigin.val x := by
  unfold bookApprox
  split_ifs with h
  · change ((n : ℝ) + 1) * dist boundedBookOrigin.val (bookDilate (bookShrink n) x) ≤ _
    calc
      _ = ((n : ℝ) + 1) * dist (bookDilate (bookShrink n) boundedBookOrigin.val)
          (bookDilate (bookShrink n) x) := by rw [bookDilate_origin]
      _ ≤ _ := by rw [bookDilate_dist, ← mul_assoc, bookShrink_cancel, one_mul]
  · simp

/-- The ambient pointed blowup with integer magnifications about `o`. -/
abbrev IntegerBlowup {X : Type*} [MetricSpace X] (U : Ultrafilter ℕ) (o : X) :=
  MetricLimit.Space (U := U) (X := fun n ↦ MetricScale.Space ((n : ℝ) + 1) (by positivity) X)
    (o := fun _ ↦ ⟨o⟩)

/-- An isometric bounded book in an ambient space induces an isometric copy
of the entire book in its pointed blowup at the center of the spine. -/
theorem isometry_integerBlowup_of_boundedBook {X : Type*} [MetricSpace X]
    (f : boundedBook E → X) (hf : Isometry f) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ g : Book E → IntegerBlowup U (f boundedBookOrigin), Isometry g := by
  let S (x : Book E) := (show MetricLimit.Bounded U
    (fun n ↦ MetricScale.Space ((n : ℝ) + 1) (by positivity) X)
    (fun _ ↦ ⟨f boundedBookOrigin⟩) from
    ⟨fun n ↦ ⟨f (bookApprox n x)⟩, dist boundedBookOrigin.val x, fun n ↦ by
      rw [MetricScale.dist_eq, hf.dist_eq]
      exact bookApprox_bound n x⟩)
  refine ⟨fun x ↦ MetricLimit.point (S x), Isometry.of_dist_eq fun x y ↦ ?_⟩
  apply tendsto_nhds_unique (MetricLimit.tendsto_point_dist (S x) (S y))
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_bookApprox_dist x y).filter_mono hU] with n hn
  change dist x y = ((n : ℝ) + 1) * dist (f (bookApprox n x)) (f (bookApprox n y))
  rw [hf.dist_eq]
  exact hn.symm

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookDilationPrices
section
/-! # Spectral prices on the whole three-page book

An isometric copy of the central bounded slabs in a spectral space over a
field induces a spectral price on the entire book over that same field.
All finite placed tensors use the same ultrafilter of integer magnifications.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter Topology

variable {E X K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PseudoMetricSpace X] [Field K]

/-- The prices are divided by this length scale at the integer magnifications. -/
def bookScale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem bookApprox_tendsto (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (f : boundedBook E → X) (hf : Isometry f) (p q : Book E) :
    Tendsto (fun n => dist (f (bookApprox n p)) (f (bookApprox n q)) / bookScale n)
      (U : Filter ℕ) (𝓝 (dist p q)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_bookApprox_dist p q).filter_mono hU] with n hn
  simpa only [bookScale, hf.dist_eq, div_inv_eq_mul, mul_comm] using hn.symm

/-- Rescale the prices from the bounded slabs by the same integer factors
as their distances. This computes all limiting prices over the original field. -/
def SpectralPlacementPrices.bookOfIsometry (P : SpectralPlacementPrices K X)
    (f : boundedBook E → X) (hf : Isometry f) : SpectralPlacementPrices K (Book E) :=
  P.blowup (Ultrafilter.of atTop) bookScale (fun n => by dsimp [bookScale]; positivity)
    (fun n p => f (bookApprox n p)) boundedBookOrigin.val
    (bookApprox_tendsto _ (Ultrafilter.of_le _) f hf)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookSlabs
section
/-!
# The bounded book in a doubled cube

The common upper facet supplies the spine. Its inward slab lies in both charts,
and each chart supplies a separate outward slab. Their cross-distance formula
identifies the metric on their union with the metric on the bounded book.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Set
open scoped NNReal

variable {ι X : Type*} [Fintype ι] [MetricSpace X]

/-- Coordinates at signed height `t` over the facet with normal axis `none`. -/
private def slabCoordinates (p : EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℝ (Option ι) :=
  WithLp.toLp 2 (fun j ↦ j.elim (1 + t) p)

private theorem slabCoordinates_dist_sq (p q : EuclideanSpace ℝ ι) (r s : ℝ) :
    dist (slabCoordinates p r) (slabCoordinates q s) ^ 2 =
      (r - s) ^ 2 + dist p q ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fintype.sum_option, EuclideanSpace.dist_sq_eq]
  change dist (1 + r) (1 + s) ^ 2 + _ = _
  rw [Real.dist_eq, add_sub_add_left_eq_sub, sq_abs]
  rfl

private theorem slabCoordinates_in_cube {p : EuclideanSpace ℝ ι} (hp : ‖p‖ ≤ 1)
    {a t : ℝ} (ha : 1 ≤ a) (ht : 1 + t ∈ Icc (-a) a) :
    slabCoordinates p t ∈ coordinateCube (Option ι) a := by
  rintro (_ | j)
  · exact ht
  · have h : |p j| ≤ a := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le p j).trans (hp.trans ha)
    exact abs_le.mp h

private theorem slabCoordinates_facet {p : EuclideanSpace ℝ ι} (hp : ‖p‖ ≤ 1) :
    slabCoordinates p 0 ∈ upperUnitCubeFacet none :=
  ⟨slabCoordinates_in_cube hp le_rfl (by norm_num), by change 1 + 0 = (1 : ℝ); ring⟩

variable [DecidableEq ι]

omit [Fintype ι] in
private theorem slabCoordinates_translate (p : EuclideanSpace ℝ ι) (t : ℝ) :
    slabCoordinates p 0 + t • EuclideanSpace.single none 1 = slabCoordinates p t := by
  apply PiLp.ext
  rintro (_ | j) <;> simp [slabCoordinates, PiLp.add_apply, PiLp.smul_apply]

private def slabPage (b c : EuclideanSpace ℝ (Option ι) → X) (i : Fin 3)
    (r : ℝ≥0) (p : EuclideanSpace ℝ ι) : X :=
  if i = 0 then b (slabCoordinates p (-r)) else if i = 1 then b (slabCoordinates p r)
  else c (slabCoordinates p r)

/-- Two isometric doubled cubes agreeing on their unit cube contain a unit
three-page book whenever their outward slabs have the reflected Euclidean
cross distances. -/
theorem exists_isometry_boundedBook_of_cross_distances {b c : EuclideanSpace ℝ (Option ι) → X}
    (hb : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube _ 1).EqOn b c)
    (hcross : ∀ {p q : EuclideanSpace ℝ (Option ι)}, p ∈ upperUnitCubeFacet none →
      q ∈ upperUnitCubeFacet none → ∀ {r s : ℝ}, r ∈ Icc 0 1 → s ∈ Icc 0 1 →
      dist (b (p + r • EuclideanSpace.single none 1)) (c (q + s • EuclideanSpace.single none 1)) ^ 2 =
        dist p q ^ 2 + (r + s) ^ 2) :
    ∃ f : boundedBook (EuclideanSpace ℝ ι) → X, Isometry f := by
  have repr (x : boundedBook (EuclideanSpace ℝ ι)) :
      ∃ i r, bookPoint i r x.val.snd = x.val := by
    obtain ⟨i, r, hir⟩ := x.val.fst.property
    exact ⟨i, r, (WithLp.equiv 2 _).injective (Prod.ext (Subtype.ext hir.symm) rfl)⟩
  choose i r hir using repr
  have mem (x : boundedBook (EuclideanSpace ℝ ι)) :
      r x ≤ 1 ∧ ‖x.val.snd‖ ≤ 1 := by
    apply (bookPoint_mem_boundedBook _ _ _).mp
    rw [hir]
    exact x.property
  have outward (p : EuclideanSpace ℝ ι) (hp : ‖p‖ ≤ 1) (h : ℝ≥0) (hh : h ≤ 1) :
      slabCoordinates p h ∈ coordinateCube _ 2 ∧
      slabCoordinates p (-(h : ℝ)) ∈ coordinateCube _ 2 ∧
      slabCoordinates p (-(h : ℝ)) ∈ coordinateCube _ 1 := by
    have hle : (h : ℝ) ≤ 1 := hh
    have hge := h.property
    refine ⟨slabCoordinates_in_cube hp (by norm_num) ?_,
      slabCoordinates_in_cube hp (by norm_num) ?_, slabCoordinates_in_cube hp le_rfl ?_⟩ <;>
      constructor <;> linarith
  have bc (p q : EuclideanSpace ℝ ι) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1)
      (r s : ℝ≥0) (hr : r ≤ 1) (hs : s ≤ 1) :
      dist (b (slabCoordinates p r)) (c (slabCoordinates q s)) ^ 2 =
        ((r : ℝ) + s) ^ 2 + dist p q ^ 2 := by
    have h := hcross (slabCoordinates_facet hp) (slabCoordinates_facet hq)
      (show (r : ℝ) ∈ Icc 0 1 from ⟨r.property, hr⟩)
      (show (s : ℝ) ∈ Icc 0 1 from ⟨s.property, hs⟩)
    simpa only [slabCoordinates_translate, slabCoordinates_dist_sq, sub_self, zero_pow (by decide : 2 ≠ 0),
      zero_add, add_comm] using h
  refine ⟨fun x ↦ slabPage b c (i x) (r x) x.val.snd, Isometry.of_dist_eq fun x y ↦ ?_⟩
  set p := x.val.snd
  set q := y.val.snd
  let a := r x
  let d := r y
  have hX := outward p (mem x).2 a (mem x).1
  have hY := outward q (mem y).2 d (mem y).1
  have hD : dist x y = Real.sqrt
      ((if i x = i y then |(a : ℝ) - d| else (a : ℝ) + d) ^ 2 + dist p q ^ 2) :=
    (show dist x y = dist (bookPoint (i x) a p) (bookPoint (i y) d q) by rw [hir, hir]; rfl).trans
      (book_dist _ _ _ _ _ _)
  rw [hD, ← Real.sqrt_sq (dist_nonneg (x := slabPage b c (i x) a p)
    (y := slabPage b c (i y) d q))]
  congr 1
  have hinX := hbc hX.2.2
  have hinY := hbc hY.2.2
  have hcrossXY := bc p q (mem x).2 (mem y).2 a d (mem x).1 (mem y).1
  have hcrossYX := bc q p (mem y).2 (mem x).2 d a (mem y).1 (mem x).1
  rw [dist_comm (b _), dist_comm q p, add_comm (d : ℝ)] at hcrossYX
  generalize i x = ix, i y = iy
  fin_cases ix <;> fin_cases iy <;> norm_num [slabPage, sq_abs] <;> first
    | exact hcrossXY
    | exact hcrossYX
    | rw [hb _ hX.1 _ hY.1, slabCoordinates_dist_sq]
    | rw [hc _ hX.1 _ hY.1, slabCoordinates_dist_sq]
    | rw [hb _ hX.2.1 _ hY.2.1, slabCoordinates_dist_sq]; ring
    | rw [hb _ hX.2.1 _ hY.1, slabCoordinates_dist_sq]; ring
    | rw [hb _ hX.1 _ hY.2.1, slabCoordinates_dist_sq]; ring
    | rw [hinX, hc _ hX.2.1 _ hY.1, slabCoordinates_dist_sq]; ring
    | rw [hinY, hc _ hX.1 _ hY.2.1, slabCoordinates_dist_sq]; ring

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookConstruction
section
/-!
# A three-page Euclidean book from doubled cubes

The normal-cone integral comparison gives the reflected distance between the
outward slabs. Together with the common inward slab this realizes a bounded
book. Magnifying about its spine gives an entire Euclidean book in a pointed
ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Book Filter MeasureTheory Set

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]

variable [MeasurableSpace (LiftSphere (EuclideanSpace ℝ (Option ι)))]
    [BorelSpace (LiftSphere (EuclideanSpace ℝ (Option ι)))]
    (σ : Measure (LiftSphere (EuclideanSpace ℝ (Option ι)))) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    (hX : SharpIntegralFillings.IsCAT0 X) {b c : EuclideanSpace ℝ (Option ι) → X}
    (hb : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube _ 1).EqOn b c)
    (hcmp : ∀ p ∈ upperUnitCubeFacet (none : Option ι),
      (∀ j, j ≠ none → p j ∈ Ioo (-1 : ℝ) 1) → ∀ r ∈ Ioc (0 : ℝ) 1,
        FacetOutwardComparison σ none (fun w ↦ dist (c w) (b (p + r • EuclideanSpace.single none 1))))

include σ hX hb hc hbc hcmp

/-- Two doubled cube charts in a CAT(0) space with the manuscript's
normal-cone comparison contain the bounded three-page book over the unit
spine ball. -/
theorem exists_boundedBook_of_outward_comparison :
    ∃ f : boundedBook (EuclideanSpace ℝ ι) → X, Isometry f := by
  apply exists_isometry_boundedBook_of_cross_distances hb hc hbc
  intro p q hp hq r s hr hs
  exact doubled_cube_cross_distance σ hX hb hc hbc hcmp hp hq hr hs

/-- Along every ultrafilter tending to infinity, magnifications of the doubled
charts about the common spine center contain an isometric copy of the entire
three-page book. -/
theorem exists_book_blowup_of_outward_comparison (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ f : boundedBook (EuclideanSpace ℝ ι) → X, Isometry f ∧
      ∃ g : Book (EuclideanSpace ℝ ι) → IntegerBlowup U (f boundedBookOrigin), Isometry g := by
  obtain ⟨f, hf⟩ := exists_boundedBook_of_outward_comparison σ hX hb hc hbc hcmp
  exact ⟨f, hf, isometry_integerBlowup_of_boundedBook f hf U hU⟩

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarBookConstruction
section
/-! # Spectral placement prices on the planar book

In the square case the tangent coordinate of the common facet is scalar.
The singleton orthonormal basis identifies it with the real line, preserving
the unit spine ball. The bounded book inside the two squares therefore
induces placement prices for every finite tensor on the full planar book.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Book MeasureTheory Set

/-- Scalar coordinates on a Euclidean space with one axis. -/
def singletonSpineEquiv (ι : Type*) [Unique ι] [Fintype ι] [DecidableEq ι] :
    ℝ ≃ᵢ EuclideanSpace ℝ ι where
  toFun := EuclideanSpace.single default
  invFun := (· default)
  left_inv x := by simp
  right_inv x := by
    apply PiLp.ext
    intro i
    rw [Unique.eq_default i]
    simp
  isometry_toFun := Isometry.of_dist_eq (PiLp.dist_single_same 2 (fun _ : ι ↦ ℝ) default)

/-- Identifying the singleton Euclidean spine with the real line leaves all
three rays and their heights fixed. -/
def planarBookEquiv (ι : Type*) [Unique ι] [Fintype ι] [DecidableEq ι] :
    Book ℝ ≃ᵢ Book (EuclideanSpace ℝ ι) :=
  IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl Tripod)
    (singletonSpineEquiv ι)

/-- The singleton-coordinate identification carries the bounded planar book
onto the bounded Euclidean-coordinate book. -/
def boundedPlanarBookEquiv (ι : Type*) [Unique ι] [Fintype ι] [DecidableEq ι] :
    boundedBook ℝ ≃ᵢ boundedBook (EuclideanSpace ℝ ι) where
  toEquiv := (planarBookEquiv ι).toEquiv.subtypeEquiv (fun x ↦ by
    change (‖x.fst.val‖ ≤ 1 ∧ ‖x.snd‖ ≤ 1) ↔
      (‖x.fst.val‖ ≤ 1 ∧ ‖EuclideanSpace.single (ι := ι) default x.snd‖ ≤ 1)
    rw [PiLp.norm_single])
  isometry_toFun := fun x y ↦ (planarBookEquiv ι).isometry x.val y.val

/-- Spectral placement prices over the original field on the planar book,
obtained from two doubled squares obeying the normal-cone comparison. -/
theorem exists_planarBook_prices_of_outward_comparison {K ι X : Type*}
    [Field K] [Unique ι] [Fintype ι] [DecidableEq ι] [MetricSpace X]
    [MeasurableSpace (LiftSphere (EuclideanSpace ℝ (Option ι)))]
    [BorelSpace (LiftSphere (EuclideanSpace ℝ (Option ι)))]
    (σ : Measure (LiftSphere (EuclideanSpace ℝ (Option ι)))) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    (P : SpectralPlacementPrices K X) (hX : SharpIntegralFillings.IsCAT0 X)
    {b c : EuclideanSpace ℝ (Option ι) → X}
    (hb : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube _ 1).EqOn b c)
    (hcmp : ∀ p ∈ upperUnitCubeFacet (none : Option ι),
      (∀ j, j ≠ none → p j ∈ Ioo (-1 : ℝ) 1) → ∀ r ∈ Ioc (0 : ℝ) 1,
        FacetOutwardComparison σ none (fun w ↦ dist (c w) (b (p + r • EuclideanSpace.single none 1)))) :
    Nonempty (SpectralPlacementPrices K (Book ℝ)) := by
  obtain ⟨f, hf⟩ := exists_boundedBook_of_outward_comparison σ hX hb hc hbc hcmp
  exact ⟨P.bookOfIsometry (f ∘ boundedPlanarBookEquiv ι) (hf.comp (boundedPlanarBookEquiv ι).isometry)⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.DoubledCubes
section
/-! # The two doubled cubes in the pointed metric ultralimit

The input to this construction is the pair of finite grids after private wire
prices have doubled. Grid points are indexed in doubled coordinates in `[-2,2]^ι`,
so their distances within each grid are the ordinary Euclidean distances of the
indices. Every inner corner comes with a common auxiliary site whose distances
to the center and the two copies of the corresponding outer corner are bounded.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set HyperbolicObstruction SharpIntegralFillings
open scoped Topology

section

variable {ι : Type*} [Fintype ι] {X : ℕ → Type*} [∀ n, MetricSpace (X n)]

/-- Metric data from the finite configurations produced by doubling on successively finer grids. -/
structure DoubledGridFamily (ι : Type*) [Fintype ι] {X : ℕ → Type*}
    [∀ n, MetricSpace (X n)] (o : ∀ n, X n) where
  site : ∀ n, Bool → (cubeGrid ι n) → X n
  center : ∀ n k, site n k ⟨0, zero_mem_cubeGrid ι n⟩ = o n
  wire : ∀ n k x y, dist (site n k x) (site n k y) = dist (x : EuclideanSpace ℝ ι) y
  auxiliary : ∀ n z (hz : z ∈ coordinateCubeCorners ι 1), ∃ p : X n,
    dist (o n) p ≤ ‖z‖ ∧ ∀ k, dist (site n k ⟨(2 : ℝ) • z, double_corner_mem_cubeGrid n hz⟩) p ≤ ‖z‖

namespace DoubledGridFamily

variable {o : ∀ n, X n} (G : DoubledGridFamily ι o) (U : Ultrafilter ℕ)

/-- The bounded sequence of approximating points for a fixed point of either chart. -/
noncomputable def gridSection (k : Bool) (x : EuclideanSpace ℝ ι) : MetricLimit.Bounded U X o where
  val n := G.site n k ⟨_, gridPoint_mem n x⟩
  bound := by
    obtain ⟨R, hR⟩ := (isCompact_coordinateCube (ι := ι) 2).isBounded.subset_closedBall 0
    refine ⟨R, fun n ↦ ?_⟩
    rw [← G.center n k, G.wire, dist_comm]
    exact hR (cubeGrid_subset ι n (gridPoint_mem n x))

private theorem gridSection_at_grid {n : ℕ} (k : Bool) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ cubeGrid ι n) : (G.gridSection U k x).val n = G.site n k ⟨x, hx⟩ :=
  congrArg (G.site n k) (Subtype.ext (gridPoint_eq_of_mem hx))

/-- Each chart of the doubled cube in the same pointed metric ultralimit. -/
noncomputable def chart (k : Bool) (x : EuclideanSpace ℝ ι) :
    MetricLimit.Space (U := U) (X := X) (o := o) := MetricLimit.point (G.gridSection U k x)

/-- The whole doubled cube appears isometrically, by convergence of the grid coordinates. -/
theorem chart_dist (hU : (U : Filter ℕ) ≤ atTop) (k : Bool)
    {x y : EuclideanSpace ℝ ι} (hx : x ∈ coordinateCube ι 2) (hy : y ∈ coordinateCube ι 2) :
    dist (G.chart U k x) (G.chart U k y) = dist x y := by
  apply tendsto_nhds_unique (MetricLimit.tendsto_point_dist (G.gridSection U k x) (G.gridSection U k y))
  exact (((tendsto_gridPoint hx).dist (tendsto_gridPoint hy)).mono_left hU).congr
    (fun n ↦ (G.wire n k ⟨_, gridPoint_mem n x⟩ ⟨_, gridPoint_mem n y⟩).symm)

/-- The two ultralimit charts of the doubled cube agree at every point of the inner cube. -/
theorem charts_agree (hU : (U : Filter ℕ) ≤ atTop) (hX : ∀ n, CATZero (X n)) :
    (coordinateCube ι 1).EqOn (G.chart U false) (G.chart U true) := by
  have hcat := isCAT0_of_catZero (MetricLimit.catZero (U := U) (o := o) hX)
  apply cat0_doubled_charts_agree_of_auxiliaries hcat
    (fun _ hx _ hy ↦ G.chart_dist U hU false hx hy) (fun _ hx _ hy ↦ G.chart_dist U hU true hx hy)
  · apply congrArg MetricLimit.point
    ext n
    rw [G.gridSection_at_grid U false (zero_mem_cubeGrid ι n),
      G.gridSection_at_grid U true (zero_mem_cubeGrid ι n), G.center, G.center]
  · intro z hz
    choose p hp htip using fun n ↦ G.auxiliary n z hz
    let aux : MetricLimit.Bounded U X o := ⟨p, ‖z‖, hp⟩
    refine ⟨MetricLimit.point aux, ?_, ?_⟩
    · apply le_of_tendsto' (MetricLimit.tendsto_point_dist (G.gridSection U false 0) aux)
      intro n
      rw [G.gridSection_at_grid U false (zero_mem_cubeGrid ι n), G.center]
      exact hp n
    · have h (k : Bool) : dist (G.chart U k ((2 : ℝ) • z)) (MetricLimit.point aux) ≤ ‖z‖ := by
        apply le_of_tendsto' (MetricLimit.tendsto_point_dist (G.gridSection U k _) aux)
        intro n
        rw [G.gridSection_at_grid U k (double_corner_mem_cubeGrid n hz)]
        exact htip n k
      exact ⟨h false, h true⟩

end DoubledGridFamily
end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridCornerPrice
section
/-! # The mixed diagonal price on finite grids

Diminishing returns lets each page of a union be replaced by a nonempty
subset of equal diagonal price. For the doubled grids these subsets are the
center and outer corners, a fixed number of sites as the mesh is refined.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

section FiniteSets
variable {X : Type*} [DecidableEq X] {δ : Finset X → ℝ}

/-- Replacing two nonempty sets by larger sets of the same prices preserves
the price of their union, for a monotone intersecting-submodular price. -/
theorem union_price_eq_of_eq_on_subsets (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    {A B C D : Finset X} (hA : A.Nonempty) (hC : C.Nonempty)
    (hAB : A ⊆ B) (hCD : C ⊆ D) (eAB : δ A = δ B) (eCD : δ C = δ D) :
    δ (A ∪ C) = δ (B ∪ D) := by
  have h₁ := intersectingSubmodular_union_increment hs hm hA
    (Finset.subset_union_left (s₂ := C)) B
  rw [Finset.union_right_comm, Finset.union_eq_right.mpr hAB, eAB] at h₁
  have h₂ := intersectingSubmodular_union_increment hs hm hC
    (Finset.subset_union_right (s₁ := B)) D
  rw [Finset.union_assoc, Finset.union_eq_right.mpr hCD, eCD] at h₂
  exact le_antisymm (hm (hA.mono Finset.subset_union_left) (Finset.union_subset_union hAB hCD))
    (by linarith)

end FiniteSets

noncomputable section

open scoped Classical

namespace DoubledGridFamily

variable {ι : Type*} [Fintype ι] {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    {o : ∀ n, X n} (G : DoubledGridFamily ι o)

/-- The complete finite grid of sites on one doubled page. -/
def gridSites (n : ℕ) (k : Bool) : Finset (X n) :=
  Finset.univ.image (G.site n k)

/-- The shared center and the outer corners of one doubled page. -/
def cornerSites (n : ℕ) (k : Bool) : Finset (X n) :=
  insert (o n) (Finset.univ.image (fun z : coordinateCubeCorners ι 1 ↦
    G.site n k ⟨(2 : ℝ) • z.val, double_corner_mem_cubeGrid n z.property⟩))

theorem center_mem_cornerSites (n : ℕ) (k : Bool) : o n ∈ G.cornerSites n k :=
  Finset.mem_insert_self ..

theorem cornerSites_subset_gridSites (n : ℕ) (k : Bool) :
    G.cornerSites n k ⊆ G.gridSites n k := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, G.center n k⟩
  · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- When the individual page prices are already achieved on their corners
and center, the mixed corner configuration achieves the full grid union price. -/
theorem grid_union_price_eq_corner_union_price (n : ℕ) (δ : Finset (X n) → ℝ)
    (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hpages : ∀ k, δ (G.cornerSites n k) = δ (G.gridSites n k)) :
    δ (G.gridSites n false ∪ G.gridSites n true) =
      δ (G.cornerSites n false ∪ G.cornerSites n true) :=
  (union_price_eq_of_eq_on_subsets hs hm
    ⟨_, G.center_mem_cornerSites n false⟩ ⟨_, G.center_mem_cornerSites n true⟩
    (G.cornerSites_subset_gridSites n false) (G.cornerSites_subset_gridSites n true)
    (hpages false) (hpages true)).symm

end DoubledGridFamily
end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPlacement
section
/-! # The three finite placements of the doubled-grid construction

The indices consist of one shared center, a private copy of every other grid
index on each side, and one auxiliary index for each inner corner. The shared
placement is `none` and the two private placements are `some false` and `some true`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

section

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The private list in each copy of the grid excludes its center. -/
abbrev NoncentralGrid (ι : Type*) [Fintype ι] (n : ℕ) :=
  {x : cubeGrid ι n // (x : EuclideanSpace ℝ ι) ≠ 0}

/-- The center, the two lists of noncentral grid indices, and the corner auxiliary indices. -/
abbrev DoubledGridSite (ι : Type*) [Fintype ι] (n : ℕ) :=
  BookSite (NoncentralGrid ι n) (NoncentralGrid ι n) ⊕ (coordinateCubeCorners ι 1)

/-- The common center index. -/
abbrev gridCenter : DoubledGridSite ι n := .inl (.inl ())

/-- Use the single center index for the origin in both grids. -/
def gridLabel (k : Bool) (x : cubeGrid ι n) : DoubledGridSite ι n :=
  if hx : (x : EuclideanSpace ℝ ι) = 0 then gridCenter else
    if k then .inl (.inr (.inr ⟨x,hx⟩)) else .inl (.inr (.inl ⟨x,hx⟩))

/-- The three placements in the manuscript's original unit cube. -/
def gridPlacement (page : Option Bool) : DoubledGridSite ι n → EuclideanSpace ℝ ι
  | .inl (.inl _) => 0
  | .inl (.inr (.inl x)) =>
    if page = none ∨ page = some false then (1 / 2 : ℝ) • (x.val : EuclideanSpace ℝ ι) else 0
  | .inl (.inr (.inr x)) =>
    if page = none ∨ page = some true then (1 / 2 : ℝ) • (x.val : EuclideanSpace ℝ ι) else 0
  | .inr z => if page = none then z.val else 0

@[simp] theorem gridPlacement_gridLabel (page : Option Bool) (k : Bool) (x : cubeGrid ι n) :
    gridPlacement page (gridLabel k x) =
      if page = none ∨ page = some k then (1 / 2 : ℝ) • (x : EuclideanSpace ℝ ι) else 0 := by
  cases k <;> by_cases hx : (x : EuclideanSpace ℝ ι) = 0 <;> simp [gridLabel, gridPlacement, gridCenter, hx]

/-- The upper sum of the three wire prices before doubling. -/
def sumPlacedWires (s t : DoubledGridSite ι n) : ℝ :=
  dist (gridPlacement none s) (gridPlacement none t) +
    dist (gridPlacement (some false) s) (gridPlacement (some false) t) +
    dist (gridPlacement (some true) s) (gridPlacement (some true) t)

/-- Exactly two placements retain the original distances of a private grid. -/
theorem sumPlacedWires_gridLabel (k : Bool) (x y : cubeGrid ι n) :
    sumPlacedWires (gridLabel k x) (gridLabel k y) = dist (x : EuclideanSpace ℝ ι) y := by
  cases k <;> simp [sumPlacedWires, dist_smul₀] <;> ring

/-- The finite metric family furnished by a doubled price with the private
equalities and the global upper bound on binary wires. -/
def doubledGridFamilyOfWires {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    (p : ∀ n, DoubledGridSite ι n → X n)
    (hupper : ∀ n s t, dist (p n s) (p n t) ≤ sumPlacedWires s t)
    (hprivate : ∀ n k (x y : cubeGrid ι n), dist (p n (gridLabel k x)) (p n (gridLabel k y)) =
      sumPlacedWires (gridLabel k x) (gridLabel k y)) :
    DoubledGridFamily ι (fun n ↦ p n gridCenter) where
  site n k x := p n (gridLabel k x)
  center _ _ := by simp [gridLabel]
  wire n k x y := (hprivate n k x y).trans (sumPlacedWires_gridLabel k x y)
  auxiliary n z hz := by
    refine ⟨p n (.inr ⟨z, hz⟩), ?_, fun k ↦ ?_⟩
    · exact (hupper ..).trans (by simp [sumPlacedWires, gridPlacement])
    · apply (hupper ..).trans
      have he : (1 / 2 : ℝ) • (2 : ℝ) • z = z := by rw [smul_smul]; norm_num
      simp only [sumPlacedWires, gridPlacement_gridLabel, he]
      cases k <;> simp [gridPlacement]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPlacementSum
section
/-! # The three original diagonal prices of a family of grid labels -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
open MeasureTheory

section

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The sum `a + b + c` on a binary diagonal, computed by the flat law in the original cube. -/
def sumPlacedDiagonal (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty) : ℝ :=
  meanWidth (S.image (gridPlacement none)) (hS.image _) +
    meanWidth (S.image (gridPlacement (some false))) (hS.image _) +
    meanWidth (S.image (gridPlacement (some true))) (hS.image _)

theorem sumPlacedDiagonal_pair (x y : DoubledGridSite ι n) :
    sumPlacedDiagonal {x,y} (Finset.insert_nonempty ..) = sumPlacedWires x y := by
  simp only [sumPlacedDiagonal, Finset.image_insert, Finset.image_singleton, meanWidth_pair, sumPlacedWires]

/-- In positive dimension the original cube has strictly positive diagonal price,
as required in the doubling theorem. Its corners include two distinct endpoints. -/
theorem innerCubeWidth_pos [Nonempty ι] : 0 < innerCubeWidth ι := by
  let a : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let b : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hne : a ≠ b := by
    intro he
    have h := congrArg (fun x : EuclideanSpace ℝ ι ↦ x (Classical.arbitrary ι)) he
    norm_num [a, b] at h
  have hsub : ({a,b} : Finset _) ⊆ coordinateCubeCorners ι 1 := by
    apply Finset.insert_subset_iff.mpr
    exact ⟨mem_coordinateCubeCorners_iff.mpr (fun _ ↦ Or.inl rfl),
      Finset.singleton_subset_iff.mpr (mem_coordinateCubeCorners_iff.mpr (fun _ ↦ Or.inr rfl))⟩
  have hmono : meanWidth {a,b} (Finset.insert_nonempty ..) ≤ innerCubeWidth ι := by
    unfold meanWidth innerCubeWidth
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply integral_mono (integrable_support _ _) (integrable_support _ _)
    intro u
    exact Finset.sup'_le _ _ (fun _ hx ↦ Finset.le_sup' _ (hsub hx))
  exact (dist_pos.mpr hne).trans_le ((meanWidth_pair a b) ▸ hmono)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPlacementWidth
section
/-! # Mean widths of the finite doubled-grid placements

In each active grid, the corner labels attain all vertices of the unit cube,
and the remaining labels stay inside their convex hull. In an inactive grid
every label is placed at zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Set
open scoped Classical

section

variable (ι : Type*) [Fintype ι]

/-- Center and private labels of a grid in the finite doubling construction. -/
def gridLabels (n : ℕ) (k : Bool) : Finset (DoubledGridSite ι n) :=
  Finset.univ.image (gridLabel k)

/-- The common center and the corner labels of a single grid. -/
def cornerLabels (n : ℕ) (k : Bool) : Finset (DoubledGridSite ι n) :=
  insert gridCenter (Finset.univ.image (fun z : coordinateCubeCorners ι 1 ↦
    gridLabel k ⟨(2 : ℝ) • z.val, double_corner_mem_cubeGrid n z.property⟩))

theorem cornerLabels_nonempty (n : ℕ) (k : Bool) : (cornerLabels ι n k).Nonempty :=
  Finset.insert_nonempty _ _

theorem cornerLabels_subset_gridLabels (n : ℕ) (k : Bool) :
    cornerLabels ι n k ⊆ gridLabels ι n k := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact Finset.mem_image.mpr ⟨⟨0, zero_mem_cubeGrid ι n⟩, Finset.mem_univ _, by simp [gridLabel]⟩
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem gridLabels_nonempty (n : ℕ) (k : Bool) : (gridLabels ι n k).Nonempty :=
  (cornerLabels_nonempty ι n k).mono (cornerLabels_subset_gridLabels ι n k)

private theorem gridPlacement_grid_mem (n : ℕ) (page : Option Bool) (k : Bool)
    {s : DoubledGridSite ι n} (hs : s ∈ gridLabels ι n k) :
    gridPlacement page s ∈ coordinateCube ι 1 := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
  rw [gridPlacement_gridLabel]
  split
  · intro j
    have hj := cubeGrid_subset ι n x.property j
    change -1 ≤ 1 / 2 * (x.val j) ∧ 1 / 2 * (x.val j) ≤ 1
    constructor <;> linarith [hj.1, hj.2]
  · intro j
    norm_num

private theorem corners_subset_placed (n : ℕ) {page : Option Bool} {k : Bool}
    (hpage : page = none ∨ page = some k) :
    coordinateCubeCorners ι 1 ⊆ (cornerLabels ι n k).image (gridPlacement page) := by
  intro z hz
  let x : cubeGrid ι n := ⟨(2 : ℝ) • z, double_corner_mem_cubeGrid n hz⟩
  refine Finset.mem_image.mpr ⟨gridLabel k x, ?_, ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩)
  · simp [x, hpage, smul_smul]

private theorem placed_width_of_corners_subset (n : ℕ) (page : Option Bool)
    (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty)
    (hc : coordinateCubeCorners ι 1 ⊆ S.image (gridPlacement page))
    (hs : ∀ s ∈ S, gridPlacement page s ∈ coordinateCube ι 1) :
    meanWidth (S.image (gridPlacement page)) (hS.image _) = innerCubeWidth ι := by
  classical
  have ht : ((S.image (gridPlacement page)) : Set _) ⊆
      convexHull ℝ (coordinateCubeCorners ι 1 : Set (EuclideanSpace ℝ ι)) := by
    rw [convexHull_coordinateCubeCorners (by norm_num : 0 ≤ (1 : ℝ))]
    intro x hx
    obtain ⟨s, h, rfl⟩ := Finset.mem_image.mp hx
    exact hs s h
  have he := meanWidth_union_of_subset_convexHull (coordinateCubeCorners_nonempty ι 1) ht
  convert! he using 1
  congr 1
  have eq := (Finset.union_eq_right.mpr hc).symm
  convert! eq using 1
  congr! 3

private theorem meanWidth_grid_subset (n : ℕ) (page : Option Bool) (k : Bool)
    (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty)
    (hcorner : cornerLabels ι n k ⊆ S) (hgrid : S ⊆ gridLabels ι n k) :
    meanWidth (S.image (gridPlacement page)) (hS.image _) =
      if page = none ∨ page = some k then innerCubeWidth ι else 0 := by
  split
  next h =>
    exact placed_width_of_corners_subset ι n page S hS
      ((corners_subset_placed ι n h).trans (Finset.image_mono _ hcorner))
      (fun _ hs ↦ gridPlacement_grid_mem ι n page k (hgrid hs))
  next h =>
    have he : S.image (gridPlacement page) = {0} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      have hz : ∀ s ∈ S, gridPlacement page s = 0 := by
        intro s hs
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hgrid hs)
        simp [h]
      obtain ⟨s, hs⟩ := hS
      refine ⟨Finset.mem_image.mpr ⟨s, hs, hz s hs⟩, ?_⟩
      intro y hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
      exact hz t ht
    simp [he, meanWidth, support]

theorem meanWidth_gridLabels (n : ℕ) (page : Option Bool) (k : Bool) :
    meanWidth ((gridLabels ι n k).image (gridPlacement page)) ((gridLabels_nonempty ι n k).image _) =
      if page = none ∨ page = some k then innerCubeWidth ι else 0 :=
  meanWidth_grid_subset ι n page k _ (gridLabels_nonempty ι n k) (cornerLabels_subset_gridLabels ι n k) Finset.Subset.rfl

theorem meanWidth_cornerLabels (n : ℕ) (page : Option Bool) (k : Bool) :
    meanWidth ((cornerLabels ι n k).image (gridPlacement page)) ((cornerLabels_nonempty ι n k).image _) =
      if page = none ∨ page = some k then innerCubeWidth ι else 0 :=
  meanWidth_grid_subset ι n page k _ (cornerLabels_nonempty ι n k) Finset.Subset.rfl (cornerLabels_subset_gridLabels ι n k)

theorem meanWidth_gridLabels_union (n : ℕ) (page : Option Bool) :
    meanWidth ((gridLabels ι n false ∪ gridLabels ι n true).image (gridPlacement page))
      (((gridLabels_nonempty ι n false).mono Finset.subset_union_left).image _) = innerCubeWidth ι := by
  refine placed_width_of_corners_subset ι n page (gridLabels ι n false ∪ gridLabels ι n true) ((gridLabels_nonempty ι n false).mono Finset.subset_union_left) ?_ ?_
  · obtain ⟨k, hk⟩ : ∃ k, page = none ∨ page = some k := by cases page <;> simp
    apply (corners_subset_placed ι n hk).trans
    apply Finset.image_mono
    apply (cornerLabels_subset_gridLabels ι n k).trans
    cases k
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  · intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact gridPlacement_grid_mem ι n page false h
    · exact gridPlacement_grid_mem ι n page true h

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridLabelSets
section
/-! # The occupied labels for the private and joint doubled-grid tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical

section

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Every doubled grid in positive dimension has a private noncentral site. -/
instance noncentralGrid_nonempty [Nonempty ι] : Nonempty (NoncentralGrid ι n) := by
  let z : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hz : z ∈ coordinateCubeCorners ι 1 :=
    mem_coordinateCubeCorners_iff.mpr (fun _ ↦ Or.inr rfl)
  refine ⟨⟨⟨(2 : ℝ) • z, double_corner_mem_cubeGrid n hz⟩, ?_⟩⟩
  intro h
  have := congrArg (fun x : EuclideanSpace ℝ ι ↦ x (Classical.arbitrary ι)) h
  norm_num [PiLp.smul_apply, z] at this

@[simp] theorem gridPlacement_center (page : Option Bool) :
    gridPlacement (n := n) (ι := ι) page gridCenter = 0 := rfl

@[simp] theorem gridPlacement_left (page : Option Bool) (b : NoncentralGrid ι n) :
    gridPlacement page (.inl (.inr (.inl b)) : DoubledGridSite ι n) =
      if page = none ∨ page = some false then (1 / 2 : ℝ) • (b.val : EuclideanSpace ℝ ι) else 0 := rfl

@[simp] theorem gridPlacement_right (page : Option Bool) (c : NoncentralGrid ι n) :
    gridPlacement page (.inl (.inr (.inr c)) : DoubledGridSite ι n) =
      if page = none ∨ page = some true then (1 / 2 : ℝ) • (c.val : EuclideanSpace ℝ ι) else 0 := rfl

@[simp] theorem gridPlacement_aux (page : Option Bool) (z : coordinateCubeCorners ι 1) :
    gridPlacement (n := n) page (.inr z) = if page = none then z.val else 0 := rfl

theorem mem_gridLabels_false_iff {s : DoubledGridSite ι n} :
    s ∈ gridLabels ι n false ↔ s = gridCenter ∨ ∃ b : NoncentralGrid ι n, s = .inl (.inr (.inl b)) := by
  simp only [gridLabels, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : (x : EuclideanSpace ℝ ι) = 0
    · exact Or.inl (by simp [gridLabel, hx])
    · exact Or.inr ⟨⟨x, hx⟩, by simp [gridLabel, hx]⟩
  · rintro (rfl | ⟨b, rfl⟩)
    · exact ⟨⟨0, zero_mem_cubeGrid ι n⟩, by simp [gridLabel]⟩
    · exact ⟨b.val, by simp [gridLabel, b.property]⟩

theorem mem_gridLabels_true_iff {s : DoubledGridSite ι n} :
    s ∈ gridLabels ι n true ↔ s = gridCenter ∨ ∃ c : NoncentralGrid ι n, s = .inl (.inr (.inr c)) := by
  simp only [gridLabels, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : (x : EuclideanSpace ℝ ι) = 0
    · exact Or.inl (by simp [gridLabel, hx])
    · exact Or.inr ⟨⟨x, hx⟩, by simp [gridLabel, hx]⟩
  · rintro (rfl | ⟨c, rfl⟩)
    · exact ⟨⟨0, zero_mem_cubeGrid ι n⟩, by simp [gridLabel]⟩
    · exact ⟨c.val, by simp [gridLabel, c.property]⟩

theorem mem_gridLabels_union_iff {s : DoubledGridSite ι n} :
    s ∈ gridLabels ι n false ∪ gridLabels ι n true ↔ ∃ t, s = .inl t := by
  rw [Finset.mem_union, mem_gridLabels_false_iff, mem_gridLabels_true_iff]
  rcases s with ((⟨⟩ | (b | c)) | o) <;> simp [gridCenter]

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.DoubledGridPrices
section
/-! # The diagonal prices in the finite doubled-grid construction

The inputs are the diagonal evaluations of the price selected by the doubling
theorem, after placement in a metric space preserving its wire distances. The
three old prices are written as the widths of their Euclidean placements. From
the private and joint equalities we compute the price of the fixed number of
corners and centers in every grid.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

section

/-- The diagonal consequences of doubling at `λ = 1`, for the three concrete
placements on the grids. Local distances are the binary wire prices. -/
structure DoubledGridPrices (ι : Type*) [Fintype ι] (X : ℕ → Type*) [∀ n, MetricSpace (X n)] where
  place : ∀ n, DoubledGridSite ι n → X n
  diagonal : ∀ n, Finset (X n) → ℝ
  wire : ∀ n x y, diagonal n {x, y} = dist x y
  mono : ∀ n ⦃S T⦄, S.Nonempty → S ⊆ T → diagonal n S ≤ diagonal n T
  submod : ∀ n, IntersectingSubmodular (diagonal n)
  upper : ∀ n (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty),
    diagonal n (S.image (place n)) ≤ sumPlacedDiagonal S hS
  private_eq : ∀ n k (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty), S ⊆ gridLabels ι n k →
    diagonal n (S.image (place n)) = sumPlacedDiagonal S hS
  joint_eq : ∀ n, let S := gridLabels ι n false ∪ gridLabels ι n true
    diagonal n (S.image (place n)) = sumPlacedDiagonal S ((gridLabels_nonempty ι n false).mono Finset.subset_union_left)

namespace DoubledGridPrices

variable {ι : Type*} [Fintype ι] {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    (P : DoubledGridPrices ι X)

/-- Realize the two finite, privately doubled grids and their auxiliary midpoints. -/
def family : DoubledGridFamily ι (fun n ↦ P.place n gridCenter) :=
  doubledGridFamilyOfWires P.place (by
    intro n s t
    have h := P.upper n {s,t} (Finset.insert_nonempty ..)
    simpa only [Finset.image_insert, Finset.image_singleton, P.wire, sumPlacedDiagonal_pair] using h)
    (by
      intro n k x y
      have hsub : {gridLabel k x, gridLabel k y} ⊆ gridLabels ι n k := by
        apply Finset.insert_subset_iff.mpr
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      have h := P.private_eq n k _ (Finset.insert_nonempty ..) hsub
      simpa only [Finset.image_insert, Finset.image_singleton, P.wire, sumPlacedDiagonal_pair] using h)

theorem image_gridLabels (n : ℕ) (k : Bool) :
    (gridLabels ι n k).image (P.place n) = P.family.gridSites n k := by
  simp only [gridLabels, Finset.image_image, DoubledGridFamily.gridSites]
  rfl

theorem image_cornerLabels (n : ℕ) (k : Bool) :
    (cornerLabels ι n k).image (P.place n) = P.family.cornerSites n k := by
  simp only [cornerLabels, Finset.image_insert, Finset.image_image, DoubledGridFamily.cornerSites]
  rfl

/-- Each full private grid has twice the original cube price. -/
theorem grid_price (n : ℕ) (k : Bool) : P.diagonal n (P.family.gridSites n k) = 2 * innerCubeWidth ι := by
  rw [← P.image_gridLabels, P.private_eq n k _ (gridLabels_nonempty ι n k) Finset.Subset.rfl]
  cases k <;> simp [sumPlacedDiagonal, meanWidth_gridLabels] <;> ring

/-- The price of each private grid is attained on its center and corners. -/
theorem corner_price (n : ℕ) (k : Bool) : P.diagonal n (P.family.cornerSites n k) = 2 * innerCubeWidth ι := by
  rw [← P.image_cornerLabels, P.private_eq n k _ (cornerLabels_nonempty ι n k) (cornerLabels_subset_gridLabels ι n k)]
  cases k <;> simp [sumPlacedDiagonal, meanWidth_cornerLabels] <;> ring

/-- The doubled price of all grid indices is the sum of three full cube widths. -/
theorem grid_union_price (n : ℕ) :
    P.diagonal n (P.family.gridSites n false ∪ P.family.gridSites n true) = 3 * innerCubeWidth ι := by
  have h := P.joint_eq n
  simp only [Finset.image_union, P.image_gridLabels] at h
  rw [h, sumPlacedDiagonal, meanWidth_gridLabels_union, meanWidth_gridLabels_union, meanWidth_gridLabels_union]
  ring

/-- The mixed price is already attained by the two finite sets of corners and the shared center,
with the same number of labels for every mesh. -/
theorem corner_union_price (n : ℕ) :
    P.diagonal n (P.family.cornerSites n false ∪ P.family.cornerSites n true) = 3 * innerCubeWidth ι := by
  rw [← P.family.grid_union_price_eq_corner_union_price n (P.diagonal n) (P.submod n) (P.mono n)
    (fun k ↦ (P.corner_price n k).trans (P.grid_price n k).symm)]
  exact P.grid_union_price n

end DoubledGridPrices
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridDiagonalFormat
section
/-! # The diagonal classes on the two grids used in doubling -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

section

open SiteTensor SiteTensor.BookFactors PermutationStretch

variable (F : Type*) [Field F]

private theorem grouped_support_of_range {A J : Type} [Fintype A] [Fintype J]
    (σ : A → J) (hσ : Function.Injective σ) (S : Finset J) (hS : ∀ j, j ∈ S ↔ ∃ a, j = σ a) :
    ofRaw ((Raw.diagonal S F (Fin 2)).group Subtype.val) =
      ofRaw ((Raw.diagonal A F (Fin 2)).group σ) := by
  let f (a : A) : S := ⟨σ a, (hS _).2 ⟨a, rfl⟩⟩
  let e := Equiv.ofBijective f ⟨fun _ _ h ↦ hσ (congrArg Subtype.val h), by
    intro ⟨j, hj⟩
    obtain ⟨a, rfl⟩ := (hS j).1 hj
    exact ⟨a, rfl⟩⟩
  exact ofRaw_eq_iff.mpr (Raw.grouped_diagonal_reindex F (Fin 2) e Subtype.val)

variable (ι : Type) [Fintype ι] (n : ℕ)

/-- The joint grid labels are precisely the book sites. Auxiliary sites have scalar slots. -/
theorem ofRaw_gridLabels_union_diagonal :
    ofRaw ((Raw.diagonal ↥(gridLabels ι n false ∪ gridLabels ι n true) F (Fin 2)).group Subtype.val) =
      classOfProduct (jointDiagonal F (NoncentralGrid ι n) (NoncentralGrid ι n) (coordinateCubeCorners ι 1)) := by
  apply (grouped_support_of_range F Sum.inl Sum.inl_injective _ (fun _ ↦ mem_gridLabels_union_iff)).trans
  apply (ofRaw_eq_iff.mpr (Raw.group_inl_equivalent _ _)).trans
  exact ofRaw_eq_iff.mpr ⟨Raw.withTrivial_restricts _ bookRaw_diagAll_equivalent.2,
    Raw.withTrivial_restricts _ bookRaw_diagAll_equivalent.1⟩

private def leftIndex {B C O : Type} : Unit ⊕ B → BookSite B C ⊕ O
  | .inl u => .inl (.inl u)
  | .inr b => .inl (.inr (.inl b))

private theorem leftIndex_injective {B C O : Type} : Function.Injective (@leftIndex B C O) := by
  rintro (u | b) (v | d) h <;> simp_all [leftIndex]

private theorem ofRaw_leftIndex_diagonal {B C O : Type} [Fintype B] [Fintype C] [Fintype O] :
    ofRaw ((Raw.diagonal (Unit ⊕ B) F (Fin 2)).group (@leftIndex B C O)) =
      classOfProduct ((privateDiagonal F B).left O C) := by
  let σ := @leftIndex B C O
  let T := (Raw.diagonal (Unit ⊕ B) F (Fin 2)).group σ
  let U := Raw.withTrivial O (bookRaw (placeB C (privateDiagonal F B).coeff))
  let e (i : BookSite B C ⊕ O) : T.Leg i ≃ U.Leg i := by
    rcases i with ((u | (b | c)) | o)
    · exact fiberAtEquiv σ (fun _ ↦ Fin 2) (.inl u) (fun _ h ↦ leftIndex_injective h)
    · exact fiberAtEquiv σ (fun _ ↦ Fin 2) (.inr b) (fun _ h ↦ leftIndex_injective h)
    · exact fiberEmptyEquiv σ (fun _ ↦ Fin 2) _ (by rintro (_ | _) <;> simp [σ, leftIndex])
    · exact fiberEmptyEquiv σ (fun _ ↦ Fin 2) _ (by rintro (_ | _) <;> simp [σ, leftIndex])
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  let z (i : Unit ⊕ B) : Fin 2 := x (σ i) ⟨i, rfl⟩
  change (Raw.diagonal (Unit ⊕ B) F (Fin 2)).coeff z = diagonalCoeff (z (.inl ())) (fun b ↦ z (.inr b))
  rw [Raw.diagonal_coeff_at (.inl ()), diagonalCoeff]
  have hiff : (∀ i, z i = z (.inl ())) ↔ ∀ b, z (.inr b) = z (.inl ()) := by
    constructor
    · exact fun h b ↦ h (.inr b)
    · rintro h (⟨⟩ | b)
      · rfl
      · exact h b
  by_cases h : ∀ b, z (.inr b) = z (.inl ())
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun ht ↦ h (hiff.mp ht)), ite_eq_right h]

/-- The left grid labels are the common center and the sites of the first private diagonal. -/
theorem ofRaw_gridLabels_false_diagonal :
    ofRaw ((Raw.diagonal (gridLabels ι n false) F (Fin 2)).group Subtype.val) =
      classOfProduct ((privateDiagonal F (NoncentralGrid ι n)).left (coordinateCubeCorners ι 1)
        (NoncentralGrid ι n)) := by
  apply (grouped_support_of_range F leftIndex leftIndex_injective _ ?_).trans (ofRaw_leftIndex_diagonal F)
  intro j
  rw [mem_gridLabels_false_iff]
  constructor
  · rintro (rfl | ⟨b, rfl⟩)
    · exact ⟨.inl (), rfl⟩
    · exact ⟨.inr b, rfl⟩
  · rintro ⟨(⟨⟩ | b), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, rfl⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.Fermion.FermionCrossing
section
/-! # From the integral field identity to the shifted crossing over every field -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace Fermion

open Filter
open scoped Topology

/-- The two integral channels give the finite crossing in every characteristic. -/
theorem crossing_of_truncated (h : TruncatedIdentity) (H E : ℕ) (s : ℤ)
    (K : Type*) [Field K] :
    Nonempty (ShiftedCrossing.Factorization K (Fintype.card (Label H)) (states E).card
      ((H+1)^3 * (states (E+H+2*s)).card) ((H+1)^3 * (states (E+H-2*s)).card)) := by
  obtain ⟨B, hB⟩ := pairing_left_inverse H
  rw [card_label]
  refine finite_factorization (coefficientIdentity_of_truncated h) ?_ H E s B hB K
  intro i j hij
  simp [pairing, stateMinor, Ne.symm hij]

/-- The two shifted square-root rates follow from the field identity and the
computed asymptotic number of states below each energy. -/
theorem asymptoticFactorizations_of_truncated (h : TruncatedIdentity) (K : Type*) [Field K] :
    ShiftedCrossing.AsymptoticFactorizations K := by
  intro t u δ ht hu hlo hhi
  obtain ⟨H, E, s, hpos, hx, hy, hp, hm⟩ := exists_scaled_dimensions t u δ ht hu hlo hhi
  let rp (n : ℕ) := (H n+1)^3 * (states ((E n : ℤ)+H n+2*s n)).card
  let rm (n : ℕ) := (H n+1)^3 * (states ((E n : ℤ)+H n-2*s n)).card
  refine ⟨fun n ↦ Fintype.card (Label (H n)), fun n ↦ (states (E n)).card, rp, rm,
    fun n ↦ Real.logb 2 (rp n) / n, fun n ↦ Real.logb 2 (rm n) / n, ?_, hx, hy,
    Eventually.of_forall (fun _ ↦ ⟨le_rfl, le_rfl⟩), hp, hm⟩
  filter_upwards [hpos] with n hn
  exact ⟨hn.1, hn.2, crossing_of_truncated h _ _ _ _⟩

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SiteTensor.FiniteIntervalPoint
section
/-!
# An interval point preserving every old tensor evaluation

For an arbitrary field, a point in the spectrum on a finite party set extends
to one more party with prescribed distances to two old sites. The specified
nonnegative distances may be any two numbers whose sum is the old distance.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped NNReal
noncomputable section
namespace SiteTensor

variable {I : Type} {K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- The normalized spectral point on the enlarged site set preserves all old
tensor prices and realizes the prescribed split of a binary wire's price. -/
theorem exists_spectral_interval_point
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))
    (a b : I) (la lb : ℝ) (ha : 0 ≤ la) (hb : 0 ≤ lb)
    (hs : la + lb = rawWireDistance φ 1 a b) :
    ∃ ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Option I) K → _ → Prop),
      (∀ T : Raw.{0} I K, rawLogPrice ψ 1 (T.group some) = rawLogPrice φ 1 T) ∧
      rawWireDistance ψ 1 none (some a) = la ∧ rawWireDistance ψ 1 none (some b) = lb := by
  obtain ⟨ψ, hψ, hA, hB⟩ := spectral_interval_of_wire_bounds φ
    (intervalWire K a) (intervalWire K b) la lb ha hb
    (fun m n ↦ by rw [hs]; exact contractionPrice_intervalWires_le φ a b m n)
    (fun m ↦ by rw [hs, contractionPrice_intervalWires_equal])
  exact ⟨ψ, group_some_logPrice_of_old_logPoint φ ψ hψ,
    (logPoint_intervalWire_eq ψ a).symm.trans hA, (logPoint_intervalWire_eq ψ b).symm.trans hB⟩

/-- Midpoint form of finite spectral interpolation, also for coinciding endpoints. -/
theorem exists_midpoint_spectral_point
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (a b : I) :
    ∃ ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Option I) K → _ → Prop),
      (∀ T : Raw.{0} I K, rawLogPrice ψ 1 (T.group some) = rawLogPrice φ 1 T) ∧
      rawWireDistance ψ 1 none (some a) = rawWireDistance φ 1 a b / 2 ∧
      rawWireDistance ψ 1 none (some b) = rawWireDistance φ 1 a b / 2 := by
  have h : 0 ≤ rawWireDistance φ 1 a b := rawLogPrice_nonneg φ zero_le_one _
  exact exists_spectral_interval_point φ a b _ _ (by positivity) (by positivity) (by ring)

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SpectralAxisComparison
section
/-!
# The missing-flat witness for a normalized spectral point

The finite point is a semiring homomorphism monotone for actual tensor restriction.
The CAT(0) extension retains every old tensor price. Its distance on a binary
wire is consequently the logarithm of the original homomorphism's value, and
the price of the entire crossing is the sum of its diameter distances.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section
namespace Crossing

open SiteTensor HyperbolicObstruction

variable {F X : Type*} [Field F] [MetricSpace X]

private theorem diagonal_coeff_ne_zero {I : Type} [Fintype I] [Nonempty I] :
    (Raw.diagonal I F (Fin 2)).coeff ≠ 0 := by
  intro h
  let i : I := Classical.choice inferInstance
  have hh := congrFun h (fun _ => (0 : Fin 2))
  change (Raw.diagonal I F (Fin 2)).coeff (fun _ => (0 : Fin 2)) = (0 : F) at hh
  rw [Raw.diagonal_coeff_at i] at hh
  simp at hh

/-- The wire distance in a price-preserving extension agrees with the
original normalized point's log price on the two sites. -/
theorem dist_eq_wire_price {I : Type} [Fintype I] [Nonempty I]
    (φ : normalizedSpectrum (fun a b : TensorClass.{0} I F => a ≤ b))
    (P : SpectralPlacementPrices F X) (y : I → X)
    (hold : ∀ T : Raw.{0} I F, T.coeff ≠ 0 → P.price T y = Real.logb 2 (φ.val (ofRaw T) : ℝ))
    (e : Wire I) :
    dist (y e.left) (y e.right) = Real.logb 2
      (φ.val (ofRaw (({e with width := 1} : Wire I).raw F)) : ℝ) := by
  let σ : Fin 2 → I := ![e.left, e.right]
  let B := Raw.diagonal (Fin 2) F (Fin 2)
  calc
    dist (y e.left) (y e.right) = P.price B (y ∘ σ) := by
      simpa only [σ, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, B] using (P.wire (y ∘ σ)).symm
    _ = P.price (B.group σ) y := P.group B σ y
    _ = Real.logb 2 (φ.val (ofRaw (B.group σ)) : ℝ) :=
      hold _ ((B.group_ne_zero_iff _).2 diagonal_coeff_ne_zero)
    _ = _ := by rw [Wire.ofRaw_binary_eq_group_diagonal]

/-- The strict spectral inequality used in the missing-flat branch,
specialized to the actual tensor semiring on the marked Euclidean sites.
The realization hypothesis is precisely the extension of this finite
point into a CAT(0) space while retaining its old prices. -/
theorem exists_strict_wire_of_missing_flat {D : ℕ} (hD : 0 < D)
    (φ : normalizedSpectrum (fun a b : TensorClass.{0} (AxisSite D) F => a ≤ b))
    (P : SpectralPlacementPrices F X) (hcat : CATZero X) (y : AxisSite D → X)
    (hold : ∀ T : Raw.{0} (AxisSite D) F, T.coeff ≠ 0 →
      P.price T y = Real.logb 2 (φ.val (ofRaw T) : ℝ))
    (hmissing : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin D)))) :
    ∃ e : AxisPair D, Real.logb 2 (φ.val (ofRaw (crossingRaw F D 1)) : ℝ) <
      (2 * D / axisLength e) * Real.logb 2 (φ.val (ofRaw ((axisWire e 1).raw F)) : ℝ) := by
  have hdiag : 0 < P.price (Raw.diagonal _ F (Fin 2)) y := by
    rw [hold _ diagonal_coeff_ne_zero, ofRaw_diagonal_fin_eq_natCast]
    change 0 < Real.logb 2 ((normalizedSpectrum.toRingHom φ) (2 : TensorClass.{0} (AxisSite D) F) : ℝ)
    norm_num [map_ofNat, Real.logb_self_eq_one]
  obtain ⟨e, he⟩ := exists_pair_of_no_spectral_flat P hcat hD y hdiag hmissing
  refine ⟨e, ?_⟩
  rw [logb_crossingRaw_one_eq_sum]
  have hsum : diameterSum y =
      ∑ i, Real.logb 2 (φ.val (ofRaw ((diameterWire i 1).raw F)) : ℝ) :=
    Finset.sum_congr rfl fun i _ => dist_eq_wire_price φ P y hold (diameterWire i 1)
  rw [hsum] at he
  exact he.trans_eq (congrArg ((2 * (D : ℝ) / axisLength e) * ·)
    (dist_eq_wire_price φ P y hold (axisWire e 1)))

end Crossing
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.Wire
section
/-! # Finite spectral wire bounds on a metric spectral space

The four endpoints and the two intermediate points fit into a single finite
placement. Its normalized spectral point measures every pairwise distance at
the same scale, even when some of the six sites coincide.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SpectralPlacementPrices

open SiteTensor

variable {K X : Type*} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)

include P in
/-- A synchronized wire inequality for finite spectral points implies Busemann
convexity of every metric space carrying their placement prices. -/
theorem sectorBusemann_of_rawWireDistance
    (h : ∀ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 6) K → _ → Prop))
      (c : ℝ), 0 ≤ c → ∀ a b a' b' z w : Fin 6, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      let d := rawWireDistance φ c
      d a z = u * d a b → d z b = (1-u) * d a b →
      d a' w = u * d a' b' → d w b' = (1-u) * d a' b' →
      d z w ≤ (1-u) * d a a' + u * d b b') : SectorBusemann X := by
  intro a b a' b' z w u hu hz hw
  let p : Fin 6 → X := ![a,b,a',b',z,w]
  let W := Raw.diagonal (Fin 2) K (Fin 2)
  have wire (i j : Fin 6) : P.price W (p ∘ ![i,j]) = dist (p i) (p j) := P.wire _
  rcases P.zero_or_common_group_price p with hzero | ⟨φ, c, hc, hp⟩
  · have hd (i j : Fin 6) : dist (p i) (p j) = 0 := (wire i j).symm.trans (hzero W ![i,j])
    change dist (p 4) (p 5) ≤ (1-u) * dist (p 0) (p 2) + u * dist (p 1) (p 3)
    simp only [hd, mul_zero, add_zero, le_refl]
  · have hd (i j : Fin 6) : rawWireDistance φ c i j = dist (p i) (p j) :=
      (hp W ![i,j]).symm.trans (wire i j)
    have hh := h φ c hc.le 0 1 2 3 4 5 u hu
    simp only [hd] at hh
    exact hh hz.1 hz.2 hw.1 hw.2

end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- PART OAI.SpectralParts.P31
section


-- MODULE OAI.Fused.B0132x4
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.WireRoot
section
/-! # The identity wire at the root of the relocation tree

Mark one end of a binary wire of width `n`, leaving the other end as the
only background index. Its value at arbitrary placements of the two ends
is exactly `n` times their wire distance.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation.WireNode

variable {K : Type*} [Field K] {J : Type}

/-- Initial node of width `n`, before any exterior splitting. -/
def root (base : J) (n : ℕ) : WireNode K J (2^n) := by
  let W := Raw.diagonal (Fin 2) K (Fin (2^n))
  let i : Fin 2 := 0
  refine ⟨{j : Fin 2 // j ≠ i}, fun j => W.Leg j.1,
    ⟨1, by decide⟩, fun _ => base, markCoeff W i, ?_, 0⟩
  intro hz
  have hW : ofRaw W = 0 := (ofRaw_eq_iff.mpr (marked_group_equivalent W i)).symm.trans
    ((ofRaw_eq_zero_iff _).mpr (funext fun x => congrFun hz (fun k => x ((placeMark Subtype.val i) k) ⟨k, rfl⟩)))
  let label : Fin (2^n) := ⟨0, pow_pos (by decide) _⟩
  have h := congrFun ((ofRaw_eq_zero_iff W).mp hW) (fun _ => label)
  change (Raw.diagonal (Fin 2) K (Fin (2^n))).coeff (fun _ => label) = 0 at h
  simp [Raw.diagonal_coeff_at i] at h

variable [Fintype J] [Nonempty J]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))

/-- The exponent table at the root consists of the pairwise distances times
the wire width, at every choice of the two marked locations. -/
theorem cost_root (c : ℝ) (base : J) (n : ℕ) (p q : J) :
    cost φ c (root base n) p q = n * rawWireDistance φ c p q := by
  let W := Raw.diagonal (Fin 2) K (Fin (2^n))
  let σ : Fin 2 → J := ![p,q]
  have hup : Function.update σ 0 p = σ := Function.update_eq_self_iff.mpr rfl
  have hg := rawLogPrice_update_eq_mark φ c W 0 σ p
  rw [hup] at hg
  let : DecidableEq {j : Fin 2 // j ≠ 0} := fun _ _ => Classical.propDecidable _
  have hb : Function.update (fun _ : {j : Fin 2 // j ≠ 0} => base) ⟨1, by decide⟩ q =
      σ ∘ Subtype.val := by
    funext j
    obtain ⟨j, hj⟩ := j
    fin_cases j
    · exact (hj rfl).elim
    · exact Function.update_self ..
  unfold cost root
  dsimp only
  rw [sub_zero]
  erw [hb, ← hg]
  have : Nonempty (Fin (2^n)) := ⟨⟨0, pow_pos (by decide) _⟩⟩
  rw [rawLogPrice_group_diagonal φ σ c]
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  exact mul_comm _ _

end SiteTensor.Relocation.WireNode

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.WireIndependent
section
/-! # Independent relocation at a wire split node

Applying the one-index inequality successively to its free index and its
second mark bounds the node's cost by the product mean of its four corners.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor.Relocation.WireNode

open Function

variable {K : Type*} [Field K] {J : Type} [Fintype J] [Nonempty J] {Q : ℕ}

/-- The constant inherited wire offset passes unchanged through interpolation. -/
theorem independent (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (hc : 0 ≤ c) (N : WireNode K J Q) (A B : Fin 2 → J) (z w : J)
    (u v : ℝ) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
    (hz₀ : rawWireDistance φ c (A 0) z = u * rawWireDistance φ c (A 0) (A 1))
    (hz₁ : rawWireDistance φ c z (A 1) = (1-u) * rawWireDistance φ c (A 0) (A 1))
    (hw₀ : rawWireDistance φ c (B 0) w = v * rawWireDistance φ c (B 0) (B 1))
    (hw₁ : rawWireDistance φ c w (B 1) = (1-v) * rawWireDistance φ c (B 0) (B 1)) :
    cost φ c N z w ≤ EndpointTable.cost (EndpointTable.independent u v)
      (fun i j ↦ cost φ c N (A i) (B j)) := by
  classical
  let T := marked N.A (Fin Q) N.T
  let site p y := placeMark (update N.site N.other y) p
  have row (p y k : J) : update (site p y) (.inr ()) k = site k y := by
    funext j
    rcases j with j | ⟨⟩
    · exact update_of_ne (by simp) _ _
    · exact update_self ..
  have col (p y k : J) : update (site p y) (.inl N.other) k = site p k := by
    funext j
    rcases j with j | ⟨⟩
    · by_cases hj : j = N.other
      · subst j
        rw [update_self]
        exact (update_self N.other k N.site).symm
      · rw [update_of_ne (fun h ↦ hj (Sum.inl.inj h))]
        change update N.site N.other y j = update N.site N.other k j
        rw [update_of_ne hj, update_of_ne hj]
    · exact update_of_ne (by simp) _ _
  rw [EndpointTable.cost_independent]
  apply independent_relocation_two (cost φ c N) _ _ _ _ _ _ hu
  · intro y
    have h := rawLogPrice_relocate φ c hc T (site z y) (.inr ()) (A 0) z (A 1) u hu
      ((rawWireDistance_symm φ c z (A 0)).trans hz₀) hz₁
    simp only [row] at h
    change rawLogPrice φ c (T.group (site z y)) - N.offset ≤
      (1-u) * (rawLogPrice φ c (T.group (site (A 0) y)) - N.offset) +
      u * (rawLogPrice φ c (T.group (site (A 1) y)) - N.offset)
    linarith only [h]
  · intro p
    have h := rawLogPrice_relocate φ c hc T (site p w) (.inl N.other) (B 0) w (B 1) v hv
      ((rawWireDistance_symm φ c w (B 0)).trans hw₀) hw₁
    simp only [col] at h
    change rawLogPrice φ c (T.group (site p w)) - N.offset ≤
      (1-v) * (rawLogPrice φ c (T.group (site p (B 0))) - N.offset) +
      v * (rawLogPrice φ c (T.group (site p (B 1))) - N.offset)
    linarith only [h]

end SiteTensor.Relocation.WireNode

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0133
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.MovingNode
section
/-! # The normalized log price at an exterior splitting node

The node carries the accumulated price of the exterior wires. This common
amount is subtracted at the interior and at every endpoint of the cube.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

variable {r : ℕ} {J : Type} {K : Type*} {q : Fin r → ℕ}

/-- A nonzero state together with its accumulated exterior wire price. -/
abbrev MovingNode (J : Type) (K : Type*) [Zero K] {r : ℕ} (q : Fin r → ℕ) :=
  {s : MovingTensor J K q // s.T.coeff ≠ 0} × ℝ

/-- Corrected value of an actual moving tensor at a placement. -/
def movingNodePrice [Fintype J] [Nonempty J] [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (scale : ℝ)
    (x : MovingNode J K q) (p : Fin r → J) : ℝ :=
  rawLogPrice φ scale (x.1.val.grouped p) - x.2

/-- Placement supplied by the endpoint choices in a Boolean cube. -/
def cornerAt (a b : Fin r → J) (x : Fin r → Bool) (i : Fin r) : J :=
  if x i then b i else a i

theorem cornerAt_update (a b : Fin r → J) (x : Fin r → Bool) (i : Fin r) (k : Bool) :
    cornerAt a b (Function.update x i k) =
      Function.update (cornerAt a b x) i (if k then b i else a i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [cornerAt]
  · simp [cornerAt, Function.update_of_ne h]

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.MovingTensorStep
section
/-! # One actual tensor step of the many-index relocation tree

At a chosen interior placement, one of the two exterior children retains the
parent price up to the ordinary sum loss. At every endpoint placement the same
child obeys both its unchanged-endpoint bound and its opposite-endpoint bound.
Subtracting the middle exterior wire cost implements the clipping of the table.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped Classical
open Function Real

namespace SiteTensor.Relocation

open Exterior

variable {r : ℕ} {J : Type} {K : Type*} [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))

abbrev value {q : Fin r → ℕ} (scale : ℝ) (s : MovingTensor J K q) (p : Fin r → J) :=
  rawLogPrice φ scale (s.grouped p)

private theorem value_marked {q : Fin r → ℕ} (scale : ℝ) (s : MovingTensor J K q)
    (i : Fin r) (p : Fin r → J) :
    value φ scale s p = rawLogPrice φ scale ((marked (s.backgroundLeg i) _ (s.markedCoeff i)).group
      (placeMark (s.background i p) (p i))) := by
  simp only [value, rawLogPrice, s.ofRaw_grouped_eq_marked i p]

/-- The selected-branch property used in the finite Boolean-cube recursion,
with a real tensor at every node and the accumulated wire cost in its account. -/
theorem moving_selectedSplit {scale : ℝ} (hs : 0 ≤ scale) {n : ℕ} (hn : 0 < n)
    (a b z : Fin r → J) (N : CubeTable r) (i : Fin r)
    (hmid : |CubeTable.midpoint N i| ≤ n * rawWireDistance φ scale (a i) (b i))
    {ε : ℝ} (hε : scale ≤ ε) :
    CubeTable.SelectedSplit
      (fun (x : MovingNode J K (fun _ : Fin r ↦ 2 ^ n)) k ↦
        movingNodePrice φ scale x (cornerAt a b k))
      (fun x ↦ movingNodePrice φ scale x z) ε N i := by
  let d := rawWireDistance φ scale (a i) (b i)
  have hd : 0 ≤ d := rawLogPrice_nonneg φ hs _
  obtain ⟨l, hl, hhi, hlo⟩ := relocation_level_bounds_for_threshold hn hd hmid
  let Q := 2 ^ n
  let L (j : ℕ) := Level Q j
  let hlev (j : ℕ) (hj : j ≤ Q) : Nonempty (Level Q j) := by
    apply Fintype.card_pos_iff.mp
    rw [card_level]
    exact Nat.choose_pos hj
  have hQ : l + 2 ≤ Q := hl
  let : Nonempty (Level Q l) := hlev l (by omega)
  let : Nonempty (Level Q (l+1)) := hlev _ (by omega)
  let : Nonempty (Level Q (l+2)) := hlev _ hQ
  let cost (j : ℕ) := d * logb 2 (Fintype.card (L j))
  have hposcost : cost (l+2) - cost (l+1) ≤ CubeTable.midpoint N i := by
    simpa only [cost, L, card_level, Q, ← mul_sub] using hhi
  have hnegcost : cost l - cost (l+1) ≤ -CubeTable.midpoint N i := by
    simpa only [cost, L, card_level, Q, ← mul_sub] using hlo
  intro x σ _ hbound
  let s := x.1.val
  let T := s.markedCoeff i
  let upper := s.child i (L (l+1)) (a i) (b i)
    (plusCoeff T (create (b := l+1) K) (contract K))
  let lower := s.child i (L (l+1)) (a i) (b i)
    (minusCoeff T (contract (b := l) K) (create K))
  let childState (v : Bool) := if v then lower else upper
  let site (v : Bool) := if v then b i else a i
  have parent (p : Fin r → J) (t : J) :
      value φ scale s (update p i t) = rawLogPrice φ scale
        ((marked (s.backgroundLeg i) _ T).group (placeMark (s.background i p) t)) := by
    rw [value_marked φ scale s i, s.background_update_same, update_self]
  have upperBounds (p : Fin r → J) :
      value φ scale upper (update p i (a i)) ≤ value φ scale s (update p i (a i)) + cost (l+1) ∧
      value φ scale upper (update p i (b i)) ≤ value φ scale s (update p i (b i)) + cost (l+1) ∧
      value φ scale upper (update p i (a i)) ≤ value φ scale s (update p i (b i)) + cost (l+2) := by
    simp only [parent, upper, value, s.grouped_child, update_self, s.background_update_same]
    exact plus_endpoint_prices φ hs T (create (b := l+1) K) (contract K)
      (s.background i p) (a i) (b i)
  have lowerBounds (p : Fin r → J) :
      value φ scale lower (update p i (a i)) ≤ value φ scale s (update p i (a i)) + cost (l+1) ∧
      value φ scale lower (update p i (b i)) ≤ value φ scale s (update p i (b i)) + cost (l+1) ∧
      value φ scale lower (update p i (b i)) ≤ value φ scale s (update p i (a i)) + cost l := by
    simp only [parent, lower, value, s.grouped_child, update_self, s.background_update_same]
    exact minus_endpoint_prices φ hs T (contract (b := l) K) (create K)
      (s.background i p) (a i) (b i)
  have endpoints (v : Bool) (p : Fin r → J) (k : Bool) :
      value φ scale (childState v) (update p i (site k)) ≤ value φ scale s (update p i (site k)) + cost (l+1) := by
    cases v <;> cases k
    · exact (upperBounds p).1
    · exact (upperBounds p).2.1
    · exact (lowerBounds p).1
    · exact (lowerBounds p).2.1
  have opposite (v : Bool) (p : Fin r → J) :
      value φ scale (childState v) (update p i (site v)) ≤
        value φ scale s (update p i (site (!v))) + cost (l+1) +
          (if v then -CubeTable.midpoint N i else CubeTable.midpoint N i) := by
    cases v
    · change value φ scale upper (update p i (a i)) ≤
        value φ scale s (update p i (b i)) + cost (l+1) + CubeTable.midpoint N i
      linarith only [(upperBounds p).2.2, hposcost]
    · change value φ scale lower (update p i (b i)) ≤
        value φ scale s (update p i (a i)) + cost (l+1) + -CubeTable.midpoint N i
      linarith only [(lowerBounds p).2.2, hnegcost]
  have hsel := select_split (b := l) φ hs T (s.marked_ne_zero i x.1.property) (s.background i z)
    (z i) (a i) (b i)
  have hw : rawLogPrice φ scale (wire K (Level (2^n) (l+1)) (a i) (b i)) = cost (l+1) :=
    rawLogPrice_group_diagonal φ ![a i,b i] scale
  have winner : ∃ v : Bool, (childState v).T.coeff ≠ 0 ∧
      value φ scale s z + cost (l+1) ≤ value φ scale (childState v) z + scale := by
    rcases hsel with ⟨hnz, hb⟩ | ⟨hnz, hb⟩
    · refine ⟨false, hnz, ?_⟩
      simpa only [childState, Bool.false_eq_true, ite_false, upper, value_marked φ scale s i z,
        value, s.grouped_child, ← hw] using hb
    · refine ⟨true, hnz, ?_⟩
      simpa only [childState, ite_true, lower, value_marked φ scale s i z,
        value, s.grouped_child, ← hw] using hb
  obtain ⟨v, hnz, hv⟩ := winner
  let y : MovingNode J K (fun _ : Fin r ↦ 2^n) := (⟨childState v, hnz⟩, x.2 + cost (l+1))
  refine ⟨y, v, ?_, ?_⟩
  · change value φ scale s z - x.2 ≤ value φ scale (childState v) z - (x.2 + cost (l+1)) + ε
    linarith
  · intro k
    let p := cornerAt a b k
    have hp : update p i (site (k i)) = p := update_eq_self ..
    have h₁ := endpoints v p (k i)
    rw [hp] at h₁
    have hold := hbound k
    change value φ scale s p - x.2 ≤ N k + σ at hold
    change value φ scale (childState v) p - (x.2 + cost (l+1)) ≤ CubeTable.child N i v k + (σ+ε)
    have he : 0 ≤ ε := hs.trans hε
    simp only [CubeTable.child]
    split <;> rename_i hk
    · rw [← min_add_add_right]
      apply le_min
      · linarith
      · have h₂ := opposite v p
        rw [← hk, hp] at h₂
        have hm := hbound (update k i (!v))
        change value φ scale s (cornerAt a b (update k i (!v))) - x.2 ≤ N (update k i (!v)) + σ at hm
        rw [cornerAt_update] at hm
        change value φ scale s (update p i (site (!v))) - x.2 ≤ _ at hm
        rw [hk] at h₂
        linarith
    · linarith

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.MovingIndependent
section
/-! # The product endpoint bound for actual exterior splitting nodes

Updating one movable slot leaves all fixed auxiliary sites in place. The
single-index wire inequality therefore applies in every background placement.
Successive relocation gives the product law; its total mass one preserves
the offset for all auxiliary wires.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
section

theorem CubeTable.IsCoupling.cost_sub_const {r : ℕ} {π : CubeTable r} {t : Fin r → ℝ}
    (h : CubeTable.IsCoupling π t) (N : CubeTable r) (C : ℝ) :
    CubeTable.cost π (fun e => N e - C) = CubeTable.cost π N - C := by
  simp only [CubeTable.cost, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h.total, one_mul]

namespace SiteTensor.Relocation
variable {r : ℕ} {q : Fin r → ℕ} {J : Type} {K : Type*}

theorem MovingTensor.placement_update (s : MovingTensor J K q) (p : Fin r → J) (i : Fin r) (v : J) :
    s.placement (Function.update p i v) = Function.update (s.placement p) (s.mark i) v := by
  funext k
  by_cases hk : k = s.mark i
  · subst k
    simp
  · rw [Function.update_of_ne hk]
    exact congrFun (s.background_update_same i p v) ⟨k,hk⟩

variable [Fintype J] [Nonempty J] [Field K]

/-- Every actual tensor node, with all auxiliary indices fixed, satisfies the
product Bernoulli endpoint estimate. -/
theorem MovingTensor.rawLogPrice_independent (s : MovingTensor J K q)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (hc : 0 ≤ c) (a b z : Fin r → J) (t : Fin r → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i)) :
    rawLogPrice φ c (s.grouped z) ≤ CubeTable.cost (CubeTable.independent t)
      (fun e => rawLogPrice φ c (s.grouped (fun i => if e i then b i else a i))) := by
  apply independent_relocation_cube (fun p => rawLogPrice φ c (s.grouped p)) a b z t ht
  intro i p
  simpa only [MovingTensor.grouped, s.placement_update] using
    rawLogPrice_relocate φ c hc s.T (s.placement p) (s.mark i) (a i) (z i) (b i)
      (t i) (ht i) (hza i) (hzb i)

/-- The product endpoint bound holds for prices corrected by the actual node's
accumulated exterior-wire costs. -/
theorem movingNodePrice_independent (x : MovingNode J K q)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (hc : 0 ≤ c) (a b z : Fin r → J) (t : Fin r → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i)) :
    movingNodePrice φ c x z ≤ CubeTable.cost (CubeTable.independent t)
      (fun e => movingNodePrice φ c x (cornerAt a b e)) := by
  unfold movingNodePrice
  rw [(CubeTable.independent_isCoupling ht).cost_sub_const]
  exact sub_le_sub_right (x.1.val.rawLogPrice_independent φ c hc a b z t ht hza hzb) _

end SiteTensor.Relocation
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.Joint
section
/-! # Joint convexity of arbitrary placed tensors

Pad the local bases to a common dyadic size, which preserves the tensor's
restriction class at every placement. The marks of every tensor power then
have the same dimension in the exterior splitting argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open Filter
open scoped Topology Classical

namespace SiteTensor

open Relocation

variable {J : Type} [Fintype J] [Nonempty J] {K : Type*} [Field K] {r : ℕ}

private def dyadicRoot (T : Raw.{0} (Fin r) K) (hT : T.coeff ≠ 0) (k : ℕ)
    (hcard : ∀ i, Fintype.card (T.Leg i) = 2 ^ k) (n : ℕ) :
    MovingNode J K (fun _ : Fin r => 2 ^ (k*n)) := by
  let R := MovingTensor.ofRaw (J := J) (q := fun _ : Fin r => 2 ^ (k*n)) (T.powerTensor n)
    (fun i => Fintype.equivFinOfCardEq (by
      change Fintype.card (Fin n → T.Leg i) = 2 ^ (k*n)
      simp [hcard, pow_mul]))
  exact (⟨R, T.powerTensor_ne_zero hT n⟩, 0)

private theorem dyadic_admissible
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c)
    (T : Raw.{0} (Fin r) K) (k : ℕ) (hcard : ∀ i, Fintype.card (T.Leg i) = 2^k)
    (a b : Fin r → J) : CubeTable.AdmissibleGaps (fun i => k * rawWireDistance φ c (a i) (b i))
      (fun x => rawLogPrice φ c (T.group (cornerAt a b x))) := by
  apply CubeTable.admissibleGaps_of_transport
  intro i x
  let p := Function.update (cornerAt a b x) i (a i)
  let v := Function.update (cornerAt a b x) i (b i)
  have h := rawLogPrice_transport φ c hc T p v
  have hsum : (∑ j, rawWireDistance φ c (p j) (v j) * Real.logb 2 (Fintype.card (T.Leg j))) =
      k * rawWireDistance φ c (a i) (b i) := by
    rw [Finset.sum_eq_single i]
    · simp [p, v, hcard, Real.logb_pow, mul_comm]
    · intro j _ hji
      simp [p, v, Function.update_of_ne hji, rawWireDistance_self φ c hc]
    · simp
  rw [hsum] at h
  simpa [CubeTable.gap, cornerAt_update, p, v] using h

private theorem dyadic_coupled [NeZero r]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c)
    (T : Raw.{0} (Fin r) K) (hT : T.coeff ≠ 0) (k : ℕ) (hk : 0 < k)
    (hcard : ∀ i, Fintype.card (T.Leg i) = 2^k) (a z b : Fin r → J)
    (t : Fin r → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i))
    (π : CubeTable r) (hπ : CubeTable.IsCoupling π t) :
    rawLogPrice φ c (T.group z) ≤ CubeTable.cost π
      (fun e => rawLogPrice φ c (T.group (cornerAt a b e))) := by
  let M : CubeTable r := fun e => rawLogPrice φ c (T.group (cornerAt a b e))
  let endpoint (n : ℕ) (y : MovingNode J K (fun _ : Fin r => 2^(k*n))) (e : Fin r → Bool) :=
    movingNodePrice φ (c/n) y (cornerAt a b e)
  let inside (n : ℕ) (y : MovingNode J K (fun _ : Fin r => 2^(k*n))) := movingNodePrice φ (c/n) y z
  have hw (n : ℕ) (p q : J) : rawWireDistance φ (c/n) p q = rawWireDistance φ c p q / n := by
    unfold rawWireDistance rawLogPrice
    ring
  have rootPrice (n : ℕ) (hn : 0 < n) (p : Fin r → J) :
      movingNodePrice φ (c/n) (dyadicRoot T hT k hcard n) p = rawLogPrice φ c (T.group p) := by
    change rawLogPrice φ (c/n) ((T.powerTensor n).group p) - 0 = _
    rw [sub_zero, rawLogPrice_group_powerTensor]
    unfold rawLogPrice
    field_simp
  apply CubeTable.manySiteCoupledRelocation endpoint inside (dyadicRoot T hT k hcard) M
    (fun i => k * rawWireDistance φ c (a i) (b i)) (dyadic_admissible φ c hc T k hcard a b)
    ht ?_ ?_ ?_ π hπ
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact ⟨(rootPrice n hn z).ge, fun e => (rootPrice n hn _).le⟩
  · intro ε hε N i hmid
    have hsmall := (tendsto_const_div_atTop_nhds_zero_nat c).eventually_lt_const hε
    filter_upwards [eventually_gt_atTop 0, hsmall] with n hn hsc
    refine moving_selectedSplit φ (by positivity) (Nat.mul_pos hk hn) a b z N i ?_ hsc.le
    rw [hw, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)]
    exact hmid
  · refine .of_forall fun n y => movingNodePrice_independent y φ (c/n) (by positivity) a b z t ht ?_ ?_
    · intro i
      rw [hw, hw, hza, mul_div_assoc]
    · intro i
      rw [hw, hw, hzb, mul_div_assoc]

/-- Proposition 2.5 of the circuit dichotomy paper, at arbitrary finite spectral
points over any field. The coupling has the prescribed marginal at each mark
and the tensor may have arbitrary finite local dimensions. A mark with equal
endpoints is held fixed. -/
theorem rawLogPrice_coupled_relocation
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c)
    (T : Raw.{0} (Fin r) K) (a z b : Fin r → J) (t : Fin r → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i))
    (π : CubeTable r) (hπ : CubeTable.IsCoupling π t) :
    rawLogPrice φ c (T.group z) ≤ CubeTable.cost π
      (fun e => rawLogPrice φ c (T.group (cornerAt a b e))) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have he (x : Fin 0 → Bool) : cornerAt a b x = z := Subsingleton.elim _ _
    simp only [CubeTable.cost, he, ← Finset.sum_mul, hπ.total, one_mul, le_refl]
  let : NeZero r := ⟨hr⟩
  by_cases hT : T.coeff = 0
  · have hzero (p : Fin r → J) : rawLogPrice φ c (T.group p) = 0 :=
      rawLogPrice_zero φ c _ (funext fun x => congrFun hT _)
    simp [hzero, CubeTable.cost]
  obtain ⟨k,hk,U,hcard,hU⟩ := T.exists_dyadic_padding
  have he (p : Fin r → J) : rawLogPrice φ c (T.group p) = rawLogPrice φ c (U.group p) := by
    change c * Real.logb 2 (φ.val _ : ℝ) = _
    have eqClass : ofRaw (T.group p) = ofRaw (U.group p) := ofRaw_eq_iff.mpr
      ⟨Raw.group_restricts p hU.1, Raw.group_restricts p hU.2⟩
    rw [eqClass]
    rfl
  simp only [he]
  exact dyadic_coupled φ c hc U (hU.coeff_ne_zero_iff.mp hT) k hk hcard a z b t ht hza hzb π hπ

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlacedCoupledRelocation
section
/-! # Joint convexity for arbitrary tensors placed in a spectral space

Group all endpoint and intermediate positions at one finite set of labels. A
single normalized point computes the prices of all tensors on these labels,
including the wires which determine their distances.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped Classical
open Set

namespace SpectralPlacementPrices
open SiteTensor Relocation

variable {K X : Type*} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)

/-- Coupled relocation of an arbitrary tensor over a field. The marginals may
differ between marks, and the endpoint choices may be dependent. -/
theorem price_coupled_relocation {r : ℕ} (T : Raw.{0} (Fin r) K) (a z b : Fin r → X)
    (t : Fin r → ℝ) (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    (hza : ∀ i, dist (z i) (a i) = t i * dist (a i) (b i))
    (hzb : ∀ i, dist (z i) (b i) = (1-t i) * dist (a i) (b i))
    (π : CubeTable r) (hπ : CubeTable.IsCoupling π t) :
    P.price T z ≤ CubeTable.cost π (fun x ↦ P.price T (fun i ↦ if x i then b i else a i)) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have hc (x : Fin 0 → Bool) : (fun i ↦ if x i then b i else a i) = z := Subsingleton.elim _ _
    simp only [CubeTable.cost, hc, ← Finset.sum_mul, hπ.total, one_mul, le_rfl]
  let : NeZero r := ⟨hr⟩
  let points (v : Fin r × Fin 3) := ![a v.1, z v.1, b v.1] v.2
  let label (k : Fin 3) (i : Fin r) : Fin r × Fin 3 := (i,k)
  have his (x : Fin r → Bool) : (fun i ↦ if x i then b i else a i) = points ∘ cornerAt (label 0) (label 2) x := by
    funext i
    cases hx : x i <;> simp [cornerAt, hx, points, label]
  change P.price T (points ∘ label 1) ≤ _
  rcases P.zero_or_common_group_price points with hzero | ⟨φ,c,hc,hprice⟩
  · simp only [his, hzero, CubeTable.cost, mul_zero, Finset.sum_const_zero, le_rfl]
  · have hd (p q : Fin r × Fin 3) : rawWireDistance φ c p q = dist (points p) (points q) :=
      (hprice (Raw.diagonal (Fin 2) K (Fin 2)) ![p,q]).symm.trans (P.wire _)
    simp only [his, hprice]
    apply rawLogPrice_coupled_relocation φ c hc.le T (label 0) (label 1) (label 2) t ht _ _ π hπ
    · intro i
      rw [hd, hd]
      exact hza i
    · intro i
      rw [hd, hd]
      exact hzb i

/-- The synchronized endpoint coupling, with an arbitrary finite mark type. -/
theorem price_le_of_common_fraction {I : Type} [Fintype I] (T : Raw.{0} I K) (a z b : I → X)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hza : ∀ i, dist (z i) (a i) = t * dist (a i) (b i))
    (hzb : ∀ i, dist (z i) (b i) = (1-t) * dist (a i) (b i)) :
    P.price T z ≤ (1-t) * P.price T a + t * P.price T b := by
  let e := Fintype.equivFin I
  let V := T.group e
  have he (p : I → X) : P.price T p = P.price V (p ∘ e.symm) := by
    have hp : (p ∘ e.symm) ∘ e = p := by funext i; simp
    simpa only [hp, V] using P.group T e (p ∘ e.symm)
  let M : CubeTable (Fintype.card I) := fun u ↦ P.price V (fun i ↦ if u i then b (e.symm i) else a (e.symm i))
  have h := CubeTable.synchronized_of_forall_couplings (M := M) ht
    (P.price_coupled_relocation V (a ∘ e.symm) (z ∘ e.symm) (b ∘ e.symm) (fun _ ↦ t)
      (fun _ ↦ ht) (fun i ↦ hza (e.symm i)) (fun i ↦ hzb (e.symm i)))
  rw [he z, he a, he b]
  exact h

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.JointConvexity
section
/-! # Joint convexity for a finite family of marked indices

The endpoint law below is specified by its nonnegative masses and its
one-index marginals. This formulation permits any finite type of index names.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped Classical

namespace SpectralPlacementPrices
open SiteTensor Relocation

/-- Joint convexity of placement, in the probability-law form of
Proposition 2.5. A fixed index is represented by equal endpoint positions. -/
theorem joint_convexity {K X : Type*} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)
    {I : Type} [Fintype I] (T : Raw.{0} I K) (a z b : I → X) (t : I → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, dist (z i) (a i) = t i * dist (a i) (b i))
    (hzb : ∀ i, dist (z i) (b i) = (1-t i) * dist (a i) (b i))
    (μ : (I → Bool) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hmarg : ∀ i, (∑ x, if x i then μ x else 0) = t i) :
    P.price T z ≤ ∑ x : I → Bool, μ x * P.price T (fun i => if x i then b i else a i) := by
  let e := Fintype.equivFin I
  let f := e.arrowCongr (Equiv.refl Bool)
  let V := T.group e
  let π : CubeTable (Fintype.card I) := fun v => μ (f.symm v)
  have he (p : I → X) : P.price T p = P.price V (p ∘ e.symm) := by
    simpa [V, Function.comp_def] using P.group T e (p ∘ e.symm)
  have hπ : CubeTable.IsCoupling π (t ∘ e.symm) := by
    refine ⟨fun v => hμ (f.symm v), ?_, ?_⟩
    · exact (f.symm.sum_comp μ).trans hmass
    · intro j
      refine Eq.trans ?_ (hmarg (e.symm j))
      refine Fintype.sum_equiv f.symm _ _ fun x => ?_
      have hx : f.symm x (e.symm j) = x j := by simp [f, Equiv.arrowCongr]
      simp only [hx, π]
  have h := P.price_coupled_relocation V (a ∘ e.symm) (z ∘ e.symm) (b ∘ e.symm) (t ∘ e.symm)
    (fun j => ht (e.symm j)) (fun j => hza (e.symm j)) (fun j => hzb (e.symm j)) π hπ
  rw [he z]
  refine h.trans_eq ?_
  unfold CubeTable.cost
  refine Fintype.sum_equiv f.symm _ _ fun v => ?_
  rw [he]
  apply congrArg (μ (f.symm v) * ·)
  apply congrArg (P.price V)
  funext j
  have hx : f.symm v (e.symm j) = v j := by simp [f, Equiv.arrowCongr]
  simp only [Function.comp_apply, hx]

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ConvexOnPrice
section
/-! # Joint convexity of tensor prices in a normed real spectral space -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor

/-- All placed tensor prices are jointly convex in a normed real vector space
with spectral prices. -/
theorem SpectralPlacementPrices.convexOn_price {K E : Type*} [Field K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : SpectralPlacementPrices K E)
    {I : Type} [Fintype I] (T : Raw.{0} I K) :
    ConvexOn ℝ Set.univ (P.price T) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have heq (u v : E) : a • u + b • v - u = b • (v-u) := by
    rw [show a = 1-b by linarith, sub_smul, one_smul, smul_sub]
    abel
  have heq' (u v : E) : a • u + b • v - v = a • (u-v) := by
    rw [show b = 1-a by linarith, sub_smul, one_smul, smul_sub]
    abel
  have h := P.price_le_of_common_fraction T x (a • x + b • y) y b
    ⟨hb, by linarith⟩ (fun i ↦ by
      rw [dist_eq_norm ((a • x + b • y) i)]
      change ‖a • x i + b • y i - x i‖ = b * dist (x i) (y i)
      rw [heq, norm_smul, Real.norm_of_nonneg hb, ← dist_eq_norm, dist_comm]) (fun i ↦ by
      rw [dist_eq_norm ((a • x + b • y) i)]
      change ‖a • x i + b • y i - y i‖ = (1-b) * dist (x i) (y i)
      rw [heq', norm_smul, Real.norm_of_nonneg ha, ← dist_eq_norm, show 1-b=a by linarith])
  simpa only [smul_eq_mul, show 1-b=a by linarith] using h

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0114x4
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.NormPatch
section
/-! # Finite spectral realizations on an open patch of a normed space -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set Topology

universe w
variable {K V : Type*} [Field K] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Each nonempty finite subset of a patch has the distances, up to positive scale,
of a configuration in a spectral space over the fixed field. Values of the placement
away from the finite subset are unrestricted. -/
def HasFiniteSpectralRealizationsOn (K : Type*) [Field K] {Y : Type*} [MetricSpace Y]
    (U : Set Y) : Prop :=
  ∀ S : Finset Y, S.Nonempty → (S : Set Y) ⊆ U →
    ∃ (X : Type w) (_ : MetricSpace X) (_ : SpectralPlacementPrices K X) (c : ℝ),
      0 < c ∧ ∃ f : Y → X, ∀ p ∈ S, ∀ q ∈ S, dist (f p) (f q) = c * dist p q

/-- A translation followed by uniform shrinking puts any finite configuration in the patch. -/
theorem exists_scaled_configuration_in_open {U : Set V} (hU : U.Nonempty) (ho : IsOpen U)
    (S : Finset V) : ∃ a : V, ∃ s : ℝ, 0 < s ∧ ∀ p ∈ S, a + s • p ∈ U := by
  obtain ⟨a, ha⟩ := hU
  have he : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ p ∈ S, a + s • p ∈ U := by
    apply (Filter.eventually_all_finset S).mpr
    intro p _
    have ht : Tendsto (fun s : ℝ ↦ a + s • p) (𝓝[>] 0) (𝓝 a) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).smul_const p).const_add a
    exact ht (ho.mem_nhds ha)
  obtain ⟨s, hs, hpos⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨a, s, hpos, hs⟩

/-- To realize an arbitrary finite configuration, first move it into the open patch
and multiply the two positive scales. -/
theorem HasFiniteSpectralRealizationsOn.univ_of_open {U : Set V}
    (h : HasFiniteSpectralRealizationsOn.{w} K U) (hne : U.Nonempty) (ho : IsOpen U) :
    HasFiniteSpectralRealizationsOn.{w} K (Set.univ : Set V) := by
  classical
  intro S hS _
  obtain ⟨a, s, hs, hpatch⟩ := exists_scaled_configuration_in_open hne ho S
  let j (p : V) := a + s • p
  have hsub : (↑(S.image j) : Set V) ⊆ U := by
    rintro _ hp
    obtain ⟨p, hmem, rfl⟩ := Finset.mem_image.mp hp
    exact hpatch p hmem
  obtain ⟨X, m, P, c, hc, f, hf⟩ := h (S.image j) (hS.image j) hsub
  refine ⟨X, m, P, c * s, mul_pos hc hs, f ∘ j, ?_⟩
  intro p hp q hq
  rw [Function.comp_apply, Function.comp_apply,
    hf _ (Finset.mem_image_of_mem j hp) _ (Finset.mem_image_of_mem j hq)]
  simp [j, dist_smul₀, Real.norm_of_nonneg hs.le, mul_assoc]

/-- An isometric embedding of the patch into one spectral space realizes every finite
configuration in the patch. -/
theorem HasFiniteSpectralRealizationsOn.of_isometry {X : Type w} [MetricSpace X]
    {Y : Type*} [MetricSpace Y]
    (P : SpectralPlacementPrices K X) {U : Set Y} (f : U → X) (hf : Isometry f) :
    HasFiniteSpectralRealizationsOn.{w} K U := by
  classical
  intro S hS hSU
  obtain ⟨p, hp⟩ := hS
  let j (v : Y) : U := if hv : v ∈ U then ⟨v, hv⟩ else ⟨p, hSU hp⟩
  refine ⟨X, inferInstance, P, 1, zero_lt_one, f ∘ j, ?_⟩
  intro x hx y hy
  simp [hf.dist_eq, j, hSU hx, hSU hy, Subtype.dist_eq]

/-- An ultrafilter on finite subsets makes all the finite realizations compatible.
Each fixed pair of distances agrees exactly after rescaling on a tail. -/
theorem HasFiniteSpectralRealizationsOn.prices {Y : Type*} [MetricSpace Y] [Nonempty Y]
    (h : HasFiniteSpectralRealizationsOn.{w} K (Set.univ : Set Y)) :
    Nonempty (SpectralPlacementPrices K Y) := by
  classical
  let o : Y := Classical.arbitrary Y
  choose X m P c hc f hf using fun S : Finset Y ↦
    h (insert o S) (Finset.insert_nonempty _ _) (Set.subset_univ _)
  let ω := Ultrafilter.of (atTop : Filter (Finset Y))
  refine ⟨SpectralPlacementPrices.blowupFamily P ω c hc f o fun x y ↦ ?_⟩
  apply Tendsto.mono_left _ (Ultrafilter.of_le _)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({x,y} : Finset Y)] with S hS
  rw [hf _ _ (Finset.mem_insert_of_mem (hS (by simp))) _
    (Finset.mem_insert_of_mem (hS (by simp))), mul_div_cancel_left₀ _ (hc S).ne']

/-- The distances of a finite normalized spectral wire metric give a spectral-space
realization on taking the metric quotient of its sites. -/
theorem hasFiniteSpectralRealizationsOn_of_wireMetrics {Y : Type*} [MetricSpace Y] {U : Set Y}
    (h : ∀ S : Finset Y, S.Nonempty → (S : Set Y) ⊆ U →
      ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J)
        (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} J K → _ → Prop))
        (c : ℝ), 0 < c ∧ ∃ f : Y → J, ∀ p ∈ S, ∀ q ∈ S,
          SiteTensor.rawWireDistance φ 1 (f p) (f q) = c * dist p q) :
    HasFiniteSpectralRealizationsOn.{0} K U := by
  intro S hs hsub
  obtain ⟨J, _, _, φ, c, hc, f, hf⟩ := h S hs hsub
  obtain ⟨X, m, P, ι, _, hdist, _⟩ :=
    SiteTensor.exists_metric_price_realization φ 1 zero_le_one
  exact ⟨X, m, P, c, hc, ι ∘ f, fun p hp q hq ↦ (hdist _ _).trans (hf p hp q hq)⟩

/-- A finite metric model in a spectral space inherits global spectral prices over the
same field. The individual placements in the model may be unrelated. -/
theorem spectralPrices_of_finite_scaled_models {X : Type w} [PseudoMetricSpace X]
    {Y : Type*} [MetricSpace Y] [Nonempty Y] (h : ScaledFiniteMetricModel X Y)
    (P : SpectralPlacementPrices K X) : Nonempty (SpectralPlacementPrices K Y) := by
  classical
  apply HasFiniteSpectralRealizationsOn.prices.{w}
  intro S hS _
  obtain ⟨o, ho⟩ := hS
  let e : (↑S : Set Y) ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨c, hc, q, hq⟩ := h (fun i ↦ (e.symm i).val)
  let j (x : Y) : (↑S : Set Y) := if hx : x ∈ S then ⟨x, hx⟩ else ⟨o, ho⟩
  refine ⟨SeparationQuotient X, inferInstance, P.separationQuotient, c, hc,
    fun x ↦ SeparationQuotient.mk (q (e (j x))), ?_⟩
  intro x hx y hy
  simp [SeparationQuotient.dist_mk, hq, j, hx, hy]

/-- Isometric finite metric models give the scale-one case. -/
theorem FiniteMetricModel.spectralPrices {X : Type w} [PseudoMetricSpace X]
    {Y : Type*} [MetricSpace Y] [Nonempty Y] (h : FiniteMetricModel X Y)
    (P : SpectralPlacementPrices K X) : Nonempty (SpectralPlacementPrices K Y) := by
  apply spectralPrices_of_finite_scaled_models _ P
  intro I _ p
  obtain ⟨q, hq⟩ := h p
  exact ⟨1, zero_lt_one, q, by simpa using hq⟩

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SectorTriangleMetric
section
/-! # The metric of a bounded Euclidean sector, including degenerate sectors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Set

/-- All squared distances on the closed parameter triangle agree with the Euclidean
quadratic form determined by the two radial speeds and the equal-radius separation.
This includes the semidefinite case in which some parameter points coincide. -/
theorem sectorMap_triangle_dist_sq {X : Type*} [MetricSpace X]
    (g : IsGeodesic X) (hB : SectorBusemann X) (hX : ScaledSectorNormRigidity X)
    {a b : ℝ → X} {A B c R : ℝ} (hR : 0 < R)
    (ha : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r ∈ Icc 0 R, dist (a r) (b r) = c*r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain (Icc 0 R)) (hq : q ∈ sectorDomain (Icc 0 R)) :
    dist (sectorMap g a b p) (sectorMap g a b q) ^ 2 =
      (p.1-q.1)^2*A^2 + (p.2-q.2)^2*B^2 + (p.1-q.1)*(p.2-q.2)*(A^2+B^2-c^2) := by
  classical
  let H := sectorMap g a b
  let C := sectorDomain (Icc 0 R)
  obtain ⟨N, hN⟩ := sectorMap_triangle_seminorm g hB hR ha hb hsep
  change ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p-q) at hN
  have hfit {I : Type} [Fintype I] (u : I → ℝ × ℝ) :
      ∃ k : ℝ × ℝ, ∃ s : ℝ, 0 < s ∧ ∀ i, k+s • u i ∈ C := by
    obtain ⟨k,s,hs,hk⟩ := exists_scaled_configuration_in_open
      (sectorDomain_Icc_interior_nonempty hR) isOpen_interior (Finset.univ.image u)
    exact ⟨k,s,hs,fun i ↦ interior_subset (hk _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩
  let e : ℝ × ℝ := (1,0)
  let f : ℝ × ℝ := (0,1)
  have he : R • e = (R,0) := by simp [e]
  have hf : R • f = (0,R) := by simp [f]
  have hRe : R • e ∈ C := by
    rw [he]
    exact ⟨hR.le, le_rfl, by simpa using hR.le, by simp⟩
  have hRf : R • f ∈ C := by
    rw [hf]
    exact ⟨le_rfl, hR.le, by simpa using hR.le, by simp⟩
  have h0 : (0 : ℝ × ℝ) ∈ C := ⟨le_rfl, le_rfl, by norm_num, by simpa using hR.le⟩
  have hR' : R ∈ Icc 0 R := ⟨hR.le, le_rfl⟩
  have h0' : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hR.le⟩
  have haxes (r : ℝ) (hr : r ∈ Icc 0 R) : H (r,0) = a r ∧ H (0,r) = b r :=
    sectorMap_axes g hsep hr.1 hr
  have ha0 : H 0 = a 0 := (haxes 0 h0').1
  have hb0 : H 0 = b 0 := (haxes 0 h0').2
  have hA := hN _ hRe _ h0
  rw [sub_zero, map_smul_eq_mul, Real.norm_of_nonneg hR.le, he, (haxes R hR').1,
    ha0, ha R hR' 0 h0', sub_zero, abs_of_pos hR] at hA
  have hB' := hN _ hRf _ h0
  rw [sub_zero, map_smul_eq_mul, Real.norm_of_nonneg hR.le, hf, (haxes R hR').2,
    hb0, hb R hR' 0 h0', sub_zero, abs_of_pos hR] at hB'
  have hc := hN _ hRe _ hRf
  rw [←smul_sub, map_smul_eq_mul, Real.norm_of_nonneg hR.le, he, hf, (haxes R hR').1,
    (haxes R hR').2, hsep R hR', mul_comm c R] at hc
  have heN := (mul_left_cancel₀ hR.ne' hA).symm
  have hfN := (mul_left_cancel₀ hR.ne' hB').symm
  have hdN := (mul_left_cancel₀ hR.ne' hc).symm
  have hid : (p.1-q.1) • e - (q.2-p.2) • f = p-q := by ext <;> simp [e, f]
  have hpoly := patch_seminorm_sq_of_rigidity hX hfit H N hN e f (p.1-q.1) (q.2-p.2)
  rw [hid, heN, hfN, hdN, ←hN _ hp _ hq] at hpoly
  change dist (H p) (H q) ^ 2 = _
  rw [hpoly]
  ring

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0144x2
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentOpenNetwork
section
/-! # The open tensor network of a trivalent tree

Slots zero, one, and two read the output, left input, and right input of the
original coefficient tensor. Interior edges share a padded alphabet. Each
external stub may have its own alphabet and supplies its index via `read`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PlanarPatch.TrivalentTree

open PortGraph

variable {V K : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)
variable (h : [] ∈ t.branchAddresses) (D : ℕ) {A : t.Stub → Type}
variable (read : (s : t.Stub) → A s → ℕ)

/-- Natural indices on the three ordered slots of one actual table. -/
def localCoordinate (v : t.Role) (a : t.internalGraph.Port v → Fin D)
    (s : (e : {s : t.Stub // t.attach h s = v}) → A e.val) (i : Fin 3) : ℕ :=
  Sum.elim (fun p => (a p).val) (fun p => read p.val (s p)) ((t.openSlotEquiv h v).symm i)

/-- The original tensor zero-extended to arbitrary slot indices. -/
def slotTensor [CommSemiring K] (v : t.Role) (z : Fin 3 → ℕ) : K :=
  (t.branchAt v).paddedCoeff (z 0) (z 1) (z 2)

/-- A genuine open network with the incidence graph and local order of the tree. -/
def openNetwork [CommSemiring K] : OpenNetwork t.Stub A K where
  Vertex := t.Role
  Wire := t.InternalWire
  graph := t.internalGraph
  Index _ := Fin D
  attach := t.attach h
  table v a s := t.slotTensor v (t.localCoordinate h D read v a s)

private def globalRead (y : t.InternalWire → Fin D) (z : (s : t.Stub) → A s) : t.TreeEnd → ℕ
  | .inl (w,_) => (y w).val
  | .inr s => read s (z s)

private theorem localCoordinate_end (v : t.Role) (e : t.TreeEnd) (he : t.endOwner h e = v)
    (y : t.InternalWire → Fin D) (z : (s : t.Stub) → A s) :
    t.localCoordinate h D read v (t.internalGraph.atVertex y v) (fun p => z p.val)
      (slotOfPosition (t.endPosition h e)) = t.globalRead D read y z e := by
  let p := (t.openDartEquiv h v).symm ⟨e,he⟩
  have hp : t.openSlotEquiv h v p = slotOfPosition (t.endPosition h e) := by
    rw [openSlotEquiv_apply, Equiv.apply_symm_apply]
  rw [← hp, localCoordinate, Equiv.symm_apply_apply]
  cases e with
  | inl => rfl
  | inr => rfl

private theorem localCoordinate_eq_fixedRead (v : t.Role) (x : ∀ v, Fin (d v)) (c : Fin q)
    (y : t.InternalWire → Fin D) (z : (s : t.Stub) → A s)
    (hout : read none (z none) = c.val)
    (hleaf : ∀ p : t.Leaf, read (some p) (z (some p)) = t.leafRead x p.val)
    (pos : Option Bool) :
    t.localCoordinate h D read v (t.internalGraph.atVertex y v) (fun p => z p.val)
      (slotOfPosition pos) =
      t.fixedRead x c y (match pos with | none => v.val | some b => v.val ++ [b]) := by
  cases pos with
  | none =>
    have he := t.localCoordinate_end h D read v (t.openOutputEnd v) (t.owner_openOutputEnd h v) y z
    rw [position_openOutputEnd] at he
    rw [he]
    by_cases hv : v.val = []
    · simp [openOutputEnd, fixedRead, hv, globalRead, hout]
    · simp [openOutputEnd, fixedRead, hv, globalRead, v.property]
  | some b =>
    have he := t.localCoordinate_end h D read v (t.openChildEnd v b) (t.owner_openChildEnd h v b) y z
    rw [position_openChildEnd] at he
    rw [he]
    by_cases hv : v.val ++ [b] ∈ t.branchAddresses
    · simp [openChildEnd, fixedRead, hv, globalRead]
    · simp [openChildEnd, fixedRead, hv, globalRead, hleaf]

/-- Direct expansion of the open network as a sum of products over shared wires. -/
theorem openNetwork_expansion [CommSemiring K] (x : ∀ v, Fin (d v)) (c : Fin q)
    (z : (s : t.Stub) → A s) (hout : read none (z none) = c.val)
    (hleaf : ∀ p : t.Leaf, read (some p) (z (some p)) = t.leafRead x p.val) :
    (t.openNetwork h D read).eval z = ∑ y : t.InternalWire → Fin D, ∏ v : t.Role,
      (t.branchAt v).paddedCoeff (t.fixedRead x c y v.val)
        (t.fixedRead x c y (v.val ++ [false])) (t.fixedRead x c y (v.val ++ [true])) := by
  unfold OpenNetwork.eval
  refine Finset.sum_congr ?_ ?_
  · exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

  intro y _
  apply Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
  intro v _
  simp only [openNetwork, slotTensor]
  congr 1
  · exact t.localCoordinate_eq_fixedRead h D read v x c y z hout hleaf none
  · exact t.localCoordinate_eq_fixedRead h D read v x c y z hout hleaf (some false)
  · exact t.localCoordinate_eq_fixedRead h D read v x c y z hout hleaf (some true)

/-- Contracting the actual graph with its root and leaf stubs fixed computes the tree. -/
theorem eval_openNetwork [CommSemiring K] (hb : t.Bounded D) (x : ∀ v, Fin (d v)) (c : Fin q)
    (z : (s : t.Stub) → A s) (hout : read none (z none) = c.val)
    (hleaf : ∀ p : t.Leaf, read (some p) (z (some p)) = t.leafRead x p.val) :
    (t.openNetwork h D read).eval z = t.eval x c :=
  (t.openNetwork_expansion h D read x c z hout hleaf).trans (t.eval_eq_sum_internal hb h x c).symm

section Formula

variable {F I : Type*} [Field F]

/-- Every in-range coefficient at an internal address is an actual tree entry. -/
theorem exists_entry_at (u : TrivalentTree K d q) (v : u.Role)
    (a : Fin (u.branchAt v).q) (b : Fin (u.branchAt v).i) (c : Fin (u.branchAt v).j) :
    ∃ e : u.Entry, u.entry e = (u.branchAt v).coeff a b c := by
  induction u with
  | port => exact False.elim (Finset.notMem_empty _ v.property)
  | branch B l r hl hr =>
    obtain ⟨_ | (v | v), rfl⟩ := (branchRoleEquiv B l r).symm.surjective v
    · exact ⟨.inl (a,b,c), rfl⟩
    · obtain ⟨e,he⟩ := hl v a b c
      exact ⟨.inr (.inl e), he⟩
    · obtain ⟨e,he⟩ := hr v a b c
      exact ⟨.inr (.inr e), he⟩

/-- Every padded table entry is zero or an original tree entry. -/
theorem slotTensor_eq_zero_or_entry [CommSemiring K] (v : t.Role) (z : Fin 3 → ℕ) :
    t.slotTensor v z = 0 ∨ ∃ e : t.Entry, t.slotTensor v z = t.entry e := by
  unfold slotTensor BranchData.paddedCoeff
  split_ifs with ha hb hc
  · obtain ⟨e,he⟩ := t.exists_entry_at v ⟨_,ha⟩ ⟨_,hb⟩ ⟨_,hc⟩
    exact .inr ⟨e, he.symm⟩
  all_goals exact .inl rfl

/-- Padding at the three ports preserves the common formula bound. -/
theorem hasFormula_slotTensor (u : TrivalentTree (MvPolynomial I F) d q) {W : ℕ}
    (hW : 1 ≤ W) (hf : u.FormulaBound W) (v : u.Role) (z : Fin 3 → ℕ) :
    HasFormula W (u.slotTensor v z) := by
  obtain hz | ⟨e,he⟩ := u.slotTensor_eq_zero_or_entry v z
  · rw [hz]
    simpa using (HasFormula.const (I := I) (0 : F)).mono hW
  · exact he ▸ hf e

end Formula

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ChordGraph.BoundedPatchReplacementClass
section
/-! # The coordinate representative of a width-weighted chord graph -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace ChordGraph

open SiteTensor
open scoped BigOperators Classical

/-- The coordinate test on the individual ports represents the chord graph
class used by spectral straightening. Width-zero chords have a unique label. -/
theorem ofRaw_raw {k : ℕ} [Nonempty (Fin k)] (F : Type*) [Field F] (g : Widths k) :
    ofRaw (raw F g) = graphClass F g := by
  have he : ofRaw (raw F g) = ofRaw ((portGraph k).rawWiring F (Index g)) :=
    ofRaw_eq_iff.mpr (Raw.reindex_equivalent (X := raw F g) (Y := (portGraph k).rawWiring F (Index g))
      (fun _ => Equiv.refl _) fun _ => rfl)
  rw [he]
  rw [PortGraph.ofRaw_rawWiring]
  change (∏ e : Chord k, ofRaw ((Raw.diagonal (Fin 2) F (Fin (2 ^ g e))).group
    ![e.val.1, e.val.2])) = _
  simp_rw [ofRaw_group_diagonal_fin_pow]
  symm
  exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

end ChordGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PortChordWidths
section
/-! # Collecting parallel port-graph wires into chord widths -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PortGraph

noncomputable section

open SiteTensor ChordGraph
open scoped BigOperators Classical

variable {k : ℕ} {E : Type} [Fintype E] (G : PortGraph (Fin k) E)

/-- Sort the two endpoints of a non-loop edge. A loop has both ends at one
site, so its entire tensor is a local vector. -/
def chordWidth (e : E) (w : ℕ) : Widths k :=
  if h : G.tail e < G.head e then Finsupp.single ⟨(G.tail e, G.head e),h⟩ w
  else if h' : G.head e < G.tail e then Finsupp.single ⟨(G.head e, G.tail e),h'⟩ w
  else 0

/-- The integer width of each unoriented chord, summed over parallel edges. -/
def chordWidths (w : E → ℕ) : Widths k := ∑ e, G.chordWidth e (w e)

theorem total_chordWidths_le (w : E → ℕ) : total (G.chordWidths w) ≤ ∑ e, w e := by
  simp only [chordWidths, map_sum]
  apply Finset.sum_le_sum
  intro e _
  unfold chordWidth
  split_ifs <;> simp

theorem load_chordWidths_le (w : E → ℕ) (i : Fin k) :
    load i (G.chordWidths w) ≤ ∑ p : G.Port i, w p.1.1 := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun p : E × Bool => G.vertex p.1 p.2 = i))
    (by simp) (fun p => w p.1), Finset.sum_filter, Fintype.sum_prod_type]
  simp only [chordWidths, map_sum]
  apply Finset.sum_le_sum
  intro e _
  simp only [Fintype.sum_bool, vertex, chordWidth]
  split_ifs <;> simp_all [load_single, add_mul, eq_comm]
  omega

variable [Nonempty (Fin k)] (F : Type*) [Field F]

private theorem wireClass_loop (i : Fin k) :
    ofRaw ((Raw.diagonal (Fin 2) F (Fin 2)).group ![i,i]) = 1 := by
  let T := Raw.diagonal (Fin 2) F (Fin 2)
  have he : (![i,i] : Fin 2 → _) = fun _ => i := by funext j; fin_cases j <;> rfl
  rw [he]
  apply le_antisymm (ofRaw_le_iff.mpr (T.group_const_restricts_one _))
  apply one_le_of_ne_zero
  rw [ne_eq, ofRaw_eq_zero_iff]
  apply (T.group_ne_zero_iff _).mpr
  intro hz
  have h := congrFun hz (fun _ => (0 : Fin 2))
  change (Raw.diagonal (Fin 2) F (Fin 2)).coeff (fun _ => (0 : Fin 2)) = 0 at h
  simp only [Raw.diagonal_coeff_at (0 : Fin 2), forall_const, ↓reduceIte, one_ne_zero] at h

omit [Fintype E] in
private theorem edgeRaw_chordWidth (e : E) (w : E → ℕ) :
    graphClass F (G.chordWidth e (w e)) = ofRaw (G.edgeRaw F (fun j => Fin (2 ^ w j)) e) := by
  rw [edgeRaw, ofRaw_group_diagonal_fin_pow]
  unfold chordWidth
  split_ifs with h h'
  · rw [graphClass_single]; rfl
  · rw [graphClass_single]
    exact congrArg (· ^ w e) (ofRaw_eq_iff.mpr (Raw.grouped_wire_symm F (Fin 2) (G.head e) (G.tail e)))
  · have he : G.tail e = G.head e := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
    rw [he, wireClass_loop, graphClass_zero, one_pow]

/-- Reorienting edges, packing parallel wire words together, and removing
self-loops gives exactly the class of the original equality tensor. -/
theorem ofRaw_rawWiring_eq_graphClass (w : E → ℕ) :
    ofRaw (G.rawWiring F (fun e => Fin (2 ^ w e))) = graphClass F (G.chordWidths w) := by
  rw [ofRaw_rawWiring, chordWidths]
  have h (s : Finset E) :
      graphClass F (∑ e ∈ s, G.chordWidth e (w e)) = ∏ e ∈ s, ofRaw (G.edgeRaw F (fun j => Fin (2 ^ w j)) e) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert e s he ih =>
      simp only [Finset.sum_insert he, graphClass_add, Finset.prod_insert he, ih, edgeRaw_chordWidth]
  exact (h Finset.univ).symm

end
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FiniteIntervalExtension
section
/-! # A metric midpoint extension preserving all finite tensor prices

Normalize the prices on the old sites by their common binary diagonal, adjoin
the interpolating site, and use the same scale when taking the metric quotient.
The quotient preserves every placed price, even when tensor indices coincide.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open SiteTensor

variable {K : Type*} [Field K]

/-- A midpoint in the normalized spectral point gives a metric midpoint
extension of any finite realization of the prices. -/
theorem SpectralPlacementPrices.exists_finite_midpoint_extension : HasFiniteMidpointExtensions K := by
  classical
  intro A a b
  by_cases hab : a = b
  · subst b
    exact ⟨A, PriceEmbedding.refl _, a, by simp [IsWireMidpoint, PriceEmbedding.refl]⟩
  have : Nontrivial A.carrier := ⟨⟨a, b, hab⟩⟩
  let := Fintype.ofFinite A.carrier
  let e := Function.Embedding.refl A.carrier
  let c := A.prices.price (Raw.diagonal A.carrier K (Fin 2)) e
  obtain ⟨φ, hc, normalized⟩ := A.prices.normalized_group e
  obtain ⟨ψ, old, hma, hmb⟩ := exists_midpoint_spectral_point φ a b
  obtain ⟨Y, met, Q, j, hj, hDist, hPrice⟩ := exists_metric_price_realization ψ c hc.le
  let B : FinitePriceSpace K := ⟨Y, met, Finite.of_surjective j hj, Q⟩
  let f := j ∘ some
  have hprice {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → A.carrier) :
      Q.price T (f ∘ p) = A.prices.price T p := by
    by_cases hT : T.coeff = 0
    · exact (Q.zero_tensor T hT _).trans (A.prices.zero_tensor T hT _).symm
    change Q.price T (j ∘ (some ∘ p)) = _
    rw [hPrice, show A.prices.price T p = _ from normalized p T hT]
    have heq := ofRaw_eq_iff.mpr (Raw.group_group_equivalent T p (some : A.carrier → Option _))
    have hg := old (T.group p)
    simp only [rawLogPrice, one_mul, heq] at hg
    change c * Real.logb 2 (ψ.val _) = c * Real.logb 2 (φ.val _)
    exact congrArg (c * ·) hg
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    have h := hprice (Raw.diagonal (Fin 2) K (Fin 2)) ![x,y]
    simpa [Q.wire, A.prices.wire] using h
  let emb : PriceEmbedding A.prices B.prices := ⟨f, hf, hprice⟩
  have oldDist : dist a b = c * rawWireDistance φ 1 a b := by
    let W := Raw.diagonal (Fin 2) K (Fin 2)
    have hn : W.coeff ≠ 0 := by
      intro hz
      have h := (A.prices.zero_tensor W hz ![a,b])
      rw [show A.prices.price W ![a,b] = dist a b from A.prices.wire _] at h
      exact hab (dist_eq_zero.mp h)
    have h := normalized ![a, b] W hn
    change A.prices.price W ![a,b] = _ at h
    simpa only [W, A.prices.wire, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, rawWireDistance, rawLogPrice, one_mul] using h
  have halfway (s : A.carrier)
      (hs : rawWireDistance ψ 1 none (some s) = rawWireDistance φ 1 a b / 2) :
      dist (f s) (j none) = dist a b / 2 := by
    change dist (j (some s)) (j none) = _
    rw [dist_comm, hDist, oldDist]
    have hp : rawWireDistance ψ c none (some s) = c * rawWireDistance ψ 1 none (some s) := by
      simp [rawWireDistance, rawLogPrice]
    rw [hp, hs]
    ring
  exact ⟨B, emb, j none, by
    change dist (f a) (j none) = dist (f a) (f b) / 2 ∧
      dist (f b) (j none) = dist (f a) (f b) / 2
    rw [hf.dist_eq]
    exact ⟨halfway _ hma, halfway _ hmb⟩⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0147
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookRank
section
/-! # The finite rank theorem from a spectral book

The input to the reduction is price data on the *metric* book. It consists
of a monotone, intersecting-submodular diagonal price, the half-perimeter upper bound for each page triangle, and normalized tensor
evaluations pricing the three wires by their lengths. Constructing these
data over a field is the geometric part of the manuscript.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped NNReal

section

/-- The wire evaluations of a spectral point in a placement of three sites.
The factor `d` is the price of the common binary diagonal at the three sites. -/
structure PlacedWires (F : Type*) [Field F] {X : Type*} [PseudoMetricSpace X]
    (p : Fin 3 → X) (d : ℝ) where
  point : RankFunctional F
  nonneg : 0 ≤ d
  price12 (n : ℕ) (hn : 0 < n) :
    d * Real.logb 2 (point.value (wire12 F n)) = dist (p 0) (p 1) * Real.logb 2 n
  price23 (n : ℕ) (hn : 0 < n) :
    d * Real.logb 2 (point.value (wire23 F n)) = dist (p 1) (p 2) * Real.logb 2 n
  price31 (n : ℕ) (hn : 0 < n) :
    d * Real.logb 2 (point.value (wire31 F n)) = dist (p 2) (p 0) * Real.logb 2 n

/-- Multiplying the wires and comparing their evaluation to asymptotic
rank gives the rank bound at any placement. -/
theorem PlacedWires.wireSum_le {F : Type*} [Field F] {X : Type*} [PseudoMetricSpace X]
    {p : Fin 3 → X} {d : ℝ} (w : PlacedWires F p d)
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    dist (p 0) (p 1) * Real.logb 2 x + dist (p 1) (p 2) * Real.logb 2 y +
        dist (p 2) (p 0) * Real.logb 2 z ≤
      d * Real.logb 2 (asymptoticRank (matrixTensor F x y z)) := by
  let φ := w.point
  let T := matrixTensor F x y z
  have e : φ.value T = φ.value (wire12 F x) * φ.value (wire23 F y) * φ.value (wire31 F z) := by
    dsimp only [T]
    rw [matrixTensor_eq_wireProduct, φ.pullback_equiv, φ.product, φ.product]
  have hreal {a : ℝ≥0} (h : 1 ≤ a) : 0 < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one h)
  have h12 : 0 < (φ.value (wire12 F x) : ℝ) := hreal (φ.one_le_of_entry_one
    (x := (⟨0,hx⟩ : Fin x)) (y := ⟨0,hx⟩) (z := ()) (by simp [wire12]))
  have h23 : 0 < (φ.value (wire23 F y) : ℝ) := hreal (φ.one_le_of_entry_one
    (x := ()) (y := (⟨0,hy⟩ : Fin y)) (z := ⟨0,hy⟩) (by simp [wire23]))
  have h31 : 0 < (φ.value (wire31 F z) : ℝ) := hreal (φ.one_le_of_entry_one
    (x := (⟨0,hz⟩ : Fin z)) (y := ()) (z := ⟨0,hz⟩) (by simp [wire31]))
  have hT : 0 < (φ.value T : ℝ) := by rw [e]; push_cast; positivity
  have h := mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hT (φ.le_asymptoticRank T)) w.nonneg
  rw [e, NNReal.coe_mul, NNReal.coe_mul, Real.logb_mul (mul_pos h12 h23).ne' h31.ne',
    Real.logb_mul h12.ne' h23.ne', mul_add, mul_add] at h
  exact (show _ from (w.price12 x hx ▸ w.price23 y hy ▸ w.price31 z hz ▸ h))

/-- The geometric data used from the spectral book and its pages in the
finite rectangular theorem. The quantified evaluations act on tensors over
the specified ground field. -/
structure PlanarBookPrices (F : Type*) [Field F] where
  diagonal : Finset (Book ℝ) → ℝ
  monotone : Monotone diagonal
  submodular : IntersectingSubmodular diagonal
  base : diagonal bookBase = 2
  triangle (r : Fin 3 → ℝ≥0) (i : Fin 3) : diagonal (insert (bookTip r i) bookBase) ≤
    (dist (bookSpine (-1)) (bookSpine 1) + dist (bookSpine 1) (bookTip r i) +
      dist (bookTip r i) (bookSpine (-1))) / 2
  wires (r : Fin 3 → ℝ≥0) (hr : ∀ i, 0 < r i) :
    PlacedWires F (bookTip r) (diagonal (Finset.univ.image (bookTip r)))

variable {F : Type*} [Field F]

/-- Inequality (height-bound) for the actual asymptotic tensor rank. -/
theorem PlanarBookPrices.heightTest (B : PlanarBookPrices F) {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    HeightTest (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
      (Real.logb 2 (asymptoticRank (matrixTensor F x y z))) := by
  classical
  intro a ha
  let r (i : Fin 3) : ℝ≥0 := ⟨a i, (ha i).le⟩
  let w := B.wires r (fun i => ha i)
  have h := w.wireSum_le hx hy hz
  rw [bookTip_dist r (by decide : (0 : Fin 3) ≠ 1),
    bookTip_dist r (by decide : (1 : Fin 3) ≠ 2),
    bookTip_dist r (by decide : (2 : Fin 3) ≠ 0)] at h
  have hb := bookTip_price_le_of_triangle_le B.monotone B.submodular r B.base (B.triangle r)
  have hflat := matrix_flattening_le_asymptoticRank F hx hy hz
  have hone : 1 ≤ max (z * x) (max (x * y) (y * z)) :=
    le_trans (Nat.mul_pos hz hx) (le_max_left _ _)
  have hL := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    ((Nat.one_le_cast.mpr hone).trans hflat)
  calc
    _ = ((r 0 : ℝ) + r 1) * Real.logb 2 x + ((r 1 : ℝ) + r 2) * Real.logb 2 y +
          ((r 2 : ℝ) + r 0) * Real.logb 2 z := by
      change _ = (a 0 + a 1) * Real.logb 2 x + (a 1 + a 2) * Real.logb 2 y +
        (a 2 + a 0) * Real.logb 2 z
      simp [Fin.sum_univ_three, loads]
      ring
    _ ≤ _ := h
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hb hL

/-- The conclusion of the paper's rectangular rank theorem over a fixed field. -/
def RectangularRankBound (F : Type*) [Field F] : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
    let T := matrixTensor F x y z
    let m := loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z)
    RadicalTest m (Real.logb 2 (asymptoticRank T)) ∧
      RadicalTest m (Real.logb 2 (geometricBorderRank T)) ∧
      RadicalTest m (Real.logb 2 (tensorRank T))

theorem PlanarBookPrices.rectangularRankBound (B : PlanarBookPrices F) : RectangularRankBound F := by
  intro x y z hx hy hz
  dsimp only
  have h := B.heightTest hx hy hz
  have hlog (q : ℕ) (hq : 0 < q) := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (Nat.one_le_cast.mpr hq)
  have hm := loads_nonneg (hlog x hx) (hlog y hy) (hlog z hz)
  have hl := matrix_flattening_le_asymptoticRank F hx hy hz
  have hn : 0 < max (z * x) (max (x * y) (y * z)) :=
    lt_of_lt_of_le (Nat.mul_pos hz hx) (le_max_left _ _)
  have hpos := lt_of_lt_of_le (Nat.cast_pos.mpr hn) hl
  have cmp := asymptoticRank_le_geometricBorderRank (matrixTensor F x y z)
  have hborder := h.mono (Real.logb_le_logb_of_le (by norm_num) hpos cmp)
  exact ⟨h.radicalTest hm, hborder.radicalTest hm, (hborder.mono
    (Real.logb_le_logb_of_le (by norm_num) (hpos.trans_le cmp)
      (Nat.cast_le.mpr (geometricBorderRank_le_tensorRank _)))).radicalTest hm⟩

/-- The stated square arithmetic bound follows over a field admitting the
price data. All circuit equalities in `formalOmega` are formal identities. -/
theorem PlanarBookPrices.square_exponent (B : PlanarBookPrices F) :
    3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 :=
  formalOmega_square_lower_bound_of_rank_bound
    (fun x y z hx hy hz => (B.rectangularRankBound x y z hx hy hz).2.2)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BinaryWirePlacement
section
/-! # Recovering placed wires from binary distances

The metric is specified by the price of a binary wire. The dimension law
extends each of these identities to all positive wire dimensions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

/-- It suffices to identify the three binary wire prices with the three
distances in a placement. -/
def PlacedWires.ofBinary {F : Type*} [Field F] {X : Type*} [PseudoMetricSpace X]
    {p : Fin 3 → X} {d : ℝ} (φ : RankFunctional F) (hd : 0 ≤ d)
    (h12 : d * Real.logb 2 (φ.value (wire12 F 2)) = dist (p 0) (p 1))
    (h23 : d * Real.logb 2 (φ.value (wire23 F 2)) = dist (p 1) (p 2))
    (h31 : d * Real.logb 2 (φ.value (wire31 F 2)) = dist (p 2) (p 0)) :
    PlacedWires F p d where
  point := φ
  nonneg := hd
  price12 n hn := by
    have h := φ.logb_wireValue 0 hn
    change Real.logb 2 (φ.value (wire12 F n)) = Real.logb 2 (φ.value (wire12 F 2)) * _ at h
    rw [h, ← mul_assoc, h12]
  price23 n hn := by
    have h := φ.logb_wireValue 1 hn
    change Real.logb 2 (φ.value (wire23 F n)) = Real.logb 2 (φ.value (wire23 F 2)) * _ at h
    rw [h, ← mul_assoc, h23]
  price31 n hn := by
    have h := φ.logb_wireValue 2 hn
    change Real.logb 2 (φ.value (wire31 F n)) = Real.logb 2 (φ.value (wire31 F 2)) * _ at h
    rw [h, ← mul_assoc, h31]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentMatrixRank
section
/-! # Matrix rank and the higher-dimensional book

The field enters through the normalized spectral evaluation on each placement
of the three wires. Multiplicativity evaluates the matrix multiplication tensor
and the flattenings give each individual load bound.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open scoped NNReal Classical

variable (F : Type*) [Field F] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The individual loads in the finite Student theorem are bounded by the base-two
logarithm of asymptotic rank over the original field. -/
theorem matrix_load_le_log_asymptoticRank {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (i : Fin 3) :
    loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z) i ≤
      Real.logb 2 (asymptoticRank (matrixTensor F x y z)) := by
  have hlog {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
      (hprod : ((a*b : ℕ) : ℝ) ≤ asymptoticRank (matrixTensor F x y z)) :
      Real.logb 2 a + Real.logb 2 b ≤ Real.logb 2 (asymptoticRank (matrixTensor F x y z)) := by
    rw [← Real.logb_mul (by positivity : (a : ℝ) ≠ 0) (by positivity : (b : ℝ) ≠ 0)]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    simpa using hprod
  have hh := matrix_flattening_le_asymptoticRank F hx hy hz
  push_cast at hh
  obtain ⟨h₁, h₂, h₃⟩ := (max_le_iff.mp hh).imp_right max_le_iff.mp
  fin_cases i
  · exact hlog hz hx (by simpa using h₁)
  · exact hlog hx hy (by simpa using h₂)
  · exact hlog hy hz (by simpa using h₃)

/-- The finite higher-dimensional theorem on a book whose diagonal has the flat
law and whose three tips admit a normalized spectral evaluation pricing each wire. -/
theorem matrix_student_bound_of_book {q : ℕ} (hE : Module.finrank ℝ E = q) (hq : 0 < q)
    (δ : Finset (Book E) → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    (hflat : ∀ (e : Book.Lift E → Book E), Isometry e →
      ∀ (S : Finset (Book.Lift E)) (hS : S.Nonempty), δ (S.image e) = meanWidth S hS)
    (wires : ∀ (a : Fin 3 → ℝ≥0), (∀ i, 0 < a i) →
      let p := fun i ↦ bookPoint i (a i) (0 : E)
      PlacedWires F p (δ (Finset.univ.image p)))
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let m := loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z)
    let L := Real.logb 2 (asymptoticRank (matrixTensor F x y z))
    (∀ i, m i ≤ L) ∧ StudentBound (q + 1) m L := by
  dsimp only
  have hlog (n : ℕ) (hn : 0 < n) := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast hn : 1 ≤ (n : ℝ))
  have hm := loads_nonneg (hlog x hx) (hlog y hy) (hlog z hz)
  have hmL := matrix_load_le_log_asymptoticRank F hx hy hz
  refine ⟨hmL, student_bound_of_page_law hE hq δ hmono hsub hflat hm hmL ?_⟩
  intro a ha
  have hw := (wires a ha).wireSum_le hx hy hz
  simp only [book_dist_distinct_tips (by decide : (0 : Fin 3) ≠ 1),
    book_dist_distinct_tips (by decide : (1 : Fin 3) ≠ 2),
    book_dist_distinct_tips (by decide : (2 : Fin 3) ≠ 0)] at hw
  rw [mul_comm]
  refine le_trans (le_of_eq ?_) hw
  simp [Fin.sum_univ_three, loads]
  ring

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlacedSpectralWires
section
/-! # Matrix multiplication wires at an injective placement

All three edge prices and the full diagonal price are evaluated at the same
three-site spectral point. This converts the binary metric-price law of a
spectral space into wire evaluations in every positive dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical NNReal
noncomputable section

section

open SiteTensor

/-- When every site is occupied, the masked diagonal is the full diagonal. -/
theorem SiteTensor.ofRaw_maskDiagonal_univ {I F : Type*} [Fintype I] [Field F]
    (α : Type) [Fintype α] :
    ofRaw (Raw.maskDiagonal F (Finset.univ : Finset I) α) = ofRaw (Raw.diagonal I F α) := by
  let e (i : I) : MaskLeg Finset.univ α i ≃ α :=
    { toFun := fun g => g (Finset.mem_univ i)
      invFun := fun a _ => a
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  simp only [Raw.maskDiagonal, Crossing.basisTensor, Raw.diagonal]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  apply propext
  constructor
  · rintro rfl
    rfl
  · exact fun h => funext (fun i => funext (fun _ => congrFun h i))

section
variable {F X : Type*} [Field F] [PseudoMetricSpace X]

theorem wire_scale {P : SpectralPlacementPrices F X} {e : Fin 3 ↪ X}
    {φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) F → _ → Prop)} {c : ℝ}
    (hm : ∀ S : Finset (Fin 3), S.Nonempty → P.diagonal (S.map e) =
      c * Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal F S (Fin 2))) : ℝ)) :
    P.diagonal (Finset.univ.image e) = c := by
  have h := hm Finset.univ Finset.univ_nonempty
  have he := map_natCast (normalizedSpectrum.toRingHom φ) 2
  change φ.val (2 : TensorClass.{0} (Fin 3) F) = 2 at he
  rw [ofRaw_maskDiagonal_univ, ofRaw_diagonal_fin_eq_natCast] at h
  simpa [Finset.map_eq_image, he, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h

/-- The three binary wire distances in a spectral placement provide the
normalized functional for all positive matrix multiplication wire sizes. -/
def SpectralPlacementPrices.placedWires (P : SpectralPlacementPrices F X) (e : Fin 3 ↪ X) :
    PlacedWires F e (P.diagonal (Finset.univ.image e)) := by
  apply Classical.choice
  let d := P.diagonal (Finset.univ.image e)
  obtain ⟨φ, c, _, hm⟩ := P.exists_point_diagonal_map e
  have hdc : d = c := wire_scale hm
  have hpair (i j : Fin 3) : d * Real.logb 2
      (φ.val (ofRaw (Raw.maskDiagonal F {i,j} (Fin 2))) : ℝ) = dist (e i) (e j) := by
    rw [hdc, ← hm {i,j} (by simp), Finset.map_insert, Finset.map_singleton, P.diagonal_pair]
  refine ⟨PlacedWires.ofBinary (rankFunctionalOfSpectrum φ) (P.diagonal_nonneg _) ?_ ?_ ?_⟩
  · change d * Real.logb 2 (φ.val (ofRaw (ofThree (wire12 F 2))) : ℝ) = _
    rw [ofRaw_ofThree_wire12]
    exact hpair 0 1
  · change d * Real.logb 2 (φ.val (ofRaw (ofThree (wire23 F 2))) : ℝ) = _
    rw [ofRaw_ofThree_wire23]
    exact hpair 1 2
  · change d * Real.logb 2 (φ.val (ofRaw (ofThree (wire31 F 2))) : ℝ) = _
    rw [ofRaw_ofThree_wire31]
    exact hpair 2 0

end
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TriangleWirePrice
section
/-! # The price of a three-wire tensor

The cyclic basis presentation of the three wires is matrix multiplication in
the same three pairs of coordinates. Its spectral value factors into the
values on its three edges. A quadratic lower bound on its subrank therefore
bounds the price of the full diagonal by half the perimeter.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor Foundation
open scoped NNReal Classical

/-- The cyclic three-wire basis tensor in the fixed pair-coordinate format is
the matrix multiplication tensor. -/
theorem triangleWire_class (K : Type*) [Field K] (q : ℕ) :
    ofCoeffs (Crossing.basisTensor (F := K) (triangleWireTerm q)) =
      ofRaw (ofThree (matrixTensor K q q q)) := by
  classical
  let e : ∀ i : Fin 3, (Fin q × Fin q) ≃ (ofThree (matrixTensor K q q q)).Leg i :=
    Fin.cons (Equiv.refl _) (Fin.cons (Equiv.refl _) (Fin.cons (Equiv.refl _) (fun i ↦ i.elim0)))
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  refine Eq.trans ?_ (show
    (if (x 0).2 = (x 1).1 ∧ (x 1).2 = (x 2).1 ∧ (x 2).2 = (x 0).1
     then (1 : K) else 0) = _ from ?_)
  swap
  · unfold ofThree matrixTensor Tensor.matrixCoefficients
    congr 1
  simp only [Crossing.basisTensor]
  let s := ((x 0).1, (x 0).2, (x 1).2)
  have he (t : Fin q × Fin q × Fin q) : x = triangleWireTerm q t ↔
      (x 0).2 = (x 1).1 ∧ (x 1).2 = (x 2).1 ∧ (x 2).2 = (x 0).1 ∧ t = s := by
    constructor
    · intro h
      subst x
      exact ⟨rfl,rfl,rfl,rfl⟩
    · rintro ⟨h₁, h₂, h₃, rfl⟩
      funext i
      fin_cases i
      · rfl
      · exact Prod.ext h₁.symm rfl
      · exact Prod.ext h₂.symm h₃
  simp_rw [he]
  by_cases h₁ : (x 0).2 = (x 1).1 <;> by_cases h₂ : (x 1).2 = (x 2).1 <;>
    by_cases h₃ : (x 2).2 = (x 0).1 <;> simp [h₁, h₂, h₃]

/-- Evaluating the cyclic basis tensor is multiplication of all three wire values. -/
theorem triangleWire_value (K : Type*) [Field K] (q : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop)) :
    coeffValue φ (Crossing.basisTensor (F := K) (triangleWireTerm q)) =
      φ.val (ofRaw (Raw.maskDiagonal K {0,1} (Fin q))) *
        φ.val (ofRaw (Raw.maskDiagonal K {1,2} (Fin q))) *
        φ.val (ofRaw (Raw.maskDiagonal K {2,0} (Fin q))) := by
  rw [coeffValue, triangleWire_class, ← ofRaw_ofThree_wire12, ← ofRaw_ofThree_wire23,
    ← ofRaw_ofThree_wire31]
  let ψ := rankFunctionalOfSpectrum φ
  change ψ.value (matrixTensor K q q q) = ψ.value (wire12 K q) * ψ.value (wire23 K q) *
    ψ.value (wire31 K q)
  rw [matrixTensor_eq_wireProduct, ψ.pullback_equiv, ψ.product, ψ.product]

/-- If the three-wire tensor of order `2r` yields a diagonal of dimension
`r²` geometrically, its three binary edge log prices sum to at least two. -/
theorem two_le_sum_binary_wire_logs {K : Type*} [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))
    (hbound : ∀ r : ℕ, (r : ℝ≥0) ^ 2 ≤
      coeffValue φ (Crossing.basisTensor (F := K) (triangleWireTerm (2 * r)))) :
    let D (i j : Fin 3) := Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K {i,j} (Fin 2))) : ℝ)
    2 ≤ D 0 1 + D 1 2 + D 2 0 := by
  let D (i j : Fin 3) (q : ℕ) := (φ.val (ofRaw (Raw.maskDiagonal K {i,j} (Fin q))) : ℝ)
  let b := Real.logb 2 (D 0 1 2) + Real.logb 2 (D 1 2 2) + Real.logb 2 (D 2 0 2)
  change 2 ≤ b
  have hb (n : ℕ) : 2 * (n : ℝ) ≤ b * (n+1) := by
    let r := 2 ^ n
    let q := 2 * r
    have hr : 0 < r := by positivity
    have hq : 0 < q := by positivity
    have h := hbound r
    rw [triangleWire_value] at h
    have h' : (r : ℝ)^2 ≤ D 0 1 q * D 1 2 q * D 2 0 q := by exact_mod_cast h
    have hpos (i j : Fin 3) : 0 < D i j q := by
      let : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
      have hne := Raw.maskDiagonal_ne_zero (K := K) {i,j} (Finset.insert_nonempty _ _) (Fin q)
      have hone := φ.property.2.2.2.2 _ _ (show (1 : TensorClass.{0} (Fin 3) K) ≤ ofRaw (Raw.maskDiagonal K {i,j} (Fin q)) from
        Raw.one_restricts_of_nonzero _ hne)
      rw [φ.property.2.1] at hone
      exact_mod_cast zero_lt_one.trans_le hone
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h'
    have logr : Real.logb 2 r = n := by simp [r, Real.logb_pow]
    have logq : Real.logb 2 q = n+1 := by
      simp [q, Nat.cast_mul, Real.logb_mul, hr.ne', logr, add_comm]
    have scale (i j : Fin 3) : Real.logb 2 (D i j q) = Real.logb 2 (D i j 2) * (n+1) := by
      rw [← logq]
      exact maskDiagonal_log_price φ {i,j} (Finset.insert_nonempty _ _) hq
    rw [Real.logb_pow, logr, Real.logb_mul (mul_pos (hpos 0 1) (hpos 1 2)).ne' (hpos 2 0).ne',
      Real.logb_mul (hpos 0 1).ne' (hpos 1 2).ne', scale, scale, scale] at hlog
    simpa only [b, add_mul, Nat.cast_ofNat] using hlog
  by_contra! hsmall
  obtain ⟨n, hn⟩ := exists_nat_gt (b / (2-b))
  have := (div_lt_iff₀ (sub_pos.mpr hsmall)).mp hn
  linarith [hb n]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TriangleSemiperimeter
section
/-! # The triangle diagonal is bounded above by its semiperimeter

A common-label diagonal of dimension `r²` is geometrically extractable
from the three wires of dimension `2r`. Evaluating at the point of a
placement and letting the label dimension grow gives the inequality for
every field and all three points, including repeated points.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical NNReal

section

open SiteTensor

/-- The three wire prices in a normalized point sum to at least two. -/
theorem two_le_sum_wire_logs (K : Type*) [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop)) :
    let D (i j : Fin 3) := Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K {i,j} (Fin 2))) : ℝ)
    2 ≤ D 0 1 + D 1 2 + D 2 0 := by
  apply two_le_sum_binary_wire_logs φ
  intro r
  have h := triangleDiagonal_value_le K r φ
  change φ.val (ofRaw (Raw.diagonal (Fin 3) K (Fin r × Fin r))) ≤ _ at h
  rw [ofRaw_diagonal_eq_natCast] at h
  change normalizedSpectrum.toRingHom φ _ ≤ _ at h
  simpa [map_natCast, pow_two] using h

/-- The price of a triangle diagonal in any spectral space is at most half
the sum of its three wire distances. -/
theorem SpectralPlacementPrices.diagonal_triangle_le_half_perimeter {K X : Type*}
    [Field K] [PseudoMetricSpace X] (P : SpectralPlacementPrices K X) (a b c : X) :
    P.diagonal {a, b, c} ≤ (dist a b + dist b c + dist c a) / 2 := by
  classical
  by_cases hab : a = b
  · subst b
    simp [P.diagonal_pair, dist_comm c a]
  by_cases hbc : b = c
  · subst c
    simp [P.diagonal_pair, dist_comm b a]
  by_cases hca : c = a
  · subst c
    rw [show ({a, b, a} : Finset X) = {a,b} by ext; simp; tauto, P.diagonal_pair]
    rw [dist_self, dist_comm b a]
    linarith
  let p : Fin 3 → X := ![a,b,c]
  have hp : Function.Injective p := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [p] at h; grind)
  let e : Fin 3 ↪ X := ⟨p,hp⟩
  obtain ⟨φ,d,hd,h⟩ := P.exists_point_diagonal_map e
  have hfull : P.diagonal {a,b,c} = d := by
    have hu : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
    have he := h Finset.univ Finset.univ_nonempty
    rw [ofRaw_maskDiagonal_univ, ofRaw_diagonal_fin_eq_natCast] at he
    have hv := map_natCast (normalizedSpectrum.toRingHom φ) 2
    change φ.val (2 : TensorClass.{0} (Fin 3) K) = 2 at hv
    simpa [hu, Finset.map_insert, e, p, hv] using he
  have hedge (i j : Fin 3) :
      d * Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K {i,j} (Fin 2))) : ℝ) =
        dist (p i) (p j) := by
    rw [← h {i,j} (by simp), Finset.map_insert, Finset.map_singleton, P.diagonal_pair]
    rfl
  have hm := mul_le_mul_of_nonneg_left (two_le_sum_wire_logs K φ) hd
  dsimp only at hm
  rw [mul_add, mul_add, hedge, hedge, hedge] at hm
  rw [hfull]
  change d * 2 ≤ dist a b + dist b c + dist c a at hm
  linarith

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.BoundedPatchReplacementClosure
section
/-! # Closing the named stubs of a patch

Each stub acquires its own polygon vertex carrying an identity matrix. The
old vertices and the stub vertices can occupy any prescribed polygon sites.
Closing the stubs this way does not change the value for any boundary indices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical BigOperators
noncomputable section

namespace PortGraph

open PlanarPatch

variable {V E B J : Type*} (G : PortGraph V E) (attach : B → V) (order : V ⊕ B ≃ J)

/-- The closed incidence graph, with a new wire leading to each named stub. -/
def closeStubs : PortGraph J (E ⊕ B) where
  tail := Sum.elim (fun e => order (.inl (G.tail e))) (fun b => order (.inl (attach b)))
  head := Sum.elim (fun e => order (.inl (G.head e))) (fun b => order (.inr b))

@[simp] theorem closeStubs_vertex_inl (e : E) (b : Bool) :
    (G.closeStubs attach order).vertex (.inl e) b = order (.inl (G.vertex e b)) := by cases b <;> rfl

/-- Local ports of the closed graph correspond exactly to the old internal ports and stubs. -/
def closeOriginalPorts (v : V) : G.Port v ⊕ {b // attach b = v} ≃
    (G.closeStubs attach order).Port (order (.inl v)) where
  toFun
    | .inl p => ⟨(.inl p.1.1, p.1.2), by simp [p.2]⟩
    | .inr b => ⟨(.inr b.1, false), congrArg (fun t => order (.inl t)) b.2⟩
  invFun p := by
    obtain ⟨⟨e,b⟩,h⟩ := p
    rcases e with e | s
    · exact .inl ⟨(e,b), by simpa using h⟩
    · cases b with
      | false => exact .inr ⟨s, Sum.inl.inj (order.injective h)⟩
      | true => cases order.injective h
  left_inv p := by rcases p with ⟨⟨e,b⟩,h⟩ | ⟨s,h⟩ <;> rfl
  right_inv p := by
    obtain ⟨⟨e,b⟩,h⟩ := p
    rcases e with e | s
    · rfl
    · cases b with
      | false => rfl
      | true => cases order.injective h

def closeStubPort (b : B) : (G.closeStubs attach order).Port (order (.inr b)) :=
  ⟨(.inr b, true),rfl⟩

theorem eq_closeStubPort (b : B) (p : (G.closeStubs attach order).Port (order (.inr b))) :
    p = G.closeStubPort attach order b := by
  obtain ⟨⟨e,t⟩,h⟩ := p
  rcases e with e | s
  · simp at h
  · cases t with
    | false => cases order.injective h
    | true =>
      have := Sum.inr.inj (order.injective h)
      subst s
      rfl

/-- Tables with homogeneous internal and free indices. -/
abbrev StubTable (D R : Type*) :=
  (v : V) → (G.Port v → D) → ({b : B // attach b = v} → D) → R

/-- Sum the internal indices of a patch, holding its named exterior indices fixed. -/
def openValue {D R : Type*} [Fintype E] [Fintype V] [Fintype D] [CommSemiring R]
    (u : G.StubTable attach D R) (x : B → D) : R :=
  ∑ y : E → D, ∏ v, u v (G.atVertex y v) (fun b => x b.1)

def closedCorners {R : Type*} [CommSemiring R] {q : ℕ} (u : G.StubTable attach (Fin q) R)
    (i : J) : CornerTable R (fun _ : B => q) ((G.closeStubs attach order).Port i → Fin q) :=
  Equiv.piCongrLeft (fun i => CornerTable R (fun _ : B => q)
    ((G.closeStubs attach order).Port i → Fin q)) order
    (fun vb => match vb with
      | .inl v => .scalar (fun a => u v (fun p => a (G.closeOriginalPorts attach order v (.inl p)))
          (fun b => a (G.closeOriginalPorts attach order v (.inr b))))
      | .inr b => .stub b (fun a c => if a (G.closeStubPort attach order b) = c then 1 else 0)) i

@[simp] theorem closedCorners_inl {R : Type*} [CommSemiring R] {q : ℕ}
    (u : G.StubTable attach (Fin q) R) (v : V) :
    G.closedCorners attach order u (order (.inl v)) =
    .scalar (fun a => u v (fun p => a (G.closeOriginalPorts attach order v (.inl p)))
      (fun b => a (G.closeOriginalPorts attach order v (.inr b)))) := by
  apply Equiv.piCongrLeft_apply_apply

@[simp] theorem closedCorners_inr {R : Type*} [CommSemiring R] {q : ℕ}
    (u : G.StubTable attach (Fin q) R) (b : B) :
    G.closedCorners attach order u (order (.inr b)) =
    .stub b (fun a c => if a (G.closeStubPort attach order b) = c then 1 else 0) := by
  apply Equiv.piCongrLeft_apply_apply

/-- The identity at each new vertex pins exactly one wire. This applies to loops
and parallel edges in the original graph without changing their multiplicity. -/
theorem openValue_eq_closed {R : Type*} [CommSemiring R] [Fintype E] [Fintype V] [Fintype B]
    [Fintype J] {q : ℕ} (u : G.StubTable attach (Fin q) R) (x : B → Fin q) :
    G.openValue attach u x = (G.closeStubs attach order).contraction (A := fun _ => Fin q)
      (fun i => (G.closedCorners attach order u i).value x) := by
  unfold openValue contraction
  symm
  let T (a : E ⊕ B → Fin q) := ∏ i, (G.closedCorners attach order u i).value x
    ((G.closeStubs attach order).atVertex a i)
  trans ∑ a, T a
  · exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
  trans ∑ yz : (E → Fin q) × (B → Fin q), T (Sum.elim yz.1 yz.2)
  · exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow E B (Fin q)) _ _ (fun a => by
      congr 1
      funext i
      cases i <;> rfl)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  have split (z : B → Fin q) :
      (∏ v, (G.closedCorners attach order u v).value x
        ((G.closeStubs attach order).atVertex (Sum.elim y z) v)) =
      (∏ v, u v (G.atVertex y v) (fun b => z b.1)) *
      ∏ b, (if z b = x b then (1:R) else 0) := by
    rw [← order.prod_comp (fun v => (G.closedCorners attach order u v).value x
      ((G.closeStubs attach order).atVertex (Sum.elim y z) v)), Fintype.prod_sum_type]
    simp only [closedCorners_inl, closedCorners_inr, CornerTable.value]
    rfl
  change ∑ z : B → Fin q, (∏ v, (G.closedCorners attach order u v).value x
      ((G.closeStubs attach order).atVertex (Sum.elim y z) v)) = _
  simp_rw [split, Fintype.prod_boole, ← funext_iff]
  simp

/-- The cyclic polygon order lists precisely the named stubs, skipping ordinary vertices. -/
def stubLabel (order : V ⊕ B ≃ J) (i : J) : Option B :=
  (order.symm i).elim (fun _ => none) some

theorem closedCorners_label {R : Type*} [CommSemiring R] {q : ℕ}
    (u : G.StubTable attach (Fin q) R) (i : J) :
    (G.closedCorners attach order u i).label = stubLabel order i := by
  obtain ⟨v,rfl⟩ := order.surjective i
  cases v <;> simp [stubLabel, CornerTable.label]

theorem closedCorners_formula {F I : Type*} [Field F] {q : ℕ}
    (u : G.StubTable attach (Fin q) (MvPolynomial I F))
    (hu : ∀ v a s, HasFormula 1 (u v a s)) (i : J) :
    (G.closedCorners attach order u i).FormulaBound 1 := by
  obtain ⟨v,rfl⟩ := order.surjective i
  cases v with
  | inl v => rw [closedCorners_inl]; exact fun a => hu _ _ _
  | inr b =>
    rw [closedCorners_inr]
    intro a c
    dsimp only
    split
    · simpa using HasFormula.const (I := I) (1 : F)
    · simpa using HasFormula.const (I := I) (0 : F)

variable [Fintype V] [Fintype B] [Fintype E]

/-- All original ports, including two per loop and one per boundary stub. -/
theorem total_ports_with_stubs :
    ∑ v, (Fintype.card (G.Port v) + Fintype.card {b // attach b = v}) =
      Fintype.card E * 2 + Fintype.card B := by
  rw [Finset.sum_add_distrib, ← Fintype.card_sigma, ← Fintype.card_sigma,
    Fintype.card_congr (Equiv.sigmaFiberEquiv fun t : E × Bool => G.vertex t.1 t.2),
    Fintype.card_congr (Equiv.sigmaFiberEquiv attach), Fintype.card_prod, Fintype.card_bool]

theorem closed_size_bounds {K : ℕ} (hK : Fintype.card V ≤ K)
    (hdeg : ∀ v, Fintype.card (G.Port v) + Fintype.card {b // attach b = v} ≤ 4) :
    Fintype.card (V ⊕ B) ≤ 5*K ∧ Fintype.card (E ⊕ B) ≤ 4*K := by
  have hp := G.total_ports_with_stubs attach
  have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hdeg v)
  rw [hp] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  change Fintype.card E * 2 + Fintype.card B ≤ Fintype.card V * 4 at h
  simp only [Fintype.card_sum]
  omega

omit [Fintype V] in
theorem closed_degree_le (hdeg : ∀ v, Fintype.card (G.Port v) + Fintype.card {b // attach b = v} ≤ 4)
    (i : J) : Fintype.card ((G.closeStubs attach order).Port i) ≤ 4 := by
  obtain ⟨v,rfl⟩ := order.surjective i
  cases v with
  | inl v =>
    rw [← Fintype.card_congr (G.closeOriginalPorts attach order v), Fintype.card_sum]
    exact hdeg v
  | inr b =>
    let : Unique ((G.closeStubs attach order).Port (order (.inr b))) :=
      { default := G.closeStubPort attach order b, uniq := G.eq_closeStubPort attach order b }
    rw [Fintype.card_unique]
    decide

omit [Fintype V] [Fintype E] in
/-- Reading once around the polygon sees every stub exactly once. -/
theorem stubOrder_complete {n : ℕ} (order : V ⊕ B ≃ Fin n) :
    let l := (List.finRange n).filterMap (stubLabel order)
    l.Nodup ∧ (∀ b, b ∈ l) ∧ l.length = Fintype.card B := by
  intro l
  have inv {i : Fin n} {b : B} (h : b ∈ stubLabel order i) : i = order (.inr b) := by
    obtain ⟨v,rfl⟩ := order.surjective i
    cases v with
    | inl a => simp [stubLabel] at h
    | inr c =>
      have : c = b := by simpa [stubLabel, eq_comm] using h
      rw [this]
  have hn : l.Nodup := (List.nodup_finRange n).filterMap
    (fun i j b hi hj => (inv hi).trans (inv hj).symm)
  have hmem (b : B) : b ∈ l := List.mem_filterMap.mpr
    ⟨order (.inr b), List.mem_finRange _, by simp [stubLabel]⟩
  refine ⟨hn,hmem,?_⟩
  rw [← List.toFinset_card_of_nodup hn, show l.toFinset = Finset.univ by ext b; simp [hmem], Finset.card_univ]

omit [Fintype V] [Fintype E] in
theorem nonroot_stub_count {n : ℕ} (order : V ⊕ B ≃ Fin (n+1)) {b : B}
    (hb : order (.inr b) = Fin.last n) :
    ((List.finRange n).filterMap (fun i => stubLabel order i.castSucc)).length + 1 = Fintype.card B := by
  have h := (stubOrder_complete order).2.2
  rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map] at h
  have hlabel : stubLabel order (Fin.last n) = some b := by simp [← hb,stubLabel]
  simpa only [List.filterMap_cons, hlabel, Function.comp_def,
    List.filterMap_nil, List.length_append, List.length_cons, List.length_nil] using h

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.BoundedPatchReplacementOrder
section
/-! # Realizing a prescribed stub order by a polygon numbering -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PortGraph

variable {V B : Type*} {m b : ℕ}

def polygonOrder (old : V ≃ Fin m) (stubs : B ≃ Fin (b+1)) :
    V ⊕ B ≃ Fin (m+b+1) := (old.sumCongr stubs).trans finSumFinEquiv

@[simp] theorem polygonOrder_root (old : V ≃ Fin m) (stubs : B ≃ Fin (b+1)) :
    polygonOrder old stubs (.inr (stubs.symm (Fin.last b))) = Fin.last (m+b) := by
  simp [polygonOrder, finSumFinEquiv_apply_right]

theorem polygonOrder_stubs (old : V ≃ Fin m) (stubs : B ≃ Fin (b+1)) :
    (List.finRange (m+b)).filterMap (fun i => stubLabel (polygonOrder old stubs) i.castSucc) =
      (List.finRange b).map (fun i => stubs.symm i.castSucc) := by
  have split : List.finRange (m+b) =
      (List.finRange m).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd m) := by
    have he : (fun i : Fin m => Fin.castLE (Nat.le_add_right m b) i) = Fin.castAdd b :=
      funext (fun _ => Fin.ext rfl)
    simpa [List.ofFn_eq_map, he] using (List.ofFn_add (f := id (α := Fin (m+b))))
  rw [split,List.filterMap_append,List.filterMap_map,List.filterMap_map]
  have hl (i : Fin m) : stubLabel (polygonOrder old stubs) (i.castAdd b).castSucc = none := by
    have pos : (i.castAdd b).castSucc = polygonOrder old stubs (.inl (old.symm i)) := by
      simp [polygonOrder, finSumFinEquiv_apply_left]
      rfl
    simp [pos,stubLabel]
  have hr (i : Fin b) : stubLabel (polygonOrder old stubs) (Fin.natAdd m i).castSucc =
      some (stubs.symm i.castSucc) := by
    have pos : (Fin.natAdd m i).castSucc = polygonOrder old stubs (.inr (stubs.symm i.castSucc)) := by
      simp [polygonOrder, finSumFinEquiv_apply_right]
    simp [pos,stubLabel]
  have hnone : (List.finRange m).filterMap
      ((fun i : Fin (m+b) => stubLabel (polygonOrder old stubs) i.castSucc) ∘ Fin.castAdd b) = [] :=
    List.filterMap_eq_nil_iff.mpr (fun i _ => hl i)
  rw [hnone, List.nil_append]
  have hh : (fun i : Fin (m+b) => stubLabel (polygonOrder old stubs) i.castSucc) ∘ Fin.natAdd m =
      some ∘ (fun i : Fin b => stubs.symm i.castSucc) := funext hr
  rw [hh, List.filterMap_eq_map]

end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BoundedPatchReplacementTerm
section
/-! # An ordered tensor tree for a noncrossing wiring

The triangulation sums the states at the ends of its separators. Only the
positive-width wires need an edge in the triangulation. The last corner supplies
the distinguished root stub and the other stubs appear in polygon order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped Classical BigOperators

section

open PlanarPatch

namespace CornerReplacement

private def site (n i : ℕ) : Fin (n+1) := ⟨min i n, by omega⟩

private theorem site_val {n : ℕ} (i : Fin (n+1)) : site n i.val = i := by
  apply Fin.ext
  exact Nat.min_eq_left (by omega)

private theorem site_last (n : ℕ) : site n n = Fin.last n := site_val (Fin.last n)

/-- Read the distinguished boundary table as the single output of the root. -/
private theorem exists_rootTable {A V F I : Type*} [Field F] {d : V → ℕ} {v : V} {C : ℕ}
    (U : CornerTable (MvPolynomial I F) d A) (h : U.label = some v) (hc : U.FormulaBound C) :
    ∃ f : Fin (d v) → A → MvPolynomial I F, (∀ c a, HasFormula C (f c a)) ∧
      ∀ x, f (x v) = U.value x := by
  cases U with
  | scalar _ => cases h
  | stub v' u =>
    cases h
    exact ⟨fun c a => u a c, fun c a => hc a c, fun _ => rfl⟩

private theorem corner_cast {V B R : Type*} {d : V → ℕ} [CommSemiring R] {A : B → Type*}
    (U : ∀ i, CornerTable R d (A i)) (x : ∀ v, Fin (d v)) {i j : B} (h : i = j) (a : A i) :
    (U i).value x a = (U j).value x ((Equiv.cast (congrArg A h)) a) := by cases h; rfl

private theorem finRange_vals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

/-- A port graph whose nontrivial wires lie on a polygon triangulation is computed
by a single ordered tree, uniformly in the boundary indices. -/
theorem exists_tree {F I E V : Type*} [Field F] [Fintype E] {n D C M : ℕ}
    (G : PortGraph (Fin (n+1)) E) (A : E → Type*) [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)]
    [stateFinite : ∀ i, Fintype (G.State A i)]
    {d : V → ℕ} (U : ∀ i, CornerTable (MvPolynomial I F) d (G.State A i))
    (v : V) (hroot : (U (Fin.last n)).label = some v) (hn : 0 < n)
    (T : PlanarPatch.Triangulation 0 n)
    (hT : ∀ e, ¬ Subsingleton (A e) → G.sortedEnds e ∈ T.edges)
    (hstate : ∀ i, Fintype.card (G.State A i) ≤ M) (hpair : M * M ≤ D)
    (hlabel : ∀ i u, (U i).label = some u → d u ≤ D) (hformula : ∀ i, (U i).FormulaBound C) :
    ∃ t : OrderedTensorTree (MvPolynomial I F) d (d v),
      t.labels = (List.finRange n).filterMap (fun i => (U i.castSucc).label) ∧
      t.Bounded D ∧ t.height ≤ n ∧ t.FormulaBound (C+1) ∧
      ∀ x, t.eval x (x v) = tablePairing MvPolynomial.C (G.wiring (K := F) A)
        (fun i => (U i).value x) := by
  let S := fun i : ℕ => G.State A (site n i)
  let U' := fun i : ℕ => U (site n i)
  let read (i : Fin (n+1)) : S i.val ≃ G.State A i :=
    Equiv.cast (congrArg (G.State A) (site_val i))
  let edge := G.edgeFactor (K := MvPolynomial I F) A S (fun i => read i)
  have hroot' : (U' n).label = some v := by
    change (U (site n n)).label = some v
    rw [site_last]
    exact hroot
  obtain ⟨out, hcost, hout⟩ := exists_rootTable (U' n) hroot' (hformula _)
  let t := T.rootedTree S U' edge out
  refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
  · change (T.orderedTree S U' edge).labels = _
    rw [T.orderedTree_labels, Nat.sub_zero, ← List.range_eq_range', ← finRange_vals,
      List.filterMap_map]
    congr 1
    funext i
    change (U (site n i.castSucc.val)).label = _
    rw [site_val]
  · refine ⟨hlabel _ _ hroot, T.orderedTree_bounded S U' edge ?_ ?_⟩
    · intro i j _
      rw [Fintype.card_prod]
      exact (Nat.mul_le_mul (hstate _) (hstate _)).trans hpair
    · exact fun _ u _ _ h => hlabel _ u h
  · simpa using T.rootedTree_height_le S U' edge out
  · apply T.rootedTree_formulaBound S U' edge out (fun _ _ _ => hformula _) _ hcost
    intro i j _ a b
    unfold edge PortGraph.edgeFactor
    split
    · simpa using HasFormula.const (I := I) (1 : F)
    · simpa using HasFormula.const (I := I) (0 : F)
  · intro x
    rw [show t.eval x (x v) = _ from T.rootedTree_eval_partition hn S U' edge out x (x v)
      (fun j => (U' j).value x) (fun _ _ => rfl) (hout x)]
    unfold tablePairing
    let e := Equiv.piCongrRight read
    refine Finset.sum_nbij' e e.symm (fun _ _ => by simp)
      (fun _ _ => by simp) (fun a _ => e.symm_apply_apply a)
      (fun b _ => e.apply_symm_apply b) ?_
    intro a _
    have hw := G.wiring_eq_prod_edgeFactor (K := MvPolynomial I F) A S (fun i => read i) T hT
      (Triangulation.polygonState a)
    simp only [Triangulation.polygonState_fin] at hw
    change _ * _ = MvPolynomial.C (G.wiring A (e a)) * _
    rw [mul_comm, ← hw]
    apply congrArg₂ (· * ·)
    · change G.wiring A (e a) = MvPolynomial.C (G.wiring A (e a))
      unfold PortGraph.wiring
      split <;> simp_all
    · apply Finset.prod_congr (by ext; simp)
      intro i _
      exact corner_cast U x (site_val i) (a i)

end CornerReplacement

namespace ChordGraph

/-- A rooted polygon triangulation containing all positive-width chords. -/
theorem exists_support_triangulation {n : ℕ} (hn : 0 < n) (g : Widths (n+1))
    (hg : Noncrossing g) : ∃ T : PlanarPatch.Triangulation 0 n, ∀ e : Chord (n+1),
      g e ≠ 0 → (e.1.1.val, e.1.2.val) ∈ T.edges := by
  let W (a b : ℕ) := ∃ e : Chord (n+1), e.1.1.val = a ∧ e.1.2.val = b ∧ g e ≠ 0
  have hW : ∀ a b c d, W a c → W b d → a < b → b < c → c < d → False := by
    rintro _ _ _ _ ⟨⟨⟨a,c⟩,hac⟩, rfl, rfl, hp⟩ ⟨⟨⟨b,d⟩,hbd⟩,rfl,rfl,hq⟩ hab hbc hcd
    exact (hg (a := a) (b := b) (c := c) (d := d) hab hbc hcd).elim hp hq
  obtain ⟨T,hT⟩ := PlanarPatch.exists_triangulation W hW 0 n hn
  exact ⟨T, fun e he => hT _ _ (Nat.zero_le _) e.2 (by have := e.1.2.isLt; omega)
    ⟨e,rfl,rfl,he⟩⟩

set_option maxHeartbeats 600000 in
/-- The transformed tables of a straightening term admit a single ordered tree.
The load bound controls both endpoints of every separator, giving width `8*w`. -/
theorem noncrossing_term_tree {n w C : ℕ} {F I V : Type*} [Field F] {d : V → ℕ}
    (hn : 0 < n) (g : Widths (n+1)) (hg : Noncrossing g)
    (hload : ∀ i, load i g ≤ 4*w)
    (U : ∀ i, CornerTable (MvPolynomial I F) d ((raw F g).Leg i))
    (v : V) (hroot : (U (Fin.last n)).label = some v)
    (hlabel : ∀ i u, (U i).label = some u → d u ≤ 2^(8*w))
    (hformula : ∀ i, (U i).FormulaBound C) :
    ∃ t : OrderedTensorTree (MvPolynomial I F) d (d v),
      t.labels = (List.finRange n).filterMap (fun i => (U i.castSucc).label) ∧
      t.Bounded (2^(8*w)) ∧ t.height ≤ n ∧ t.FormulaBound (C+1) ∧
      ∀ x, t.eval x (x v) = tablePairing MvPolynomial.C (raw F g).coeff
        (fun i => (U i).value x) := by
  obtain ⟨T, hT⟩ := exists_support_triangulation hn g hg
  have hc := CornerReplacement.exists_tree (D := 2^(8*w)) (C := C) (M := 2^(4*w))
    (F := F) (I := I) (d := d) (stateFinite := (raw F g).finiteLeg) (portGraph (n+1)) (Index g) U v hroot hn T
  refine hc ?_ ?_ ?_ hlabel hformula
  · intro e he
    have hp : g e ≠ 0 := by
      intro hz
      apply he
      simp only [Index, hz, pow_zero]
      infer_instance
    simpa [PortGraph.sortedEnds,portGraph, Nat.min_eq_left e.2.le, Nat.max_eq_right e.2.le]
      using hT e hp
  · intro i
    exact (card_state g i).le.trans (Nat.pow_le_pow_right (by decide) (hload i))
  · rw [← pow_add, show 4*w+4*w=8*w by omega]

end ChordGraph
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SquareExponent
section
/-! # Tensor powers and the square arithmetic exponent -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation Filter
open scoped Topology

noncomputable section

/-- Polynomial rank growth at unit wire weights bounds the asymptotic rank of
each fixed square format, after taking roots along tensor powers. -/
theorem square_asymptoticRank_le_of_rank_growth (F : Type*) [Field F] {n : ℕ} (hn : 0 < n)
    {ω : ℝ} (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (tensorRank (matrixTensor F (wireDimension N 1) (wireDimension N 1) (wireDimension N 1)) : ℝ)
        ≤ C * (N : ℝ) ^ (ω + ε)) :
    asymptoticRank (matrixTensor F n n n) ≤ (n : ℝ) ^ ω := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hcont : Continuous fun ε : ℝ => (n : ℝ) ^ (ω + ε) :=
    (Real.continuous_const_rpow hn').comp (continuous_const.add continuous_id)
  have hlim : Tendsto (fun ε : ℝ => (n : ℝ) ^ (ω + ε)) (𝓝[>] 0) (𝓝 ((n : ℝ) ^ ω)) := by
    simpa using (hcont.continuousAt (x := 0) |>.continuousWithinAt (s := Set.Ioi 0)).tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨C, hC, hbound⟩ := hgrowth ε hε
  let r := (n : ℝ) ^ (ω + ε)
  have wd (N : ℕ) : wireDimension N 1 = N := by simp [wireDimension]
  have hr : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hroot : Tendsto (fun k : ℕ => C ^ ((k : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero, Function.comp_def] using
      (Real.continuousAt_const_rpow (a := C) (b := 0) hC.ne').tendsto.comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  apply le_of_tendsto_of_tendsto (tendsto_tensorRank_power_root _)
    (show Tendsto (fun k : ℕ => C ^ ((k : ℝ)⁻¹) * r) atTop (𝓝 r) by simpa using hroot.mul_const r)
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
  have hg : (tensorRank (Tensor.power (matrixTensor F n n n) k) : ℝ) ≤ C * r ^ k := by
    rw [tensorRank_matrixTensor_power]
    have hb := hbound (n ^ k) (Nat.one_le_pow _ _ hn)
    rw [wd] at hb
    simpa only [Nat.cast_pow,
      ← Real.rpow_natCast_mul (Nat.cast_nonneg n), mul_comm (k : ℝ), Real.rpow_mul_natCast
      (Nat.cast_nonneg n)] using hb
  calc
    _ ≤ (C * r ^ k) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hg (by positivity)
    _ = _ := by rw [Real.mul_rpow hC.le (pow_nonneg hr _), Real.pow_rpow_inv_natCast hr hk]

/-- Formal square circuits bound asymptotic rank over their ground field. -/
theorem square_asymptoticRank_le_rpow_formalOmega (F : Type*) [Field F] {n : ℕ} (hn : 0 < n) :
    asymptoticRank (matrixTensor F n n n) ≤ (n : ℝ) ^ formalOmega F 1 1 1 :=
  square_asymptoticRank_le_of_rank_growth F hn
    (formalOmega_admissible F (by norm_num) (by norm_num) (by norm_num)).rank_growth

/-- A uniform bound on the exponent from each finite square rank formula also holds
for the asymptotic rank, by applying it at each power of the fixed order. -/
theorem rpow_formalOmega_le_asymptoticRank (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ formalOmega F 1 1 1 ≤ asymptoticRank (matrixTensor F n n n) := by
  apply le_ciInf
  intro k
  rw [tensorRank_matrixTensor_power]
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity)
    (show 0 < (k : ℝ) + 1 by positivity)).mpr
  rw [← Nat.cast_succ, Real.rpow_natCast, Real.rpow_pow_comm (Nat.cast_nonneg n), ← Nat.cast_pow]
  apply rpow_formalOmega_le_tensorRank
  exact hn.trans (le_self_pow (by omega) (by omega))

/-- At every square order at least two, asymptotic rank equals the order
raised to the formal arithmetic exponent over the same field. -/
theorem square_asymptoticRank_eq_rpow_formalOmega (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    asymptoticRank (matrixTensor F n n n) = (n : ℝ) ^ formalOmega F 1 1 1 :=
  le_antisymm (square_asymptoticRank_le_rpow_formalOmega F (by omega))
    (rpow_formalOmega_le_asymptoticRank F hn)

/-- The square arithmetic exponent, defined by formal identities, depends only
on the characteristic of the field. -/
theorem formalOmega_square_eq_of_ringChar_eq (F E : Type*) [Field F] [Field E]
    (hchar : ringChar F = ringChar E) : formalOmega F 1 1 1 = formalOmega E 1 1 1 := by
  have h := asymptoticRank_matrixTensor_eq_of_ringChar_eq F E hchar 2 2 2
  rw [square_asymptoticRank_eq_rpow_formalOmega F (by decide),
      square_asymptoticRank_eq_rpow_formalOmega E (by decide)] at h
  exact (Real.rpow_right_inj (by norm_num) (by norm_num)).mp h

/-- The finite asymptotic-rank radical inequality at order two alone would force
the superquadratic arithmetic lower bound over the same field. -/
theorem formalOmega_square_lower_bound_of_order_two (F : Type*) [Field F]
    (h : RadicalTest (fun _ => 2) (Real.logb 2 (asymptoticRank (matrixTensor F 2 2 2)))) :
    3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 := by
  rw [square_asymptoticRank_eq_rpow_formalOmega F (by decide), Nat.cast_ofNat,
    Real.logb_rpow (by norm_num) (by norm_num)] at h
  exact square_lower_bound h

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CircuitRankSpecialization
section
/-! # Specializing a rational matrix multiplication circuit

The decomposition extracted at the generic input satisfies the matrix tensor's
coefficient equations. These equations have a solution of the same length over
the algebraic closure of the ground field, including when that field is finite.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

private theorem matrixTensor_map (F L : Type*) [Field F] [Field L] [Algebra F L]
    (a b c : ℕ) :
    (fun x y z => algebraMap F L (matrixTensor F a b c x y z)) = matrixTensor L a b c := by
  funext x y z
  simp [matrixTensor, Tensor.matrixCoefficients, apply_ite]

/-- The matrix tensor over the algebraic closure has rank at most its rank
over the rational function field of the input coordinates. -/
theorem matrix_tensorRank_algebraicClosure_le_fractionRing (F I : Type*) [Field F]
    (a b c : ℕ) :
    tensorRank (matrixTensor (AlgebraicClosure F) a b c) ≤
      tensorRank (matrixTensor (FractionRing (MvPolynomial I F)) a b c) := by
  let K := FractionRing (MvPolynomial I F)
  let : Algebra F K := ((algebraMap (MvPolynomial I F) K).comp MvPolynomial.C).toAlgebra
  have h : Tensor.RankAtMost (fun x y z => algebraMap F K (matrixTensor F a b c x y z))
      (tensorRank (matrixTensor K a b c)) := by
    rw [matrixTensor_map]
    exact rankAtMost_tensorRank _
  apply tensorRank_le_of_rankAtMost
  rw [← matrixTensor_map F (AlgebraicClosure F)]
  exact rankAtMost_of_extension_to_algClosed (AlgebraicClosure F) h

variable {F : Type*} [Field F] {a b c : ℕ} {P : RationalMatrixAlgorithm F a b c}

/-- Each product or quotient contributes at most two simple tensors after
specializing the generic-input decomposition to the algebraic closure. -/
theorem algebraicClosure_rank_le_twice_productQuotientCount (h : P.Correct) :
    tensorRank (matrixTensor (AlgebraicClosure F) b c a) ≤
      2 * P.program.productQuotientCount :=
  (matrix_tensorRank_algebraicClosure_le_fractionRing F (Arithmetic.MatrixInput a b c) b c a).trans
    (matrixTensor_rank_le_twice_productQuotientCount h)

/-- Ordinary rank over the algebraic closure is bounded by twice the formal
arithmetic cost, with division allowed. -/
theorem algebraicClosure_rank_le_twice_cost (h : P.Correct) :
    tensorRank (matrixTensor (AlgebraicClosure F) b c a) ≤ 2 * P.cost :=
  (algebraicClosure_rank_le_twice_productQuotientCount h).trans
    (Nat.mul_le_mul_left 2 P.program.productQuotientCount_le_cost)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.DivisionExponent
section
/-! # The lower bound for circuits allowing division

For quotient gates, rank is controlled after extending scalars to the
algebraic closure. The finite rank bound there can therefore be used for
circuits defined over the original ground field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

/-- Admissible arithmetic exponents when division by nonzero rational functions is allowed. -/
def DivisionAdmissibleExponent (F : Type*) [Field F] (w12 w23 w31 τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ P : RationalMatrixAlgorithm F (wireDimension N w31) (wireDimension N w12) (wireDimension N w23),
      P.Correct ∧ (P.cost : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)

/-- The arithmetic exponent with division gates. -/
def divisionOmega (F : Type*) [Field F] (w12 w23 w31 : ℝ) : ℝ :=
  sInf {τ : ℝ | DivisionAdmissibleExponent F w12 w23 w31 τ}

theorem FormalAdmissibleExponent.toDivision {F : Type*} [Field F] {w12 w23 w31 τ : ℝ}
    (hτ : FormalAdmissibleExponent F w12 w23 w31 τ) :
    DivisionAdmissibleExponent F w12 w23 w31 τ := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hτ ε hε
  refine ⟨C, hC, fun N hN => ?_⟩
  obtain ⟨P, hP, hcost⟩ := hbound N hN
  exact ⟨.ofDivisionFree P, RationalMatrixAlgorithm.correct_ofDivisionFree hP, by simpa using hcost⟩

section RankBound

variable {F : Type*} [Field F]
variable (hfinite : ∀ (x y z : ℕ), 0 < x → 0 < y → 0 < z →
  RadicalTest (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
    (Real.logb 2 (tensorRank (matrixTensor (AlgebraicClosure F) x y z))))

theorem DivisionAdmissibleExponent.rank_growth {w12 w23 w31 τ : ℝ}
    (hτ : DivisionAdmissibleExponent F w12 w23 w31 τ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (tensorRank (matrixTensor (AlgebraicClosure F) (wireDimension N w12) (wireDimension N w23)
        (wireDimension N w31)) : ℝ) ≤ C * (N : ℝ) ^ (τ + ε) := by
  obtain ⟨C, hC, hc⟩ := hτ ε hε
  refine ⟨2 * C, by positivity, ?_⟩
  intro N hN
  obtain ⟨P, hP, hPCost⟩ := hc N hN
  calc
    _ ≤ (2 : ℝ) * P.cost := by exact_mod_cast algebraicClosure_rank_le_twice_cost hP
    _ ≤ 2 * (C * (N : ℝ) ^ (τ + ε)) := by linarith only [hPCost]
    _ = _ := by ring

include hfinite

/-- The rectangular radical test for division circuits follows from the finite rank bound
over the algebraic closure. -/
theorem divisionOmega_radicalTest_of_rank_bound {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) :
    RadicalTest (loads w12 w23 w31) (divisionOmega F w12 w23 w31) := by
  apply radicalTest_sInf_of_matrix_rank_growth hfinite h12 h23 h31
    (S := {τ | DivisionAdmissibleExponent F w12 w23 w31 τ})
    ⟨_, (formalAdmissibleExponent_naive F h12 h23 h31).toDivision⟩
  exact fun _ hτ => DivisionAdmissibleExponent.rank_growth hτ

theorem divisionOmega_square_lower_bound_of_rank_bound :
    3 / Real.sqrt 2 ≤ divisionOmega F 1 1 1 := by
  apply square_lower_bound
  simpa only [unit_weight_loads] using divisionOmega_radicalTest_of_rank_bound hfinite
    (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)

end RankBound

/-- Division by nonzero rational functions does not change the square arithmetic
exponent over any field. A quotient circuit controls rank over the algebraic
closure. Tensor powers recover the ground-field exponent from that rank bound. -/
theorem divisionOmega_square_eq_formalOmega (F : Type*) [Field F] :
    divisionOmega F 1 1 1 = formalOmega F 1 1 1 := by
  let S := {τ : ℝ | DivisionAdmissibleExponent F 1 1 1 τ}
  have hω : DivisionAdmissibleExponent F 1 1 1 (formalOmega F 1 1 1) :=
    (formalOmega_admissible F (by norm_num) (by norm_num) (by norm_num)).toDivision
  have hlower (τ : ℝ) (hτ : τ ∈ S) : formalOmega F 1 1 1 ≤ τ := by
    apply (Real.rpow_le_rpow_left_iff (show (1 : ℝ) < 2 by norm_num)).mp
    have h := square_asymptoticRank_le_of_rank_growth (AlgebraicClosure F) (n := 2)
      (by decide) (DivisionAdmissibleExponent.rank_growth hτ)
    rw [asymptoticRank_matrixTensor_baseChange F (AlgebraicClosure F),
      square_asymptoticRank_eq_rpow_formalOmega F (by decide)] at h
    exact h
  exact le_antisymm (csInf_le (s := S) ⟨_, fun τ hτ => hlower τ hτ⟩ hω)
    (le_csInf (s := S) ⟨_, hω⟩ hlower)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.RankFromBook
section
/-! # From a spectral book to the rank and arithmetic inequalities -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

open scoped Classical NNReal

/-- The rank test requires only the distances of the three pages. The universal
triangle upper bound controls each tip together with the endpoints of the spine. -/
def SpectralPlacementPrices.toPlanarBookPrices {F : Type} [Field F]
    (P : SpectralPlacementPrices F (Book ℝ)) :
    PlanarBookPrices F where
  diagonal := P.diagonal
  monotone := P.diagonal_mono
  submodular := P.intersectingSubmodular
  base := by
    have h := (P.diagonal_pair (bookSpine (-1)) (bookSpine 1)).trans bookSpine_dist
    convert h using 1
    apply congrArg P.diagonal
    ext x
    simp [bookBase]
  triangle r i := by
    have h := P.diagonal_triangle_le_half_perimeter (bookSpine (-1)) (bookSpine 1) (bookTip r i)
    convert h using 1
    apply congrArg P.diagonal
    ext x
    simp [bookBase, or_comm, or_left_comm]
  wires r hr := by
    let e : Fin 3 ↪ Book ℝ := ⟨bookTip r, by
      intro i j h
      by_contra hij
      have hd := bookTip_dist r hij
      rw [h, dist_self] at hd
      have hi : 0 < (r i : ℝ) := hr i
      have hj : 0 < (r j : ℝ) := hr j
      linarith⟩
    convert P.placedWires e using 1
    congr 2
    exact Subsingleton.elim _ _

/-- A proof of the asymptotic inequality in one field gives all three rank
bounds in *every* field of its characteristic. Only the asymptotic rank needs
to be transported between the fields. -/
theorem rectangularRankBound_of_same_characteristic {E F : Type*} [Field E] [Field F]
    (hchar : ringChar E = ringChar F)
    (h : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      RadicalTest (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
        (Real.logb 2 (asymptoticRank (matrixTensor E x y z)))) :
    RectangularRankBound F := by
  intro x y z hx hy hz
  dsimp only
  have ha := h x y z hx hy hz
  rw [asymptoticRank_matrixTensor_eq_of_ringChar_eq E F hchar] at ha
  have hn : 0 < max (z * x) (max (x * y) (y * z)) :=
    lt_of_lt_of_le (Nat.mul_pos hz hx) (le_max_left _ _)
  have hp := (Nat.cast_pos.mpr hn).trans_le (matrix_flattening_le_asymptoticRank F hx hy hz)
  have hlog (q : ℕ) (hq : 0 < q) := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (Nat.one_le_cast.mpr hq)
  have hm := loads_nonneg (hlog x hx) (hlog y hy) (hlog z hz)
  have hcomp := asymptoticRank_le_geometricBorderRank (matrixTensor F x y z)
  have hb := (ha.heightTest hm).mono (Real.logb_le_logb_of_le (by norm_num) hp hcomp)
  exact ⟨ha, hb.radicalTest hm, (hb.mono (Real.logb_le_logb_of_le (by norm_num)
    (hp.trans_le hcomp) (Nat.cast_le.mpr (geometricBorderRank_le_tensorRank _)))).radicalTest hm⟩

theorem RectangularRankBound.of_ringChar_eq {E F : Type*} [Field E] [Field F]
    (h : RectangularRankBound E) (hchar : ringChar E = ringChar F) : RectangularRankBound F :=
  rectangularRankBound_of_same_characteristic hchar (fun x y z hx hy hz => (h x y z hx hy hz).1)

/-- Both arithmetic models satisfy the same square lower bound once the finite
rectangular theorem is known over the field. -/
theorem RectangularRankBound.square_exponents {F : Type*} [Field F] (h : RectangularRankBound F) :
    3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 ∧ 3 / Real.sqrt 2 ≤ divisionOmega F 1 1 1 := by
  have hω := formalOmega_square_lower_bound_of_rank_bound
    (fun x y z hx hy hz => (h x y z hx hy hz).2.2)
  exact ⟨hω, (divisionOmega_square_eq_formalOmega F).symm ▸ hω⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ParseCircuit
section
/-! # Realizing degree components of all bounded circuits by a single parse table -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
open scoped Classical

noncomputable section
variable {K σ : Type*} [CommRing K] [Fintype σ]

/-- One choice of parameters gives every positive-degree gate component through the cutoff. -/
theorem exists_parseForm_register {r n : ℕ} (p : Program K σ r) :
    ∃ x : ParseParameter n (Fin r) σ → K, ∀ k < n, ∀ g,
      parseForm x k g = homogeneousComponent (k+1) (registerPolynomial p g) := by
  choose lin hlin using exists_parse_linear p
  choose prod hprod using exists_parse_product p
  let x : ParseParameter n (Fin r) σ → K := Sum.elim
    (fun v ↦ lin v.1 v.2)
    (fun ⟨g, d, e, a, b⟩ ↦ if h : e.val < d.val + 1 then prod g d.val (⟨e.val,h⟩,a,b) else 0)
  refine ⟨x, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk g
    cases k with
    | zero => exact (parseForm_zero x g).trans (hlin g).symm
    | succ k =>
      rw [parseForm_succ, hprod g k]
      apply Finset.sum_congr rfl
      intro q _
      rcases q with ⟨e,a,b⟩
      have he := e.isLt
      have h₁ : Fin.ofNat (n+1) k = ⟨k, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h₂ : Fin.ofNat (n+1) e.val = ⟨e.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      dsimp only [Prod.fst, Prod.snd]
      rw [ih _ he (by omega), ih _ (Nat.lt_succ_of_le (Nat.sub_le _ _)) (by omega), h₁, h₂]
      simp only [x, Sum.elim_inr, dite_eq_left he]

/-- The fixed integral degree-`n` parse map evaluated over `F`. The output slot is zero for
every circuit with the given size budget. -/
def parseImage (F σ : Type*) [Field F] [Fintype σ] (n s : ℕ) : Set (DegreeMonomial σ n → F) :=
  Set.range fun x : ParseParameter n (Fin (3*s+3)) σ → F ↦
    fun m ↦ eval₂ (Int.castRingHom F) x (parseCoordinates n (0 : Fin (3*s+3)) m)

/-- The integral table contains every degree component attainable with the gate budget. -/
theorem circuitCoefficientVectors_subset_parseImage (F σ : Type*) [Field F] [Fintype σ]
    {n s : ℕ} (hn : 0 < n) : circuitCoefficientVectors F σ n s ⊆ parseImage F σ n s := by
  rintro v ⟨r, p, o, hs, rfl⟩
  obtain ⟨q, hq⟩ := exists_fixed_register_program p o hs
  obtain ⟨x, hx⟩ := exists_parseForm_register (n := n) q
  refine ⟨x, ?_⟩
  funext m
  change eval₂ (Int.castRingHom F) x (parseCoordinates n (0 : Fin (3*s+3)) m) = _
  rw [eval₂_parseCoordinates (0 : Fin (3*s+3)) m x, hx _ (by omega), show n - 1 + 1 = n by omega, hq]
  exact congrFun (degreeCoefficientVector_homogeneousComponent n (registerPolynomial p o)) m

/-- Small degree-component border size puts the full coefficient vector in the closure of
one polynomial map, uniformly in the circuit topology. -/
theorem DegreeBorderSizeAtMost.mem_parseClosure {F σ : Type*} [Field F] [Fintype σ]
    {n s : ℕ} {f : MvPolynomial σ F} (h : DegreeBorderSizeAtMost n s f) (hn : 0 < n) :
    degreeCoefficientVector n (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) ∈
      zeroLocus (AlgebraicClosure F) (vanishingIdeal (AlgebraicClosure F)
        (parseImage (AlgebraicClosure F) σ n s)) :=
  zeroLocus_anti_mono (vanishingIdeal_anti_mono (circuitCoefficientVectors_subset_parseImage _ _ hn)) h

/-- Every coefficient of the signed witness has one common parse-table border approximation. -/
theorem signedWitness_mem_parseClosure (F : Type*) [Field F] {n s : ℕ}
    (hn : 0 < n) (h : degreeBorderSize n (signedWitnessPolynomial F n) ≤ s) :
    degreeCoefficientVector n (signedWitnessPolynomial (AlgebraicClosure F) n) ∈
      zeroLocus (AlgebraicClosure F) (vanishingIdeal (AlgebraicClosure F)
        (parseImage (AlgebraicClosure F) (Fin n × Bool) n s)) := by
  have hmap : MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (signedWitnessPolynomial F n) =
      signedWitnessPolynomial (AlgebraicClosure F) n := by simp [signedWitnessPolynomial]
  exact hmap ▸ ((degreeBorderSize_le_iff n s _).mp h).mem_parseClosure hn

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedQueries
section
/-! # Coefficient queries for the signed universal polynomial

An input word selects one variable from each pair. Projecting to the coordinates
of these monomials recovers the signed path sums, also for points in an image closure.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MvPolynomial

noncomputable section

/-- The degree-`n` monomial selecting the variable `Z_{i,x_i}` at every position. -/
def signedQueryMonomial {n : ℕ} (x : Fin n → Bool) : DegreeMonomial (Fin n × Bool) n :=
  ⟨∑ i, Finsupp.single (i, x i) 1, by simp [map_sum, Finsupp.degree_single]⟩

theorem signedQueryMonomial_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    (signedQueryMonomial x).val (i, b) = if x i = b then 1 else 0 := by
  classical
  simp only [signedQueryMonomial, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · simp [Finsupp.single_apply, Prod.mk.injEq]
  · intro j _ hji
    simp [Prod.mk.injEq, hji]
  · simp

theorem signedQueryMonomial_injective (n : ℕ) :
    Function.Injective (signedQueryMonomial (n := n)) := by
  intro x y h
  funext i
  have hi := congrArg (fun m : DegreeMonomial (Fin n × Bool) n ↦ m.val (i, x i)) h
  simpa [signedQueryMonomial_apply, eq_comm] using hi

/-- The addressed coefficient is exactly the signed path count, reduced in the given ring. -/
theorem coeff_signedWitnessPolynomial (R : Type*) [CommRing R] {n : ℕ} (x : Fin n → Bool) :
    (signedWitnessPolynomial R n).coeff (signedQueryMonomial x).val = (signedWitness x : R) := by
  classical
  have term (y : Fin n → Bool) :
      C (signedWitness y : R) * ∏ i, X (i, y i) =
        monomial (signedQueryMonomial y).val (signedWitness y : R) :=
    (monomial_sum_index _ _ _).symm
  have eq {y z : Fin n → Bool} :
      (signedQueryMonomial y).val = (signedQueryMonomial z).val ↔ y = z :=
    Subtype.val_injective.eq_iff.trans (signedQueryMonomial_injective n).eq_iff
  simp only [signedWitnessPolynomial, coeff_sum, term, coeff_monomial, eq]
  simp

/-- Coordinate selection sends a point in an affine Zariski closure into the closure
of the selected coordinates of the original set. -/
theorem selectedCoordinates_mem_closure {K ι τ : Type*} [Field K] (f : τ → ι)
    {S : Set (ι → K)} {x : ι → K} (hx : x ∈ zeroLocus K (vanishingIdeal K S)) :
    x ∘ f ∈ zeroLocus K (vanishingIdeal K ((fun y : ι → K ↦ y ∘ f) '' S)) := by
  intro p hp
  change eval (x ∘ f) p = 0
  rw [← eval_rename f x p]
  apply hx
  intro y hy
  change eval y (rename f p) = 0
  rw [eval_rename]
  exact hp _ ⟨y, hy, rfl⟩

/-- Any full coefficient closure containing the witness projects to a closure containing
the vector of signed path sums. -/
theorem signedQueries_mem_closure {K : Type*} [Field K] {n : ℕ}
    {S : Set (DegreeMonomial (Fin n × Bool) n → K)}
    (h : degreeCoefficientVector n (signedWitnessPolynomial K n) ∈
      zeroLocus K (vanishingIdeal K S)) :
    (fun x : Fin n → Bool ↦ (signedWitness x : K)) ∈ zeroLocus K
      (vanishingIdeal K ((fun y ↦ y ∘ signedQueryMonomial) '' S)) := by
  simpa only [Function.comp_def, degreeCoefficientVector, coeff_signedWitnessPolynomial] using
    selectedCoordinates_mem_closure signedQueryMonomial h

/-- The integral parse-table coefficient polynomial queried by an input word. -/
def signedQueryCoordinate {n : ℕ} (s : ℕ) (x : Fin n → Bool) :
    MvPolynomial (ParseParameter n (Fin (3*s+3)) (Fin n × Bool)) ℤ :=
  parseCoordinates n (0 : Fin (3*s+3)) (signedQueryMonomial x)

/-- A small circuit in the border model places the signed path counts in the closure of
the simultaneous evaluations of the integral query polynomials. -/
theorem signedQueries_mem_parseClosure (F : Type*) [Field F] {n s : ℕ}
    (hn : 0 < n) (hs : degreeBorderSize n (signedWitnessPolynomial F n) ≤ s) :
    (fun x : Fin n → Bool ↦ (signedWitness x : AlgebraicClosure F)) ∈
      zeroLocus (AlgebraicClosure F) (vanishingIdeal (AlgebraicClosure F)
        (Set.range fun a : ParseParameter n (Fin (3*s+3)) (Fin n × Bool) → AlgebraicClosure F ↦
          fun x ↦ eval₂ (Int.castRingHom (AlgebraicClosure F)) a (signedQueryCoordinate s x))) := by
  have h := signedQueries_mem_closure (signedWitness_mem_parseClosure F hn hs)
  simpa only [parseImage, ← Set.range_comp, Function.comp_def, signedQueryCoordinate] using h

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.VNP.BorderStretchReduction
section
/-! # Reduction of the border stretch bound to effective pins and the programmed contraction

The two remaining constructions have distinct quantifiers. Descent and residue extraction supply
one bounded entry computation from membership in a parse-map image closure. Shortening has to
simulate every such computation with any specified distinguished index. The program in this
second assertion receives the index and entry routine, without access to the residue vector.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace VNP

open MvPolynomial Filter Matrix

noncomputable section

abbrev Query (n : ℕ) := Fin n → Bool
abbrev Parameter (n s : ℕ) := ParseParameter n (Fin (3*s+3)) (Fin n × Bool)

/-- The full degree-`n` coefficient vector belongs to the closure of the homogeneous parse
map. The descent construction uses all these coefficients in its finite slice equations. -/
def InParseBoundary (k : Type*) [Field k] (n s : ℕ) : Prop :=
  degreeCoefficientVector n (signedWitnessPolynomial (AlgebraicClosure k) n) ∈
    zeroLocus (AlgebraicClosure k) (vanishingIdeal (AlgebraicClosure k)
      (parseImage (AlgebraicClosure k) (Fin n × Bool) n s))

/-- Source and target for the polynomial substitution before any geometric wiring changes. -/
def queryPolynomial (E : Type*) [Field E] {n : ℕ} (s : ℕ) (x : Query n) :
    MvPolynomial (Parameter n s) E := map (Int.castRingHom E) (signedQueryCoordinate s x)

variable {k E : Type*} [Field k] [Field E] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]
    {σ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A single signed counting machine and advice string compute every requested prime-field
entry. The address encoding and the bit and step budgets are fixed before a table is supplied.
The `0,1` machines of the residue-pins lemma are instances of these signed computations. -/
def EntryRoutine (address : (σ →₀ ℕ) → E → ι → ι → List Bool) (L bits steps : ℕ)
    (W : (σ →₀ ℕ) → E →ₗ[ZMod p] Matrix ι ι (ZMod p)) : Prop :=
  ∃ (program : SignedMachine.Program) (advice : List Bool), ProgramCode.WellFormed program ∧
    (ProgramCode.encode program).length + advice.length ≤ bits ∧
    ∀ μ : σ →₀ ℕ, μ.degree ≤ L → ∀ a i j,
      W μ a i j = (SignedMachine.pathSum program
        (ProgramCode.encode program ++ advice ++ address μ a i j) steps : ZMod p)

variable (E) (n s : ℕ) (ι)

/-- The arithmetic assertion furnished by the effective residue-pins construction for the
integral parse coordinates. The distinguished nonzero index is chosen only after the vector. -/
def HasEffectiveQueryPins
    (address : (Parameter n s →₀ ℕ) → E → ι → ι → List Bool) (L bits steps : ℕ) : Prop :=
  ∃ (W : (Parameter n s →₀ ℕ) → E →ₗ[ZMod p] Matrix ι ι (ZMod p)) (Ω : ι → ZMod p),
    Ω ≠ 0 ∧ EntryRoutine address L bits steps W ∧
    ∀ G : MvPolynomial (Query n) (ZMod p), (aeval (queryPolynomial E s) G).totalDegree ≤ L →
      pinMatrix W (aeval (queryPolynomial E s) G) *ᵥ Ω =
        eval (fun x => (signedWitness x : ZMod p)) G • Ω

/-- The weighted program assertion for all entry routines within the fixed budgets.
`assign i` labels precisely the retained terms in the expanded contraction for row `i`. -/
def CanProgramWeightedContraction
    (address : (Parameter n s →₀ ℕ) → E → ι → ι → List Bool) (L bits steps : ℕ) : Prop :=
  ∀ (W : (Parameter n s →₀ ℕ) → E →ₗ[ZMod p] Matrix ι ι (ZMod p)),
    EntryRoutine address L bits steps W → ∀ H : ι,
    ∃ (G : ι → MvPolynomial (Query n) (ZMod p)) (count : ι → ℕ)
      (μ : (i : ι) → Fin (count i) → Parameter n s →₀ ℕ) (a : (i : ι) → Fin (count i) → E),
      (∀ i, (aeval (queryPolynomial E s) (G i)).totalDegree ≤ L) ∧
      (∀ i, aeval (queryPolynomial E s) (G i) = ∑ e, monomial (μ i e) (a i e)) ∧
      ∀ j, eval (fun x => (signedWitness x : ZMod p)) (G j) = (if j = H then 1 else 0) +
        ∑ i, ∑ e, W (μ i e) (a i e) i j

/-- One effective residue readout rules out the corresponding universal programmed contraction. -/
theorem effectivePins_exclude_programmedContraction
    (address : (Parameter n s →₀ ℕ) → E → ι → ι → List Bool) (L bits steps : ℕ)
    (hpins : HasEffectiveQueryPins (p := p) E ι n s address L bits steps) :
    ¬ CanProgramWeightedContraction (p := p) E ι n s address L bits steps := by
  classical
  intro hprogram
  obtain ⟨W, Ω, hn, hentry, heigen⟩ := hpins
  obtain ⟨H, hH⟩ : ∃ i, Ω i ≠ 0 := by simpa [funext_iff] using hn
  obtain ⟨G, count, μ, a, hdeg, hexp, hpr⟩ := hprogram W hentry H
  exact boundary_program_impossible W Ω H hH (queryPolynomial E s) _ G L hdeg heigen _ μ a hexp hpr

/-- When descent yields effective pins from the image closure and shortening supplies the
program, the size bound fails for the actual signed witness at this length. -/
theorem signedWitness_size_gt_of_programmed_pins
    (address : (Parameter n s →₀ ℕ) → E → ι → ι → List Bool) (L bits steps : ℕ) (hn : 0 < n)
    (hdescent : InParseBoundary k n s → HasEffectiveQueryPins (p := p) E ι n s address L bits steps)
    (hprogram : CanProgramWeightedContraction (p := p) E ι n s address L bits steps) :
    s < degreeBorderSize n (signedWitnessPolynomial k n) := by
  by_contra! hs
  exact effectivePins_exclude_programmedContraction E ι n s address L bits steps
    (hdescent (signedWitness_mem_parseClosure k hn hs)) hprogram

/-- Excluding the parse boundary at the manuscript's integer budget gives the real
stretched-exponential degree-component lower bound at every sufficiently large length. -/
theorem signedWitnessHardness_of_excluded_parseBoundaries (k : Type*) [Field k] (ε : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, ¬ InParseBoundary k n ⌊(2 : ℝ) ^ ((n : ℝ) ^ ε)⌋₊) :
    SignedWitnessHardness k ε := by
  filter_upwards [h, eventually_gt_atTop 0] with n h hn
  change _ ≤ (degreeBorderSize n (signedWitnessPolynomial k n) : ℝ)
  apply le_of_lt
  apply (Nat.floor_lt (by positivity)).mp
  apply lt_of_not_ge
  intro hs
  exact h (signedWitness_mem_parseClosure k hn hs)

/-- A fixed finite encoding of the reduction prime, extension-field coefficients, pin indices,
and machine resource limits. The encoding is shared by descent and the programmed simulation. -/
structure PinLayout (n s : ℕ) where
  prime : ℕ
  prime_fact : Fact prime.Prime
  extensionDegree : ℕ
  degree_pos : 0 < extensionDegree
  indices : ℕ
  degreeLimit : ℕ
  adviceBits : ℕ
  steps : ℕ
  address : (Parameter n s →₀ ℕ) → @GaloisField prime prime_fact extensionDegree →
    Fin indices → Fin indices → List Bool

namespace PinLayout

variable {n s : ℕ}

def hasPins (P : PinLayout n s) : Prop :=
  letI := P.prime_fact
  HasEffectiveQueryPins (p := P.prime) (GaloisField P.prime P.extensionDegree)
    (Fin P.indices) n s P.address P.degreeLimit P.adviceBits P.steps

def canProgram (P : PinLayout n s) : Prop :=
  letI := P.prime_fact
  CanProgramWeightedContraction (p := P.prime) (GaloisField P.prime P.extensionDegree)
    (Fin P.indices) n s P.address P.degreeLimit P.adviceBits P.steps

theorem incompatible (P : PinLayout n s) (hpins : P.hasPins) : ¬ P.canProgram := by
  let := P.prime_fact
  exact effectivePins_exclude_programmedContraction _ _ n s _ _ _ _ hpins

/-- Positive characteristic retains the original prime. In characteristic zero a different
reduction prime is allowed at each input length. -/
def carriesReducedBoundary (P : PinLayout n s) (k : Type*) [Field k] : Prop :=
  letI := P.prime_fact
  (ringChar k = 0 ∨ P.prime = ringChar k) ∧ InParseBoundary (ZMod P.prime) n s

end PinLayout

/-- The integer size cutoff in the border-stretch contradiction. -/
noncomputable def stretchBudget (ε : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ) ^ ε)⌋₊

/-- Row simulation from the shortening, for every acceptable pin layout and every entry
routine fitting that layout. `allowed` specifies the resource bounds and the reductions of the
fixed gadget data that the simulation can use. -/
def WeightedProgramSimulation (ε : ℝ)
    (allowed : ∀ n, Set (PinLayout n (stretchBudget ε n))) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P ∈ allowed n, P.canProgram

/-- Sections 9 and 10 must supply a common admissible prime, a reduced parse boundary, and an
effective table at each sufficiently large length satisfying the small-border hypothesis. -/
def EffectivePrimeDescent (k : Type*) [Field k] (ε : ℝ)
    (allowed : ∀ n, Set (PinLayout n (stretchBudget ε n))) : Prop :=
  ∀ᶠ n : ℕ in atTop, InParseBoundary k n (stretchBudget ε n) →
    ∃ P ∈ allowed n, P.carriesReducedBoundary k ∧ P.hasPins

/-- The analytic and algebraic constructions exclude every sufficiently large length whose
signed witness has border size at most the integer cutoff. -/
theorem signedWitnessHardness_of_prime_descent_and_simulation (k : Type*) [Field k] {ε : ℝ}
    {allowed : ∀ n, Set (PinLayout n (stretchBudget ε n))}
    (simulation : WeightedProgramSimulation ε allowed) (descent : EffectivePrimeDescent k ε allowed) :
    SignedWitnessHardness k ε := by
  apply signedWitnessHardness_of_excluded_parseBoundaries
  filter_upwards [simulation, descent] with n hsim hdesc
  intro hsmall
  obtain ⟨P, hP, _, hpin⟩ := hdesc hsmall
  exact P.incompatible hpin (hsim P hP)

/-- The profiled shortening and its fixed format are chosen before the exponent and admissible
resource bounds. The prime and advice may vary at each length. The two remaining source inputs
are weighted program simulation and effective prime descent on those same bounds. -/
theorem borderStretch_of_simulation_and_descent (k : Type*) [Field k] (D : ℕ) (hD : 2 ≤ D)
    (shortening : Crossing.HasProfileShortening k D)
    (constructions : 2 ≤ D → Crossing.HasProfileShortening k D →
      ∃ ε : ℝ, 0 < ε ∧ ∃ allowed : ∀ n, Set (PinLayout n (stretchBudget ε n)),
        WeightedProgramSimulation ε allowed ∧ EffectivePrimeDescent k ε allowed) :
    ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness k ε := by
  obtain ⟨ε, hε, _, hs, hd⟩ := constructions hD shortening
  exact ⟨ε, hε, signedWitnessHardness_of_prime_descent_and_simulation k hs hd⟩

end
end VNP

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.CopyLabelGroundField
section
/-! # The copying inequality over arbitrary ground fields

Extend a ground spectral point to the algebraic closure with the same values on
all extended tensors. The old coefficients, appended label, and placed diagonals
commute with extension, so the inequality over the infinite closure descends.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

noncomputable section
open scoped Classical

variable {I : Type} {K : Type*} [Field K]

private theorem mapScalars_appendLabel {L : Type*} [Field L] (f : K →+* L)
    (T : Raw.{0} I K) (s : I) (D : Type) [Fintype D] (label : (∀ i, T.Leg i) → D) :
    (T.appendLabel s D label).mapScalars f = (T.mapScalars f).appendLabel s D label := by
  unfold Raw.appendLabel Raw.mapScalars
  congr 1
  funext x
  dsimp only
  rw [apply_ite f, map_zero]

/-- Grouped diagonal tensors commute with scalar extension, including placements
with repeated sites. -/
theorem Raw.mapScalars_group_diagonal {L : Type*} [Field L] (f : K →+* L)
    {H : Type} [Fintype H] (σ : H → I) (D : Type) [Fintype D] :
    ((Raw.diagonal H K D).group σ).mapScalars f = (Raw.diagonal H L D).group σ := by
  unfold Raw.group Raw.diagonal Raw.mapScalars
  congr 1
  funext x
  dsimp only
  simp only [map_sum, apply_ite f, map_one, map_zero]
  apply Finset.sum_congr rfl
  intro d _
  split <;> rfl

variable [Fintype I] [Nonempty I]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))

/-- For every field, a label shared by the first two marked slots can be copied
to the third slot at the difference of the corresponding diagonal and wire
prices per label bit. -/
theorem rawLogPrice_copy (c : ℝ) (hc : 0 ≤ c) (T : Raw.{0} I K) (σ : Fin 3 → I)
    {q : ℕ} (hq : 0 < q) (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q)
    (hmatch : ∀ x, T.coeff x ≠ 0 → hA (x (σ 0)) = hB (x (σ 1))) :
    rawLogPrice φ c (T.appendLabel (σ 2) (Fin q) (fun x => hA (x (σ 0)))) ≤
      rawLogPrice φ c T + (rawLogPrice φ c ((Raw.diagonal (Fin 3) K (Fin 2)).group σ) -
        rawWireDistance φ c (σ 0) (σ 1)) * Real.logb 2 q := by
  by_cases hT : T.coeff = 0
  · have hz := not_congr (Raw.appendLabel_nonzero_iff T (σ 2) (Fin q) (fun x => hA (x (σ 0))))
    rw [rawLogPrice_zero φ c _ (not_ne_iff.mp (hz.mpr (not_ne_iff.mpr hT))),
      rawLogPrice_zero φ c _ hT, zero_add]
    exact mul_nonneg (sub_nonneg.mpr (rawWireDistance_le_group_diagonal φ hc σ 0 1))
      (Real.logb_nonneg (by norm_num) (by exact_mod_cast hq))
  let L := AlgebraicClosure K
  let f : K →+* L := algebraMap K L
  obtain ⟨ψ, hψ⟩ := exists_spectrum_mapScalars (K := L) φ
  have price (X : Raw.{0} I K) : rawLogPrice ψ c (X.mapScalars f) = rawLogPrice φ c X :=
    congrArg (fun z : NNReal => c * Real.logb 2 (z : ℝ)) (hψ (ofRaw X))
  have hnonzero : (T.mapScalars f).coeff ≠ 0 := by
    intro hz
    apply hT
    funext x
    exact f.injective ((congrFun hz x).trans f.map_zero.symm)
  have hm (x : ∀ i, T.Leg i) (hx : (T.mapScalars f).coeff x ≠ 0) :
      hA (x (σ 0)) = hB (x (σ 1)) :=
    hmatch x (fun h => hx ((congrArg f h).trans f.map_zero))
  have h := rawLogPrice_copy_infinite ψ c hc (T.mapScalars f) σ hq hA hB hm hnonzero
  unfold rawWireDistance at h ⊢
  rw [← price (T.appendLabel _ _ _), ← price T,
    ← price ((Raw.diagonal (Fin 3) K (Fin 2)).group σ),
    ← price ((Raw.diagonal (Fin 2) K (Fin 2)).group ![σ 0, σ 1]),
    Raw.mapScalars_group_diagonal, Raw.mapScalars_group_diagonal, mapScalars_appendLabel]
  exact h

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end
end

