module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import OAI.Compact.P002
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.MvPolynomial.Eval
public import OAI.Fused.B0012
public import OAI.Grouped.G002
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import OAI.Compact.P005
public import OAI.Compact.P004
public import OAI.Fused.B0076x4
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Analysis.Normed.Module.Connected
public import OAI.Fused.B0021
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import OAI.Grouped.G004
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.MeasureTheory.Measure.Real
public import OAI.Compact.P017
public import OAI.Compact.P011

@[expose] public section

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ResidueApproximation
section


/-! # Laurent-polynomial approximation at the finite branch

Section 10.2 replaces a rational function in the parameters by a polynomial
in the parameters, `t`, and `t⁻¹`, preserving a prescribed residue. We can
clear an arbitrary denominator directly. If `ord(t) = e` and `ord(b) = v`,
then `b^e t^(-v)` has order zero. Its leading coefficient lies in a finite
field, so a fixed positive power has leading coefficient one. A finite
geometric sum now approximates `b⁻¹` to any prescribed precision.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries

variable {κ : Type*} [Field κ]

private theorem order_inv {x : LaurentSeries κ} (hx : x ≠ 0) : x⁻¹.order = -x.order := by
  have h := order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, order_one] at h
  omega

private theorem order_zpow {x : LaurentSeries κ} (hx : x ≠ 0) (n : ℤ) :
    (x ^ n).order = n * x.order := by
  cases n with
  | ofNat n => simp [order_pow]
  | negSucc n => rw [zpow_negSucc, order_inv (pow_ne_zero _ hx), order_pow, Int.negSucc_eq]; simp; ring

private theorem leading_pow (x : LaurentSeries κ) (n : ℕ) :
    (x ^ n).leadingCoeff = x.leadingCoeff ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, leadingCoeff_mul, ih, pow_succ]

private theorem zpow_mem {S : Subring (LaurentSeries κ)} {t : LaurentSeries κ}
    (ht : t ∈ S) (hti : t⁻¹ ∈ S) (n : ℤ) : t ^ n ∈ S := by
  cases n with
  | ofNat n => exact S.pow_mem ht n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact S.pow_mem hti _

/-- Every nonzero denominator times a Laurent-polynomial multiplier can be
made congruent to one in the residue field. -/
theorem exists_normalized_denominator [Fintype κ] (S : Subring (LaurentSeries κ))
    {t b : LaurentSeries κ} (ht : t ∈ S) (hti : t⁻¹ ∈ S) (hv : 0 < t.order)
    (hb : b ∈ S) (hb0 : b ≠ 0) : ∃ c ∈ S, 0 < (1 - b * c).orderTop := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at hv
  let j := t.order.toNat - 1
  let k := Fintype.card κ - 2
  have hj : (j + 1 : ℕ) = t.order.toNat := by dsimp [j]; omega
  have hk : k + 1 = Fintype.card κ - 1 := by
    dsimp [k]; have := Fintype.one_lt_card (α := κ); omega
  let v := b ^ j * t ^ (-b.order)
  let u := b * v
  have hm : v ∈ S := S.mul_mem (S.pow_mem hb _) (zpow_mem ht hti _)
  have hu : u ∈ S := S.mul_mem hb hm
  have hv0 : v ≠ 0 := mul_ne_zero (pow_ne_zero _ hb0) (zpow_ne_zero _ ht0)
  have hu0 : u ≠ 0 := mul_ne_zero hb0 hv0
  have horder : u.order = 0 := by
    change (b * (b ^ j * t ^ (-b.order))).order = 0
    rw [order_mul hb0 hv0, order_mul (pow_ne_zero _ hb0) (zpow_ne_zero _ ht0), order_pow,
      order_zpow ht0, nsmul_eq_mul]
    have hcast : (j : ℤ) + 1 = t.order := by omega
    rw [← hcast]; ring
  refine ⟨v * u ^ k, S.mul_mem hm (S.pow_mem hu _), ?_⟩
  have he : b * (v * u ^ k) = u ^ (k + 1) := by rw [← mul_assoc, pow_succ']
  rw [he, ← neg_sub, orderTop_neg, orderTop_self_sub_one_pos_iff,
    ← order_eq_orderTop_of_ne_zero (pow_ne_zero _ hu0), order_pow, horder, nsmul_zero,
    leading_pow, hk]
  exact ⟨rfl, FiniteField.pow_card_sub_one_eq_one _ (leadingCoeff_eq_zero.not.mpr hu0)⟩

/-- Approximate a quotient by an element of the Laurent-polynomial ring at
an arbitrary prescribed order, allowing the difference to be exactly zero. -/
theorem approximate_quotient [Fintype κ] (S : Subring (LaurentSeries κ))
    {t a b : LaurentSeries κ} (ht : t ∈ S) (hti : t⁻¹ ∈ S) (hv : 0 < t.order)
    (ha : a ∈ S) (hb : b ∈ S) (N : ℤ) : ∃ f ∈ S, (N : WithTop ℤ) ≤ (a / b - f).orderTop := by
  by_cases hx : a / b = 0
  · exact ⟨0, S.zero_mem, by simp [hx]⟩
  have hb0 : b ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨c, hc, hres⟩ := exists_normalized_denominator S ht hti hv hb hb0
  let d := 1 - b * c
  let n := (N - (a / b).order).toNat + 1
  let G := ∑ i ∈ Finset.range n, d ^ i
  have hd : d ∈ S := S.sub_mem S.one_mem (S.mul_mem hb hc)
  have hg : G ∈ S := S.sum_mem fun i _ => S.pow_mem hd i
  refine ⟨a * c * G, S.mul_mem (S.mul_mem ha hc) hg, ?_⟩
  have hg' : G * (b * c) = 1 - d ^ n := by simpa [G, d] using geom_sum_mul_neg d n
  have he : a / b - a * c * G = a / b * d ^ n := by
    field_simp [hb0]; linear_combination -a * hg'
  rw [he]
  by_cases hd0 : d = 0
  · simp [hd0, n]
  · have hdpos : 0 < d.order := by
      change 0 < d.orderTop at hres
      rwa [← order_eq_orderTop_of_ne_zero hd0, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hres
    rw [← order_eq_orderTop_of_ne_zero (mul_ne_zero hx (pow_ne_zero _ hd0)), WithTop.coe_le_coe,
      order_mul hx (pow_ne_zero _ hd0), order_pow, nsmul_eq_mul]
    have hn : N - (a / b).order ≤ (n : ℤ) := by dsimp [n]; omega
    exact (by nlinarith [(show 0 ≤ (n : ℤ) by positivity),
      mul_nonneg (show 0 ≤ (n : ℤ) by positivity) (show 0 ≤ d.order - 1 by omega)])

/-- Evaluation of the two named Laurent variables, `t` and `t⁻¹`, alongside the
coordinate functions of the chosen branch. -/
noncomputable def branchCoordinates {ι : Type*} (x : ι → LaurentSeries κ) (t : LaurentSeries κ) :
    ι ⊕ Bool → LaurentSeries κ := Sum.elim x (fun b => if b then t else t⁻¹)

/-- Rational functions in the coordinates can be replaced by explicit polynomials
in `x`, `t` and `t⁻¹` without changing their residue against a given differential. -/
theorem exists_residue_polynomial [Fintype κ] {E ι : Type*} [Field E] [Algebra E (LaurentSeries κ)]
    (x : ι → LaurentSeries κ) {t z : LaurentSeries κ} (ht : 0 < t.order)
    (hz : z ∈ IntermediateField.adjoin E (Set.range (branchCoordinates x t))) (η : LaurentSeries κ) :
    ∃ f : MvPolynomial (ι ⊕ Bool) E,
      res (MvPolynomial.aeval (branchCoordinates x t) f * η) = res (z * η) := by
  let y := branchCoordinates x t
  let A := Algebra.adjoin E (Set.range y)
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  have h1 : t ∈ A := Algebra.subset_adjoin ⟨Sum.inr true, rfl⟩
  have h2 : t⁻¹ ∈ A := Algebra.subset_adjoin ⟨Sum.inr false, rfl⟩
  obtain ⟨v, hmem, hv⟩ := approximate_quotient A.toSubring h1 h2 ht ha hb (-η.order)
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (ι ⊕ Bool) E, MvPolynomial.aeval y f = v := by
    have hv' : v ∈ (MvPolynomial.aeval (R := E) y).range := by
      rw [MvPolynomial.aeval_range]; exact hmem
    exact hv'
  refine ⟨f, ?_⟩
  change res (MvPolynomial.aeval y f * η) = _
  rw [hf]
  by_cases he : η = 0
  · simp [he]
  by_cases h : a / b - v = 0
  · rw [sub_eq_zero.mp h]
  have hval : -η.order ≤ (a / b - v).order := by
    rwa [← order_eq_orderTop_of_ne_zero h, WithTop.coe_le_coe] at hv
  have hdiff : res ((a / b - v) * η) = 0 :=
    coeff_eq_zero_of_lt_order (by rw [order_mul h he]; omega)
  symm
  simpa only [res, sub_mul, coeff_sub, sub_eq_zero] using hdiff

end Residue

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CoverDeckProductRoute
section


/-!
# Paths in the product tile graph

The single-factor cubic word bound of Lemma 5.1 gives a path in the product
host by using one coordinate at a time, as required by §5.3.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- A generator in one surface factor, acting trivially on all others. -/
def productStep (q l : ℕ) (letter : Fin q × gamma 1) : Fin q → Deck l :=
  fun i => if i = letter.1 then (letter.2 : Deck l) else 1

private theorem block_value (q l : ℕ) (i j : Fin q) (w : List (gamma 1)) :
    ((w.map (fun s => productStep q l (j,s))).prod) i =
      if i = j then (w.prod : Deck l) else 1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, Pi.mul_apply, productStep, ih]
    by_cases h : i = j <;> simp [h]

private theorem blocks_value (q l : ℕ) (ws : Fin q → List (gamma 1))
    (factors : List (Fin q)) (hd : factors.Nodup) (i : Fin q) :
    (((factors.flatMap fun j => (ws j).map fun s => (j,s)).map (productStep q l)).prod) i =
      if i ∈ factors then ((ws i).prod : Deck l) else 1 := by
  induction factors with
  | nil => simp
  | cons j js ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, Pi.mul_apply,
      List.map_map,Function.comp_def, block_value, ih hd.of_cons]
    by_cases h : i = j
    · subst i
      simp [(List.nodup_cons.mp hd).1]
    · simp [h]

/-- In the product of `q` covers at level `d+2`, a path of at most
`q*(1+3*d³)` fixed one-coordinate generators joins any two tiles. -/
theorem product_deck_diameter (q d : ℕ) (start target : Fin q → Deck (d+2)) :
    ∃ w : List (Fin q × gamma 1), (∀ s ∈ w, s.2.val ∈ routingGenerators) ∧
      w.length ≤ q*(1+3*d^3) ∧ start * (w.map (productStep q (d+2))).prod = target := by
  classical
  choose ws hgen hlen hprod using (fun i => deck_diameter d (start i) (target i))
  let factors := (Finset.univ : Finset (Fin q)).toList
  refine ⟨factors.flatMap (fun j => (ws j).map fun s => (j,s)), ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j,_,hh⟩ := List.mem_flatMap.mp ha
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hh
    exact hgen _ _ hs
  · rw [List.length_flatMap]
    simp only [List.length_map]
    have hh := List.sum_le_sum (l := factors) (g := Function.const _ (1+3*d^3))
      (fun i _ => hlen i)
    simpa only [List.map_const,List.sum_replicate,factors,Finset.length_toList,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using hh
  · funext i
    rw [Pi.mul_apply, blocks_value q (d+2) ws factors Finset.univ.nodup_toList]
    simpa [factors] using hprod i

end Cover

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CoverLorentzPlaneTile
section


/-!
# Exact Borel Dirichlet tiles

Ties are resolved by the lexicographically least point of the orbit in the
closed tile. This choice uses only position, hence pulling the tile back to frames
retains every direction at the selected positions. The seams of the resulting
Borel tile lie on the same finite collection of geodesic lines.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane MeasureTheory
open scoped Pointwise MatrixGroups

/-- The Borel σ-algebra on the real frame group. -/
local instance positionFrameMeasurableSpace : MeasurableSpace SL(2,ℝ) := borel _
/-- The frame-group measurable structure is its topological Borel structure. -/
local instance positionFrameBorelSpace : BorelSpace SL(2,ℝ) := ⟨rfl⟩

def pointRank (z : ℍ) : ℝ ×ₗ ℝ := toLex (z.re,z.im)

private theorem pointRank_injective : Function.Injective pointRank := by
  intro z w h
  have e : (z.re,z.im) = (w.re,w.im) := h
  exact UpperHalfPlane.ext (Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e))

/-- The canonical position tile at positive depth, using a fixed choice on boundary ties. -/
noncomputable def planeTile (l : ℕ) : Set ℍ :=
  {z | z ∈ dirichlet (l+1) ∧ ∀ u : gamma (l+1), gammaSL (l+1) u • z ∈ dirichlet (l+1) →
    pointRank z ≤ pointRank (gammaSL (l+1) u • z)}

/-- Borel measurability of the position tile with all ties resolved. -/
theorem planeTile_measurable (l : ℕ) : MeasurableSet (planeTile l) := by
  have hD := (dirichlet_compact (l+1)).isClosed.measurableSet
  change MeasurableSet (dirichlet (l+1) ∩ {z : ℍ | ∀ u : gamma (l+1),
    gammaSL (l+1) u • z ∈ dirichlet (l+1) → pointRank z ≤ pointRank (gammaSL (l+1) u • z)})
  apply hD.inter
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro u
  let f : ℍ → ℍ := fun z => gammaSL (l+1) u • z
  have hf : Continuous f := continuous_const_smul _
  change MeasurableSet {z : ℍ | f z ∈ dirichlet (l+1) → pointRank z ≤ pointRank (f z)}
  simp only [imp_iff_not_or,pointRank,Prod.Lex.toLex_le_toLex]
  exact ((hf.measurable hD).compl).union ((isOpen_lt continuous_re (continuous_re.comp hf)).measurableSet.union
    ((isClosed_eq continuous_re (continuous_re.comp hf)).measurableSet.inter
    (isClosed_le continuous_im (continuous_im.comp hf)).measurableSet))

/-- Every point has exactly one group element taking it into the chosen position tile. -/
theorem existsUnique_mem_planeTile (l : ℕ) (z : ℍ) :
    ∃! u : gamma (l+1), gammaSL (l+1) u • z ∈ planeTile l := by
  classical
  have hs := finite_movers (l+1) (isCompact_singleton (x := z)) (dirichlet_compact (l+1))
  let s := hs.toFinset
  have hmem (u : gamma (l+1)) : u ∈ s ↔ gammaSL (l+1) u • z ∈ dirichlet (l+1) := by
    rw [hs.mem_toFinset]
    simp [movers]
  obtain ⟨j,hj⟩ := exists_mem_dirichlet (l+1) z
  obtain ⟨u,hu,hmin⟩ := s.exists_min_image (fun v => pointRank (gammaSL (l+1) v • z)) ⟨j,(hmem _).2 hj⟩
  have htile : gammaSL (l+1) u • z ∈ planeTile l := by
    refine ⟨(hmem _).1 hu,?_⟩
    intro v hv
    rw [← mul_smul,← map_mul] at hv ⊢
    exact hmin (v*u) ((hmem _).2 hv)
  refine ⟨u,htile,?_⟩
  intro v hv
  have huv := htile.2 (v*u⁻¹)
  have hvu := hv.2 (u*v⁻¹)
  simp only [map_mul,map_inv,mul_smul,inv_smul_smul] at huv hvu
  have hpos := pointRank_injective (le_antisymm (hvu htile.1) (huv hv.1))
  have he := eq_one_of_fix (u⁻¹*v) z (by rw [map_mul,map_inv,mul_smul,hpos,inv_smul_smul])
  exact eq_of_inv_mul_eq_one he |>.symm

/-- The exact frame tile over the Borel position tile, with every angle included. -/
theorem exact_position_frame_tile (l : ℕ) :
    MeasurableSet ((fun g : SL(2,ℝ) => g • I) ⁻¹' planeTile l) ∧
    BorderVNP.Hecke.ExactTile (frameGroup (l+1)) ((fun g : SL(2,ℝ) => g • I) ⁻¹' planeTile l) := by
  refine ⟨(show Continuous (fun g : SL(2,ℝ) => g • I) by fun_prop).measurable (planeTile_measurable l),?_⟩
  intro g
  obtain ⟨u,hu,huniq⟩ := existsUnique_mem_planeTile l (g • I)
  refine ⟨⟨gammaSL (l+1) u,u,rfl⟩,?_,?_⟩
  · change ((gammaSL (l+1) u)*g) • I ∈ planeTile l
    rwa [mul_smul]
  · rintro ⟨_,v,rfl⟩ hv
    change (gammaSL (l+1) v * g) • I ∈ planeTile l at hv
    rw [mul_smul] at hv
    exact Subtype.ext (congrArg (gammaSL (l+1)) (huniq v hv))

/-- Every tie removed from the closed tile belongs to a nontrivial site bisector. -/
theorem removed_point_bisector {l : ℕ} {z : ℍ} (h : z ∈ dirichlet (l+1))
    (hz : z ∉ planeTile l) : ∃ u : gamma (l+1), u ≠ 1 ∧ dist z I = dist z (gammaSL (l+1) u • I) := by
  classical
  have h' : ¬ ∀ u : gamma (l+1), gammaSL (l+1) u • z ∈ dirichlet (l+1) →
      pointRank z ≤ pointRank (gammaSL (l+1) u • z) := fun hu => hz ⟨h,hu⟩
  push Not at h'
  obtain ⟨v,hv,hlt⟩ := h'
  have hn : v ≠ 1 := fun h => by simp [h] at hlt
  refine ⟨v⁻¹,inv_ne_one.mpr hn,le_antisymm (h _) ?_⟩
  have he := hv v
  rw [dist_smul] at he
  rw [← dist_smul (gammaSL (l+1) v) z,map_inv,smul_inv_smul]
  exact he

/-- Boundary ties preserve the finite geodesic seam description of the exact Borel tile. -/
theorem planeTile_frontier_bisectors (l : ℕ) :
    ∃ s : Finset (gamma (l+1)), (∀ u ∈ s, u ≠ 1) ∧ ∀ z ∈ frontier (planeTile l),
      ∃ u ∈ s, dist z I = dist z (gammaSL (l+1) u • I) := by
  classical
  obtain ⟨a,ha,had⟩ := dirichlet_frontier_bisectors l
  obtain ⟨R,_,hR⟩ := dirichlet_bounded (l+1)
  have hf := finite_sites (l+1) (ProperSpace.isCompact_closedBall I (2*R))
  let b := hf.toFinset.erase 1
  let s := a ∪ b
  let S : Set ℍ := ⋃ u ∈ s, {z | dist z I = dist z (gammaSL (l+1) u • I)}
  have hS : IsClosed S := s.finite_toSet.isClosed_biUnion
    (fun _ _ => isClosed_eq (by fun_prop) (by fun_prop))
  have hsubset : planeTile l ⊆ dirichlet (l+1) := fun _ hz => hz.1
  have hremoved (z : ℍ) (hz : z ∈ dirichlet (l+1)) (hn : z ∉ planeTile l) : z ∈ S := by
    obtain ⟨u,hu,he⟩ := removed_point_bisector hz hn
    have hd := dist_triangle (gammaSL (l+1) u • I) z I
    rw [dist_comm (gammaSL (l+1) u • I) z, ← he] at hd
    have hr : dist z I ≤ R := hR hz
    have hb : u ∈ b := Finset.mem_erase.mpr ⟨hu,hf.mem_toFinset.mpr (by
      change dist (gammaSL (l+1) u • I) I ≤ 2*R; linarith)⟩
    exact mem_iUnion₂.mpr ⟨u,Finset.mem_union_right _ hb,he⟩
  refine ⟨s,?_,?_⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with h|h
    exacts [ha u h,(Finset.mem_erase.mp h).1]
  · intro z hz
    suffices hzS : z ∈ S by
      obtain ⟨u,hu,he⟩ := mem_iUnion₂.mp hzS
      exact ⟨u,hu,he⟩
    by_contra h
    have hD : z ∈ dirichlet (l+1) := closure_minimal hsubset (dirichlet_compact _).isClosed hz.1
    have hI : z ∈ interior (dirichlet (l+1)) := by
      by_contra hn
      obtain ⟨u,hu,he⟩ := had z ((mem_frontier_iff_notMem_interior hD).2 hn)
      exact h (mem_iUnion₂.mpr ⟨u,Finset.mem_union_left _ hu,he⟩)
    have hU : interior (dirichlet (l+1)) ∩ Sᶜ ⊆ planeTile l := by
      intro x hx
      by_contra hn
      exact hx.2 (hremoved x (interior_subset hx.1) hn)
    exact hz.2 (interior_maximal hU (isOpen_interior.inter hS.isOpen_compl) ⟨hI,h⟩)

end Cover

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ResidueApproximationPlace
section


/-! # A polynomial test of absolute residue one

At the chosen branch, multiply a lift of a suitable residue by an integral
power of its uniformizer. Against a nonzero test differential this attains
any prescribed residue. Laurent-polynomial approximation of the resulting
rational function preserves the residue and supplies the test of Section 10.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries IsLocalRing
open scoped PowerSeries

private theorem res_shift_regular {κ : Type*} [Field κ] (η : LaurentSeries κ) (w : κ⟦X⟧) :
    res (single (-1 - η.order) (1 : κ) * ofPowerSeries ℤ κ w * η) =
      PowerSeries.coeff 0 w * η.leadingCoeff := by
  let v := η.order
  have he : single (-1 - v) (1 : κ) * ofPowerSeries ℤ κ w * η =
      single (-1 : ℤ) 1 * ofPowerSeries ℤ κ (w * η.powerSeriesPart) := by
    calc
      _ = single (-1 - v) (1 : κ) * ofPowerSeries ℤ κ w *
            (single v 1 * ofPowerSeries ℤ κ η.powerSeriesPart) := by
              rw [LaurentSeries.single_order_mul_powerSeriesPart]
      _ = (single (-1 - v) (1 : κ) * single v 1) *
            (ofPowerSeries ℤ κ w * ofPowerSeries ℤ κ η.powerSeriesPart) := by ring
      _ = _ := by rw [single_mul_single, sub_add_cancel, one_mul, map_mul]
  rw [he, res, coeff_single_mul, sub_self, one_mul,
    show (0 : ℤ) = ↑(0 : ℕ) by rfl, LaurentSeries.coeff_coe_powerSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero, leadingCoeff_eq]

variable {O K E ι : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  (π : O) (hπ : Irreducible π) [Field K] [Algebra O K] [IsFractionRing O K]
  [Field E] [Algebra E K]

/-- Any residue is attained against a nonzero differential by a function
in the original function field of the branch. -/
theorem exists_function_residue (η : LaurentSeries (ResidueField O)) (hη : η ≠ 0)
    (c : ResidueField O) : ∃ z : K, res (branchLaurentExpansion p π hπ K z * η) = c := by
  obtain ⟨w, hw⟩ := residue_surjective (c / η.leadingCoeff)
  let ρ := branchLaurentExpansion p π hπ K
  have hvar : ρ (algebraMap O K π) = single 1 1 := by
    change branchLaurentExpansion p π hπ K _ = _
    rw [branchLaurentExpansion_regular, branchExpansion_uniformizer]
    exact ofPowerSeries_X
  refine ⟨algebraMap O K π ^ (-1 - η.order) * algebraMap O K w, ?_⟩
  change res (ρ (_ * _) * _) = _
  rw [map_mul, map_zpow₀, hvar, ← RatFunc.single_zpow,
    show ρ (algebraMap O K w) = ofPowerSeries ℤ _ (branchExpansion p π hπ w) from
      branchLaurentExpansion_regular p π hπ K w,
    res_shift_regular, coeff_zero_branchExpansion, hw, div_mul_cancel₀ _ (leadingCoeff_eq_zero.not.mpr hη)]

/-- Canonical prime-field structure on the residue field of the branch. -/
@[instance_reducible] noncomputable def branchPrimeAlgebra : Algebra (ZMod p) (ResidueField O) := ZMod.algebra _ _

attribute [local instance] branchPrimeAlgebra

/-- Over the function field `E(t,x)`, an actual polynomial in `x,t,t⁻¹` attains
absolute trace one against any nonzero differential at the chosen finite place. -/
theorem exists_trace_one_polynomial (x : ι → K) (t : K)
    (hgen : IntermediateField.adjoin E (insert t (Set.range x)) = ⊤)
    (ht : 0 < (branchLaurentExpansion p π hπ K t).order)
    (η : LaurentSeries (ResidueField O)) (hη : η ≠ 0) :
    let ρ := branchLaurentExpansion p π hπ K
    ∃ f : MvPolynomial (ι ⊕ Bool) E, tracedRes p
      (MvPolynomial.eval₂ (ρ.comp (algebraMap E K)) (branchCoordinates (ρ ∘ x) (ρ t)) f * η) = 1 := by
  classical
  let κ := ResidueField O
  let := Fintype.ofFinite κ
  let ρ := branchLaurentExpansion p π hπ K
  let : Algebra E (LaurentSeries κ) := (ρ.comp (algebraMap E K)).toAlgebra
  let φ : K →ₐ[E] LaurentSeries κ := ⟨ρ, fun _ => rfl⟩
  let A := IntermediateField.adjoin E (Set.range (branchCoordinates (ρ ∘ x) (ρ t)))
  have hincl : (⊤ : IntermediateField E K) ≤ A.comap φ := by
    rw [← hgen, IntermediateField.adjoin_le_iff]
    rintro y (hy | ⟨i, rfl⟩)
    · subst y; exact IntermediateField.subset_adjoin E _ ⟨Sum.inr true, rfl⟩
    · exact IntermediateField.subset_adjoin E _ ⟨Sum.inl i, rfl⟩
  obtain ⟨c, hc⟩ := Algebra.trace_surjective (ZMod p) κ 1
  obtain ⟨z, hz⟩ := exists_function_residue (K := K) p π hπ η hη c
  have hmem : ρ z ∈ A := hincl (show z ∈ (⊤ : IntermediateField E K) from trivial)
  obtain ⟨f, hf⟩ := exists_residue_polynomial (E := E) (ρ ∘ x) ht hmem η
  refine ⟨f, ?_⟩
  change Algebra.trace (ZMod p) κ (res (MvPolynomial.aeval (branchCoordinates (ρ ∘ x) (ρ t)) f * η)) = 1
  rw [hf, hz, hc]

end Residue

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0107x0
section


-- SOURCE OAI.Computability.BorderVNP.PackedGridDeck
section
/-! # Simple private paths in the actual product of congruence covers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open BorderVNP.Cover

/-- The public channel alphabet is fixed by the number of surface factors and the finite
symmetric list of quaternion routing generators, independently of the cover level. -/
abbrev Direction (q : ℕ) := Fin q × {a : Orderˣ // a ∈ routingGenerators}

/-- Right multiplication by one fixed letter in one coordinate of the product host. -/
noncomputable def step (q l : ℕ) (a : Direction q) : Fin q → Deck l :=
  productStep q l (a.1, ⟨a.2.val,routingGenerators_mem _ a.2.property⟩)

/-- The same public alphabet supplies the reverse of every step. -/
theorem inverse_letter (q l : ℕ) (j : Direction q) :
    ∃ k, step q l k = (step q l j)⁻¹ := by
  refine ⟨(j.1,⟨j.2.val⁻¹,routingGenerators_inv _ j.2.property⟩),?_⟩
  funext i
  by_cases hi : i = j.1 <;> simp [step,productStep,hi]
  exact QuotientGroup.mk_inv ((gamma l).subgroupOf (gamma 1)) (⟨j.2.val,routingGenerators_mem _ j.2.property⟩ : gamma 1)

/-- The actual cubic diameter bound holds over the public finite alphabet. -/
theorem short_words (q d : ℕ) (u : Fin q → Deck (d+2)) :
    ∃ w : List (Direction q), w.length ≤ q*(1+3*d^3) ∧ (w.map (step q (d+2))).prod = u := by
  obtain ⟨w,hg,hl,hp⟩ := product_deck_diameter q d 1 u
  let encode (x : {a // a ∈ w}) : Direction q := (x.val.1,⟨x.val.2.val,hg _ x.property⟩)
  refine ⟨w.attach.map encode,by simpa using hl,?_⟩
  have he : (w.attach.map encode).map (step q (d+2)) = w.map (productStep q (d+2)) := by
    rw [List.map_map]
    change w.attach.map (fun x => productStep q (d+2) x.val) = _
    exact List.attach_map_val
  simpa [he] using hp

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedProfiles
section
/-! # Adaptive epoch profiles and exterior contraction

Proposition 7.2 applies Lemma 6.1 to a tree of packs. A parent chooses profiles *after* its
children's profiles are known. The indexing below therefore keeps the dependent sum over those
choices. Its leaf count is the number of copies of the substituted network, and the final tensor
identity remains valid when its ports are attached to the original physical links and pins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing

/-- The actual free ports of a pack, retaining the copy number within each bottom bundle. -/
def PackPorts (P : Type) (b K : ℕ) : ℕ → Type
  | 0 => Fin b × P
  | t + 1 => Fin K × PackPorts P b K t

/-- Each copy retains the width of each of its original ports. -/
def packWidth {P : Type} (bits : P → ℕ) (b K : ℕ) : (t : ℕ) → PackPorts P b K t → ℕ
  | 0, p => bits p.2
  | t + 1, p => packWidth bits b K t p.2

instance {P : Type} [Fintype P] (b K : ℕ) (t : ℕ) : Fintype (PackPorts P b K t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype (Fin b × P))
  | succ t ih => exact inferInstanceAs (Fintype (Fin K × PackPorts P b K t))

/-- There are `b * K^t` original copies in the level-`t` pack. -/
theorem card_packPorts {P : Type} [Fintype P] (b K t : ℕ) :
    Fintype.card (PackPorts P b K t) = b * K^t * Fintype.card P := by
  induction t with
  | zero =>
    change Fintype.card (Fin b × P) = _
    rw [Fintype.card_prod, Fintype.card_fin, pow_zero, mul_one]
  | succ t ih =>
    change Fintype.card (Fin K × PackPorts P b K t) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ]; ring

/-- A network together with its actual local entries. -/
abbrev ValuedPack (R : Type*) (D : ℕ) {P : Type} (bits : P → ℕ) :=
  Shortening.Pack D P bits R

/-- Parallel composition of the networks, also combining their local tables. -/
def parallelPacks {R : Type*} {D K : ℕ} {P : Type} {bits : P → ℕ}
    (input : Fin K → ValuedPack R D bits) : ValuedPack R D (fun p : Fin K × P => bits p.2) :=
  ⟨Network.parallel (fun i => (input i).1), Network.parallelTables _ (fun i => (input i).2)⟩

/-- The original batch with every copy kept independent, prior to any shortening. -/
def unshortened {R : Type*} {D : ℕ} {P : Type} {bits : P → ℕ}
    (original : ValuedPack R D bits) (b K : ℕ) : (t : ℕ) → ValuedPack R D (packWidth bits b K t)
  | 0 => parallelPacks (fun _ : Fin b => original)
  | t+1 => parallelPacks (fun _ : Fin K => unshortened original b K t)

/-- Finite summands of a tensor identity, with separate indices retained for equal summands. -/
structure ProfileSum (A : Type*) where
  /-- A valid choice of all profiles producing this summand. -/
  Index : Type
  /-- Enumeration of the valid choices. -/
  finite : Fintype Index
  /-- Publicly selected network, including the boxes it retains. -/
  term : Index → A

attribute [instance] ProfileSum.finite

/-- Choose the children independently, then select a parent profile from the finite set for
those exact child packs. -/
def combineProfiles {A B : Type*} {K : ℕ} (input : Fin K → ProfileSum A)
    (epoch : (Fin K → A) → ProfileSum B) : ProfileSum B where
  Index := Σ c : ∀ i, (input i).Index, (epoch (fun i => (input i).term (c i))).Index
  finite := inferInstance
  term h := (epoch (fun i => (input i).term (h.1 i))).term h.2

/-- Build the dependent history index through every epoch, retaining the final pack at each leaf. -/
def packHistory {Pack : ℕ → Type*} {K : ℕ} (bottom : Pack 0)
    (epoch : ∀ t, (Fin K → Pack t) → ProfileSum (Pack (t + 1))) :
    (t : ℕ) → ProfileSum (Pack t)
  | 0 => ⟨PUnit, inferInstance, fun _ => bottom⟩
  | t+1 => combineProfiles (fun _ => packHistory bottom epoch t) (epoch t)

section Contraction

variable {R : Type*} [CommSemiring R] {P : Type} {bits : P → ℕ} {D b K : ℕ}
variable (original : ValuedPack R D bits)
variable (epoch : ∀ t, (Fin K → ValuedPack R D (packWidth bits b K t)) →
  ProfileSum (ValuedPack R D (packWidth bits b K (t+1))))

/-- Pointwise form of the one-epoch identity in Lemma 6.1. The profile enumeration can depend
on the public configuration of the child packs. -/
def ExactEpoch : Prop :=
  ∀ t input (x : Ports (packWidth bits b K (t+1))),
    (parallelPacks input).1.value (parallelPacks input).2 x =
      ∑ j, ((epoch t input).term j).1.value ((epoch t input).term j).2 x

/-- Index the actual outputs of a sequence of cable removals, insertions and grouped profile
replacements, retaining the original multiplicities. -/
noncomputable def replacementProfiles {p : ValuedPack R D bits} (H : Shortening.History p) :
    ProfileSum (ValuedPack R D bits) where
  Index := Fin H.outputs.length
  finite := inferInstance
  term := H.outputs.get

private theorem sumGet {A R : Type*} [AddCommMonoid R] (l : List A) (f : A → R) :
    (l.map f).sum = ∑ j : Fin l.length, f (l.get j) := by
  have h := congrArg (fun xs : List A => (xs.map f).sum) (List.ofFn_get (l := l)).symm
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using h

/-- A concrete cable-replacement history at every combined pack satisfies the one-epoch
identity, including cuts of previously introduced selector cables. -/
theorem exactEpoch_of_replacements
    (select : ∀ t (child : Fin K → ValuedPack R D (packWidth bits b K t)),
      Shortening.History (parallelPacks child)) :
    ExactEpoch (fun t child => replacementProfiles (select t child)) := by
  intro t child x
  let H := select t child
  change (parallelPacks child).tensor x = ∑ j : Fin H.outputs.length, (H.outputs.get j).tensor x
  exact (H.sum_outputs x).trans (sumGet H.outputs (fun q : ValuedPack R D (packWidth bits b K (t+1)) => q.tensor x))

/-- Summing over *valid adaptive profile histories* gives the original parallel tensor. -/
theorem value_packHistory (hid : ExactEpoch epoch) (t : ℕ) (x : Ports (packWidth bits b K t)) :
    let H := packHistory (unshortened original b K 0) epoch t
    (unshortened original b K t).1.value (unshortened original b K t).2 x =
      ∑ h, (H.term h).1.value (H.term h).2 x := by
  classical
  dsimp only
  induction t with
  | zero =>
    exact (Fintype.sum_unique (fun _ : PUnit => (unshortened original b K 0).1.value
      (unshortened original b K 0).2 x)).symm
  | succ t ih =>
    let H := packHistory (unshortened original b K 0) epoch t
    rw [show (unshortened original b K (t+1)).1.value (unshortened original b K (t+1)).2 x =
      ∏ i : Fin K, (unshortened original b K t).1.value (unshortened original b K t).2
        (fun p => x (i,p)) from Network.parallel_value (fun _ : Fin K => (unshortened original b K t).1)
          (fun _ : Fin K => (unshortened original b K t).2) x]
    trans ∏ i : Fin K, ∑ h : H.Index, (H.term h).1.value (H.term h).2 (fun p => x (i,p))
    · exact Finset.prod_congr rfl fun i _ => ih (fun p => x (i,p))
    rw [Fintype.prod_sum]
    change _ = ∑ h : Σ c : Fin K → H.Index, (epoch t (fun i => H.term (c i))).Index,
      ((epoch t (fun i => H.term (h.1 i))).term h.2).1.value
        ((epoch t (fun i => H.term (h.1 i))).term h.2).2 x
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    exact (Network.parallel_value (fun i => (H.term (c i)).1)
      (fun i => (H.term (c i)).2) x).symm.trans (hid t (fun i => H.term (c i)) x)

/-- The same sum identity holds after sewing on exterior links, pins or polynomial-valued
tables. Each exterior bit is summed only once. -/
theorem value_sew_packHistory [Fintype P] (hid : ExactEpoch epoch) (t : ℕ) {Q : Type*}
    {free : Q → ℕ} (outside : Network D (Q ⊕ PackPorts P b K t)
      (Sum.elim free (packWidth bits b K t))) (outer : outside.Tables R) (x : Ports free) :
    let source := unshortened original b K t
    let H := packHistory (unshortened original b K 0) epoch t
    (outside.sew source.1).value (outside.sewTables source.1 outer source.2) x =
      ∑ h, (outside.sew (H.term h).1).value (outside.sewTables (H.term h).1 outer (H.term h).2) x :=
  Network.value_sew_sum outside outer _ _ _ _ (value_packHistory original epoch hid t) x

end Contraction

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryBounds
section
/-! # Resource bounds along a selected profile history

At each node the recorded history chooses one of the actual outputs of Lemma 6.1 after its
`K` input histories have been fixed. The potential and the two local maxima are propagated over
these exact choices. The public work sums over the nodes of this selected tree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset

variable {Pack : ℕ → Type*} {K : ℕ} (bottom : Pack 0)
    (epoch : ∀ t, (Fin K → Pack t) → ProfileSum (Pack (t + 1)))

/-- Induction over histories permits the next epoch to depend on all the previous profiles. -/
theorem history_induction (P : ∀ t, Pack t → Prop) (h0 : P 0 bottom)
    (hstep : ∀ t child, (∀ i, P t (child i)) → ∀ q, P (t+1) ((epoch t child).term q)) :
    ∀ t (q : (packHistory bottom epoch t).Index), P t ((packHistory bottom epoch t).term q) := by
  intro t
  induction t with
  | zero => exact fun _ => h0
  | succ t ih => exact fun q => hstep t _ (fun i => ih (q.1 i)) q.2

private def childMax {α : Type*} [LinearOrder α] (hK : 0 < K) (x : Fin K → α) : α :=
  univ.sup' ⟨⟨0, hK⟩, mem_univ _⟩ x

private theorem childMax_le {α : Type*} [LinearOrder α] (hK : 0 < K) (x : Fin K → α)
    {M : α} (h : ∀ i, x i ≤ M) : childMax hK x ≤ M :=
  sup'_le _ _ fun i _ => h i

/-- Per-tile descriptor and expanded-weight estimates through all selected epochs.
Apply the theorem separately to the two measures, retaining earlier local boxes in each. -/
theorem history_local_bound (hK : 0 < K) (M : ∀ t, Pack t → ℕ) (C : ℕ)
    (step : ∀ t child q, M (t+1) ((epoch t child).term q) + 1 ≤
      C * ((univ.sup' ⟨⟨0, hK⟩, mem_univ _⟩ (fun i => M t (child i))) + 1)) :
    ∀ t (q : (packHistory bottom epoch t).Index),
      M t ((packHistory bottom epoch t).term q) + 1 ≤ C ^ t * (M 0 bottom + 1) := by
  apply history_induction bottom epoch (fun t p => M t p + 1 ≤ C^t * (M 0 bottom + 1)) (by simp)
  intro t child hc q
  have hm' : childMax hK (fun i => M t (child i)) + 1 ≤ C^t * (M 0 bottom + 1) := by
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' ⟨⟨0, hK⟩, mem_univ _⟩ (fun i => M t (child i))
    rw [childMax, hi]
    exact hc i
  calc
    _ ≤ _ := step t child q
    _ ≤ C * (C^t * (M 0 bottom + 1)) := Nat.mul_le_mul_left C hm'
    _ = _ := by rw [pow_succ']; ring

/-- Normalizing (6.1) by the exact number of copies represented by each selected history
makes the largest input potential decay by a factor of two per epoch. -/
theorem history_potential_bound (hK : 0 < K) {b : ℕ} (hb : 0 < b)
    (I : ∀ t, Pack t → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (step : ∀ t child q, I (t+1) ((epoch t child).term q) / K ≤
      (univ.sup' ⟨⟨0, hK⟩, mem_univ _⟩ (fun i => I t (child i))) / 2 + A) :
    ∀ t (q : (packHistory bottom epoch t).Index),
      I t ((packHistory bottom epoch t).term q) / (b * (K : ℝ)^t) ≤
        (I 0 bottom / b) / 2 ^ t + 2 * A := by
  let f := fun (t : ℕ) => I 0 bottom / b / (2 : ℝ)^t + 2 * A
  let S := fun (t : ℕ) => (b : ℝ) * (K : ℝ)^t
  have hK' : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have hS t : 1 ≤ S t := one_le_mul_of_one_le_of_one_le hb' (one_le_pow₀ hK')
  have hS0 t : 0 < S t := zero_lt_one.trans_le (hS t)
  have hK0 := zero_lt_one.trans_le hK'
  have hb0 := zero_lt_one.trans_le hb'
  suffices h : ∀ t (q : (packHistory bottom epoch t).Index),
      I t ((packHistory bottom epoch t).term q) ≤ f t * S t by
    exact fun t q => (div_le_iff₀ (hS0 t)).mpr (h t q)
  apply history_induction bottom epoch (fun t p => I t p ≤ f t * S t)
  · dsimp [f, S]
    simp only [pow_zero, div_one, mul_one]
    rw [add_mul, div_mul_cancel₀ _ hb0.ne']
    exact le_add_of_nonneg_right (by positivity)
  · intro t child hc q
    have hm := childMax_le hK (fun i => I t (child i)) hc
    have hraw : I (t+1) ((epoch t child).term q) ≤ (f t * S t / 2 + A) * K :=
      (div_le_iff₀ hK0).mp ((step t child q).trans (by change childMax hK _ / 2 + A ≤ _; linarith))
    calc
      _ ≤ _ := hraw
      _ ≤ (f t * S t / 2 + A * S t) * K := by
        gcongr; exact le_mul_of_one_le_right hA (hS t)
      _ = _ := by dsimp [f, S]; rw [pow_succ, pow_succ]; ring

/-- Public word operations performed by a single reconstruction, including every visited node. -/
def historyTicks (ticks : ∀ t, Pack t → ℕ) :
    (t : ℕ) → (packHistory bottom epoch t).Index → ℕ
  | 0, _ => ticks 0 bottom
  | t+1, q =>
    (∑ i, historyTicks ticks t (q.1 i)) + ticks (t+1) ((packHistory bottom epoch (t+1)).term q)

/-- With cost at most `M` per pack at every level, reconstruction of a single final history
takes at most `(T+1) K^T M` ticks. No work is charged for unused profile branches. -/
theorem historyTicks_le (hK : 0 < K) (ticks : ∀ t, Pack t → ℕ) (M T : ℕ)
    (hm : ∀ t ≤ T, ∀ q, ticks t ((packHistory bottom epoch t).term q) ≤ M)
    (q : (packHistory bottom epoch T).Index) :
    historyTicks bottom epoch ticks T q ≤ (T + 1) * K^T * M := by
  induction T with
  | zero =>
    change ticks 0 bottom ≤ _
    simpa using (show ticks 0 bottom ≤ M from hm 0 le_rfl q)
  | succ t ih =>
    have hchild (i : Fin K) := ih (fun j hj => hm j (by omega)) (q.1 i)
    have hsum : ∑ i : Fin K, historyTicks bottom epoch ticks t (q.1 i) ≤ K * ((t+1) * K^t * M) := by
      simpa using (sum_le_sum (s := univ) (fun i _ => hchild i))
    have hpos : 1 ≤ K ^ (t+1) := Nat.one_le_pow _ _ hK
    calc
      _ ≤ K * ((t+1) * K^t * M) + M := add_le_add hsum (hm _ le_rfl q)
      _ ≤ K * ((t+1) * K^t * M) + K^(t+1) * M := by
        gcongr; exact Nat.le_mul_of_pos_left M hpos
      _ = _ := by rw [pow_succ]; ring

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenAdaptiveTree
section
/-!
# The actual adaptive K-ary history tree inside one shortening epoch

Each node stores its K distinct predecessor histories and its new joint
profile. For an arbitrary tuple of initial packs the histories are finite.
The associated numerical batch is indexed by these same nodes and keeps
the exact predecessor projections used in the tensor expansion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Packing Finset
open scoped Classical

universe u

/-- The ordered original leaves of a single depth-n node. -/
def Leaves (k : ℕ) (A : Type u) : ℕ → Type u
  | 0 => A
  | n+1 => Fin k → Leaves k A n

/-- Public free ports after n stages, with each child's indices kept distinct. -/
def Port (k : ℕ) (P : Type) : ℕ → Type
  | 0 => P
  | n+1 => Fin k × Port k P n

/-- The bit width of a free port is inherited from its original leaf. -/
def width {P : Type} (bits : P → ℕ) (k : ℕ) : (n : ℕ) → Port k P n → ℕ
  | 0 => bits
  | n+1 => fun p => width bits k n p.2

/-- The independent tensor product of the given K^n input packs. -/
def parallelLeaves {D k : ℕ} {P : Type} {bits : P → ℕ} {R A : Type*}
    (leaf : A → Pack D P bits R) : (n : ℕ) → Leaves k A n → Pack D (Port k P n) (width bits k n) R
  | 0, x => leaf x
  | n+1, x => parallelPacks (fun i => parallelLeaves leaf n (x i))

/-- One bounded-height family of adaptive profile choices on the actual
child states. No stage is requested beyond the final round. -/
structure System (k b : ℕ) (A : ℕ → Type u) where
  /-- Profile enumeration and output state of a step after its inputs are known. -/
  choose : ∀ n, n < b → (Fin k → A n) → ProfileSum (A (n+1))

/-- A node history names a physical state at its stage. The set of all
possible starting states may be infinite; each fixed input tuple has
only finitely many attainable histories. -/
structure Layer (A : Type u) where
  /-- History and its initial leaf names. -/
  Name : Type u
  /-- The chosen output state. -/
  state : Name → A

namespace System

variable {k b : ℕ} {A : ℕ → Type u} (S : System k b A)

/-- Nodes store predecessor names and the attained profile of their actual child states. -/
def layer : (j : ℕ) → Layer (A j)
  | 0 => ⟨A 0,id⟩
  | n+1 =>
    let old := layer n
    { Name := Σ c : Fin k → old.Name, Σ h : PLift (n < b), (S.choose n h.down (fun i => old.state (c i))).Index
      state := fun z => (S.choose n z.2.1.down (fun i => old.state (z.1 i))).term z.2.2 }

/-- The true predecessor projections and measured state quantities give
the numerical Batch for the finite-stage recurrence. -/
def batch (W X : ∀ n, A n → ℝ) : Batch k where
  Packs := fun n => (S.layer n).Name
  child := fun p => p.1
  length := fun {n} p => W n ((S.layer n).state p)
  concentration := fun {n} p => X n ((S.layer n).state p)

/-- Lift a fixed parent profile into the global node history above the
specified child histories, retaining all those histories. -/
def nextNames (j : ℕ) (hj : j < b) (c : Fin k → (S.layer j).Name) : ProfileSum (S.layer (j+1)).Name :=
  let p := S.choose j hj (fun i => (S.layer j).state (c i))
  ⟨p.Index,p.finite,fun q => ⟨c,⟨⟨hj⟩,q⟩⟩⟩

/-- All attainable histories above an arbitrary fixed tuple of original
leaf states. Distinct profile choices retain separate summands. -/
def histories : (n : ℕ) → n ≤ b → Leaves k (A 0) n → ProfileSum (S.layer n).Name
  | 0, _, a => ⟨PUnit,inferInstance,fun _ => a⟩
  | n+1, hn, a => combineProfiles (fun i => histories n (by omega) (a i)) (S.nextNames n (by omega))

variable {D : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
variable (pack : ∀ n, A n → Pack D (Port k P n) (width bits k n) R)

/-- A pointwise tensor identity on the concrete K child packs for each
attained next-stage profile. -/
def Exact : Prop :=
  ∀ j (hj : j < b) (c : Fin k → A j) (x : Ports (width bits k (j+1))),
    (parallelPacks (fun i => pack j (c i))).tensor x =
      ∑ q, (pack (j+1) ((S.choose j hj c).term q)).tensor x

set_option maxHeartbeats 1200000 in
/-- For every arbitrary input leaf tuple, the sum on the actual dependent
profile histories gives its full independent tensor product. -/
theorem tensor_histories (exact : S.Exact pack) (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (x : Ports (width bits k n)) :
    (parallelLeaves (pack 0) n a).tensor x =
      ∑ q, (pack n ((S.layer n).state ((S.histories n hn a).term q))).tensor x := by
  induction n with
  | zero =>
    exact (Fintype.sum_unique (fun _ : PUnit => (pack 0 a).tensor x)).symm
  | succ n ih =>
    let H := fun i : Fin k => S.histories n (by omega) (a i)
    let z := fun (i : Fin k) (t : (H i).Index) => (S.layer n).state ((H i).term t)
    refine (Network.parallel_value (fun i => (parallelLeaves (pack 0) n (a i)).layout)
      (fun i => (parallelLeaves (pack 0) n (a i)).table) x).trans ?_
    trans ∏ i : Fin k, ∑ h : (H i).Index, (pack n (z i h)).tensor (fun p => x (i,p))
    · exact prod_congr rfl fun i _ => ih (by omega) (a i) (fun p => x (i,p))
    rw [Fintype.prod_sum]
    change _ = ∑ y : Σ c : ∀ i, (H i).Index, (S.choose n (by omega) (fun i => z i (c i))).Index,
      (pack (n+1) ((S.choose n (by omega) (fun i => z i (y.1 i))).term y.2)).tensor x
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro c _
    exact (Network.parallel_value (fun i => (pack n (z i (c i))).layout)
      (fun i => (pack n (z i (c i))).table) x).symm.trans (exact n (by omega) (fun i => z i (c i)) x)

end System
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenAdaptiveInputs
section
/-!
# Restricting the physical batch to its actual input leaves

An upper bound on the cost of the chosen K^b leaves bounds every
history above those leaves. Other admissible starting packs at the
same cover level may have arbitrarily larger cost.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Packing

universe u

/-- A predicate on every original input in a finite leaf tuple. -/
def allLeaves {k : ℕ} {A : Type u} (test : A → Prop) : (n : ℕ) → Leaves k A n → Prop
  | 0, a => test a
  | n+1, a => ∀ i, allLeaves test n (a i)

namespace System

variable {k b : ℕ} {A : ℕ → Type u} (S : System k b A)

/-- A history passes the input bound precisely when each of its original
leaf states passes. -/
def fromInputs (test : A 0 → Prop) : (n : ℕ) → (S.layer n).Name → Prop
  | 0, a => test a
  | n+1, z => ∀ i, fromInputs test n (z.1 i)

/-- Every attained histogram history over a given leaf tuple has exactly
that tuple's admissible leaves. -/
theorem fromInputs_histories (test : A 0 → Prop) (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (ha : allLeaves test n a) (q : (S.histories n hn a).Index) :
    S.fromInputs test n ((S.histories n hn a).term q) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact fun i => ih (by omega) (a i) (ha i) (q.1 i)

/-- The actual K-ary batch restricted to nodes satisfying the chosen initial predicate. -/
def batchFrom (W X : ∀ n, A n → ℝ) (test : A 0 → Prop) : Batch k where
  Packs := fun n => {a : (S.layer n).Name // S.fromInputs test n a}
  child := fun z i => ⟨z.val.1 i,z.property i⟩
  length := fun {n} p => W n ((S.layer n).state p.val)
  concentration := fun {n} p => X n ((S.layer n).state p.val)

/-- Passing to the chosen input leaves preserves both stage bounds. -/
theorem stageBounds_batchFrom (W X : ∀ n, A n → ℝ) (test : A 0 → Prop)
    {hk : 0 < k} {r V : ℝ} {C : Fin b → ℝ}
    (rows : (S.batch W X).StageBounds hk r V C) :
    (S.batchFrom W X test).StageBounds hk r V C := fun i z => rows i z.val

end System
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenAdaptiveFlatten
section
/-!
# Flat port and leaf numbers of a complete shortening tree

The first branch digit is the most significant. A child number `i` and
local copy ordinal `j` have flat index `k^b * i + j`. Every flattened port
keeps its original width and every child pack keeps its own tensor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Packing
open scoped BigOperators

/-- Row-major numbering of the children and their depth-`b` leaves. -/
def copyIndex (k b : ℕ) : Fin k × Fin (k^b) ≃ Fin (k^(b+1)) :=
  finProdFinEquiv.trans (finCongr (by rw [pow_succ, Nat.mul_comm]))

/-- The first branch digit strides by the full number of copies beneath that branch. -/
theorem copyIndex_val (k b : ℕ) (i : Fin k) (j : Fin (k^b)) :
    (copyIndex k b (i,j)).val = k^b * i.val + j.val := Nat.add_comm _ _

def singletonPort (P : Type) : P ≃ Fin 1 × P where
  toFun p := (0,p)
  invFun p := p.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

/-- Relabel the free ports by their flat leaf number and their original port. -/
def portEquiv (k : ℕ) (P : Type) : (b : ℕ) → Port k P b ≃ Fin (k^b) × P
  | 0 => singletonPort P
  | b+1 => ((Equiv.refl (Fin k)).prodCongr (portEquiv k P b)).trans
      ((Equiv.prodAssoc (Fin k) (Fin (k^b)) P).symm.trans ((copyIndex k b).prodCongr (Equiv.refl P)))

/-- The child and local ordinal give the row-major flat port exactly. -/
theorem portEquiv_succ (k : ℕ) (P : Type) (b : ℕ) (i : Fin k) (p : Port k P b) :
    portEquiv k P (b+1) (i,p) = (copyIndex k b (i,(portEquiv k P b p).1),(portEquiv k P b p).2) := rfl

/-- The relabelling keeps the original bit width of every external slot. -/
theorem width_portEquiv {P : Type} (bits : P → ℕ) (k : ℕ) (b : ℕ) (p : Port k P b) :
    width bits k b p = bits (portEquiv k P b p).2 := by
  induction b with
  | zero => rfl
  | succ b ih => exact ih p.2

/-- A complete tree of arbitrary leaf values is bijective to an arbitrary flat array. -/
def leavesEquiv (k : ℕ) (A : Type*) : (b : ℕ) → (Fin (k^b) → A) ≃ Leaves k A b
  | 0 => Equiv.funUnique (Fin 1) A
  | b+1 => ((copyIndex k b).symm.arrowCongr (Equiv.refl A)).trans
      ((Equiv.curry (Fin k) (Fin (k^b)) A).trans (Equiv.piCongrRight fun _ => leavesEquiv k A b))

/-- A child receives exactly its contiguous row-major block of the input array. -/
theorem leavesEquiv_succ (k : ℕ) (A : Type*) (b : ℕ) (flat : Fin (k^(b+1)) → A) (i : Fin k) :
    leavesEquiv k A (b+1) flat i = leavesEquiv k A b (fun j => flat (copyIndex k b (i,j))) := rfl

/-- Pull a flat external assignment onto the nested free ports. -/
def nestedPorts {P : Type} (bits : P → ℕ) (k b : ℕ)
    (x : Ports (fun p : Fin (k^b) × P => bits p.2)) : Ports (width bits k b) :=
  fun p t => x (portEquiv k P b p) (Fin.cast (width_portEquiv bits k b p) t)

variable {D k : ℕ} {P : Type} {bits : P → ℕ} {R : Type*}

/-- A physical output pack presented with one flat leaf number on each free port.
Its internal sites, cables and local tensors are retained. -/
def flattenPack (b : ℕ) (p : Pack D (Port k P b) (width bits k b) R) :
    Pack D (Fin (k^b) × P) (fun q => bits q.2) R where
  layout := { p.layout with attach := fun q => p.layout.attach ((portEquiv k P b).symm q) }
  table v a x := p.table v a (fun q t =>
    x ⟨portEquiv k P b q.val, by
      change p.layout.attach ((portEquiv k P b).symm (portEquiv k P b q.val)) = v
      rw [Equiv.symm_apply_apply]; exact q.property⟩ (Fin.cast (width_portEquiv bits k b q.val) t))

/-- Relabelling free ports commutes with the contraction of the actual output network. -/
theorem tensor_flattenPack [CommSemiring R] (b : ℕ) (p : Pack D (Port k P b) (width bits k b) R)
    (x : Ports (fun q : Fin (k^b) × P => bits q.2)) :
    (flattenPack b p).tensor x = p.tensor (nestedPorts bits k b x) := rfl

private theorem flat_product [CommSemiring R] {A : Type*} (leaf : A → Pack D P bits R) (b : ℕ)
    (flat : Fin (k^b) → A) (x : Ports (fun q : Fin (k^b) × P => bits q.2)) :
    (parallelLeaves leaf b (leavesEquiv k A b flat)).tensor (nestedPorts bits k b x) =
      ∏ i, (leaf (flat i)).tensor (fun p => x (i,p)) := by
  induction b with
  | zero =>
    exact (Fintype.prod_unique (fun i : Fin 1 => (leaf (flat i)).tensor (fun p => x (i,p)))).symm
  | succ b ih =>
    let N := fun i : Fin k => parallelLeaves leaf b (leavesEquiv k A b (fun j => flat (copyIndex k b (i,j))))
    have hprod := Network.parallel_value (fun i => (N i).layout) (fun i => (N i).table) (nestedPorts bits k (b+1) x)
    refine hprod.trans ?_
    let f (z : Fin (k^(b+1))) := (leaf (flat z)).tensor (fun p => x (z,p))
    have he := (copyIndex k b).prod_comp f
    rw [Fintype.prod_prod_type] at he
    apply Eq.trans _ he
    exact Finset.prod_congr rfl fun i _ => ih (fun j => flat (copyIndex k b (i,j)))
      (fun q => x (copyIndex k b (i,q.1),q.2))

/-- For every flat array of arbitrary input packs, nested parallel grouping has the same
tensor as their ordinary flat parallel union, with the exact free-port relabelling. -/
theorem tensor_parallelLeaves [CommSemiring R] {A : Type*} (leaf : A → Pack D P bits R) (b : ℕ)
    (flat : Fin (k^b) → A) (x : Ports (fun q : Fin (k^b) × P => bits q.2)) :
    (flattenPack b (parallelLeaves leaf b (leavesEquiv k A b flat))).tensor x =
      (parallelPacks (fun i => leaf (flat i))).tensor x :=
  (flat_product leaf b flat x).trans (Network.parallel_value (fun i => (leaf (flat i)).layout)
    (fun i => (leaf (flat i)).table) x).symm

/-- The full dependent histogram sum for one inner epoch, exposed on the flat external ports
required by the next placement or sewing operation. -/
theorem System.tensor_flatHistories [CommSemiring R] {b : ℕ} {A : ℕ → Type*} (S : System k b A)
    (pack : ∀ n, A n → Pack D (Port k P n) (width bits k n) R) (exact : S.Exact pack)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (x : Ports (fun q : Fin (k^n) × P => bits q.2)) :
    (parallelPacks (fun i => pack 0 (flat i))).tensor x =
      ∑ q, (flattenPack n (pack n ((S.layer n).state ((S.histories n hn (leavesEquiv k (A 0) n flat)).term q)))).tensor x :=
  (tensor_parallelLeaves (pack 0) n flat x).symm.trans
    (S.tensor_histories pack exact n hn (leavesEquiv k (A 0) n flat) (nestedPorts bits k n x))

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalRowTree
section
/-! # Fixed numeric names of original ports in a physical row history

A combining node preserves a child's original port row with a fixed offset.
The history may change the physical state and the identities of all newly
allocated rows. The original port row is nevertheless a sum of the offsets
of its public child digits and its bottom row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Crossing Shortening Adaptive

variable {k b D : ℕ} {A : ℕ → Type*} {P : Type} {bits : P → ℕ}
    (S : System k b A)
    (layout : ∀ n, A n → Network D (Port k P n) (width bits k n))
    (cap : ℕ → ℕ) (offset : ℕ → Fin k → ℕ)

/-- The actual sparse rows produced by one attained histogram. Original
child ports keep their rows inside the child's public rectangle. -/
structure Step where
  /-- Build the successor embedding from the incoming physical site rows. -/
  emit : ∀ n (hn : n < b) (c : Fin k → A n)
    (_ : ∀ j, (layout n (c j)).Site ↪ Fin (cap n)) (q : (S.choose n hn c).Index),
    (layout (n+1) ((S.choose n hn c).term q)).Site ↪ Fin (cap (n+1))
  /-- Read the numeric row of the physical successor at an original child port. -/
  atPort : ∀ n hn c ids q (j : Fin k) (p : Port k P n),
    (emit n hn c ids q ((layout (n+1) ((S.choose n hn c).term q)).attach (j,p))).val =
      offset n j + (ids j ((layout n (c j)).attach p)).val

/-- The actual physical state at a selected history index. -/
noncomputable def state (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (q : (S.histories n hn a).Index) := (S.layer n).state ((S.histories n hn a).term q)

variable {S layout cap offset}
variable (step : Step S layout cap offset)

/-- Real sparse site rows after a history, starting from the given physical bottom rows. -/
noncomputable def historyRows :
    (n : ℕ) → (hn : n ≤ b) → (flat : Fin (k^n) → A 0) →
    (∀ i, (layout 0 (flat i)).Site ↪ Fin (cap 0)) →
    (q : (S.histories n hn (leavesEquiv k (A 0) n flat)).Index) →
    (layout n (state S n hn (leavesEquiv k (A 0) n flat) q)).Site ↪ Fin (cap n)
  | 0, _, _, bottom, _ => bottom 0
  | n+1, hn, flat, bottom, q => by
    let hl := Nat.lt_of_succ_le hn
    let child := fun j : Fin k => fun i => flat (copyIndex k n (j,i))
    let c := fun j : Fin k => state S n hl.le (leavesEquiv k (A 0) n (child j)) (q.1 j)
    exact step.emit n hl c (fun j => historyRows n hl.le (child j)
      (fun i => bottom (copyIndex k n (j,i))) (q.1 j)) q.2

/-- Public offsets of the digits of a leaf number. Only the padded level
capacities and the row-major leaf ordinal enter this function. -/
def flatOffset (offset : ℕ → Fin k → ℕ) : (n : ℕ) → Fin (k^n) → ℕ
  | 0, _ => 0
  | n+1, u =>
    let d := (copyIndex k n).symm u
    offset n d.1 + flatOffset offset n d.2

/-- A leaf address is computed by placing its child rectangle at the public
offset and then applying the same lookup to the remaining digits. -/
theorem flatOffset_succ (offset : ℕ → Fin k → ℕ) (n : ℕ) (j : Fin k) (u : Fin (k^n)) :
    flatOffset offset (n+1) (copyIndex k n (j,u)) = offset n j + flatOffset offset n u := by
  simp only [flatOffset,Equiv.symm_apply_apply]

/-- The stable physical row at every original port is exactly its bottom
site number plus the public digit offsets. This holds for all actual profiles. -/
theorem historyRows_attach (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (bottom : ∀ i, (layout 0 (flat i)).Site ↪ Fin (cap 0))
    (q : (S.histories n hn (leavesEquiv k (A 0) n flat)).Index) (p : Port k P n) :
    let key := portEquiv k P n p
    (historyRows step n hn flat bottom q
      ((layout n (state S n hn (leavesEquiv k (A 0) n flat) q)).attach p)).val =
      flatOffset offset n key.1 + (bottom key.1 ((layout 0 (flat key.1)).attach key.2)).val := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    rcases p with ⟨j,p⟩
    let hl := Nat.lt_of_succ_le hn
    let child := fun u : Fin k => fun i => flat (copyIndex k n (u,i))
    let c := fun u : Fin k => state S n hl.le (leavesEquiv k (A 0) n (child u)) (q.1 u)
    let ids := fun u : Fin k => historyRows step n hl.le (child u)
      (fun i => bottom (copyIndex k n (u,i))) (q.1 u)
    have hs := step.atPort n hl c ids q.2 j p
    have hc := ih hl.le (child j) (fun i => bottom (copyIndex k n (j,i))) (q.1 j) p
    dsimp only at hc ⊢
    rw [portEquiv_succ,flatOffset_succ]
    exact hs.trans ((congrArg (offset n j + ·) hc).trans (Nat.add_assoc ..).symm)

/-- Reading a flattened port of the terminal pack uses the fixed arithmetic
lookup of its flat leaf number, followed by the original bottom site row. -/
theorem flat_attach (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (bottom : ∀ i, (layout 0 (flat i)).Site ↪ Fin (cap 0))
    (q : (S.histories n hn (leavesEquiv k (A 0) n flat)).Index) (u : Fin (k^n)) (p : P) :
    (historyRows step n hn flat bottom q
      ((layout n (state S n hn (leavesEquiv k (A 0) n flat) q)).attach ((portEquiv k P n).symm (u,p)))).val =
      flatOffset offset n u + (bottom u ((layout 0 (flat u)).attach p)).val := by
  let name (key : Fin (k^n) × P) :=
    flatOffset offset n key.1 + (bottom key.1 ((layout 0 (flat key.1)).attach key.2)).val
  exact (historyRows_attach step n hn flat bottom q ((portEquiv k P n).symm (u,p))).trans
    (congrArg name ((portEquiv k P n).apply_symm_apply (u,p)))

variable (S) (read : ∀ n, A n → Port k P n → ℕ) (offset)
    (next : ∀ n (hn : n < b) c (q : (S.choose n hn c).Index) j p,
      read (n+1) ((S.choose n hn c).term q) (j,p) = offset n j + read n (c j) p)

include next in
/-- A row read directly from each complete state follows the fixed child
offsets down its attained history. The original leaves may have different
physical layouts and assigned row numbers. -/
theorem assignedRows (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (q : (S.histories n hn (leavesEquiv k _ n flat)).Index) (p : Port k P n) :
    let z := portEquiv k P n p
    read n (state S n hn (leavesEquiv k _ n flat) q) p =
      flatOffset offset n z.1 + read 0 (flat z.1) z.2 := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    obtain ⟨j,p⟩ := p
    let hl := Nat.lt_of_succ_le hn
    let child := fun j : Fin k => fun u => flat (copyIndex k n (j,u))
    let c := fun j => state S n hl.le (leavesEquiv k _ n (child j)) (q.1 j)
    have hs := next n hl c q.2 j p
    have hc := ih hl.le (child j) (q.1 j) p
    dsimp only at hc ⊢
    rw [portEquiv_succ,flatOffset_succ]
    exact hs.trans ((congrArg (offset n j + ·) hc).trans (Nat.add_assoc ..).symm)

include next in
/-- The final row in the physical history on the specified flat leaves,
read using the public copy number and original port. -/
theorem assignedRows_flat (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (q : (S.histories n hn (leavesEquiv k _ n flat)).Index) (z : Fin (k^n) × P) :
    read n (state S n hn (leavesEquiv k _ n flat) q) ((portEquiv k P n).symm z) =
      flatOffset offset n z.1 + read 0 (flat z.1) z.2 :=
  (assignedRows S offset read next n hn flat q ((portEquiv k P n).symm z)).trans
    (congrArg (fun y : Fin (k^n) × P => flatOffset offset n y.1 + read 0 (flat y.1) y.2)
      ((portEquiv k P n).apply_symm_apply z))

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryBits
section
/-! # Bitwise correspondence for compact private and live demands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Every private bit is delivered once in one of the two possible tail pieces. The
source address is the original address in the concatenated reserved tails and the
destination is the proper offset at its assigned bundle/site. -/
theorem Layout.private_bit (d : Layout) (placed : ℕ → ℕ × ℕ) (j : ℕ)
    (ht : 0 < d.literal/2) (short : d.description ≤ d.literal/2) (bit : Fin d.description) :
    ∃! k : Fin 2, ∃ delta : ℕ,
      let row := d.privateRow placed j k
      delta < row.width ∧ row.cell = (placed j).1 ∧
        row.slot + delta = (placed j).2 + bit ∧
        (row.team * d.processors + row.processor)*(d.literal/2) +
          (row.offset + delta - (d.literal-d.literal/2)) = j*d.description + bit := by
  let start := j*d.description
  let tail := d.literal/2
  let sl (k : Fin 2) := slice start d.description tail k
  obtain ⟨k,hk,huniq⟩ := short_slice_cover (start := start) ht short bit
  have lower (x : Fin 2) : start ≤ (sl x).1 ∧ (start/tail+x)*tail ≤ (sl x).1 := by
    simp [sl,slice]
  refine ⟨k,⟨start+bit-(sl k).1,?_,rfl,?_,?_⟩,?_⟩
  · change start+bit-(sl k).1 < (sl k).2
    change (sl k).1 ≤ start+bit ∧ start+bit < (sl k).1 + (sl k).2 at hk
    omega
  · change (placed j).2 + ((sl k).1-start) + (start+bit-(sl k).1) = _
    have := (lower k).1
    change (sl k).1 ≤ start+bit ∧ _ at hk
    omega
  · let a := start/tail+k.val
    change (a/d.processors*d.processors+a%d.processors)*tail +
      (d.literal-tail+((sl k).1-a*tail)+(start+bit-(sl k).1)-(d.literal-tail)) = start+bit
    rw [Nat.div_add_mod' a d.processors]
    have hlow : a*tail ≤ (sl k).1 := (lower k).2
    change (sl k).1 ≤ start+bit ∧ _ at hk
    omega
  · rintro k' ⟨delta, hd, _, he, _⟩
    apply huniq
    change delta < (sl k').2 at hd
    change (placed j).2 + ((sl k').1-start) + delta = (placed j).2 + bit at he
    change (sl k').1 ≤ start+bit ∧ start+bit < (sl k').1 + (sl k').2
    have := (lower k').1
    omega

/-- Every bit of a literal or extra field is delivered in precisely one site-block
piece. Both offsets are measured in their actual ranges, and the block's placement
selects the receiving cell. -/
theorem Layout.live_bit (d : Layout) (placed : ℕ → ℕ × ℕ) (t p f : ℕ)
    (hb : 0 < d.block) (bit : Fin d.literal) :
    let start := p*d.stride + f*(d.literal+(d.teams-1)*d.link)
    let pos := start + bit
    let dest := placed (t*d.sites+pos/d.block)
    ∃! k : Fin (d.literal/d.block+2), ∃ delta : ℕ,
      let row := d.liveRow placed t p f k
      delta < row.width ∧ row.offset + delta = bit ∧ row.cell = dest.1 ∧
        row.slot + delta = dest.2 + pos%d.block := by
  dsimp only
  let start := p*d.stride + f*(d.literal+(d.teams-1)*d.link)
  let sl (k : ℕ) := slice start d.literal d.block k
  let pos := start + bit
  obtain ⟨k,hk,hu⟩ := slice_cover (start := start) hb bit
  have h : (sl k).1 ≤ pos ∧ pos < (sl k).1+(sl k).2 := hk
  have hi := (mem_slice_iff ..).mp hk
  have hp : pos / d.block = start/d.block+k.val := by
    apply Nat.le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.succ_mul] using hi.2.2.2))
    · exact (Nat.le_div_iff_mul_le hb).mpr hi.2.2.1
  have hlo : start ≤ (sl k).1 ∧ (start/d.block+k.val)*d.block ≤ (sl k).1 := by simp [sl,slice]
  refine ⟨k, ⟨pos-(sl k).1,?_,?_,?_,?_⟩,?_⟩
  · change pos-(sl k).1 < (sl k).2
    omega
  · change (sl k).1-start + (pos-(sl k).1) = bit.val
    dsimp [pos] at *
    omega
  · change (placed (t*d.sites + (start/d.block+k.val))).1 = (placed (t*d.sites+pos/d.block)).1
    rw [hp]
  · change (placed (t*d.sites+(start/d.block+k.val))).2 + ((sl k).1-(start/d.block+k.val)*d.block) +
      (pos-(sl k).1) = (placed (t*d.sites+pos/d.block)).2 + pos%d.block
    have hm := Nat.div_add_mod' pos d.block
    rw [hp] at hm ⊢
    omega
  · rintro k' ⟨delta,hd,he,_,_⟩
    apply hu
    change delta < (sl k').2 at hd
    change (sl k').1-start + delta = bit.val at he
    have hlow : start ≤ (sl k').1 := by simp [sl,slice]
    change (sl k').1 ≤ start+bit ∧ start+bit < (sl k').1+(sl k').2
    omega

/-- With the consecutive initial-site slot allocation, all three passes together inspect
at most eight candidates per team and initial site, independently of the bit widths. -/
theorem Layout.candidates_le (d : Layout) (hb : 0 < d.block) (fields : d.fields ≤ 2)
    (room : d.processors*d.literal ≤ d.sites*d.block) (sites : d.processors ≤ d.sites)
    (entries : d.entries ≤ d.teams*d.sites) : d.candidates ≤ 8*(d.teams*d.sites) := by
  have hmul : (d.processors*(d.literal/d.block))*d.block ≤ d.sites*d.block := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)).trans room
  have hpieces : d.processors*(d.literal/d.block+2) ≤ 3*d.sites := by
    have h := Nat.le_of_mul_le_mul_right hmul hb
    rw [Nat.mul_add]
    omega
  calc
    d.candidates = 2*d.entries + (d.teams*d.fields)*(d.processors*(d.literal/d.block+2)) := by
      unfold candidates; ring
    _ ≤ 2*(d.teams*d.sites) + (d.teams*2)*(3*d.sites) := Nat.add_le_add
      (Nat.mul_le_mul_left _ entries) (Nat.mul_le_mul (Nat.mul_le_mul_left _ fields) hpieces)
    _ = _ := by ring

/-- Reading a private source through the concatenated processor tails returns the
original bit in the bundle/site description, with the same row-major offset as the router. -/
theorem Layout.private_storage (d : Layout) (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (strings : Fin d.entries → Fin d.description → Bool) (j : Fin d.entries) (b : Fin d.description) :
    let width : Fin d.entries → ℕ := fun _ => d.description
    let cap : ∑ x, width x ≤ d.teams*d.processors*(d.literal/2) := by simpa [width] using fits
    let a := tailAddress width cap ⟨j,b⟩
    (finProdFinEquiv a).val = j.val*d.description+b.val ∧ storeTails width strings a = strings j b := by
  dsimp only
  refine ⟨?_,read_stored_bit ..⟩
  rw [tailAddress_linear]
  simp

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryKeys
section
/-! # Row-major candidate indices in the populated delivery table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Arithmetic index of one private bundle/site and one of its two tail pieces. -/
def privateIndex (j k : ℕ) := 2*j+k

/-- Arithmetic index of a live delivery piece in team, processor, field and site order. -/
def Layout.liveIndex (d : Layout) (t p f k : ℕ) :=
  2*d.entries + (d.literal/d.block+2)*(d.fields*(d.processors*t+p)+f)+k

private theorem pair_index_lt {n m i j : ℕ} (hi : i < n) (hj : j < m) : m*i+j < n*m := by
  have h := Nat.mul_le_mul_left m (show i+1 ≤ n from hi)
  rw [Nat.mul_succ] at h
  rw [Nat.mul_comm n m]
  omega

/-- Every private pair of indices decodes to its actual candidate, in its prefix of
the table. -/
theorem Layout.row_privateIndex (d : Layout) (pp lp : ℕ → ℕ × ℕ) (j : Fin d.entries) (k : Fin 2) :
    privateIndex j k < d.candidates ∧ d.row pp lp (privateIndex j k) = d.privateRow pp j k := by
  have h := pair_index_lt j.isLt k.isLt
  rw [Nat.mul_comm d.entries 2] at h
  refine ⟨h.trans_le (Nat.le_add_right ..),?_⟩
  simp only [Layout.row,privateIndex,h,ite_true,Nat.mul_add_div (by decide : 0 < 2),
    Nat.div_eq_of_lt k.isLt,Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt k.isLt]

/-- Every legal team, processor, field and intersected-site step decodes to that same
live-field candidate in the public directory. -/
theorem Layout.row_liveIndex (d : Layout) (pp lp : ℕ → ℕ × ℕ) (t : Fin d.teams) (p : Fin d.processors)
    (f : Fin d.fields) (k : Fin (d.literal/d.block+2)) :
    d.liveIndex t p f k < d.candidates ∧ d.row pp lp (d.liveIndex t p f k) = d.liveRow lp t p f k := by
  have h₁ := pair_index_lt t.isLt p.isLt
  have h₂ := pair_index_lt h₁ f.isLt
  have h₃ := pair_index_lt h₂ k.isLt
  refine ⟨?_,?_⟩
  · unfold liveIndex candidates
    omega
  · have hn : ¬ d.liveIndex t p f k < 2*d.entries := by unfold liveIndex; omega
    rw [Layout.row,ite_eq_right hn]
    simp only [liveIndex,Nat.add_assoc,Nat.add_sub_cancel_left,
      Nat.mul_add_div (Nat.zero_lt_of_lt k.isLt),Nat.mul_add_div (Nat.zero_lt_of_lt f.isLt),
      Nat.mul_add_div (Nat.zero_lt_of_lt p.isLt),Nat.div_eq_of_lt k.isLt,Nat.div_eq_of_lt f.isLt,
      Nat.div_eq_of_lt p.isLt,Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt k.isLt,
      Nat.mod_eq_of_lt f.isLt,Nat.mod_eq_of_lt p.isLt]

/-- The compact table contains precisely the nonempty rows at publicly enumerated
candidate positions. -/
theorem Layout.mem_directory_iff (d : Layout) (pp lp : ℕ → ℕ × ℕ) (r : Row) :
    r ∈ d.directory pp lp ↔ ∃ i < d.candidates, d.row pp lp i = r ∧ 0 < r.width := by
  simp only [directory,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
  aesop

/-- Every private bit in the concatenation has a populated record carrying it from its
actual reserved processor tail to its receiving slot. -/
theorem Layout.private_delivered (d : Layout) (pp lp : ℕ → ℕ × ℕ) (j : Fin d.entries)
    (ht : 0 < d.literal/2) (hs : d.description ≤ d.literal/2) (bit : Fin d.description) :
    ∃ r ∈ d.directory pp lp, ∃ e < r.width,
      r.cell = (pp j).1 ∧ r.slot+e = (pp j).2+bit ∧
      (r.team*d.processors+r.processor)*(d.literal/2)+(r.offset+e-(d.literal-d.literal/2)) =
        j.val*d.description+bit := by
  obtain ⟨k,⟨e,he,hc,hd,hsrc⟩,_⟩ := d.private_bit pp j ht hs bit
  obtain ⟨hindex,hrow⟩ := d.row_privateIndex pp lp j k
  exact ⟨_,(d.mem_directory_iff ..).mpr ⟨_,hindex,hrow,Nat.zero_lt_of_lt he⟩,e,he,hc,hd,hsrc⟩

/-- Every processor pin, including the extra substituted pin field, reaches its original
site-block slot through an actually populated interval. -/
theorem Layout.live_delivered (d : Layout) (pp lp : ℕ → ℕ × ℕ) (t : Fin d.teams) (p : Fin d.processors)
    (f : Fin d.fields) (hb : 0 < d.block) (bit : Fin d.literal) :
    let pos := p.val*d.stride+f.val*(d.literal+(d.teams-1)*d.link)+bit
    let dest := lp (t.val*d.sites+pos/d.block)
    ∃ r ∈ d.directory pp lp, ∃ e < r.width, r.team = t.val ∧ r.processor = p.val ∧
      r.field = f.val ∧ r.offset+e = bit.val ∧ r.cell = dest.1 ∧ r.slot+e = dest.2+pos%d.block := by
  obtain ⟨k,⟨e,he,ho,hc,hd⟩,_⟩ := d.live_bit lp t p f hb bit
  obtain ⟨hindex,hrow⟩ := d.row_liveIndex pp lp t p f k
  exact ⟨_,(d.mem_directory_iff ..).mpr ⟨_,hindex,hrow,Nat.zero_lt_of_lt he⟩,e,he,rfl,rfl,rfl,ho,hc,hd⟩

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryInverse
section
/-! # Inverting the source-bit address of a populated delivery interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

theorem quotient {x i block : ℕ} (hb : 0 < block) (lo : i*block ≤ x)
    (hi : x < i*block+block) : x/block = i :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr
    (by simpa only [Nat.succ_mul] using hi))) ((Nat.le_div_iff_mul_le hb).mpr lo)

theorem inside {start len block k e : ℕ} (h : e < (slice start len block k).2) :
    let x := (slice start len block k).1+e
    start ≤ x ∧ x < start+len ∧ (start/block+k)*block ≤ x ∧ x < (start/block+k)*block+block :=
  (mem_slice_iff ..).mp ⟨Nat.le_add_right ..,Nat.add_lt_add_left h _⟩

/-- Reconstruct the originating candidate and its local bit offset from a physical
processor and a bit of its private literal tail. -/
def Layout.recoverPrivate (d : Layout) (team proc off : ℕ) : ℕ × ℕ :=
  let tail := d.literal/2
  let procNum := team*d.processors+proc
  let x := procNum*tail+off
  let j := x/d.description
  let k := procNum-(j*d.description/tail)
  (privateIndex j k,x-(slice (j*d.description) d.description tail k).1)

/-- Reconstruct the originating candidate and offset from a processor's literal or
additional pinned field. -/
def Layout.recoverLive (d : Layout) (team proc field off : ℕ) : ℕ × ℕ :=
  let start := proc*d.stride+field*(d.literal+(d.teams-1)*d.link)
  let pos := start+off
  let k := pos/d.block-start/d.block
  (d.liveIndex team proc field k,pos-(slice start d.literal d.block k).1)

/-- A private source bit is inside the reserved tail, and determines its row and
intra-row offset uniquely, even at a boundary between processors. -/
theorem Layout.recover_privateRow (d : Layout) (pp : ℕ → ℕ × ℕ) (j k e : ℕ) :
    let row := d.privateRow pp j k
    let off := row.offset+e-(d.literal-d.literal/2)
    e < row.width → off < d.literal/2 ∧
      d.recoverPrivate row.team row.processor off = (privateIndex j k,e) := by
  let start := j*d.description
  let tail := d.literal/2
  let num := start/tail+k
  let sl := slice start d.description tail k
  let off := sl.1-num*tail+e
  let pos := sl.1+e
  have hlow : num*tail ≤ sl.1 := le_max_right ..
  have ho : d.literal-tail+(sl.1-num*tail)+e-(d.literal-tail) = off := by dsimp [off]; omega
  dsimp only
  intro hd
  change e < sl.2 at hd
  obtain ⟨hstart,hend,_,hblock⟩ := inside hd
  change start ≤ pos at hstart
  change pos < start+d.description at hend
  change pos < num*tail+tail at hblock
  have hx : num*tail+off = pos := by dsimp only [off,pos]; omega
  have hdiv : pos/d.description = j := quotient (by omega) hstart hend
  change d.literal-tail+(sl.1-num*tail)+e-(d.literal-tail) < tail ∧
    d.recoverPrivate (num/d.processors) (num%d.processors)
      (d.literal-tail+(sl.1-num*tail)+e-(d.literal-tail)) = _
  rw [ho]
  refine ⟨by omega,?_⟩
  simp only [recoverPrivate,Nat.div_add_mod',show num*(d.literal/2)+off = pos from hx,hdiv]
  have hsub : num-j*d.description/(d.literal/2) = k := by dsimp only [num,start,tail]; omega
  rw [hsub]
  change (_,pos-sl.1) = _
  congr 1
  dsimp only [pos]
  omega

/-- A live delivery address lies within the processor field and determines its original
public row and local offset. -/
theorem Layout.recover_liveRow (d : Layout) (lp : ℕ → ℕ × ℕ) (t p f k e : ℕ)
    (hb : 0 < d.block) :
    let row := d.liveRow lp t p f k
    e < row.width → row.offset+e < d.literal ∧
      d.recoverLive row.team row.processor row.field (row.offset+e) = (d.liveIndex t p f k,e) := by
  let start := p*d.stride+f*(d.literal+(d.teams-1)*d.link)
  let sl := slice start d.literal d.block k
  let pos := sl.1+e
  dsimp only
  intro hd
  change e < sl.2 at hd
  obtain ⟨_,hend,hlo,hhi⟩ := inside hd
  change pos < start+d.literal at hend
  have hleft : start ≤ sl.1 := le_max_left ..
  have hx : start+(sl.1-start+e) = pos := by dsimp only [pos]; omega
  have hdiv : pos/d.block = start/d.block+k := quotient hb hlo hhi
  change sl.1-start+e < d.literal ∧ d.recoverLive t p f (sl.1-start+e) = _
  refine ⟨by omega,?_⟩
  change (d.liveIndex t p f ((start+_)/d.block-start/d.block),
    (start+_)-(slice start d.literal d.block ((start+_)/d.block-start/d.block)).1) = _
  rw [hx,hdiv,Nat.add_sub_cancel_left]
  change (_,pos-sl.1) = _
  congr 1
  dsimp only [pos]
  omega

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryBudget
section
/-! # Source traffic of the executable Section 7.3 delivery directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Bits of the compact directory classified by their original candidate and source team.
Empty intersections have empty fibers, exactly as in the compacting writer. -/
abbrev SourceBits (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ) :=
  (i : Fin d.candidates) × Fin (if (d.row pp lp i).team = team then (d.row pp lp i).width else 0)

/-- Each private-tail bit may be sourced once in addition to its occurrence among the
ordinary literal pins. Additional-field bits occupy their own addresses. -/
abbrev SourceSlots (d : Layout) :=
  (Fin d.processors × Fin (d.literal/2)) ⊕ (Fin d.processors × Fin d.fields × Fin d.literal)

private def decode (d : Layout) (team : ℕ) : SourceSlots d → ℕ × ℕ
  | .inl (p,a) => d.recoverPrivate team p a
  | .inr (p,f,a) => d.recoverLive team p f a

theorem liveReencode (d : Layout) (i : ℕ) (hi : 2*d.entries ≤ i) :
    let j := i-2*d.entries
    let k := d.literal/d.block+2
    let u := j/k
    let a := u/d.fields
    d.liveIndex (a/d.processors) (a%d.processors) (u%d.fields) (j%k) = i := by
  simp only [Layout.liveIndex,Nat.div_add_mod]
  rw [Nat.add_assoc,Nat.div_add_mod,Nat.add_sub_of_le hi]

private theorem reconstruct (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block)
    (b : SourceBits d pp lp team) : ∃ a : SourceSlots d, decode d team a = (b.1.val,b.2.val) := by
  obtain ⟨i,e⟩ := b
  let row := d.row pp lp i
  have he := e.isLt
  change e.val < (if row.team = team then row.width else 0) at he
  by_cases hteam : row.team = team
  · have hwidth : e.val < row.width := he.trans_eq (ite_eq_left hteam)
    by_cases priv : i.val < 2*d.entries
    · let j := i.val/2
      let k := i.val%2
      have er : row = d.privateRow pp j k := by simp only [row,Layout.row,priv,ite_true,j,k]
      have hr : row.processor < d.processors := by
        rw [er]
        exact Nat.mod_lt _ hp
      have hh := d.recover_privateRow pp j k e.val (er ▸ hwidth)
      rw [← er] at hh
      obtain ⟨ht,hback⟩ := hh
      let a : SourceSlots d := .inl (⟨row.processor,hr⟩,⟨row.offset+e-(d.literal-d.literal/2),ht⟩)
      refine ⟨a,?_⟩
      change d.recoverPrivate team row.processor _ = _
      exact ((congrArg (fun t => d.recoverPrivate t row.processor (row.offset+e-(d.literal-d.literal/2))) hteam.symm).trans hback).trans (Prod.ext (Nat.div_add_mod i.val 2) rfl)
    · let j := i.val-2*d.entries
      let k := d.literal/d.block+2
      let u := j/k
      let a := u/d.fields
      let t := a/d.processors
      let p := a%d.processors
      let f := u%d.fields
      let step := j%k
      have er : row = d.liveRow lp t p f step := by simp only [row,Layout.row,priv,ite_false,t,p,f,step,a,u,j,k]
      have hh := d.recover_liveRow lp t p f step e.val hb (er ▸ hwidth)
      rw [← er] at hh
      obtain ⟨ht,hback⟩ := hh
      have hr : row.processor < d.processors := er ▸ Nat.mod_lt _ hp
      have hfield : row.field < d.fields := er ▸ Nat.mod_lt _ hf
      let s : SourceSlots d := .inr (⟨row.processor,hr⟩,⟨row.field,hfield⟩,⟨row.offset+e,ht⟩)
      refine ⟨s,?_⟩
      change d.recoverLive team row.processor row.field (row.offset+e) = _
      exact ((congrArg (fun t => d.recoverLive t row.processor row.field (row.offset+e)) hteam.symm).trans hback).trans (Prod.ext (liveReencode d i.val (by omega)) rfl)
  · exact (Nat.not_lt_zero _ (he.trans_eq (ite_eq_right hteam))).elim

/-- Source bits carried by the actual compact directory inject into the distinct
processor-tail and literal/extra field positions within their source team. -/
theorem Layout.outgoing_bound (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block) :
    (∑ i : Fin d.candidates, if (d.row pp lp i).team = team then (d.row pp lp i).width else 0) ≤
      d.processors*(d.literal/2) + d.processors*(d.fields*d.literal) := by
  classical
  let addr (b : SourceBits d pp lp team) := Classical.choose (reconstruct d pp lp team hp hf hb b)
  have inv (b : SourceBits d pp lp team) : decode d team (addr b) = (b.1.val,b.2.val) :=
    Classical.choose_spec (reconstruct d pp lp team hp hf hb b)
  have hinj : Function.Injective addr := by
    rintro ⟨i,e⟩ ⟨j,f⟩ eq
    have h := (inv ⟨i,e⟩).symm.trans ((congrArg (decode d team) eq).trans (inv ⟨j,f⟩))
    have hij : i = j := Fin.ext (congrArg Prod.fst h)
    subst j
    exact congrArg (Sigma.mk i) (Fin.ext (congrArg Prod.snd h))
  simpa only [SourceBits,SourceSlots,Fintype.card_sigma,Fintype.card_fin,Fintype.card_sum,
    Fintype.card_prod] using Fintype.card_le_of_injective addr hinj

/-- The same outgoing bound holds when summed directly over the populated rows read
by the router. This gives at most twice the team's literal width for one source field
and at most three times that width when the additional pinned field is present. -/
theorem Layout.populated_outgoing (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block) :
    ((d.directory pp lp).map fun r => if r.team = team then r.width else 0).sum ≤
      (d.fields+1)*(d.processors*d.literal) := by
  let cost (r : Row) := if r.team = team then r.width else 0
  have del (xs : List Row) :
      ((xs.filter fun r => 0 < r.width).map cost).sum = (xs.map cost).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : 0 < x.width
      · simp [h,ih]
      · have h0 : x.width = 0 := by omega
        simp [ih,cost,h0]
  have eq : ((d.directory pp lp).map cost).sum =
      ∑ i : Fin d.candidates, cost (d.row pp lp i) := by
    rw [directory,del,List.map_map,Finset.sum_fin_eq_sum_range]
    rw [← List.sum_toFinset (cost ∘ d.row pp lp) List.nodup_range, List.toFinset_range]
    exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])
  change ((d.directory pp lp).map cost).sum ≤ _
  rw [eq]
  calc
    _ ≤ _ := d.outgoing_bound pp lp team hp hf hb
    _ ≤ d.processors*d.literal+d.processors*(d.fields*d.literal) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_le_self ..)) _
    _ = _ := by ring

end Packing.Directory

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CoverFramePositionLaw
section


/-! # Normalized hyperbolic area on an exact position tile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Matrix Set UpperHalfPlane
open scoped ENNReal NNReal

/-- The real special linear group preserves the hyperbolic area density `dx dy / y²`. -/
theorem measurePreserving_plane_action (g : SL) :
    MeasurePreserving (fun z : ℍ => g • z) volume volume :=
  measurePreserving_smul (g : GL (Fin 2) ℝ) volume

/-- Hyperbolic area is strictly positive on nonempty open subsets of the half plane. -/
instance planeVolume_openPos : (volume : Measure ℍ).IsOpenPosMeasure := by
  constructor
  intro U hU hn hzero
  rw [UpperHalfPlane.volume_def] at hzero
  let w (z : ℍ) : ℝ≥0∞ := ↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2)
  have hw : Measurable w := by unfold w; fun_prop
  have hp (z : ℍ) : w z ≠ 0 := by
    have h : (NNReal.mk z.im z.im_pos.le) ≠ 0 := fun e => z.im_ne_zero (congrArg NNReal.toReal e)
    exact ENNReal.coe_ne_zero.mpr (pow_ne_zero _ (div_ne_zero one_ne_zero h))
  have hc := (withDensity_absolutelyContinuous' hw.aemeasurable (Filter.Eventually.of_forall hp)) hzero
  rw [Measure.comap_apply _ UpperHalfPlane.measurableEmbedding_coe.injective
    (fun _ => UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr) _ hU.measurableSet] at hc
  exact (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hU).measure_ne_zero volume (hn.image _) hc

/-- The canonical position tile has finite hyperbolic area. -/
theorem planeTile_volume_ne_top (l : ℕ) : (volume : Measure ℍ) (planeTile l) ≠ ∞ :=
  ((measure_mono (show planeTile l ⊆ dirichlet (l+1) from fun _ h => h.1)).trans_lt
    (dirichlet_compact (l+1)).measure_lt_top).ne

/-- The countably many translates of the position tile cover the upper half plane, hence
its hyperbolic area is positive. -/
theorem planeTile_volume_ne_zero (l : ℕ) : (volume : Measure ℍ) (planeTile l) ≠ 0 := by
  intro hzero
  let A (u : gamma (l+1)) := (fun z : ℍ => gammaSL (l+1) u • z) ⁻¹' planeTile l
  have h : ⋃ u, A u = Set.univ := by
    apply eq_univ_iff_forall.mpr
    intro z
    obtain ⟨u,hu,_⟩ := existsUnique_mem_planeTile l z
    exact mem_iUnion.mpr ⟨u,hu⟩
  apply isOpen_univ.measure_ne_zero (volume : Measure ℍ) univ_nonempty
  rw [← h]
  apply measure_iUnion_null
  intro u
  exact ((measurePreserving_plane_action (gammaSL (l+1) u)).measure_preimage
    (planeTile_measurable l).nullMeasurableSet).trans hzero

/-- The position coordinate of a uniformly sampled frame in the chosen base tile. -/
noncomputable def positionLaw (l : ℕ) : Measure ℍ :=
  ((volume : Measure ℍ) (planeTile l))⁻¹ • volume.restrict (planeTile l)

instance positionLaw_probability (l : ℕ) : IsProbabilityMeasure (positionLaw l) := by
  constructor
  simp only [positionLaw, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (planeTile_volume_ne_zero l) (planeTile_volume_ne_top l)

/-- The reciprocal tile area dominates the normalized position density everywhere. -/
theorem positionLaw_le (l : ℕ) :
    positionLaw l ≤ ((volume : Measure ℍ) (planeTile l))⁻¹ • volume := by
  intro S
  change ((volume : Measure ℍ) (planeTile l))⁻¹ * volume.restrict (planeTile l) S ≤
    ((volume : Measure ℍ) (planeTile l))⁻¹ * volume S
  gcongr
  exact Measure.restrict_le_self

end Cover.Frame

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0107x1
section


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataKeys
section
/-! # Recovering populated data candidates from destination keys and lanes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory




/-- A destination word names a private description, or a site in a team's live copy. -/
abbrev Layout.DestinationKey (d : Layout) := Fin d.entries ⊕ (Fin d.teams × Fin d.sites)

/-- Number of genuine lanes in the destination word. -/
def Layout.keyWidth (d : Layout) : d.DestinationKey → ℕ
  | .inl _ => d.description
  | .inr _ => d.block

/-- The two physical placement directories interpreted at the typed destination word. -/
def Layout.keyPlacement (d : Layout) (pp lp : ℕ → ℕ × ℕ) : d.DestinationKey → ℕ × ℕ
  | .inl j => pp j.val
  | .inr (t,s) => lp (t.val*d.sites+s.val)

/-- A placement-independent word together with a lane strictly within that word. -/
abbrev Layout.DestinationSlot (d : Layout) := (key : d.DestinationKey) × Fin (d.keyWidth key)

/-- A bit in the raw public candidate enumeration. Empty slices contribute no bits. -/
abbrev Layout.CandidateBit (d : Layout) (pp lp : ℕ → ℕ × ℕ) :=
  (i : Fin d.candidates) × Fin (d.row pp lp i).width

/-- Bounds for recovering a source processor and field from its destination site and lane. -/
structure Layout.DestinationBounds (d : Layout) : Prop where
  /-- Nonempty processor tails for private data. -/
  tail : 0 < d.literal/2
  /-- Nonempty site blocks. -/
  block : 0 < d.block
  /-- At least one processor per team. -/
  processors : 0 < d.processors
  /-- An ordinary literal and at most one extra pin field per processor. -/
  fields : d.fields ≤ 2
  /-- A team's processor slots fit its sequence of site blocks. -/
  room : d.processors*d.stride ≤ d.sites*d.block

/-- Recover the raw candidate and within-row offset from the logical destination word
and its lane. No final cell number or slot base is consulted. -/
def Layout.recoverDestination (d : Layout) : d.DestinationSlot → ℕ × ℕ
  | ⟨.inl j, lane⟩ =>
    let start := j.val*d.description
    let pos := start+lane.val
    let k := pos/(d.literal/2)-start/(d.literal/2)
    (privateIndex j k,pos-(slice start d.description (d.literal/2) k).1)
  | ⟨.inr (t,site), lane⟩ =>
    let pos := site.val*d.block+lane.val
    let p := pos/d.stride
    let spacing := d.literal+(d.teams-1)*d.link
    let f := (pos%d.stride)/spacing
    let start := p*d.stride+f*spacing
    let k := site.val-start/d.block
    (d.liveIndex t p f k,pos-(slice start d.literal d.block k).1)

private theorem private_slot (d : Layout) (bounds : d.DestinationBounds) (j : Fin d.entries)
    (k : Fin 2) (e : ℕ) (he : e < (slice (j.val*d.description) d.description (d.literal/2) k).2) :
    ∃ x : d.DestinationSlot, d.recoverDestination x = (privateIndex j k,e) ∧ ∀ pp lp,
      (d.privateRow pp j k).cell = (d.keyPlacement pp lp x.1).1 ∧
      (d.privateRow pp j k).slot+e = (d.keyPlacement pp lp x.1).2+x.2.val := by
  let start := j.val*d.description
  let sl := slice start d.description (d.literal/2) k
  let pos := sl.1+e
  obtain ⟨lo,hi,blo,bhi⟩ := inside he
  have le : start ≤ sl.1 := le_max_left ..
  have lane : pos-start < d.description := by change pos < start+d.description at hi; omega
  let x : d.DestinationSlot := ⟨.inl j,⟨pos-start,lane⟩⟩
  have back : start+(pos-start) = pos := by change start ≤ pos at lo; omega
  have block : pos/(d.literal/2) = start/(d.literal/2)+k.val := quotient bounds.tail blo bhi
  refine ⟨x,?_,fun pp lp => ⟨rfl,?_⟩⟩
  · let raw := start+(pos-start)
    let step := raw/(d.literal/2)-start/(d.literal/2)
    have hs : step = k.val := by simp only [step,raw,back,block,Nat.add_sub_cancel_left]
    change (privateIndex j step,raw-(slice start d.description (d.literal/2) step).1) = _
    rw [hs,show raw = pos from back]
    change (_,pos-sl.1) = _
    simp only [pos,Nat.add_sub_cancel_left]
  · change (pp j).2+(sl.1-start)+e = (pp j).2+(pos-start)
    dsimp only [pos]; omega

private theorem live_slot (d : Layout) (bounds : d.DestinationBounds) (t : Fin d.teams)
    (p : Fin d.processors) (f : Fin d.fields) (k : Fin (d.literal/d.block+2)) (e : ℕ)
    (he : e < (slice (p.val*d.stride+f.val*(d.literal+(d.teams-1)*d.link)) d.literal d.block k).2) :
    ∃ x : d.DestinationSlot, d.recoverDestination x = (d.liveIndex t p f k,e) ∧ ∀ pp lp,
      (d.liveRow lp t p f k).cell = (d.keyPlacement pp lp x.1).1 ∧
      (d.liveRow lp t p f k).slot+e = (d.keyPlacement pp lp x.1).2+x.2.val := by
  let spacing := d.literal+(d.teams-1)*d.link
  let start := p.val*d.stride+f.val*spacing
  let sl := slice start d.literal d.block k
  let pos := sl.1+e
  let site := start/d.block+k.val
  have ⟨lo,hi,blo,bhi⟩ : start ≤ pos ∧ pos < start+d.literal ∧
      site*d.block ≤ pos ∧ pos < site*d.block+d.block := inside he
  have span : f.val*spacing+d.literal ≤ d.stride := by
    have hf := f.isLt
    have lim := bounds.fields
    have cases : f.val = 0 ∧ (d.fields = 1 ∨ d.fields = 2) ∨ f.val = 1 ∧ d.fields = 2 := by omega
    rcases cases with ⟨h,h'|h'⟩ | ⟨h,h'⟩ <;> simp only [h,h',Layout.stride,spacing,zero_mul,zero_add,
      one_mul,Nat.two_mul] <;> omega
  change p.val*d.stride+f.val*spacing ≤ pos at lo
  change pos < p.val*d.stride+f.val*spacing+d.literal at hi
  change site*d.block ≤ pos at blo
  change pos < site*d.block+d.block at bhi
  have pHi : pos < p.val*d.stride+d.stride := by omega
  have pLo : p.val*d.stride ≤ pos := (Nat.le_add_right ..).trans lo
  have pIdx : pos/d.stride = p.val := quotient (by omega) pLo pHi
  have offset : pos % d.stride = pos-p.val*d.stride := by
    have h := Nat.div_add_mod' pos d.stride
    rw [pIdx] at h
    omega
  have fIdx : pos % d.stride / spacing = f.val := by
    rw [offset]
    apply quotient (by dsimp only [spacing]; have := bounds.tail; omega)
    · omega
    · have : d.literal ≤ spacing := Nat.le_add_right ..
      omega
  have extent : pos < d.sites*d.block :=
    (pHi.trans_le (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right d.stride p.isLt)).trans_le bounds.room
  have siteFit : site < d.sites := (Nat.mul_lt_mul_right bounds.block).mp (blo.trans_lt extent)
  have lane : pos-site*d.block < d.block := by omega
  let x : d.DestinationSlot := ⟨.inr (t,⟨site,siteFit⟩),⟨pos-site*d.block,lane⟩⟩
  have back : site*d.block+(pos-site*d.block) = pos := by omega
  refine ⟨x,?_,fun pp lp => ⟨rfl,?_⟩⟩
  · let raw := site*d.block+(pos-site*d.block)
    let proc := raw/d.stride
    let field := (raw%d.stride)/spacing
    let start' := proc*d.stride+field*spacing
    let step := site-start'/d.block
    have hp : proc = p.val := by simp only [proc,raw,back,pIdx]
    have hf : field = f.val := by simp only [field,raw,back,fIdx]
    have hstart : start' = start := by simp only [start',hp,hf,start]
    have hs : step = k.val := by simp only [step,hstart,site,Nat.add_sub_cancel_left]
    change (d.liveIndex t proc field step,raw-(slice start' d.literal d.block step).1) = _
    rw [hp,hf,hstart,hs,show raw = pos from back]
    change (_,pos-sl.1) = _
    simp only [pos,Nat.add_sub_cancel_left]
  · change (lp (t.val*d.sites+site)).2+(sl.1-site*d.block)+e = (lp (t.val*d.sites+site)).2+(pos-site*d.block)
    have lb : site*d.block ≤ sl.1 := le_max_right ..
    dsimp only [pos]; omega

theorem width_eq (d : Layout) (pp lp : ℕ → ℕ × ℕ) (i : ℕ) :
    (d.row pp lp i).width = (d.row (fun _ => (0,0)) (fun _ => (0,0)) i).width := by
  unfold Layout.row
  split <;> rfl

theorem slot_exists (d : Layout) (bounds : d.DestinationBounds) (i : Fin d.candidates) (e : ℕ)
    (he : e < (d.row (fun _ => (0,0)) (fun _ => (0,0)) i).width) :
    ∃ x : d.DestinationSlot, d.recoverDestination x = (i.val,e) ∧ ∀ pp lp,
      (d.row pp lp i).cell = (d.keyPlacement pp lp x.1).1 ∧
      (d.row pp lp i).slot+e = (d.keyPlacement pp lp x.1).2+x.2.val := by
  by_cases privateRow : i.val < 2*d.entries
  · let j : Fin d.entries := ⟨i.val/2, (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega)⟩
    let k : Fin 2 := ⟨i.val%2, Nat.mod_lt _ (by decide)⟩
    have eq : privateIndex j k = i.val := Nat.div_add_mod i.val 2
    rw [← eq,(d.row_privateIndex _ _ j k).2] at he
    obtain ⟨x,hx,hh⟩ := private_slot d bounds j k e he
    refine ⟨x,hx.trans (congrArg (·,e) eq),fun pp lp => ?_⟩
    rw [← eq,(d.row_privateIndex pp lp j k).2]
    exact hh pp lp
  · let n := i.val-2*d.entries
    let pieces := d.literal/d.block+2
    let u := n/pieces
    let a := u/d.fields
    have hn : n < d.teams*d.processors*d.fields*pieces := by
      have hi := i.isLt
      change i.val < 2*d.entries + d.teams*d.processors*d.fields*pieces at hi
      dsimp only [n]; omega
    have hp : 0 < pieces := Nat.zero_lt_succ _
    have hf : 0 < d.fields := by
      by_contra! hz
      rw [show d.fields = 0 from by omega, Nat.mul_zero, Nat.zero_mul] at hn
      omega
    have hu : u < d.teams*d.processors*d.fields := (Nat.div_lt_iff_lt_mul hp).mpr hn
    have ha : a < d.teams*d.processors := (Nat.div_lt_iff_lt_mul hf).mpr hu
    let t : Fin d.teams := ⟨a/d.processors,(Nat.div_lt_iff_lt_mul bounds.processors).mpr ha⟩
    let p : Fin d.processors := ⟨a%d.processors,Nat.mod_lt _ bounds.processors⟩
    let f : Fin d.fields := ⟨u%d.fields,Nat.mod_lt _ hf⟩
    let k : Fin pieces := ⟨n%pieces,Nat.mod_lt _ hp⟩
    have eq : d.liveIndex t p f k = i.val := liveReencode d i (by omega)
    rw [← eq,(d.row_liveIndex _ _ t p f k).2] at he
    obtain ⟨x,hx,hh⟩ := live_slot d bounds t p f k e he
    refine ⟨x,hx.trans (congrArg (·,e) eq),fun pp lp => ?_⟩
    rw [← eq,(d.row_liveIndex pp lp t p f k).2]
    exact hh pp lp

/-- Classify a genuine candidate bit by its logical word and lane. The defining choice
uses the raw candidate index and bit, and the witness works for every placement. -/
noncomputable def Layout.destinationKey (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (b : d.CandidateBit pp lp) : d.DestinationSlot :=
  Classical.choose (slot_exists d bounds b.1 b.2.val ((width_eq d pp lp b.1) ▸ b.2.isLt))

/-- The key and lane recover the original candidate number and the bit within it. -/
theorem Layout.recover_destinationKey (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (b : d.CandidateBit pp lp) :
    d.recoverDestination (d.destinationKey pp lp bounds b) = (b.1.val,b.2.val) :=
  (Classical.choose_spec (slot_exists d bounds b.1 b.2.val ((width_eq d pp lp b.1) ▸ b.2.isLt))).1

/-- Distinct populated candidate bits occupy distinct logical word/lane pairs. -/
theorem Layout.destinationKey_injective (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds) :
    Function.Injective (d.destinationKey pp lp bounds) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ eq
  have back := (d.recover_destinationKey pp lp bounds ⟨i,e⟩).symm.trans
    ((congrArg d.recoverDestination eq).trans (d.recover_destinationKey pp lp bounds ⟨j,f⟩))
  have ij : i = j := Fin.ext (congrArg Prod.fst back)
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext (congrArg Prod.snd back))

/-- The row actually names the cell in the placement directory, and its receiving slot
plus the bit offset is the placed word base plus the logical lane. -/
theorem Layout.destinationKey_placement (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (b : d.CandidateBit pp lp) :
    let x := d.destinationKey pp lp bounds b
    (d.row pp lp b.1).cell = (d.keyPlacement pp lp x.1).1 ∧
      (d.row pp lp b.1).slot+b.2.val = (d.keyPlacement pp lp x.1).2+x.2.val :=
  (Classical.choose_spec (slot_exists d bounds b.1 b.2.val ((width_eq d pp lp b.1) ▸ b.2.isLt))).2 pp lp

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataAddresses
section
/-! # Absolute cell-bank addresses of the true compacted demands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open Function

/-- An actual bit of the compacted output of the public placement scan. -/
abbrev Layout.PopulatedBit (d : Layout) (pp lp : ℕ → ℕ × ℕ) :=
  (i : Fin (d.directory pp lp).length) × Fin ((d.directory pp lp)[i.val]).width

/-- Forget only the compression of empty rows. The bit number within the row
is retained unchanged. -/
def Layout.rawBit (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (b : d.PopulatedBit pp lp) : d.CandidateBit pp lp :=
  ⟨d.populatedIndex pp lp b.1, ⟨b.2.val, by simpa only [← d.populatedRow pp lp] using b.2.isLt⟩⟩

theorem rawBit_injective (d : Layout) (pp lp : ℕ → ℕ × ℕ) :
    Injective (d.rawBit pp lp) := by
  rintro ⟨i,k⟩ ⟨i',k'⟩ e
  obtain rfl : i = i' := (d.populatedIndex pp lp).injective (congrArg Sigma.fst e)
  exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun x : d.CandidateBit pp lp => x.2.val) e))

/-- Absolute destination of one packed demand lane in fixed-stride cell banks. -/
def Layout.deliveredAt (d : Layout) (pp lp : ℕ → ℕ × ℕ) (origin stride : ℕ)
    (b : d.PopulatedBit pp lp) : ℕ :=
  let r := (d.directory pp lp)[b.1.val]
  origin+r.cell*stride+r.slot+b.2.val

/-- The frame's private and live placement entries refer to distinct logical words
of the full supplied-input bank. Its prefix offsets may include other supplied words
that do not occur in this delivery directory. -/
structure BankPlacement (d : Layout) (pp lp : ℕ → ℕ × ℕ) (A : Type*) [Fintype A]
    {cells : ℕ} (cell : A → Fin cells) (id : A ↪ ℕ) (width : A → ℕ) where
  /-- Public supplied-word index corresponding to each private description or live-site word. -/
  key : d.DestinationKey ↪ A
  /-- The true number of private or live slots at each supplied word. -/
  width_eq : ∀ k, width (key k) = d.keyWidth k
  /-- The addressed physical placement table gives its actual owner and prefix displacement. -/
  entry : ∀ k, d.keyPlacement pp lp k =
    ((cell (key k)).val, DataSlabs.base cell id width (key k))

namespace BankPlacement

variable {d : Layout} {pp lp : ℕ → ℕ × ℕ} {A : Type*} [Fintype A] {cells : ℕ}
    {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width)

/-- Send the logical word and lane to its actual typed bank index. -/
def slot (x : d.DestinationSlot) : (a : A) × Fin (width a) :=
  ⟨place.key x.1, x.2.cast (place.width_eq x.1).symm⟩

private theorem slot_injective : Injective place.slot := by
  rintro ⟨a,k⟩ ⟨b,j⟩ e
  obtain rfl : a = b := place.key.injective (congrArg Sigma.fst e)
  exact congrArg (Sigma.mk a) (Fin.ext (congrArg (fun x : (a : A) × Fin (width a) => x.2.val) e))

/-- The lowered absolute destination equals the injective typed slab address of the
private or live bit recovered from the true source candidate. -/
theorem deliveredAt_eq (bound : d.DestinationBounds) (origin stride : ℕ) (b : d.PopulatedBit pp lp) :
    d.deliveredAt pp lp origin stride b = DataSlabs.address cell id width origin stride
      (place.slot (d.destinationKey pp lp bound (d.rawBit pp lp b))) := by
  let x := d.rawBit pp lp b
  let y := d.destinationKey pp lp bound x
  have row := d.populatedRow pp lp b.1
  obtain ⟨hc,hl⟩ := d.destinationKey_placement pp lp bound x
  change (d.row pp lp x.1).cell = (d.keyPlacement pp lp y.1).1 at hc
  change (d.row pp lp x.1).slot+b.2.val = (d.keyPlacement pp lp y.1).2+y.2.val at hl
  rw [place.entry] at hc hl
  change origin+((d.directory pp lp)[b.1.val]).cell*stride+((d.directory pp lp)[b.1.val]).slot+b.2.val =
    origin+(cell (place.key y.1)).val*stride+DataSlabs.base cell id width (place.key y.1)+y.2.val
  rw [congrArg Row.cell row, congrArg Row.slot row]
  change origin+(d.row pp lp x.1).cell*stride+(d.row pp lp x.1).slot+b.2.val = _
  rw [hc, Nat.add_assoc, hl, ← Nat.add_assoc]

include place

/-- Distinct populated data slots never overwrite each other, including demands split
at a processor or site boundary. -/
theorem deliveredAt_injective (bound : d.DestinationBounds) (origin stride : ℕ)
    (room : ∀ c, DataSlabs.size cell width c ≤ stride) : Injective (d.deliveredAt pp lp origin stride) := by
  intro x y eq
  rw [place.deliveredAt_eq bound, place.deliveredAt_eq bound] at eq
  exact rawBit_injective d pp lp ((d.destinationKey_injective pp lp bound)
    (place.slot_injective (DataSlabs.address_injective cell id width origin stride room eq)))

/-- Every actual delivery lane lies below the end of the complete allocated data bank. -/
theorem deliveredAt_lt (bound : d.DestinationBounds) (origin stride : ℕ)
    (room : ∀ c, DataSlabs.size cell width c ≤ stride) (x : d.PopulatedBit pp lp) :
    d.deliveredAt pp lp origin stride x < origin+cells*stride := by
  rw [place.deliveredAt_eq bound]
  generalize place.slot (d.destinationKey pp lp bound (d.rawBit pp lp x)) = y
  obtain ⟨a,i⟩ := y
  have h := (Nat.add_lt_add_left i.isLt (DataSlabs.base cell id width a)).trans_le
    ((DataSlabs.base_end_le cell id width a).trans (room _))
  have ht := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt (cell a).isLt)
  rw [Nat.succ_mul] at ht
  change origin + (cell a).val * stride + DataSlabs.base cell id width a + i.val < _
  omega

end BankPlacement
end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataPlacement
section
/-! # Concrete two-word private and live placement tables for cell data slots -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open Function

/-- At a private-site index the table stores its owner and the start of that description's
input word. All out-of-range lookups take the same unused value. -/
def Layout.privatePlacements (d : Layout) (place : d.DestinationKey → ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  if h : i < d.entries then place (.inl ⟨i,h⟩) else (0,0)

/-- At flat team/site index the table stores the owner and the start of the block
receiving this site's genuine live argument fields. -/
def Layout.livePlacements (d : Layout) (place : d.DestinationKey → ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  if h : i < d.teams*d.sites then place (.inr (finProdFinEquiv.symm ⟨i,h⟩)) else (0,0)

/-- The two physical lookup domains partition the typed word keys, even when a team
has zero sites or when there are no private descriptions. -/
theorem Layout.keyPlacement_tabulate (d : Layout) (place : d.DestinationKey → ℕ × ℕ)
    (k : d.DestinationKey) :
    d.keyPlacement (d.privatePlacements place) (d.livePlacements place) k = place k := by
  cases k with
  | inl j => simp [Layout.keyPlacement,Layout.privatePlacements]
  | inr ts =>
    obtain ⟨t,s⟩ := ts
    have index : (finProdFinEquiv (t,s)).val = t.val*d.sites+s.val := by
      simp only [finProdFinEquiv_apply_val, Nat.mul_comm d.sites t.val, Nat.add_comm]
    have fit : t.val*d.sites+s.val < d.teams*d.sites := index ▸ (finProdFinEquiv (t,s)).isLt
    change d.livePlacements place (t.val*d.sites+s.val) = place (.inr (t,s))
    simp only [Layout.livePlacements,dite_eq_left fit]
    rw [show (⟨t.val*d.sites+s.val,fit⟩ : Fin (d.teams*d.sites)) = finProdFinEquiv (t,s) from Fin.ext index.symm,
      Equiv.symm_apply_apply]

/-- Place both kinds of input in one compact bank per cell. The injection into the
full word directory may reserve distinct sections for private metadata and actual
algebraic input ports. There is no requirement that metadata be a tensor argument. -/
noncomputable def BankPlacement.tabulate (d : Layout) {A : Type*} [Fintype A] {cells : ℕ}
    (cell : A → Fin cells) (id : A ↪ ℕ) (width : A → ℕ) (key : d.DestinationKey ↪ A)
    (wordWidths : ∀ k, width (key k) = d.keyWidth k) :
    let place := fun k => ((cell (key k)).val, DataSlabs.base cell id width (key k))
    BankPlacement d (d.privatePlacements place) (d.livePlacements place) A cell id width :=
  ⟨key,wordWidths,fun k => d.keyPlacement_tabulate _ k⟩

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryCircuitCost
section
/-! # Gate and count-field budgets of the full public history tree

Proposition 7.2 traverses the selected history bottom up. Each of its `T` epochs
contains `b` shortening subrounds of fan-in `k`, so one output visits
`(k^b)^T` bottom bundles. The following counts allow different costs at the
bottom bundles and at the internal nodes. They apply to gate counts and to
public count fields, which are reserved once per internal node.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Filter TeamScales

/-- Cost of a full ordered history tree with the specified costs at leaves and internal nodes. -/
def historyTreeCost (k leaf node : ℕ) : ℕ → ℕ
  | 0 => leaf
  | d + 1 => k * historyTreeCost k leaf node d + node

/-- An upper bound on the local compilation recurrence bounds the whole tree,
including depth zero and a unary tree. -/
theorem le_historyTreeCost {k leaf node : ℕ} (cost : ℕ → ℕ) (d : ℕ)
    (base : cost 0 ≤ leaf) (step : ∀ j < d, cost (j+1) ≤ k * cost j + node) :
    cost d ≤ historyTreeCost k leaf node d := by
  induction d with
  | zero => exact base
  | succ d ih =>
    exact (step d (Nat.lt_succ_self d)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left k (ih (fun j hj => step j (by omega)))) node)

/-- There are `k^d` leaves and at most `d*k^d` internal nodes, including the root. -/
theorem historyTreeCost_le {k : ℕ} (hk : 0 < k) (leaf node d : ℕ) :
    historyTreeCost k leaf node d ≤ k^d * (leaf + d*node) := by
  induction d with
  | zero => simp [historyTreeCost]
  | succ d ih =>
    calc
      _ ≤ k * (k^d * (leaf + d*node)) + node :=
        Nat.add_le_add_right (Nat.mul_le_mul_left k ih) node
      _ ≤ k * (k^d * (leaf + d*node)) + k^(d+1)*node :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_left node (pow_pos hk _)) _
      _ = _ := by rw [pow_succ]; ring

/-- Traversal of all subrounds uses exactly the epoch pack multiplicity in the leaf factor. -/
theorem historyTreeCost_epochs {k : ℕ} (hk : 0 < k) (b t leaf node : ℕ) :
    historyTreeCost k leaf node (b*t) ≤ (k^b)^t * (leaf + (b*t)*node) := by
  rw [← pow_mul]
  exact historyTreeCost_le hk leaf node (b*t)

/-- The count bits of one public profile are indexed by seed, term, and word position.
There are no count fields at the leaves. -/
theorem historyProfileBits_le {k : ℕ} (hk : 0 < k) (b t seeds terms word : ℕ) :
    historyTreeCost k 0 (Fintype.card (Fin seeds × Fin terms × Fin word)) (b*t) ≤
      (k^b)^t * (b*t) * (seeds*terms*word) := by
  simpa [mul_assoc] using historyTreeCost_epochs hk b t 0 (seeds*terms*word)

/-- The strict Section 7.3 budget for a complete public traversal. The assumptions
on `leaf` and `node` are the sparse per-pack costs: tile count times maximum
descriptor count times a fixed power of the address width. The threshold is
independent of `r` and of the costs within those caps. -/
theorem eventually_historyTreeCost_below {α τ growth : ℝ} {k : ℕ} (b D : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) (γ : ℝ)
    (hγ : 2*α + 9/10 + 1/100 + τ/2000 < γ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      let T := epochs τ n
      let cap := A * (r * (n : ℝ)^(9/10 : ℝ)) * (growth^T * width n α) * (logWidth r n : ℝ)^D
      ∀ leaf node : ℕ, (leaf : ℝ) ≤ cap → (node : ℝ) ≤ cap →
        (historyTreeCost k leaf node (b*T) : ℝ) < r * (n : ℝ)^γ := by
  have hK : 1 ≤ k^b := pow_pos hk b
  obtain ⟨ω,hω,work⟩ := eventually_sparse_resources_below hα hτ hτ' hK hteams hg hgrowth D γ hγ
  refine ⟨ω,hω,fun A hA => ?_⟩
  have hT : ∀ᶠ n : ℕ in atTop, 1 ≤ epochs τ n :=
    (VPVNP.Compression.tendsto_blockCount hτ).eventually_ge_atTop 1
  filter_upwards [hT, eventually_ge_atTop 1, work 1 (by norm_num),
    work (((b:ℝ)+1)*A) (by positivity)] with n hTn hn hrow hcost
  intro r hr hmax T cap leaf node hleaf hnode
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ht' : 1 ≤ (T : ℝ) := by exact_mod_cast hTn
  have hα' : 0 ≤ α := by linarith
  have hwidth : 1 ≤ width n α := Nat.le_floor (by simpa using Real.one_le_rpow hn' hα')
  have hteam : (k^b)^T ≤ teams α τ (k^b) n := Nat.le_mul_of_pos_left _ hwidth
  have htile : growth^T * (width n α : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) :=
    (by simpa only [one_mul] using (hrow r hr hmax).2.1 :
      growth^T * (width n α : ℝ) ≤ width n (1/100)).trans
        (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
  have ht := (hcost r hr hmax).2.2
  have hsum : (leaf : ℝ) + b*T*node ≤ (((b : ℝ)+1)*T)*cap := by
    calc
      _ ≤ cap + (b:ℝ)*T*cap := add_le_add hleaf (mul_le_mul_of_nonneg_left hnode (by positivity))
      _ ≤ T*cap + (b:ℝ)*T*cap := add_le_add_left
        (le_mul_of_one_le_left (hleaf.trans' (Nat.cast_nonneg leaf)) ht') _
      _ = _ := by ring
  have htree := historyTreeCost_epochs hk b T leaf node
  have htree' : (historyTreeCost k leaf node (b*T) : ℝ) ≤ ((k^b)^T : ℕ) *
      ((leaf : ℝ) + (b:ℝ)*T*node) := by exact_mod_cast htree
  calc
    _ ≤ _ := htree'
    _ ≤ (teams α τ (k^b) n : ℝ) * ((((b:ℝ)+1)*T)*cap) :=
      mul_le_mul (by exact_mod_cast hteam) hsum (by positivity) (by positivity)
    _ ≤ (teams α τ (k^b) n : ℝ) * ((((b:ℝ)+1)*T) *
          (A * (r * (n : ℝ)^(9/10 : ℝ)) * (n : ℝ)^(1/100 : ℝ) * (logWidth r n : ℝ)^D)) := by
      dsimp only [cap]
      gcongr
    _ = _ := by ring
    _ < _ := ht

/-- The manuscript's strict exponent for reconstructing all public histories. -/
theorem eventually_historyTreeCost {α τ growth : ℝ} {k : ℕ} (b D : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      let T := epochs τ n
      let cap := A * (r * (n : ℝ)^(9/10 : ℝ)) * (growth^T * width n α) * (logWidth r n : ℝ)^D
      ∀ leaf node : ℕ, (leaf : ℝ) ≤ cap → (node : ℝ) ≤ cap →
        (historyTreeCost k leaf node (b*T) : ℝ) < r * (n : ℝ)^(93/100 : ℝ) :=
  eventually_historyTreeCost_below b D hα hτ hτ' hk hteams hg hgrowth (93/100) (by linarith)

end Packing

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0103x2
section


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochDirichlet
section
/-!
# Linear boundary-strip bound on the arithmetic host

The Dirichlet polygon for the arithmetic congruence subgroup has a compact
frontier on finitely many hyperbolic bisectors. The unit-speed side covers
below yield a single constant for all small rounding radii, computed with
the invariant area measure of the actual upper half-plane.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open UpperHalfPlane Real Set Metric MeasureTheory

/-- The radius-`r` strip around the frontier of a set of lifted positions. -/
def tileStrip (tile : Set UpperHalfPlane) (r : ℝ) : Set UpperHalfPlane :=
  {z | ∃ w ∈ frontier tile, dist z w ≤ r}

/-- The radius-`r` boundary strip of the level-`l` closed Dirichlet tile. -/
def dirichletStrip (l : ℕ) := tileStrip (Cover.dirichlet l)

private theorem arithmetic_strip_area (l : ℕ) (tile : Set UpperHalfPlane)
    (ht : tile ⊆ Cover.dirichlet (l+1))
    (hboundary : ∃ s : Finset (Cover.gamma (l+1)), (∀ u ∈ s, u ≠ 1) ∧
      ∀ z ∈ frontier tile, ∃ u ∈ s, dist z I = dist z (Cover.gammaSL (l+1) u • I)) :
    ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 2*r ≤ 1 → volume (tileStrip tile r) ≤ ENNReal.ofReal (C*r) := by
  classical
  obtain ⟨s,hn,hcover⟩ := hboundary
  let K := Cover.dirichlet (l+1)
  have hK : IsCompact K := Cover.dirichlet_compact _
  have hline (u : s) :
      ∃ L ≥ (0 : ℝ), ∃ γ : ℝ → UpperHalfPlane, Isometry γ ∧
      ∀ z ∈ K, dist z I = dist z (Cover.gammaSL (l+1) u.val • I) →
        ∃ t ∈ Icc (0 : ℝ) L, γ t = z := by
    have hsite : Cover.gammaSL (l+1) u.val • I ≠ I := fun he =>
      hn u.val u.property (Cover.eq_one_of_fix _ _ he)
    rcases Cover.bisector_line_or_circle hsite with ⟨a,ha⟩ | ⟨a,R,hR,ha⟩
    · obtain ⟨L,hL,γ,hi,h⟩ := vertical_bounded_arc hK a
      exact ⟨L,hL,γ,hi,fun z hz he => h z hz (ha z he)⟩
    · obtain ⟨L,hL,γ,hi,h⟩ := semicircle_bounded_arc hK a R hR
      exact ⟨L,hL,γ,hi,fun z hz he => h z hz (ha z he)⟩
  choose L hL γ hγ hline using hline
  refine ⟨∑ u, 4 * (exp 1 * cosh 1)^2 * Real.pi * (L u+1), ?_, ?_⟩
  · apply Finset.sum_nonneg
    intro u _
    have := hL u
    positivity
  · intro r hr hr1
    apply le_trans (measure_mono ?_) (polygonStrip_area_le γ L (fun u => (hγ u).lipschitzWith) hL hr hr1)
    rintro z ⟨w, hw, hzw⟩
    have hwK : w ∈ K := closure_minimal ht hK.isClosed hw.1
    obtain ⟨u,hu,hwu⟩ := hcover w hw
    obtain ⟨t,ht,he⟩ := hline ⟨u,hu⟩ w hwK hwu
    exact mem_iUnion.mpr ⟨⟨u,hu⟩, t,ht,by simpa only [he] using hzw⟩

/-- Uniform linear area bound for the closed tile. -/
theorem dirichletStrip_area_le (l : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 2*r ≤ 1 →
    volume (dirichletStrip (l+1) r) ≤ ENNReal.ofReal (C*r) :=
  arithmetic_strip_area l _ Subset.rfl (Cover.dirichlet_frontier_bisectors l)

/-- Uniform linear area bound on the frontier of the actual tie-resolved Borel tile. -/
theorem planeTileStrip_area_le (l : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 2*r ≤ 1 →
    volume (tileStrip (Cover.planeTile l) r) ≤ ENNReal.ofReal (C*r) :=
  arithmetic_strip_area l _ (fun _ hz => hz.1) (Cover.planeTile_frontier_bisectors l)

/-- Any endpoint starting in a tile and leaving its interior is within the
length of the segment of the tile frontier. This works for arbitrary seam conventions. -/
theorem mem_tileStrip_of_leaving {K : Set UpperHalfPlane} {z w : UpperHalfPlane} {r : ℝ}
    (hz : z ∈ K) (hw : w ∉ interior K) (hd : dist z w ≤ r) : z ∈ tileStrip K r := by
  let S := closedBall z r
  have hcon : IsPreconnected S := by
    rw [← UpperHalfPlane.isEmbedding_coe.isInducing.isPreconnected_image,
      UpperHalfPlane.image_coe_closedBall]
    exact isPreconnected_closedBall
  have hzS : z ∈ S := mem_closedBall_self (dist_nonneg.trans hd)
  have hwS : w ∈ S := by simpa only [S, mem_closedBall, dist_comm w z] using hd
  by_contra h
  have hsub : S ⊆ interior K ∪ interior Kᶜ := by
    rw [← compl_frontier_eq_union_interior]
    intro x hx hxf
    exact h ⟨x,hxf,by simpa only [S, mem_closedBall, dist_comm x z] using hx⟩
  have hdis : Disjoint (interior K) (interior Kᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  rcases hcon.subset_or_subset isOpen_interior isOpen_interior hdis hsub with h | h
  · exact hw (h hwS)
  · exact (interior_subset (h hzS)) hz

/-- The area of starting points on the base polygon for a move of length
at most `r` leaving the tile is bounded by a constant times `r`. -/
theorem dirichlet_rounding_area (l : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 2*r ≤ 1 →
    ∀ (endpoint : UpperHalfPlane → UpperHalfPlane),
      (∀ z ∈ Cover.dirichlet (l+1), dist z (endpoint z) ≤ r) →
      volume {z | z ∈ Cover.dirichlet (l+1) ∧ endpoint z ∉ interior (Cover.dirichlet (l+1))} ≤
        ENNReal.ofReal (C*r) := by
  obtain ⟨C,hC,h⟩ := dirichletStrip_area_le l
  refine ⟨C,hC,fun r hr hr1 e he => (measure_mono ?_).trans (h r hr hr1)⟩
  intro z hz
  exact mem_tileStrip_of_leaving hz.1 hz.2 (he z hz.1)

open Filter
open scoped Topology

private theorem null_frontier_of_strip {K : Set UpperHalfPlane} {C : ℝ}
    (h : ∀ r > (0 : ℝ), 2*r ≤ 1 → volume (tileStrip K r) ≤ ENNReal.ofReal (C*r)) :
    volume (frontier K) = 0 := by
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (C*r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds
      (continuousAt_const.mul continuousAt_id : ContinuousAt (fun r : ℝ => C*r) 0))
  apply le_antisymm _ bot_le
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num)] with r hr
  apply le_trans (measure_mono ?_) (h r hr.1 (by linarith only [hr.2]))
  exact fun z hz => ⟨z,hz,by simpa using hr.1.le⟩

/-- The seams of the closed Dirichlet tile are null for hyperbolic area. -/
theorem dirichlet_frontier_null (l : ℕ) : volume (frontier (Cover.dirichlet (l+1))) = 0 := by
  obtain ⟨_,_,h⟩ := dirichletStrip_area_le l
  exact null_frontier_of_strip h

/-- The seams of the actual tie-resolved tile are null for hyperbolic area. -/
theorem planeTile_frontier_null (l : ℕ) : volume (frontier (Cover.planeTile l)) = 0 := by
  obtain ⟨_,_,h⟩ := planeTileStrip_area_le l
  exact null_frontier_of_strip h

private theorem rounding_test_of_strip {K : Set UpperHalfPlane} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ r > (0 : ℝ), 2*r ≤ 1 → volume (tileStrip K r) ≤ ENNReal.ofReal (C*r)) :
    ∃ A ≥ (0 : ℝ), ∀ r > (0 : ℝ), 4*r ≤ 1 →
    ∃ S : Set UpperHalfPlane, IsOpen S ∧ volume (frontier S) = 0 ∧ volume S ≤ ENNReal.ofReal (A*r) ∧
      ∀ z ∈ K, ∀ w, w ∉ interior K → dist z w ≤ r → z ∈ S := by
  refine ⟨2*C, by positivity, ?_⟩
  intro r hr hr1
  obtain ⟨ρ,hρ,hn⟩ := exists_null_frontier_thickening volume (frontier K)
    (show r < 2*r by linarith)
  refine ⟨thickening ρ (frontier K), isOpen_thickening, hn, ?_, ?_⟩
  · have hsub : thickening ρ (frontier K) ⊆ tileStrip K (2*r) := by
      intro z hz
      obtain ⟨w,hw,he⟩ := mem_thickening_iff.mp hz
      exact ⟨w,hw,(he.trans hρ.2).le⟩
    convert (measure_mono hsub).trans (h (2*r) (by positivity) (by linarith)) using 1
    congr 1
    ring
  · intro z hz w hw hd
    obtain ⟨a,ha,hza⟩ := mem_tileStrip_of_leaving hz hw hd
    exact mem_thickening_iff.mpr ⟨a,ha,hza.trans_lt hρ.1⟩

/-- Open null-frontier test bounding every failure of rounding on the actual
Borel tile, with linear area and a constant independent of the segment lengths. -/
theorem exists_planeTile_rounding_test (l : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 4*r ≤ 1 →
    ∃ S : Set UpperHalfPlane, IsOpen S ∧ volume (frontier S) = 0 ∧ volume S ≤ ENNReal.ofReal (C*r) ∧
      ∀ z ∈ Cover.planeTile l, ∀ w, w ∉ interior (Cover.planeTile l) → dist z w ≤ r → z ∈ S := by
  obtain ⟨C,hC,h⟩ := planeTileStrip_area_le l
  exact rounding_test_of_strip hC h

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverFrameDisintegration
section
/-!
# Product Haar law in position and angular coordinates

In the upper-half-plane trivialization, a left translation of the frame group acts by a
hyperbolic isometry on positions and by a position-dependent rotation on each circle.
Thus hyperbolic area times angular Haar pushes forward to a Haar measure on frames.
Restricting to the exact position tile and normalizing gives the independent laws used
for the ideal epoch counts in Section 6.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory UpperHalfPlane Hecke Set
open scoped ENNReal Pointwise

local instance angular_isHaar : Epoch.angularHaar.IsHaarMeasure := by
  unfold Epoch.angularHaar
  infer_instance

/-- Haar measure in upper-half-plane position and rotation coordinates, with normalized
circle fiber. -/
noncomputable def frameVolume : Measure SL :=
  ((volume : Measure ℍ).prod Epoch.angularHaar).map frameCoordinates.symm

/-- Left matrix multiplication preserves the product expression for frame Haar. -/
instance frameVolume_leftInvariant : frameVolume.IsMulLeftInvariant := by
  constructor
  intro g
  let T (p : ℍ × Circle) := (g • p.1, spinCoordinate (g * p.1.toSL2R) * p.2)
  have hp : MeasurePreserving T ((volume : Measure ℍ).prod Epoch.angularHaar)
      ((volume : Measure ℍ).prod Epoch.angularHaar) := by
    apply (measurePreserving_plane_action g).skew_product (g := fun (z : ℍ) (w : Circle) =>
      spinCoordinate (g * z.toSL2R) * w)
    · apply Continuous.measurable
      exact (continuous_spinCoordinate.comp (continuous_const.mul
        (continuous_toSL2R.comp continuous_fst))).mul continuous_snd
    · exact Filter.Eventually.of_forall fun x =>
        (measurePreserving_mul_left Epoch.angularHaar (spinCoordinate (g*x.toSL2R))).map_eq
  have hcomm : (g * ·) ∘ frameCoordinates.symm = frameCoordinates.symm ∘ T := by
    funext p
    apply frameCoordinates.injective
    exact (translate_frameCoordinates g p).trans (frameCoordinates.apply_symm_apply _).symm
  rw [frameVolume, Measure.map_map (measurable_const_mul _) frameCoordinates.symm.continuous.measurable,
    hcomm, ← Measure.map_map frameCoordinates.symm.continuous.measurable hp.measurable, hp.map_eq]

/-- The explicit product-coordinate measure is Haar on the real frame group. -/
instance frameVolume_isHaar : frameVolume.IsHaarMeasure where
  lt_top_of_isCompact K hK := by
    rw [frameVolume, Measure.map_apply frameCoordinates.symm.continuous.measurable hK.isClosed.measurableSet]
    exact (frameCoordinates.symm.isClosedEmbedding.isCompact_preimage hK).measure_lt_top
  toIsOpenPosMeasure := frameCoordinates.symm.continuous.isOpenPosMeasure_map frameCoordinates.symm.surjective

/-- The full frame tile with every angle at each of the selected positions. -/
noncomputable def positionFrameTile (l : ℕ) : Set SL := (fun g : SL => g • I) ⁻¹' planeTile l

/-- Restriction and normalization of frame Haar on this tile gives precisely the product
of normalized hyperbolic area with the uniform angular coordinate. -/
theorem frameVolume_disintegration (l : ℕ) :
    (((volume : Measure ℍ) (planeTile l))⁻¹ • frameVolume).restrict (positionFrameTile l) =
      ((positionLaw l).prod Epoch.angularHaar).map frameCoordinates.symm := by
  have htile : frameCoordinates.symm ⁻¹' positionFrameTile l = planeTile l ×ˢ univ := by
    ext p
    change (p.1.toSL2R * spin p.2) • I ∈ planeTile l ↔ p.1 ∈ planeTile l ∧ p.2 ∈ (univ : Set Circle)
    simp [mul_smul, spin_fixes_I]
  have hm : MeasurableSet (positionFrameTile l) := (exact_position_frame_tile l).1
  rw [Measure.restrict_smul, frameVolume, Measure.restrict_map frameCoordinates.symm.continuous.measurable
    hm, htile, ← Measure.prod_restrict, Measure.restrict_univ,
    positionLaw, Measure.prod_smul_left, Measure.map_smul _ frameCoordinates.symm.continuous.measurable.aemeasurable]

/-- The quotient measure is the image of independent position and circle samples, using
the actual tile representatives and the actual quaternion lattice. -/
theorem quotient_frame_disintegration (l : ℕ) :
    tileHaar (frameGroup (l+1)) (((volume : Measure ℍ) (planeTile l))⁻¹ • frameVolume)
      (positionFrameTile l) =
      ((positionLaw l).prod Epoch.angularHaar).map (coset (frameGroup (l+1)) ∘ frameCoordinates.symm) := by
  have hq : Measurable (coset (frameGroup (l+1))) :=
    measurable_quotient_mk' (s := QuotientGroup.rightRel (frameGroup (l+1)))
  rw [tileHaar, frameVolume_disintegration, Measure.map_map hq frameCoordinates.symm.continuous.measurable]

/-- The normalized ambient Haar measure assigns mass one to the exact position frame tile. -/
theorem positionFrameTile_mass (l : ℕ) :
    (((volume : Measure ℍ) (planeTile l))⁻¹ • frameVolume) (positionFrameTile l) = 1 := by
  have h := congrArg (fun μ : Measure SL => μ univ) (frameVolume_disintegration l)
  simpa [Measure.map_apply frameCoordinates.symm.continuous.measurable] using h

end Cover.Frame

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ResidueChartFormula
section


/-!
# The complete-intersection Cartier formula

Lemma 10.2 computes the Cartier extraction at a branch from the chart equations
and the parameter Jacobian. The equations vanish on the branch, but the
individual chart parameters may have poles. The calculation uses finite jets
over the Laurent completion, so only the time coordinate is required to be a
unit and its derivative nonzero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open BranchJet CoordinateJets JetRing ResidueBox
open scoped BranchJet Classical

variable {E κ σ : Type*} [Field E] [Field κ] [Fintype σ] [DecidableEq σ]
  (p : ℕ) [Fact p.Prime] [CharP E p] [PerfectRing E p] [CharP κ p] [PerfectRing κ p]

/-- Lemma 10.2 for one Frobenius extraction in the full chart. -/
theorem branch_formula_prime (g : σ → MvPolynomial (Option σ) E) (φ : E →+* LaurentSeries κ)
    (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
    (hg : ∀ i, MvPolynomial.eval₂Hom φ (fun j => j.elim (t : LaurentSeries κ) x) (g i) = 0)
    (hJ : (chartJacobian φ (fun j => j.elim (t : LaurentSeries κ) x) g).det ≠ 0)
    (ht : LaurentSeries.derivative κ (t : LaurentSeries κ) ≠ 0) (f : Mixed σ E) :
    let η₀ := LaurentSeries.derivative κ (t : LaurentSeries κ) /
      (chartJacobian φ (fun j => j.elim (t : LaurentSeries κ) x) g).det
    ∃ z : Mixed σ E, mixedToLaurent z =
      ambientCartier p 1 (mixedToLaurent f * equationProduct (p ^ 1) g) ∧
      cartier p 1 (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀ := by
  let F := LaurentSeries κ
  let B := BranchJet.Ring κ p
  let Q := Combined σ κ p
  let d := p-1
  let a (i : Option σ) : F := i.elim (t : F) x
  let J : F := (chartJacobian φ a g).det
  let dt : F := LaurentSeries.derivative κ (t : LaurentSeries κ)
  let ρ := algebraMap B Q
  let ψ : F →+* B := jet p
  let τ := Units.map ψ.toMonoidHom t
  let ε := delta p x (t : F)
  let H := (∏ i, polynomialMixed (g i) ^ d) * f
  have : ExpChar Q p := expChar_of_injective_ringHom (JetRing.algebraMap_injective d) p
  have htime : (↑(Units.map ρ.toMonoidHom τ) : Q) = algebraMap F Q (t : F) + ε none := by
    change ρ (ψ (t : F)) = algebraMap F Q (t : F) + ρ (ψ (t : F) - algebraMap F B (t : F))
    rw [map_sub, IsScalarTower.algebraMap_eq F B Q]
    change _ = ρ _ + (_ - ρ _)
    abel
  obtain ⟨z, hz, htval⟩ := ambient_top_jet p 1 φ x t (Units.map ρ.toMonoidHom τ) ε htime
    (fun i => by simpa using delta_pow p x (t : F) i) (chartTop p (t : F))
    (fun b hb => by simpa using chartTop_monomial p x (t : F) ht b (by simpa using hb)) H
  refine ⟨z, ?_, ?_⟩
  · simpa only [H, equationProduct, map_mul, map_prod, map_pow, mixedToLaurent_polynomialMixed,
      pow_one, mul_comm] using hz
  have hφ : (algebraMap F Q).comp φ = ρ.comp (ψ.comp φ) := by
    rw [IsScalarTower.algebraMap_eq F B Q, jet_comp_of_perfect p φ]
    rfl
  have hx (i : σ) : algebraMap F Q (x i) + ε (some i) = ρ (ψ (x i)) + coord d i := by
    change algebraMap F Q (x i) + (ρ (ψ (x i) - algebraMap F B (x i)) + coord d i) = _
    rw [IsScalarTower.algebraMap_eq F B Q, map_sub]
    change ρ _ + (ρ _ - ρ _ + _) = _
    abel
  rw [hφ, show (fun i => algebraMap F Q (x i) + ε (some i)) =
      (fun i => ρ (ψ (x i)) + coord d i) from funext hx, ← mk_shiftMixed] at htval
  let f' := shiftMixed (ψ.comp φ) (ψ ∘ x) τ f
  have ha : (fun j : Option σ => j.elim (τ : B) (ψ ∘ x)) = ψ ∘ a := by
    funext j
    cases j <;> rfl
  have hrows : JetRing.top d (mk d (shiftMixed (ψ.comp φ) (ψ ∘ x) τ H)) =
      ψ (J ^ d) * ψ (mixedEval φ x t f) := by
    simp only [H, map_mul, map_prod, map_pow, shiftMixed_polynomialMixed, ha]
    have h := top_shiftChart_product p 1 φ ψ a g hg f'
    rw [pow_one] at h
    rw [h, shiftMixed_constant]
    exact congrArg₂ (· * ·) (map_pow ψ J d) (mixedEval_map φ ψ x t f).symm
  change (dt ^ p)⁻¹ * BranchJet.top p
    (JetRing.top d (mk d (shiftMixed (ψ.comp φ) (ψ ∘ x) τ H)) * ψ dt) =
    (mixedEval φ x t z) ^ p ^ 1 at htval
  rw [hrows, jacobian_weight p J _ dt hJ, pow_one] at htval
  have he := (frobenius F p).injective htval
  change J / dt * cartier p 1 (mixedEval φ x t f * (dt / J)) = mixedEval φ x t z at he
  change cartier p 1 (mixedEval φ x t f * (dt / J)) = mixedEval φ x t z * (dt / J)
  rw [← he]
  field_simp [show J ≠ 0 from hJ, show dt ≠ 0 from ht]

/-- Lemma 10.2 for every Frobenius power, with the chart Jacobian and actual
Laurent-series Cartier operator. -/
theorem branch_cartier_formula (g : σ → MvPolynomial (Option σ) E) (φ : E →+* LaurentSeries κ)
    (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
    (hg : ∀ i, MvPolynomial.eval₂Hom φ (fun j => j.elim (t : LaurentSeries κ) x) (g i) = 0)
    (hJ : (chartJacobian φ (fun j => j.elim (t : LaurentSeries κ) x) g).det ≠ 0)
    (ht : LaurentSeries.derivative κ (t : LaurentSeries κ) ≠ 0) (u : ℕ) (f : Mixed σ E) :
    let η₀ := LaurentSeries.derivative κ (t : LaurentSeries κ) /
      (chartJacobian φ (fun j => j.elim (t : LaurentSeries κ) x) g).det
    ∃ z : Mixed σ E, mixedToLaurent z =
      ambientCartier p u (mixedToLaurent f * equationProduct (p ^ u) g) ∧
      cartier p u (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀ :=
  branch_formula_iterate p g φ x t _ (branch_formula_prime p g φ x t hg hJ ht) u f

end Residue

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CoverFrameTangentAngle
section


/-! # Physical unit tangent angle and its Haar law in the frame coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Matrix UpperHalfPlane
open scoped ComplexConjugate

/-- Squaring the circle parameter is onto, including the negative real direction. -/
theorem circle_square_surjective : Function.Surjective (fun w : Circle => w^2) := by
  intro w
  refine ⟨Circle.exp ((w : ℂ).arg / 2), ?_⟩
  change Circle.exp ((w : ℂ).arg / 2) ^ 2 = w
  rw [pow_two, ← Circle.exp_add, add_halves]
  apply Circle.coe_injective
  simpa using Complex.norm_mul_exp_arg_mul_I (w : ℂ)

/-- Passing from a spin frame to a physical direction preserves angular Haar probability. -/
theorem square_preserving : MeasurePreserving (fun w : Circle => w^2) Epoch.angularHaar Epoch.angularHaar := by
  have hH : Epoch.angularHaar.IsHaarMeasure := by unfold Epoch.angularHaar; infer_instance
  let p : Circle →* Circle := powMonoidHom 2
  have hp : Continuous p := continuous_id.pow 2
  have hH' := Measure.isHaarMeasure_map_of_isFiniteMeasure Epoch.angularHaar p hp circle_square_surjective
  have hP' := (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure Epoch.angularHaar)
  exact ⟨hp.measurable, Measure.isHaarMeasure_eq_of_isProbabilityMeasure
    (Epoch.angularHaar.map p) Epoch.angularHaar⟩

/-- Position and physical orientation have independent laws in the product frame chart. -/
theorem physicalAngle_preserving (l : ℕ) : MeasurePreserving
    (fun p : ℍ × Circle => (p.1,p.2^2)) ((positionLaw l).prod Epoch.angularHaar)
    ((positionLaw l).prod Epoch.angularHaar) := (MeasurePreserving.id _).prod square_preserving

private theorem denom_spin_frame (z : ℍ) (w : Circle) :
    denom ((z.toSL2R * spin w : SL) : GL (Fin 2) ℝ) I = ((w⁻¹ : Circle) : ℂ) / ↑(Real.sqrt z.im) := by
  have ha : (z.toSL2R * spin w) 1 0 = (1/Real.sqrt z.im) * -(w : ℂ).im := by
    change ((z.toSL2R : Mat) * (spin w : Mat)) 1 0 = _
    simp [spin, Matrix.mul_apply, Fin.sum_univ_two]
  have hb : (z.toSL2R * spin w) 1 1 = (1/Real.sqrt z.im) * (w : ℂ).re := by
    change ((z.toSL2R : Mat) * (spin w : Mat)) 1 1 = _
    simp [spin, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Circle.coe_inv_eq_conj]
  change (↑((z.toSL2R * spin w) 1 0) : ℂ) * Complex.I + ↑((z.toSL2R * spin w) 1 1) = _
  rw [ha,hb]
  apply Complex.ext <;>
    simp [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im, mul_comm]

/-- The differential of the Möbius action maps the reference unit horizontal tangent
at `I` to the Euclidean vector `z.im * w²`. Dividing by the local metric scale `z.im`
therefore gives the physical unit direction `w²`. -/
theorem derivative_spin_frame (z : ℍ) (w : Circle) :
    deriv (fun x : ℂ => (((z.toSL2R * spin w) • ofComplex x : ℍ) : ℂ)) (I : ℍ) =
      ↑z.im * (w : ℂ)^2 := by
  let g := (z.toSL2R * spin w : SL)
  have h := deriv_smul (g := (g : GL (Fin 2) ℝ)) (by simp) I
  change deriv (fun x : ℂ => (((g : GL (Fin 2) ℝ) • ofComplex x : ℍ) : ℂ)) (I : ℍ) = _
  rw [h, show (g : GL (Fin 2) ℝ).val.det = 1 from g.property]
  rw [denom_spin_frame, div_pow, Circle.coe_inv, inv_pow]
  have hs : (↑(Real.sqrt z.im) : ℂ)^2 = ↑z.im := by exact_mod_cast Real.sq_sqrt z.im_pos.le
  simp [hs, div_eq_mul_inv, mul_comm]

end Cover.Frame

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0136
section


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochSegments
section
/-!
# Oriented midpoint segments in the product host

Normalize each factor speed by the full product distance. The resulting
tangent vector has norm one by the product metric formula and yields both
original endpoints at times `±dist/2`. Factors of speed zero need no angular
choice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {I : Type*} [Fintype I]

/-- A factor with scalar speed follows its unit direction at exactly that speed,
including when the speed is zero. -/
theorem factor_speed (u : ℂ) (hu : ‖u‖ = 1) {m : ℝ} (hm : 0 ≤ m) (t : ℝ) :
    tangentLine (unitDirection (m • u)) (t * ‖m • u‖) = tangentLine u (t*m) := by
  have hn : ‖m • u‖ = m := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hm,hu,mul_one]
  rw [hn]
  rcases eq_or_lt_of_le hm with h | h
  · simp [← h, tangentLine]
  · have hne : m • u ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact h)
    rw [unitDirection, ite_eq_right hne, hn, smul_smul, inv_mul_cancel₀ h.ne',one_smul]

/-- Every positive-length product segment admits exactly the oriented
midpoint presentation used by the motion and matching steps. -/
theorem exists_product_midpoint_line (a b : HyperbolicHost I) (hab : a ≠ b) :
    ∃ (c : HyperbolicHost I) (v : PiLp 2 fun _ : I => ℂ), ‖v‖ = 1 ∧
      shiftTo c (productLine v (-(dist a b / 2))) = a ∧
      shiftTo c (productLine v (dist a b / 2)) = b := by
  let R := dist a b
  have hR : 0 < R := dist_pos.mpr hab
  let d (i : I) := dist (a i) (b i)
  have hd (i : I) : 0 ≤ d i := dist_nonneg
  let speed (i : I) := d i / R
  have hs (i : I) : 0 ≤ speed i := div_nonneg (hd _) hR.le
  choose c u hu ha hb using (fun i => exists_factor_midpoint_line (a i) (b i))
  let v : PiLp 2 (fun _ : I => ℂ) := WithLp.toLp 2 fun i => speed i • u i
  have hnorm (i : I) : ‖v i‖ = speed i := by
    change ‖speed i • u i‖ = speed i
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hs i),hu,mul_one]
  have hscaled (i : I) : R/2 * speed i = d i/2 := by dsimp [speed]; field_simp
  refine ⟨WithLp.toLp 2 c, v, ?_, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [hnorm, speed, div_pow]
    rw [← Finset.sum_div, ← host_dist_sq a b, div_self (pow_ne_zero _ hR.ne'), one_pow]
  · ext1 i
    change shiftFactor (c i) (tangentLine (unitDirection (speed i • u i))
      (-(R/2) * ‖speed i • u i‖)) = a i
    rw [factor_speed _ (hu i) (hs i), neg_mul, hscaled]
    exact ha i
  · ext1 i
    change shiftFactor (c i) (tangentLine (unitDirection (speed i • u i))
      ((R/2) * ‖speed i • u i‖)) = b i
    rw [factor_speed _ (hu i) (hs i), hscaled]
    exact hb i

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochQuotientMidpoint
section
/-! # Midpoints of actual quotient wires -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Epoch

variable {I : Type*} [Fintype I]

/-- Every product-surface endpoint pair admits a genuine distance midpoint,
including zero-length feeders and pairs separated by a nontrivial deck move. -/
theorem exists_surface_midpoint {d : ℕ} (x y : SurfaceHost I d) :
    ∃ u : SurfaceHost I d, dist u x = dist x y / 2 ∧ dist u y = dist x y / 2 := by
  by_cases h : x = y
  · subst y; exact ⟨x,by simp,by simp⟩
  obtain ⟨a,ha,_⟩ := productProjection_closest_lift (productChart (0 : PiLp 2 (fun _ : I => ℂ))) x
  obtain ⟨b,hb,hd⟩ := productProjection_closest_lift a y
  rw [ha] at hd
  have hab : a ≠ b := fun he => h (ha.symm.trans ((congrArg _ he).trans hb))
  obtain ⟨c,v,hv,hl,hr⟩ := exists_product_midpoint_line a b hab
  let z := shiftTo c (productLine v 0)
  have hz (t : ℝ) : dist z (shiftTo c (productLine v t)) = |t| := by
    rw [shiftTo_isometry c |>.dist_eq,dist_productLine,zero_sub,abs_neg,hv,mul_one]
  have da : dist (productProjection d z) x ≤ dist x y / 2 := by
    calc
      _ = dist (productProjection d z) (productProjection d a) := by rw [ha]
      _ ≤ dist z a := productProjection_dist_le d z a
      _ = dist x y / 2 := by rw [← hl,hz,abs_neg,abs_of_nonneg (by positivity),hd]
  have db : dist (productProjection d z) y ≤ dist x y / 2 := by
    calc
      _ = dist (productProjection d z) (productProjection d b) := by rw [hb]
      _ ≤ dist z b := productProjection_dist_le d z b
      _ = dist x y / 2 := by rw [← hr,hz,abs_of_nonneg (by positivity),hd]
  have tri := dist_triangle x (productProjection d z) y
  rw [dist_comm x (productProjection d z)] at tri
  exact ⟨productProjection d z,by linarith only [da,db,tri],by linarith only [da,db,tri]⟩

/-- A fixed midpoint for each quotient endpoint pair. -/
noncomputable def surfaceMidpoint {d : ℕ} (x y : SurfaceHost I d) :=
  (exists_surface_midpoint x y).choose

/-- Both incident half-lengths of the chosen midpoint. -/
theorem surfaceMidpoint_dist {d : ℕ} (x y : SurfaceHost I d) :
    dist (surfaceMidpoint x y) x = dist x y / 2 ∧ dist (surfaceMidpoint x y) y = dist x y / 2 :=
  (exists_surface_midpoint x y).choose_spec

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochFrameTransport
section
/-!
# Transport of both endpoints by an actual arithmetic frame motion

The Cayley coordinate turns the rotation subgroup fixing `I` into ordinary
multiplication by the square of its circle parameter. In the spatial
hyperboloid chart this rotates the entire unit-speed geodesic, including
both endpoints. Thus finite frame mixing applies to the directions of
the actual oriented segments in the product host.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Cover.Frame UpperHalfPlane
open scoped ComplexConjugate

private noncomputable def diskCoord (z : UpperHalfPlane) : ℂ :=
  ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)

private theorem disk_den_ne (z : UpperHalfPlane) : (z : ℂ) + Complex.I ≠ 0 := by
  intro hz
  have h := congrArg Complex.im hz
  simp at h
  linarith only [h,z.im_pos]

private theorem disk_injective : Function.Injective diskCoord := by
  intro x y he
  unfold diskCoord at he
  have h := (div_eq_div_iff (disk_den_ne x) (disk_den_ne y)).mp he
  apply UpperHalfPlane.ext
  have h' : ((x : ℂ) - y) * (2 * Complex.I) = 0 := by linear_combination h
  exact sub_eq_zero.mp (mul_eq_zero.mp h' |>.resolve_right (mul_ne_zero (by norm_num) Complex.I_ne_zero))

private theorem disk_tangentChart (v : ℂ) :
    diskCoord (tangentChart v) = -Complex.I * v / ((timeCoord v : ℂ) + 1) := by
  let t := timeCoord v
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : (t : ℂ)+1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    linarith
  have htsq : t^2 = 1+v.re^2+v.im^2 := Real.sq_sqrt (by positivity)
  have hd : t-v.im ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at htsq
    nlinarith only [htsq,sq_nonneg v.re]
  unfold diskCoord
  apply (div_eq_div_iff (disk_den_ne _) ht1).mpr
  change ((⟨v.re/(t-v.im),1/(t-v.im)⟩ : ℂ) - Complex.I) * (t+1) =
    -Complex.I * v * ((⟨v.re/(t-v.im),1/(t-v.im)⟩ : ℂ)+Complex.I)
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> field_simp <;>
    nlinarith only [htsq]

private theorem disk_spin (w : Circle) (z : UpperHalfPlane) :
    diskCoord (spin w • z) = (w : ℂ)^2 * diskCoord z := by
  let a : ℂ := ((w : ℂ).re : ℝ)
  let b : ℂ := ((w : ℂ).im : ℝ)
  let n := a*(z : ℂ)+b
  let d := -b*(z : ℂ)+a
  have hden : d ≠ 0 := by
    have h := denom_ne_zero (spin w) z
    change ((-(w : ℂ).im : ℝ) : ℂ) * (z : ℂ) + ((w : ℂ).re : ℂ) ≠ 0 at h
    simpa only [Complex.ofReal_neg] using h
  have hsm : ((spin w • z : UpperHalfPlane) : ℂ) = n/d := by
    rw [coe_specialLinearGroup_apply]
    change (((w : ℂ).re : ℂ) * (z : ℂ) + ((w : ℂ).im : ℂ)) /
      (((-(w : ℂ).im : ℝ) : ℂ) * (z : ℂ) + ((w : ℂ).re : ℂ)) = _
    rw [Complex.ofReal_neg]
  have hplus : n+Complex.I*d = conj (w : ℂ) * ((z:ℂ)+Complex.I) := by
    have hw : conj (w : ℂ) = a-Complex.I*b := by apply Complex.ext <;> simp [a,b,Complex.mul_re,Complex.mul_im]
    rw [hw]
    dsimp [n,d]
    linear_combination b * Complex.I_mul_I
  have hminus : n-Complex.I*d = (w:ℂ)*((z:ℂ)-Complex.I) := by
    have hw : (w : ℂ) = a+Complex.I*b := by apply Complex.ext <;> simp [a,b,Complex.mul_re,Complex.mul_im]
    rw [hw]
    dsimp [n,d]
    linear_combination b * Complex.I_mul_I
  have hunit : (w:ℂ) * conj (w:ℂ) = 1 := by rw [Complex.mul_conj, Circle.normSq_coe]; norm_num
  unfold diskCoord
  rw [hsm, div_sub' hden, mul_comm d Complex.I, div_add' n Complex.I d hden, div_div_div_cancel_right₀ hden, hplus,hminus]
  have hn : conj (w:ℂ) ≠ 0 := by intro he; simp [he] at hunit
  rw [mul_div_mul_comm]
  congr 1
  apply (div_eq_iff hn).mpr
  linear_combination -(w:ℂ) * hunit

private theorem timeCoord_eq_norm (v : ℂ) : timeCoord v = Real.sqrt (1+‖v‖^2) := by
  simp only [timeCoord,Complex.sq_norm,Complex.normSq_apply]
  congr 1
  ring

/-- The spin coordinate acts by its square on the whole unit-speed geodesic. -/
theorem spin_tangentLine (w : Circle) (u : ℂ) (t : ℝ) :
    spin w • tangentLine u t = tangentLine ((w:ℂ)^2 * u) t := by
  apply disk_injective
  rw [disk_spin, tangentLine, tangentLine,disk_tangentChart,disk_tangentChart]
  have hv : Real.sinh t • ((w:ℂ)^2 * u) = (w:ℂ)^2 * (Real.sinh t • u) := by
    rw [Complex.real_smul,Complex.real_smul]; ring
  rw [hv,timeCoord_eq_norm,timeCoord_eq_norm,norm_mul,norm_pow,Circle.norm_coe,one_pow,one_mul]
  ring

/-- The standard frame section gives exactly the affine center shift of the
hyperboloid chart. -/
theorem section_smul_eq_shiftFactor (c z : UpperHalfPlane) : c.toSL2R • z = shiftFactor c z := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  have hn : (Real.sqrt c.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr c.im_pos).ne'
  rw [shiftFactor, coe_vadd, coe_pos_real_smul, Complex.real_smul]
  change (((Real.sqrt c.im : ℝ) : ℂ)*(z : ℂ) + ((c.re / Real.sqrt c.im : ℝ) : ℂ)) /
    (((0:ℝ) : ℂ)*(z : ℂ) + ((1 / Real.sqrt c.im : ℝ) : ℂ)) = _
  rw [Complex.ofReal_zero,zero_mul,zero_add,Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_one]
  field_simp
  have hsq : (Real.sqrt c.im : ℂ)^2 = (c.im : ℂ) := by exact_mod_cast Real.sq_sqrt c.im_pos.le
  linear_combination (z : ℂ) * hsq

/-- Applying a whole-network motion to a framed geodesic translates its
center and rotates its tangent direction by the same physical fiber action
that appears in the Haar angle law. -/
theorem frame_smul_tangentLine (g : SL) (u : ℂ) (t : ℝ) :
    g • tangentLine u t = shiftFactor (g • I) (tangentLine (((spinCoordinate g : Circle) : ℂ)^2*u) t) := by
  calc
    _ = ((g • I).toSL2R * spin (spinCoordinate g)) • tangentLine u t := by rw [section_mul_spinCoordinate]
    _ = _ := by rw [mul_smul, spin_tangentLine, section_smul_eq_shiftFactor]

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochFramedSegments
section
/-!
# Framed segments and factor-permuting motions

Each oriented product segment is represented by one actual determinant-one
frame and one scalar speed per factor. A single factor permutation followed
by componentwise Möbius motions transforms both ends by acting on these
frames. The transformed geodesic uses exactly the physical angles of the
frame mixing argument and the permuted speeds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Cover.Frame UpperHalfPlane

variable {I : Type*} [Fintype I]

/-- Product segment formed by moving the reference horizontal geodesic
with an actual spin frame in each factor. -/
noncomputable def framePoint (speed : I → ℝ) (f : I → SL) (t : ℝ) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => f i • tangentLine 1 (t * speed i)

/-- The physical tangent coordinate of a framed product segment, including speeds. -/
noncomputable def frameVelocity (speed : I → ℝ) (f : I → SL) : PiLp 2 fun _ : I => ℂ :=
  WithLp.toLp 2 fun i => speed i • (((spinCoordinate (f i) : Circle) : ℂ)^2)

omit [Fintype I] in
/-- Actual frame action on the reference geodesic agrees with the full
geodesic in the squared-angle chart used to choose the bins. -/
theorem framePoint_chart (speed : I → ℝ) (hs : ∀ i, 0 ≤ speed i) (f : I → SL) (t : ℝ) :
    framePoint speed f t = shiftTo (WithLp.toLp 2 fun i => f i • UpperHalfPlane.I)
      (productLine (frameVelocity speed f) t) := by
  ext1 i
  let u : ℂ := ((spinCoordinate (f i) : Circle) : ℂ)^2
  have hu : ‖u‖ = 1 := by simp [u, norm_pow]
  change f i • tangentLine 1 (t * speed i) = shiftFactor _
    (tangentLine (unitDirection (speed i • u)) (t * ‖speed i • u‖))
  rw [factor_speed _ hu (hs i), frame_smul_tangentLine, mul_one]

/-- The chosen spin frame of a specified center and tangent direction. Its square
recovers the physical angle, including the fixed angle used at zero speed. -/
noncomputable def frameOfTangent (c : UpperHalfPlane) (v : ℂ) : SL :=
  c.toSL2R * spin ((circle_square_surjective
    (⟨unitDirection v, mem_sphere_zero_iff_norm.mpr (unitDirection_norm v)⟩ : Circle)).choose)

omit [Fintype I] in
/-- The chosen frame follows exactly the geodesic specified by the product tangent,
with the norm of each component as its speed. -/
theorem framePoint_ofTangent (c : HyperbolicHost I) (v : PiLp 2 (fun _ : I => ℂ)) (t : ℝ) :
    framePoint (fun i => ‖v i‖) (fun i => frameOfTangent (c i) (v i)) t = shiftTo c (productLine v t) := by
  ext1 i
  let w : Circle := ⟨unitDirection (v i),mem_sphere_zero_iff_norm.mpr (unitDirection_norm _)⟩
  let root := (circle_square_surjective w).choose
  have hroot : root^2 = w := (circle_square_surjective w).choose_spec
  change ((c i).toSL2R * spin root) • tangentLine 1 (t*‖v i‖) =
    shiftFactor _ (tangentLine (unitDirection (v i)) (t*‖v i‖))
  rw [mul_smul,spin_tangentLine,section_smul_eq_shiftFactor,mul_one,← Circle.coe_pow,hroot]

/-- There is one tuple of frames and nonnegative component speeds for both
oppositely oriented endpoints of any nonzero-length product segment. -/
theorem exists_framed_segment (a b : HyperbolicHost I) (hab : a ≠ b) :
    ∃ (speed : I → ℝ) (f : I → SL), (∀ i, 0 ≤ speed i) ∧ (∑ i, (speed i)^2) = 1 ∧
      framePoint speed f (-(dist a b / 2)) = a ∧ framePoint speed f (dist a b / 2) = b := by
  obtain ⟨c,v,hv,ha,hb⟩ := exists_product_midpoint_line a b hab
  let f (i : I) := frameOfTangent (c i) (v i)
  let speed (i : I) := ‖v i‖
  have line (t : ℝ) : framePoint speed f t = shiftTo c (productLine v t) := framePoint_ofTangent c v t
  refine ⟨speed,f,fun i => norm_nonneg _,?_,(line _).trans ha,(line _).trans hb⟩
  rw [show (∑ i, (speed i)^2) = ‖v‖^2 from (PiLp.norm_sq_eq_of_L2 _ v).symm, hv,one_pow]

omit [Fintype I] in
/-- A factor permutation and independent frame motions act on both ends of
a whole network using the same choices, with exactly the permuted speeds. -/
theorem motion_framePoint (e : Equiv.Perm I) (g : I → SL) (speed : I → ℝ)
    (f : I → SL) (t : ℝ) :
    (WithLp.toLp 2 fun i => g i • framePoint speed f t (e i) : HyperbolicHost I) =
      framePoint (speed ∘ e) (fun i => g i * f (e i)) t := by
  ext1 i
  exact (mul_smul _ _ _).symm

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverSurfaceMotionDegree
section
/-!
# Degree of the local isometry on the hyperbolic surfaces

The target lattice acts freely on every point of the hyperbolic plane. Thus
the fiber over a given surface point has one element for each right coset of
the conjugated source lattice in the target lattice. Combining this with
the Haar area calculation gives the exact stable covering degree of §5.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Hecke BorderVNP.Cover.Frame UpperHalfPlane

theorem lattice_orbit_injective (d : ℕ) (y : ℍ) :
    Function.Injective (fun a : lattice (d+1) => (a : SL) • y) := by
  rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ he
  have hb : b⁻¹*a = 1 := eq_one_of_fix _ y (by
    rw [map_mul,map_inv,mul_smul]; change (gammaSL (d+1) b)⁻¹ • (gammaSL (d+1) a • y) = y
    rw [show gammaSL (d+1) a • y = gammaSL (d+1) b • y from he,inv_smul_smul])
  exact congrArg (fun v : gamma (d+1) => (gammaSL (d+1)).rangeRestrict v) ((eq_of_inv_mul_eq_one hb).symm)

/-- For positive base depth, each fiber of the surface map is parametrized by the
cosets of the conjugated lattice. -/
noncomputable def surfaceMotionFiber {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) (y : ℍ) :
    Cosets ((movedLattice g (d+1+2*a)).subgroupOf (lattice (d+1))) ≃
      {x // surfaceMotion hg (d+1) x = projectPoint (d+1) y} := by
  let k := d+1+2*a
  let Γ := lattice (d+1)
  let T := (movedLattice g k).subgroupOf Γ
  let f (b : Γ) : {x // surfaceMotion hg (d+1) x = projectPoint (d+1) y} :=
    ⟨projectPoint k ((g⁻¹*(b : SL)) • y), by
      rw [surfaceMotion_project, mul_smul,smul_inv_smul]
      obtain ⟨v,hv⟩ := b.property
      exact Quotient.sound ((planeRel (d+1)).symm ⟨v,by rw [hv]⟩)⟩
  have he (b c : Γ) : f b = f c ↔ QuotientGroup.rightRel T b c := by
    rw [Subtype.ext_iff,QuotientGroup.rightRel_apply]
    change projectPoint k ((g⁻¹*(b : SL)) • y) = projectPoint k ((g⁻¹*(c : SL)) • y) ↔
      (c : SL)*(b : SL)⁻¹ ∈ movedLattice g k
    constructor
    · intro hbc
      obtain ⟨u,hu⟩ := Quotient.exact hbc
      let v : Γ := ⟨g*gammaSL k u*g⁻¹,conjugate_lattice hg (d+1) ⟨u,rfl⟩⟩
      have eq : v*b = c := lattice_orbit_injective d y (by
        have e := congrArg (fun z : ℍ => g • z) hu
        change ((g*gammaSL k u*g⁻¹)*(b : SL)) • y = (c : SL) • y
        simpa [mul_smul] using e)
      refine ⟨gammaSL k u,⟨u,rfl⟩,?_⟩
      change (v : SL) = (c : SL)*(b : SL)⁻¹
      rw [← eq,Subgroup.coe_mul,mul_inv_cancel_right]
    · rintro ⟨_,⟨u,rfl⟩,hu⟩
      change g * gammaSL k u * g⁻¹ = (c : SL)*(b : SL)⁻¹ at hu
      apply Quotient.sound
      refine ⟨u,?_⟩
      have eq : gammaSL k u * (g⁻¹*(b : SL)) = g⁻¹*(c : SL) := by
        calc
          _ = g⁻¹ * (g * gammaSL k u * g⁻¹) * (b : SL) := by group
          _ = _ := by rw [hu]; group
      exact (mul_smul _ _ _).symm.trans (congrArg (fun m : SL => m • y) eq)
  let F : Cosets T → _ := Quotient.lift f fun b c h => (he b c).mpr h
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨b⟩ ⟨c⟩ e
    exact Quotient.sound ((he b c).mp e)
  · rintro ⟨⟨w⟩, hw⟩
    obtain ⟨u,hu⟩ := Quotient.exact hw.symm
    let b : Γ := (gammaSL (d+1)).rangeRestrict u
    refine ⟨coset T b,Subtype.ext ?_⟩
    change projectPoint k ((g⁻¹*(b : SL)) • y) = projectPoint k w
    rw [mul_smul,show (b : SL) • y = g • w from hu,inv_smul_smul]

/-- Exact fiber cardinality of the paper's hyperbolic surface covering map, uniform
over every target point at stable depth. -/
theorem surfaceMotion_card {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) (y : Surface (d+2)) :
    Nat.card {x // surfaceMotion hg (d+2) x = y} = (7^3)^(2*a) := by
  rcases y with ⟨y⟩
  let e := surfaceMotionFiber hg (d+1) y
  exact (Nat.card_congr (e.symm.trans (QuotientGroup.quotientRightRelEquivQuotientLeftRel _))).trans
    (movedLattice_index_eq hg d)

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueSeparableParameter
section
/-!
# Nonvanishing of the branch parameter differential

The chart equations express all parameter derivatives in terms of the time
derivative. If the latter vanished, every element of the function field
generated by the chart would have zero derivative. The uniformizer has
derivative one in its own Laurent expansion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open BranchJet MvPolynomial JetRing
open scoped BranchJet Matrix

variable {κ : Type*} [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]

omit [Fact p.Prime] [CharP κ p] [PerfectRing κ p] in
private theorem jet_eq_coeff {f h : Polynomial (LaurentSeries κ)} (i : ℕ) (hi : i < p)
    (he : AdjoinRoot.mk (Polynomial.X ^ p) f = AdjoinRoot.mk (Polynomial.X ^ p) h) :
    f.coeff i = h.coeff i := by
  obtain ⟨k, hk⟩ := AdjoinRoot.mk_eq_mk.mp he
  have hd := congrArg (fun a : Polynomial (LaurentSeries κ) => a.coeff i) hk
  simpa only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_right hi.not_ge, sub_eq_zero]
    using hd

private theorem jet_constant (A : LaurentSeries κ) : (jetPolynomial p 1 A).coeff 0 = A := by
  have h := eval_jetPolynomial p 1 (RingHom.id (LaurentSeries κ)) 0
    (by simp [zero_pow (Fact.out : p.Prime).ne_zero]) A
  rw [taylorJet_zero] at h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact h

include p in
/-- The ordinary product rule on Laurent series follows from the first coefficient
of their multiplicative Taylor jets, including in characteristic two. -/
theorem branch_derivative_mul (A B : LaurentSeries κ) :
    LaurentSeries.derivative κ (A*B) =
      A * LaurentSeries.derivative κ B + LaurentSeries.derivative κ A * B := by
  have hp := (Fact.out : p.Prime).one_lt
  have h := jet_eq_coeff p 1 hp (show AdjoinRoot.mk (Polynomial.X ^ p) (jetPolynomial p 1 (A*B)) =
      AdjoinRoot.mk _ (jetPolynomial p 1 A * jetPolynomial p 1 B) by
    rw [← jet_eq_mk, map_mul, map_mul, ← jet_eq_mk, ← jet_eq_mk])
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map] at h
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  change (jetPolynomial p 1 (A*B)).coeff 1 = (jetPolynomial p 1 A).coeff 0 *
    (jetPolynomial p 1 B).coeff 1 + (jetPolynomial p 1 A).coeff 1 *
    (jetPolynomial p 1 B).coeff 0 at h
  simpa only [jet_constant, jetPolynomial_coeff_one p 1 (by decide)] using h

omit [PerfectRing κ p] in
/-- The Laurent derivative annihilates scalars from every perfect coefficient field. -/
theorem branch_derivative_scalar {E : Type*} [Field E] [ExpChar E p] [PerfectRing E p]
    (φ : E →+* LaurentSeries κ) (c : E) : LaurentSeries.derivative κ (φ c) = 0 := by
  obtain ⟨b, hb⟩ := surjective_frobenius E p c
  change b ^ p = c at hb
  rw [← hb, map_pow]
  simpa using laurentDerivative_term (K := κ) p 1 (by decide) 0 (φ b)

variable {E σ : Type*} [Field E] [CharP E p] [PerfectRing E p] [Fintype σ]

include p in
private theorem chart_chain_rule (φ : E →+* LaurentSeries κ) (a : σ → LaurentSeries κ)
    (g : MvPolynomial σ E) :
    LaurentSeries.derivative κ (eval₂Hom φ a g) =
      ∑ i, eval₂Hom φ a (pderiv i g) * LaurentSeries.derivative κ (a i) := by
  classical
  have hX (j : σ) : (∑ i, eval₂Hom φ a (pderiv i (X j)) * LaurentSeries.derivative κ (a i)) =
      LaurentSeries.derivative κ (a j) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [pderiv_X_of_ne hi.symm]
    · simp
  induction g using MvPolynomial.induction_on with
  | C c => simp only [eval₂Hom_C, branch_derivative_scalar p, pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero]
  | add f g hf hg => simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f j hf =>
    simp only [pderiv_mul, map_add, map_mul, eval₂Hom_X', branch_derivative_mul p, hf,
      add_mul, Finset.sum_add_distrib]
    have hleft : (∑ i, (eval₂Hom φ a (pderiv i f) * a j) * LaurentSeries.derivative κ (a i)) =
        (∑ i, eval₂Hom φ a (pderiv i f) * LaurentSeries.derivative κ (a i)) * a j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hleft, show (∑ i, ((eval₂Hom φ a) f * (eval₂Hom φ a) ((pderiv i) (X j))) *
        LaurentSeries.derivative κ (a i)) = (eval₂Hom φ a) f *
        (∑ i, (eval₂Hom φ a) ((pderiv i) (X j)) * LaurentSeries.derivative κ (a i)) by
      simp only [mul_assoc, Finset.mul_sum], hX, add_comm]

include p in
/-- In a function field generated by the chart coordinates, a nonsingular parameter
Jacobian forces the time derivative to be nonzero in the completion. -/
theorem branch_parameter_derivative_ne_zero {K : Type*} [Field K] [Algebra E K]
    [DecidableEq σ] (ρ : K →+* LaurentSeries κ) (x : σ → K) (t : K)
    (hgen : IntermediateField.adjoin E (insert t (Set.range x)) = ⊤)
    (hπ : parameter κ ∈ Set.range ρ) (g : σ → MvPolynomial (Option σ) E)
    (hg : ∀ i, eval₂Hom (ρ.comp (algebraMap E K)) (fun j => j.elim (ρ t) (ρ ∘ x)) (g i) = 0)
    (hJ : (chartJacobian (ρ.comp (algebraMap E K)) (fun j => j.elim (ρ t) (ρ ∘ x)) g).det ≠ 0) :
    LaurentSeries.derivative κ (ρ t) ≠ 0 := by
  intro hzero
  let D := LaurentSeries.derivative κ (V := κ)
  let φ := ρ.comp (algebraMap E K)
  let a (j : Option σ) := j.elim (ρ t) (ρ ∘ x)
  let M := chartJacobian φ a g
  have hM : M *ᵥ (fun i => D (ρ (x i))) = 0 := by
    funext i
    have h := chart_chain_rule p φ a (g i)
    rw [hg, map_zero, Fintype.sum_option] at h
    simpa [M, a, chartJacobian, Matrix.mulVec, dotProduct, D, hzero] using h.symm
  have hdx : ∀ i, D (ρ (x i)) = 0 := by
    have h := Matrix.mulVec_injective_of_det_ne_zero hJ (hM.trans (Matrix.mulVec_zero M).symm)
    exact fun i => congrFun h i
  have hall (w : K) : D (ρ w) = 0 := by
    have hw : w ∈ IntermediateField.adjoin E (insert t (Set.range x)) := by simp [hgen]
    induction hw using IntermediateField.adjoin_induction with
    | mem w hw => rcases hw with rfl | ⟨i, rfl⟩ <;> first | exact hzero | exact hdx _
    | algebraMap c => exact branch_derivative_scalar p φ c
    | add v w _ _ hv hw => rw [map_add, map_add, hv, hw, zero_add]
    | inv w _ hw =>
      by_cases hw0 : w = 0
      · simp [hw0]
      have h := branch_derivative_mul p (ρ w) (ρ w⁻¹)
      rw [← map_mul, mul_inv_cancel₀ hw0, map_one,
        show D 1 = 0 from by simpa [D] using branch_derivative_scalar p φ 1, hw, zero_mul, add_zero]
        at h
      exact (mul_eq_zero.mp h.symm).resolve_left ((map_ne_zero ρ).mpr hw0)
    | mul v w _ _ hv hw => rw [map_mul, branch_derivative_mul p, hv, hw, zero_mul, mul_zero, add_zero]
  obtain ⟨π, hπ⟩ := hπ
  have h := hall π
  rw [hπ] at h
  simp [D, parameter, LaurentSeries.derivative_apply] at h

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueApproximationMixed
section
/-! # The nonzero test in the mixed chart algebra

Combine the two nonnegative time exponents of a polynomial in `x,t,t⁻¹` into
a single signed exponent. This expresses the residue-one test in the chart
algebra on which the ambient Cartier coefficient extractor acts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open MvPolynomial HahnSeries IsLocalRing

variable {ι E B : Type*} [Field E] [Field B]

/-- The two time-variable exponents enter the actual Laurent exponent with opposite signs. -/
def signedTimeExponent : ((ι ⊕ Bool) →₀ ℕ) →+ ((ι → ℕ) × ℤ) where
  toFun m := (fun i => m (.inl i), (m (.inr true) : ℤ) - m (.inr false))
  map_zero' := by simp; rfl
  map_add' m n := by ext i <;> simp; ring

/-- Send the two time indeterminates to the same parameter and its inverse. -/
noncomputable def toMixedTest : MvPolynomial (ι ⊕ Bool) E →+* Mixed ι E :=
  AddMonoidAlgebra.mapDomainRingHom E signedTimeExponent

/-- Evaluation after identifying the two time variables agrees with ordinary
polynomial evaluation at the selected tuple. -/
theorem eval_toMixedTest [Fintype ι] (φ : E →+* B) (x : ι → B) (t : Bˣ)
    (f : MvPolynomial (ι ⊕ Bool) E) : mixedEval φ x t (toMixedTest f) =
      eval₂ φ (Sum.elim x (fun b => if b then (t : B) else (t : B)⁻¹)) f := by
  classical
  have h : (mixedEval φ x t).comp toMixedTest =
      eval₂Hom φ (Sum.elim x (fun b => if b then (t : B) else (t : B)⁻¹)) := by
    apply ringHom_ext
    · intro c
      change mixedEval φ x t (AddMonoidAlgebra.mapDomain signedTimeExponent (.single 0 c)) = _
      rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
      simp [signedTimeExponent]
    · intro j
      change mixedEval φ x t (AddMonoidAlgebra.mapDomain signedTimeExponent
        (.single (Finsupp.single j 1) 1)) = _
      rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
      rcases j with (i | b)
      · simp [signedTimeExponent, Finsupp.single_apply, apply_ite]
      · cases b <;> simp [signedTimeExponent]
  exact DFunLike.congr_fun h f

variable {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  (π : O) (hπ : Irreducible π) [Field K] [Algebra O K] [IsFractionRing O K] [Algebra E K]

attribute [local instance] branchPrimeAlgebra

/-- Section 10.2's actual mixed Laurent test, before the high Cartier power
compresses its support to the prescribed box. -/
theorem exists_trace_one_mixed [Fintype ι] (x : ι → K) (t : Kˣ)
    (hgen : IntermediateField.adjoin E (insert (t : K) (Set.range x)) = ⊤)
    (ht : 0 < (branchLaurentExpansion p π hπ K (t : K)).order)
    (η : LaurentSeries (ResidueField O)) (hη : η ≠ 0) :
    let ρ := branchLaurentExpansion p π hπ K
    ∃ f : Mixed ι E, tracedRes p (mixedEval (ρ.comp (algebraMap E K))
      (ρ ∘ x) (Units.map ρ.toMonoidHom t) f * η) = 1 := by
  obtain ⟨f, hf⟩ := exists_trace_one_polynomial p π hπ x (t : K) hgen ht η hη
  exact ⟨toMixedTest f, by rw [eval_toMixedTest]; exact hf⟩

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueApproximationParameter
section
/-! # Passing from `E(t)(x)` to the mixed residue test

The curve equations construct the root field over the fraction field of
`E[t]`. The mixed test uses the same field generated over `E` by `t` and the
root coordinates. This file verifies that passage and uses the actual
vanishing of `t` in the discrete valuation ring to produce the test.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open IsLocalRing
open scoped Polynomial

variable {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Algebra E[X] K]
  [IsScalarTower E E[X] K] [Algebra (FractionRing E[X]) K] [IsScalarTower E[X] (FractionRing E[X]) K]

/-- Generators over the rational function field together with its parameter generate over `E`. -/
theorem parameter_adjoin_eq_top (x : ι → K)
    (hgen : IntermediateField.adjoin (FractionRing E[X]) (Set.range x) = ⊤) :
    IntermediateField.adjoin E (insert (algebraMap E[X] K Polynomial.X) (Set.range x)) = ⊤ := by
  let A := IntermediateField.adjoin E (insert (algebraMap E[X] K Polynomial.X) (Set.range x))
  have ht : algebraMap E[X] K Polynomial.X ∈ A := IntermediateField.subset_adjoin _ _ (by simp)
  have hpoly (g : E[X]) : algebraMap E[X] K g ∈ A := by
    induction g using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact A.add_mem ha hb
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact A.mul_mem (by rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]; exact A.algebraMap_mem a)
        (A.toSubring.pow_mem ht n)
  have hrat (w : FractionRing E[X]) : algebraMap _ K w ∈ A := by
    obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective E[X] w
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact A.div_mem (hpoly _) (hpoly _)
  let A' : IntermediateField (FractionRing E[X]) K := { A.toSubfield with algebraMap_mem' := hrat }
  have htop : ⊤ ≤ A' := by
    rw [← hgen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin E _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  exact top_unique fun z _ => htop (show z ∈ (⊤ : IntermediateField (FractionRing E[X]) K) from trivial)

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  (π : O) (hπ : Irreducible π) [Algebra O K] [IsFractionRing O K]

attribute [local instance] branchPrimeAlgebra

/-- Trace-one mixed Laurent test for the parameter used by the actual algebraic root equations. -/
theorem parameter_trace_one_mixed [Fintype ι] (x : ι → K)
    (hgen : IntermediateField.adjoin (FractionRing E[X]) (Set.range x) = ⊤)
    (t : Kˣ) (ht : (t : K) = algebraMap E[X] K Polynomial.X)
    (u : O) (hu : algebraMap O K u = (t : K)) (hz : residue O u = 0)
    (η : LaurentSeries (ResidueField O)) (hη : η ≠ 0) :
    let ρ := branchLaurentExpansion p π hπ K
    ∃ f : Mixed ι E, tracedRes p (mixedEval (ρ.comp (algebraMap E K)) (ρ ∘ x)
      (Units.map ρ.toMonoidHom t) f * η) = 1 := by
  apply exists_trace_one_mixed p π hπ x t _ _ η hη
  · rw [ht]; exact parameter_adjoin_eq_top x hgen
  · rw [← hu]
    exact branchLaurentExpansion_pos p π hπ K u (fun h => t.ne_zero (hu.symm.trans (h ▸ map_zero _))) hz

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResiduePinsBranch
section
/-! # Residue pins on the nonsingular parameter branch

The complete-intersection Cartier calculation and the trace-one approximation now
supply the analytic inputs to Lemma 10.1 on the actual completed discrete valuation ring.
The size of the Frobenius power is controlled by the pole budget of the finite tests.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Residue.JetRing Module Matrix IsLocalRing
open scoped Matrix BigOperators Classical

variable {σ β O E K : Type*} [Fintype σ] [DecidableEq σ] [Fintype β]
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field E] [Fintype E] [Field K] [Algebra O K] [IsFractionRing O K] [Algebra E K]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  [CharP E p] [Algebra (ZMod p) E]

/-- The residue field of the completed branch carries the prime-field scalar action. -/
noncomputable local instance branchPrimeAlgebra : Algebra (ZMod p) (ResidueField O) :=
  ZMod.algebra _ _

/-- Lemma 10.1's nonzero pin and matrix action on the branch of §9. The branch generates
the function field, the parameter has positive order, the chart equations vanish, and the
Jacobian is nonsingular. The uniformizer proves that the parameter differential is nonzero. A single choice of power works for all
degree-bounded regular input polynomials with prime-field special value. -/
theorem branch_residue_pins (π : O) (hπ : Irreducible π) (x : σ → K) (t : Kˣ)
    (hgen : IntermediateField.adjoin E (insert (t : K) (Set.range x)) = ⊤)
    (B : Basis β (ZMod p) E) (L D : ℕ) (g : σ → MvPolynomial (Option σ) E) :
    let ρ := branchLaurentExpansion p π hπ K
    let φ := ρ.comp (algebraMap E K)
    let v := ρ ∘ x
    let τ := Units.map ρ.toMonoidHom t
    let y := fun i : Option σ => i.elim (τ : LaurentSeries (ResidueField O)) v
    let J := (chartJacobian φ y g).det
    let dt := LaurentSeries.derivative (ResidueField O) (τ : LaurentSeries (ResidueField O))
    let η₀ := dt / J
    let H := radius L (∑ j, (g j).totalDegree)
    let Ω := pin B H (testFunctional p φ v τ η₀)
    0 < (ρ (t : K)).order →
    (∀ i, MvPolynomial.eval₂Hom φ y (g i) = 0) →
    J ≠ 0 →
    (∀ i : Index β σ H, -(D : ℤ) ≤ (evaluate φ v τ (test B i) * η₀).order) →
    ∃ u > 0, D < p ^ u ∧ p ^ u ≤ Fintype.card E * max D 1 ∧ (∀ a : E, a ^ (p^u) = a) ∧ (∃ i, Ω i ≠ 0) ∧
      ∀ A : MvPolynomial σ E, A.totalDegree ≤ L → ∀ z : ZMod p,
        0 ≤ (MvPolynomial.eval₂ φ v A).order →
        (MvPolynomial.eval₂ φ v A).coeff 0 = algebraMap (ZMod p) (ResidueField O) z →
        (∑ μ ∈ A.support, weights B H (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) g
          (RingHom.id E) (mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω = z • Ω := by
  intro ρ φ v τ y J dt η₀ H Ω ht hg hJ hpole
  have hparam : parameter (ResidueField O) ∈ Set.range ρ :=
    ⟨algebraMap O K π, branchLaurentExpansion_uniformizer p π hπ K⟩
  have hdt : dt ≠ 0 := branch_parameter_derivative_ne_zero p ρ x (t : K) hgen hparam g hg hJ
  apply residue_pins_of_branch p φ v τ η₀ B L D g _ _ hpole
  · intro u _
    exact pin_compatibility_iterate p g φ v τ η₀ (branch_formula_prime p g φ v τ hg hJ hdt) u
  · exact exists_trace_one_mixed p π hπ x t hgen ht η₀ (div_ne_zero hdt hJ)

end ResiduePins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryEquiv
section
/-! # Fixed public profile slots for an adaptive dependent history

Slots depend only on the public tree shape and level. Their valid contents
may depend on all child choices. Encoding a summand preserves its entire
ordered tuple of child histories, even when different summands output the
same physical state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing

/-- Public guess pins of a node: disjoint child transcripts and the local count words. -/
def Slot (k : ℕ) (G : ℕ → Type) : ℕ → Type
  | 0 => Empty
  | n+1 => (Fin k × Slot k G n) ⊕ G n

instance (k : ℕ) (G : ℕ → Type) [∀ n, Fintype (G n)] (d : ℕ) : Fintype (Slot k G d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ n ih => exact inferInstanceAs (Fintype ((Fin k × Slot k G n) ⊕ G n))

/-- The number of profile bits grows with the actual nodes, independently of the number of
mathematical histories. -/
theorem slot_card_le (k : ℕ) (G : ℕ → Type) [∀ n, Fintype (G n)] (d M : ℕ)
    (cap : ∀ n < d, Fintype.card (G n) ≤ M) :
    Fintype.card (Slot k G d) ≤ historyTreeCost k 0 M d := by
  apply le_historyTreeCost (fun j => Fintype.card (Slot k G j)) d
  · change Fintype.card Empty ≤ 0
    simp
  · intro j hj
    change Fintype.card ((Fin k × Slot k G j) ⊕ G j) ≤ _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add_left (cap j hj) _

variable {k b : ℕ} {A : ℕ → Type*} {G : ℕ → Type}

/-- An injective, fixed-slot encoding of the actual local choice at each child tuple. -/
structure Codec (S : System k b A) (G : ℕ → Type) where
  /-- The bits written for the local term selected from the child-dependent sum. -/
  word : ∀ j (h : j<b) (c : Fin k → A j), (S.choose j h c).Index → G j → Bool
  /-- Local words uniquely identify each summand in that dependent profile enumeration. -/
  injective : ∀ j h c, Function.Injective (word j h c)

variable {S : System k b A} (C : Codec S G)

/-- The true physical output state for one indexed history of a fixed input leaf tuple. -/
def state (n : ℕ) (h : n ≤ b) (a : Leaves k (A 0) n) (q : (S.histories n h a).Index) : A n :=
  (S.layer n).state ((S.histories n h a).term q)

/-- The full transcript of an adaptive history. No fields are required at a bottom bundle. -/
def encode : (n : ℕ) → (h : n ≤ b) → (a : Leaves k (A 0) n) →
    (S.histories n h a).Index → Slot k G n → Bool
  | 0, _, _, _, j => j.elim
  | n+1, h, a, q, .inl (i,j) => encode n (by omega) (a i) (q.1 i) j
  | n+1, h, a, q, .inr j => C.word n (by omega) (fun i => state n (by omega) (a i) (q.1 i)) q.2 j

/-- Distinct adaptive histories have distinct complete public bit strings, even when some
choices lead to equal final layouts. -/
theorem encode_injective (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n) :
    Function.Injective (encode C n hn a) := by
  induction n with
  | zero => intro q q' _; exact Subsingleton.elim (α := PUnit) q q'
  | succ n ih =>
    rintro ⟨c,u⟩ ⟨d,v⟩ eq
    have hc : c=d := by
      funext i
      apply ih (by omega) (a i)
      exact funext (fun j => congrFun eq (.inl (i,j)))
    subst d
    have hu := C.injective n (by omega) (fun i => state n (by omega) (a i) (c i))
      (show C.word n (by omega) (fun i => state n (by omega) (a i) (c i)) u =
          C.word n (by omega) (fun i => state n (by omega) (a i) (c i)) v from
        funext (fun j => congrFun eq (.inr j)))
    subst v
    rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0176
section


-- SOURCE OAI.Computability.BorderVNP.ShortenAddressQuotient
section
/-!
# Combining seeds in the quotient host

The old sites live in the quotient. For each seed we lift its endpoint slots
in a common neighborhood of the canonical crossing. Separate slots at a single
old site may use different lifts. Projecting the inserted profile back to the
quotient does not increase any interior or hook distance.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {Q : Type*} [PseudoMetricSpace Q]
variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- A nonexpanding projection does not increase interior wire lengths. -/
theorem placedCost_project (G : Network D P bits) (sites : G.Site → HyperbolicHost I)
    (π : HyperbolicHost I → Q) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y) :
    placedCost G (π ∘ sites) ≤ placedCost G sites :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (hπ _ _) (Nat.cast_nonneg _)

/-- A separate lift of every old endpoint bounds the corresponding hook. -/
theorem hookCost_project [Fintype P] (G : Network D P bits) (sites : G.Site → HyperbolicHost I)
    (π : HyperbolicHost I → Q) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (old : P → Q) (lifts : P → HyperbolicHost I) (hl : ∀ i, π (lifts i) = old i) :
    hookCost G (π ∘ sites) old ≤ hookCost G sites lifts := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← hl i]
  exact hπ _ _

variable {m : ℕ} {K : Type*} [Field K] {A : Type} [Fintype A]

/-- Actual charged length after projecting each seed's inserted sites into the quotient. -/
noncomputable def combinedQuotientLength (e : PaidIdentity K D m) (j : A → ℕ)
    (p : Pack D P bits K) (t : AddressPartition p.layout A)
    (b : ∀ a, Bundle p.layout (t.part a) (j a * m))
    (old : p.layout.Site → Q) (charged : p.layout.Edge → Bool)
    (π : A → HyperbolicHost I → Q) (charts : A → SeedChart I D) (q : ProfileCounts e j) : ℝ :=
  let nets := seedNetwork e j t b q
  let atSeed := fun a v => π a ((charts a).atSite ((nets a).position v))
  chargedLength ((p.layout.cut t.selected).sew (t.parallel nets))
    (Sum.elim old (t.parallelSites nets atSeed)) (profileCharges p.layout t.selected _ charged)

/-- All profiles save the same fraction of the matched length in the quotient.
The original segment lengths are measured there. The only lifts needed are
the individual hook endpoints for each seed. -/
theorem quotient_combining_saving (e : PaidIdentity K D m) (hD : 0 < D) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ {Q : Type*} [PseudoMetricSpace Q] {P : Type*} {bits : P → ℕ}
      (p : Pack D P bits K) {A : Type} [Fintype A] (t : AddressPartition p.layout A)
      (j : A → ℕ) (b : ∀ a, Bundle p.layout (t.part a) (j a*m))
      (old : p.layout.Site → Q) (charged : p.layout.Edge → Bool)
      (π : A → HyperbolicHost I → Q) (charts : A → SeedChart I D)
      (lifts : ∀ a, p.layout.CutPorts (t.part a) → HyperbolicHost I),
      (∀ a x y, dist (π a x) (π a y) ≤ dist x y) →
      (∀ a u, π a (lifts a u) = oldEndpoint p.layout (t.part a) old u) →
      (∀ a, (charts a).radius ∈ Set.Icc (0 : ℝ) h) →
      (∀ a c, c ∈ t.part a → charged c = true) →
      (∀ a (c : ↥(t.part a)), dist (old (p.layout.src c.val)) (old (p.layout.dst c.val)) =
        2*(charts a).radius) →
      (∀ a u, dist (lifts a u) ((charts a).atTerminal ((b a).terminal u)) ≤ ν/4*(charts a).radius) →
      ∀ q : ProfileCounts e j, combinedQuotientLength e j p t b old charged π charts q ≤
        chargedLength p.layout old charged - (ν/2) * ∑ a, selectedLength p.layout old (t.part a) := by
  obtain ⟨ν,hν,budget⟩ := e.profile_uniform_saving hD hm
  obtain ⟨h,hh,placeBound⟩ := place_profile_saving (I := I) hν
  refine ⟨ν,hν,h,hh,?_⟩
  intro Q _ P bits p A _ t j b old charged π charts lifts hπ hlift hr hc hlen hnear q
  let nets := seedNetwork e j t b q
  let up := fun a v => (charts a).atSite ((nets a).position v)
  let down := fun a => π a ∘ up a
  have hlocal (a : A) :
      placedCost (nets a) (down a) + hookCost (nets a) (down a) (oldEndpoint p.layout (t.part a) old) ≤
        (1-ν/2) * selectedLength p.layout old (t.part a) := by
    refine (add_le_add (placedCost_project _ _ (π a) (hπ a))
      (hookCost_project _ _ (π a) (hπ a) _ _ (hlift a))).trans ?_
    have hcost : (nets a).cost ≤ (1-ν) * ∑ u : p.layout.CutPorts (t.part a),
        (p.layout.cutWidths (t.part a) u : ℝ) := by
      rw [(b a).hookWidth, Nat.cast_mul]
      change (e.profile (j a) (q a).val).cost ≤ _
      convert budget (j a) (q a).val (profileCounts_total e j q a) using 1
      ring
    have hnear' (u : p.layout.CutPorts (t.part a)) : dist (lifts a u)
        (shiftTo (charts a).center (productLine ((charts a).axes ((nets a).position ((nets a).attach u)))
          (charts a).radius)) ≤ ν/4*(charts a).radius := by
      have hpos : (nets a).position ((nets a).attach u) = antipodalPosition ((b a).terminal u) :=
        e.profile_placedAt (j a) (q a).val ((b a).terminal u)
      rw [hpos]
      exact hnear a u
    have hx := placeBound (charts a).radius (hr a) (nets a) (charts a).axes (charts a).center
      (lifts a) hcost hnear'
    let V := ∑ u : p.layout.CutPorts (t.part a), (p.layout.cutWidths (t.part a) u : ℝ)
    have hraw : placedCost (nets a) (up a) + hookCost (nets a) (up a) (lifts a) ≤
        (1-ν/2) * (charts a).radius * V := hx
    rw [(b a).selectedLength_eq old (charts a).radius (hlen a)]
    exact hraw.trans_eq (mul_assoc _ _ _)
  change chargedLength ((p.layout.cut t.selected).sew (t.parallel nets))
    (Sum.elim old (t.parallelSites nets down)) (profileCharges p.layout t.selected _ charged) ≤ _
  apply (t.chargedLength_parallel old nets down charged hc).le.trans
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ => hlocal a
  rw [← Finset.mul_sum] at hsum
  linarith only [hsum]

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCombiningStep
section
/-!
# The exact combining operation and its length estimate

Starting with the union of the moved input packs, sort and split its charged
cables into pools, insert all physical histogram networks at once, and sum
over the public profile tuples. The resulting sewn networks satisfy the
first line of (6.3) when the finite motion estimates hold. All old distances
are measured in the quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch SeedIntervals
open scoped BigOperators Classical

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (e : PaidIdentity K D m) (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool)

/-- The exact refinement into consecutive intervals, before inserting profiles. -/
noncomputable def pieces : Pack D P bits K :=
  ⟨layout p.layout bin perm m, p.layout.bandTables (label p.layout bin perm m) p.table⟩

/-- Public count tuple for the actual matched multiplicities. -/
abbrev Counts := ProfileCounts e (blocks p.layout bin perm m)

/-- Physical output of the combining step indexed by the profile tuple. -/
noncomputable def output (first : Fin D × Bool) (q : Counts e p bin perm) : Pack D P bits K :=
  seedOutput e (blocks p.layout bin perm m) (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) first q

/-- Subdivision and all profile insertions together preserve the full pack tensor. -/
theorem exact_sum (first : Fin D × Bool) (x : Ports bits) :
    p.tensor x = ∑ q : Counts e p bin perm, (output e p bin perm positive first q).tensor x := by
  refine (p.layout.value_bands (label p.layout bin perm m) p.table x).symm.trans ?_
  exact sum_seedOutputs e _ (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) first x

/-- Continue an adaptive profile transcript after the deterministic interval split. -/
noncomputable def history (first : Fin D × Bool) (next : ∀ q : Counts e p bin perm,
    History (output e p bin perm positive first q)) : History p :=
  History.refinePack (q := pieces (m := m) p bin perm)
    (fun x => (p.layout.value_bands (label p.layout bin perm m) p.table x).symm) <|
    .step (combineSeeds e _ (p := pieces (m := m) p bin perm) (partition p.layout bin perm m)
      (bundle p.layout bin perm m positive) first) (fun i => next ((Fintype.equivFin _).symm i))

variable (I : Type*) [Fintype I] (Q : Type*) [PseudoMetricSpace Q]

/-- Public placements of the moved inputs and of the canonical seed crossings.
Only the selected slots of a single seed have to be lifted together. -/
structure Placement where
  /-- Actual quotient sites of all input vertices. -/
  old : p.layout.Site → Q
  /-- A tangent chart for each matched crossing. -/
  chart : A → SeedChart I D
  /-- Projection of each lifted neighborhood back into the quotient host. -/
  project : A → HyperbolicHost I → Q
  /-- Endpoint lifts in this seed's neighborhood. -/
  lift : ∀ a, (layout p.layout bin perm m).CutPorts ((partition p.layout bin perm m).part a) →
    HyperbolicHost I
  /-- Projecting a cable never increases its length. -/
  nonexpanding : ∀ a u v, dist (project a u) (project a v) ≤ dist u v
  /-- Each local lift projects to its own old slot at its actual site. -/
  projects : ∀ a u, project a (lift a u) =
    oldEndpoint (layout p.layout bin perm m) ((partition p.layout bin perm m).part a) old u
  /-- Input bin addresses record the actual common segment length. -/
  bin_length : ∀ c a, bin c = some a → dist (old (p.layout.src c)) (old (p.layout.dst c)) = 2*(chart a).radius
  /-- Direction permutations do not change the length coordinate. -/
  invariant : ∀ i a, (chart (perm i a)).radius = (chart a).radius

variable {I Q}

/-- The quotient charged length of the combined pack before shortening. -/
noncomputable def Placement.input (g : Placement (m := m) p bin perm I Q) : ℝ :=
  chargedLength p.layout g.old (fun c => (bin c).isSome)

/-- The actual quotient charged length of the output associated with the specified counts. -/
noncomputable def Placement.result (g : Placement (m := m) p bin perm I Q) (q : Counts e p bin perm) : ℝ :=
  combinedQuotientLength e _ (pieces (m := m) p bin perm) (partition p.layout bin perm m)
    (bundle p.layout bin perm m positive) g.old (fun c => (bin c.1).isSome) g.project g.chart q

/-- Radius and endpoint tolerance in the common tangent charts. -/
def Placement.fits (g : Placement (m := m) p bin perm I Q) (h ν : ℝ) : Prop :=
  (∀ a, (g.chart a).radius ∈ Set.Icc (0 : ℝ) h) ∧
  ∀ a u, dist (g.lift a u) ((g.chart a).atTerminal ((bundle p.layout bin perm m positive a).terminal u)) ≤
    ν/4 * (g.chart a).radius

/-- Every actual output at a combining step obeys the first inequality of
(6.3). The matched-length saving, pool rounding, preservation of all tensors,
and quotient projection have all been accounted for on the concrete networks.
The two motion hypotheses are the mean coverage and the deviation in (6.2). -/
theorem normalized_length (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ {Q : Type*} [PseudoMetricSpace Q] {P : Type*} {bits : P → ℕ}
      (p : Pack D P bits K) {T B : Type} [Fintype T] [Fintype B]
      (bin : p.layout.Edge → Option (T × B)) (perm : Fin D → Equiv.Perm (T × B))
      (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I Q),
      g.fits p bin perm positive h ν → ∀ copies : ℝ, 0 < copies →
      ∀ (mean : T × B → ℝ) (err : ℝ),
      (g.input p bin perm / copies) / 2 ≤ matchedLength perm (fun a => 2*(g.chart a).radius) mean →
      Real.sqrt (Fintype.card T) *
        Real.sqrt (binEnergy (fun a => (count p.layout bin a : ℝ) / copies - mean a)) ≤ err →
      ∀ q : Counts e p bin perm, g.result e p bin perm positive q / copies ≤
        (1 - (ν/2)/2) * (g.input p bin perm / copies) +
        (ν/2) * ((D : ℝ) * ((2*h) * (Real.sqrt (Fintype.card B) * err))) +
        (ν/2) * ((∑ a, (2*(g.chart a).radius) * (D*m : ℕ)) / copies) := by
  obtain ⟨ν,hν,h,hh,hsave⟩ := quotient_combining_saving (I := I) e
    (Nat.pos_of_ne_zero (NeZero.ne D)) hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro Q _ P bits p T B _ _ bin perm positive g fits copies hk mean err hmean hdev q
  let t := partition p.layout bin perm m
  let b := bundle p.layout bin perm m positive
  let l := fun a : T × B => 2*(g.chart a).radius
  have hl (a : T × B) : 0 ≤ l a ∧ l a ≤ 2*h :=
    ⟨mul_nonneg (by norm_num) (fits.1 a).1, mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num)⟩
  have hinv (i : Fin D) (a) : l (perm i a) = l a := by dsimp [l]; rw [g.invariant i a]
  have charged (a) (c) (hc : c ∈ t.part a) : (bin c.1).isSome = true := by
    have he := bin_selected p.layout bin perm m (a := a) ⟨c,hc⟩
    rw [he]; rfl
  have lengths (a) (c : ↥(t.part a)) : dist (g.old (p.layout.src c.val.1)) (g.old (p.layout.dst c.val.1)) =
      2*(g.chart a).radius := (g.bin_length _ _ (bin_selected p.layout bin perm m c)).trans (hinv _ _)
  have raw := hsave (pieces (m := m) p bin perm) t _ b g.old (fun c => (bin c.1).isSome)
    g.project g.chart g.lift g.nonexpanding g.projects fits.1 charged lengths fits.2 q
  have hsel := (t.selectedLength_sum g.old).symm.trans
    (SeedIntervals.selectedLength_eq p.layout bin perm m g.old l g.bin_length hinv)
  have hraw : g.result e p bin perm positive q ≤ g.input p bin perm - (ν/2) *
      (∑ a, l a * pooledBits m (fun d => count p.layout bin (perm d a))) := by
    exact raw.trans_eq (congrArg₂ (fun x y : ℝ => x - (ν/2)*y)
      (p.layout.chargedLength_bands (label p.layout bin perm m) g.old (fun c => (bin c).isSome)) hsel)
  have hdiv := div_le_div_of_nonneg_right hraw hk.le
  rw [sub_div, mul_div_assoc] at hdiv
  simpa only [Fintype.card_fin] using normalized_length_saving perm l hl (by positivity) hinv
    (count p.layout bin) mean hk (show 0 ≤ ν/2 by positivity) hm hmean hdev hdiv

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSeedTags
section
/-! # The parameter-ring identity and use-bit readback for simultaneous seed profiles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial
open scoped BigOperators Classical

variable {D m b : ℕ} {P : Type*} {bits : P → ℕ} {E Param Gadget Team : Type*}
    [Field E] {A : Type} [Fintype A]
variable (src : Pack D P bits (Entry Param Gadget)) (e : PaidIdentity E D m)
    (position : e.Entry → Gadget) (j : A → ℕ) (t : AddressPartition src.layout A)
    (bundle : ∀ a, Bundle src.layout (t.part a) (j a*m)) (first : Fin D × Bool)
    (q : ProfileCounts e j)

/-- Network of all selected profiles, attached to the cut in seed order. -/
noncomputable abbrev seedLayout :=
  t.parallel (fun a => (bundle a).expose (e.profile (j a) (q a).val))

/-- Each local bank reads and counts its concrete one-copy gadget positions. -/
noncomputable def seedInner :
    (seedLayout src e j t bundle q).Tables (Entry Param Gadget) :=
  t.parallelTables _ (fun a => (bundle a).exposeTables _
    (profileTags e position (j a) (q a).val first))

/-- Physical result of the simultaneous replacement, indexed directly by
the attained public histogram at each seed. -/
noncomputable def seedTags : Pack D P bits (Entry Param Gadget) :=
  let O := src.layout.cut t.selected
  let G := seedLayout src e j t bundle q
  ⟨O.sew G, O.sewTables G (src.layout.cutTables t.selected src.table)
    (seedInner src e position j t bundle first q)⟩

/-- A source's grouped unary labels survive every public histogram insertion. -/
noncomputable def seedWords [Fintype Team] [Fintype Param]
    (words : PowerWords Team Param Gadget b src.layout src.table) :
    PowerWords Team Param Gadget b (seedTags src e position j t bundle first q).layout
      (seedTags src e position j t bundle first q).table :=
  words.cutSew t.selected _ _ (fun ⟨a,v⟩ _ _ =>
    profile_noPower e position (j a) (q a).val first v _ _)

/-- For every choice of private fine variables, specialization of the true
field-valued seed identities gives an exact polynomial sum. In particular,
the weighted unary positions remain formal throughout the adaptive construction. -/
theorem sum_seedTags (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i)
    (x : Ports bits) :
    (interpretPack values src).tensor x =
      ∑ q : ProfileCounts e j, (interpretPack values (seedTags src e position j t bundle first q)).tensor x := by
  let empty : Pack D P bits E := ⟨src.layout, fun _ _ _ => 0⟩
  let G := seedLayout src e j t bundle
  let scalar (h : ProfileCounts e j) : (G h).Tables E :=
    t.parallelTables _ (seedTables e j (p := empty) t bundle first h)
  let inner (h : ProfileCounts e j) : (G h).Tables (MvPolynomial Param E) :=
    fun v z y => C (scalar h v z y)
  have field (s : Ports (src.layout.cutWidths t.selected)) :
      src.layout.cutEquality t.selected s = ∑ h, (G h).value (scalar h) s :=
    sum_seedNetworks e j (p := empty) t bundle first s
  have joint (s : Ports (src.layout.cutWidths t.selected)) :
      src.layout.cutEquality (R := MvPolynomial Param E) t.selected s =
        ∑ h, (G h).value (inner h) s := by
    have eq := congrArg (C : E →+* MvPolynomial Param E) (field s)
    simpa only [Network.cutEquality, apply_ite C, map_one, map_zero, map_sum, map_prod,
      Network.value, Network.read, inner] using eq
  refine (src.layout.value_replace t.selected (interpretPack values src).table G inner joint x).trans ?_
  apply Finset.sum_congr rfl
  intro h _
  apply congrArg (fun tab : ((src.layout.cut t.selected).sew (G h)).Tables (MvPolynomial Param E) =>
    ((src.layout.cut t.selected).sew (G h)).value tab x)
  funext v z y
  rcases v with old | ⟨a,w⟩
  · rfl
  · exact (interpret_profileTags e position values lookup (j a) (h a).val first w _ _).symm

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochProfileWidth
section
/-!
# Width entering a tile after sewing the selected profile

The sum below is over actual physical edges of the replacement pack. Each
selected interval contributes two endpoint hooks, each seed contributes its
finite profile network, and each unselected interval is retained just once.
Thus the weighted output count in a tile is bounded by the input count in
its neighboring donor addresses times a constant fixed before the pack
size, widths or histogram choices are given.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A]

/-- Total hook and internal-profile width created per matched block, uniformly
over every attainable histogram of every size. -/
noncomputable def profileWidthBound (e : PaidIdentity K D m) : ℕ :=
  2*D*m + Fintype.card (Fin D × Bool) * Nat.clog 2 e.count +
    (∑ _ : Fin D × Bool, m) + ∑ a, ∑ x, (e.net a).width x

omit [Fintype A] in
/-- Hook widths and actual profile-internal widths at one seed are at most the
matched block count times the fixed width bound. -/
theorem seed_width_le (e : PaidIdentity K D m) (j : A → ℕ) {p : Pack D P bits K}
    (t : AddressPartition p.layout A) (b : ∀ a, Bundle p.layout (t.part a) (j a*m))
    (q : ProfileCounts e j) (a : A) :
    (∑ k, p.layout.cutWidths (t.part a) k) +
      (∑ x, (seedNetwork e j t b q a).width x) ≤ profileWidthBound e * j a := by
  have hhook : (∑ k, p.layout.cutWidths (t.part a) k) = 2 * D * (j a*m) := by
    exact_mod_cast (b a).hookWidth
  have hsum := profileCounts_total e j q a
  have terminal_ball (port : Fin D × Bool) : ‖antipodalPosition port‖ ≤ 1 := by
    rcases port with ⟨i,v⟩; cases v <;> simp [antipodalPosition]
  have hnet := Profile.totalWidth e.net antipodalPosition terminal_ball (j a) (q a).val hsum
  have hfactor (i : Fin e.count) : (q a).val i ≤ j a :=
    (single_le_sum (f := (q a).val) (fun k _ => Nat.zero_le _) (mem_univ i)).trans_eq hsum
  have hbound : (∑ i, (q a).val i * ∑ x, (e.net i).width x) ≤
      j a * (∑ i, ∑ x, (e.net i).width x) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hfactor i)
  change _ + (∑ x, (Profile.network e.net antipodalPosition terminal_ball (j a) (q a).val).width x) ≤ _
  rw [hhook,hnet]
  unfold profileWidthBound
  linarith only [hbound]

/-- Width of edges selected by a test, such as positive-length charged
midpoint incidences in one output tile. -/
noncomputable def testedWidth {E : Type*} [Fintype E] (width : E → ℕ) (test : E → Prop) : ℕ :=
  ∑ e, if test e then width e else 0

/-- Width of active old intervals at each actual address. -/
noncomputable def addressWidth {E : Type*} [Fintype E] (width : E → ℕ)
    (active : E → Prop) (addr : E → A) (a : A) : ℕ :=
  testedWidth width (fun x => active x ∧ addr x = a)

omit [Fintype A] in
private theorem testedWidth_near {E : Type*} [Fintype E] (width : E → ℕ) (active : E → Prop)
    (addr : E → A) (near : Finset A) :
    testedWidth width (fun e => active e ∧ addr e ∈ near) =
      ∑ a ∈ near, addressWidth width active addr a := by
  unfold addressWidth testedWidth
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases he : active e <;> simp [he]

variable (e : PaidIdentity K D m) (j : A → ℕ) {p : Pack D P bits K}
  (t : AddressPartition p.layout A) (b : ∀ a, Bundle p.layout (t.part a) (j a*m))
  (q : ProfileCounts e j)

/-- The concrete sewn output layout of a joint histogram choice. -/
noncomputable abbrev sewnProfile := (p.layout.cut t.selected).sew (t.parallel (seedNetwork e j t b q))

/-- Each old retained cable and each new charged hook or profile edge is
charged to a nearby donor address. In particular a single occupied bin with
a large bundle is counted at its full width. -/
theorem sewnProfile_width_le
    (active : p.layout.Edge → Prop) (addr : p.layout.Edge → A) (donor : Equiv.Perm A)
    (near : Finset A) (post : (sewnProfile e j t b q).Edge → Prop)
    (hretain : ∀ x : {x : p.layout.Edge // x ∉ t.selected}, post (.inr (.inl x)) →
      active x.val ∧ addr x.val ∈ near)
    (hhook : ∀ a k, post (.inl (t.includePort a k)) → donor a ∈ near)
    (hnew : ∀ a x, post (.inr (.inr ⟨a,x⟩)) → donor a ∈ near)
    (hwidth : ∀ a, j a ≤ addressWidth p.layout.width active addr (donor a)) :
    testedWidth (sewnProfile e j t b q).width post ≤
      (1 + profileWidthBound e) * ∑ a ∈ near, addressWidth p.layout.width active addr a := by
  classical
  let count := addressWidth p.layout.width active addr
  let nets := seedNetwork e j t b q
  let keep (x : {x : p.layout.Edge // x ∉ t.selected}) :=
    if post (.inr (.inl x)) then p.layout.width x.val else 0
  let hook (k : p.layout.CutPorts t.selected) :=
    if post (.inl k) then p.layout.cutWidths t.selected k else 0
  let new (a : A) (x : (nets a).Edge) :=
    if post (.inr (.inr ⟨a,x⟩)) then (nets a).width x else 0
  have hdecomp : testedWidth (sewnProfile e j t b q).width post =
      (∑ x, keep x) + ∑ a, ((∑ k, hook (t.includePort a k)) + ∑ x, new a x) := by
    change (∑ x : p.layout.CutPorts t.selected ⊕
      ({x : p.layout.Edge // x ∉ t.selected} ⊕ (Σ a, (nets a).Edge)),
      if post x then (sewnProfile e j t b q).width x else 0) = _
    rw [Fintype.sum_sum_type]
    change (∑ k, hook k) + (∑ x : {x : p.layout.Edge // x ∉ t.selected} ⊕ (Σ a, (nets a).Edge),
      if post (.inr x) then (sewnProfile e j t b q).width (.inr x) else 0) = _
    rw [Fintype.sum_sum_type (fun x : {x : p.layout.Edge // x ∉ t.selected} ⊕ (Σ a, (nets a).Edge) =>
      if post (.inr x) then (sewnProfile e j t b q).width (.inr x) else 0)]
    change (∑ k, hook k) + ((∑ x, keep x) + ∑ x : Σ a, (nets a).Edge, new x.1 x.2) = _
    rw [← Equiv.sum_comp t.portIndex hook, Fintype.sum_sigma, Fintype.sum_sigma, sum_add_distrib]
    change (∑ a, ∑ k, hook (t.includePort a k)) + ((∑ x, keep x) + ∑ a, ∑ x, new a x) = _
    omega
  have hkeep : (∑ x, keep x) ≤ ∑ a ∈ near, count a := by
    let f (x : p.layout.Edge) := if active x ∧ addr x ∈ near then p.layout.width x else 0
    have hp (x : {x : p.layout.Edge // x ∉ t.selected}) : keep x ≤ f x.val := by
      dsimp [keep, f]
      by_cases h : post (.inr (.inl x))
      · simp [h,hretain x h]
      · simp [h]
    calc
      _ ≤ ∑ x : {x : p.layout.Edge // x ∉ t.selected}, f x.val := sum_le_sum fun x _ => hp x
      _ ≤ ∑ x, f x := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun x => x ∉ t.selected) f]
        exact Nat.le_add_right _ _
      _ = ∑ a ∈ near, count a := by
        rw [← testedWidth_near p.layout.width active addr near]
        apply sum_congr rfl
        intro x _
        by_cases hx : active x ∧ addr x ∈ near <;> simp [f,hx]
  have hparts (a : A) :
      (∑ k, hook (t.includePort a k)) + (∑ x, new a x) ≤
        if donor a ∈ near then profileWidthBound e * count (donor a) else 0 := by
    by_cases hn : donor a ∈ near
    · rw [ite_eq_left hn]
      apply le_trans _ (le_trans (seed_width_le e j t b q a) (Nat.mul_le_mul_left _ (hwidth a)))
      apply Nat.add_le_add
      · apply sum_le_sum
        intro k _
        have hk : p.layout.cutWidths t.selected (t.includePort a k) = p.layout.cutWidths (t.part a) k :=
          by cases k <;> rfl
        dsimp only [hook]
        rw [hk]
        split_ifs <;> omega
      · apply sum_le_sum
        intro x _
        change (if post (.inr (.inr ⟨a,x⟩)) then (nets a).width x else 0) ≤ (nets a).width x
        split_ifs <;> omega
    · have hh (k) : ¬post (.inl (t.includePort a k)) := fun h => hn (hhook a k h)
      have hN (x : (nets a).Edge) : ¬post (.inr (.inr ⟨a,x⟩)) := fun h => hn (hnew a x h)
      simp [hn,hook,new,hh,hN]
  have hsum := sum_le_sum (s := univ) fun a _ => hparts a
  have hdonor : (∑ a, if donor a ∈ near then profileWidthBound e * count (donor a) else 0) =
      profileWidthBound e * ∑ a ∈ near, count a := by
    rw [Equiv.sum_comp donor (fun a => if a ∈ near then profileWidthBound e * count a else 0)]
    rw [← sum_filter, Finset.filter_mem_eq_inter, univ_inter, mul_sum]
  rw [hdecomp, add_mul, one_mul]
  exact Nat.add_le_add hkeep (hsum.trans_eq hdonor)

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochSewnConcentration
section
/-!
# Concentration of the actual sewn profile

After normalizing by the input multiplicity, the count of every output
tile satisfies the bounded-neighbor estimate with one fixed expansion
constant. Equation (6.2) then gives the concentration part of (6.3)
for the joint histogram's real physical pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Epoch Crossing Finset
open scoped Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {T B : Type} [Fintype T] [Fintype B]

/-- The second estimate in (6.3) with the left-hand side computed from
the eligible physical edges of the concrete simultaneous profile replacement.
Eligibility can select precisely the positive-length charged segments whose
midpoint lies in the given output tile. -/
theorem sewnProfile_concentration (e : PaidIdentity K D m) (j : T × B → ℕ)
    {p : Pack D P bits K} (t : AddressPartition p.layout (T × B))
    (b : ∀ a, Bundle p.layout (t.part a) (j a*m)) (q : ProfileCounts e j)
    (active : p.layout.Edge → Prop) (addr : p.layout.Edge → T × B) (donor : Equiv.Perm (T × B))
    (near : T → Finset (T × B)) (post : T → (sewnProfile e j t b q).Edge → Prop)
    (hretain : ∀ o (x : {x : p.layout.Edge // x ∉ t.selected}), post o (.inr (.inl x)) →
      active x.val ∧ addr x.val ∈ near o)
    (hhook : ∀ o a k, post o (.inl (t.includePort a k)) → donor a ∈ near o)
    (hnew : ∀ o a x, post o (.inr (.inr ⟨a,x⟩)) → donor a ∈ near o)
    (hwidth : ∀ a, j a ≤ addressWidth p.layout.width active addr (donor a))
    (fanIn fanOut : ℕ) (hIn : ∀ o, (near o).card ≤ fanIn)
    (hOut : ∀ a, (univ.filter fun o => a ∈ near o).card ≤ fanOut)
    (g : T × B → ℝ) {k W err : ℝ} (hk : 0 < k)
    (hmean : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy g) ≤ W)
    (hdev : Real.sqrt (Fintype.card T) * Real.sqrt
      (binEnergy fun a => addressWidth p.layout.width active addr a / k - g a) ≤ err) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy (fun o =>
      testedWidth (sewnProfile e j t b q).width (post o) / k)) ≤
      ((1 + profileWidthBound e : ℕ) : ℝ) * Real.sqrt ((fanIn : ℝ) * fanOut) * (W + err) := by
  let G : ℝ := (1 + profileWidthBound e : ℕ)
  let s (a : T × B) : ℝ := addressWidth p.layout.width active addr a / k
  let x (o : T) : ℝ := testedWidth (sewnProfile e j t b q).width (post o) / k
  have hG : 0 < G := by dsimp [G]; positivity
  have hx (o : T) : 0 ≤ x o / G := by dsimp [x]; positivity
  have hload (o : T) : x o / G ≤ ∑ a ∈ near o, s a := by
    have h := sewnProfile_width_le e j t b q active addr donor (near o) (post o)
      (hretain o) (hhook o) (hnew o) hwidth
    have hcast : (testedWidth (sewnProfile e j t b q).width (post o) : ℝ) ≤
        G * ∑ a ∈ near o, (addressWidth p.layout.width active addr a : ℝ) := by
      dsimp only [G]
      exact_mod_cast h
    rw [div_le_iff₀ hG]
    dsimp only [x,s]
    rw [← Finset.sum_div]
    calc
      _ ≤ (G * ∑ a ∈ near o, (addressWidth p.layout.width active addr a : ℝ)) / k :=
        div_le_div_of_nonneg_right hcast hk.le
      _ = _ := by ring
  have h := normalized_concentration near s g (fun o => x o / G) fanIn fanOut
    hx hload hIn hOut hmean hdev
  have henergy : binEnergy (fun o => x o / G) = binEnergy x / G^2 := by
    simp only [binEnergy, div_pow, Finset.sum_div]
  have hsqrt : Real.sqrt (binEnergy (fun o => x o / G)) = Real.sqrt (binEnergy x) / G := by
    rw [henergy,Real.sqrt_div (show 0 ≤ binEnergy x from sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hG.le]
  rw [hsqrt, ← mul_div_assoc, div_le_iff₀ hG] at h
  change Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy x) ≤ G * _ * _
  calc
    _ ≤ (Real.sqrt ((fanIn : ℝ) * fanOut) * (W+err)) * G := h
    _ = _ := by ring

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochLocalRecords
section
/-!
# Local descriptor and expanded counts

Each local box, cable end, and external interval occupies a public record.
The expanded count adds the widths read there, private payloads and individual
uses of term tables. Additional prior records and their associated payloads
can be charged to their retained sites. Counting the ends separately is
essential: a long uncharged wire need not have its other end nearby.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {T : Type*}

/-- Charge of a descriptor carrying the given number of extra words or bits.
The public mode ignores all payloads. -/
def recordCost (expanded : Bool) (width : ℕ) := 1 + if expanded then width else 0

/-- A box contains any previous local histories and data attributed to this
site, in addition to its own mandatory public descriptor. -/
def boxCost (expanded : Bool) (prior payload : ℕ) := prior + recordCost expanded payload

/-- Total cost of all the physical records whose incident site passes the
tile test. Separate tests on the two ends support nonlocal uncharged wires. -/
noncomputable def localRecords (N : Network D P bits) (expanded : Bool)
    (prior payload : N.Site → ℕ) (test : N.Site → Prop) : ℕ :=
  testedWidth (fun v => boxCost expanded (prior v) (payload v)) test +
  testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test (N.src e)) +
  testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test (N.dst e)) +
  testedWidth (fun i => recordCost expanded (bits i)) (fun i => test (N.attach i))

private theorem aggregate_testedWidth {E : Type*} [Fintype E] (weight : E → ℕ) (addr : E → T) (near : Finset T) :
      testedWidth weight (fun x => addr x ∈ near) = ∑ o ∈ near, testedWidth weight (fun x => addr x = o) := by
  classical
  unfold testedWidth
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp

/-- Cost on any set of input tiles is the sum of the separate tile costs,
including all retained boxes and both physical cable ends. -/
theorem localRecords_near (N : Network D P bits) (expanded : Bool) (prior payload : N.Site → ℕ)
    (tile : N.Site → T) (near : Finset T) :
    localRecords N expanded prior payload (fun v => tile v ∈ near) =
      ∑ o ∈ near, localRecords N expanded prior payload (fun v => tile v = o) := by
  classical
  simp only [localRecords, sum_add_distrib]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (aggregate_testedWidth _ tile near) (aggregate_testedWidth _ (fun e => tile (N.src e)) near))
    (aggregate_testedWidth _ (fun e => tile (N.dst e)) near))
    (aggregate_testedWidth _ (fun i => tile (N.attach i)) near)

/-- Passing from a parent cable to its `J` ordered bands charges its widths
exactly once, even when the table materializes records for empty bands. -/
theorem bands_localRecords {J : Type} [Fintype J] [Nonempty J] (N : Network D P bits)
    (label : ∀ e : N.Edge, Fin (N.width e) → J) (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    localRecords (N.bands label) expanded prior payload test ≤
      Fintype.card J * localRecords N expanded prior payload test := by
  classical
  let C := Fintype.card J
  have hC : 1 ≤ C := Fintype.card_pos
  have he (get : N.Edge → N.Site) :
      (∑ eb : N.Edge × J, if test (get eb.1) then recordCost expanded ((N.bands label).width eb) else 0) ≤
        C * testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test (get e)) := by
    rw [Fintype.sum_prod_type, testedWidth, mul_sum]
    apply sum_le_sum
    intro e _
    by_cases ht : test (get e)
    · simp only [ht,ite_true]
      cases expanded with
      | false => simp [recordCost,C]
      | true =>
        simp only [recordCost, ite_true, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
          mul_one, N.sum_bands_width label e, mul_add]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hC) C
    · simp [ht]
  let boxes := testedWidth (fun v => boxCost expanded (prior v) (payload v)) test
  let ports := testedWidth (fun i => recordCost expanded (bits i)) (fun i => test (N.attach i))
  have hbox := Nat.le_mul_of_pos_left boxes hC
  have hport := Nat.le_mul_of_pos_left ports hC
  have hs := he N.src
  have hd := he N.dst
  change boxes + _ + _ + ports ≤ C * (boxes + _ + _ + ports)
  simp only [mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hbox hs) hd) hport

/-- All public box and cable-end records introduced by one fixed profile. -/
noncomputable def profileDescriptorBound {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m) :=
  Fintype.card ((e.profile 0 (fun _ => 0)).Site) +
    2 * Fintype.card ((e.profile 0 (fun _ => 0)).Edge)

/-- Local factor uses implicit at the banks. The same profile table is used
once per occurrence in its term subsequence. -/
def bankUses {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    (e.profile j p).Site → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr ⟨i,_⟩) => p i

/-- Uniform bound on expanded individual bank uses at one seed. -/
theorem sum_bankUses_le {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)
    (j : ℕ) (q : Fin e.count → ℕ) (hq : ∑ i, q i = j) :
    ∑ v, bankUses e j q v ≤ j * ∑ i, Fintype.card (e.net i).Site := by
  change (∑ v : Unit ⊕ ((Fin D × Bool) ⊕ (Σ i, (e.net i).Site)), bankUses e j q v) ≤ _
  rw [Fintype.sum_sum_type (fun v : Unit ⊕ ((Fin D × Bool) ⊕ (Σ i, (e.net i).Site)) => bankUses e j q v),
    Fintype.sum_sum_type (fun v : (Fin D × Bool) ⊕ (Σ i, (e.net i).Site) =>
    bankUses e j q (.inr v)), Fintype.sum_sigma]
  simp only [bankUses, sum_const_zero, zero_add, sum_const, card_univ, nsmul_eq_mul, mul_sum]
  exact sum_le_sum fun i _ => (Nat.mul_le_mul_left _ ((single_le_sum (f := q) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans_eq hq)).trans_eq (Nat.mul_comm _ _)

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCombiningConcentration
section
/-!
# Concentration of the sorted and sewn output

Interval subdivision preserves each bin's bit count. One chosen direction
at each seed supplies enough actual bits to pay for that seed's hooks and
new cables. The tile count below includes exactly the positive-length
charged edges in the specified midpoint tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch SeedIntervals
open scoped BigOperators Classical

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

omit [Field K] [Fintype A] in
/-- The widths of all active interval bands at a bin sum to its original population. -/
theorem bandAddressWidth (addr : p.layout.Edge → A)
    (haddr : ∀ c a, bin c = some a → addr c = a) (a : A) :
    addressWidth (layout p.layout bin perm m).width (fun c => (bin c.1).isSome = true)
      (fun c => addr c.1) a = count p.layout bin a := by
  unfold addressWidth testedWidth
  rw [count_eq_sum]
  refine (Fintype.sum_prod_type (fun c : p.layout.Edge × Band D =>
    @ite ℕ ((bin c.1).isSome = true ∧ addr c.1 = a) (Classical.propDecidable _)
      ((layout p.layout bin perm m).width c) 0)).trans ?_
  apply Finset.sum_congr rfl
  intro c _
  have he : ((bin c).isSome = true ∧ addr c = a) ↔ bin c = some a := by
    cases hb : bin c with
    | none => simp
    | some a' => simp [haddr c a' hb]
  by_cases hc : bin c = some a
  · simpa [hc, haddr c a hc] using p.layout.sum_bands_width (label p.layout bin perm m) c
  · simp [he, hc]

omit [Field K] [Fintype A] in
/-- The first direction supplies at least one input bit per block whenever
the one-copy width is positive. -/
theorem blocks_le_donor (hm : 0 < m) (a : A) :
    blocks p.layout bin perm m a ≤ count p.layout bin (perm 0 a) := by
  have h := take_le p.layout bin perm m (perm 0 a) 0
  simp only [take, Equiv.symm_apply_apply, common] at h
  exact (Nat.le_mul_of_pos_right _ hm).trans (h.trans (Nat.div_le_self ..))

variable {I : Type*} [Fintype I] {Q : Type*} [PseudoMetricSpace Q]
variable (e : PaidIdentity K D m) (positive : p.layout.Edge → Bool)

/-- The actual sewn layout independently of its local coefficient entries. -/
noncomputable abbrev physical (q : Counts e p bin perm) :=
  sewnProfile e (blocks p.layout bin perm m) (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) q

/-- Quotient placement of retained old sites and inserted profile sites. -/
noncomputable def Placement.postSites (g : Placement (m := m) p bin perm I Q)
    (q : Counts e p bin perm) : (physical p bin perm e positive q).Site → Q :=
  let t := partition p.layout bin perm m
  let G := seedNetwork e _ (p := pieces (m := m) p bin perm) t (bundle p.layout bin perm m positive) q
  Sum.elim g.old (t.parallelSites G (fun a v => g.project a ((g.chart a).atSite ((G a).position v))))

/-- Designated output cables, including the hooks and selectors. -/
noncomputable def postMask (q : Counts e p bin perm) : (physical p bin perm e positive q).Edge → Bool :=
  profileCharges (layout p.layout bin perm m) (partition p.layout bin perm m).selected _
    (fun c => (bin c.1).isSome)

/-- The cost used in the length estimate is on the same edges, with the same
quotient placements and charge mask used in the concentration estimate. -/
theorem result_eq_chargedLength (g : Placement (m := m) p bin perm I Q) (q : Counts e p bin perm) :
    g.result e p bin perm positive q = chargedLength (physical p bin perm e positive q)
      (g.postSites p bin perm e positive q) (postMask p bin perm e positive q) := rfl

/-- Only positive-length charged segments contribute to an output midpoint tile. -/
def Placement.inTile {T : Type*} (g : Placement (m := m) p bin perm I Q)
    (q : Counts e p bin perm) (tile : (physical p bin perm e positive q).Edge → T)
    (o : T) (c : (physical p bin perm e positive q).Edge) : Prop :=
  let N := physical p bin perm e positive q
  let place := g.postSites p bin perm e positive q
  postMask p bin perm e positive q c = true ∧
    place (N.src c) ≠ place (N.dst c) ∧ tile c = o

variable {T B : Type} [Fintype T] [Fintype B]

/-- The second line of (6.3) for the concrete sorted-interval output, using
the measured support of retained midpoints, hooks and new profile segments.
All population and donor-width estimates come from the actual pool allocation. -/
theorem normalized_concentration (p : Pack D P bits K) (bin : p.layout.Edge → Option (T × B))
    (perm : Fin D → Equiv.Perm (T × B)) (e : PaidIdentity K D m) (hm : 0 < m)
    (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I Q)
    (q : Counts e p bin perm) (tile : (physical p bin perm e positive q).Edge → T)
    (addr : p.layout.Edge → T × B) (haddr : ∀ c a, bin c = some a → addr c = a)
    (near : T → Finset (T × B))
    (hretain : ∀ o (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}),
      g.inTile p bin perm e positive q tile o (.inr (.inl c)) → addr c.val.1 ∈ near o)
    (hhook : ∀ o a k, g.inTile p bin perm e positive q tile o
      (.inl ((partition p.layout bin perm m).includePort a k)) → perm 0 a ∈ near o)
    (hnew : ∀ o a x, g.inTile p bin perm e positive q tile o (.inr (.inr ⟨a,x⟩)) → perm 0 a ∈ near o)
    (fanIn fanOut : ℕ) (hIn : ∀ o, (near o).card ≤ fanIn)
    (hOut : ∀ a, (Finset.univ.filter fun o => a ∈ near o).card ≤ fanOut)
    (mean : T × B → ℝ) {copies W err : ℝ} (hk : 0 < copies)
    (hmean : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy mean) ≤ W)
    (hdev : Real.sqrt (Fintype.card T) *
      Real.sqrt (binEnergy fun a => count p.layout bin a / copies - mean a) ≤ err) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy (fun o =>
      testedWidth (physical p bin perm e positive q).width (g.inTile p bin perm e positive q tile o) / copies)) ≤
      ((1 + profileWidthBound e : ℕ) : ℝ) * Real.sqrt ((fanIn : ℝ) * fanOut) * (W + err) := by
  let n := layout p.layout bin perm m
  let active := fun c : n.Edge => (bin c.1).isSome = true
  let label := fun c : n.Edge => addr c.1
  have hcount (a) : addressWidth (pieces (m := m) p bin perm).layout.width active label a = count p.layout bin a :=
    bandAddressWidth (m := m) p bin perm addr haddr a
  apply sewnProfile_concentration e _ (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) q active label
    (perm 0) near (g.inTile p bin perm e positive q tile)
    (fun o c hc => ⟨hc.1, hretain o c hc⟩) hhook hnew _ fanIn fanOut hIn hOut mean hk hmean
  · simpa only [hcount] using hdev
  · intro a; rw [hcount]; exact blocks_le_donor p bin perm hm a

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPackMotions
section
/-!
# Choosing whole-pack motions from actual sorted bin populations

The chosen motion for a pack acts jointly on all of its cables. Tags of
different input packs remain independent until their disjoint union is
formed. Its integer bin population is exactly the sum of the individual
moved populations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch SeedIntervals Packing
open scoped BigOperators Classical

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) {A M : Type} [Fintype M]
variable (movedBin : ∀ i, M → (input i).layout.Edge → Option A)

/-- The bin of a cable in the moved disjoint union; its copy tag determines
which of the selected whole-pack motions acts on it. -/
def jointBin (ω : Fin copies → M) : (parallelPacks input).layout.Edge → Option A :=
  fun c => movedBin c.1 (ω c.1) c.2

omit [Fintype M] in
/-- Populations of the moved copies add exactly before matching. -/
theorem joint_count (ω : Fin copies → M) (a : A) :
    count (parallelPacks input).layout (jointBin input movedBin ω) a =
      ∑ i, count (input i).layout (movedBin i (ω i)) a := by
  simp only [count_eq_sum]
  exact Fintype.sum_sigma (fun z : Σ i, (input i).layout.Edge =>
    if movedBin z.1 (ω z.1) z.2 = some a then (input z.1).layout.width z.2 else 0)

/-- The bin mean in (6.2), as the average of the expected actual cable counts. -/
noncomputable def binMean (prob : Fin copies → M → ℝ) (a : A) : ℝ :=
  (∑ i, motionMean prob (fun l m b => (count (input l).layout (movedBin l m) b : ℝ)) i a) / copies

/-- Actual independent whole-pack motions can achieve (6.2) on the disjoint
union's sorted-bin populations. No independence within a pack is required. -/
theorem choose_motions [NeZero copies] [Fintype A] (prob : Fin copies → M → ℝ)
    (hpos : ∀ i m, 0 ≤ prob i m) (hprob : ∀ i, ∑ m, prob i m = 1)
    {tiles radius : ℝ} (ht : 0 ≤ tiles) (hr : 0 ≤ radius)
    (hbound : ∀ i m, tiles * binEnergy (fun a => (count (input i).layout (movedBin i m) a : ℝ)) ≤ radius^2) :
    ∃ ω : Fin copies → M, Real.sqrt tiles *
      Real.sqrt (binEnergy (fun a => count (parallelPacks input).layout (jointBin input movedBin ω) a / copies -
        binMean input movedBin prob a)) ≤ radius / Real.sqrt copies := by
  obtain ⟨ω,hω⟩ := exists_concentrated_motions prob hpos hprob
    (fun i m a => (count (input i).layout (movedBin i m) a : ℝ)) ht hr hbound
  refine ⟨ω, ?_⟩
  simp only [binMean, joint_count, Nat.cast_sum, Fintype.card_fin] at *
  exact hω

variable {Q : Type*} [PseudoMetricSpace Q]

omit [Fintype M] in
/-- Length in the moved disjoint union is the sum of the individual moved
charged lengths. -/
theorem joint_length (ω : Fin copies → M) (place : ∀ i, M → (input i).layout.Site → Q) :
    chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
      (fun c => (jointBin input movedBin ω c).isSome) =
      ∑ i, chargedLength (input i).layout (place i (ω i)) (fun c => (movedBin i (ω i) c).isSome) := by
  unfold chargedLength
  exact Fintype.sum_sigma (fun c : Σ i, (input i).layout.Edge =>
    if (movedBin c.1 (ω c.1) c.2).isSome then ((input c.1).layout.width c.2 : ℝ) *
      dist (place c.1 (ω c.1) ((input c.1).layout.src c.2)) (place c.1 (ω c.1) ((input c.1).layout.dst c.2))
    else 0)

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPackMotionMean
section
/-!
# The finite-motion law on the actual charged cables

The bin mean used to choose whole-pack motions equals the weighted sum of the
marginal laws of the original charged cables. Uncharged cables stay in the
network and contribute zero to all bin counts. A single motion acts on every
cable of a given pack; the identity uses linearity of the finite sums.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch SeedIntervals Packing
open scoped BigOperators Classical

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) {A M : Type} [Fintype M]
variable (charged : ∀ i, (input i).layout.Edge → Bool)
variable (movedBin : ∀ i, M → (input i).layout.Edge → Option A)
variable (prob : Fin copies → M → ℝ)

/-- Charged input cables, tagged by the pack which moves them together. -/
abbrev Active := Σ i : Fin copies, {e : (input i).layout.Edge // charged i e = true}

/-- An active cable's actual bit width divided by the number of packs. -/
noncomputable def normalizedWidth (w : Active input charged) : ℝ :=
  ((input w.1).layout.width w.2.val : ℝ) / copies

/-- Marginal probability of one actual moved cable arriving in an address. -/
noncomputable def finiteWireLaw (w : Active input charged) (a : A) : ℝ :=
  ∑ m, if movedBin w.1 m w.2.val = some a then prob w.1 m else 0

private theorem sum_active {E R : Type*} [Fintype E] [AddCommMonoid R] (tag : E → Bool) (f : E → R)
    (hf : ∀ e, tag e ≠ true → f e = 0) :
    (∑ e, f e) = ∑ e : {e : E // tag e = true}, f e.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (p := fun e => tag e = true) f]
  have h : (∑ e : {e : E // ¬ tag e = true}, f e.val) = 0 :=
    Finset.sum_eq_zero fun e _ => hf e.val e.property
  rw [h, add_zero]

private theorem wire_mean (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (i : Fin copies) (a : A) :
    motionMean prob (fun l m b => (count (input l).layout (movedBin l m) b : ℝ)) i a =
      ∑ e : {e : (input i).layout.Edge // charged i e = true},
        ((input i).layout.width e.val : ℝ) * finiteWireLaw input charged movedBin prob ⟨i,e⟩ a := by
  unfold motionMean
  simp only [count_eq_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  let f := fun e : (input i).layout.Edge => ∑ m, prob i m *
    (if movedBin i m e = some a then ((input i).layout.width e : ℝ) else 0)
  change ∑ e, f e = _
  rw [sum_active (charged i) f]
  · apply Finset.sum_congr rfl
    intro e _
    change (∑ m, prob i m * (if movedBin i m e.val = some a then _ else 0)) = _
    rw [finiteWireLaw, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    by_cases he : movedBin i m e.val = some a <;> simp [he, mul_comm]
  · intro e h
    apply Finset.sum_eq_zero
    intro m _
    have hn : movedBin i m e ≠ some a := by
      intro hsome
      apply h
      rw [← hmask i m e, hsome]
      rfl
    simp [hn]

/-- The actual mean of moved sorted bin populations is the sum of the normalized single-wire laws. -/
theorem binMean_eq_binCounts (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e) :
    binMean input movedBin prob =
      binCounts (normalizedWidth input charged) (finiteWireLaw input charged movedBin prob) := by
  funext a
  rw [binMean, Finset.sum_div, binCounts, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [wire_mean input charged movedBin prob hmask, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  unfold normalizedWidth
  ring

/-- If a marginal probability is nonzero, at least one motion actually put that cable in the bin. -/
theorem finiteWireLaw_support (w : Active input charged) (a : A)
    (hw : finiteWireLaw input charged movedBin prob w a ≠ 0) :
    ∃ m, movedBin w.1 m w.2.val = some a := by
  by_contra! h
  apply hw
  simp [finiteWireLaw, h]

/-- The true marginal wire laws are probabilities when each active wire is assigned to a bin. -/
theorem finiteWireLaw_sum [Fintype A] (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (hp : ∀ i, ∑ m, prob i m = 1) (w : Active input charged) :
    ∑ a, finiteWireLaw input charged movedBin prob w a = 1 := by
  unfold finiteWireLaw
  rw [Finset.sum_comm, ← hp w.1]
  apply Finset.sum_congr rfl
  intro m _
  have hm : (movedBin w.1 m w.2.val).isSome = true := (hmask _ _ _).trans w.2.property
  cases h : movedBin w.1 m w.2.val with
  | none => simp [h] at hm
  | some b => simp

variable {Q : Type*} [PseudoMetricSpace Q]
variable (place : ∀ i, M → (input i).layout.Site → Q)

omit [Fintype M] in
/-- Normalized charged length of the actual moved union is the sum over the original tagged
cables of their normalized widths times their motion-invariant lengths. -/
theorem normalized_joint_length (ω : Fin copies → M) (wireLength : Active input charged → ℝ)
    (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (hmove : ∀ (w : Active input charged) m, dist (place w.1 m ((input w.1).layout.src w.2.val))
      (place w.1 m ((input w.1).layout.dst w.2.val)) = wireLength w) :
    chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun c => (jointBin input movedBin ω c).isSome) / copies =
      ∑ w : Active input charged, normalizedWidth input charged w * wireLength w := by
  rw [joint_length input movedBin, Finset.sum_div, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  unfold chargedLength
  simp_rw [hmask]
  let f := fun e : (input i).layout.Edge => if charged i e then
    ((input i).layout.width e : ℝ) * dist (place i (ω i) ((input i).layout.src e))
      (place i (ω i) ((input i).layout.dst e)) else 0
  change (∑ e, f e) / copies = _
  rw [sum_active (charged i) f (fun e h => by simp [f,h]), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  simp only [f, e.property, ite_true]
  rw [hmove ⟨i,e⟩ (ω i)]
  unfold normalizedWidth
  ring

/-- The first half-mean inequality of (6.3) for the actual input union, proved from the finite
law's single-wire variation estimates and the ideal wire laws' symmetry and length support. -/
theorem half_binMean [NeZero D] [Fintype A] (ω : Fin copies → M) (perm : Fin D → Equiv.Perm A)
    (length : A → ℝ) (wireLength : Active input charged → ℝ) (ideal : Active input charged → A → ℝ)
    (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (hmove : ∀ (w : Active input charged) m, dist (place w.1 m ((input w.1).layout.src w.2.val))
      (place w.1 m ((input w.1).layout.dst w.2.val)) = wireLength w)
    (hwire : ∀ w, 0 ≤ wireLength w) (hbin : ∀ a, 0 ≤ length a)
    (hlen : ∀ j a, length (perm j a) = length a)
    (htag : ∀ (w : Active input charged) m a, movedBin w.1 m w.2.val = some a → length a = wireLength w)
    (hprob : ∀ w, ∑ a, ideal w a = 1)
    (hsupp : ∀ w a, ideal w a ≠ 0 → length a = wireLength w)
    (hinv : ∀ w j a, ideal w (perm j a) = ideal w a)
    (hclose : ∀ w, ∑ a, |finiteWireLaw input charged movedBin prob w a - ideal w a| ≤ 1 / (2 * D)) :
    (chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun c => (jointBin input movedBin ω c).isSome) / copies) / 2 ≤
      matchedLength perm length (binMean input movedBin prob) := by
  rw [normalized_joint_length input charged movedBin place ω wireLength hmask hmove,
    binMean_eq_binCounts input charged movedBin prob hmask]
  apply half_mean_length_of_wire_mixing perm (normalizedWidth input charged) wireLength length
    (finiteWireLaw input charged movedBin prob) ideal (fun w => by unfold normalizedWidth; positivity)
    hwire hbin hlen hprob _ hsupp hinv
  · simpa only [Fintype.card_fin] using hclose
  · intro w a h
    obtain ⟨m,hm⟩ := finiteWireLaw_support input charged movedBin prob w a h
    exact htag w m a hm

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPackMotionMeanMeasure
section
/-!
# Deck-uniform ideal bin probabilities in the moved pack

The ideal single-wire law samples a configuration from its continuous
position/direction law and a destination tile uniformly. Its normalization
uses the measurable partition into the actual relative configuration bins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch Packing MeasureTheory Set
open scoped BigOperators Classical

variable {X : Type*} {B T : Type} [MeasurableSpace X] [Fintype B] [Fintype T]

/-- Ideal probability of a destination tile and a relative bin under the continuous
configuration measure and the independent uniform final deck translation. -/
noncomputable def tileBinLaw (μ : Measure X) (code : X → B) (a : T × B) : ℝ :=
  μ.real (code ⁻¹' {a.2}) / Fintype.card T

/-- All actual relative bins and tiles account for one unit of ideal mass. -/
theorem tileBinLaw_sum [Nonempty T] (μ : Measure X) [IsProbabilityMeasure μ]
    (code : X → B) (hm : ∀ b, MeasurableSet (code ⁻¹' {b})) :
    ∑ a : T × B, tileBinLaw μ code a = 1 := by
  rw [Fintype.sum_prod_type]
  have h : (∑ b, μ.real (code ⁻¹' {b})) = 1 := by
    simpa using (sum_measureReal_preimage_singleton (μ := μ) Finset.univ (f := code) (fun b _ => hm b))
  simp only [tileBinLaw, ← Finset.sum_div, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hT : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit [Fintype B] in
/-- A nonzero ideal bin mass has a configuration carrying that address. -/
theorem tileBinLaw_support (μ : Measure X) (code : X → B) (a : T × B) :
    tileBinLaw μ code a ≠ 0 → ∃ x, code x = a.2 := by
  intro h
  by_contra! he
  have hem : code ⁻¹' {a.2} = ∅ := by ext x; simp [he x]
  simp [tileBinLaw,hem] at h

variable {D copies : ℕ} [NeZero D] {P : Type} {bits : P → ℕ} {K : Type*} {M : Type} [Fintype M]
variable (input : Fin copies → Pack D P bits K)
variable (charged : ∀ i, (input i).layout.Edge → Bool)
variable (movedBin : ∀ i, M → (input i).layout.Edge → Option (T × B))
variable (prob : Fin copies → M → ℝ)
variable {Q : Type*} [PseudoMetricSpace Q] (place : ∀ i, M → (input i).layout.Site → Q)

/-- Applying continuous configuration-bin estimates and uniform deck translation to the actual
pack counts proves the required half-length bound. The length labels and signed-permutation
invariance concern the individual geometric bins, before aggregation into any pack mean. -/
theorem half_binMean_of_measure [Nonempty T] (ω : Fin copies → M) (perm : Fin D → Equiv.Perm (T × B))
    (length : T × B → ℝ) (wireLength : Active input charged → ℝ)
    (μ : Active input charged → Measure X) [∀ w, IsProbabilityMeasure (μ w)]
    (code : Active input charged → X → B)
    (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (hmove : ∀ (w : Active input charged) m, dist (place w.1 m ((input w.1).layout.src w.2.val))
      (place w.1 m ((input w.1).layout.dst w.2.val)) = wireLength w)
    (hbin : ∀ a, 0 ≤ length a) (hlen : ∀ j a, length (perm j a) = length a)
    (htag : ∀ (w : Active input charged) m a, movedBin w.1 m w.2.val = some a → length a = wireLength w)
    (hm : ∀ w b, MeasurableSet ((code w) ⁻¹' {b}))
    (hgeom : ∀ w t x, length (t, code w x) = wireLength w)
    (hinv : ∀ w j a, μ w ((code w) ⁻¹' {(perm j a).2}) = μ w ((code w) ⁻¹' {a.2}))
    (hclose : ∀ w, ∑ a, |finiteWireLaw input charged movedBin prob w a - tileBinLaw (μ w) (code w) a|
      ≤ 1 / (2 * D)) :
    (chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun c => (jointBin input movedBin ω c).isSome) / copies) / 2 ≤
      matchedLength perm length (binMean input movedBin prob) := by
  apply half_binMean input charged movedBin prob place ω perm length wireLength
    (fun w => tileBinLaw (μ w) (code w)) hmask hmove _ hbin hlen htag _ _ _ hclose
  · intro w
    rw [← hmove w (ω w.1)]
    exact dist_nonneg
  · intro w
    exact tileBinLaw_sum (μ w) (code w) (hm w)
  · intro w a h
    obtain ⟨x,hx⟩ := tileBinLaw_support (μ w) (code w) a h
    rw [← hgeom w a.1 x, hx]
  · intro w j a
    exact congrArg (fun mass => ENNReal.toReal mass / Fintype.card T) (hinv w j a)

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochProfileRecords
section
/-! # Descriptor and expanded costs of a seed's histogram network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K]

/-- Per-block bound for internal widths and individual table uses, including
the selector word and its histogram checks. -/
noncomputable def profilePayloadBound (e : PaidIdentity K D m) : ℕ :=
  2 * profileWidthBound e + ∑ i, Fintype.card (e.net i).Site

private theorem sum_recordCost {E : Type*} [Fintype E] (exp : Bool) (v : E → ℕ) :
    ∑ i, recordCost exp (v i) = Fintype.card E + if exp then ∑ i, v i else 0 := by
  cases exp <;> simp [recordCost, sum_add_distrib]

/-- Total number of internal descriptors and expanded costs of one actual seed
profile. External hooks will be charged to the old cable ends separately. -/
theorem seed_internal_records_le (e : PaidIdentity K D m) (exp : Bool) (j : ℕ)
    (q : Fin e.count → ℕ) (hq : ∑ i, q i = j) :
    (∑ v, recordCost exp (bankUses e j q v)) +
      2 * (∑ c, recordCost exp ((e.profile j q).width c)) ≤
    profileDescriptorBound e + (if exp then profilePayloadBound e * j else 0) := by
  rw [sum_recordCost, sum_recordCost]
  have he : (∑ c, (e.profile j q).width c) ≤ j * profileWidthBound e := by
    have ht (u : Fin D × Bool) : ‖antipodalPosition u‖ ≤ 1 := by rcases u with ⟨i,b⟩; cases b <;> simp [antipodalPosition]
    have hw := Profile.totalWidth e.net antipodalPosition ht j q hq
    change (∑ c, (Profile.network e.net antipodalPosition ht j q).width c) ≤ _
    rw [hw]
    have hqle (i : Fin e.count) : q i ≤ j :=
      (single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hq
    have hbank : (∑ i, q i * ∑ c, (e.net i).width c) ≤ j * ∑ i, ∑ c, (e.net i).width c := by
      rw [mul_sum]; exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hqle i)
    unfold profileWidthBound
    nlinarith only [hbank,Nat.zero_le (j*(2*D*m))]
  have hcardS : Fintype.card (e.profile j q).Site = Fintype.card (e.profile 0 (fun _ => 0)).Site := rfl
  have hcardE : Fintype.card (e.profile j q).Edge = Fintype.card (e.profile 0 (fun _ => 0)).Edge := rfl
  rw [hcardS,hcardE]
  cases exp with
  | false => simp [profileDescriptorBound]
  | true =>
    simp only [ite_true, profileDescriptorBound, profilePayloadBound]
    linarith only [he, sum_bankUses_le e j q hq]

/-- The retained old end of an inserted hook. -/
noncomputable def oldHookSite {P : Type*} {bits : P → ℕ} (N : Network D P bits) (S : Finset N.Edge)
    (k : N.CutPorts S) : N.Site := (N.cut S).attach (.inr k)

/-- Cost of all retained or exposed old ends at the given site test. -/
noncomputable def endRecords {P : Type*} {bits : P → ℕ} (N : Network D P bits) (exp : Bool)
    (test : N.Site → Prop) : ℕ :=
  testedWidth (fun c => recordCost exp (N.width c)) (fun c => test (N.src c)) +
  testedWidth (fun c => recordCost exp (N.width c)) (fun c => test (N.dst c))

/-- The old ends exposed as hooks form a subset of the old end records. -/
theorem hook_records_le {P : Type*} {bits : P → ℕ} (N : Network D P bits) (S : Finset N.Edge)
    (exp : Bool) (test : N.Site → Prop) :
    (∑ k : N.CutPorts S, if test (oldHookSite N S k) then recordCost exp (N.cutWidths S k) else 0) ≤
      endRecords N exp test := by
  classical
  have side (f : N.Edge → ℕ) : (∑ e : ↥S, f e.val) ≤ ∑ e, f e := by
    rw [Finset.sum_coe_sort]
    exact sum_le_sum_of_subset (subset_univ _)
  rw [Fintype.sum_sum_type (fun k : ↥S ⊕ ↥S =>
    if test (oldHookSite N S k) then recordCost exp (N.cutWidths S k) else 0)]
  exact Nat.add_le_add (side (fun c => if test (N.src c) then recordCost exp (N.width c) else 0))
    (side (fun c => if test (N.dst c) then recordCost exp (N.width c) else 0))

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridCells
section
/-! # Public Cayley cells for the private routes of Proposition 7.2

A cell and a generator index determine each channel and its two endpoints, whether or
not a private route uses the channel. Packing uses the private hop directions and their
congestion bound. The local record count charges both ends separately, including loops.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {G J : Type} [Group G] [Fintype G] [Fintype J]
variable (cell : N.Site → G) (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (step : J → G) (H : ℕ)

/-- The directed cable numbered `(g,j)` runs from `g` to `g * step j`. -/
noncomputable abbrev cayleyGrid : Network D P bits :=
  (N.cellNetwork cell position).uniformGrid (fun q : G × J => q.1) (fun q => q.1 * step q.2) H

/-- Load counted at a cell's source ends on the distinct-cell wires. -/
noncomputable def crossingLoad (g : G) : ℕ :=
  ∑ e : N.CrossingEdge cell, if cell (N.src e.val) = g then N.width e.val else 0

/-- Choose a neighbor label privately for each crossing hop. A bound on the outgoing
width at a cell bounds the load of every one of its directed cables. -/
noncomputable def cayleyPacking
    (neighbor : ∀ e : N.CrossingEdge cell, ∃ j, cell (N.src e.val) * step j = cell (N.dst e.val))
    (congestion : ∀ g, N.crossingLoad cell g ≤ H) :
    (N.cellNetwork cell position).ChannelPacking (fun q : G × J => q.1)
      (fun q => q.1 * step q.2) H := by
  let ch (e : N.CrossingEdge cell) : G × J := (cell (N.src e.val), (neighbor e).choose)
  refine ⟨ch, fun _ => rfl, fun e => (neighbor e).choose_spec, fun q => ?_⟩
  have hsum : (∑ e : {e : N.CrossingEdge cell // ch e = q}, N.width e.val.val) =
      ∑ e : N.CrossingEdge cell, if ch e = q then N.width e.val else 0 := by
    rw [← sum_filter, sum_subtype (p := fun e => ch e = q) _ (fun _ => by simp)]
  apply le_trans (b := ∑ e : {e : N.CrossingEdge cell // ch e = q}, N.width e.val.val)
  · exact (sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ => rfl).le
  rw [hsum]
  apply le_trans _ (congestion q.1)
  apply sum_le_sum
  intro e _
  by_cases he : ch e = q
  · simp [he, show cell (N.src e.val) = q.1 from congrArg Prod.fst he]
  · simp [he]

/-- The cell boxes and all public neighbor cables together compute the original fine
network on the same external input. -/
theorem value_cayleyGrid {R : Type*} [CommSemiring R] (table : N.Tables R) (x : Ports bits)
    (neighbor : ∀ e : N.CrossingEdge cell, ∃ j, cell (N.src e.val) * step j = cell (N.dst e.val))
    (congestion : ∀ g, N.crossingLoad cell g ≤ H) :
    (N.cayleyGrid cell position step H).value
      ((N.cayleyPacking cell position step H neighbor congestion).tables
        (N.cellTables cell position table)) x = N.value table x :=
  ((N.cayleyPacking cell position step H neighbor congestion).value_uniformGrid _ x).trans
    (N.value_cellNetwork cell position table x)

/-- Subdivide the original routes, retain same-cell hops in their boxes, and pack the
remaining wires into the public grid. The output tensor is unchanged for every input. -/
theorem exists_grid_of_routes {R : Type*} [CommSemiring R] (table : N.Tables R)
    (routes : N.WireRoutes) (cells : (N.subdivide routes).Site → G)
    (neighbor : ∀ e : (N.subdivide routes).CrossingEdge cells,
      ∃ j, cells ((N.subdivide routes).src e.val) * step j = cells ((N.subdivide routes).dst e.val))
    (congestion : ∀ g, (N.subdivide routes).crossingLoad cells g ≤ H) :
    ∃ table' : ((N.subdivide routes).cayleyGrid cells position step H).Tables R,
      ∀ x, ((N.subdivide routes).cayleyGrid cells position step H).value table' x = N.value table x :=
  ⟨_, fun x => ((N.subdivide routes).value_cayleyGrid cells position step H
    (N.subdivideTables routes table) x neighbor congestion).trans (N.value_subdivide routes table x)⟩

/-- Exact descriptor count at any public grid cell. In expanded mode, a cable record
also charges all its bits. Each generator has one initial and one final end at the cell. -/
theorem cayleyGrid_records [Fintype P] (expanded : Bool) (prior payload : G → ℕ) (g : G) :
    localRecords (N.cayleyGrid cell position step H) expanded prior payload (· = g) =
      boxCost expanded (prior g) (payload g) + 2 * Fintype.card J * recordCost expanded H +
        testedWidth (fun i => recordCost expanded (bits i)) (fun i => cell (N.attach i) = g) := by
  let w := recordCost expanded H
  have src : (∑ q : G × J, if q.1 = g then w else 0) = Fintype.card J * w := by
    rw [Fintype.sum_prod_type_right]
    simp
  have dst : (∑ q : G × J, if q.1 * step q.2 = g then w else 0) = Fintype.card J * w := by
    rw [Fintype.sum_prod_type_right]
    have leg (j : J) : (∑ s : G, if s * step j = g then w else 0) = w := by
      calc
        _ = ∑ s : G, if s = g then w else 0 :=
          Equiv.sum_comp (Equiv.mulRight (step j)) (fun s => if s = g then w else 0)
        _ = _ := by simp
    simp [leg]
  unfold localRecords
  change (∑ i : G, if i = g then boxCost expanded (prior i) (payload i) else 0) +
    (∑ q : G × J, if q.1 = g then w else 0) + (∑ q : G × J, if q.1 * step q.2 = g then w else 0) +
    _ = _
  rw [src, dst]
  simp only [sum_ite_eq', mem_univ, ite_true]
  dsimp only [w]
  ring

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridRepeat
section
/-! # Keeping the bottom bundle on the same public grid

All copies of a cell occupy the same physical box. On each directed host channel the
copy-number slices of one wide cable carry the independent indices of the copies.
External slots remain individually addressable for the original exterior contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Packing BorderVNP.Shortening
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (b : ℕ)

/-- Repeat every cable width in the physical grid while keeping one cable per direction
and cell. External ports carry the original copy labels. -/
abbrev repeatGrid : Network D (Fin b × P) (fun p => bits p.2) where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width e := b * N.width e
  attach p := N.attach p.2
  position := N.position
  in_ball := N.in_ball

/-- Split every physical cable word into its consecutive one-copy words. -/
def repeatWords : (N.repeatGrid b).Assignment ≃ (Fin b → N.Assignment) where
  toFun z i e := Profile.blocks (z e) i
  invFun a e := Profile.blocks.symm (fun i => a i e)
  left_inv z := funext fun e => Profile.blocks.symm_apply_apply (z e)
  right_inv a := by funext i e; exact congrFun (Profile.blocks.apply_symm_apply (fun j => a j e)) i

variable {R : Type*} [CommSemiring R]

/-- The one private box reads its table on each cable slice, multiplying the independent
copy factors. The same private table and slice convention are used throughout the bundle. -/
noncomputable def repeatTables (table : N.Tables R) : (N.repeatGrid b).Tables R :=
  fun v a x => ∏ i : Fin b, table v (fun e => Profile.blocks (a e) i)
    (fun p => x ⟨(i,p.val),p.property⟩)

/-- The contracted repeated box computes the pointwise product on independent external
assignments. No copy's edge assignment is tied to the assignment of any other copy. -/
theorem value_repeatGrid (table : N.Tables R) (x : Ports (fun p : Fin b × P => bits p.2)) :
    (N.repeatGrid b).value (N.repeatTables b table) x =
      ∏ i : Fin b, N.value table (fun p => x (i,p)) := by
  classical
  unfold value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (N.repeatWords b)
  intro z
  change (∏ v : N.Site, ∏ i : Fin b, N.read table (N.repeatWords b z i) (fun p => x (i,p)) v) =
    ∏ i : Fin b, ∏ v : N.Site, N.read table (N.repeatWords b z i) (fun p => x (i,p)) v
  rw [Finset.prod_comm]

/-- In the paper's pack tree the physical bottom grid may replace the disjoint copies
without changing the tensor on its copy-indexed external slots. -/
theorem repeatGrid_tensor_parallel (table : N.Tables R) :
    (Pack.mk (N.repeatGrid b) (N.repeatTables b table)).tensor =
      (parallelPacks (fun _ : Fin b => (⟨N,table⟩ : ValuedPack R D bits))).tensor := by
  funext x
  exact (N.value_repeatGrid b table x).trans
    (parallel_value (fun _ : Fin b => N) (fun _ => table) x).symm

/-- Each local box and its directed neighbor records are charged once. The widths of
internal words are multiplied by `b`, and the external records repeat for every copy. -/
theorem repeatGrid_records [Fintype P] (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    localRecords (N.repeatGrid b) expanded prior payload test =
      testedWidth (fun v => boxCost expanded (prior v) (payload v)) test +
      testedWidth (fun e => recordCost expanded (b * N.width e)) (fun e => test (N.src e)) +
      testedWidth (fun e => recordCost expanded (b * N.width e)) (fun e => test (N.dst e)) +
      b * testedWidth (fun p => recordCost expanded (bits p)) (fun p => test (N.attach p)) := by
  unfold localRecords
  congr 1
  unfold testedWidth
  rw [Fintype.sum_prod_type]
  simp

/-- On the Cayley grid, the exact charge per site is one box, two ends per direction,
and the copy-indexed external records. Every end is a single record of width `b*H`. -/
theorem repeatCayley_records {G J : Type} [Group G] [Fintype G] [Fintype J] [Fintype P]
    (cell : N.Site → G) (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (step : J → G) (H : ℕ) (expanded : Bool) (prior payload : G → ℕ) (g : G) :
    localRecords ((N.cayleyGrid cell position step H).repeatGrid b) expanded prior payload (· = g) =
      boxCost expanded (prior g) (payload g) + 2 * Fintype.card J * recordCost expanded (b * H) +
        b * testedWidth (fun i => recordCost expanded (bits i)) (fun i => cell (N.attach i) = g) := by
  rw [repeatGrid_records]
  have hc := N.cayleyGrid_records cell position step (b*H) expanded prior payload g
  unfold localRecords at hc
  exact congrArg (· + b * _) (Nat.add_right_cancel hc)

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellCapacity
section
/-! # Compact bank size is charged to the actual incident records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)

theorem filter_sum {A : Type*} [Fintype A] (p : A → Prop) (f : A → ℕ) :
    (∑ t : {t // p t}, f t.val) = ∑ t, if p t then f t else 0 := by
  rw [← sum_filter, sum_subtype (p := p) _ (fun _ => by simp) f]

/-- Summing both endpoint widths counts every internal wire twice and every crossing
endpoint once. All attached port widths occur once. -/
theorem incidence_width :
    guessedSize N cell c + suppliedSize N cell c + guessedSize N cell c =
    testedWidth N.width (fun e => cell (N.src e) = c) +
    testedWidth N.width (fun e => cell (N.dst e) = c) +
    testedWidth bits (fun p => cell (N.attach p) = c) := by
  have inside : guessedSize N cell c = ∑ e : N.Edge,
      if cell (N.src e) = c ∧ cell (N.dst e) = c then N.width e else 0 := by
    unfold guessedSize
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro e he
      simp only [Set.mem_range,Subtype.exists,exists_prop,exists_eq_right] at he
      simp [he]
    · intro e
      simp [e.property]
  have crossing : (∑ e : Boundary N cell c, N.width e.val.val) = ∑ e : N.Edge,
      if cell (N.src e) ≠ cell (N.dst e) ∧ (cell (N.src e) = c ∨ cell (N.dst e) = c) then N.width e else 0 := by
    apply Fintype.sum_of_injective (fun e : Boundary N cell c => e.val.val) (Subtype.val_injective.comp Subtype.val_injective)
    · intro e he
      have hn : ¬(cell (N.src e) ≠ cell (N.dst e) ∧ (cell (N.src e) = c ∨ cell (N.dst e) = c)) :=
        fun h => he ⟨⟨⟨e,h.1⟩,h.2⟩,rfl⟩
      simp [hn]
    · intro e
      simp [e.val.property,e.property]
  unfold suppliedSize testedWidth
  simp only [inside,Fintype.sum_sum_type,suppliedWidth,Sum.elim_inl,Sum.elim_inr]
  have portEq := filter_sum (fun p => cell (N.attach p) = c) bits
  rw [crossing,portEq]
  have point (e : N.Edge) :
      (if cell (N.src e) = c ∧ cell (N.dst e) = c then N.width e else 0) +
      (if cell (N.src e) ≠ cell (N.dst e) ∧ (cell (N.src e) = c ∨ cell (N.dst e) = c) then N.width e else 0) +
      (if cell (N.src e) = c ∧ cell (N.dst e) = c then N.width e else 0) =
      (if cell (N.src e) = c then N.width e else 0) + (if cell (N.dst e) = c then N.width e else 0) := by
    by_cases hs : cell (N.src e) = c <;> by_cases hd : cell (N.dst e) = c <;>
      by_cases he : cell (N.src e) = cell (N.dst e) <;> simp_all
  have heq := congrArg (fun f : N.Edge → ℕ => ∑ e, f e) (funext point)
  simp only [sum_add_distrib] at heq
  omega

private theorem mono {A : Type*} [Fintype A] (f : A → ℕ) (p : A → Prop) :
    testedWidth f p ≤ testedWidth (fun x => recordCost true (f x)) p := by
  unfold testedWidth
  apply sum_le_sum
  intro x _
  by_cases h : p x <;> simp [h,recordCost]


/-- All canonical wire and supplied bits fit in the paper's local expanded record count. -/
theorem wireCapacity_le (prior payload : N.Site → ℕ) :
    guessedSize N cell c + suppliedSize N cell c ≤
      localRecords N true prior payload (fun v => cell v = c) := by
  have hs := mono N.width (fun e => cell (N.src e) = c)
  have hd := mono N.width (fun e => cell (N.dst e) = c)
  have hp := mono bits (fun p => cell (N.attach p) = c)
  have he := incidence_width N cell c
  unfold localRecords
  dsimp only
  omega

omit [Fintype P] in
/-- Site staging uses exactly the sum of the required widths on the owning cell. -/
theorem siteSize_eq (aux : N.Site → ℕ) : siteSize N cell c aux = testedWidth aux (fun v => cell v = c) :=
  filter_sum _ _

end Packing.CellAddresses

namespace Packing.CellAddresses

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)

/-- The sum of per-site staging costs in a cell is controlled by the sum of
the original physical charges in that cell. -/
theorem stagedCapacity_le (aux prior payload : N.Site → ℕ) (K : ℕ)
    (stage : ∀ v, aux v ≤ K*localRecords N true prior payload (fun u => u = v)) :
    guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c ≤
      (K+1)*localRecords N true prior payload (fun v => cell v = c) := by
  let sites := univ.filter (fun v : N.Site => cell v = c)
  have cost := localRecords_near N true prior payload id sites
  have same : (fun u : N.Site => id u ∈ sites) = (fun u => cell u = c) := by
    funext u; apply propext; simp [sites]
  rw [same] at cost
  simp only [id_eq] at cost
  have ha : siteSize N cell c aux = ∑ v ∈ sites, aux v := by
    rw [siteSize_eq,testedWidth,←sum_filter]
  have hb := sum_le_sum (s := sites) (fun v _ => stage v)
  rw [← mul_sum,← cost,← ha] at hb
  have hw := wireCapacity_le N cell c prior payload
  rw [Nat.add_mul,one_mul]
  omega

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPowerCopies
section
/-! # Power words in repeated bottom boxes and parallel child packs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Packing Shortening MvPolynomial
open scoped Classical BigOperators

variable {D b c : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]

/-- One slice of the incident words at a repeated public grid box. Hidden
private variables can differ among the copies, so each slice has its own table. -/
def gridSlice {N : Network D P bits} {V : Type*} (i : Fin c) (table : N.Tables V) :
    (N.repeatGrid c).Tables V :=
  fun v z x => table v (fun e => Profile.blocks (z e) i)
    (fun p => x ⟨(i,p.val),p.property⟩)

/-- A public bottom site multiplies all conditioned copy terms in one box. -/
noncomputable def repeatedTags {N : Network D P bits}
    (tags : Fin c → N.Tables (Entry Param Gadget)) : (N.repeatGrid c).Tables (Entry Param Gadget) :=
  fun v z x => ∏ i, gridSlice i (tags i) v z x

omit [Fintype Param] in
/-- The interpreted grouped box contracts exactly as the product of all the
conditioned copies on independent external words. -/
theorem value_repeatedTags {N : Network D P bits} {E : Type*} [CommSemiring E]
    (tags : Fin c → N.Tables (Entry Param Gadget)) (values : Gadget → E)
    (x : Ports (fun p : Fin c × P => bits p.2)) :
    (N.repeatGrid c).value (fun v z y => interpret values (repeatedTags tags v z y)) x =
      ∏ i, N.value (fun v z y => interpret values (tags i v z y)) (fun p => x (i,p)) := by
  unfold Network.value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (N.repeatWords c)
  intro a
  simp only [Network.read, repeatedTags, map_prod, gridSlice, Network.repeatWords]
  exact Finset.prod_comm

namespace PowerWords

/-- Keeping all copy numbers as part of the original batch labels makes
the single, repeated grid site account for each unary word precisely once. -/
noncomputable def repeated {N : Network D P bits}
    (tags : Fin c → N.Tables (Entry Param Gadget))
    (words : ∀ i, PowerWords Team Param Gadget b N (tags i)) :
    PowerWords (Fin c × Team) Param Gadget b (N.repeatGrid c) (repeatedTags tags) where
  site w := (words w.1.1).site (w.1.2, w.2)
  selected v z x w := if repeatedTags tags v z x = 0 then false else
    gridSlice w.1.1 (words w.1.1).selected v z x (w.1.2, w.2)
  located v z x w hb := by
    split at hb
    · contradiction
    · exact (words w.1.1).located v _ _ _ hb
  exact v z x := by
    by_cases hz : repeatedTags tags v z x = 0
    · simp only [hz, ite_true, slotPower_false, Finset.sum_const_zero]
      rfl
    · simp only [hz, ite_false]
      have allp := Finset.prod_ne_zero_iff.mp hz
      rw [repeatedTags, counters_prod (fun i => gridSlice i (tags i) v z x)
        (fun i => allp i (Finset.mem_univ i)), counters_passed]
      change (∑ i, (counters (tags i v _ _)).1) = _
      simp_rw [(words _).exact]
      simp only [PowerSlot, Fintype.sum_prod_type, gridSlice, slotPower]
      rfl

theorem child_sum (i : I) (sel : PowerSlot Team Param b → Bool) :
    (∑ w, slotPower w (sel w)) =
      ∑ w : PowerSlot (I × Team) Param b, slotPower w
        (if w.1.1 = i then sel (w.1.2,w.2) else false) := by
  simp only [PowerSlot, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    rfl
  · intro j _ hji
    simp [hji]
  · simp

/-- Parallel packs use the pair of the child index and its batch as their
new batch label. All seed and initial sites retain their own local tables. -/
noncomputable def parallel {N : I → Network D P bits}
    (tags : ∀ i, (N i).Tables (Entry Param Gadget))
    (words : ∀ i, PowerWords Team Param Gadget b (N i) (tags i)) :
    PowerWords (I × Team) Param Gadget b (Network.parallel N) (Network.parallelTables N tags) where
  site w := ⟨w.1.1, (words w.1.1).site (w.1.2, w.2)⟩
  selected v z x w := if w.1.1 = v.1 then
    Network.parallelTables N (fun i => (words i).selected) v z x (w.1.2, w.2) else false
  located v z x w hb := by
    rcases v with ⟨i,v⟩
    rcases w with ⟨⟨j,t⟩,p,k⟩
    split at hb
    · rename_i hj
      change j = i at hj
      subst j
      exact congrArg (Sigma.mk i) ((words i).located v _ _ (t,p,k) hb)
    · contradiction
  exact v z x := by
    rcases v with ⟨i,v⟩
    change (counters (tags i v _ _)).1 = _
    refine ((words i).exact v _ _).trans ?_
    exact child_sum i (Network.parallelTables N (fun i => (words i).selected) ⟨i,v⟩ z x)

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamProbeWordLift
section
/-! # Appending a high zero bit to a physical RAM operand

Every read/write sort pair uses an extra phase bit in its address ordinal. The
ordinary RAM still has its full address space. Before staging the five sorter
words, a fixed table overwrites each scratch copy of a RAM operand by its exact
zero extension. Both the source and all unrelated stacks are preserved.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP RAMTape SuccessorFields SliceArithmetic.CallClear

variable {K : Type} [DecidableEq K]

/-- Clear the old copy, push its high zero, then prepend the low bits of the unchanged source. -/
def extendWord (src dst tmp : K) : FiniteRoutine K :=
  ((clear dst).followedBy (FiniteRoutine.ofRoutine (Routine.push dst false))).followedBy
    (prependCopy src dst tmp)

/-- Bit-exact zero extension. The width of the RAM word affects only the execution time. -/
theorem extendWord_runs (src dst tmp : K) (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (s : Stacks K) (hs : s tmp = []) :
    (extendWord src dst tmp).Runs ((s dst).length + 5*(s src).length + 4) s
      (Function.update s dst (s src ++ [false])) := by
  let u := Function.update s dst []
  let v := Function.update s dst [false]
  have a := clear_runs dst s
  have b : (FiniteRoutine.ofRoutine (Routine.push dst false)).Runs 1 u v := by
    change (Routine.push dst false).Runs _ _ _
    simpa [u, v, Function.update_idem] using Routine.runs_push dst false u
  have c := prependCopy_runs src dst tmp hsd hst hdt v (by simpa [v, hdt.symm] using hs)
  simpa only [extendWord, u, v, Function.update_of_ne hsd, Function.update_self, Function.update_idem,
    show (s dst).length+1+1+(5*(s src).length+2) = (s dst).length+5*(s src).length+4 by omega] using
      (a.followedBy b).followedBy c

/-- Straight-line table of zero extensions, one per operand. -/
def extendAll {ι : Type} (tmp : K) (src dst : ι → K) : List ι → FiniteRoutine K
  | [] => .ret
  | k :: ks => (extendWord (src k) (dst k) tmp).followedBy (extendAll tmp src dst ks)

end TeamProbeEmit

end BorderVNP
end Computability
end OAI
end
end
