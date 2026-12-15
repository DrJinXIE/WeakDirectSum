module

public import TensorDefs
public import CrossingStatement

@[expose] public section

/-
Jin Xie (@DrJinXIE), 2026. Developed with OpenAI Codex (GPT-6).
Original contributions under the Apache License 2.0.
-/

namespace RankAux
open OMA.S_mo_444412
lemma decomp {a b c : ℕ} (T : Tensor3 a b c) :
    ∃ (u : Fin (rank T) → Fin a → ℂ) (v : Fin (rank T) → Fin b → ℂ)
      (w : Fin (rank T) → Fin c → ℂ), ∀ i j k, T i j k = ∑ l, u l i * v l j * w l k := by
  classical
  let S := {n : ℕ | ∃ (x : Fin n → Fin a → ℂ) (y : Fin n → Fin b → ℂ)
    (z : Fin n → Fin c → ℂ), ∀ i j k, T i j k = ∑ l, x l i * y l j * z l k}
  change sInf S ∈ S
  apply Nat.sInf_mem
  let I := Fin a × Fin b × Fin c
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun l i => if (e l).1 = i then 1 else 0,
    fun l j => if (e l).2.1 = j then 1 else 0, fun l k => if (e l).2.2 = k then
      T (e l).1 (e l).2.1 k else 0, ?_⟩
  intro i j k
  rw [← Equiv.sum_comp e.symm]
  simp [I, Fintype.sum_prod_type, ite_mul, mul_ite]

lemma bound {a b c r : ℕ} (T : Tensor3 a b c)
    (u : Fin r → Fin a → ℂ) (v : Fin r → Fin b → ℂ) (w : Fin r → Fin c → ℂ)
    (h : ∀ i j k, T i j k = ∑ l, u l i * v l j * w l k) : rank T ≤ r :=
  Nat.sInf_le (show r ∈ {n | ∃ (x : Fin n → Fin a → ℂ) (y : Fin n → Fin b → ℂ)
    (z : Fin n → Fin c → ℂ), ∀ i j k, T i j k = ∑ l, x l i * y l j * z l k} from ⟨u,v,w,h⟩)

lemma scale_le {a b c : ℕ} (x : ℂ) (T : Tensor3 a b c) : rank (x • T) ≤ rank T := by
  obtain ⟨u,v,w,h⟩ := decomp T
  apply bound _ (fun l i => x * u l i) v w
  intro i j k
  change x * T i j k = _
  rw [h, Finset.mul_sum]
  simp only [mul_assoc]

lemma rank_add {a b c : ℕ} (X Y : Tensor3 a b c) : rank (X + Y) ≤ rank X + rank Y := by
  obtain ⟨u, v, w, hx⟩ := decomp X
  obtain ⟨u', v', w', hy⟩ := decomp Y
  refine bound (X + Y)
    (Fin.addCases (motive := fun _ => Fin a → ℂ) u u')
    (Fin.addCases (motive := fun _ => Fin b → ℂ) v v')
    (Fin.addCases (motive := fun _ => Fin c → ℂ) w w') ?_
  intro i j k
  simp [Fin.sum_univ_add, hx, hy]

end RankAux
/- ---------- Aggregate ---------- -/
section
/-!
A rank upper bound by simultaneous aggregation and cancellation.
The third mode of the second tensor is shared across all blocks.
-/

namespace Aggregate

open OMA.S_mo_444412 RankAux

noncomputable section

variable {a b c t n h w : ℕ}

def X (x : Fin t → Fin n → Fin a → ℂ) : Tensor3 a n t :=
  fun p i j => x j i p

def Y (U : Fin t → Fin h → Fin b → ℂ) (V : Fin t → Fin h → Fin c → ℂ)
    (α β : Fin n → Fin h) (z : Fin t → Fin n → Fin w → ℂ) : Tensor3 b c w :=
  fun p q k => ∑ j, ∑ i, U j (α i) p * V j (β i) q * z j i k

def join (u : Fin a → ℂ) (v : Fin b → ℂ) : Fin (a + b) → ℂ :=
  Fin.addCases (motive := fun _ => ℂ) u v

def unitVec (i : Fin n) : Fin n → ℂ := fun j => if i = j then 1 else 0

def cp (u : Fin t → Fin n → Fin a → ℂ) (v : Fin t → Fin n → Fin b → ℂ)
    (z : Fin t → Fin n → Fin c → ℂ) : Tensor3 a b c :=
  fun p q k => ∑ j, ∑ i, u j i p * v j i q * z j i k

lemma cp_le (u : Fin t → Fin n → Fin a → ℂ) (v : Fin t → Fin n → Fin b → ℂ)
    (z : Fin t → Fin n → Fin c → ℂ) : rank (cp u v z) ≤ t * n := by
  let e := (Fintype.equivFin (Fin t × Fin n)).symm
  rw [show t * n = Fintype.card (Fin t × Fin n) by simp]
  refine bound _ (fun l => u (e l).1 (e l).2) (fun l => v (e l).1 (e l).2)
    (fun l => z (e l).1 (e l).2) ?_
  intro p q k
  rw [← Equiv.sum_comp e.symm]
  simp [cp, Fintype.sum_prod_type]

lemma sub_le (P Q : Tensor3 a b c) : rank (P - Q) ≤ rank P + rank Q := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ Q]
  exact (rank_add _ _).trans (Nat.add_le_add_left (scale_le _ _) _)

lemma collect_left (α : Fin n → Fin h) (f : Fin h → ℂ) (g : Fin n → ℂ) :
    ∑ l, f l * (∑ i, if α i = l then g i else 0) = ∑ i, f (α i) * g i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

lemma collect_right (α : Fin n → Fin h) (f : Fin h → ℂ) (g : Fin n → ℂ) :
    ∑ l, (∑ i, if α i = l then g i else 0) * f l = ∑ i, g i * f (α i) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

set_option maxHeartbeats 1200000 in
theorem aggregate (x : Fin t → Fin n → Fin a → ℂ)
    (U : Fin t → Fin h → Fin b → ℂ) (V : Fin t → Fin h → Fin c → ℂ)
    (α β : Fin n → Fin h) (z : Fin t → Fin n → Fin w → ℂ) :
    rank (dsum (X x) (Y U V α β z)) ≤ n*t + a*w + n*w + 2*t*h := by
  let u (j : Fin t) (i : Fin n) := join (x j i) (U j (α i))
  let v (j : Fin t) (i : Fin n) := join (unitVec i) (V j (β i))
  let P := cp u v (fun j i => join (unitVec j) (z j i))
  let Q : Tensor3 (a+b) (n+c) (t+w) :=
    cp (fun i k p => ∑ j, u j i p * z j i k)
      (fun i _ => join (unitVec i) 0) (fun _ k => join 0 (unitVec k))
  let R : Tensor3 (a+b) (n+c) (t+w) :=
    cp (fun p _ => join (unitVec p) 0)
      (fun p k => join 0 (fun q => ∑ j, ∑ i, x j i p * V j (β i) q * z j i k))
      (fun _ k => join 0 (unitVec k))
  let S : Tensor3 (a+b) (n+c) (t+w) :=
    cp (fun j l => join 0 (U j l))
      (fun j l q => ∑ i, if α i = l then v j i q else 0)
      (fun j _ => join (unitVec j) 0)
  let T : Tensor3 (a+b) (n+c) (t+w) :=
    cp (fun j l => join (fun p => ∑ i, if β i = l then x j i p else 0) 0)
      (fun j l => join 0 (V j l)) (fun j _ => join (unitVec j) 0)
  have he : dsum (X x) (Y U V α β z) = P - Q - R - S - T := by
    funext p q k
    cases p using Fin.addCases <;> cases q using Fin.addCases <;> cases k using Fin.addCases <;>
      simp [P, Q, R, S, T, cp, dsum, X, Y, u, v, join, unitVec, ite_mul, mul_ite,
        collect_left, collect_right]
  rw [he]
  have p₀ : rank P ≤ t*n := cp_le _ _ _
  have q₀ : rank Q ≤ n*w := cp_le _ _ _
  have r₀ : rank R ≤ a*w := cp_le _ _ _
  have s₀ : rank S ≤ t*h := cp_le _ _ _
  have t₀ : rank T ≤ t*h := cp_le _ _ _
  have h₁ := sub_le P Q
  have h₂ := sub_le (P - Q) R
  have h₃ := sub_le (P - Q - R) S
  have h₄ := sub_le (P - Q - R - S) T
  rw [Nat.mul_comm n t, Nat.mul_assoc 2 t h]
  omega

end
end Aggregate
end

/- ---------- Rectangle ---------- -/
section
/-!
The number of free parameters in a rank decomposition bounds
the number of algebraically independent entries.
-/

namespace Rectangle

open Cardinal OMA.S_mo_444412 RankAux

theorem independent (I : Type) [Fintype I] :
    ∃ y : I → ℂ, AlgebraicIndependent ℚ y := by
  classical
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' ℚ ℂ
  have hn : Nonempty ι := by
    by_contra! h
    have : Algebra.IsAlgebraic ℚ ℂ := hv.isEmpty_iff_isAlgebraic.mp h
    have hl := Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℂ
    rw [mk_complex, max_eq_right (mk_le_aleph0 (α := ℚ))] at hl
    exact aleph0_lt_continuum.not_ge hl
  have hi : Infinite ι := by
    constructor
    intro hf
    have he := hv.lift_cardinalMk_eq_max_lift
    simp only [lift_id, mk_complex] at he
    have hl : (#ℚ ⊔ #ι) ⊔ ℵ₀ ≤ ℵ₀ :=
      sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl
    exact aleph0_lt_continuum.not_ge (he.le.trans hl)
  let f (i : I) := Infinite.natEmbedding ι (Fintype.equivFin I i).val
  have hf : Function.Injective f := by
    intro i j h
    exact (Fintype.equivFin I).injective (Fin.ext ((Infinite.natEmbedding ι).injective h))
  exact ⟨_, hv.1.comp _ hf⟩

theorem rectangle (a n t : ℕ) :
    ∃ x : Fin t → Fin n → Fin a → ℂ,
      a*n*t ≤ (a+n+t)*rank (Aggregate.X x) := by
  classical
  let I := Fin t × Fin n × Fin a
  obtain ⟨y, hy⟩ := independent I
  let x (j : Fin t) (i : Fin n) (p : Fin a) := y (j,i,p)
  refine ⟨x, ?_⟩
  let r := rank (Aggregate.X x)
  obtain ⟨u,v,z,hd⟩ := decomp (Aggregate.X x)
  let J := (Fin a ⊕ Fin n ⊕ Fin t) × Fin r
  let value : J → ℂ := fun e =>
    Sum.elim (u e.2) (Sum.elim (v e.2) (z e.2)) e.1
  let pol : I → MvPolynomial J ℚ := fun e => ∑ l : Fin r,
    MvPolynomial.X (Sum.inl e.2.2, l) *
    MvPolynomial.X (Sum.inr (Sum.inl e.2.1), l) *
    MvPolynomial.X (Sum.inr (Sum.inr e.1), l)
  have he : (MvPolynomial.aeval value : MvPolynomial J ℚ →ₐ[ℚ] ℂ) ∘ pol = y := by
    funext e
    simp only [Function.comp_apply, pol, map_sum, map_mul, MvPolynomial.aeval_X]
    exact (hd e.2.2 e.2.1 e.1).symm
  have hp : AlgebraicIndependent ℚ pol :=
    AlgebraicIndependent.of_comp (MvPolynomial.aeval value) (he.symm ▸ hy)
  have hc := hp.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype,
    Cardinal.mk_fintype] at hc
  have hh : Fintype.card I ≤ Fintype.card J := by exact_mod_cast hc
  simpa [I, J, r, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc] using hh

end Rectangle
end

namespace RatioTest
open OMA.S_mo_444412

/-- k can be taken arbitrarily large. N is the number of shared terms. -/
def Witnesses : Prop :=
  ∀ k₀ : ℕ, ∃ (k N a b c d e f : ℕ) (X : Tensor3 a b c) (Y : Tensor3 d e f),
    k₀ ≤ k ∧ 0 < N ∧
    k * N ≤ k * rank X + 2 * N ∧
    k * N ≤ k * rank Y + N ∧
    k * rank (dsum X Y) ≤ k * N + 4 * N

lemma incompatible (k N m u D ε : ℝ) (hN : 0 < N) (he : 0 < ε)
    (hk : 4 ≤ k) (hbig : 6 < ε * k)
    (hm : k * N ≤ k * m + 2*N) (hu : k * N ≤ k * u + N)
    (hD : k * D ≤ k * N + 4*N) (h : (1/2 + ε) * (m + u) ≤ D) : False := by
  have hk' : 0 ≤ k := by linarith only [hk]
  have ha : k*N ≤ k*(m+u) := by
    nlinarith only [hm,hu,mul_le_mul_of_nonneg_right hk hN.le,hN]
  have hb : 6*N < ε*(k*(m+u)) := by
    calc
      6*N < (ε*k)*N := mul_lt_mul_of_pos_right hbig hN
      _ = ε*(k*N) := by ring
      _ ≤ ε*(k*(m+u)) := mul_le_mul_of_nonneg_left ha he.le
  linarith only [mul_le_mul_of_nonneg_left h hk', hD, hb, hm, hu, hN]

theorem negative (hw : Witnesses) : ¬ (∃ ε : ℝ, 0 < ε ∧ ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (T₁ : Tensor3 a₁ b₁ c₁)
    (T₂ : Tensor3 a₂ b₂ c₂), (1 / 2 + ε) * ((rank T₁ : ℝ) + rank T₂) ≤ rank (dsum T₁ T₂)) := by
  rintro ⟨ε, he, h⟩
  obtain ⟨b, hb⟩ := exists_nat_gt (6 / ε)
  obtain ⟨k,N,a₁,b₁,c₁,a₂,b₂,c₂,X,Y,hk,hN,hm,hu,hD⟩ := hw (max 4 b)
  have h4 : 4 ≤ k := (le_max_left _ _).trans hk
  have hbk : b ≤ k := (le_max_right _ _).trans hk
  have hlarge : 6 < ε * (k : ℝ) := by
    rw [mul_comm]
    apply (div_lt_iff₀ he).mp
    exact hb.trans_le (by exact_mod_cast hbk)
  apply incompatible k N (rank X) (rank Y) (rank (dsum X Y)) ε
    (by exact_mod_cast hN) he (by exact_mod_cast h4) hlarge
    _ _ _ (h a₁ b₁ c₁ a₂ b₂ c₂ X Y)
  · exact_mod_cast hm
  · exact_mod_cast hu
  · exact_mod_cast hD

end RatioTest

/- ---------- GeoBase ---------- -/
section
/-! Coordinates for the sparse array, and the two ordinary matrix cuts. -/
namespace Geo
abbrev Side (t h : ℕ) := Fin t × Fin h
abbrev Key (t h w : ℕ) := Fin t × Fin h × Fin h × Fin w
def entry {t h w : ℕ} (i : Key t h w) (a b : Side t h) (c : Fin w) : ℂ :=
  if i = (a.1,a.2,b.2,c) ∧ a.1=b.1 then 1 else 0

def Covers (t h w r : ℕ) : Prop :=
  ∃ (E F : Fin r → Side t h → Fin w → ℂ)
    (P Q : Key t h w → Fin r → Side t h → ℂ),
    ∀ i a b c, entry i a b c = (∑ l, P i l a * E l b c) + ∑ l, Q i l b * F l a c

abbrev Space (t h w : ℕ) := Key t h w → ℂ
def expand {t h w : ℕ} (v : Space t h w) (a b : Side t h) (c : Fin w) : ℂ :=
  if a.1 = b.1 then v (a.1,a.2,b.2,c) else 0

def Captured {t h w r : ℕ} (E F : Fin r → Side t h → Fin w → ℂ)
    (v : Space t h w) : Prop :=
  ∃ (p q : Fin r → Side t h → ℂ), ∀ a b c,
    expand v a b c = (∑ l, p l a * E l b c) + ∑ l, q l b * F l a c

end Geo
end

/- ---------- Derivatives ---------- -/
section
/-!
Coordinate derivations for finite, algebraically independent families of complex numbers.
-/

namespace Geo

open KaehlerDifferential

lemma extend_etale (S : Type) [CommRing S] [Algebra ℚ S] [Algebra S ℂ]
    [IsScalarTower ℚ S ℂ] [Algebra.FormallyEtale S ℂ] (d : Derivation ℚ S S) :
    ∃ D : Derivation ℚ ℂ ℂ, ∀ s, D (algebraMap S ℂ s) = algebraMap S ℂ (d s) := by
  let f := ((Algebra.linearMap S ℂ).comp d.liftKaehlerDifferential).liftBaseChange ℂ
  let e := tensorKaehlerEquivOfFormallyEtale ℚ S ℂ
  refine ⟨(f.comp e.symm.toLinearMap).compDer (KaehlerDifferential.D ℚ ℂ), ?_⟩
  intro s
  change f (e.symm (KaehlerDifferential.D ℚ ℂ (algebraMap S ℂ s))) = _
  simp only [e, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, f,
    LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
    Derivation.liftKaehlerDifferential_comp_D, Algebra.linearMap_apply]

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma basis_deriv {ι : Type} [DecidableEq ι] {z : ι → ℂ}
    (hz : IsTranscendenceBasis ℚ z) (i : ι) :
    ∃ D : Derivation ℚ ℂ ℂ, ∀ j, D (z j) = if i = j then 1 else 0 := by
  let S := Algebra.adjoin ℚ (Set.range z)
  let K := IntermediateField.adjoin ℚ (Set.range z)
  have : Algebra.IsAlgebraic K ℂ := hz.isAlgebraic_field
  have : Algebra.FormallyEtale S K := .of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallyEtale K ℂ := .of_isSeparable _ _
  have : Algebra.FormallyEtale S ℂ := .comp _ K _
  let e := hz.1.aevalEquiv
  let d : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) := MvPolynomial.pderiv i
  have hd : ∀ p, e p = 0 → e (d p) = 0 := by
    intro p hp
    rw [e.injective (hp.trans (map_zero e).symm), map_zero, map_zero]
  obtain ⟨D, hD⟩ := extend_etale S (Derivation.liftOfSurjective (f := e) e.surjective (d := d) hd)
  refine ⟨D, ?_⟩
  intro j
  have hx : algebraMap S ℂ (e (MvPolynomial.X j)) = z j := by
    rw [hz.1.algebraMap_aevalEquiv, MvPolynomial.aeval_X]
  rw [← hx, hD, Derivation.liftOfSurjective_apply]
  by_cases hij : i = j
  · subst j
    simp [d]
  · rw [ite_eq_right hij]
    simp only [d, MvPolynomial.pderiv_X_of_ne (Ne.symm hij), map_zero]

lemma independent_deriv (I : Type) [Fintype I] [DecidableEq I] :
    ∃ (z : I → ℂ) (D : I → Derivation ℚ ℂ ℂ),
      ∀ i j, D i (z j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨z, hz⟩ := Rectangle.independent I
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset hz.to_subtype_range
  let g (i : I) : s := ⟨z i, hs ⟨i, rfl⟩⟩
  have hg : Function.Injective g := by
    intro i j h
    exact hz.injective (congrArg Subtype.val h)
  choose D hD using basis_deriv hb
  refine ⟨z, fun i => D (g i), ?_⟩
  intro i j
  simpa only [hg.eq_iff] using hD (g i) (g j)

end Geo
end

/- ---------- BlockDiff ---------- -/
section
/-!
Differentiate the coordinate equations of an exact decomposition. Vanishing
on the third factors imposes at most one linear condition per entry.
-/

namespace Geo

open OMA.S_mo_444412 RankAux

theorem differential {t h w r : ℕ} (s : Space t h w)
    (D : Key t h w → Derivation ℚ ℂ ℂ)
    (hD : ∀ i j, D i (s j) = if i = j then 1 else 0)
    (u v : Fin r → Side t h → ℂ) (z : Fin r → Fin w → ℂ)
    (hs : ∀ a b k, expand s a b k = ∑ l, u l a * v l b * z l k) :
    ∃ (K : Submodule ℂ (Space t h w)) (E F : Fin r → Side t h → Fin w → ℂ),
      t*h*h*w ≤ Module.finrank ℂ K + r*w ∧ ∀ x ∈ K, Captured E F x := by
  classical
  let T : Space t h w →ₗ[ℂ] Derivation ℚ ℂ ℂ :=
    { toFun := fun x => ∑ i, x i • D i
      map_add' := by
        intro x y
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul, smul_eq_mul] }
  have ht (x : Space t h w) (j : Key t h w) : T x (s j) = x j := by
    change Derivation.coeFnAddMonoidHom (∑ i, x i • D i) (s j) = x j
    rw [map_sum, Finset.sum_apply]
    simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, hD, mul_ite]
  let L : Space t h w →ₗ[ℂ] (Fin r × Fin w → ℂ) :=
    { toFun := fun x p => T x (z p.1 p.2)
      map_add' := by
        intro x y
        funext p
        simp
      map_smul' := by
        intro c x
        funext p
        simp [Derivation.smul_apply] }
  refine ⟨LinearMap.ker L, fun l b k => v l b * z l k, fun l a k => u l a * z l k, ?_, ?_⟩
  · have hdim := L.finrank_range_add_finrank_ker
    have hr := Submodule.finrank_le L.range
    rw [show Module.finrank ℂ (Space t h w) = t*h*h*w by
      simp [Space, Key, Nat.mul_assoc]] at hdim
    rw [show Module.finrank ℂ (Fin r × Fin w → ℂ) = r*w by
      simp] at hr
    omega
  · intro x hx
    have hk (l : Fin r) (k : Fin w) : T x (z l k) = 0 :=
      congrFun (LinearMap.mem_ker.mp hx) (l,k)
    refine ⟨fun l a => T x (u l a), fun l b => T x (v l b), ?_⟩
    intro a b k
    have he : T x (expand s a b k) = expand x a b k := by
      by_cases hab : a.1 = b.1 <;> simp [expand, hab, ht]
    rw [← he, hs, map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    simp only [Derivation.leibniz, smul_eq_mul, hk]
    ring

end Geo
end
/- ---------- Twirl ---------- -/
section
namespace Geo

open Module

variable {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]

section

variable [FiniteDimensional ℂ V]

/-- A bounded integral supermodular score has a greatest maximizer. -/
lemma peak (f : Submodule ℂ V → ℤ) (b : ℤ) (hb : ∀ U, f U ≤ b)
    (hs : ∀ U W, f U + f W ≤ f (U ⊔ W) + f (U ⊓ W)) :
    ∃ U, (∀ W, f W ≤ f U) ∧ (∀ W, f W = f U → W ≤ U) := by
  obtain ⟨m, ⟨U, hu⟩, hm⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ U, f U = z)
    ⟨b, by rintro z ⟨U, rfl⟩; exact hb U⟩ ⟨_, ⊥, rfl⟩
  have hm' (W) : f W ≤ m := hm _ ⟨W, rfl⟩
  obtain ⟨n, ⟨W, hw, hn⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ W, f W = m ∧ (finrank ℂ W : ℤ) = z)
    ⟨finrank ℂ V, by
      rintro _ ⟨W, _, rfl⟩
      exact_mod_cast W.finrank_le⟩ ⟨_, U, hu, rfl⟩
  refine ⟨W, fun Z => hw.symm ▸ hm' Z, ?_⟩
  intro Z hz
  have he : f (W ⊔ Z) = m := by
    have h₁ := hs W Z
    have h₂ := hm' (W ⊓ Z)
    have h₃ := hm' (W ⊔ Z)
    omega
  have he' := hmax _ ⟨W ⊔ Z, he, rfl⟩
  have hd : finrank ℂ ↥(W ⊔ Z) ≤ finrank ℂ W := by omega
  exact le_sup_right.trans (le_of_eq (Submodule.eq_of_le_of_finrank_le le_sup_left hd).symm)

lemma inf_super (U W T : Submodule ℂ V) :
    finrank ℂ ↥(U ⊓ T) + finrank ℂ ↥(W ⊓ T) ≤
      finrank ℂ ↥((U ⊔ W) ⊓ T) + finrank ℂ ↥((U ⊓ W) ⊓ T) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  apply Nat.add_le_add
  · exact Submodule.finrank_mono
      (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  · exact Submodule.finrank_mono
      (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
        (inf_le_left.trans inf_le_right))

end

section

variable (ρ : G →* (V ≃ₗ[ℂ] V)) (K : Submodule ℂ V)

noncomputable def overlap (U : Submodule ℂ V) : ℕ :=
  ∑ g, finrank ℂ ↥(U ⊓ K.map (ρ g).toLinearMap)

lemma overlap_super [FiniteDimensional ℂ V] (U W : Submodule ℂ V) :
    overlap ρ K U + overlap ρ K W ≤ overlap ρ K (U ⊔ W) + overlap ρ K (U ⊓ W) := by
  unfold overlap
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => inf_super _ _ _

lemma overlap_move (U : Submodule ℂ V) (g : G) :
    overlap ρ K (U.map (ρ g).toLinearMap) = overlap ρ K U := by
  symm
  unfold overlap
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
  intro h
  change finrank ℂ ↥(U ⊓ K.map (ρ h).toLinearMap) =
    finrank ℂ ↥(U.map (ρ g).toLinearMap ⊓ K.map (ρ (g * h)).toLinearMap)
  rw [← (ρ g).finrank_map_eq (U ⊓ K.map (ρ h).toLinearMap),
    Submodule.map_inf _ (ρ g).injective, ← Submodule.map_comp, map_mul]
  rfl

end

variable [FiniteDimensional ℂ V] (ρ : G →* (V ≃ₗ[ℂ] V)) (K : Submodule ℂ V)

/-- Intersections have at most the independent average dimension. -/
lemma overlap_bound
    (irr : ∀ U : Submodule ℂ V, (∀ g, U.map (ρ g).toLinearMap = U) → U = ⊥ ∨ U = ⊤)
    (Z : Submodule ℂ V) :
    finrank ℂ V * overlap ρ K Z ≤ Fintype.card G * finrank ℂ K * finrank ℂ Z := by
  let N := finrank ℂ V
  let a := Fintype.card G * finrank ℂ K
  let f (U : Submodule ℂ V) : ℤ := (N : ℤ) * overlap ρ K U - (a : ℤ) * finrank ℂ U
  have hb (U : Submodule ℂ V) : f U ≤ (N : ℤ) * a := by
    have ho : overlap ρ K U ≤ a := by
      calc
        _ ≤ ∑ _g : G, finrank ℂ K := by
          refine Finset.sum_le_sum ?_
          intro g _
          exact (Submodule.finrank_mono inf_le_right).trans_eq ((ρ g).finrank_map_eq K)
        _ = a := by simp [a]
    exact (sub_le_self _ (by positivity)).trans (by exact_mod_cast Nat.mul_le_mul_left N ho)
  have hs (U W : Submodule ℂ V) : f U + f W ≤ f (U ⊔ W) + f (U ⊓ W) := by
    have h₁ := Nat.mul_le_mul_left N (overlap_super ρ K U W)
    have h₂ := congrArg (a * ·) (Submodule.finrank_sup_add_finrank_inf_eq U W)
    zify at h₁ h₂
    unfold f
    linarith only [h₁, h₂]
  obtain ⟨U, hmax, hgreat⟩ := peak f _ hb hs
  have hinv (g : G) : U.map (ρ g).toLinearMap = U := by
    apply Submodule.eq_of_le_of_finrank_eq _ ((ρ g).finrank_map_eq U)
    apply hgreat
    unfold f
    rw [overlap_move, LinearEquiv.finrank_map_eq]
  have hu : f U = 0 := by
    rcases irr U hinv with rfl | rfl
    · have h0 : overlap ρ K ⊥ = 0 := by
        apply Finset.sum_eq_zero
        intro g _
        rw [bot_inf_eq, finrank_bot]
      simp [f, h0]
    · have htop : overlap ρ K ⊤ = a := by
        calc
          _ = ∑ _g : G, finrank ℂ K := by
            refine Finset.sum_congr rfl ?_
            intro g _
            rw [top_inf_eq, LinearEquiv.finrank_map_eq]
          _ = a := by simp [a]
      simp [f, htop, N]
      ring
  have hz := (hmax Z).trans_eq hu
  exact_mod_cast (sub_nonpos.mp hz)

lemma orbit_step
    (irr : ∀ U : Submodule ℂ V, (∀ g, U.map (ρ g).toLinearMap = U) → U = ⊥ ∨ U = ⊤)
    (Z : Submodule ℂ V) :
    ∃ g, finrank ℂ V * (finrank ℂ V - finrank ℂ ↥(Z ⊔ K.map (ρ g).toLinearMap)) ≤
      (finrank ℂ V - finrank ℂ K) * (finrank ℂ V - finrank ℂ Z) := by
  have he : ∃ g, finrank ℂ V * finrank ℂ ↥(Z ⊓ K.map (ρ g).toLinearMap) ≤
      finrank ℂ K * finrank ℂ Z := by
    by_contra! h
    have ht : (∑ _ : G, finrank ℂ K * finrank ℂ Z) <
        ∑ g : G, finrank ℂ V * finrank ℂ ↥(Z ⊓ K.map (ρ g).toLinearMap) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun g _ => h g)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← mul_assoc, ← Finset.mul_sum] at ht
    exact (overlap_bound ρ K irr Z).not_gt ht
  obtain ⟨g, hg⟩ := he
  refine ⟨g, ?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq Z (K.map (ρ g).toLinearMap)
  rw [LinearEquiv.finrank_map_eq] at h
  have ha := (Z ⊔ K.map (ρ g).toLinearMap : Submodule ℂ V).finrank_le
  have hb := K.finrank_le
  have hc := Z.finrank_le
  have hp := congrArg (finrank ℂ V * ·) h
  zify [ha, hb, hc] at hg hp ⊢
  linarith only [hg, hp]

/-- At most m translates suffice to reduce codimension geometrically. -/
theorem twirl
    (irr : ∀ U : Submodule ℂ V, (∀ g, U.map (ρ g).toLinearMap = U) → U = ⊥ ∨ U = ⊤)
    (K : Submodule ℂ V) (m : ℕ) :
    ∃ s : Finset G, s.card ≤ m ∧
      finrank ℂ V ^ m * (finrank ℂ V - finrank ℂ ↥(⨆ g ∈ s, K.map (ρ g).toLinearMap)) ≤
        (finrank ℂ V - finrank ℂ K) ^ m * finrank ℂ V := by
  classical
  induction m with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨s, hs, h⟩ := ih
    let Z : Submodule ℂ V := ⨆ g ∈ s, K.map (ρ g).toLinearMap
    obtain ⟨g, hg⟩ := orbit_step ρ K irr Z
    refine ⟨insert g s, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs), ?_⟩
    rw [Finset.iSup_insert, sup_comm, pow_succ, mul_assoc]
    exact (Nat.mul_le_mul_left _ hg).trans (by
      rw [mul_left_comm, pow_succ', mul_assoc]
      exact Nat.mul_le_mul_left _ h)

end Geo
end

/- ---------- Saturation ---------- -/
section
/-!
A polynomial initial dimension is exhausted by repeated multiplicative contraction.
-/

namespace Geo

open Real

lemma growth_bound (x : ℝ) (hx : 100000000 ≤ x) :
    x ^ 121 < Real.exp x := by
  have hx₀ : 0 < x := by linarith
  have hs : 10000 ≤ Real.sqrt x :=
    (Real.le_sqrt (by norm_num) hx₀.le).mpr (by norm_num; exact hx)
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx₀)
  rw [Real.log_sqrt hx₀.le] at hl
  apply (Real.log_lt_iff_lt_exp (pow_pos hx₀ 121)).mp
  rw [Real.log_pow]
  norm_num
  nlinarith [Real.sq_sqrt hx₀.le]

lemma saturate (k M d rest : ℕ) (hk : 100000000 ≤ k) (hM : M = k^121)
    (hd : M < k*d) (hle : d ≤ M)
    (hit : M ^ (k*k) * rest ≤ (M - d)^(k*k) * M) : rest = 0 := by
  have hk₀ : 0 < k := by omega
  have hm₀ : 0 < M := hM.symm ▸ pow_pos hk₀ 121
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk₀
  have mp : 0 < (M : ℝ) := by exact_mod_cast hm₀
  have hp : (M : ℝ) < Real.exp k := by
    rw [hM, Nat.cast_pow]
    exact growth_bound k (by exact_mod_cast hk)
  have hm : (d : ℝ) ≤ M := by exact_mod_cast hle
  have hd' : (M : ℝ) < k * (d : ℝ) := by exact_mod_cast hd
  have hc : ((M : ℝ) - d) / M ≤ 1 - (k : ℝ) / (↑(k*k : ℕ) : ℝ) := by
    rw [Nat.cast_mul, sub_div, div_self mp.ne', div_mul_eq_div_div, div_self kp.ne']
    apply sub_le_sub_left
    exact (div_le_div_iff₀ kp mp).mpr (by simpa [mul_comm] using hd'.le)
  have hbound : (((M : ℝ) - d) / M) ^ (k*k) ≤ Real.exp (-(k : ℝ)) := by
    apply (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hm) mp.le) hc (k*k)).trans
    apply Real.one_sub_div_pow_le_exp_neg
    exact_mod_cast (show k ≤ k*k by nlinarith)
  have ht : (M : ℝ) ^ (k*k) * rest ≤ ((M : ℝ) - d) ^ (k*k) * M := by
    rw [← Nat.cast_sub hle]
    exact_mod_cast hit
  have hr : (rest : ℝ) < 1 := by
    calc
      (rest : ℝ) ≤ (((M : ℝ) - d) / M) ^ (k*k) * M := by
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos mp _), mul_comm]
        exact ht
      _ ≤ Real.exp (-(k : ℝ)) * M := mul_le_mul_of_nonneg_right hbound mp.le
      _ < 1 := by
        rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
        exact hp
  have : rest < 1 := by exact_mod_cast hr
  omega

end Geo
end

/- ---------- GeoSym ---------- -/
section
/-! A finite family of product symmetries acting irreducibly on the block parameters. -/
namespace Geo
noncomputable section

open scoped Classical
local instance instPermF (n : ℕ) : Fintype (Equiv.Perm (Fin n)) := Fintype.ofFinite _
structure Motion (t h w : ℕ) where
  j : Equiv.Perm (Fin t)
  x : Equiv.Perm (Fin h)
  y : Equiv.Perm (Fin h)
  z : Equiv.Perm (Fin w)
  sj : Fin t → Bool
  sx : Fin h → Bool
  sy : Fin h → Bool
  sz : Fin w → Bool

instance motionFinite (t h w : ℕ) : Fintype (Motion t h w) :=
  Fintype.ofInjective
    (fun g : Motion t h w => ((g.j,g.x,g.y,g.z),(g.sj,g.sx,g.sy,g.sz))) (by
      rintro ⟨_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_⟩ hh
      simp only [Prod.mk.injEq] at hh
      obtain ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩ := hh
      rfl)

variable {t h w : ℕ}

def sg (b : Bool) : ℂ := if b then -1 else 1
@[simp] lemma sg2 (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]
lemma sg_add (b c : Bool) : sg (b != c) = sg b * sg c := by cases b <;> cases c <;> simp [sg]

namespace Motion
def act (g : Motion t h w) (v : Space t h w) (i : Key t h w) : ℂ :=
  sg (g.sj i.1) * sg (g.sx i.2.1) * sg (g.sy i.2.2.1) * sg (g.sz i.2.2.2) *
    v (g.j i.1, g.x i.2.1, g.y i.2.2.1, g.z i.2.2.2)

def rev (g : Motion t h w) : Motion t h w :=
  ⟨g.j.symm,g.x.symm,g.y.symm,g.z.symm,g.sj ∘ g.j.symm,g.sx ∘ g.x.symm,
    g.sy ∘ g.y.symm,g.sz ∘ g.z.symm⟩

def seq (g f : Motion t h w) : Motion t h w :=
  ⟨g.j.trans f.j,g.x.trans f.x,g.y.trans f.y,g.z.trans f.z,
   fun i => g.sj i != f.sj (g.j i), fun i => g.sx i != f.sx (g.x i),
   fun i => g.sy i != f.sy (g.y i), fun i => g.sz i != f.sz (g.z i)⟩

def trivial : Motion t h w :=
  ⟨1,1,1,1,fun _ => false,fun _ => false,fun _ => false,fun _ => false⟩

lemma seq_act (g f : Motion t h w) (v : Space t h w) : (g.seq f).act v = g.act (f.act v) := by
  funext i
  simp only [act, seq, Equiv.trans_apply, sg_add]
  ring

lemma inv_act (g : Motion t h w) (v : Space t h w) : g.rev.act (g.act v) = v := by
  rw [← seq_act]
  funext i
  simp [seq,rev,act,sg]

def linear (g : Motion t h w) : Space t h w ≃ₗ[ℂ] Space t h w where
  toFun := g.act
  invFun := g.rev.act
  left_inv := g.inv_act
  right_inv v := by
    rw [← seq_act]
    funext i
    simp [seq,rev,act,sg]
  map_add' u v := by funext i; simp [act,mul_add]
  map_smul' c v := by funext i; simp [act]; ring

end Motion
def symmetries (t h w : ℕ) : Subgroup (Space t h w ≃ₗ[ℂ] Space t h w) where
  carrier := Set.range Motion.linear
  one_mem' := by
    refine ⟨Motion.trivial, ?_⟩
    apply LinearEquiv.ext
    intro v
    change Motion.act _ v = v
    funext i
    simp [Motion.trivial, Motion.act, sg]
  mul_mem' := by
    rintro _ _ ⟨g,rfl⟩ ⟨f,rfl⟩
    exact ⟨g.seq f, LinearEquiv.ext (g.seq_act f)⟩
  inv_mem' := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g.rev, LinearEquiv.ext (fun _ => rfl)⟩

instance symFinite (t h w : ℕ) : Fintype (symmetries t h w) :=
  Fintype.ofSurjective (fun g : Motion t h w => (⟨g.linear,g,rfl⟩ : symmetries t h w))
    (by rintro ⟨_,g,rfl⟩; exact ⟨g,rfl⟩)

lemma preserve {U : Submodule ℂ (Space t h w)}
    (hu : ∀ g : symmetries t h w, U.map g.val.toLinearMap = U)
    (g : Motion t h w) {v : Space t h w} (hv : v ∈ U) : g.act v ∈ U := by
  have hh := hu ⟨g.linear,g,rfl⟩
  exact hh.le (show g.act v ∈ U.map g.linear.toLinearMap from ⟨v,hv,rfl⟩)

end
end Geo

namespace Geo
noncomputable section
variable {t h w : ℕ}

def delta (i : Key t h w) : Space t h w := fun q => if q=i then 1 else 0

lemma project {U : Submodule ℂ (Space t h w)}
    (hu : ∀ g : symmetries t h w, U.map g.val.toLinearMap = U)
    (g : Motion t h w) {v : Space t h w} (hv : v ∈ U) :
    (fun i => (v i + g.act v i)/2) ∈ U := by
  have hc := U.smul_mem ((2:ℂ)⁻¹) (U.add_mem hv (preserve hu g hv))
  convert hc using 1
  funext i
  simp [div_eq_inv_mul]

lemma extract_delta {U : Submodule ℂ (Space t h w)}
    (hu : ∀ g : symmetries t h w, U.map g.val.toLinearMap = U)
    {v : Space t h w} (hv : v ∈ U) (i : Key t h w) (hi : v i ≠ 0) : delta i ∈ U := by
  rcases i with ⟨j,x,y,z⟩
  let g₁ : Motion t h w := { Motion.trivial with sj := fun i => decide (i ≠ j) }
  let g₂ : Motion t h w := { Motion.trivial with sx := fun i => decide (i ≠ x) }
  let g₃ : Motion t h w := { Motion.trivial with sy := fun i => decide (i ≠ y) }
  let g₄ : Motion t h w := { Motion.trivial with sz := fun i => decide (i ≠ z) }
  have hp := project hu g₄ (project hu g₃ (project hu g₂ (project hu g₁ hv)))
  have hq := U.smul_mem (v (j,x,y,z))⁻¹ hp
  convert hq using 1
  funext a
  rcases a with ⟨j',x',y',z'⟩
  simp only [Pi.smul_apply,smul_eq_mul,delta,Motion.act,g₁,g₂,g₃,g₄,Motion.trivial,
    Equiv.Perm.one_apply,sg,decide_eq_true_eq,Bool.false_eq_true,ite_false,Prod.mk.injEq]
  by_cases hj : j'=j
  · subst j'
    by_cases hx : x'=x
    · subst x'
      by_cases hy : y'=y
      · subst y'
        by_cases hz : z'=z
        · subst z'
          simp
          field_simp
        · simp [hz]
      · simp [hy]
    · simp [hx]
  · simp [hj]

lemma irreducible (U : Submodule ℂ (Space t h w))
    (hu : ∀ g : symmetries t h w, U.map g.val.toLinearMap = U) :
    U = ⊥ ∨ U = ⊤ := by
  classical
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv0
  have he := extract_delta hu hv i hi
  have hb : ∀ a : Key t h w, delta a ∈ U := by
    rintro ⟨j,x,y,z⟩
    rcases i with ⟨p,q,r,s⟩
    let g : Motion t h w := { Motion.trivial with j := Equiv.swap j p, x := Equiv.swap x q, y := Equiv.swap y r, z := Equiv.swap z s }
    have hg := preserve hu g he
    apply extract_delta hu hg
    simp [g,Motion.act,Motion.trivial,delta,sg]
  apply top_unique
  intro v _
  have hv' : v = ∑ i, v i • delta i := by
    funext j
    simp [Finset.sum_apply,delta]
  rw [hv']
  exact Submodule.sum_mem U (fun i _ => U.smul_mem _ (hb i))

end
end Geo

namespace Geo
noncomputable section
variable {t h w r : ℕ}

def captureSpace (E F : Fin r → Side t h → Fin w → ℂ) : Submodule ℂ (Space t h w) where
  carrier := {v | Captured E F v}
  zero_mem' := by
    refine ⟨0,0,?_⟩
    intro a b c
    simp [expand]
  add_mem' := by
    rintro u v ⟨p,q,hp⟩ ⟨s,d,hs⟩
    refine ⟨p+s,q+d,?_⟩
    intro a b c
    have he : expand (u+v) a b c = expand u a b c + expand v a b c := by
      by_cases hh : a.1=b.1 <;> simp [expand,hh]
    rw [he,hp,hs]
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    ring
  smul_mem' := by
    rintro k u ⟨p,q,hp⟩
    refine ⟨k • p,k • q,?_⟩
    intro a b c
    have he : expand (k • u) a b c = k * expand u a b c := by
      by_cases hh : a.1=b.1 <;> simp [expand,hh]
    rw [he,hp]
    simp only [Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum,mul_assoc]

namespace Motion
def Eimage (g : Motion t h w) (E : Fin r → Side t h → Fin w → ℂ)
    (l : Fin r) (b : Side t h) (c : Fin w) :=
  sg (g.sy b.2)*sg (g.sz c) * E l (g.j b.1,g.y b.2) (g.z c)

def Fimage (g : Motion t h w) (F : Fin r → Side t h → Fin w → ℂ)
    (l : Fin r) (a : Side t h) (c : Fin w) :=
  sg (g.sj a.1)*sg (g.sx a.2)*sg (g.sz c) * F l (g.j a.1,g.x a.2) (g.z c)

lemma move {E F : Fin r → Side t h → Fin w → ℂ}
    (g : Motion t h w) {v : Space t h w} (hv : Captured E F v) :
    Captured (g.Eimage E) (g.Fimage F) (g.act v) := by
  obtain ⟨p,q,h⟩ := hv
  refine ⟨fun l a => sg (g.sj a.1)*sg (g.sx a.2)*p l (g.j a.1,g.x a.2),
    fun l b => sg (g.sy b.2) * q l (g.j b.1,g.y b.2),?_⟩
  intro a b c
  have he : expand (g.act v) a b c =
      (sg (g.sj a.1)*sg (g.sx a.2)*sg (g.sy b.2)*sg (g.sz c)) *
      expand v (g.j a.1,g.x a.2) (g.j b.1,g.y b.2) (g.z c) := by
    by_cases hh : a.1=b.1 <;> simp [expand,act,hh]
  rw [he,h,mul_add,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intros; unfold Eimage; ring
  · apply Finset.sum_congr rfl; intros; unfold Fimage; ring

end Motion

/- Stack all translated two-cut representations into one. -/
lemma stack {G : Type} [Fintype G]
    (E F : G → Fin r → Side t h → Fin w → ℂ)
    (e : Fin (Fintype.card G * r) ≃ (G × Fin r))
    (g : G) {v : Space t h w} (hv : Captured (E g) (F g) v) :
    Captured (fun l => E (e l).1 (e l).2) (fun l => F (e l).1 (e l).2) v := by
  classical
  obtain ⟨p,q,h⟩ := hv
  refine ⟨fun l a => if (e l).1 = g then p (e l).2 a else 0,
    fun l b => if (e l).1 = g then q (e l).2 b else 0,?_⟩
  intro a b c
  rw [h, ← Equiv.sum_comp e.symm (fun l => (if (e l).1 = g then p (e l).2 a else 0) *
    E (e l).1 (e l).2 b c), ← Equiv.sum_comp e.symm (fun l =>
    (if (e l).1 = g then q (e l).2 b else 0) * F (e l).1 (e l).2 a c)]
  simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply]
  congr 1 <;> symm <;> rw [Finset.sum_comm] <;> simp [ite_mul]

end
end Geo
end

/- ---------- GeoMerge ---------- -/
section
namespace Geo

noncomputable section
open Module OMA.S_mo_444412
variable {t h w r : ℕ}

lemma merge (K : Submodule ℂ (Space t h w))
    (E F : Fin r → Side t h → Fin w → ℂ)
    (hc : ∀ v ∈ K, Captured E F v) (s : Finset (symmetries t h w))
    (hs : (⨆ g ∈ s, K.map g.val.toLinearMap) = ⊤) : Covers t h w (s.card*r) := by
  classical
  have hrep : ∀ g : s, ∃ f : Motion t h w, f.linear = g.val.val :=
    fun g => g.val.property
  choose m hm using hrep
  let e : Fin (Fintype.card s * r) ≃ (s × Fin r) :=
    Fintype.equivOfCardEq (by simp)
  let E' := fun (l : Fin (Fintype.card s * r)) => (m (e l).1).Eimage E (e l).2
  let F' := fun (l : Fin (Fintype.card s * r)) => (m (e l).1).Fimage F (e l).2
  have ht : (⊤ : Submodule ℂ (Space t h w)) ≤ captureSpace E' F' := by
    rw [← hs]
    refine iSup_le fun g => iSup_le fun hg => ?_
    rintro _ ⟨v,hv,rfl⟩
    let i : s := ⟨g,hg⟩
    have he : (m i).linear = g.val := hm i
    rw [← he]
    exact stack (fun i => (m i).Eimage E) (fun i => (m i).Fimage F) e i
      ((m i).move (hc v hv))
  have ha : ∀ i : Key t h w, Captured E' F' (delta i) :=
    fun i => ht (Submodule.mem_top)
  unfold Captured at ha
  choose P Q hPQ using ha
  rw [← Fintype.card_coe]
  refine ⟨E',F',P,Q,?_⟩
  intro i a b c
  rw [← hPQ]
  by_cases hh : a.1 = b.1
  · simp [expand,delta,entry,hh,eq_comm]
  · simp [expand,entry,hh]

lemma rank_to_cuts (k : ℕ) (hk : 100000000 ≤ k) (hm : t*h*h*w = k^121)
    (hw : 0 < w) (K : Submodule ℂ (Space t h w))
    (E F : Fin r → Side t h → Fin w → ℂ)
    (hd : t*h*h*w ≤ finrank ℂ K + r*w) (hc : ∀ v ∈ K, Captured E F v)
    (hs : k*r + t*h*h < k*(t*h*h)) :
    ∃ R : ℕ, R ≤ k*k*(t*h*h) ∧ Covers t h w R := by
  let M := finrank ℂ (Space t h w)
  have hM : M = t*h*h*w := by
    simp only [M, Key, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
    simp only [Nat.mul_assoc]
  have hlarge : M < k * finrank ℂ K := by
    have h1 := Nat.mul_lt_mul_of_pos_right hs hw
    have h2 := Nat.mul_le_mul_left k hd
    rw [hM]
    linarith only [h1,h2]
  obtain ⟨s,hsz,he⟩ := twirl (symmetries t h w).subtype irreducible K (k*k)
  let W := ⨆ g ∈ s, K.map g.val.toLinearMap
  have heq : M - finrank ℂ W = 0 :=
    saturate k M (finrank ℂ K) _ hk (hM.trans hm) hlarge (Submodule.finrank_le K) he
  have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le W) (Nat.sub_eq_zero_iff_le.mp heq))
  have hr : r ≤ t*h*h := by
    by_contra! H
    have hle := Nat.mul_le_mul_left k H.le
    omega
  exact ⟨s.card*r,Nat.mul_le_mul hsz hr,merge K E F hc s htop⟩

end
end Geo
end
namespace Geo
lemma first_bound {k t m : ℕ} (ht : 0 < t)
    (hb : k*t*t*t ≤ (k*t+t+t)*m) : k*(t*t) ≤ k*m+2*(t*t) := by
  have h : k*(t*t) ≤ k*m+2*m := by
    refine Nat.le_of_mul_le_mul_right ?_ ht
    linarith only [hb]
  rcases le_total m (t*t) with h1|h1
  · omega
  · exact (Nat.mul_le_mul_left k h1).trans (Nat.le_add_right _ _)

end Geo
/-! Index the copies by (j,s) and the columns in the first tensor by (s,x,y).
This balanced indexing lets us restrict the dual inclusion to a crossing. -/
namespace Geo
open OMA.S_mo_444412 RankAux

lemma relabel {n g h t b w : ℕ} (hn : g*(h*h)=n) (ht : n*g=t) (hb : g*h=b)
    (v : Space t h w) :
    ∃ (c : ℕ) (U : Fin n → Fin b → Fin c → ℂ)
      (α β : Fin n → Fin b) (z : Fin n → Fin n → Fin w → ℂ)
      (I : Side t h → Fin c),
      ∀ p q k, Aggregate.Y U U α β z (I p) (I q) k = expand v p q k := by
  let J : Fin n × Fin g ≃ Fin t := Fintype.equivOfCardEq (by simp [ht])
  let A : Fin n ≃ Fin g × Fin h × Fin h := Fintype.equivOfCardEq (by simp [hn])
  let D : Fin g × Fin h ≃ Fin b := Fintype.equivOfCardEq (by simp [hb])
  let I := Fintype.equivFin (Side t h)
  let U (j : Fin n) (l : Fin b) (a : Fin (Fintype.card (Side t h))) : ℂ :=
    if I (J (j,(D.symm l).1),(D.symm l).2) = a then 1 else 0
  refine ⟨_,U,fun l => D ((A l).1,(A l).2.1),fun l => D ((A l).1,(A l).2.2),
    fun j l k => v (J (j,(A l).1),(A l).2.1,(A l).2.2,k),I,?_⟩
  rintro ⟨d,x⟩ ⟨d',y⟩ k
  obtain ⟨⟨j,s⟩,rfl⟩ := J.surjective d
  unfold Aggregate.Y
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single (A.symm (s,x,y))]
    · simp [U,expand]
    · intro l _ hl
      have hn' : ¬ ((A l).1 = s ∧ (A l).2.1 = x ∧ (A l).2.2 = y) := by
        rintro ⟨hu,hv,hw⟩
        exact hl (A.eq_symm_apply.mpr (Prod.ext hu (Prod.ext hv hw)))
      by_cases hx : (A l).1 = s ∧ (A l).2.1 = x
      · have hy : (A l).2.2 ≠ y := fun e => hn' ⟨hx.1,hx.2,e⟩
        simp [U,hy]
      · simp [U,hx]
    · simp
  · intro j' _ hj
    apply Finset.sum_eq_zero
    intro l _
    simp [U,hj]
  · simp

/-- Keep one row and column in every block and sum out the dual block label. -/
lemma slice_crossing {t h w r : ℕ} (u : Fin h) (cov : Covers t h w r) :
    Crossing t w r := by
  obtain ⟨E,F,P,Q,he⟩ := cov
  refine ⟨fun l b => E l (b,u),fun l a => F l (a,u),
    fun i l a => ∑ d, P (d,u,u,i) l (a,u), fun i l b => ∑ d, Q (d,u,u,i) l (b,u),?_⟩
  intro i a b c
  have eq := congrArg (fun f : Fin t → ℂ => ∑ d, f d)
    (funext (fun d => he (d,u,u,i) (a,u) (b,u) c))
  rw [Finset.sum_add_distrib] at eq
  simp only [Finset.sum_mul]
  conv_rhs =>
    lhs; rw [Finset.sum_comm]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← eq, Finset.sum_eq_single a]
  · simp [entry]
  · intro d _ hn
    simp [entry,hn]
  · simp

lemma crossing_pos {t w r : ℕ} (ht : 0 < t) (hw : 0 < w)
    (H : Crossing t w r) : 0 < r := by
  by_contra! hz
  have : r = 0 := by omega
  subst r
  obtain ⟨E,F,P,Q,he⟩ := H
  have h0 := he ⟨0,hw⟩ ⟨0,ht⟩ ⟨0,ht⟩ ⟨0,hw⟩
  simp at h0

lemma overhead (k : ℕ) (hk : 1 ≤ k) :
    k * (k*k^41*k^39 + k^41*k^39 + 2*k^41*k^40) ≤ 4*(k^41*k^41) := by
  have hl : k^81 ≤ k^82 := Nat.pow_le_pow_right hk (by decide)
  have h₁ : k*(k*k^41*k^39) = k^82 := by ring
  have h₂ : k*(k^41*k^39) = k^81 := by ring
  have h₃ : k*(2*k^41*k^40) = 2*k^82 := by ring
  rw [Nat.mul_add,Nat.mul_add,h₁,h₂,h₃,show k^41*k^41=k^82 by ring]
  omega

theorem build_pair (lower : CrossingBound) : RatioTest.Witnesses := by
  obtain ⟨L,hL⟩ := lower
  intro M
  let k := max (max L M) 100000000
  have hk : 100000000 ≤ k := le_max_right _ _
  have hk₀ : 0 < k := by omega
  have ht := pow_pos hk₀ 41
  have he : k^80*k*k=k^41*k^41 := by ring
  have hm : k^80*k*k*k^39=k^121 := by ring
  obtain ⟨s,D,hD⟩ := independent_deriv (Key (k^80) k (k^39))
  obtain ⟨c,U,α,β,z,I,hy⟩ := relabel
    (n:=k^41) (g:=k^39) (b:=k^40) (by ring) (by ring) (by ring) s
  let Y := Aggregate.Y U U α β z
  obtain ⟨x,hx⟩ := Rectangle.rectangle (k*k^41) (k^41) (k^41)
  refine ⟨k,k^41*k^41,_,_,_,_,_,_,Aggregate.X x,Y,by unfold k; omega,
    Nat.mul_pos ht ht,first_bound ht hx,?_,?_⟩
  · obtain ⟨u,v,z',hd⟩ := decomp Y
    obtain ⟨K,E,F,hdim,hcap⟩ :=
      differential s D hD (fun l p => u l (I p)) (fun l q => v l (I q)) z'
        (fun p q j => (hy p q j).symm.trans (hd (I p) (I q) j))
    rw [← he]
    by_contra! hs
    obtain ⟨r,hr,hC⟩ := rank_to_cuts k hk hm (pow_pos hk₀ _) K E F hdim hcap hs
    have hX := slice_crossing ⟨0,hk₀⟩ hC
    have hp := crossing_pos (pow_pos hk₀ _) (pow_pos hk₀ _) hX
    have he' : k*k*(k^80*k*k) = k^84 := by ring
    exact (hL k (by unfold k; omega) r hp hX).not_ge (hr.trans he'.le)
  · have hagg := Nat.mul_le_mul_left k (Aggregate.aggregate x U U α β z)
    rw [show k^41*k^41+k*k^41*k^39+k^41*k^39+2*k^41*k^40 =
      k^41*k^41 + (k*k^41*k^39+k^41*k^39+2*k^41*k^40) by omega, Nat.mul_add] at hagg
    exact hagg.trans (Nat.add_le_add_left (overhead k hk₀) _)

theorem negative_of_crossing (lower : CrossingBound) :
    ¬ (∃ ε : ℝ, 0 < ε ∧ ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (T₁ : Tensor3 a₁ b₁ c₁)
    (T₂ : Tensor3 a₂ b₂ c₂), (1 / 2 + ε) * ((rank T₁ : ℝ) + rank T₂) ≤ rank (dsum T₁ T₂)) :=
  RatioTest.negative (build_pair lower)

end Geo
