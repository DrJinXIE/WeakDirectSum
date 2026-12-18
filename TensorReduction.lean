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
/-! Coordinates for the sparse array and the two matrix cuts. -/
namespace Geo
abbrev Side (t h : ℕ) := Fin t × Fin h
abbrev Key (t h w : ℕ) := Fin t × Fin h × Fin h × Fin w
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
    change FunLike.coeAddMonoidHom (Derivation ℚ ℂ ℂ) ℂ ℂ (∑ i, x i • D i) (s j) = x j
    rw [map_sum, Finset.sum_apply]
    simp [FunLike.coeAddMonoidHom_apply, hD, mul_ite]
  let L : Space t h w →ₗ[ℂ] (Fin r × Fin w → ℂ) :=
    { toFun := fun x p => T x (z p.1 p.2)
      map_add' := by
        intro x y
        funext p
        simp
      map_smul' := by
        intro c x
        funext p
        simp }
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
This balanced indexing lets us compare the two ranks. -/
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

end Geo


namespace Geo.Pivot
open Module

/-- One coordinate row projects onto a subspace of dimension at least the
average lower bound. The product of the individual images contains a copy of K. -/
private theorem largeRow {t h w n : ℕ} (ht : 0 < t) (hh : 0 < h)
    (K : Submodule ℂ (Space t h w)) (hd : t*h*h*n ≤ finrank ℂ K) :
    ∃ (d : Fin t) (x y : Fin h) (U : Submodule ℂ (Fin w → ℂ)),
      n ≤ finrank ℂ U ∧ ∀ u ∈ U, ∃ v ∈ K, (fun c => v (d, x, y, c)) = u := by
  classical
  let p (a : Fin t × Fin h × Fin h) : K →ₗ[ℂ] (Fin w → ℂ) :=
    { toFun := fun v c => v.val (a.1, a.2.1, a.2.2, c)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let L : K →ₗ[ℂ] (∀ a, (p a).range) := LinearMap.pi fun a => (p a).rangeRestrict
  have hi : Function.Injective L := by
    intro v z hv
    apply Subtype.ext
    funext ⟨d, x, y, c⟩
    exact congrFun (congrArg Subtype.val (congrFun hv (d, x, y))) c
  have hex : ∃ a, n ≤ finrank ℂ (p a).range := by
    by_contra! hb
    have hf := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi_fintype] at hf
    let a₀ : Fin t × Fin h × Fin h := (⟨0,ht⟩, ⟨0,hh⟩, ⟨0,hh⟩)
    have hlt : (∑ a, finrank ℂ (p a).range) < ∑ _ : Fin t × Fin h × Fin h, n :=
      Finset.sum_lt_sum_of_nonempty ⟨a₀, Finset.mem_univ _⟩ (fun a _ => hb a)
    have hlt' : t*h*h*n < t*h*h*n := by
      simpa [Nat.mul_assoc] using lt_of_le_of_lt (hd.trans hf) hlt
    exact (lt_irrefl _ hlt')
  obtain ⟨⟨d,x,y⟩, ha⟩ := hex
  refine ⟨d,x,y,(p (d,x,y)).range,ha,?_⟩
  rintro u ⟨v,hv⟩
  exact ⟨v.val,v.property,hv⟩

/-- Choose rows in distinct blocks, lifting each row with all earlier rows zero. -/
theorem selectRows {s t h w n : ℕ} (hn : 0 < n) (ht : 0 < t) (hh : 0 < h) (hw : 0 < w)
    (K : Submodule ℂ (Space t h w)) (hd : s*(h*h*w) + t*h*h*n ≤ finrank ℂ K) :
    ∃ (d : Fin s → Fin t) (x y : Fin s → Fin h) (U : Fin s → Submodule ℂ (Fin w → ℂ)),
      Function.Injective d ∧ (∀ i, n ≤ finrank ℂ (U i)) ∧
      (∀ i, ∀ u ∈ U i, ∃ v ∈ K, (fun c => v (d i, x i, y i, c)) = u ∧
        ∀ j, j < i → (fun c => v (d j, x j, y j, c)) = (0 : Fin w → ℂ)) := by
  classical
  induction s generalizing K with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ s ih =>
    have hcost : 0 < (s + 1)*(h*h*w) :=
      Nat.mul_pos (Nat.succ_pos s) (Nat.mul_pos (Nat.mul_pos hh hh) hw)
    have hroom : t*h*h*n < finrank ℂ K := by omega
    obtain ⟨a,b,c,V,hV,hrow⟩ := largeRow ht hh K hroom.le
    let L : K →ₗ[ℂ] (Fin h × Fin h × Fin w → ℂ) :=
      { toFun := fun v q => v.val (a,q.1,q.2.1,q.2.2)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    let K' := L.ker.map K.subtype
    have hdim : s*(h*h*w) + t*h*h*n ≤ finrank ℂ K' := by
      dsimp only [K']
      rw [Submodule.finrank_map_subtype_eq]
      have he := L.finrank_range_add_finrank_ker
      have hb : finrank ℂ L.range ≤ h*h*w := by
        simpa [Nat.mul_assoc] using L.range.finrank_le
      rw [Nat.succ_mul] at hd
      omega
    have hsub (v : Space t h w) (hv : v ∈ K') :
        v ∈ K ∧ ∀ x y, (fun z => v (a,x,y,z)) = (0 : Fin w → ℂ) := by
      obtain ⟨z,hz,rfl⟩ := hv
      refine ⟨z.property,?_⟩
      intro x y
      funext i
      exact congrFun (LinearMap.mem_ker.mp hz) (x,y,i)
    obtain ⟨d,x,y,U,hdinj,hU,hlift⟩ := ih K' hdim
    have ha : a ∉ Set.range d := by
      rintro ⟨i,hi⟩
      have hbot : U i = ⊥ := by
        apply eq_bot_iff.mpr
        intro u hu
        obtain ⟨v,hv,hvu,_⟩ := hlift i u hu
        rw [hi] at hvu
        rw [hvu.symm.trans ((hsub v hv).2 (x i) (y i))]
        exact Submodule.zero_mem _
      have := hU i
      rw [hbot,finrank_bot] at this
      omega
    refine ⟨Fin.cons a d, Fin.cons b x, Fin.cons c y, Fin.cons V U,
      Fin.cons_injective_of_injective ha hdinj, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact hV
      | succ i => rw [Fin.cons_succ]; exact hU i
    · intro i
      cases i using Fin.cases with
      | zero =>
        intro u hu
        simp only [Fin.cons_zero] at hu ⊢
        obtain ⟨v,hv,he⟩ := hrow u hu
        exact ⟨v,hv,he,fun j hj => False.elim (Fin.not_lt_zero j hj)⟩
      | succ i =>
        intro u hu
        simp only [Fin.cons_succ] at hu ⊢
        obtain ⟨v,hv,he,hprev⟩ := hlift i u hu
        refine ⟨v,(hsub v hv).1,he,?_⟩
        intro j hj
        cases j using Fin.cases with
        | zero => simpa using (hsub v hv).2 b c
        | succ j => simpa using hprev j (Fin.succ_lt_succ_iff.mp hj)

end Geo.Pivot

namespace Geo.Pivot
open Module

/-- A single projection is onto on each of a finite family of sufficiently large subspaces. -/
theorem commonProjection {s w n : ℕ} (U : Fin s → Submodule ℂ (Fin w → ℂ))
    (hu : ∀ i, n ≤ finrank ℂ (U i)) :
    ∃ P : (Fin w → ℂ) →ₗ[ℂ] (Fin n → ℂ), ∀ i, ∀ y : Fin n → ℂ, ∃ u ∈ U i, P u = y := by
  induction n with
  | zero =>
    refine ⟨0, fun i y => ⟨0, (U i).zero_mem, ?_⟩⟩
    exact Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨P, hp⟩ := ih fun i => (Nat.le_succ n).trans (hu i)
    -- Each restriction still has a nonzero kernel vector.
    have hk (i : Fin s) : ∃ v ∈ U i, v ≠ 0 ∧ P v = 0 := by
      have hn : ¬ Function.Injective (P.domRestrict (U i)) := by
        intro hinj
        have hd := LinearMap.finrank_le_finrank_of_injective hinj
        rw [finrank_pi, Fintype.card_fin] at hd
        exact (Nat.not_succ_le_self n) ((hu i).trans hd)
      unfold Function.Injective at hn
      push Not at hn
      obtain ⟨x, y, he, hne⟩ := hn
      refine ⟨x.val - y.val, (U i).sub_mem x.property y.property, sub_ne_zero.mpr ?_, ?_⟩
      · exact fun h => hne (Subtype.ext h)
      · rw [map_sub, sub_eq_zero]
        exact he
    choose v hmem hne hzero using hk
    obtain ⟨f, hf⟩ := exists_dual_forall_apply_ne_zero (K := ℂ) v hne
    let ys : Fin n → (Fin w → ℂ) →ₗ[ℂ] ℂ := fun j => (LinearMap.proj j).comp P
    let qs : Fin (n+1) → (Fin w → ℂ) →ₗ[ℂ] ℂ := Fin.cons f ys
    refine ⟨LinearMap.pi qs, ?_⟩
    intro i y
    obtain ⟨u, hu', huP⟩ := hp i (fun j => y j.succ)
    -- Correct the new coordinate without changing any of the previous ones.
    let c := (y 0 - f u) / f (v i)
    refine ⟨u + c • v i, (U i).add_mem hu' ((U i).smul_mem c (hmem i)), ?_⟩
    funext j
    induction j using Fin.cases with
    | zero =>
      simp only [LinearMap.pi_apply, qs, Fin.cons_zero]
      rw [map_add, map_smul, smul_eq_mul, show c * f (v i) = y 0 - f u from
        div_mul_cancel₀ _ (hf i)]
      ring
    | succ j =>
      simp only [LinearMap.pi_apply, qs, Fin.cons_succ, ys, LinearMap.comp_apply,
        LinearMap.proj_apply, map_add, map_smul, huP, hzero, Pi.zero_apply, smul_zero, add_zero]

end Geo.Pivot

namespace Geo.Pivot

open Module

variable {s t h w n r : ℕ}

/-- Correct the projected values in order. Each correction vanishes on every
earlier row, so it leaves all the previous choices unchanged. -/
private lemma interpolateRows (K : Submodule ℂ (Space t h w))
    (d : Fin s → Fin t) (x y : Fin s → Fin h)
    (P : (Fin w → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hs : ∀ i, ∀ u : Fin n → ℂ, ∃ v ∈ K,
      P (fun c => v (d i, x i, y i, c)) = u ∧
      ∀ j, j < i → (fun c => v (d j, x j, y j, c)) = (0 : Fin w → ℂ))
    (u : Fin n → ℂ) :
    ∃ v ∈ K, ∀ j, P (fun c => v (d j, x j, y j, c)) = u := by
  let row (j : Fin s) (v : Space t h w) : Fin w → ℂ := fun c => v (d j, x j, y j, c)
  have aux (m : ℕ) (hm : m ≤ s) :
      ∃ v ∈ K, ∀ j : Fin s, j.val < m → P (row j v) = u := by
    induction m with
    | zero =>
      exact ⟨0, K.zero_mem, fun j hj => (Nat.not_lt_zero j.val hj).elim⟩
    | succ m ih =>
      let i : Fin s := ⟨m, hm⟩
      obtain ⟨v, hv, hv'⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨z, hz, hnew, hold⟩ := hs i (u - P (row i v))
      refine ⟨v + z, K.add_mem hv hz, ?_⟩
      intro j hj
      change P (row j v + row j z) = u
      rw [map_add]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
      · have hzero : row j z = 0 := hold j hlt
        rw [hv' j hlt, hzero, map_zero, add_zero]
      · have hji : j = i := Fin.ext heq
        subst j
        change P (row i z) = u - P (row i v) at hnew
        rw [hnew, add_comm, sub_add_cancel]
  obtain ⟨v, hv, h⟩ := aux s (le_refl s)
  exact ⟨v, hv, fun j => h j j.isLt⟩

/-- A common projection on triangular pivots produces a crossing on the
selected blocks without increasing the number of terms in either cut. -/
theorem projectedCrossing (K : Submodule ℂ (Space t h w))
    (E F : Fin r → Side t h → Fin w → ℂ) (hc : ∀ v ∈ K, Captured E F v)
    (d : Fin s → Fin t) (x y : Fin s → Fin h) (hd : Function.Injective d)
    (P : (Fin w → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hs : ∀ i, ∀ u : Fin n → ℂ, ∃ v ∈ K,
      P (fun c => v (d i, x i, y i, c)) = u ∧
      ∀ j, j < i → (fun c => v (d j, x j, y j, c)) = (0 : Fin w → ℂ)) :
    Crossing s n r := by
  classical
  let e (i c : Fin n) : ℂ := if i = c then 1 else 0
  choose v hv hrow using fun i => interpolateRows K d x y P hs (e i)
  have caps : ∀ i, Captured E F (v i) := fun i => hc _ (hv i)
  unfold Captured at caps
  choose p q hcuts using caps
  refine ⟨fun l b => P (E l (d b, y b)), fun l a => P (F l (d a, x a)),
    fun i l a => p i l (d a, x a), fun i l b => q i l (d b, y b), ?_⟩
  intro i a b c
  have hvec (A B : Side t h) :
      (fun k => expand (v i) A B k) =
        (∑ l, p i l A • E l B) + ∑ l, q i l B • F l A := by
    funext k
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcuts i A B k
  have hval := congrArg (fun f : Fin w → ℂ => P f c) (hvec (d a, x a) (d b, y b))
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at hval
  rw [← hval]
  by_cases hab : a = b
  · subst b
    simp only [expand, ite_true, and_true]
    rw [hrow]
  · have hne : d a ≠ d b := fun heq => hab (hd heq)
    simp [expand, hab, hne]
    change 0 = P 0 c
    simp

end Geo.Pivot

/-
Jin Xie (@DrJinXIE), 2026. Developed with OpenAI Codex. Apache-2.0.
The reduction below uses a linear threshold with an unbounded coefficient.
The geometric obstruction is an explicit hypothesis.
-/

namespace Geo.Pivot
open Module OMA.S_mo_444412 RankAux
noncomputable section
variable {t h w r : ℕ}

/-- Padding either sum by zero makes it enough to rule out a single length. -/
theorem pad {b : ℕ} (hr : r ≤ b) (H : Crossing t w r) : Crossing t w b := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨E,F,P,Q,he⟩ := H
  let extend (f : Fin r → Fin t → Fin w → ℂ) : Fin (r+l) → Fin t → Fin w → ℂ :=
    Fin.addCases f (fun _ => 0)
  let ext (p : Fin w → Fin r → Fin t → ℂ) (i : Fin w) : Fin (r+l) → Fin t → ℂ :=
    Fin.addCases (p i) (fun _ => 0)
  refine ⟨extend E,extend F,ext P,ext Q,?_⟩
  intro i a b c
  rw [he]
  simp [Fin.sum_univ_add, extend, ext]

/-- It is enough that the crossing length divided by the larger side be unbounded. -/
def Unbounded : Prop :=
  ∀ C : ℕ, ∃ n : ℕ, 0 < n ∧ ¬ Crossing (n*n) n (C*(n*n))

/-- Restricting the two small labels preserves the same number of products. -/
theorem width_le {a : ℕ} (ha : a ≤ w) (H : Crossing t w r) : Crossing t a r := by
  obtain ⟨E,F,P,Q,he⟩ := H
  refine ⟨fun l b c => E l b (Fin.castLE ha c), fun l b c => F l b (Fin.castLE ha c),
    fun i => P (Fin.castLE ha i), fun i => Q (Fin.castLE ha i), ?_⟩
  intro i b d c
  simpa using he (Fin.castLE ha i) b d (Fin.castLE ha c)

/-- The verified polynomial lower bound supplies this sufficient condition. -/
theorem of_bound (H : CrossingBound) : Unbounded := by
  intro C
  obtain ⟨L,hL⟩ := H
  let k := max 1 (max L C)
  have hk : 0 < k := by unfold k; omega
  have hC : C ≤ k := by unfold k; omega
  refine ⟨k^40, pow_pos hk _, ?_⟩
  rw [show k^40*k^40=k^80 by ring]
  intro hyp
  have hpad : C*k^80 ≤ k^84 := by
    calc
      _ ≤ k*k^80 := Nat.mul_le_mul_right _ hC
      _ = k^81 := by ring
      _ ≤ k^84 := Nat.pow_le_pow_right hk (by decide)
  have hv := pad hpad (width_le (Nat.pow_le_pow_right hk (show 39 ≤ 40 by decide)) hyp)
  exact (Nat.lt_irrefl _) (hL k (by unfold k; omega) _ (by positivity) hv)

/-- A rank deficit leaves enough directions to select n² independent blocks
and preserve n simultaneous output coordinates in each selected block. -/
lemma room {k g n t r D : ℕ} (hk : 0 < k) (hg : g = 2*k*n) (ht : t = (g*k)*(g*k))
    (hd : t*k*k*g ≤ D+r*g) (hs : k*r+t*k*k < k*(t*k*k)) :
    (n*n)*(k*k*g) + t*k*k*n ≤ D := by
  have hgt : n*n*g ≤ t*n := by
    have hk3 : 1 ≤ k^3 := Nat.one_le_pow _ _ hk
    have hh := Nat.mul_le_mul_left (2*k*n^3) hk3
    rw [ht,hg]
    nlinarith only [hh, Nat.zero_le (2*k^4*n^3)]
  have h₁ : (n*n)*(k*k*g) ≤ t*k*k*n := by
    linarith only [Nat.mul_le_mul_right (k*k) hgt]
  have h₂ : 2*(t*k*k*n) ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ hk
    have h₃ := Nat.mul_le_mul_left k hd
    have h₄ := Nat.mul_le_mul_right g hs.le
    rw [hg] at h₃ h₄
    linarith only [h₃,h₄]
  omega

def Extract : Prop :=
  ∀ {s t h w n r : ℕ}, 0 < n → 0 < t → 0 < h → 0 < w →
    ∀ (K : Submodule ℂ (Space t h w))
      (E F : Fin r → Side t h → Fin w → ℂ),
      s*(h*h*w)+t*h*h*n ≤ finrank ℂ K →
      (∀ v ∈ K, Captured E F v) → Crossing s n r

theorem witnesses (ex : Extract) (lower : Unbounded) : RatioTest.Witnesses := by
  intro M
  let k := M+1
  have hk₀ : 0 < k := by unfold k; omega
  have hMk : M ≤ k := by unfold k; omega
  obtain ⟨n,hn,hcut⟩ := lower (4*k^6)
  let g := 2*k*n
  have hg : 0 < g := by positivity
  have ht : 0 < g*k*k := by positivity
  have he : ((g*k)*(g*k))*k*k=(g*k*k)*(g*k*k) := by ring
  obtain ⟨s,D,hD⟩ := independent_deriv (Key (((g*k)*(g*k))) k (g))
  obtain ⟨c,U,α,β,z,I,hy⟩ := relabel
    (n:=(g*k*k)) (g:=g) (b:=(g*k)) (by ring) (by ring) (by ring) s
  let Y := Aggregate.Y U U α β z
  obtain ⟨x,hx⟩ := Rectangle.rectangle (k*(g*k*k)) ((g*k*k)) ((g*k*k))
  refine ⟨k,(g*k*k)*(g*k*k),_,_,_,_,_,_,Aggregate.X x,Y,hMk,
    Nat.mul_pos ht ht,first_bound ht hx,?_,?_⟩
  · obtain ⟨u,v,z',hd⟩ := decomp Y
    obtain ⟨K,E,F,hdim,hcap⟩ :=
      differential s D hD (fun l p => u l (I p)) (fun l q => v l (I q)) z'
        (fun p q j => (hy p q j).symm.trans (hd (I p) (I q) j))
    rw [← he]
    by_contra! hs
    have hj := room (n:=n) hk₀ (show g = 2*k*n from rfl) rfl hdim hs
    have hX := ex hn (by positivity) hk₀ hg K E F hj hcap
    apply hcut
    refine pad ?_ hX
    have hr : rank Y ≤ (g*k)*(g*k)*k*k := by
      by_contra! h
      have hj' := Nat.mul_le_mul_left k h.le
      omega
    exact hr.trans (by unfold g; exact le_of_eq (by ring))
  · have hagg := Nat.mul_le_mul_left k (Aggregate.aggregate x U U α β z)
    rw [show (g*k*k)*(g*k*k)+k*(g*k*k)*g+(g*k*k)*g+2*(g*k*k)*(g*k) =
      (g*k*k)*(g*k*k) + (k*(g*k*k)*g+(g*k*k)*g+2*(g*k*k)*(g*k)) by omega, Nat.mul_add k ((g*k*k)*(g*k*k))] at hagg
    apply hagg.trans
    apply Nat.add_le_add_left
    have hsmall : g^2*k^3 ≤ g^2*k^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk₀ (by decide))
    linarith only [hsmall]

end
end Geo.Pivot

namespace Geo.Pivot
open OMA.S_mo_444412

/-- Select distinct block indices. The same linear map works on every selected
row. The triangular lifts then give all diagonal entries of the crossing. -/
theorem extraction : Extract := by
  intro s t h w n r hn ht hh hw K E F hd hc
  obtain ⟨d,x,y,U,hinj,hr,hl⟩ := selectRows hn ht hh hw K hd
  obtain ⟨P,hP⟩ := commonProjection U hr
  apply projectedCrossing K E F hc d x y hinj P
  intro i z
  obtain ⟨u,hu,he⟩ := hP i z
  obtain ⟨v,hv,hvu,hpre⟩ := hl i u hu
  exact ⟨v,hv,by rw [hvu,he],hpre⟩

theorem negative_of_unbounded (lower : Unbounded) :
    ¬ (∃ ε : ℝ, 0 < ε ∧ ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (T₁ : Tensor3 a₁ b₁ c₁)
    (T₂ : Tensor3 a₂ b₂ c₂), (1 / 2 + ε) * ((rank T₁ : ℝ) + rank T₂) ≤ rank (dsum T₁ T₂)) :=
  RatioTest.negative (witnesses extraction lower)

end Geo.Pivot

namespace Geo
open OMA.S_mo_444412

theorem build_pair (lower : CrossingBound) : RatioTest.Witnesses :=
  Pivot.witnesses Pivot.extraction (Pivot.of_bound lower)

theorem negative_of_crossing (lower : CrossingBound) :
    ¬ (∃ ε : ℝ, 0 < ε ∧ ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (T₁ : Tensor3 a₁ b₁ c₁)
    (T₂ : Tensor3 a₂ b₂ c₂), (1 / 2 + ε) * ((rank T₁ : ℝ) + rank T₂) ≤ rank (dsum T₁ T₂)) :=
  RatioTest.negative (build_pair lower)

end Geo
