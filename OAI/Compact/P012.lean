module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Basic.Countable.Basic
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Order.Module.Rat
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Geometry.Convex.Cone.Pointed
public import OAI.Compact.P007
public import OAI.Compact.P005
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import OAI.Compact.P009
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

-- ORIGINAL MODULE OAI.Computability.VPVNP.SpectralPolynomialBound
section


/-!
# Contraction bounds for polynomials in tensor generators

In Theorem 2.4 of *VP and VNP differ over every field*, a contraction of
each monomial in the generators satisfies its own target bound. Expanding
the direct sums and tensor powers on the right of the comparison gives a
polynomial with natural coefficients. Subadditivity and the bound for
copies extend the monomial estimates to this whole polynomial.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- A subadditive function with a bound on copies respects the target
bound for every natural-coefficient polynomial in the generators, provided
it respects the bound on each coefficient-one monomial. -/
theorem polynomial_target_bound {ι S : Type*} [CommSemiring S]
    (Φ : S → ℝ) (G : ι → S) (target : ι → ℝ)
    (hadd : ∀ x y, Φ (x + y) ≤ Φ x + Φ y)
    (hcopies : ∀ (n : ℕ) (x : S), Φ ((n : S) * x) ≤ (n : ℝ) * Φ x)
    (hmonomial : ∀ d : ι →₀ ℕ,
      Φ (d.prod fun i k => G i ^ k) ≤ d.prod fun i k => target i ^ k)
    (p : MvPolynomial ι ℕ) :
    Φ (MvPolynomial.aeval G p) ≤ MvPolynomial.aeval target p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d n =>
    simp only [MvPolynomial.aeval_monomial]
    exact (hcopies n _).trans (mul_le_mul_of_nonneg_left (hmonomial d) n.cast_nonneg)
  | add p q hp hq =>
    simp only [map_add]
    exact (hadd _ _).trans (add_le_add hp hq)

end Spectral

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0019x0
section


-- SOURCE OAI.Computability.VPVNP.SpectralLocalizationRing
section
/-!
# Additive group completion for the spectral localization

We pass from a commutative semiring to a ring by forming formal differences.
Multiplication extends by additivity in each variable, even when addition in
the original semiring is noncancellative.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

noncomputable section

/-- The additive Grothendieck group of a semiring, equipped below with the induced ring structure. -/
def G (S : Type*) [CommSemiring S] := Algebra.GrothendieckAddGroup S
deriving AddCommGroup

variable {S : Type*} [CommSemiring S]

abbrev incl : S →+ G S := Algebra.GrothendieckAddGroup.of

theorem exists_sub_incl (z : G S) : ∃ a b : S, z = incl a - incl b := by
  obtain ⟨⟨a, b⟩, h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid S)).surj z
  exact ⟨a, b, eq_sub_iff_add_eq.mpr h⟩

def lift {A : Type*} [AddCommGroup A] (f : S →+ A) : G S →+ A :=
  Algebra.GrothendieckAddGroup.lift f

private theorem lift_incl {A : Type*} [AddCommGroup A] (f : S →+ A) (x : S) :
    lift f (incl x) = f x :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply f) x

def product : G S →+ G S →+ G S :=
  lift (lift ((AddMonoidHom.mul : S →+ S →+ S).compr₂ incl)).flip

theorem product_incl (a b : S) : product (incl a) (incl b) = incl (a * b) := by
  unfold product
  rw [lift_incl]
  change lift ((AddMonoidHom.mul : S →+ S →+ S).compr₂ incl) (incl b) a = _
  rw [lift_incl]
  exact congrArg incl (mul_comm b a)

instance : CommRing (G S) where
  __ := (inferInstance : AddCommGroup (G S))
  mul := fun a b => product a b
  one := incl 1
  zero_mul a := DFunLike.congr_fun (map_zero product) a
  mul_zero a := map_zero (product a)
  left_distrib a b c := map_add (product a) b c
  right_distrib a b c := DFunLike.congr_fun (map_add product a b) c
  one_mul x := by
    change product (incl (1 : S)) x = x
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    simp only [map_sub, product_incl, one_mul]
  mul_one x := by
    change product x (incl (1 : S)) = x
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    simp only [map_sub, AddMonoidHom.sub_apply, product_incl, mul_one]
  mul_comm x y := by
    change product x y = product y x
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    obtain ⟨c, d, rfl⟩ := exists_sub_incl y
    simp only [map_sub, AddMonoidHom.sub_apply, product_incl, mul_comm a, mul_comm b]
    abel
  mul_assoc x y z := by
    change product (product x y) z = product x (product y z)
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    obtain ⟨c, d, rfl⟩ := exists_sub_incl y
    obtain ⟨e, f, rfl⟩ := exists_sub_incl z
    simp only [map_sub, AddMonoidHom.sub_apply, product_incl, mul_assoc]

/-- The canonical semiring homomorphism to the ring of differences. -/
def toG : S →+* G S where
  __ := incl
  map_one' := rfl
  map_mul' a b := (product_incl a b).symm

/-- Two generators agree exactly when adding a common semiring element makes them equal. -/
theorem toG_eq_iff (a b : S) : toG a = toG b ↔ ∃ w : S, a + w = b + w := by
  change AddLocalization.addMonoidOf ⊤ a = AddLocalization.addMonoidOf ⊤ b ↔ _
  rw [AddSubmonoid.LocalizationMap.eq_iff_exists]
  simp [add_comm a, add_comm b]

/-- Every element of the completion is a difference of two generators. -/
theorem exists_sub (z : G S) : ∃ a b : S, z = toG a - toG b := exists_sub_incl z

instance [Countable S] : Countable (G S) := by
  apply Function.Surjective.countable (f := fun p : S × S => toG p.1 - toG p.2)
  intro z
  obtain ⟨a, b, h⟩ := exists_sub z
  exact ⟨(a, b), h.symm⟩

end

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralSeparation
section
/-!
# Separation by a rational-linear state

Appendix A.1 of *VP and VNP differ over every field* works with a rational cone
in the localized tensor algebra. For a vector `z` outside the cone, adjoining
`-z` preserves exclusion of the negative order unit. A positive extension from
the rational order-unit line to the whole space then has value at most zero at `z`.

The scalar coefficients of the linear maps are rational. Their values lie in
`ℝ`, where the supremum needed to choose a value in a new direction exists.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Set Submodule

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

/-- Extend a positive rational-linear functional in one new direction. -/
theorem rational_extension_step (s : PointedCone ℚ E) (f : E →ₗ.[ℚ] ℝ)
    (nonneg : ∀ x : f.domain, (x : E) ∈ s → 0 ≤ f x)
    (dense : ∀ y, ∃ x : f.domain, (x : E) + y ∈ s) (hdom : f.domain ≠ ⊤) :
    ∃ g, f < g ∧ ∀ x : g.domain, (x : E) ∈ s → 0 ≤ g x := by
  obtain ⟨y, _, hy⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hdom)
  let lows : Set ℝ := {u | ∃ a : f.domain, (a : E) + y ∈ s ∧ u = -f a}
  have compat (a b : f.domain) (ha : (a : E) + y ∈ s) (hb : (b : E) - y ∈ s) :
      -f a ≤ f b := by
    have hab : ((a + b : f.domain) : E) ∈ s := by
      have h := s.add_mem ha hb
      rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero] at h
      exact h
    exact neg_le_iff_add_nonneg.mpr (by simpa only [f.map_add, add_comm] using nonneg _ hab)
  have upper (b : f.domain) (hb : (b : E) - y ∈ s) : f b ∈ upperBounds lows := by
    rintro _ ⟨a, ha, rfl⟩
    exact compat a b ha hb
  obtain ⟨b, hb⟩ := dense (-y)
  have bound : BddAbove lows := ⟨f b, upper b (by simpa only [sub_eq_add_neg] using hb)⟩
  obtain ⟨a, ha⟩ := dense y
  have inhabited : lows.Nonempty := ⟨-f a, a, ha, rfl⟩
  let c := sSup lows
  have lower_value (x : f.domain) (hx : (x : E) + y ∈ s) : 0 ≤ f x + c :=
    neg_le_iff_add_nonneg'.mp (le_csSup bound ⟨x, hx, rfl⟩)
  have upper_value (x : f.domain) (hx : (x : E) - y ∈ s) : 0 ≤ f x - c :=
    sub_nonneg.mpr (csSup_le inhabited (upper x hx))
  refine ⟨f.supSpanSingleton y c hy, lt_of_le_of_ne (f.left_le_sup _ _) ?_, ?_⟩
  · intro heq
    apply hy
    rw [heq, LinearPMap.domain_supSpanSingleton]
    exact mem_sup_right (mem_span_singleton_self _)
  · rintro ⟨z, hz⟩ hcone
    obtain ⟨x, hx, z', hz', rfl⟩ := mem_sup.mp hz
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp hz'
    change x + r • y ∈ s at hcone
    rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ _ hx, RingHom.id_apply]
    let u : f.domain := ⟨x, hx⟩
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · let t := -r
      have ht : 0 < t := neg_pos.mpr hr
      have ht' : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
      have hnorm : ((t⁻¹ • u : f.domain) : E) - y ∈ s := by
        apply (s.smul_mem_iff ht).mp
        simpa only [Submodule.coe_smul, smul_sub, smul_smul, ht', one_smul, t, neg_smul,
          sub_neg_eq_add] using hcone
      have hval := smul_nonneg ht.le (upper_value (t⁻¹ • u) hnorm)
      simpa only [smul_sub, f.map_smul, RingHom.id_apply, smul_smul, ht', one_smul, t, neg_smul,
        sub_neg_eq_add] using hval
    · simpa only [zero_smul, add_zero] using
        (nonneg u (by simpa only [zero_smul, add_zero] using hcone))
    · have hr' : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
      have hnorm : ((r⁻¹ • u : f.domain) : E) + y ∈ s := by
        apply (s.smul_mem_iff hr).mp
        simpa only [Submodule.coe_smul, smul_add, smul_smul, hr', one_smul] using hcone
      have hval := smul_nonneg hr.le (lower_value (r⁻¹ • u) hnorm)
      simpa only [smul_add, f.map_smul, RingHom.id_apply, smul_smul, hr', one_smul] using hval

/-- An increasing chain of positive partial functionals is positive on the union
of its domains. -/
private theorem chain_positive (P : PointedCone ℚ E) (c : Set (E →ₗ.[ℚ] ℝ))
    (hne : c.Nonempty) (hc : DirectedOn (· ≤ ·) c)
    (hpos : ∀ p ∈ c, ∀ x : p.domain, (x : E) ∈ P → 0 ≤ p x) :
    ∀ x : (LinearPMap.sSup c hc).domain, (x : E) ∈ P → 0 ≤ LinearPMap.sSup c hc x := by
  rintro ⟨x, hx⟩ hPx
  obtain ⟨p, hpc, hpx⟩ := (LinearPMap.mem_domain_sSup_iff hne hc).mp hx
  rw [LinearPMap.sSup_apply hc hpc ⟨x, hpx⟩]
  exact hpos p hpc ⟨x, hpx⟩ hPx

/-- A real-valued positive functional on a rational subspace extends whenever
the subspace contains a translate of every vector into the cone. -/
theorem rational_riesz_extension (P : PointedCone ℚ E) (p : E →ₗ.[ℚ] ℝ)
    (hp : ∀ x : p.domain, (x : E) ∈ P → 0 ≤ p x)
    (hdense : ∀ y : E, ∃ x : p.domain, (x : E) + y ∈ P) :
    ∃ f : E →ₗ[ℚ] ℝ, (∀ x : p.domain, f x = p x) ∧ ∀ x ∈ P, 0 ≤ f x := by
  let positive := {q : E →ₗ.[ℚ] ℝ | ∀ x : q.domain, (x : E) ∈ P → 0 ≤ q x}
  have hub : ∀ c ⊆ positive, IsChain (· ≤ ·) c → ∀ q ∈ c,
      ∃ b ∈ positive, ∀ r ∈ c, r ≤ b := by
    intro c hsub hchain q hqc
    refine ⟨LinearPMap.sSup c hchain.directedOn, ?_, fun _ hr => LinearPMap.le_sSup _ hr⟩
    exact chain_positive P c ⟨q, hqc⟩ hchain.directedOn fun _ hr => hsub hr
  obtain ⟨q, hpq, hq, hmax⟩ := zorn_le_nonempty₀ positive hub p hp
  have htop : q.domain = ⊤ := by
    by_contra hproper
    have hcofinal (y : E) : ∃ x : q.domain, (x : E) + y ∈ P := by
      obtain ⟨x, hx⟩ := hdense y
      exact ⟨⟨x, hpq.1 x.property⟩, hx⟩
    obtain ⟨r, hqr, hr⟩ := rational_extension_step P q hq hcofinal hproper
    exact hqr.not_ge (hmax hr hqr.le)
  let inc : E →ₗ[ℚ] q.domain := LinearMap.id.codRestrict q.domain (fun x => htop ▸ trivial)
  refine ⟨q.toFun.comp inc, ?_, ?_⟩
  · intro x
    exact (hpq.2 (y := inc (x : E)) rfl).symm
  · intro x hx
    exact hq (inc x) hx

/-- The cone obtained by adjoining the ray generated by `-z` to `P`. -/
def augmentCone (P : PointedCone ℚ E) (z : E) : PointedCone ℚ E :=
  P ⊔ PointedCone.hull ℚ {-z}

theorem le_augmentCone (P : PointedCone ℚ E) (z : E) : P ≤ augmentCone P z :=
  le_sup_left

theorem neg_mem_augmentCone (P : PointedCone ℚ E) (z : E) : -z ∈ augmentCone P z :=
  (show PointedCone.hull ℚ {-z} ≤ augmentCone P z from le_sup_right)
    (PointedCone.subset_hull (Set.mem_singleton (-z)))

theorem mem_augmentCone_iff {P : PointedCone ℚ E} {z x : E} :
    x ∈ augmentCone P z ↔ ∃ p ∈ P, ∃ r : ℚ, 0 ≤ r ∧ p - r • z = x := by
  rw [augmentCone, Submodule.mem_sup]
  constructor
  · rintro ⟨p, hp, y, hy, h⟩
    obtain ⟨r, hr, rfl⟩ := PointedCone.mem_hull_singleton.mp hy
    exact ⟨p, hp, r, hr, by simpa [sub_eq_add_neg] using h⟩
  · rintro ⟨p, hp, r, hr, rfl⟩
    exact ⟨p, hp, r • (-z), PointedCone.mem_hull_singleton.mpr ⟨r, hr, rfl⟩,
      by simp [sub_eq_add_neg]⟩

/-- If `z` lies outside the cone, adjoining `-z` still excludes the negative order unit. -/
theorem neg_notMem_augmentCone {P : PointedCone ℚ E} {e z : E}
    (he : e ∈ P) (hne : -e ∉ P) (hz : z ∉ P) : -e ∉ augmentCone P z := by
  intro h
  obtain ⟨p, hp, r, hr, hrepr⟩ := mem_augmentCone_iff.mp h
  rcases eq_or_lt_of_le hr with hzero | hpos
  · subst r
    simp only [zero_smul, sub_zero] at hrepr
    exact hne (hrepr ▸ hp)
  · have hrz : r • z = p + e := by
      rw [sub_eq_iff_eq_add] at hrepr
      rw [hrepr]
      simp [add_comm]
    apply hz
    apply (PointedCone.smul_mem_iff P hpos).mp
    exact hrz ▸ P.add_mem hp he

/-- The functional on the order-unit line sends a rational multiple of the unit
to its coefficient. Cone positivity and the order-unit property make this line
a suitable initial domain for positive extension. -/
theorem exists_orderUnitLine (P : PointedCone ℚ E) (e : E)
    (hne : -e ∉ P) (horder : ∀ y : E, ∃ n : ℕ, n • e + y ∈ P) :
    ∃ f : E →ₗ.[ℚ] ℝ, ∃ he : e ∈ f.domain,
      f ⟨e, he⟩ = 1 ∧
      (∀ x : f.domain, (x : E) ∈ P → 0 ≤ f x) ∧
      ∀ y : E, ∃ x : f.domain, (x : E) + y ∈ P := by
  have h0 : e ≠ 0 := by
    rintro rfl
    exact hne (by simpa only [neg_zero] using P.zero_mem)
  let f : E →ₗ.[ℚ] ℝ := LinearPMap.mkSpanSingleton e 1 h0
  have he : e ∈ f.domain := Submodule.mem_span_singleton_self e
  refine ⟨f, he, LinearPMap.mkSpanSingleton_apply ℚ ℚ h0 1, ?_, ?_⟩
  · rintro ⟨x, hx⟩ hP
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hr : 0 ≤ r := by
      by_contra! hneg
      apply hne
      have hsc : 0 ≤ -r⁻¹ := neg_nonneg.mpr (inv_nonpos.mpr hneg.le)
      have hs := P.smul_mem hsc hP
      simpa [smul_smul, neg_mul, inv_mul_cancel₀ hneg.ne] using hs
    change 0 ≤ LinearPMap.mkSpanSingleton' e (1 : ℝ) _ ⟨r • e, hx⟩
    rw [LinearPMap.mkSpanSingleton'_apply, RingHom.id_apply, Rat.smul_def, mul_one]
    exact_mod_cast hr
  · intro y
    obtain ⟨n, hn⟩ := horder y
    exact ⟨⟨n • e, f.domain.nsmul_mem he n⟩, hn⟩

/-- A vector outside the rational order-unit cone admits a normalized
nonnegative functional whose value on the vector is at most zero. -/
theorem separate_order_unit (P : PointedCone ℚ E) (e z : E) (he : e ∈ P)
    (hneg : -e ∉ P) (horder : ∀ x : E, ∃ n : ℕ, n • e + x ∈ P) (hz : z ∉ P) :
    ∃ f : E →ₗ[ℚ] ℝ, f e = 1 ∧ (∀ x ∈ P, 0 ≤ f x) ∧ f z ≤ 0 := by
  let Q := augmentCone P z
  have hQneg : -e ∉ Q := neg_notMem_augmentCone he hneg hz
  have hQorder (x : E) : ∃ n : ℕ, n • e + x ∈ Q := by
    obtain ⟨n, hn⟩ := horder x
    exact ⟨n, le_augmentCone P z hn⟩
  obtain ⟨p, hep, hpone, hppos, hpdense⟩ := exists_orderUnitLine Q e hQneg hQorder
  obtain ⟨f, hfp, hfpos⟩ := rational_riesz_extension Q p hppos hpdense
  have hfe : f e = 1 := (hfp ⟨e, hep⟩).trans hpone
  refine ⟨f, hfe, fun x hx => hfpos x (le_augmentCone P z hx), ?_⟩
  simpa only [map_neg, neg_nonneg] using hfpos (-z) (neg_mem_augmentCone P z)

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralStates
section
/-! # Extreme positive states in spectral comparison

In Appendix A.1 the localization has an order unit. Its rational-linear
positive functionals normalized at the unit form a compact subset of the
space of real-valued functions, with the topology of pointwise convergence.
An extreme such functional is multiplicative on the tensor generators.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Set

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Real-valued rational-linear functionals normalized to one at the unit and nonnegative on
the specified cone. -/
def states (P : PointedCone ℚ A) : Set (A → ℝ) :=
  {f | f 1 = 1 ∧ (∀ x y, f (x + y) = f x + f y) ∧
    (∀ (r : ℚ) x, f (r • x) = r • f x) ∧ ∀ x ∈ P, 0 ≤ f x}

/-- The rational-linear map underlying a normalized positive state on the cone. -/
def stateLinearMap {P : PointedCone ℚ A} {f : A → ℝ} (hf : f ∈ states P) : A →ₗ[ℚ] ℝ where
  toFun := f
  map_add' := hf.2.1
  map_smul' := hf.2.2.1

theorem states_isClosed (P : PointedCone ℚ A) : IsClosed (states P) := by
  unfold states
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_eq (continuous_apply 1) continuous_const).inter ?_
  refine (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
    (continuous_apply (x + y)) (by fun_prop)).inter ?_
  refine (isClosed_iInter fun (r : ℚ) => isClosed_iInter fun (x : A) =>
    isClosed_eq (continuous_apply (r • x)) (by fun_prop)).inter ?_
  exact isClosed_iInter fun (x : A) => isClosed_iInter fun (_ : x ∈ P) =>
    isClosed_le continuous_const (continuous_apply x)

theorem states_isCompact (P : PointedCone ℚ A)
    (orderUnit : ∀ x : A, ∃ n : ℕ, n • (1 : A) + x ∈ P) : IsCompact (states P) := by
  choose bound hb using orderUnit
  refine (isCompact_univ_pi fun (x : A) =>
    isCompact_Icc (a := -(bound x : ℝ)) (b := (bound (-x) : ℝ))).of_isClosed_subset
    (states_isClosed P) ?_
  intro f hf x _
  let L := stateLinearMap hf
  have h1 : L 1 = 1 := hf.1
  have hpos (a : A) : 0 ≤ L (bound a • (1 : A) + a) := hf.2.2.2 _ (hb a)
  have hlo := hpos x
  have hhi := hpos (-x)
  simp only [map_add, map_neg] at hlo hhi
  rw [map_nsmul L, h1, nsmul_eq_mul, mul_one] at hlo hhi
  change -(bound x : ℝ) ≤ L x ∧ L x ≤ bound (-x)
  constructor <;> linarith

/-- A minimizing face contains a state extreme in the original set. -/
theorem exists_extreme_state_le (P : PointedCone ℚ A)
    (orderUnit : ∀ x : A, ∃ n : ℕ, n • (1 : A) + x ∈ P)
    (z : A) {f₀ : A → ℝ} (hf₀ : f₀ ∈ states P) :
    ∃ f ∈ (states P).extremePoints ℝ, f z ≤ f₀ z := by
  let s := states P
  let face := {f ∈ s | ∀ g ∈ s, -g z ≤ -f z}
  have exposed : IsExposed ℝ s face := fun _ => ⟨-ContinuousLinearMap.proj z, rfl⟩
  have comp := states_isCompact P orderUnit
  obtain ⟨g, hg, hmax⟩ := comp.exists_isMaxOn ⟨f₀, hf₀⟩ (continuous_apply z).neg.continuousOn
  obtain ⟨f, h⟩ := (exposed.isCompact comp).extremePoints_nonempty ⟨g, hg, hmax⟩
  exact ⟨f, exposed.isExtreme.extremePoints_subset_extremePoints h,
    neg_le_neg_iff.mp (h.1.2 _ hf₀)⟩

private theorem reweighted_state {P : PointedCone ℚ A} {f : A → ℝ} (hf : f ∈ states P)
    (u : A) (hu : 0 < f u) (hstable : ∀ x ∈ P, u * x ∈ P) :
    (fun x => f (u * x) / f u) ∈ states P := by
  refine ⟨by simp [hu.ne'], fun x y => ?_, fun r x => ?_, fun x hx => ?_⟩
  · dsimp only
    rw [mul_add, hf.2.1, add_div]
  · dsimp only
    rw [mul_smul_comm, hf.2.2.1]
    simp [Rat.smul_def, mul_div_assoc]
  · exact div_nonneg (hf.2.2.2 _ (hstable x hx)) hu.le

/-- Splitting the unit into two positive multipliers makes both reweighted
states coincide with an extreme state. This is the multiplicativity step of A.1. -/
theorem extreme_state_mul_of_split {P : PointedCone ℚ A} {f : A → ℝ}
    (he : f ∈ (states P).extremePoints ℝ) {u v : A} (huv : u + v = 1)
    (hu : 0 < f u) (hv : 0 < f v)
    (su : ∀ x ∈ P, u * x ∈ P) (sv : ∀ x ∈ P, v * x ∈ P) :
    (∀ x, f (u*x) = f u * f x) ∧ ∀ x, f (v*x) = f v * f x := by
  let g := fun x => f (u*x) / f u
  let h := fun x => f (v*x) / f v
  have hf := he.1
  have hg : g ∈ states P := reweighted_state hf u hu su
  have hh : h ∈ states P := reweighted_state hf v hv sv
  have hseg : f ∈ openSegment ℝ g h := by
    refine ⟨f u, f v, hu, hv, by rw [← hf.2.1, huv, hf.1], ?_⟩
    funext x
    change f u * (f (u*x) / f u) + f v * (f (v*x) / f v) = f x
    rw [mul_div_cancel₀ _ hu.ne', mul_div_cancel₀ _ hv.ne', ← hf.2.1, ← add_mul, huv, one_mul]
  have fg := (mem_extremePoints_iff_left.mp he).2 _ hg _ hh hseg
  have fh := (mem_extremePoints_iff_left.mp he).2 _ hh _ hg ((openSegment_symm ℝ g h) ▸ hseg)
  constructor
  · intro x
    have hx : f (u*x) / f u = f x := congrFun fg x
    exact (div_eq_iff hu.ne').mp hx |>.trans (mul_comm _ _)
  · intro x
    have hx : f (v*x) / f v = f x := congrFun fh x
    exact (div_eq_iff hv.ne').mp hx |>.trans (mul_comm _ _)

/-- If `v*s=u`, the split proves multiplicativity on the original element `s`. -/
theorem extreme_state_mul_generator {P : PointedCone ℚ A} {f : A → ℝ}
    (he : f ∈ (states P).extremePoints ℝ) {s u v : A} (huv : u+v=1) (hs : v*s=u)
    (hu : 0 < f u) (hv : 0 < f v)
    (su : ∀ x ∈ P, u*x ∈ P) (sv : ∀ x ∈ P, v*x ∈ P) (x : A) :
    f (s*x) = f s * f x := by
  obtain ⟨hmulu, hmulv⟩ := extreme_state_mul_of_split he huv hu hv su sv
  apply mul_left_cancel₀ hv.ne'
  rw [← hmulv, ← mul_assoc v s x, hs, hmulu, ← mul_assoc, ← hmulv, hs]

end Spectral

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMProgram
section


/-!
# Elementary programs for the burst RAM

A fixed finite instruction table and finite public constants specify the private
word computation of a call in Lemma 10.1. Register operands and instruction
destinations are bounded indices into the fixed machine. Private and external
addresses are full words. Private memory and registers start at zero on each
call, while the persistent input is separately available to its instructions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM.PrivateRAM

open VPVNP.BurstRAM

/-- Arithmetic uses reduction modulo the word modulus. Division and remainder
use Lean's natural-number conventions on a zero divisor. Shifts by at least
the word width have value zero. -/
inductive BinaryOp where
  | add | sub | mul | div | mod | bitAnd | bitOr | bitXor | shiftLeft | shiftRight
  deriving DecidableEq

variable {w p r k : ℕ}

/-- Evaluate a binary arithmetic or bitwise opcode on width-w words. Arithmetic results are
word-sized, and a shift by at least the word width yields zero. -/
def BinaryOp.eval : BinaryOp → Word w → Word w → Word w
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => Fin.ofNat _ (x.val / y.val)
  | .mod, x, y => Fin.ofNat _ (x.val % y.val)
  | .bitAnd, x, y => Fin.ofNat _ (x.val &&& y.val)
  | .bitOr, x, y => Fin.ofNat _ (x.val ||| y.val)
  | .bitXor, x, y => Fin.ofNat _ (x.val ^^^ y.val)
  | .shiftLeft, x, y => if y.val < w then Fin.ofNat _ (x.val <<< y.val) else 0
  | .shiftRight, x, y => if y.val < w then Fin.ofNat _ (x.val >>> y.val) else 0

/-- Each instruction has constant arity. The conditional tests and branch
choices designate two program counters; every other continuing instruction
designates one. -/
inductive Instr (w p r k : ℕ) where
  | constant (dst : Fin r) (value : Word w) (next : Fin p)
  | publicWord (dst : Fin r) (index : Fin k) (next : Fin p)
  | stateWord (dst : Fin r) (next : Fin p)
  | copy (dst src : Fin r) (next : Fin p)
  | binary (op : BinaryOp) (dst lhs rhs : Fin r) (next : Fin p)
  | loadPrivate (dst addr : Fin r) (next : Fin p)
  | storePrivate (addr src : Fin r) (next : Fin p)
  | jumpEq (lhs rhs : Fin r) (yes no : Fin p)
  | jumpLt (lhs rhs : Fin r) (yes no : Fin p)
  | choose (yes no : Fin p)
  | readExternal (dst addr : Fin r) (next : Fin p)
  | writeExternal (addr src : Fin r) (next : Fin p)
  | returnState (src : Fin r)
  | accept
  | reject
  deriving DecidableEq

/-- Finite instruction table for a burst RAM call, with an entry counter and an indexed table
of public operand words. -/
structure Machine (w p r k : ℕ) where
  /-- Program counter at which every fresh call starts. -/
  entry : Fin p
  /-- Instruction fetched at each of the machine’s finite program counters. -/
  code : Fin p → Instr w p r k
  /-- Public operand words addressed by the machine’s public-word load instructions. -/
  publicData : Fin k → Word w

/-- Private RAM state within one call, consisting of its program counter, persistent input
word, registers, and addressable private memory. -/
structure Config (w p r : ℕ) where
  /-- Program counter used to fetch the next instruction. -/
  pc : Fin p
  /-- Incoming persistent state word available to state-word loads during the call. -/
  persistent : Word w
  /-- Private word stored in each of the call’s registers. -/
  reg : Fin r → Word w
  /-- Private word memory indexed by a word address and initialized to zero at call entry. -/
  privateMem : Word w → Word w

/-- Write a value to the destination register and advance to the given program counter. -/
def Config.put (c : Config w p r) (next : Fin p) (dst : Fin r) (v : Word w) : Config w p r :=
  { c with pc := next, reg := Function.update c.reg dst v }

/-- Write a word at a private-memory address and advance to the given program counter. -/
def Config.store (c : Config w p r) (next : Fin p) (addr v : Word w) : Config w p r :=
  { c with pc := next, privateMem := Function.update c.privateMem addr v }

/-- Interpret one instruction as a local step, binary choice, external memory probe, return of
a persistent word, accepting halt, or rejection. -/
def Instr.run (i : Instr w p r k) (pub : Fin k → Word w) (c : Config w p r) :
    CallAction w (Config w p r) :=
  match i with
  | .constant dst v next => .localStep (c.put next dst v)
  | .publicWord dst j next => .localStep (c.put next dst (pub j))
  | .stateWord dst next => .localStep (c.put next dst c.persistent)
  | .copy dst src next => .localStep (c.put next dst (c.reg src))
  | .binary op dst x y next => .localStep (c.put next dst (op.eval (c.reg x) (c.reg y)))
  | .loadPrivate dst addr next => .localStep (c.put next dst (c.privateMem (c.reg addr)))
  | .storePrivate addr src next => .localStep (c.store next (c.reg addr) (c.reg src))
  | .jumpEq x y yes no => .localStep {c with pc := if c.reg x = c.reg y then yes else no}
  | .jumpLt x y yes no => .localStep {c with pc := if c.reg x < c.reg y then yes else no}
  | .choose yes no => .branch fun b => {c with pc := if b then yes else no}
  | .readExternal dst addr next => .read (c.reg addr) fun v => c.put next dst v
  | .writeExternal addr src next => .write (c.reg addr) (c.reg src) {c with pc := next}
  | .returnState src => .finish (some (c.reg src))
  | .accept => .finish none
  | .reject => .reject

/-- Executable translation to the burst interpreter. Resetting the private
workspace is part of call entry in this machine model. -/
def Machine.program (M : Machine w p r k) : Program w (Config w p r) where
  start s := ⟨M.entry, s, fun _ => 0, fun _ => 0⟩
  step c := (M.code c.pc).run M.publicData c

theorem Machine.start_spec (M : Machine w p r k) (s : Word w) :
    (M.program.start s).pc = M.entry ∧ (M.program.start s).persistent = s ∧
      (∀ i, (M.program.start s).reg i = 0) ∧ (∀ a, (M.program.start s).privateMem a = 0) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- The value returned by an external read is available to every later
instruction, in particular to the address operand of another probe. -/
theorem Machine.step_read (M : Machine w p r k) (c : Config w p r)
    {dst addr : Fin r} {next : Fin p} (h : M.code c.pc = .readExternal dst addr next) :
    M.program.step c = .read (c.reg addr) (fun v => c.put next dst v) := by
  simp [Machine.program, h, Instr.run]

@[simp] theorem Config.put_same (c : Config w p r) (next : Fin p) (dst : Fin r) (v : Word w) :
    (c.put next dst v).reg dst = v := by simp [Config.put]

@[simp] theorem Config.store_same (c : Config w p r) (next : Fin p) (a v : Word w) :
    (c.store next a v).privateMem a = v := by simp [Config.store]

theorem Config.store_other (c : Config w p r) (next : Fin p) (a b v : Word w) (h : b ≠ a) :
    (c.store next a v).privateMem b = c.privateMem b := by
  simp [Config.store, Function.update_of_ne h]

/-- Two consecutive external reads can use the answer of the first as the
address of the second. This is the native execution rule on actual memory. -/
theorem Machine.execute_dependent_reads (M : Machine w p r k) (c : Config w p r)
    (mem : Memory w) (bits : List Bool) (fuel : ℕ) {dst addr dst' : Fin r} {next next' : Fin p}
    (h₁ : M.code c.pc = .readExternal dst addr next)
    (h₂ : M.code next = .readExternal dst' dst next') :
    let a := c.reg addr
    let v := mem a.val
    let u := mem v.val
    execute M.program (fuel + 2) c mem bits =
      ((execute M.program fuel ((c.put next dst v).put next' dst' u) mem bits).map
        (Report.prepend (.read v u))).map (Report.prepend (.read a v)) := by
  dsimp only
  have hs := M.step_read (c.put next dst (mem (c.reg addr).val)) h₂
  simp only [execute, M.step_read c h₁, hs, Config.put_same]

/-- A conservative word-operation accounting for a dispatch: instruction
fetch and program-counter update, operand reads, one arithmetic operation
or comparison, and a destination write. Read/write probe logging and guess
bits are counted separately. -/
def Instr.wordWork : Instr w p r k → ℕ
  | .constant .. | .stateWord .. => 3
  | .publicWord .. | .copy .. => 4
  | .binary .. => 6
  | .loadPrivate .. | .storePrivate .. | .jumpEq .. | .jumpLt .. => 5
  | .choose .. => 3
  | .readExternal .. | .writeExternal .. => 4
  | .returnState .. => 2
  | .accept | .reject => 1

theorem Instr.wordWork_le (i : Instr w p r k) : i.wordWork ≤ 6 := by
  cases i <;> simp [Instr.wordWork]

end BurstRAM.PrivateRAM

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMPrivateLog
section


/-!
# Linear-scan private memory

A fresh call has an empty list of writes. Storing a word conses an address and
value, while loading scans from the head and defaults to zero. A write to a
previously used address therefore supersedes its older entries. Each scan
compares full words without ever iterating up to a supplied address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C D : Type*}

/-- Change only the private continuations of an instruction, including both
binary continuations and every possible read answer. -/
def CallAction.mapState (f : C → D) : CallAction w C → CallAction w D
  | .localStep c => .localStep (f c)
  | .branch g => .branch (fun b => f (g b))
  | .read a g => .read a (fun v => f (g v))
  | .write a v c => .write a v (f c)
  | .finish r => .finish r
  | .reject => .reject

namespace PrivateRAM

variable {p r k : ℕ}

/-- A newest-first list of private address-value writes. Looking up the first matching address
recovers its latest word. -/
abbrev WriteLog (w : ℕ) := List (Word w × Word w)

/-- A scan returns the newest value and a charge for testing the list, reading
the address, comparing it, and either advancing or copying the value. -/
def WriteLog.scan : WriteLog w → Word w → Word w × ℕ
  | [], _ => (0, 1)
  | (key, v) :: rest, a =>
    if a = key then (v, 4)
    else let t := scan rest a; (t.1, 4 + t.2)

theorem WriteLog.scan_work_le (log : WriteLog w) (a : Word w) :
    (WriteLog.scan log a).2 ≤ 4 * (log.length + 1) := by
  induction log with
  | nil => simp [WriteLog.scan]
  | cons e log ih =>
    obtain ⟨key, v⟩ := e
    by_cases h : a = key <;> simp [WriteLog.scan, h]
    omega

/-- The total memory function represented by the log. -/
def WriteLog.memory (log : WriteLog w) (a : Word w) : Word w := (WriteLog.scan log a).1

@[simp] theorem WriteLog.memory_nil : WriteLog.memory ([] : WriteLog w) = fun _ => 0 := rfl

theorem WriteLog.memory_cons (log : WriteLog w) (key v : Word w) :
    WriteLog.memory ((key, v) :: log) = Function.update (WriteLog.memory log) key v := by
  funext a
  by_cases h : a = key <;> simp [WriteLog.memory, WriteLog.scan, h, Function.update_of_ne]

/-- Private RAM configuration with its program counter, persistent word, registers and a
newest-first log of writes. -/
structure LogConfig (w p r : ℕ) where
  /-- Instruction address currently selected in the private machine's finite program table. -/
  pc : Fin p
  /-- Persistent word carried in the current private call configuration. -/
  persistent : Word w
  /-- Current contents of the private word registers. -/
  reg : Fin r → Word w
  /-- Newest-first list of private stores since the beginning of the call. -/
  writes : WriteLog w

/-- Interpret a logged configuration as an ordinary RAM configuration by evaluating its write
log as a private memory. -/
def LogConfig.denote (l : LogConfig w p r) : Config w p r :=
  ⟨l.pc, l.persistent, l.reg, WriteLog.memory l.writes⟩

/-- A store extends the log once. Every other opcode retains the current log. -/
def Instr.nextLog (i : Instr w p r k) (l : LogConfig w p r) : WriteLog w :=
  match i with
  | .storePrivate addr src _ => (l.reg addr, l.reg src) :: l.writes
  | _ => l.writes

theorem Instr.nextLog_length_le (i : Instr w p r k) (l : LogConfig w p r) :
    (i.nextLog l).length ≤ l.writes.length + 1 := by cases i <;> simp [Instr.nextLog]

/-- Use the instruction's register and control updates unchanged. In the
input configuration the private read operation is the linear scan, and in
every continuing output the writes are kept as a list. -/
def Instr.runLogged (i : Instr w p r k) (pub : Fin k → Word w) (l : LogConfig w p r) :
    CallAction w (LogConfig w p r) :=
  (i.run pub l.denote).mapState fun c => ⟨c.pc, c.persistent, c.reg, i.nextLog l⟩

/-- The logged dispatcher implements all of the direct-memory opcodes. -/
theorem Instr.runLogged_correct (i : Instr w p r k) (pub : Fin k → Word w) (l : LogConfig w p r) :
    (i.runLogged pub l).mapState LogConfig.denote = i.run pub l.denote := by
  cases i <;>
    simp [Instr.runLogged, Instr.run, CallAction.mapState, Instr.nextLog, LogConfig.denote,
      Config.put, Config.store, WriteLog.memory_cons]

/-- Resetting the private log is independent of the width of the address
space. Public data and the persistent state have the native interpretation. -/
def Machine.logProgram (M : Machine w p r k) : Program w (LogConfig w p r) where
  start s := ⟨M.entry, s, fun _ => 0, []⟩
  step l := (M.code l.pc).runLogged M.publicData l

theorem Machine.logProgram_start (M : Machine w p r k) (s : Word w) :
    (M.logProgram.start s).denote = M.program.start s := rfl

theorem Machine.logProgram_step (M : Machine w p r k) (l : LogConfig w p r) :
    (M.logProgram.step l).mapState LogConfig.denote = M.program.step l.denote :=
  (M.code l.pc).runLogged_correct M.publicData l

end PrivateRAM
end BurstRAM

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0077x1
section


-- SOURCE OAI.Computability.VPVNP.SpectralCompactGap
section
/-!
# Compactness margins for spectral comparison and exact extension

Appendix A.1 turns a pointwise strict comparison into a single integer
margin. In the proof of Theorem 2.4, failure to match every prescribed
generator yields a finite set of generators and a single multiplicative
margin, in one of the two ratio directions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Set

/-- Monotone semiring homomorphisms, viewed in the ambient space of
real-valued functions on the restriction semiring. -/
def spectrumValues (S : Type*) [CommSemiring S] [Preorder S] : Set (S → ℝ) :=
  {g | ∃ F : S →+* ℝ, Monotone F ∧ ⇑F = g}

theorem spectrumValues_isClosed (S : Type*) [CommSemiring S] [Preorder S] :
    IsClosed (spectrumValues S) := by
  have heq : spectrumValues S = {g : S → ℝ | g 0 = 0 ∧ g 1 = 1 ∧
      (∀ x y, g (x+y) = g x + g y) ∧ (∀ x y, g (x*y) = g x * g y) ∧
      (∀ x y, x ≤ y → g x ≤ g y)} := by
    ext g
    constructor
    · rintro ⟨F, hF, rfl⟩
      exact ⟨F.map_zero, F.map_one, F.map_add, F.map_mul, fun _ _ h => hF h⟩
    · rintro ⟨h₀, h₁, hAdd, hMul, hOrder⟩
      let F : S →+* ℝ :=
        { toFun := g
          map_zero' := h₀
          map_one' := h₁
          map_add' := hAdd
          map_mul' := hMul }
      exact ⟨F, fun _ _ h => hOrder _ _ h, rfl⟩
  rw [heq]
  simp only [ofPred_and, ofPred_forall]
  exact (isClosed_eq (continuous_apply 0) continuous_const).inter <|
    (isClosed_eq (continuous_apply 1) continuous_const).inter <|
    (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
      (continuous_apply (x+y)) ((continuous_apply x).add (continuous_apply y))).inter <|
    (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
      (continuous_apply (x*y)) ((continuous_apply x).mul (continuous_apply y))).inter <|
    isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun (_ : x ≤ y) =>
      isClosed_le (continuous_apply x) (continuous_apply y)

/-- Tychonoff compactness for the spectral points of Section 2. Each tensor
coordinate lies between zero and an integer rank bound. -/
theorem spectrumValues_isCompact {S : Type*} [CommSemiring S] [Preorder S]
    (H : OrderBounds S) : IsCompact (spectrumValues S) := by
  choose bound hb using H.bounded
  refine (isCompact_univ_pi fun x : S => isCompact_Icc (a := (0 : ℝ)) (b := bound x)).of_isClosed_subset
    (spectrumValues_isClosed S) ?_
  rintro _ ⟨F, hF, rfl⟩ x _
  exact ⟨by simpa using hF (H.zero_le x), by simpa using hF (hb x)⟩

/-- A uniform integer margin for strict comparison over a compact spectrum,
with the topology of pointwise convergence. -/
theorem compact_strict_comparison_margin {S : Type*} {K : Set (S → ℝ)}
    (hK : IsCompact K) {X Y : S} (h : ∀ F ∈ K, F X < F Y) :
    ∃ b : ℕ, ∀ F ∈ K, ((b : ℝ) + 1) * F X < (b : ℝ) * F Y := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, by simp⟩
  let r (F : S → ℝ) := F X / (F Y - F X)
  have hc : ContinuousOn r K := (continuous_apply X).continuousOn.div
    ((continuous_apply Y).sub (continuous_apply X)).continuousOn
    (fun F hF => (sub_pos.mpr (h F hF)).ne')
  obtain ⟨G, _, hG⟩ := hK.exists_isMaxOn hne hc
  obtain ⟨b, hb⟩ := exists_nat_gt (r G)
  refine ⟨b, fun F hF => ?_⟩
  have hlt : r F < b := (hG hF).trans_lt hb
  have hb' := (div_lt_iff₀ (sub_pos.mpr (h F hF))).mp hlt
  linarith

/-- A finite set of generators detects every failure to match the target
values with a uniform relative gap. It can include any specified generators. -/
theorem compact_finite_generator_gap {ι Ω : Type*} [TopologicalSpace Ω] {K : Set Ω}
    (hK : IsCompact K) (value : ι → Ω → ℝ) (target : ι → ℝ)
    (hc : ∀ i, Continuous (value i)) (ht : ∀ i, 0 < target i)
    (hv : ∀ x ∈ K, ∀ i, 0 < value i x)
    (hmismatch : ∀ x ∈ K, ∃ i, value i x ≠ target i)
    (required : Finset ι) :
    ∃ G : Finset ι, required ⊆ G ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K, ∃ i ∈ G, 1 + δ ≤ value i x / target i ∨ 1 + δ ≤ target i / value i x := by
  classical
  let I := ι × {δ : ℝ // 0 < δ}
  let U (p : I) := {x | (1 + p.2.val) * target p.1 < value p.1 x} ∪
    {x | (1 + p.2.val) * value p.1 x < target p.1}
  have hopen (p : I) : IsOpen (U p) :=
    (isOpen_lt continuous_const (hc p.1)).union
      (isOpen_lt (continuous_const.mul (hc p.1)) continuous_const)
  have hcover : K ⊆ ⋃ p, U p := by
    intro x hx
    obtain ⟨i, hi⟩ := hmismatch x hx
    rcases lt_or_gt_of_ne hi with h | h
    · have hr : 1 < target i / value i x := (one_lt_div (hv x hx i)).mpr h
      obtain ⟨c, hc₁, hc₂⟩ := exists_between hr
      refine mem_iUnion.mpr ⟨(i, ⟨c - 1, sub_pos.mpr hc₁⟩), Or.inr ?_⟩
      change (1 + (c - 1)) * value i x < target i
      simpa using (lt_div_iff₀ (hv x hx i)).mp hc₂
    · have hr : 1 < value i x / target i := (one_lt_div (ht i)).mpr h
      obtain ⟨c, hc₁, hc₂⟩ := exists_between hr
      refine mem_iUnion.mpr ⟨(i, ⟨c - 1, sub_pos.mpr hc₁⟩), Or.inl ?_⟩
      change (1 + (c - 1)) * target i < value i x
      simpa using (lt_div_iff₀ (ht i)).mp hc₂
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hopen hcover
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have : K = ∅ := by simpa using hs
    exact ⟨required, Finset.Subset.refl _, 1, by norm_num, by simp [this]⟩
  let δ := s.inf' hne fun p => p.2.val
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun p _ => p.2.property
  refine ⟨required ∪ s.image Prod.fst, Finset.subset_union_left, δ, hδ, fun x hx => ?_⟩
  obtain ⟨p, hp, hxU⟩ := mem_iUnion₂.mp (hs hx)
  have hδp : δ ≤ p.2.val := Finset.inf'_le _ hp
  refine ⟨p.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp), ?_⟩
  rcases hxU with h | h
  · exact Or.inl ((add_le_add_right hδp 1).trans ((lt_div_iff₀ (ht p.1)).mpr h).le)
  · exact Or.inr ((add_le_add_right hδp 1).trans ((lt_div_iff₀ (hv x hx p.1)).mpr h).le)

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralCatalyst
section
/-!
# Removing additive slack in strict spectral comparison

Appendix A.1 obtains a comparison with a common summand after clearing
denominators. Trading multiple copies absorbs that summand and leaves a
single multiplicative catalyst. Its size bounds the number of copies needed
for all tensor powers simultaneously.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

variable {S : Type*} [CommSemiring S] [Preorder S] (H : OrderBounds S)
include H

private theorem copy_trade {u v w : S} (h : u + w ≤ v + w) (q : ℕ) :
    (q : S) * u + w ≤ (q : S) * v + w := by
  induction q with
  | zero => simp
  | succ q ih =>
    calc
      _ = (q : S) * u + (u + w) := by push_cast; ring
      _ ≤ (q : S) * u + (v + w) := H.add_mono le_rfl h
      _ = v + ((q : S) * u + w) := by ring
      _ ≤ v + ((q : S) * v + w) := H.add_mono le_rfl ih
      _ = _ := by push_cast; ring

private theorem one_le_product {u v : S} (hu : 1 ≤ u) (hv : 1 ≤ v) : 1 ≤ u * v :=
  hu.trans (by simpa using H.mul_mono u hv)

private theorem one_le_succ (n : ℕ) : (1 : S) ≤ (n : S) + 1 := by
  simpa using H.add_mono (H.zero_le (n : S)) (le_rfl (a := (1 : S)))

/-- A common summand in the comparison between `(b+1)cX` and `bcY` can
be traded away by taking `q` copies, with `q c Y` large enough to cover it. -/
theorem remove_additive_slack {x y c w : S} (hc : c ≠ 0) (hy : y ≠ 0) (b : ℕ)
    (h : c * (((b : S) + 1) * x) + w ≤ c * ((b : S) * y) + w) :
    ∃ D : S, 1 ≤ D ∧ D * x ≤ D * y := by
  obtain ⟨r, hr⟩ := H.bounded w
  let q := r + 1
  have hq : (1 : S) ≤ q := by simpa [q] using one_le_succ H r
  have hcy := one_le_product H (H.one_le hc) (H.one_le hy)
  have hw : w ≤ (q : S) * (c * y) := calc
    w ≤ (r : S) := hr
    _ ≤ (q : S) := by simpa [q] using H.add_mono (le_rfl (a := (r : S))) (H.zero_le 1)
    _ ≤ _ := by simpa using H.mul_mono (q : S) hcy
  let D := (q : S) * ((b : S) + 1) * c
  refine ⟨D, one_le_product H (one_le_product H hq (one_le_succ H b)) (H.one_le hc), ?_⟩
  calc
    D * x = (q : S) * (c * (((b : S) + 1) * x)) := by dsimp [D]; ring
    _ ≤ (q : S) * (c * (((b : S) + 1) * x)) + w := by
      simpa using H.add_mono (le_rfl (a := (q : S) * (c * (((b : S) + 1) * x)))) (H.zero_le w)
    _ ≤ (q : S) * (c * ((b : S) * y)) + w := copy_trade H h q
    _ ≤ (q : S) * (c * ((b : S) * y)) + (q : S) * (c * y) := H.add_mono le_rfl hw
    _ = D * y := by dsimp [D]; ring

/-- The same catalyst can be reused once per factor of a tensor power. -/
theorem catalyst_powers {x y D : S} (h : D * x ≤ D * y) (m : ℕ) :
    D * x ^ m ≤ D * y ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      D * x ^ (m + 1) = x ^ m * (D * x) := by rw [pow_succ]; ring
      _ ≤ x ^ m * (D * y) := H.mul_mono _ h
      _ = y * (D * x ^ m) := by ring
      _ ≤ y * (D * y ^ m) := H.mul_mono _ ih
      _ = D * y ^ (m + 1) := by rw [pow_succ]; ring

/-- The catalyst is bounded by a natural number independent of the power. -/
theorem catalyst_uniform_bound {x y D : S} (hD : 1 ≤ D) (h : D * x ≤ D * y) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ, x ^ m ≤ (K : S) * y ^ m := by
  obtain ⟨r, hr⟩ := H.bounded D
  refine ⟨r + 1, by omega, ?_⟩
  intro m
  calc
    x ^ m ≤ D * x ^ m := by simpa [mul_comm] using H.mul_mono (x ^ m) hD
    _ ≤ D * y ^ m := catalyst_powers H h m
    _ ≤ (r : S) * y ^ m := by simpa [mul_comm] using H.mul_mono (y ^ m) hr
    _ ≤ _ := by
      have hsucc : (r : S) ≤ (r : S) + 1 := by
        simpa using H.add_mono (le_rfl (a := (r : S))) (H.zero_le 1)
      simpa [mul_comm] using H.mul_mono (y ^ m) hsucc

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralLocalization
section
/-!
# Clearing spectral comparison in the tensor semiring

The denominators in Appendix A.1 are images of nonzero tensors, even if their
images in the group completion are zero divisors. Equality after localization
first supplies a multiplicative factor and then a common additive term. Both
are elements of the original semiring.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

noncomputable section

/-- The multiplicative system in the ring of formal differences. For a tensor
semiring without zero divisors it is exactly the image of the nonzero tensors. -/
def denominators (S : Type*) [CommSemiring S] : Submonoid (G S) :=
  (nonZeroDivisors S).map toG.toMonoidHom

/-- Ring of formal differences localized at the images of the non-zero-divisors of the
semiring. -/
abbrev A (S : Type*) [CommSemiring S] := Localization (denominators S)

variable {S : Type*} [CommSemiring S]

/-- The canonical map to the ring in which every nonzero tensor is invertible. -/
def toA : S →+* A S := (algebraMap (G S) (A S)).comp toG

instance [Countable S] : Countable (A S) :=
  (IsLocalization.mk'_surjective (denominators S) (S := A S)).countable

variable [NoZeroDivisors S]

theorem toA_isUnit {s : S} (hs : s ≠ 0) : IsUnit (toA s) :=
  IsLocalization.map_units (M := denominators S) (A S)
    ⟨toG s, Submonoid.mem_map_of_mem toG.toMonoidHom (mem_nonZeroDivisors_of_ne_zero hs)⟩

instance [CharZero S] : Algebra ℚ (A S) :=
  ratAlgebraOfUnits _ fun n hn => by
    simpa only [map_natCast] using toA_isUnit (S := S) (Nat.cast_ne_zero.mpr hn)

/-- The inverse of the image of a nonzero tensor, chosen as the fraction with
numerator one. -/
def fractionInverse (s : S) (hs : s ≠ 0) : A S :=
  IsLocalization.mk' (A S) (1 : G S)
    (⟨toG s, Submonoid.mem_map_of_mem toG.toMonoidHom (mem_nonZeroDivisors_of_ne_zero hs)⟩ :
      denominators S)

theorem fraction_inverse_spec (s : S) (hs : s ≠ 0) :
    fractionInverse s hs * toA s = 1 := by
  unfold fractionInverse toA
  rw [RingHom.comp_apply]
  simpa only [map_one] using IsLocalization.mk'_spec (A S) (1 : G S)
    (⟨toG s, Submonoid.mem_map_of_mem toG.toMonoidHom (mem_nonZeroDivisors_of_ne_zero hs)⟩ :
      denominators S)

omit [NoZeroDivisors S] in
theorem one_add_ne_zero_of_rank (rank : S →+* ℕ) (s : S) : 1 + s ≠ 0 := by
  intro he
  have h := congrArg rank he
  simp only [map_add, map_one, map_zero] at h
  omega

variable [Nontrivial S]

/-- A localized element has one denominator and a difference of two original
semiring elements as numerator. -/
theorem exists_fraction (x : A S) :
    ∃ a b s : S, s ≠ 0 ∧ x * toA s = toA a - toA b := by
  obtain ⟨⟨g, ⟨m, hm⟩⟩, h⟩ := IsLocalization.surj (denominators S) x
  obtain ⟨s, hs, rfl⟩ : ∃ s : S, s ∈ nonZeroDivisors S ∧ toG s = m := hm
  obtain ⟨a,b,rfl⟩ := exists_sub g
  exact ⟨a,b,s, mem_nonZeroDivisors_iff_ne_zero.mp hs, by simpa only [toA, RingHom.comp_apply,
    map_sub] using h⟩

/-- Clearing an equality of images in the localized completion produces both
a common nonzero factor and a common summand in the original semiring. -/
theorem toA_eq_iff (a b : S) : toA a = toA b ↔
    ∃ c : S, c ≠ 0 ∧ ∃ w : S, c*a + w = c*b + w := by
  change algebraMap (G S) (A S) (toG a) = algebraMap (G S) (A S) (toG b) ↔ _
  rw [IsLocalization.eq_iff_exists (denominators S)]
  constructor
  · rintro ⟨⟨m, hm⟩, h⟩
    obtain ⟨c,hc,rfl⟩ : ∃ c : S, c ∈ nonZeroDivisors S ∧ toG c = m := hm
    refine ⟨c, mem_nonZeroDivisors_iff_ne_zero.mp hc, (toG_eq_iff _ _).mp ?_⟩
    simpa only [map_mul] using h
  · rintro ⟨c,hc,w,hw⟩
    refine ⟨⟨toG c, Submonoid.mem_map_of_mem toG.toMonoidHom (mem_nonZeroDivisors_of_ne_zero hc)⟩, ?_⟩
    simpa only [map_mul] using (toG_eq_iff _ _).mpr ⟨w,hw⟩

variable [Preorder S]

/-- Membership of a difference in the order cone clears to a single
restriction with a multiplicative catalyst and a common additive term. -/
theorem clear_comparison (H : OrderBounds S) {x y : S}
    (h : FractionPositive toA (toA y - toA x)) :
    ∃ c : S, c ≠ 0 ∧ ∃ w : S, c*x+w ≤ c*y+w := by
  obtain ⟨a,b,s,hab,hs,h⟩ := h
  have he : toA (s*y + b) = toA (s*x + a) := by
    simp only [map_mul, map_add]
    linear_combination h
  obtain ⟨c,hc,w,hw⟩ := (toA_eq_iff _ _).mp he
  refine ⟨c*s, mul_ne_zero hc hs, c*b+w, ?_⟩
  calc
    _ = c*(s*x+b)+w := by ring
    _ ≤ c*(s*x+a)+w := H.add_mono (H.mul_mono c (H.add_mono (le_refl _) hab)) (le_refl _)
    _ = c*(s*y+b)+w := hw.symm
    _ = _ := by ring

variable [CharZero S]

theorem orderCone_bound (H : OrderBounds S) (x : A S) :
    ∃ n : ℕ, n • (1 : A S) + x ∈ orderCone toA H :=
  fractionPositive_bound toA H x (exists_fraction x)

theorem one_mem_orderCone (H : OrderBounds S) : (1 : A S) ∈ orderCone toA H :=
  fractionPositive_one toA H

/-- A monotone flattening rank excludes minus the unit from the order cone. -/
theorem neg_one_notMem_orderCone (H : OrderBounds S) (rank : S →+* ℕ)
    (hmono : Monotone rank) : (-1 : A S) ∉ orderCone toA H := by
  intro h
  have hp : FractionPositive toA (toA (0:S) - toA (1:S)) := by
    simpa only [map_zero, map_one, zero_sub, mem_orderCone] using h
  obtain ⟨c,hc,w,hw⟩ := clear_comparison H hp
  have hr := hmono hw
  have hrc := hmono (H.one_le hc)
  simp only [mul_zero, zero_add, mul_one, map_add, map_one] at hr hrc
  omega

/-- All tensor fractions, including the two multipliers in the extreme-state
argument, preserve the order cone. -/
theorem orderCone_mul_of_fraction (H : OrderBounds S) {x y : A S}
    (hx : x ∈ orderCone toA H) (t u : S) (hu : u ≠ 0) (hy : y * toA u = toA t) :
    y*x ∈ orderCone toA H :=
  fractionPositive_mul H hx t u hu hy

theorem orderCone_mul_tensor (H : OrderBounds S) (s : S) {x : A S}
    (hx : x ∈ orderCone toA H) : toA s * x ∈ orderCone toA H :=
  orderCone_mul_of_fraction H hx s 1 one_ne_zero (by simp)

theorem orderCone_mul_inv (H : OrderBounds S) (s : S) (hs : s ≠ 0) {x : A S}
    (hx : x ∈ orderCone toA H) : fractionInverse s hs * x ∈ orderCone toA H :=
  orderCone_mul_of_fraction H hx 1 s hs (by simpa using fraction_inverse_spec s hs)

end

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralStateHom
section
/-!
# Multiplicativity of extreme states on tensor fractions

In Appendix A.1 the reciprocal of `1 + s` splits the normalized unit into
two positive summands. Extremality makes each summand act multiplicatively.
Restricting the resulting state to the original semiring gives a spectral point.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- A unit whose multiplication preserves an order-unit cone has strictly
positive value at every normalized positive state. -/
theorem state_pos_of_unit_multiplier {P : PointedCone ℚ A} {f : A → ℝ}
    (hf : f ∈ states P) (orderUnit : ∀ x : A, ∃ n : ℕ, n • (1 : A) + x ∈ P)
    {v : A} (hv : IsUnit v) (hstable : ∀ x ∈ P, v * x ∈ P) : 0 < f v := by
  obtain ⟨w, hw⟩ := hv.exists_right_inv
  obtain ⟨n, hn⟩ := orderUnit (-w)
  have hp := hstable _ hn
  simp only [mul_add, mul_smul_comm, mul_one, mul_neg, hw] at hp
  let L := stateLinearMap hf
  have h1 : L 1 = 1 := hf.1
  have hval : 0 ≤ L (n • v + -(1 : A)) := hf.2.2.2 _ hp
  simp only [map_add, map_neg, map_nsmul, h1] at hval
  rw [nsmul_eq_mul] at hval
  change 0 < L v
  by_contra! h
  have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) h
  linarith

/-- A tensor unit acts multiplicatively on every extreme state when it and
the reciprocal of its sum with the unit preserve the cone. -/
theorem extreme_state_mul_of_unit_denominator {P : PointedCone ℚ A} {f : A → ℝ}
    (he : f ∈ (states P).extremePoints ℝ)
    (orderUnit : ∀ x : A, ∃ n : ℕ, n • (1 : A) + x ∈ P)
    {s v : A} (hs : IsUnit s) (hden : v * (1 + s) = 1)
    (ss : ∀ x ∈ P, s * x ∈ P) (sv : ∀ x ∈ P, v * x ∈ P) (x : A) :
    f (s * x) = f s * f x := by
  have hv : IsUnit v := .of_mul_eq_one _ hden
  have su (y : A) (hy : y ∈ P) : (v * s) * y ∈ P := by
    rw [mul_assoc]
    exact sv _ (ss _ hy)
  apply extreme_state_mul_generator he (u := v * s) (v := v) _ rfl
    (state_pos_of_unit_multiplier he.1 orderUnit (hv.mul hs) su)
    (state_pos_of_unit_multiplier he.1 orderUnit hv sv) su sv x
  simpa only [mul_add, mul_one, add_comm v] using hden

section Tensor

variable {S : Type*} [CommSemiring S] [NoZeroDivisors S] [Nontrivial S] [Preorder S] [CharZero S]
variable {H : OrderBounds S} {f : Spectral.A S → ℝ}

/-- Extreme states multiply by every tensor in the localization. -/
theorem extreme_state_mul_tensor
    (he : f ∈ (states (orderCone toA H)).extremePoints ℝ) (rank : S →+* ℕ)
    (s : S) (x : Spectral.A S) : f (toA s * x) = f (toA s) * f x := by
  by_cases hs : s = 0
  · subst s
    have hzero : f 0 = 0 := map_zero (stateLinearMap he.1)
    simp only [map_zero, zero_mul, hzero]
  · let hn := one_add_ne_zero_of_rank rank s
    let v := fractionInverse (1 + s) hn
    have hden : v * (1 + toA s) = 1 := by
      simpa only [v, map_add, map_one] using fraction_inverse_spec (1 + s) hn
    exact extreme_state_mul_of_unit_denominator he (orderCone_bound H) (toA_isUnit hs) hden
      (fun _ => orderCone_mul_tensor H s) (fun _ => orderCone_mul_inv H _ hn) x

/-- Restriction of an extreme state to the original tensor semiring. -/
noncomputable def extremeStateHom (he : f ∈ (states (orderCone toA H)).extremePoints ℝ)
    (rank : S →+* ℕ) : S →+* ℝ where
  toFun s := f (toA s)
  map_zero' := by rw [map_zero]; exact map_zero (stateLinearMap he.1)
  map_one' := by rw [map_one]; exact he.1.1
  map_add' a b := by rw [map_add]; exact he.1.2.1 _ _
  map_mul' a b := by rw [map_mul]; exact extreme_state_mul_tensor he rank _ _

@[simp] theorem extremeStateHom_apply (he : f ∈ (states (orderCone toA H)).extremePoints ℝ)
    (rank : S →+* ℕ) (s : S) : extremeStateHom he rank s = f (toA s) := rfl

theorem monotone_extremeStateHom (he : f ∈ (states (orderCone toA H)).extremePoints ℝ)
    (rank : S →+* ℕ) : Monotone (extremeStateHom he rank) := by
  intro a b hab
  let L := stateLinearMap he.1
  have hp : toA b - toA a ∈ orderCone toA H := fractionPositive_difference hab
  have h : 0 ≤ L (toA b - toA a) := he.1.2.2.2 _ hp
  exact sub_nonneg.mp (by rwa [map_sub] at h)

/-- Strict comparison at every spectral point places the corresponding
difference inside the order cone of the localization. -/
theorem fractionPositive_of_spectrum_lt (H : OrderBounds S)
    (rank : S →+* ℕ) (hmono : Monotone rank) (x y : S)
    (hlt : ∀ F : S →+* ℝ, Monotone F → F x < F y) :
    FractionPositive toA (toA y - toA x) := by
  let P := orderCone toA H
  let z := toA y - toA x
  change z ∈ P
  by_contra hz
  obtain ⟨L, hL1, hLp, hLz⟩ := separate_order_unit P 1 z (one_mem_orderCone H)
    (neg_one_notMem_orderCone H rank hmono) (orderCone_bound H) hz
  have hL : (⇑L : Spectral.A S → ℝ) ∈ states P :=
    ⟨hL1, L.map_add, L.map_smul, hLp⟩
  obtain ⟨f, he, hfle⟩ := exists_extreme_state_le P (orderCone_bound H) z hL
  have hneg : f z ≤ 0 := hfle.trans hLz
  have hpos := hlt (extremeStateHom he rank) (monotone_extremeStateHom he rank)
  let g := stateLinearMap he.1
  have hpos' : 0 < g (toA y) - g (toA x) := sub_pos.mpr hpos
  rw [← map_sub] at hpos'
  exact hpos'.not_ge hneg

end Tensor

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralStrictComparison
section
/-!
# Uniform comparison of powers from spectral separation

A strict inequality at every point of the compact spectrum gives an integer
margin. Detecting this stronger inequality in the rational order cone, clearing
denominators, and removing additive slack gives a restriction with a single
number of copies for all powers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

variable {S : Type*} [CommSemiring S] [Preorder S] [NoZeroDivisors S] [Nontrivial S]

/-- Lemma 2.1 in the ordered-semiring setting of Appendix A.1. A monotone
natural-valued rank is a witness that the negative unit is outside the
localized order cone. Strict comparison at every spectral point gives the
same finite copy bound for all powers. -/
theorem strict_spectral_comparison [CharZero S] (H : OrderBounds S)
    (rank : S →+* ℕ) (hmono : Monotone rank)
    {x y : S} (hy : y ≠ 0)
    (h : ∀ F : S →+* ℝ, Monotone F → F x < F y) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ, x ^ m ≤ (K : S) * y ^ m := by
  have hs : ∀ F ∈ spectrumValues S, F x < F y := by
    rintro _ ⟨F, hF, rfl⟩
    exact h F hF
  obtain ⟨b, hb⟩ := compact_strict_comparison_margin (spectrumValues_isCompact H) hs
  have hm : ∀ F : S →+* ℝ, Monotone F →
      F (((b : S) + 1) * x) < F ((b : S) * y) := by
    intro F hF
    simpa only [map_add, map_mul, map_one, map_natCast] using hb F ⟨F, hF, rfl⟩
  obtain ⟨c, hc, w, hw⟩ := clear_comparison H (fractionPositive_of_spectrum_lt H rank hmono _ _ hm)
  obtain ⟨D, hD, htrade⟩ := remove_additive_slack H hc hy b hw
  exact catalyst_uniform_bound H hD htrade

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralMatching
section
/-!
# Matching the prescribed generator values in an exact extension

Section 2.3 uses a compactness argument to test a finite list of generators.
If every spectral point misses a target, one polynomial supply dominates the
balanced monomial at every spectral point. Its contraction bound contradicts
the exponential growth of contractions of that monomial.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Topology

variable {S ι : Type*} [CommSemiring S] [Preorder S]

/-- A comparison between all powers bounds their contracted growth. The supply
is evaluated as a polynomial in the chosen generators, so its monomial bounds
apply even to covectors acting jointly on all factors. -/
theorem contraction_budget_of_power_comparison
    (G : ι → S) (target : ι → ℝ) (Φ : S → ℝ)
    (hmono : Monotone Φ) (hnonneg : ∀ x, 0 ≤ Φ x)
    (hcopies : ∀ (n : ℕ) x, Φ ((n : S) * x) = (n : ℝ) * Φ x)
    (hpoly : ∀ P : MvPolynomial ι ℕ,
      Φ (P.eval₂ (Nat.castRingHom S) G) ≤ P.eval₂ (Nat.castRingHom ℝ) target)
    (M : S) (f : ℝ) (L K : ℕ) (hK : 0 < K) (P : MvPolynomial ι ℕ)
    (hlim : Tendsto (fun m : ℕ => (Φ (M ^ m)) ^ (m : ℝ)⁻¹) atTop (𝓝 f))
    (hcompare : ∀ m : ℕ, ((L : S) * M) ^ m ≤ (K : S) * (P.eval₂ (Nat.castRingHom S) G) ^ m) :
    (L : ℝ) * f ≤ P.eval₂ (Nat.castRingHom ℝ) target := by
  have hbudget : 0 ≤ P.eval₂ (Nat.castRingHom ℝ) target :=
    (hnonneg _).trans (hpoly P)
  apply limit_le_of_half_power_bound (Nat.cast_nonneg L) hbudget
    (Nat.cast_pos.mpr hK) (Filter.Eventually.of_forall fun m => hnonneg (M ^ m)) hlim
  apply Filter.Frequently.of_forall
  intro m
  have hp : Φ (P.eval₂ (Nat.castRingHom S) G ^ m) ≤ P.eval₂ (Nat.castRingHom ℝ) target ^ m := by
    simpa only [MvPolynomial.eval₂_pow] using hpoly (P ^ m)
  have h := hmono (hcompare m)
  rw [mul_pow, ← Nat.cast_pow, hcopies, hcopies, Nat.cast_pow] at h
  calc
    (L : ℝ) ^ m * (Φ (M ^ m) / 2) ≤ (L : ℝ) ^ m * Φ (M ^ m) :=
      mul_le_mul_of_nonneg_left (by linarith [hnonneg (M ^ m)]) (by positivity)
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg K))

private noncomputable def variantSupply {ι : Type*} (s : Finset ι) [DecidableEq s] (e : ℕ) (c : s × Bool → ℕ) :
    MvPolynomial ι ℕ :=
  ∑ j, (c j : MvPolynomial ι ℕ) * ∏ i : s, MvPolynomial.X (i : ι) ^ amplificationExponent e j i

private theorem eval_variantSupply {ι R : Type*} [CommSemiring R] (g : ι → R)
    (s : Finset ι) [DecidableEq s] (e : ℕ) (c : s × Bool → ℕ) :
    (variantSupply s e c).eval₂ (Nat.castRingHom R) g =
      ∑ j, (c j : R) * ∏ i : s, g i ^ amplificationExponent e j i := by
  simp [variantSupply]

variable [NoZeroDivisors S] [Nontrivial S] [CharZero S]

/-- Finite-generator matching in the proof of Theorem 2.4. A contraction
functional bounds all monomials by their target products. If the bound is
asymptotically attained on each balanced reference monomial, some spectral
point realizes every generator target simultaneously. -/
theorem exists_matching_spectral_point
    (H : OrderBounds S) (rank : S →+* ℕ) (hrank : Monotone rank)
    (G : ι → S) (hG : ∀ i, G i ≠ 0) (target : ι → ℝ) (ht : ∀ i, 0 < target i)
    (required : Finset ι) (hreq : required.Nonempty) (Φ : S → ℝ)
    (hmono : Monotone Φ) (hnonneg : ∀ x, 0 ≤ Φ x)
    (hadd : ∀ a b, Φ (a + b) ≤ Φ a + Φ b)
    (hcopies : ∀ (n : ℕ) x, Φ ((n : S) * x) = (n : ℝ) * Φ x)
    (hmonomial : ∀ d : ι →₀ ℕ, Φ (d.prod fun i n => G i ^ n) ≤ d.prod fun i n => target i ^ n)
    (hbalanced : ∀ s : Finset ι, required ⊆ s → ∀ e : ℕ, 0 < e →
      Tendsto (fun m : ℕ => Φ ((∏ i : s, G i ^ e) ^ m) ^ (m : ℝ)⁻¹)
        atTop (𝓝 (∏ i : s, target i ^ e))) :
    ∃ F : S →+* ℝ, Monotone F ∧ ∀ i, F (G i) = target i := by
  classical
  by_contra hnone
  have miss : ∀ f ∈ spectrumValues S, ∃ i, f (G i) ≠ target i := by
    rintro _ ⟨F, hF, rfl⟩
    by_contra! h
    exact hnone ⟨F, hF, h⟩
  have hpos (F : S →+* ℝ) (hF : Monotone F) (i : ι) : 0 < F (G i) := by
    have h := hF (H.one_le (hG i))
    rw [map_one] at h
    exact zero_lt_one.trans_le h
  obtain ⟨s, hs, δ, hδ, hgap⟩ := compact_finite_generator_gap (spectrumValues_isCompact H)
    (fun i f => f (G i)) target (fun i => continuous_apply (G i)) ht
    (fun _ ⟨F, hF, eq⟩ i => eq ▸ hpos F hF i) miss required
  let : Nonempty s := (hreq.mono hs).coe_sort
  let Ω := { F : S →+* ℝ // Monotone F }
  let v (F : Ω) (i : s) : ℝ := F.val (G i)
  have hgap' (F : Ω) : ∃ i : s, 1 + δ ≤ v F i / target i ∨ 1 + δ ≤ target i / v F i := by
    obtain ⟨i, hi, h⟩ := hgap F.val ⟨F.val, F.property, rfl⟩
    exact ⟨⟨i, hi⟩, h⟩
  obtain ⟨e, L, c, he, hL, _, hdom, hbudget⟩ :=
    finiteProfileAmplification (H := Ω) (fun i : s => target i) v (fun i => ht i) (fun (F : Ω) i => hpos F.val F.property i)
      δ hδ hgap'
  let M : S := ∏ i : s, G i ^ e
  let P := variantSupply s e c
  let Y := P.eval₂ (Nat.castRingHom S) G
  have hyStrict (F : S →+* ℝ) (hF : Monotone F) : F ((L : S) * M) < F Y := by
    obtain ⟨j, hj⟩ := hdom (⟨F, hF⟩ : Ω)
    have hterm (l : s × Bool) :
        0 ≤ (c l : ℝ) * ∏ i : s, F (G i) ^ amplificationExponent e l i :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hpos F hF i).le _)
    have hle := Finset.single_le_sum (fun l _ => hterm l) (Finset.mem_univ j)
    simpa only [M, Y, P, eval_variantSupply, map_sum, map_prod, map_mul, map_natCast, map_pow, v]
      using hj.trans_le hle
  have hY : Y ≠ 0 := by
    intro hz
    let R := (Nat.castRingHom ℝ).comp rank
    have hm : Monotone R := by
      intro a b hab
      change (rank a : ℝ) ≤ (rank b : ℝ)
      exact_mod_cast hrank hab
    have hy := hyStrict R hm
    rw [hz, map_zero] at hy
    have hzero := hm (H.zero_le ((L : S) * M))
    rw [map_zero] at hzero
    exact hy.not_ge hzero
  obtain ⟨K, hK, hrestrict⟩ := strict_spectral_comparison H rank hrank hY hyStrict
  have hpoly (p : MvPolynomial ι ℕ) : Φ (p.eval₂ (Nat.castRingHom S) G) ≤ p.eval₂ (Nat.castRingHom ℝ) target :=
    polynomial_target_bound Φ G target hadd (fun n a => (hcopies n a).le) hmonomial p
  have h := contraction_budget_of_power_comparison G target Φ hmono hnonneg hcopies hpoly
    M (∏ i : s, target i ^ e) L K hK P (hbalanced s hs e he) hrestrict
  rw [show P = variantSupply s e c by rfl, eval_variantSupply] at h
  have hM : 0 < (∏ i : s, target i ^ e) :=
    Finset.prod_pos fun i _ => pow_pos (ht i) _
  have hLp : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  linarith [mul_pos hLp hM]

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TensorRestrictionSemiring
section
/-!
# The restriction semiring on a finite party set

The direct sum and parallel tensor product of arrays make their mutual
restriction classes into a commutative semiring. The natural number `n`
is represented by the all-party diagonal with `n` entries. A nonzero array
restricts to the unit, and the product of its local dimensions gives a
natural number that restricts to the array. These are the order bounds
used in Appendix A.1 of *VP and VNP differ over every field*.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.RestrictionClass

universe u v

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]

theorem add_swap (a b : RestrictionClass k J) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun T U => Quotient.sound (directSum_comm_mutual T U)

omit [Nonempty J] in
theorem mul_swap (a b : RestrictionClass k J) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun T U => Quotient.sound (tensorProduct_comm_mutual T U)

theorem mul_distrib (a b c : RestrictionClass k J) :
    a * (b + c) = a*b + a*c :=
  Quotient.inductionOn₃ a b c fun T U V => Quotient.sound (tensorProduct_directSum_mutual T U V)

theorem diagonal_succ (n : ℕ) :
    (ofTensor (diagonal (Fin (n+1))) : RestrictionClass k J) = ofTensor (diagonal (Fin n)) + 1 := by
  calc
    _ = ofTensor (diagonal (Fin n ⊕ Fin 1)) :=
      (ofTensor_eq_iff _ _).2 (diagonal_reindex_mutual finSumFinEquiv.symm)
    _ = ofTensor (directSum (diagonal (Fin n)) (diagonal (Fin 1))) :=
      (ofTensor_eq_iff _ _).2 (diagonal_sum_mutual _ _)
    _ = _ := congrArg (ofTensor (diagonal (Fin n)) + ·) ((ofTensor_eq_iff _ _).2 diagonal_unit_mutual)

noncomputable instance : CommSemiring (RestrictionClass k J) where
  nsmul := nsmulRec
  natCast n := ofTensor (diagonal (Fin n))
  natCast_zero := rfl
  natCast_succ := diagonal_succ
  add_assoc a b c := Quotient.inductionOn₃ a b c fun T U V => Quotient.sound (directSum_assoc_mutual T U V)
  add_comm := add_swap
  add_zero a := Quotient.inductionOn a fun T => Quotient.sound (directSum_zero_mutual T)
  zero_add a := (add_swap 0 a).trans (Quotient.inductionOn a fun T => Quotient.sound (directSum_zero_mutual T))
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun T U V => Quotient.sound (tensorProduct_assoc_mutual T U V)
  mul_comm := mul_swap
  mul_one a := Quotient.inductionOn a fun T => Quotient.sound (tensorProduct_unit_mutual T)
  one_mul a := (mul_swap 1 a).trans (Quotient.inductionOn a fun T => Quotient.sound (tensorProduct_unit_mutual T))
  mul_zero a := Quotient.inductionOn a fun T => Quotient.sound (tensorProduct_zero_mutual T)
  zero_mul a := (mul_swap 0 a).trans (Quotient.inductionOn a fun T => Quotient.sound (tensorProduct_zero_mutual T))
  left_distrib := mul_distrib
  right_distrib a b c := by rw [mul_swap (a+b), mul_distrib, mul_swap c a, mul_swap c b]

@[simp] theorem ofTensor_diagonal_fin (n : ℕ) :
    ofTensor (diagonal (Fin n)) = (n : RestrictionClass k J) := rfl

@[simp] theorem ofTensor_eq_zero_iff (T : Tensor.{u,v,0} k J) :
    ofTensor T = 0 ↔ T.coeff = 0 := by
  change ofTensor T = ofTensor (diagonal (Fin 0)) ↔ _
  rw [ofTensor_eq_iff, zero_restricts_iff, and_iff_right (restricts_zero T)]

instance : Nontrivial (RestrictionClass k J) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  have hz := (ofTensor_eq_zero_iff (k := k) (J := J) unit).1 h
  exact one_ne_zero (α := k) (congrFun hz (fun _ => PUnit.unit))

/-- Nonzero coefficient witnesses in the two factors combine into one in their product. -/
instance : NoZeroDivisors (RestrictionClass k J) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    rw [← ofTensor_tensorProduct, ofTensor_eq_zero_iff, ofTensor_eq_zero_iff, ofTensor_eq_zero_iff]
    contrapose!
    rintro ⟨hT, hU⟩
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hT
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hU
    exact Function.ne_iff.mpr ⟨fun j => (x j, y j), mul_ne_zero hx hy⟩

/-- Rank bounds and monotonicity under independent restrictions supply all
the order hypotheses of strict spectral comparison. -/
theorem orderBounds : Spectral.OrderBounds (RestrictionClass k J) where
  zero_le a := Quotient.inductionOn a restricts_zero
  one_le {a} := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    exact fun h => restricts_unit_of_ne_zero T (fun hT => h ((ofTensor_eq_zero_iff T).2 hT))
  bounded a := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    exact ⟨_, diagonal_restricts_of_card T⟩
  add_mono {a b c d} := by
    obtain ⟨A, rfl⟩ := ofTensor_surjective a
    obtain ⟨B, rfl⟩ := ofTensor_surjective b
    obtain ⟨C, rfl⟩ := ofTensor_surjective c
    obtain ⟨D, rfl⟩ := ofTensor_surjective d
    exact fun h g => directSum_restricts h g
  mul_mono t {a b} := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective t
    obtain ⟨A, rfl⟩ := ofTensor_surjective a
    obtain ⟨B, rfl⟩ := ofTensor_surjective b
    exact fun h => (Restricts.refl T).tensorProduct h

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TensorRestrictionSpectrum
section
/-!
# Spectral points on the semiring of tensor restriction classes

A spectral point is constant on each class of mutually restricting tensors.
Its real values define a monotone semiring homomorphism on the quotient.
Conversely, monotonicity bounds the values of such a homomorphism below by
zero, so its evaluations on tensor representatives form a spectral point.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor.RestrictionClass

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]

/-- Real-valued evaluation of a spectral point on restriction classes. -/
noncomputable def ofSpectralPoint (F : SpectralPoint k J) : RestrictionClass k J →+* ℝ where
  toFun := Quotient.lift (fun T ↦ (F.value T : ℝ))
    (fun _ _ h ↦ congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) (F.value_eq_of_mutual h))
  map_zero' := by
    change (F.value (diagonal (Fin 0)) : ℝ) = 0
    simp [F.value_diagonal_fin]
  map_one' := by
    change (F.value unit : ℝ) = 1
    simp [F.value_unit]
  map_add' a b := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    change (F.value (directSum T U) : ℝ) = (F.value T : ℝ) + F.value U
    rw [F.value_directSum, NNReal.coe_add]
  map_mul' a b := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    change (F.value (tensorProduct T U) : ℝ) = (F.value T : ℝ) * F.value U
    rw [F.value_tensorProduct, NNReal.coe_mul]

@[simp] theorem ofSpectralPoint_ofTensor (F : SpectralPoint k J) (T : Tensor.{u,v,0} k J) :
    ofSpectralPoint F (ofTensor T) = (F.value T : ℝ) := rfl

theorem ofSpectralPoint_monotone (F : SpectralPoint k J) : Monotone (ofSpectralPoint F) := by
  intro a b hab
  obtain ⟨T, rfl⟩ := ofTensor_surjective a
  obtain ⟨U, rfl⟩ := ofTensor_surjective b
  exact F.monotone ((ofTensor_le_iff T U).1 hab)

/-- Evaluate a monotone real-valued semiring homomorphism on tensor representatives. -/
noncomputable def toSpectralPoint (f : RestrictionClass k J →+* ℝ) (hf : Monotone f) :
    SpectralPoint k J where
  value T := ⟨f (ofTensor T), by simpa using hf (orderBounds.zero_le (ofTensor T))⟩
  monotone h := hf ((ofTensor_le_iff _ _).2 h)
  value_unit := NNReal.eq f.map_one
  value_zero T hT := NNReal.eq (show f (ofTensor T) = 0 by rw [(ofTensor_eq_zero_iff T).2 hT, map_zero])
  value_directSum T U := NNReal.eq (f.map_add (ofTensor T) (ofTensor U))
  value_tensorProduct T U := NNReal.eq (f.map_mul (ofTensor T) (ofTensor U))

@[simp] theorem coe_toSpectralPoint_value (f : RestrictionClass k J →+* ℝ) (hf : Monotone f)
    (T : Tensor.{u,v,0} k J) : ((toSpectralPoint f hf).value T : ℝ) = f (ofTensor T) := rfl

/-- The two descriptions of the tensor spectrum agree point by point. -/
noncomputable def spectralPointEquiv :
    SpectralPoint k J ≃ {f : RestrictionClass k J →+* ℝ // Monotone f} where
  toFun F := ⟨ofSpectralPoint F, ofSpectralPoint_monotone F⟩
  invFun f := toSpectralPoint f.val f.property
  left_inv _ := rfl
  right_inv f := by
    apply Subtype.ext
    apply RingHom.ext
    intro a
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    rfl

/-- One spectral point distinguishes every pair of distinct natural-number classes. -/
theorem charZeroOfSpectralPoint (F : SpectralPoint k J) : CharZero (RestrictionClass k J) :=
  (ofSpectralPoint F).charZero

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MotifWirePowers
section
/-!
# Width arithmetic for binary wire networks

A wire of width `w` has `2 ^ w` index values. Concatenating two indices at
both endpoints multiplies the corresponding networks under tensor product.
This realizes repetitions of a motif as ordinary powers of its restriction
class, including for loops and repeated edges.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.RestrictionClass

universe u v

variable {k : Type u} {J : Type v} {E : Type} [Field k] [Fintype J] [Fintype E]

/-- The restriction class of a graph with an integer bit width at each edge. -/
noncomputable def binaryNetworkClass (a b : E → J) (w : E → ℕ) : RestrictionClass k J :=
  ofTensor (wireNetwork a b (fun e ↦ Fin (2 ^ w e)))

private def joinBasis (a b : E → J) {I U R : E → Type}
    [∀ e, Fintype (I e)] [∀ e, Fintype (U e)] [∀ e, Fintype (R e)]
    (f : ∀ e, I e × U e ≃ R e) (j : J) :
    (tensorProduct (wireNetwork (k := k) a b I) (wireNetwork a b U)).Basis j ≃
      (wireNetwork (k := k) a b R).Basis j where
  toFun x := ⟨fun e h ↦ f e (x.1.1 e h, x.2.1 e h), fun e h ↦ f e (x.1.2 e h, x.2.2 e h)⟩
  invFun x :=
    (⟨fun e h ↦ ((f e).symm (x.1 e h)).1, fun e h ↦ ((f e).symm (x.2 e h)).1⟩,
     ⟨fun e h ↦ ((f e).symm (x.1 e h)).2, fun e h ↦ ((f e).symm (x.2 e h)).2⟩)
  left_inv x := by
    rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    simp
    rfl
  right_inv x := by
    rcases x with ⟨_, _⟩
    simp
    rfl

private theorem multiply_indicators {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (h : R ↔ P ∧ Q) :
    (if P then (1 : k) else 0) * (if Q then 1 else 0) = (if R then 1 else 0) := by
  split_ifs <;> simp_all

/-- Adding widths pointwise amounts to taking the tensor product. -/
theorem binaryNetworkClass_add (a b : E → J) (w u : E → ℕ) :
    binaryNetworkClass (k := k) a b (fun e ↦ w e + u e) =
      binaryNetworkClass a b w * binaryNetworkClass a b u := by
  classical
  let f (e : E) : Fin (2 ^ w e) × Fin (2 ^ u e) ≃ Fin (2 ^ (w e + u e)) :=
    finProdFinEquiv.trans (finCongr (pow_add 2 (w e) (u e)).symm)
  apply (ofTensor_eq_iff _ _).2
  apply restricts_of_reindex (joinBasis (k := k) a b f)
  intro x
  simp only [tensorProduct, wireNetwork, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  have h : ((joinBasis (k := k) a b f (a e)) (x (a e))).1 e rfl =
      ((joinBasis (k := k) a b f (b e)) (x (b e))).2 e rfl ↔
      (x (a e)).1.1 e rfl = (x (b e)).1.2 e rfl ∧ (x (a e)).2.1 e rfl = (x (b e)).2.2 e rfl := by
    change f e (_, _) = f e (_, _) ↔ _
    rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  exact @multiply_indicators k _ _ _ _ (Classical.propDecidable _) (Classical.propDecidable _)
    (Classical.propDecidable _) h

/-- Width zero gives the tensor unit. -/
theorem binaryNetworkClass_zero (a b : E → J) :
    binaryNetworkClass (k := k) a b (fun _ ↦ 0) = 1 := by
  classical
  change ofTensor (wireNetwork (k := k) a b (fun _ ↦ Fin 1)) = ofTensor unit
  apply (ofTensor_eq_iff _ _).2
  let f (j : J) : PUnit ≃ ((e : E) → j = a e → Fin 1) × ((e : E) → j = b e → Fin 1) :=
    { toFun := fun _ ↦ edgeAssignment a b (I := fun _ ↦ Fin 1) (fun _ ↦ 0) j
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  apply restricts_of_reindex f
  intro x
  symm
  apply Finset.prod_eq_one
  intro e _
  exact ite_eq_left (Subsingleton.elim _ _)

variable [Nonempty J]

/-- Repeating all edge widths `n` times gives the `n`th power of the class. -/
theorem binaryNetworkClass_pow (a b : E → J) (w : E → ℕ) (n : ℕ) :
    binaryNetworkClass (k := k) a b (fun e ↦ n * w e) = binaryNetworkClass a b w ^ n := by
  induction n with
  | zero => simp [binaryNetworkClass_zero]
  | succ n ih => simp only [Nat.succ_mul, binaryNetworkClass_add, ih, pow_succ]

/-- The widths accumulated by a finite family of motifs give the product
of the corresponding restriction classes. -/
theorem binaryNetworkClass_sum {ι : Type*} (a b : E → J) (S : Finset ι) (ws : ι → E → ℕ) :
    binaryNetworkClass (k := k) a b (fun e ↦ ∑ i ∈ S, ws i e) =
      ∏ i ∈ S, binaryNetworkClass a b (ws i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [binaryNetworkClass_zero]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi, binaryNetworkClass_add, ih]

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MotifOrdinarySum
section
/-!
# From a restriction by a direct sum to an ordinary sum of images

The base identities in Theorem 6.1 use one local linear map per party for
each summand. A restriction from the direct sum supplies these maps by
restricting the original matrices to each summand's coordinate block.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor

open RestrictionClass

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]

/-- A finite direct sum dominating the demand yields an ordinary sum identity
with exactly the same indices, in the demand's given coordinate spaces. -/
theorem ordinary_sum_of_class_le_finset {ι : Type*} (s : Finset ι)
    (X : Tensor.{u,v,0} k J) (Y : ι → Tensor.{u,v,0} k J)
    (h : ofTensor X ≤ ∑ i ∈ s, ofTensor (Y i)) :
    ∃ L : ∀ i j, X.Basis j → (Y i).Basis j → k, X.coeff = ∑ i ∈ s, applyLocal (L i) (Y i).coeff := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty =>
    simp only [Finset.sum_empty] at h ⊢
    exact ⟨fun _ _ _ _ => 0, (zero_restricts_iff X).1 h⟩
  | insert a s ha ih =>
    obtain ⟨U, hU⟩ := ofTensor_surjective (∑ i ∈ s, ofTensor (Y i))
    rw [Finset.sum_insert ha, ← hU, ← ofTensor_directSum] at h
    obtain ⟨M, hM⟩ := (ofTensor_le_iff _ _).1 h
    let left := fun j c b => M j c (Sum.inl b)
    let right := fun j c b => M j c (Sum.inr b)
    let R : Tensor.{u,v,0} k J := .mk X.Basis X.finiteBasis (applyLocal right U.coeff)
    have hR : ofTensor R ≤ ∑ i ∈ s, ofTensor (Y i) := hU ▸ ⟨right, rfl⟩
    obtain ⟨N, hN⟩ := ih R hR
    let L := Function.update N a left
    refine ⟨L, ?_⟩
    calc
      X.coeff = applyLocal left (Y a).coeff + R.coeff :=
        hM.symm.trans (applyLocal_directSum (Y a) U M)
      _ = applyLocal (L a) (Y a).coeff + ∑ i ∈ s, applyLocal (L i) (Y i).coeff := by
        rw [hN]
        congr 1
        · simp [L]
        · exact Finset.sum_congr rfl fun i hi => by simp [L, ne_of_mem_of_not_mem hi ha]
      _ = _ := by rw [Finset.sum_insert ha]

/-- The direct-sum restriction in the fixed-motif comparison gives one
ordinary summand for each supply tensor. -/
theorem ordinary_sum_of_class_le {ι : Type*} [Fintype ι]
    (X : Tensor.{u,v,0} k J) (Y : ι → Tensor.{u,v,0} k J)
    (h : ofTensor X ≤ ∑ i, ofTensor (Y i)) :
    ∃ L : ∀ i j, X.Basis j → (Y i).Basis j → k, X.coeff = ∑ i, applyLocal (L i) (Y i).coeff :=
  ordinary_sum_of_class_le_finset Finset.univ X Y h

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MotifSupplyEnergy
section
/-!
# Positive spectral energy of a connected supply motif

In Theorem 6.1 the binary supply network restricts to the two-entry diagonal:
at each party the local map selects the same output color on every incident
wire. The selected coefficient is one precisely when the coloring is
constant along every edge. Connectivity therefore forces the sum of the
supply wire distances to be at least one at each spectral point.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifSelector.Supply

/-- Edgewise agreement of colors propagates along paths of the supply graph. -/
theorem color_eq_of_connected {J E I : Type*} (G : MotifSelector.Supply J E) (color : J → I)
    (h : ∀ e, color (G.src e) = color (G.dst e)) (j l : J) : color j = color l := by
  induction G.connected j l with
  | refl => rfl
  | tail _ step ih =>
    rcases step with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ih.trans (h e)
    · exact ih.trans (h e).symm

end MotifSelector.Supply

namespace WireTensor

variable {k J : Type*} [Fintype J] [Nonempty J]

/-- A connected network of equality wires realizes the diagonal by selecting
the output color on every incident half-wire. -/
theorem connectedNetwork_restricts_diagonal [CommSemiring k] {E I : Type*}
    [Fintype E] [Fintype I] (a b : E → J)
    (hconn : ∀ x : J → I, (∀ e, x (a e) = x (b e)) → ∀ i j, x i = x j) :
    Restricts (wireNetwork (k := k) a b (fun _ ↦ I)) (diagonal I) := by
  classical
  let W := wireNetwork (k := k) a b (fun _ ↦ I)
  let select (j : J) (i : I) : W.Basis j := ⟨fun _ _ ↦ i, fun _ _ ↦ i⟩
  refine ⟨_, (applyLocal_pullback select W.coeff).trans ?_⟩
  funext x
  simp only [W, select, wireNetwork, diagonal, Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h
    let j : J := Classical.ofNonempty
    exact ⟨x j, fun i ↦ hconn x h i j⟩
  · rintro ⟨c, hc⟩ e
    exact (hc (a e)).trans (hc (b e)).symm

namespace SpectralPoint

variable [Field k] {E : Type} [Fintype E] (F : SpectralPoint k J) (a b : E → J)
variable (hconn : ∀ x : J → Fin 2, (∀ e, x (a e) = x (b e)) → ∀ i j, x i = x j)
include hconn

/-- The binary supply network has value at least two, giving a logarithmic
lower bound on the sum of the edge distances. -/
theorem one_le_sum_connected_wireDistance : 1 ≤ ∑ e, F.wireDistance (a e) (b e) := by
  have h := F.monotone (connectedNetwork_restricts_diagonal (k := k) a b hconn)
  rw [F.value_diagonal_fin] at h
  have hreal : (2 : ℝ) ≤ F.value (wireNetwork a b (fun _ ↦ Fin 2)) := by exact_mod_cast h
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hreal
  have hsum := F.log2_value_binary_wireNetwork a b (fun _ ↦ 1)
  simpa only [pow_one, Nat.cast_one, one_mul] using
    ((one_le_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2 hlog).trans_eq hsum

/-- Some supply edge has positive spectral distance. -/
theorem exists_pos_connected_wireDistance : ∃ e, 0 < F.wireDistance (a e) (b e) := by
  by_contra! h
  have hnonpos := Finset.sum_nonpos (s := Finset.univ) (fun e _ ↦ h e)
  linarith [F.one_le_sum_connected_wireDistance a b hconn]

/-- The weighted supply energy in Theorem 6.1 is positive for every
spectral point when all edge masses are positive. -/
theorem connected_distanceEnergy_pos (q : E → ℝ) (hq : ∀ e, 0 < q e) :
    0 < MotifGrid.distanceEnergy q (fun e ↦ F.wireDistance (a e) (b e)) := by
  obtain ⟨e, he⟩ := F.exists_pos_connected_wireDistance a b hconn
  apply (mul_pos (hq e) (sq_pos_of_pos he)).trans_le
  exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hq i).le (sq_nonneg (F.wireDistance (a i) (b i))))
    (Finset.mem_univ e)

end SpectralPoint
end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralRealizable
section
/-!
# Finite configurations of spectral wire distances

A configuration of labelled points is realized up to scale when the distances
between labels are a single positive multiple of their distances in a spectral
wire pseudometric. Several labels may designate the same tensor party.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

/-- The data realizing a matrix of distances by finitely many tensor parties.
The ambient party set has at least two members, as in Section 2. -/
structure WireRealization (k : Type*) [Field k] {ι : Type*} (d : ι → ι → ℝ) where
  /-- Finite ambient party set, with at least two members, carrying the wire metric of the
  realization. -/
  Parties : Type
  [finiteParties : Fintype Parties]
  [nontrivialParties : Nontrivial Parties]
  /-- Spectral point that assigns the wire distance between ambient tensor parties. -/
  spectrum : SpectralPoint k Parties
  /-- Party representing each label of the given configuration. Labels may share a party. -/
  label : ι → Parties
  /-- Positive factor multiplying the spectral wire distances to recover the given labelled
  distances. -/
  scale : ℝ
  scale_pos : 0 < scale
  distances : ∀ i j, d i j = scale * spectrum.wireDistance (label i) (label j)

attribute [instance] WireRealization.finiteParties WireRealization.nontrivialParties

/-- Realizability up to a common positive scale, in the sense of Section 2.2. -/
def RealizableUpToScale (k : Type*) [Field k] {ι : Type*} (d : ι → ι → ℝ) : Prop :=
  Nonempty (WireRealization k d)

/-- Restrict or repeat any of the labels in a realized configuration. -/
theorem RealizableUpToScale.relabel {k ι μ : Type*} [Field k] {d : ι → ι → ℝ}
    (h : RealizableUpToScale k d) (f : μ → ι) :
    RealizableUpToScale k (fun i j => d (f i) (f j)) := by
  obtain ⟨w⟩ := h
  exact ⟨{ Parties := w.Parties, spectrum := w.spectrum, label := w.label ∘ f,
           scale := w.scale, scale_pos := w.scale_pos, distances := fun i j => w.distances _ _ }⟩

/-- The choice of units for the distance matrix does not affect realizability. -/
theorem RealizableUpToScale.smul {k ι : Type*} [Field k] {d : ι → ι → ℝ}
    (h : RealizableUpToScale k d) {c : ℝ} (hc : 0 < c) :
    RealizableUpToScale k (fun i j => c * d i j) := by
  obtain ⟨w⟩ := h
  refine ⟨{ Parties := w.Parties, spectrum := w.spectrum, label := w.label,
            scale := c * w.scale, scale_pos := mul_pos hc w.scale_pos, distances := ?_ }⟩
  intro i j
  rw [w.distances, mul_assoc]

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.WireGeodesic
section
/-!
# Fractional points in the spectral wire geometry

Corollary 2.5 and Section 4 of *VP and VNP differ over every field* use
the metric characterization of a point at a specified fraction along a
segment. The six-point transport inequality makes such a point unique in a
metric space and controls its dependence on both endpoints.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open WireTensor

variable {X : Type*} [PseudoMetricSpace X]

/-- The two endpoint distances specifying a fractional point. -/
def AtFraction (x y : X) (t : ℝ) (z : X) : Prop :=
  dist x z = t * dist x y ∧ dist z y = (1-t) * dist x y

/-- Every pair admits an interpolating point at each fraction. -/
def HasFractions (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (x y : X) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ z, AtFraction x y t z

/-- Equation (2.2), controlling interpolation along two segments. -/
def FractionTransport (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ {a b c d x y : X} {t : ℝ}, 0 ≤ t → t ≤ 1 → AtFraction a b t x → AtFraction c d t y →
    dist x y ≤ (1-t) * dist a c + t * dist b d

/-- Every finite list of points is jointly realized up to one scale in a
spectral wire pseudometric. -/
def RealizableConfigurations (k X : Type*) [Field k] [PseudoMetricSpace X] : Prop :=
  ∀ n (p : Fin n → X), RealizableUpToScale k (fun i j ↦ dist (p i) (p j))

theorem AtFraction.dist_eq_zero_of_transport (h : FractionTransport X)
    {x y z w : X} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : AtFraction x y t z) (hw : AtFraction x y t w) : dist z w = 0 := by
  have bound := h ht ht' hz hw
  simp only [dist_self, mul_zero, add_zero] at bound
  exact le_antisymm bound dist_nonneg

/-- Metric separation gives uniqueness at every fraction. -/
theorem atFraction_unique {Y : Type*} [MetricSpace Y] (h : FractionTransport Y)
    {x y z w : Y} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : AtFraction x y t z) (hw : AtFraction x y t w) : z = w :=
  dist_eq_zero.mp (hz.dist_eq_zero_of_transport h ht ht' hw)

end WireGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.WireCompletion
section
/-! # Midpoints in the completion of spectral wire geometry

The six-point transport inequality controls the displacement of midpoints
when their endpoints move. This makes midpoints of approximating endpoint
pairs a Cauchy sequence, as required in Corollary 2.5.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Set
open scoped Topology

/-- Exact midpoints pass through a dense isometry into a complete space if
midpoints in the source satisfy the fractional transport inequality. -/
theorem midpoints_of_dense_isometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [CompleteSpace Y] (f : X → Y) (hf : Isometry f) (hd : DenseRange f)
    (hmid : ∀ a b : X, ∃ z, AtFraction a b (1 / 2) z) (hT : FractionTransport X) :
    ∀ a b : Y, ∃ z, AtFraction a b (1 / 2) z := by
  intro a b
  have approx (y : Y) : ∃ x : ℕ → X, Tendsto (fun n ↦ f (x n)) atTop (𝓝 y) := by
    obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.mp (hd y)
    choose x hx using hw
    exact ⟨x, hlim.congr fun n ↦ (hx n).symm⟩
  obtain ⟨x, hx⟩ := approx a
  obtain ⟨y, hy⟩ := approx b
  choose mid hm using fun n ↦ hmid (x n) (y n)
  have hc : CauchySeq (fun n ↦ f (mid n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq ε hε
    refine ⟨max M N, fun i hi j hj ↦ ?_⟩
    have h₁ := hM i ((le_max_left M N).trans hi) j ((le_max_left M N).trans hj)
    have h₂ := hN i ((le_max_right M N).trans hi) j ((le_max_right M N).trans hj)
    have h := hT (by norm_num) (by norm_num) (hm i) (hm j)
    simp only [hf.dist_eq] at h₁ h₂ ⊢
    linarith only [h₁, h₂, h]
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, ?_, ?_⟩
  · apply tendsto_nhds_unique (hx.dist hz)
    exact ((hx.dist hy).const_mul (1 / 2 : ℝ)).congr fun n ↦ by
      simpa only [hf.dist_eq] using (hm n).1.symm
  · apply tendsto_nhds_unique (hz.dist hy)
    exact ((hx.dist hy).const_mul (1 - 1 / 2 : ℝ)).congr fun n ↦ by
      simpa only [hf.dist_eq] using (hm n).2.symm

end WireGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralSectorMap
section
/-!
# Interpolation on a sector of the spectral wire geometry

Section 4.1 constructs a sector from two constant-speed segments or rays
whose distance at parameter `r` equals `c * r`. Equation (2.2) forces
affine interpolation of sector coordinates to trace a constant-speed segment.
Taking the radial parameter set to be `Icc 0 R` gives a triangle, and taking
it to be `Ici 0` gives the entire quadrant.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

variable {X : Type*} [PseudoMetricSpace X]

/-- Coordinates in the nonnegative quadrant with radius in `S`. -/
def sectorDomain (S : Set ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ∈ S}

/-- Convexity of the radial interval gives convexity of the sector. -/
theorem sectorDomain_convex {S : Set ℝ} (hS : Convex ℝ S) : Convex ℝ (sectorDomain S) := by
  intro p hp q hq u v hu hv huv
  refine ⟨add_nonneg (mul_nonneg hu hp.1) (mul_nonneg hv hq.1),
    add_nonneg (mul_nonneg hu hp.2.1) (mul_nonneg hv hq.2.1), ?_⟩
  change u*p.1+v*q.1 + (u*p.2+v*q.2) ∈ S
  rw [show u*p.1+v*q.1 + (u*p.2+v*q.2) = u*(p.1+p.2)+v*(q.1+q.2) by ring]
  exact hS hp.2.2 hq.2.2 hu hv huv

theorem sectorRatio_mem (p : ℝ × ℝ) (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2) :
    0 ≤ p.2 / (p.1 + p.2) ∧ p.2 / (p.1 + p.2) ≤ 1 :=
  ⟨div_nonneg hp₂ (add_nonneg hp₁ hp₂), div_le_one_of_le₀ (by linarith) (add_nonneg hp₁ hp₂)⟩

theorem sectorRatio_mul (p : ℝ × ℝ) (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2) :
    p.2 / (p.1 + p.2) * (p.1 + p.2) = p.2 := by
  by_cases h : p.1 + p.2 = 0
  · have : p.2 = 0 := by linarith
    simp [this]
  · exact div_mul_cancel₀ _ h

/-- The point at fraction `v / (u + v)` on the chord joining the two rays at radius `u + v`.
The total function is used only on its sector domain. -/
noncomputable def sectorPoint (hf : HasFractions X) (a b : ℝ → X) (p : ℝ × ℝ) : X :=
  if hp : 0 ≤ p.1 ∧ 0 ≤ p.2 then
    (hf (a (p.1 + p.2)) (b (p.1 + p.2)) (p.2 / (p.1 + p.2))
      (sectorRatio_mem p hp.1 hp.2).1 (sectorRatio_mem p hp.1 hp.2).2).choose
  else a 0

theorem sectorPoint_radial_fraction (hf : HasFractions X) (a b : ℝ → X) (p : ℝ × ℝ)
    (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2) :
    AtFraction (a (p.1 + p.2)) (b (p.1 + p.2)) (p.2 / (p.1 + p.2)) (sectorPoint hf a b p) := by
  rw [sectorPoint, dite_eq_left ⟨hp₁, hp₂⟩]
  exact Exists.choose_spec _

/-- Distances from the two ends of the chord at the given radius. -/
theorem sectorPoint_boundary_distances (hf : HasFractions X) (a b : ℝ → X)
    {S : Set ℝ} {c : ℝ} (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {p : ℝ × ℝ} (hp : p ∈ sectorDomain S) :
    dist (a (p.1 + p.2)) (sectorPoint hf a b p) = c * p.2 ∧
    dist (sectorPoint hf a b p) (b (p.1 + p.2)) = c * p.1 := by
  obtain ⟨h₁, h₂⟩ := sectorPoint_radial_fraction hf a b p hp.1 hp.2.1
  rw [hc _ hp.2.2] at h₁ h₂
  have he := sectorRatio_mul p hp.1 hp.2.1
  constructor <;> linarith only [h₁, h₂, congrArg (c * ·) he]

/-- The horizontal coordinate axis agrees, up to distance zero, with the first ray. -/
theorem sectorPoint_axis_left (hf : HasFractions X) (a b : ℝ → X)
    {S : Set ℝ} {c : ℝ} (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {r : ℝ} (hr : 0 ≤ r) (hS : r ∈ S) : dist (a r) (sectorPoint hf a b (r, 0)) = 0 := by
  have hp : (r, 0) ∈ sectorDomain S := ⟨hr, le_rfl, by simpa using hS⟩
  simpa using (sectorPoint_boundary_distances hf a b hc hp).1

/-- The vertical coordinate axis agrees, up to distance zero, with the second ray. -/
theorem sectorPoint_axis_right (hf : HasFractions X) (a b : ℝ → X)
    {S : Set ℝ} {c : ℝ} (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {r : ℝ} (hr : 0 ≤ r) (hS : r ∈ S) : dist (sectorPoint hf a b (0, r)) (b r) = 0 := by
  have hp : (0, r) ∈ sectorDomain S := ⟨le_rfl, hr, by simpa using hS⟩
  simpa using (sectorPoint_boundary_distances hf a b hc hp).2

/-- A constant-speed boundary ray carries affine combinations of parameters to fractions. -/
private theorem ray_fraction {S : Set ℝ} {a : ℝ → X} {A : ℝ}
    (ha : ∀ r ∈ S, ∀ s ∈ S, dist (a r) (a s) = A * |r - s|)
    {r s t : ℝ} (hr : r ∈ S) (hs : s ∈ S) (hm : (1 - t) * r + t * s ∈ S)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    AtFraction (a r) (a s) t (a ((1-t)*r+t*s)) := by
  constructor
  · rw [ha _ hr _ hm, ha _ hr _ hs, show r - ((1-t)*r+t*s) = t*(r-s) by ring,
      abs_mul, abs_of_nonneg ht]
    ring
  · rw [ha _ hm _ hs, ha _ hr _ hs, show (1-t)*r+t*s - s = (1-t)*(r-s) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr ht')]
    ring

/-- Interpolating the coordinates of any two points in the sector interpolates their
images at the same fraction. This applies to both boundary and interior points. -/
theorem sectorPoint_atFraction (hf : HasFractions X) (hT : FractionTransport X)
    {a b : ℝ → X} {A B c : ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (ha : ∀ r ∈ S, ∀ s ∈ S, dist (a r) (a s) = A * |r - s|)
    (hb : ∀ r ∈ S, ∀ s ∈ S, dist (b r) (b s) = B * |r - s|)
    (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain S) (hq : q ∈ sectorDomain S)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    AtFraction (sectorPoint hf a b p) (sectorPoint hf a b q) t
      (sectorPoint hf a b ((1-t) • p + t • q)) := by
  let v := (1-t) • p + t • q
  have v₁ : v.1 = (1-t)*p.1+t*q.1 := rfl
  have v₂ : v.2 = (1-t)*p.2+t*q.2 := rfl
  have vr : v.1+v.2 = (1-t)*(p.1+p.2)+t*(q.1+q.2) := by rw [v₁, v₂]; ring
  have h₀ : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have hm := hS hp.2.2 hq.2.2 h₀ ht (show 1-t+t = 1 by ring)
  have hv : v ∈ sectorDomain S :=
    ⟨add_nonneg (mul_nonneg h₀ hp.1) (mul_nonneg ht hq.1),
     add_nonneg (mul_nonneg h₀ hp.2.1) (mul_nonneg ht hq.2.1), vr ▸ hm⟩
  have hva := ray_fraction ha hp.2.2 hq.2.2 hm ht ht'
  have hvb := ray_fraction hb hp.2.2 hq.2.2 hm ht ht'
  rw [← vr] at hva hvb
  obtain ⟨w, hw⟩ := hf (sectorPoint hf a b p) (sectorPoint hf a b q) t ht ht'
  have hu := hT ht ht' hva hw
  have hz := hT ht ht' hw hvb
  obtain ⟨hap, hbp⟩ := sectorPoint_boundary_distances hf a b hc hp
  obtain ⟨haq, hbq⟩ := sectorPoint_boundary_distances hf a b hc hq
  rw [hap, haq] at hu
  rw [hbp, hbq] at hz
  have htri := dist_triangle (a (v.1 + v.2)) w (b (v.1 + v.2))
  rw [hc _ hv.2.2] at htri
  have hwf : AtFraction (a (v.1+v.2)) (b (v.1+v.2)) (v.2/(v.1+v.2)) w := by
    have hu' : dist (a (v.1+v.2)) w ≤ c*v.2 := hu.trans_eq (by rw [v₂]; ring)
    have hz' : dist w (b (v.1+v.2)) ≤ c*v.1 := hz.trans_eq (by rw [v₁]; ring)
    have hmul := congrArg (c * ·) (sectorRatio_mul v hv.1 hv.2.1)
    constructor <;> rw [hc _ hv.2.2] <;> linarith only [hu', hz', htri, hmul]
  have hrat := sectorRatio_mem v hv.1 hv.2.1
  have hwH := hwf.dist_eq_zero_of_transport hT hrat.1 hrat.2
    (sectorPoint_radial_fraction hf a b v hv.1 hv.2.1)
  constructor
  · exact (PseudoMetricSpace.dist_eq_of_dist_zero _ hwH).symm.trans hw.1
  · rw [dist_comm]
    exact (PseudoMetricSpace.dist_eq_of_dist_zero _ hwH).symm.trans ((dist_comm _ _).trans hw.2)

/-- Exact distance between two fractions of the same chord, before passing to the metric
quotient. -/
private theorem chord_distance_of_le (hf : HasFractions X) (hT : FractionTransport X)
    {a b x y : X} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hx : AtFraction a b s x) (hy : AtFraction a b t y) :
    dist x y = (t - s) * dist a b := by
  let k := s / t
  have hk : 0 ≤ k := div_nonneg hs (hs.trans hst)
  have hk' : k ≤ 1 := div_le_one_of_le₀ hst (hs.trans hst)
  have hkt : k * t = s := by
    by_cases h : t = 0
    · have : s = 0 := by linarith
      simp [k, h, this]
    · exact div_mul_cancel₀ _ h
  obtain ⟨w, hw⟩ := hf a y k hk hk'
  have haw : dist a w = s * dist a b := by rw [hw.1, hy.1, ← mul_assoc, hkt]
  have hwy : dist w y = (t-s) * dist a b := by
    rw [hw.2, hy.1]
    linarith only [congrArg (· * dist a b) hkt]
  have hwb : AtFraction a b s w := by
    refine ⟨haw, ?_⟩
    linarith only [haw, hwy, hy.2, dist_triangle a w b, dist_triangle w y b]
  have hzero := hx.dist_eq_zero_of_transport hT hs (hst.trans ht) hwb
  rw [dist_comm x y, PseudoMetricSpace.dist_eq_of_dist_zero y hzero, dist_comm y w, hwy]

theorem AtFraction.chord_distance (hf : HasFractions X) (hT : FractionTransport X)
    {a b x y : X} {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : AtFraction a b s x) (hy : AtFraction a b t y) :
    dist x y = |s-t| * dist a b := by
  rcases le_total s t with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact chord_distance_of_le hf hT hs h ht' hx hy
  · rw [dist_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
    exact chord_distance_of_le hf hT ht h hs' hy hx

/-- A uniform continuity estimate comparing two slices. In particular it has no denominator
at the vertex of the sector. -/
theorem sectorPoint_distance_le (hf : HasFractions X) (hT : FractionTransport X)
    {a b : ℝ → X} {A B c : ℝ} {S : Set ℝ}
    (ha : ∀ r ∈ S, ∀ s ∈ S, dist (a r) (a s) = A * |r - s|)
    (hb : ∀ r ∈ S, ∀ s ∈ S, dist (b r) (b s) = B * |r - s|)
    (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain S) (hq : q ∈ sectorDomain S) :
    dist (sectorPoint hf a b p) (sectorPoint hf a b q) ≤
      (max A B + |c|) * |(p.1+p.2) - (q.1+q.2)| + |c| * |p.2-q.2| := by
  let r := p.1+p.2
  let R := q.1+q.2
  let s := p.2/r
  let t := q.2/R
  have hs := sectorRatio_mem p hp.1 hp.2.1
  have ht := sectorRatio_mem q hq.1 hq.2.1
  have hsr : s*r = p.2 := sectorRatio_mul p hp.1 hp.2.1
  have htR : t*R = q.2 := sectorRatio_mul q hq.1 hq.2.1
  have hR : 0 ≤ R := add_nonneg hq.1 hq.2.1
  obtain ⟨w, hw⟩ := hf (a R) (b R) s hs.1 hs.2
  have hrad := hT hs.1 hs.2 (sectorPoint_radial_fraction hf a b p hp.1 hp.2.1) hw
  rw [ha _ hp.2.2 _ hq.2.2, hb _ hp.2.2 _ hq.2.2] at hrad
  have hrad' : dist (sectorPoint hf a b p) w ≤ max A B * |r-R| := by
    apply hrad.trans
    change (1-s) * (A * |r-R|) + s * (B * |r-R|) ≤ _
    rw [← mul_assoc, ← mul_assoc, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left (le_max_left A B) (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_left (le_max_right A B) hs.1]
  have hchord := hw.chord_distance hf hT hs.1 hs.2 ht.1 ht.2
    (sectorPoint_radial_fraction hf a b q hq.1 hq.2.1)
  rw [hc _ hq.2.2] at hchord
  change dist w (sectorPoint hf a b q) = |s-t| * (c*R) at hchord
  have hrat : |s-t| * R ≤ |r-R| + |p.2-q.2| := by
    calc
      |s-t| * R = |s*R-t*R| := by rw [← sub_mul, abs_mul, abs_of_nonneg hR]
      _ ≤ |s*R-s*r| + |s*r-t*R| := abs_sub_le _ _ _
      _ = s*|r-R| + |p.2-q.2| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hs.1, abs_sub_comm R r, hsr, htR]
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hs.2 (abs_nonneg (r-R))]
  have hchord' : dist w (sectorPoint hf a b q) ≤ |c| * (|r-R|+|p.2-q.2|) := by
    calc
      _ = c * (|s-t| * R) := by rw [hchord]; ring
      _ ≤ |c| * (|s-t| * R) := mul_le_mul_of_nonneg_right (le_abs_self c)
        (mul_nonneg (abs_nonneg _) hR)
      _ ≤ _ := mul_le_mul_of_nonneg_left hrat (abs_nonneg _)
  change _ ≤ (max A B + |c|)*|r-R| + |c| *|p.2-q.2|
  linarith only [dist_triangle (sectorPoint hf a b p) w (sectorPoint hf a b q), hrad', hchord']

/-- The sector map is continuous on the closed triangle or quadrant, including its vertex. -/
theorem sectorPoint_continuousOn (hf : HasFractions X) (hT : FractionTransport X)
    {a b : ℝ → X} {A B c : ℝ} {S : Set ℝ}
    (ha : ∀ r ∈ S, ∀ s ∈ S, dist (a r) (a s) = A * |r - s|)
    (hb : ∀ r ∈ S, ∀ s ∈ S, dist (b r) (b s) = B * |r - s|)
    (hc : ∀ r ∈ S, dist (a r) (b r) = c * r) :
    ContinuousOn (sectorPoint hf a b) (sectorDomain S) := by
  intro q hq
  apply tendsto_iff_dist_tendsto_zero.mpr
  let g (p : ℝ × ℝ) := (max A B + |c|) * |(p.1+p.2) - (q.1+q.2)| + |c| * |p.2-q.2|
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) (g := g)
  · exact Filter.Eventually.mono self_mem_nhdsWithin fun _ hp ↦
      sectorPoint_distance_le hf hT ha hb hc hp hq
  · have hg : Continuous g := by unfold g; fun_prop
    simpa [g] using (hg.continuousWithinAt (s := sectorDomain S) (x := q)).tendsto

end WireGeometry

end VPVNP
end Computability
end OAI
end
end
