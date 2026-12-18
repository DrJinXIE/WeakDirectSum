module
-- Split at an original section boundary. See NOTICE and audit/line-limits.md.
public import Lemmata.FockCircuits.CoreFirst

@[expose] public section
-- ORIGINAL MODULE Lemmata.FockCircuits.NormalSymbol
section


set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

noncomputable def creationLinear : OneParticle R →ₗ[R] Module.End R (Fock R) :=
  (Algebra.lmul R (Fock R)).toLinearMap.comp (ExteriorAlgebra.ι R)

noncomputable def contractionLinear : OneParticle R →ₗ[R] Module.End R (Fock R) :=
  (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))).comp
    (coordinateDual R)

@[simp] theorem creationLinear_apply (a : OneParticle R) :
    creationLinear R a = createVector R a := rfl

@[simp] theorem contractionLinear_apply (a : OneParticle R) :
    contractionLinear R a = contractVector R a := rfl

abbrev NormalPair := Module.End R (Fock R) × Module.End R (Fock R)

noncomputable def normalStep :
    (OneParticle R × OneParticle R) →ₗ[R] NormalPair R →ₗ[R] NormalPair R :=
  LinearMap.mk₂ R
    (fun a T => ((createVector R a.1).comp T.1 + T.2.comp (contractVector R a.2),
      -(createVector R a.1).comp T.2 - T.1.comp (contractVector R a.2)))
    (by
      intro a b T
      change ((creationLinear R (a.1 + b.1)).comp T.1 +
          T.2.comp (contractionLinear R (a.2 + b.2)),
        -(creationLinear R (a.1 + b.1)).comp T.2 -
          T.1.comp (contractionLinear R (a.2 + b.2))) = _
      simp only [map_add, LinearMap.add_comp, LinearMap.comp_add,
        creationLinear_apply, contractionLinear_apply, Prod.mk_add_mk]
      apply Prod.ext <;> module)
    (by
      intro c a T
      change ((creationLinear R (c • a.1)).comp T.1 +
          T.2.comp (contractionLinear R (c • a.2)),
        -(creationLinear R (c • a.1)).comp T.2 -
          T.1.comp (contractionLinear R (c • a.2))) = _
      simp only [map_smul, LinearMap.smul_comp, LinearMap.comp_smul,
        creationLinear_apply, contractionLinear_apply, Prod.smul_mk,
        smul_add, smul_sub, smul_neg])
    (by
      intro a T U
      apply Prod.ext <;>
        simp only [Prod.fst_add, Prod.snd_add, LinearMap.comp_add, LinearMap.add_comp] <;>
        module)
    (by
      intro c a T
      apply Prod.ext <;>
        simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.comp_smul,
          LinearMap.smul_comp, smul_add, smul_sub, smul_neg])

theorem normalStep_square (a : OneParticle R × OneParticle R) (T : NormalPair R) :
    normalStep R a (normalStep R a T) = 0 := by
  apply Prod.ext
  · apply LinearMap.ext
    intro x
    change createVector R a.1
        (createVector R a.1 (T.1 x) + T.2 (contractVector R a.2 x)) +
      (-createVector R a.1 (T.2 (contractVector R a.2 x)) -
        T.1 (contractVector R a.2 (contractVector R a.2 x))) = 0
    rw [map_add, createVector_createVector_self,
      contractVector_contractVector_self, map_zero]
    module
  · apply LinearMap.ext
    intro x
    change -createVector R a.1
        (-createVector R a.1 (T.2 x) - T.1 (contractVector R a.2 x)) -
      (createVector R a.1 (T.1 (contractVector R a.2 x)) +
        T.2 (contractVector R a.2 (contractVector R a.2 x))) = 0
    rw [map_sub, map_neg, createVector_createVector_self,
      contractVector_contractVector_self, map_zero]
    module

noncomputable def normalPair :
    ExteriorAlgebra R (OneParticle R × OneParticle R) →ₗ[R] NormalPair R :=
  CliffordAlgebra.foldr (0 : QuadraticForm R (OneParticle R × OneParticle R))
    (normalStep R) (by intro a T; simpa using normalStep_square R a T)
    (LinearMap.id, LinearMap.id)

noncomputable def normalSymbol :
    ExteriorAlgebra R (OneParticle R × OneParticle R) →ₗ[R] Module.End R (Fock R) :=
  (LinearMap.fst R (Module.End R (Fock R)) (Module.End R (Fock R))).comp (normalPair R)

@[simp] theorem normalPair_one : normalPair R 1 = (LinearMap.id, LinearMap.id) := by
  unfold normalPair
  rw [CliffordAlgebra.foldr_one]

theorem normalPair_ι_mul (a : OneParticle R × OneParticle R)
    (x : ExteriorAlgebra R (OneParticle R × OneParticle R)) :
    normalPair R (ExteriorAlgebra.ι R a * x) = normalStep R a (normalPair R x) := by
  unfold normalPair
  rw [CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]

theorem normalPair_word (L : List (OneParticle R × OneParticle R)) :
    normalPair R (L.map (ExteriorAlgebra.ι R)).prod =
      (normalList R L, (-1 : R) ^ L.length • normalList R L) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, normalPair_ι_mul, ih]
    apply Prod.ext
    · apply LinearMap.ext
      intro x
      change createVector R a.1 (normalList R L x) +
        (-1 : R) ^ L.length • normalList R L (contractVector R a.2 x) = _
      rfl
    · apply LinearMap.ext
      intro x
      have hs : (-1 : R) ^ L.length * (-1 : R) ^ L.length = 1 := by
        rw [← mul_pow]
        simp
      change -createVector R a.1 (((-1 : R) ^ L.length) • normalList R L x) -
        normalList R L (contractVector R a.2 x) = _
      simp only [normalList_cons, List.length_cons, LinearMap.smul_apply,
        map_smul, smul_add, smul_smul, pow_succ, mul_neg, mul_one, neg_smul]
      match_scalars <;>
        rcases neg_one_pow_eq_or R L.length with hsign | hsign <;>
        simp [hsign]

theorem normalSymbol_word (L : List (OneParticle R × OneParticle R)) :
    normalSymbol R (L.map (ExteriorAlgebra.ι R)).prod = normalList R L := by
  change (normalPair R (L.map (ExteriorAlgebra.ι R)).prod).1 = _
  rw [normalPair_word]

noncomputable def augmentation : Fock R →ₐ[R] R :=
  ExteriorAlgebra.algebraMapInv

@[simp] theorem augmentation_ι (v : OneParticle R) :
    augmentation R (ExteriorAlgebra.ι R v) = 0 := by
  simp only [augmentation, ExteriorAlgebra.algebraMapInv,
    ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply]

@[simp] theorem augmentation_createVector (v : OneParticle R) (x : Fock R) :
    augmentation R (createVector R v x) = 0 := by
  rw [createVector_apply, map_mul, augmentation_ι, zero_mul]

theorem normalList_one (L : List (OneParticle R × OneParticle R)) :
    normalList R L 1 = (L.map fun a => ExteriorAlgebra.ι R a.1).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [normalList_cons, contractVector_one, map_zero, smul_zero,
      add_zero, ih, createVector_apply, List.map_cons, List.prod_cons]

theorem augmentation_normalList_one (L : List (OneParticle R × OneParticle R)) :
    augmentation R (normalList R L 1) = if L = [] then 1 else 0 := by
  rw [normalList_one]
  cases L with
  | nil => simp
  | cons a L => simp only [List.map_cons, List.prod_cons, map_mul,
      augmentation_ι, zero_mul, List.cons_ne_nil, ite_false]

theorem augmentation_normalList_creators (L : List (OneParticle R × OneParticle R))
    (x : Fock R) :
    augmentation R (normalList R L x) =
      augmentation R (normalList R (L.map fun a => (0, a.2)) x) := by
  induction L generalizing x with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, normalList_cons, map_add, map_smul,
      augmentation_createVector, zero_add, List.length_map]
    rw [ih]

theorem augmentation_basis (I : Finset ℕ) :
    augmentation R (basis R I) = if I = ∅ then 1 else 0 := by
  classical
  by_cases hI : I = ∅
  · subst I
    simp
  have hsort : I.sort ≠ [] := by
    intro hs
    have hc : I.card = 0 := by
      simpa only [Finset.length_sort, List.length_nil] using congrArg List.length hs
    exact hI (Finset.card_eq_zero.mp hc)
  obtain ⟨i, A, hA⟩ := List.exists_cons_of_ne_nil hsort
  rw [basis_eq_sorted_prod, hA, List.map_cons, List.prod_cons, map_mul]
  simp only [generator, augmentation_ι, zero_mul, hI, ite_false]

theorem augmentation_eq_basis_empty (x : Fock R) :
    augmentation R x = (basis R).repr x ∅ := by
  have he : (augmentation R).toLinearMap = (basis R).coord ∅ := by
    apply (basis R).ext
    intro I
    change augmentation R (basis R I) = (basis R).repr (basis R I) ∅
    rw [Module.Basis.repr_self_apply]
    exact augmentation_basis R I
  exact LinearMap.congr_fun he x

end Lemmata.FockCircuits.Fock
end

-- ORIGINAL MODULE Lemmata.FockCircuits.CrossingCircuit
section


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Lemmata.FockCircuits.CrossingCircuit

open FiniteIdentity
open scoped BigOperators

noncomputable section

variable (R : Type*) [CommRing R]

def cutoffEmbedding {E L : ℕ} (hEL : E ≤ L) : ↥(fullCutoff E) ↪ Index L where
  toFun I := ⟨I.val, Finset.mem_powerset.mpr (by
    intro i hi
    have he := mem_fullCutoff.mp I.property
    have hw := Finset.single_le_sum (f := fun j : ℕ => 2 * j + 1)
      (fun _ _ => Nat.zero_le _) hi
    change 2 * i + 1 ≤ doubledEnergy I.val at hw
    exact Finset.mem_range.mpr (by omega))⟩
  inj' I J h := Subtype.ext (congrArg (fun z : Index L => z.val) h)

theorem cutoffEmbedding_covers (L : ℕ) (s : Index L) (hs : doubledEnergy s.val ≤ 2 * L) :
    s ∈ Set.range (cutoffEmbedding (E := L) (L := L) le_rfl) := by
  refine ⟨⟨s.val, mem_fullCutoff.mpr hs⟩, ?_⟩
  exact Subtype.ext rfl

theorem cutoffEmbedding_energy {E L : ℕ} (hEL : E ≤ L) (j : ↥(fullCutoff E)) :
    doubledEnergy (cutoffEmbedding hEL j).val ≤ 2 * E := mem_fullCutoff.mp j.property

def markedMode (L W : ℕ) (r : Fin W) (v : State R L) : Matrix (Index L) (Index L) R :=
  diagonal R L (shift W r) (mark R L W r v)

def oppositeMode (L W : ℕ) (r : Fin W) (v : State R L) : Matrix (Index L) (Index L) R :=
  diagonal R L (-shift W r) v

theorem markedMode_zero_above {L E W : ℕ} (r : Fin W) (v : State R L) (s j : Index L)
    (hs : 2 * L < doubledEnergy s.val) (hj : doubledEnergy j.val ≤ 2 * E)
    (hcut : 2 * E + W ≤ 2 * L) : markedMode R L W r v s j = 0 := by
  have hs' : (2 : ℤ) * L < doubledEnergy s.val := by exact_mod_cast hs
  have hj' : (doubledEnergy j.val : ℤ) ≤ 2 * E := by exact_mod_cast hj
  have hcut' : (2 : ℤ) * E + W ≤ 2 * L := by exact_mod_cast hcut
  have hr := (shift_bounds W r).2
  have he : (doubledEnergy s.val : ℤ) - doubledEnergy j.val ≠ shift W r := by omega
  simp only [markedMode, diagonal, ite_eq_right he]

theorem oppositeMode_zero_above {L E W : ℕ} (r : Fin W) (v : State R L) (s j : Index L)
    (hs : 2 * L < doubledEnergy s.val) (hj : doubledEnergy j.val ≤ 2 * E)
    (hcut : 2 * E + W ≤ 2 * L) : oppositeMode R L W r v s j = 0 := by
  have hs' : (2 : ℤ) * L < doubledEnergy s.val := by exact_mod_cast hs
  have hj' : (doubledEnergy j.val : ℤ) ≤ 2 * E := by exact_mod_cast hj
  have hcut' : (2 : ℤ) * E + W ≤ 2 * L := by exact_mod_cast hcut
  have hr := (shift_bounds W r).1
  have he : (doubledEnergy s.val : ℤ) - doubledEnergy j.val ≠ -shift W r := by omega
  simp only [oppositeMode, diagonal, ite_eq_right he]

theorem matrix_product_cut {S T : Type*} [Fintype S] [Fintype T]
    (index : T ↪ S) (A B : Matrix S S R) (i j : S)
    (hzero : ∀ s ∉ Set.range index, A i s * B s j = 0) :
    (A * B) i j = ∑ t, A i (index t) * B (index t) j := by
  rw [Matrix.mul_apply]
  exact (Fintype.sum_of_injective index index.injective _ _ hzero (fun _ => rfl)).symm

variable {I J ρ : Type*} [Fintype I] [Fintype J] [Fintype ρ]

def coefficientA {L W : ℕ} (a : I → State R L) (action : J → Index L) (middle : ρ ↪ Index L)
    (s : Fin W × ρ) (i : I) (j : J) : R := markedMode R L W s.1 (a i) (middle s.2) (action j)

def coefficientB {L W : ℕ} (b : I → State R L) (action : J → Index L) (middle : ρ ↪ Index L)
    (s : Fin W × ρ) (i : I) (j : J) : R := oppositeMode R L W s.1 (b i) (action j) (middle s.2)

def coefficientC {L W : ℕ} (a : I → State R L) (action : J → Index L) (middle : ρ ↪ Index L)
    (s : Fin W × ρ) (i : I) (j : J) : R := markedMode R L W s.1 (a i) (action j) (middle s.2)

def coefficientD {L W : ℕ} (b : I → State R L) (action : J → Index L) (middle : ρ ↪ Index L)
    (s : Fin W × ρ) (i : I) (j : J) : R := oppositeMode R L W s.1 (b i) (middle s.2) (action j)

omit [Fintype I] [Fintype J] [Fintype ρ] in
/-- The energy filters insert the intermediate cutoff into both products of the finite signed identity. -/
theorem coefficient_identity_of_signed [Fintype I] [Fintype J] [Fintype ρ]
    [DecidableEq I] [DecidableEq J] {L E W : ℕ}
    (a b : I → State R L) (action : J → Index L) (middle : ρ ↪ Index L)
    (haction : ∀ j, doubledEnergy (action j).val ≤ 2 * E)
    (hcover : ∀ s : Index L, doubledEnergy s.val ≤ 2 * L → s ∈ Set.range middle)
    (hcut : 2 * E + W ≤ 2 * L)
    (hsigned : ∀ i k j l,
      (∑ r : Fin W,
        ((oppositeMode R L W r (b k) * markedMode R L W r (a i)) (action l) (action j) -
          (sigma W : R) *
            ((markedMode R L W r (a i) * oppositeMode R L W r (b k)) (action l) (action j)))) =
        if i = k then (if j = l then 1 else 0) else 0)
    (i k : I) (j l : J) :
    (∑ s : Fin W × ρ, coefficientA R a action middle s i j * coefficientB R b action middle s k l) -
      (sigma W : R) *
        (∑ s : Fin W × ρ, coefficientC R a action middle s i l * coefficientD R b action middle s k j) =
      if i = k then (if j = l then 1 else 0) else 0 := by
  have hBA (r : Fin W) :
      (oppositeMode R L W r (b k) * markedMode R L W r (a i)) (action l) (action j) =
        ∑ t, oppositeMode R L W r (b k) (action l) (middle t) *
          markedMode R L W r (a i) (middle t) (action j) := by
    apply matrix_product_cut R middle
    intro s hs
    have henergy : 2 * L < doubledEnergy s.val := by
      by_contra! henergy
      exact hs (hcover s henergy)
    rw [markedMode_zero_above R r (a i) s (action j) henergy (haction j) hcut, mul_zero]
  have hAB (r : Fin W) :
      (markedMode R L W r (a i) * oppositeMode R L W r (b k)) (action l) (action j) =
        ∑ t, markedMode R L W r (a i) (action l) (middle t) *
          oppositeMode R L W r (b k) (middle t) (action j) := by
    apply matrix_product_cut R middle
    intro s hs
    have henergy : 2 * L < doubledEnergy s.val := by
      by_contra! henergy
      exact hs (hcover s henergy)
    rw [oppositeMode_zero_above R r (b k) s (action j) henergy (haction j) hcut, mul_zero]
  have h := hsigned i k j l
  simp_rw [hBA, hAB] at h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  simp only [coefficientA, coefficientB, coefficientC, coefficientD, Fintype.sum_prod_type]
  calc
    _ = (∑ r : Fin W, ∑ t : ρ,
        oppositeMode R L W r (b k) (action l) (middle t) *
          markedMode R L W r (a i) (middle t) (action j)) -
        (sigma W : R) *
          (∑ r : Fin W, ∑ t : ρ, markedMode R L W r (a i) (action l) (middle t) *
            oppositeMode R L W r (b k) (middle t) (action j)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro t ht
      exact mul_comm _ _
    _ = _ := h

section SignedAssembly

open Lemmata.FockCircuits.Matrix

variable {R} {X O P K : Type*} [Fintype P] [Fintype K]

/-- Apply the common sign after the negative matrix product, retaining the shared bank once. -/
def scaleSecond (s : R) (bank : CircuitFamily R X (Bool × P)) :
    CircuitFamily R X (Bool × P) :=
  bank.substitute (CircuitBuilders.family fun p : Bool × P =>
    if p.1 then CircuitBuilders.input p else
      CircuitBuilders.mul (CircuitBuilders.scalar s) (CircuitBuilders.input p))

theorem size_scaleSecond {R : Type*} [CommRing R] {X P : Type*} [Fintype P]
    (s : R) (bank : CircuitFamily R X (Bool × P)) :
    (scaleSecond s bank).size = bank.size + Fintype.card P := by
  simp [scaleSecond, Fintype.sum_prod_type]

theorem eval_scaleSecond {R : Type*} [CommRing R] {X P : Type*} [Fintype P]
    {A : Type*} [Add A] [Mul A]
    (s : R) (bank : CircuitFamily R X (Bool × P)) (r : R → A) (x : X → A)
    (b : Bool) (p : P) :
    (scaleSecond s bank).eval r x (b, p) =
      if b then bank.eval r x (true, p) else r s * bank.eval r x (false, p) := by
  cases b <;> simp [scaleSecond]

@[simp] theorem polynomial_scaleSecond_true (s : R)
    (bank : CircuitFamily R X (Bool × P)) (p : P) :
    (scaleSecond s bank).polynomial (true, p) = bank.polynomial (true, p) :=
  eval_scaleSecond s bank (algebraMap R (FreeAlgebra R X)) (FreeAlgebra.ι R) true p

@[simp] theorem polynomial_scaleSecond_false (s : R)
    (bank : CircuitFamily R X (Bool × P)) (p : P) :
    (scaleSecond s bank).polynomial (false, p) = s • bank.polynomial (false, p) := by
  change (scaleSecond s bank).eval (algebraMap R (FreeAlgebra R X)) (FreeAlgebra.ι R)
    (false, p) = _
  rw [eval_scaleSecond]
  simp [Algebra.smul_def, CircuitFamily.polynomial]

def compile (s : R) (bank : CircuitFamily R X O)
    (sa sb sc sd : ρ × J → O) (sy : J × K → O) (u : J × K → X)
    (p : OrderedMatrixAlgorithm R ρ J K) (q : OrderedMatrixAlgorithm R K J ρ)
    (zp : OrderedMatrixAlgorithm R K ρ J) (zm : OrderedMatrixAlgorithm R J ρ K) :
    CircuitFamily R X PUnit :=
  Assembly.finish (scaleSecond s (FourProducts.build bank sa sb sc sd sy p q zp zm)) u

theorem size_compile (s : R) (bank : CircuitFamily R X O)
    (sa sb sc sd : ρ × J → O) (sy : J × K → O) (u : J × K → X)
    (p : OrderedMatrixAlgorithm R ρ J K) (q : OrderedMatrixAlgorithm R K J ρ)
    (zp : OrderedMatrixAlgorithm R K ρ J) (zm : OrderedMatrixAlgorithm R J ρ K) :
    (compile s bank sa sb sc sd sy u p q zp zm).size =
      bank.size + p.size + q.size + zp.size + zm.size +
        4 * (Fintype.card J * Fintype.card K) := by
  rw [compile, Assembly.size_finish, size_scaleSecond, FourProducts.size_build,
    Fintype.card_prod]
  omega

theorem polynomial_compile (s : R) (bank : CircuitFamily R X O)
    (sa sb sc sd : ρ × J → O) (sy : J × K → O) (y u : Matrix J K X)
    (hy : ∀ j t, bank.polynomial (sy (j, t)) = FreeAlgebra.ι R (y j t))
    (p : OrderedMatrixAlgorithm R ρ J K) (q : OrderedMatrixAlgorithm R K J ρ)
    (zp : OrderedMatrixAlgorithm R K ρ J) (zm : OrderedMatrixAlgorithm R J ρ K) :
    (compile s bank sa sb sc sd sy (fun v => u v.1 v.2) p q zp zm).polynomial PUnit.unit =
      orderedAssembly
        (Matrix.of (fun r j => bank.polynomial (sa (r, j))))
        (Matrix.of (fun r j => bank.polynomial (sb (r, j))))
        (Matrix.of (fun r j => s • bank.polynomial (sc (r, j))))
        (Matrix.of (fun r j => bank.polynomial (sd (r, j))))
        (Matrix.of (fun j t => FreeAlgebra.ι R (y j t)))
        (Matrix.of (fun j t => FreeAlgebra.ι R (u j t))) := by
  apply Assembly.polynomial_finish_eq_orderedAssembly
  · intro l t
    rw [polynomial_scaleSecond_true, FourProducts.polynomial_build_true]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hy]
  · intro l t
    rw [polynomial_scaleSecond_false, FourProducts.polynomial_build_false]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hy,
      Algebra.smul_def, Finset.mul_sum, mul_assoc]

omit [Fintype J] [Fintype ρ] in
theorem coefficientRows_scale [Fintype J] [Fintype ρ] {A : Type*} [Semiring A] [Algebra R A]
    (s : R) (a : ρ → I → J → R) (x : I → A) (r : ρ) (j : J) :
    coefficientRows (fun r i j => s * a r i j) x r j = s • coefficientRows a x r j := by
  simp only [coefficientRows, mul_smul, Finset.smul_sum]

theorem polynomial_compile_crossing [DecidableEq I] [DecidableEq J]
    (s : R) (a b c d : ρ → I → J → R)
    (hcoeff : ∀ i j k l,
      (∑ r, a r i j * b r k l) + s * (∑ r, c r i l * d r k j) =
        if i = k then (if j = l then 1 else 0) else 0)
    (bank : CircuitFamily R X O) (sa sb sc sd : ρ × J → O) (sy : J × K → O)
    (x v : I → X) (y u : Matrix J K X)
    (ha : ∀ r j, bank.polynomial (sa (r, j)) =
      coefficientRows a (fun i => FreeAlgebra.ι R (x i)) r j)
    (hb : ∀ r j, bank.polynomial (sb (r, j)) =
      coefficientRows b (fun i => FreeAlgebra.ι R (v i)) r j)
    (hc : ∀ r j, bank.polynomial (sc (r, j)) =
      coefficientRows c (fun i => FreeAlgebra.ι R (x i)) r j)
    (hd : ∀ r j, bank.polynomial (sd (r, j)) =
      coefficientRows d (fun i => FreeAlgebra.ι R (v i)) r j)
    (hy : ∀ j t, bank.polynomial (sy (j, t)) = FreeAlgebra.ι R (y j t))
    (p : OrderedMatrixAlgorithm R ρ J K) (q : OrderedMatrixAlgorithm R K J ρ)
    (zp : OrderedMatrixAlgorithm R K ρ J) (zm : OrderedMatrixAlgorithm R J ρ K) :
    (compile s bank sa sb sc sd sy (fun z => u z.1 z.2) p q zp zm).polynomial PUnit.unit =
      batchedCrossing (fun i => FreeAlgebra.ι R (x i)) (fun i => FreeAlgebra.ι R (v i))
        (Matrix.of (fun j t => FreeAlgebra.ι R (y j t)))
        (Matrix.of (fun j t => FreeAlgebra.ι R (u j t))) := by
  rw [polynomial_compile s bank sa sb sc sd sy y u hy p q zp zm]
  have ha' : Matrix.of (fun r j => bank.polynomial (sa (r, j))) =
      coefficientRows a (fun i => FreeAlgebra.ι R (x i)) := by ext r j; exact ha r j
  have hb' : Matrix.of (fun r j => bank.polynomial (sb (r, j))) =
      coefficientRows b (fun i => FreeAlgebra.ι R (v i)) := by ext r j; exact hb r j
  have hc' : Matrix.of (fun r j => s • bank.polynomial (sc (r, j))) =
      coefficientRows (fun r i j => s * c r i j) (fun i => FreeAlgebra.ι R (x i)) := by
    ext r j
    rw [Matrix.of_apply, hc, coefficientRows_scale]
  have hd' : Matrix.of (fun r j => bank.polynomial (sd (r, j))) =
      coefficientRows d (fun i => FreeAlgebra.ι R (v i)) := by ext r j; exact hd r j
  rw [ha', hb', hc', hd']
  apply directAssembly_eq_crossing
  intro i j k l
  simpa only [mul_assoc, ← Finset.mul_sum] using hcoeff i j k l

end SignedAssembly

section ModeAssembly

variable {R} {X O K : Type*} [Fintype K]

/-- The universal coefficient banks and the finite signed identity assemble a shared crossing circuit. -/
theorem compile_modes_correct [DecidableEq I] [DecidableEq J] {L E W : ℕ}
    (a b : I → State R L) (action : J → Index L) (middle : ρ ↪ Index L)
    (haction : ∀ j, doubledEnergy (action j).val ≤ 2 * E)
    (hcover : ∀ z : Index L, doubledEnergy z.val ≤ 2 * L → z ∈ Set.range middle)
    (hcut : 2 * E + W ≤ 2 * L)
    (hsigned : ∀ i k j l,
      (∑ r : Fin W,
        ((oppositeMode R L W r (b k) * markedMode R L W r (a i)) (action l) (action j) -
          (sigma W : R) *
            ((markedMode R L W r (a i) * oppositeMode R L W r (b k)) (action l) (action j)))) =
        if i = k then (if j = l then 1 else 0) else 0)
    (bank : CircuitFamily R X O)
    (sa sb sc sd : (Fin W × ρ) × J → O) (sy : J × K → O)
    (x v : I → X) (y u : Matrix J K X)
    (ha : ∀ r j, bank.polynomial (sa (r, j)) =
      coefficientRows (coefficientA R a action middle) (fun i => FreeAlgebra.ι R (x i)) r j)
    (hb : ∀ r j, bank.polynomial (sb (r, j)) =
      coefficientRows (coefficientB R b action middle) (fun i => FreeAlgebra.ι R (v i)) r j)
    (hc : ∀ r j, bank.polynomial (sc (r, j)) =
      coefficientRows (coefficientC R a action middle) (fun i => FreeAlgebra.ι R (x i)) r j)
    (hd : ∀ r j, bank.polynomial (sd (r, j)) =
      coefficientRows (coefficientD R b action middle) (fun i => FreeAlgebra.ι R (v i)) r j)
    (hy : ∀ j t, bank.polynomial (sy (j, t)) = FreeAlgebra.ι R (y j t))
    (p : OrderedMatrixAlgorithm R (Fin W × ρ) J K)
    (q : OrderedMatrixAlgorithm R K J (Fin W × ρ))
    (zp : OrderedMatrixAlgorithm R K (Fin W × ρ) J)
    (zm : OrderedMatrixAlgorithm R J (Fin W × ρ) K) :
    (compile (-(sigma W : R)) bank sa sb sc sd sy (fun z => u z.1 z.2) p q zp zm).polynomial
        PUnit.unit =
      batchedCrossing (fun i => FreeAlgebra.ι R (x i)) (fun i => FreeAlgebra.ι R (v i))
        (Matrix.of (fun j t => FreeAlgebra.ι R (y j t)))
        (Matrix.of (fun j t => FreeAlgebra.ι R (u j t))) ∧
    (compile (-(sigma W : R)) bank sa sb sc sd sy (fun z => u z.1 z.2) p q zp zm).size =
      bank.size + p.size + q.size + zp.size + zm.size +
        4 * (Fintype.card J * Fintype.card K) := by
  refine ⟨?_, size_compile _ _ _ _ _ _ _ _ _ _ _ _⟩
  apply polynomial_compile_crossing (-(sigma W : R))
    (coefficientA R a action middle) (coefficientB R b action middle)
    (coefficientC R a action middle) (coefficientD R b action middle) _
    bank sa sb sc sd sy x v y u ha hb hc hd hy p q zp zm
  intro i j k l
  simpa only [neg_mul, sub_eq_add_neg] using
    coefficient_identity_of_signed R a b action middle haction hcover hcut hsigned i k j l

end ModeAssembly

end

end Lemmata.FockCircuits.CrossingCircuit
end

-- ORIGINAL MODULE Lemmata.FockCircuits.KernelCoevaluation
section


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

theorem exteriorBasis_mul_ordered {M D : Type*} [AddCommGroup M] [Module R M]
    [LinearOrder D] (b : Module.Basis D R M) (I J : Finset D)
    (hIJ : ∀ i ∈ I, ∀ j ∈ J, i < j) :
    b.ExteriorAlgebra I * b.ExteriorAlgebra J = b.ExteriorAlgebra (I ∪ J) := by
  have hsort : (I ∪ J).sort = I.sort ++ J.sort := by
    apply (Finset.sortedLT_sort _).eq_of_mem_iff
    · exact List.sortedLT_append.mpr ⟨I.sortedLT_sort, J.sortedLT_sort,
        by simpa only [Finset.mem_sort] using hIJ⟩
    · intro d
      simp
  rw [Fock.exteriorBasis_eq_sorted_prod R b,
    Fock.exteriorBasis_eq_sorted_prod R b,
    Fock.exteriorBasis_eq_sorted_prod R b, hsort, List.map_append, List.prod_append]

@[simp] theorem colourBasis_empty : colourBasis R ∅ = 1 := by
  exact (Fock.exteriorBasis_eq_sorted_prod R _ ∅).trans (by simp)

theorem colourBasis_split (I J : Finset ℕ) :
    colourBasis R (colourIndex I ∅) * colourBasis R (colourIndex ∅ J) =
      colourBasis R (colourIndex I J) := by
  unfold colourBasis
  have hIJ : ∀ i ∈ colourIndex I ∅, ∀ j ∈ colourIndex ∅ J, i < j := by
    intro i hi j hj
    simp only [colourIndex, Finset.image_empty, Finset.union_empty,
      Finset.empty_union] at hi hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    exact Sum.Lex.sep a b
  simpa only [colourIndex, Finset.image_empty, Finset.union_empty,
    Finset.empty_union] using exteriorBasis_mul_ordered R
      ((Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).reindex
        (Equiv.natSumNatEquivNat.symm.trans toLex))
      (colourIndex I ∅) (colourIndex ∅ J) hIJ

theorem sort_image_strictMono {D E : Type*} [LinearOrder D] [LinearOrder E]
    (f : D → E) (hf : StrictMono f) (I : Finset D) :
    (I.image f).sort = I.sort.map f := by
  apply (I.image f).sortedLT_sort.eq_of_mem_iff
    (hf.sortedLT_listMap.mpr I.sortedLT_sort)
  intro d
  simp

theorem colourBasis_left_word (I : Finset ℕ) :
    colourBasis R (colourIndex I ∅) = (I.sort.map (TwoColour.left R)).prod := by
  unfold colourBasis
  rw [Fock.exteriorBasis_eq_sorted_prod]
  simp only [colourIndex, Finset.image_empty, Finset.union_empty]
  rw [sort_image_strictMono (fun i : ℕ => toLex (Sum.inl i : ℕ ⊕ ℕ))
    (fun _ _ h => Sum.Lex.inl h) I]
  simp [List.map_map, Function.comp_def, Module.Basis.reindex_apply,
    Finsupp.coe_basisSingleOne, Equiv.natSumNatEquivNat_apply]
  rfl

theorem colourBasis_right_word (I : Finset ℕ) :
    colourBasis R (colourIndex ∅ I) = (I.sort.map (TwoColour.right R)).prod := by
  unfold colourBasis
  rw [Fock.exteriorBasis_eq_sorted_prod]
  simp only [colourIndex, Finset.image_empty, Finset.empty_union]
  rw [sort_image_strictMono (fun i : ℕ => toLex (Sum.inr i : ℕ ⊕ ℕ))
    (fun _ _ h => Sum.Lex.inr h) I]
  simp [List.map_map, Function.comp_def, Module.Basis.reindex_apply,
    Finsupp.coe_basisSingleOne, Equiv.natSumNatEquivNat_apply]
  rfl

noncomputable def leftParticle : OneParticle R →ₗ[R] OneParticle R :=
  Finsupp.linearCombination R fun i : ℕ => Finsupp.single (2 * i) 1

noncomputable def leftInclusion : Fock R →ₐ[R] Fock R :=
  ExteriorAlgebra.map (leftParticle R)

@[simp] theorem leftInclusion_generator (i : ℕ) :
    leftInclusion R (Fock.generator R i) = TwoColour.left R i := by
  simp [leftInclusion, leftParticle, Fock.generator, TwoColour.left]

theorem leftInclusion_basis (I : Finset ℕ) :
    leftInclusion R (Fock.basis R I) = colourBasis R (colourIndex I ∅) := by
  rw [Fock.basis_eq_sorted_prod, map_list_prod, colourBasis_left_word,
    List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  exact leftInclusion_generator R i

theorem colourIndex_eq_iff (I J K L : Finset ℕ) :
    colourIndex I J = colourIndex K L ↔ I = K ∧ J = L := by
  constructor
  · intro h
    constructor
    · apply Finset.ext
      intro i
      calc
        i ∈ I ↔ toLex (Sum.inl i : ℕ ⊕ ℕ) ∈ colourIndex I J := by simp [colourIndex]
        _ ↔ toLex (Sum.inl i : ℕ ⊕ ℕ) ∈ colourIndex K L := by rw [h]
        _ ↔ i ∈ K := by simp [colourIndex]
    · apply Finset.ext
      intro i
      calc
        i ∈ J ↔ toLex (Sum.inr i : ℕ ⊕ ℕ) ∈ colourIndex I J := by simp [colourIndex]
        _ ↔ toLex (Sum.inr i : ℕ ⊕ ℕ) ∈ colourIndex K L := by rw [h]
        _ ↔ i ∈ L := by simp [colourIndex]
  · rintro ⟨rfl, rfl⟩
    rfl

theorem leftInclusion_right_coefficient (x : Fock R) (I J K : Finset ℕ) :
    (colourBasis R).repr
        (leftInclusion R x * colourBasis R (colourIndex ∅ J)) (colourIndex I K) =
      if J = K then (Fock.basis R).repr x I else 0 := by
  classical
  let F : Fock R →ₗ[R] R :=
    ((Finsupp.lapply (colourIndex I K)).comp (colourBasis R).repr.toLinearMap).comp
      ((LinearMap.mulRight R (colourBasis R (colourIndex ∅ J))).comp
        (leftInclusion R).toLinearMap)
  let G : Fock R →ₗ[R] R :=
    if J = K then (Finsupp.lapply I).comp (Fock.basis R).repr.toLinearMap else 0
  have h : F = G := by
    apply (Fock.basis R).ext
    intro A
    by_cases hJK : J = K <;>
      simp [F, G, hJK, leftInclusion_basis, colourBasis_split, colourIndex_eq_iff,
        Finsupp.single_apply]
  by_cases hJK : J = K <;> simpa [F, G, hJK] using LinearMap.congr_fun h x

theorem right_word_move (j : ℕ) (I : List ℕ) :
    TwoColour.right R j * (I.map (TwoColour.left R)).prod =
      (-1 : R) ^ I.length •
        ((I.map (TwoColour.left R)).prod * TwoColour.right R j) := by
  induction I with
  | nil => simp
  | cons i I ih =>
    have hc : TwoColour.right R j * TwoColour.left R i =
        -(TwoColour.left R i * TwoColour.right R j) := by
      apply eq_neg_iff_add_eq_zero.mpr
      exact Fock.generator_anticommute R _ _
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [← mul_assoc, hc]
    simp only [neg_mul, mul_assoc, ih, mul_smul_comm, ← smul_neg,
      pow_succ, mul_neg, mul_one, neg_smul]

theorem paired_word_ordering (I : List ℕ) :
    (I.map fun i => TwoColour.left R i * TwoColour.right R i).prod =
      (-1 : R) ^ (I.length.choose 2) •
        ((I.map (TwoColour.left R)).prod * (I.map (TwoColour.right R)).prod) := by
  induction I with
  | nil => simp
  | cons i I ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [ih]
    calc
      _ = (-1 : R) ^ (I.length.choose 2) •
          (TwoColour.left R i *
            ((TwoColour.right R i * (I.map (TwoColour.left R)).prod) *
              (I.map (TwoColour.right R)).prod)) := by
        simp only [mul_smul_comm, mul_assoc]
      _ = (-1 : R) ^ (I.length.choose 2) •
          ((-1 : R) ^ I.length •
            ((TwoColour.left R i * (I.map (TwoColour.left R)).prod) *
              (TwoColour.right R i * (I.map (TwoColour.right R)).prod))) := by
        rw [right_word_move]
        simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      _ = _ := by
        rw [smul_smul, ← pow_add]
        congr 2
        simp [Nat.choose_succ_succ, Nat.add_comm]

theorem paired_word_basis (I : Finset ℕ) :
    (I.sort.map fun i => TwoColour.left R i * TwoColour.right R i).prod =
      (dualSign I : R) • colourBasis R (colourIndex I I) := by
  rw [paired_word_ordering, ← colourBasis_left_word, ← colourBasis_right_word,
    colourBasis_split]
  congr 1
  simp [dualSign, Nat.choose_two_right]

noncomputable def pairedWord (I : Finset ℕ) : Fock R :=
  (I.sort.map fun i => TwoColour.left R i * TwoColour.right R i).prod

theorem pairedWord_insert_max {I : Finset ℕ} {j : ℕ}
    (hI : ∀ i ∈ I, i < j) :
    pairedWord R (insert j I) =
      pairedWord R I * (TwoColour.left R j * TwoColour.right R j) := by
  have hsort : (insert j I).sort = I.sort ++ [j] := by
    apply (insert j I).sortedLT_sort.eq_of_mem_iff
    · exact List.sortedLT_append.mpr ⟨I.sortedLT_sort, by simp [List.sortedLT_nil],
        by simpa using hI⟩
    · intro i
      simp [or_comm]
  simp only [pairedWord, hsort, List.map_append, List.map_singleton,
    List.prod_append, List.prod_singleton]

theorem pair_commutes_pairedWord (j : ℕ) (I : Finset ℕ) :
    (TwoColour.left R j * TwoColour.right R j) * pairedWord R I =
      pairedWord R I * (TwoColour.left R j * TwoColour.right R j) := by
  have h : Commute (TwoColour.factor R j) (pairedWord R I) := by
    apply Commute.list_prod_right
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact (show Commute (TwoColour.factor R j) (TwoColour.left R i) from
      TwoColour.factor_commutes_generator R j (2 * i)).mul_right
        (show Commute (TwoColour.factor R j) (TwoColour.right R i) from
          TwoColour.factor_commutes_generator R j (2 * i + 1))
  have he : pairedWord R I +
      (TwoColour.left R j * TwoColour.right R j) * pairedWord R I =
      pairedWord R I + pairedWord R I * (TwoColour.left R j * TwoColour.right R j) := by
    simpa only [TwoColour.factor, add_mul, one_mul, mul_add, mul_one] using h.eq
  exact add_left_cancel he

theorem kernel_pairedWord (L : ℕ) :
    TwoColour.kernel R L = ∑ I ∈ (Finset.range L).powerset, pairedWord R I := by
  induction L with
  | zero => simp [pairedWord]
  | succ L ih =>
    rw [TwoColour.kernel_succ, ih, Finset.mul_sum, Finset.range_add_one,
      Finset.sum_powerset_insert (by simp), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro I hI
    have hIL : ∀ i ∈ I, i < L := fun i hi =>
      Finset.mem_range.mp (Finset.mem_powerset.mp hI hi)
    rw [pairedWord_insert_max R hIL]
    simp only [TwoColour.factor, add_mul, one_mul, pair_commutes_pairedWord]

theorem kernel_coevaluation (L : ℕ) :
    TwoColour.kernel R L = ∑ I ∈ (Finset.range L).powerset,
      (dualSign I : R) • colourBasis R (colourIndex I I) := by
  rw [kernel_pairedWord]
  apply Finset.sum_congr rfl
  intro I hI
  exact paired_word_basis R I

theorem kernel_diagonal_coefficient (L : ℕ) (I J : Finset ℕ) :
    (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J) =
      if I = J ∧ I ⊆ Finset.range L then (dualSign I : R) else 0 := by
  rw [kernel_coevaluation]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, Module.Basis.repr_self_apply, colourIndex_eq_iff]
  by_cases hIJ : I = J
  · subst J
    simp [Finset.mem_powerset]
  · have hz (K : Finset ℕ) : ¬(K = I ∧ K = J) := by
      rintro ⟨rfl, rfl⟩
      exact hIJ rfl
    simp [hIJ, hz]

theorem matrix_vacuum (L : ℕ) :
    matrix R L (Pi.single (⟨∅, by simp⟩ : Index L) (1 : R)) = 1 := by
  classical
  have hkernel : kernel R L (Pi.single (⟨∅, by simp⟩ : Index L) (1 : R)) =
      TwoColour.kernel R L := by
    simp [kernel]
  ext I J
  simp only [matrix, hkernel, kernel_diagonal_coefficient]
  by_cases hIJ : I = J
  · subst J
    have hsub := Finset.mem_powerset.mp I.property
    have hs : (dualSign I.val : R) * (dualSign I.val : R) = 1 := by
      have h := congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self I.val)
      simpa only [Int.cast_mul, Int.cast_one] using h
    simp [hsub, hs]
  · have hval : I.val ≠ J.val := fun h => hIJ (Subtype.ext h)
    simp [hIJ, hval]

end Lemmata.FockCircuits.FiniteIdentity
end

-- ORIGINAL MODULE Lemmata.FockCircuits.KernelOrientation
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

noncomputable def positiveLeft (L : ℕ) : OneParticle R →ₗ[R] OneParticle R :=
  Finsupp.linearCombination R fun m : ℕ =>
    TwoColour.leftVector R L (fun k => (positiveCoefficient m k : R))

noncomputable def positiveRight (L : ℕ) : OneParticle R →ₗ[R] OneParticle R :=
  Finsupp.linearCombination R fun m : ℕ =>
    TwoColour.rightVector R L (fun k => (positiveCoefficient m k : R))

noncomputable def negativeRight (L : ℕ) : OneParticle R →ₗ[R] OneParticle R :=
  Finsupp.linearCombination R fun m : ℕ =>
    TwoColour.rightVector R L (fun k => (negativeCoefficient m k : R))

theorem rightVector_sum {D : Type*} (S : Finset D) (c : D → R)
    (L : ℕ) (v : D → Fin L → R) :
    (∑ j ∈ S, c j • TwoColour.rightVector R L (v j)) =
      TwoColour.rightVector R L (fun k => ∑ j ∈ S, c j * v j k) := by
  simp only [TwoColour.rightVector, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_smul]

theorem positiveRight_comp_pascal (L : ℕ) :
    (positiveRight R L).comp (Fock.pascal R).toLinearMap = negativeRight R L := by
  apply (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ext
  intro m
  simp only [Finsupp.coe_basisSingleOne, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Fock.pascal_single_sum, map_sum, map_smul]
  simp only [positiveRight, negativeRight, Finsupp.linearCombination_single,
    one_smul]
  rw [rightVector_sum]
  congr 1
  funext k
  have h := congrArg (fun z : ℤ => (z : R)) (pascal_convolution m k)
  simpa only [Int.cast_sum, Int.cast_mul] using h

theorem substitution_eq (L : ℕ) :
    substitution R L = positiveLeft R L +
      (positiveRight R L).comp (Fock.pascal R).toLinearMap := by
  rw [positiveRight_comp_pascal]
  apply (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ext
  intro m
  simp [substitution, positiveLeft, negativeRight]

theorem kernel_oriented (L : ℕ) (v : State R L) :
    kernel R L v =
      ExteriorAlgebra.map
        ((positiveLeft R L).comp (Fock.pascal R).symm.toLinearMap + positiveRight R L)
        (Fock.pascalExterior R (realize R L v)) * TwoColour.kernel R L := by
  rw [kernel, substitution_eq, Fock.exterior_orientation]

end Lemmata.FockCircuits.FiniteIdentity
end

-- ORIGINAL MODULE Lemmata.FockCircuits.PartialCancellation
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

theorem upperBound_mono {p : LaurentPolynomial R} {a b : ℤ}
    (hp : UpperBound R p a) (hab : a ≤ b) : UpperBound R p b :=
  fun i hi => (hp i hi).trans hab

theorem lowerBound_mono {p : LaurentPolynomial R} {a b : ℤ}
    (hp : LowerBound R p a) (hab : b ≤ a) : LowerBound R p b :=
  fun i hi => hab.trans (hp i hi)

theorem upperBound_add {p q : LaurentPolynomial R} {a : ℤ}
    (hp : UpperBound R p a) (hq : UpperBound R q a) : UpperBound R (p + q) a := by
  intro i hi
  have h : i ∈ p.coeff.support ∪ q.coeff.support :=
    Finsupp.support_add (by simpa only [AddMonoidAlgebra.coeff_add] using hi)
  rcases Finset.mem_union.mp h with hi | hi
  · exact hp i hi
  · exact hq i hi

theorem lowerBound_add {p q : LaurentPolynomial R} {a : ℤ}
    (hp : LowerBound R p a) (hq : LowerBound R q a) : LowerBound R (p + q) a := by
  intro i hi
  have h : i ∈ p.coeff.support ∪ q.coeff.support :=
    Finsupp.support_add (by simpa only [AddMonoidAlgebra.coeff_add] using hi)
  rcases Finset.mem_union.mp h with hi | hi
  · exact hp i hi
  · exact hq i hi

theorem multiplier_upperBound (d : ℕ) :
    UpperBound R (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d) (2 * (d : ℤ)) := by
  have hT : UpperBound R (LaurentPolynomial.T 2) 2 := by
    simpa using upperBound_monomial R 1 2 2 le_rfl
  have hC : UpperBound R (-1) 2 := by
    simpa using upperBound_monomial R (-1) 0 2 (by omega)
  have hs : UpperBound R ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) 2 := by
    simpa only [sub_eq_add_neg] using upperBound_add R hT hC
  induction d with
  | zero => simpa using upperBound_monomial R 1 0 0 le_rfl
  | succ d ih =>
    simpa only [pow_succ, Nat.cast_succ, Nat.cast_add, Nat.cast_one, mul_add, mul_one] using
      upperBound_mul R ih hs

theorem multiplier_lowerBound (d : ℕ) :
    LowerBound R (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d) 0 := by
  have hT : LowerBound R (LaurentPolynomial.T 2) 0 := by
    simpa using lowerBound_monomial R 1 2 0 (by omega)
  have hC : LowerBound R (-1) 0 := by
    simpa using lowerBound_monomial R (-1) 0 0 le_rfl
  have hs : LowerBound R ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) 0 := by
    simpa only [sub_eq_add_neg] using lowerBound_add R hT hC
  induction d with
  | zero => simpa using lowerBound_monomial R 1 0 0 le_rfl
  | succ d ih =>
    rw [pow_succ]
    simpa only [zero_add] using lowerBound_mul R ih hs

theorem list_prod_power_factors {α : Type*} (P : List α) (s : LaurentPolynomial R)
    (p : α → ℕ) (f : α → LaurentPolynomial R) :
    (P.map fun x => s ^ p x * f x).prod =
      s ^ (P.map p).sum * (P.map f).prod := by
  induction P with
  | nil => simp
  | cons x P ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]
    ring

theorem weighted_product_factor {α : Type*} (P : List α) (s : LaurentPolynomial R)
    (p : α → ℕ) (f : α → LaurentPolynomial R) (d : ℕ) (hp : (P.map p).sum ≤ d) :
    s ^ d * (P.map f).prod =
      s ^ (d - (P.map p).sum) * (P.map fun x => s ^ p x * f x).prod := by
  rw [list_prod_power_factors R P s p f, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hp]

def poleSum (P : List (ℕ × ℕ)) : ℕ := (P.map fun p => p.1 + p.2 + 1).sum

@[simp] theorem poleSum_cons (p : ℕ × ℕ) (P : List (ℕ × ℕ)) :
    poleSum (p :: P) = p.1 + p.2 + 1 + poleSum P := rfl

theorem upperBound_list_prod {α : Type*} (P : List α) (f : α → LaurentPolynomial R)
    (hf : ∀ p ∈ P, UpperBound R (f p) 0) : UpperBound R (P.map f).prod 0 := by
  induction P with
  | nil => simpa using upperBound_monomial R 1 0 0 le_rfl
  | cons p P ih =>
    have hP : ∀ q ∈ P, UpperBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    simpa using upperBound_mul R (hf p (by simp)) (ih hP)

theorem lowerBound_list_prod {α : Type*} (P : List α) (f : α → LaurentPolynomial R)
    (hf : ∀ p ∈ P, LowerBound R (f p) 0) : LowerBound R (P.map f).prod 0 := by
  induction P with
  | nil => simpa using lowerBound_monomial R 1 0 0 le_rfl
  | cons p P ih =>
    have hP : ∀ q ∈ P, LowerBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    simpa using lowerBound_mul R (hf p (by simp)) (ih hP)

theorem product_difference_upperBound {α : Type*} (P : List α)
    (f g : α → LaurentPolynomial R) (a : ℤ)
    (hf : ∀ p ∈ P, UpperBound R (f p) 0)
    (hg : ∀ p ∈ P, UpperBound R (g p) 0)
    (he : ∀ p ∈ P, UpperBound R (f p - g p) a) :
    UpperBound R ((P.map f).prod - (P.map g).prod) a := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have hfP : ∀ q ∈ P, UpperBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    have hgP : ∀ q ∈ P, UpperBound R (g q) 0 :=
      fun q hq => hg q (List.mem_cons_of_mem _ hq)
    have heP : ∀ q ∈ P, UpperBound R (f q - g q) a :=
      fun q hq => he q (List.mem_cons_of_mem _ hq)
    have h₁ := upperBound_mul R (he p (by simp)) (upperBound_list_prod R P f hfP)
    have h₂ := upperBound_mul R (hg p (by simp)) (ih hfP hgP heP)
    simp only [List.map_cons, List.prod_cons]
    have hsplit : f p * (P.map f).prod - g p * (P.map g).prod =
        (f p - g p) * (P.map f).prod + g p * ((P.map f).prod - (P.map g).prod) := by ring
    rw [hsplit]
    exact upperBound_add R (by simpa using h₁) (by simpa using h₂)

theorem product_difference_lowerBound {α : Type*} (P : List α)
    (f g : α → LaurentPolynomial R) (a : ℤ)
    (hf : ∀ p ∈ P, LowerBound R (f p) 0)
    (hg : ∀ p ∈ P, LowerBound R (g p) 0)
    (he : ∀ p ∈ P, LowerBound R (f p - g p) a) :
    LowerBound R ((P.map f).prod - (P.map g).prod) a := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have hfP : ∀ q ∈ P, LowerBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    have hgP : ∀ q ∈ P, LowerBound R (g q) 0 :=
      fun q hq => hg q (List.mem_cons_of_mem _ hq)
    have heP : ∀ q ∈ P, LowerBound R (f q - g q) a :=
      fun q hq => he q (List.mem_cons_of_mem _ hq)
    have h₁ := lowerBound_mul R (he p (by simp)) (lowerBound_list_prod R P f hfP)
    have h₂ := lowerBound_mul R (hg p (by simp)) (ih hfP hgP heP)
    simp only [List.map_cons, List.prod_cons]
    have hsplit : f p * (P.map f).prod - g p * (P.map g).prod =
        (f p - g p) * (P.map f).prod + g p * ((P.map f).prod - (P.map g).prod) := by ring
    rw [hsplit]
    exact lowerBound_add R (by simpa using h₁) (by simpa using h₂)

noncomputable def pairConstant (p : ℕ × ℕ) : LaurentPolynomial R :=
  LaurentPolynomial.C (Fock.contractionCoefficient p.1 p.2 : R)

noncomputable def clearedForward (L : ℕ) (p : ℕ × ℕ) : LaurentPolynomial R :=
  ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (p.1 + p.2 + 1) * forwardTail R 0 L p.1 p.2

noncomputable def clearedReverse (L : ℕ) (p : ℕ × ℕ) : LaurentPolynomial R :=
  ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (p.1 + p.2 + 1) * reverseTail R 0 L p.1 p.2

theorem pairConstant_upperBound (p : ℕ × ℕ) : UpperBound R (pairConstant R p) 0 := by
  simpa [pairConstant] using upperBound_monomial R (Fock.contractionCoefficient p.1 p.2 : R) 0 0 le_rfl

theorem neg_pairConstant_lowerBound (p : ℕ × ℕ) : LowerBound R (-pairConstant R p) 0 := by
  simpa [pairConstant] using lowerBound_monomial R (-(Fock.contractionCoefficient p.1 p.2 : R)) 0 0 le_rfl

theorem forward_products_difference (L N : ℕ) (P : List (ℕ × ℕ)) (hN : N < L)
    (hP : ∀ p ∈ P, p.2 ≤ N) :
    UpperBound R ((P.map (clearedForward R L)).prod - (P.map (pairConstant R)).prod)
      (-2 * ((L - N : ℕ) : ℤ)) := by
  have he : ∀ p ∈ P, UpperBound R (clearedForward R L p - pairConstant R p)
      (-2 * ((L - N : ℕ) : ℤ)) := by
    intro p hp
    have hn := hP p hp
    exact upperBound_mono R (forwardContraction_cleared R L p.1 p.2 (by omega)) (by omega)
  apply product_difference_upperBound R P (clearedForward R L) (pairConstant R) _
  · intro p hp
    have he0 := upperBound_mono R (he p hp) (show -2 * ((L - N : ℕ) : ℤ) ≤ 0 by omega)
    simpa using upperBound_add R he0 (pairConstant_upperBound R p)
  · intro p hp
    exact pairConstant_upperBound R p
  · exact he

theorem reverse_products_difference (L N : ℕ) (P : List (ℕ × ℕ)) (hN : N < L)
    (hP : ∀ p ∈ P, p.1 ≤ N) :
    LowerBound R ((P.map (clearedReverse R L)).prod - (P.map fun p => -pairConstant R p).prod)
      (2 * ((L - N : ℕ) : ℤ)) := by
  have he : ∀ p ∈ P, LowerBound R (clearedReverse R L p - (-pairConstant R p))
      (2 * ((L - N : ℕ) : ℤ)) := by
    intro p hp
    have hm := hP p hp
    have h := reverseContraction_cleared R L p.1 p.2 (by omega)
    exact lowerBound_mono R (by simpa only [clearedReverse, pairConstant, sub_neg_eq_add] using h)
      (by omega)
  apply product_difference_lowerBound R P (clearedReverse R L) (fun p => -pairConstant R p) _
  · intro p hp
    have he0 := lowerBound_mono R (he p hp) (show 0 ≤ 2 * ((L - N : ℕ) : ℤ) by omega)
    simpa using lowerBound_add R he0 (neg_pairConstant_lowerBound R p)
  · intro p hp
    exact neg_pairConstant_lowerBound R p
  · exact he

theorem forward_products_constantTerm (L N : ℕ) (P : List (ℕ × ℕ)) (hN : N < L)
    (hP : ∀ p ∈ P, p.2 ≤ N) (u v : LaurentPolynomial R) (a b : ℤ)
    (hu : UpperBound R u a) (hv : UpperBound R v b)
    (hmargin : a - 2 * ((L - N : ℕ) : ℤ) + b < 0) :
    (u * (P.map (clearedForward R L)).prod * v).coeff 0 =
      (u * (P.map (pairConstant R)).prod * v).coeff 0 := by
  have he := forward_products_difference R L N P hN hP
  have hz := constantTerm_eq_zero_of_upperBound R
    (upperBound_mul R (upperBound_mul R hu he) hv) hmargin
  have hsplit : u * (P.map (clearedForward R L)).prod * v -
        u * (P.map (pairConstant R)).prod * v =
      u * ((P.map (clearedForward R L)).prod - (P.map (pairConstant R)).prod) * v := by ring
  have h : (u * (P.map (clearedForward R L)).prod * v -
      u * (P.map (pairConstant R)).prod * v).coeff 0 = 0 := by rw [hsplit]; exact hz
  simpa only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] using h

theorem reverse_products_constantTerm (L N : ℕ) (P : List (ℕ × ℕ)) (hN : N < L)
    (hP : ∀ p ∈ P, p.1 ≤ N) (u v : LaurentPolynomial R) (a b : ℤ)
    (hu : LowerBound R u a) (hv : LowerBound R v b)
    (hmargin : 0 < a + 2 * ((L - N : ℕ) : ℤ) + b) :
    (u * (P.map (clearedReverse R L)).prod * v).coeff 0 =
      (u * (P.map fun p => -pairConstant R p).prod * v).coeff 0 := by
  have he := reverse_products_difference R L N P hN hP
  have hz := constantTerm_eq_zero_of_lowerBound R
    (lowerBound_mul R (lowerBound_mul R hu he) hv) hmargin
  have hsplit : u * (P.map (clearedReverse R L)).prod * v -
        u * (P.map fun p => -pairConstant R p).prod * v =
      u * ((P.map (clearedReverse R L)).prod - (P.map fun p => -pairConstant R p).prod) * v := by ring
  have h : (u * (P.map (clearedReverse R L)).prod * v -
      u * (P.map fun p => -pairConstant R p).prod * v).coeff 0 = 0 := by rw [hsplit]; exact hz
  simpa only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] using h

theorem neg_pairConstants_constantTerm (P : List (ℕ × ℕ)) (u v : LaurentPolynomial R) :
    (u * (P.map fun p => -pairConstant R p).prod * v).coeff 0 =
      (-1 : R) ^ P.length * (u * (P.map (pairConstant R)).prod * v).coeff 0 := by
  have hp : (P.map fun p => -pairConstant R p).prod =
      (-1 : LaurentPolynomial R) ^ P.length * (P.map (pairConstant R)).prod := by
    simpa only [List.map_map, Function.comp_def, List.length_map] using
      List.prod_map_neg (P.map (pairConstant R))
  rw [hp]
  have hc : (-1 : LaurentPolynomial R) ^ P.length =
      LaurentPolynomial.C ((-1 : R) ^ P.length) := by simp
  have hmove : u * ((-1 : LaurentPolynomial R) ^ P.length * (P.map (pairConstant R)).prod) * v =
      LaurentPolynomial.C ((-1 : R) ^ P.length) * (u * (P.map (pairConstant R)).prod * v) := by
    rw [hc]
    ring
  rw [hmove]
  simp only [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero, zero_add]

theorem partial_pairing_cancellation (L A B : ℕ) (P : List (ℕ × ℕ))
    (hA : A < L) (hB : B < L) (hPA : ∀ p ∈ P, p.1 ≤ A) (hPB : ∀ p ∈ P, p.2 ≤ B)
    (u v : LaurentPolynomial R) (a b c d : ℤ)
    (huUpper : UpperBound R u a) (hvUpper : UpperBound R v b)
    (huLower : LowerBound R u c) (hvLower : LowerBound R v d)
    (hforward : a - 2 * ((L - B : ℕ) : ℤ) + b < 0)
    (hreverse : 0 < c + 2 * ((L - A : ℕ) : ℤ) + d) :
    (u * (P.map (clearedForward R L)).prod * v).coeff 0 -
      (-1 : R) ^ P.length * (u * (P.map (clearedReverse R L)).prod * v).coeff 0 = 0 := by
  rw [forward_products_constantTerm R L B P hB hPB u v a b huUpper hvUpper hforward,
    reverse_products_constantTerm R L A P hA hPA u v c d huLower hvLower hreverse,
    neg_pairConstants_constantTerm]
  have hs : (-1 : R) ^ P.length * (-1 : R) ^ P.length = 1 := by
    rw [← mul_pow]
    simp
  rw [← mul_assoc, hs, one_mul, sub_self]

theorem partial_contraction_cancellation (L A B : ℕ) (P : List (ℕ × ℕ)) (d : ℕ)
    (hpole : poleSum P ≤ d) (hA : A < L) (hB : B < L)
    (hPA : ∀ p ∈ P, p.1 ≤ A) (hPB : ∀ p ∈ P, p.2 ≤ B)
    (v : LaurentPolynomial R) (a b : ℤ) (hvUpper : UpperBound R v a) (hvLower : LowerBound R v b)
    (hforward : 2 * ((d - poleSum P : ℕ) : ℤ) - 2 * ((L - B : ℕ) : ℤ) + a < 0)
    (hreverse : 0 < 2 * ((L - A : ℕ) : ℤ) + b) :
    (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => forwardTail R 0 L p.1 p.2).prod * v).coeff 0 -
      (-1 : R) ^ P.length *
        (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
          (P.map fun p => reverseTail R 0 L p.1 p.2).prod * v).coeff 0 = 0 := by
  rw [weighted_product_factor R P ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1)
      (fun p => p.1 + p.2 + 1) (fun p => forwardTail R 0 L p.1 p.2) d hpole,
    weighted_product_factor R P ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1)
      (fun p => p.1 + p.2 + 1) (fun p => reverseTail R 0 L p.1 p.2) d hpole]
  exact partial_pairing_cancellation R L A B P hA hB hPA hPB
    (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P)) v
    (2 * ((d - poleSum P : ℕ) : ℤ)) a 0 b
    (multiplier_upperBound R _) hvUpper (multiplier_lowerBound R _) hvLower
    hforward (by simpa using hreverse)

theorem constantTerm_mul_of_nonnegative {p q : LaurentPolynomial R}
    (hp : LowerBound R p 0) (hq : LowerBound R q 0) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  unfold Finsupp.sum
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hi0
    have hpi := hp i hi
    have hz : q.coeff (-i + 0) = 0 := by
      by_contra h
      have := hq (-i + 0) (Finsupp.mem_support_iff.mpr h)
      omega
    change p.coeff i * q.coeff (-i + 0) = 0
    rw [hz, mul_zero]
  · intro h
    have hp0 := Finsupp.notMem_support_iff.mp h
    simp [hp0]

theorem constantTerm_list_prod_of_nonnegative {α : Type*} (P : List α)
    (f : α → LaurentPolynomial R) (hf : ∀ p ∈ P, LowerBound R (f p) 0) :
    (P.map f).prod.coeff 0 = (P.map fun p => (f p).coeff 0).prod := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have hP : ∀ q ∈ P, LowerBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.prod_cons]
    rw [constantTerm_mul_of_nonnegative R (hf p (by simp)) (lowerBound_list_prod R P f hP), ih hP]

theorem multiplier_constantTerm (d : ℕ) :
    (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1 : LaurentPolynomial R) ^ d).coeff 0 = (-1 : R) ^ d := by
  have hs : LowerBound R ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) 0 := by
    simpa using multiplier_lowerBound R 1
  have hc : ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1 : LaurentPolynomial R).coeff 0 = -1 := by simp
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, constantTerm_mul_of_nonnegative R (multiplier_lowerBound R d) hs, ih, hc, pow_succ]

theorem reverseMonomial_constantTerm (m n k : ℕ) :
    (reverseMonomial R m n k).coeff 0 =
      if k = m then ((negativeCoefficient n k * positiveCoefficient m k : ℤ) : R) else 0 := by
  have he : 2 * ((k : ℤ) - m) = 0 ↔ k = m := by omega
  simp only [reverseMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, he]

theorem reverseContraction_constantTerm (L m n : ℕ) (hmL : m < L) :
    (reverseTail R 0 L m n).coeff 0 = (Fock.contractionCoefficient n m : R) := by
  classical
  simp only [reverseTail, Nat.Ico_zero_eq_range, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, reverseMonomial_constantTerm]
  rw [Finset.sum_eq_single m]
  · simp [positiveCoefficient, negativeCoefficient, Fock.contractionCoefficient, Nat.add_comm]
  · intro k hk hkm
    simp [hkm]
  · intro h
    exact (h (Finset.mem_range.mpr hmL)).elim

theorem forward_product_upperBound (L : ℕ) (P : List (ℕ × ℕ)) :
    UpperBound R (P.map fun p => forwardTail R 0 L p.1 p.2).prod
      (-2 * (poleSum P : ℤ)) := by
  induction P with
  | nil => simpa [poleSum] using upperBound_monomial R 1 0 0 le_rfl
  | cons p P ih =>
    simp only [List.map_cons, List.prod_cons]
    have he : -2 * ((p.1 : ℤ) + p.2 + 1) + -2 * (poleSum P : ℤ) =
        -2 * (poleSum (p :: P) : ℤ) := by rw [poleSum_cons]; push_cast; ring
    rw [← he]
    exact upperBound_mul R (forwardContraction_upperBound R L p.1 p.2) ih

theorem full_forward_constantTerm (L : ℕ) (P : List (ℕ × ℕ)) (d : ℕ)
    (hpole : poleSum P = d + 1) :
    (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
      (P.map fun p => forwardTail R 0 L p.1 p.2).prod).coeff 0 = 0 := by
  apply constantTerm_eq_zero_of_upperBound R
    (upperBound_mul R (multiplier_upperBound R d) (forward_product_upperBound R L P))
  omega

theorem full_reverse_constantTerm (L : ℕ) (P : List (ℕ × ℕ)) (d : ℕ)
    (hP : ∀ p ∈ P, p.1 < L) :
    (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
      (P.map fun p => reverseTail R 0 L p.1 p.2).prod).coeff 0 =
      (-1 : R) ^ d * (P.map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod := by
  have hnonneg : ∀ p ∈ P, LowerBound R (reverseTail R 0 L p.1 p.2) 0 :=
    fun p hp => reverseContraction_lowerBound R L p.1 p.2
  rw [constantTerm_mul_of_nonnegative R (multiplier_lowerBound R d)
    (lowerBound_list_prod R P _ hnonneg), multiplier_constantTerm,
    constantTerm_list_prod_of_nonnegative R P _ hnonneg]
  congr 1
  congr 1
  apply List.map_congr_left
  intro p hp
  exact reverseContraction_constantTerm R L p.1 p.2 (hP p hp)

theorem contraction_product_reversal (P : List (ℕ × ℕ)) :
    (P.map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod *
        (-1 : R) ^ poleSum P =
      (-1 : R) ^ P.length * (P.map fun p => (Fock.contractionCoefficient p.1 p.2 : R)).prod := by
  induction P with
  | nil => simp [poleSum]
  | cons p P ih =>
    have hp : (Fock.contractionCoefficient p.2 p.1 : R) * (-1 : R) ^ (p.1 + p.2 + 1) =
        -(Fock.contractionCoefficient p.1 p.2 : R) := by
      simpa only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
        congrArg (Int.castRingHom R) (contraction_reversal_sign p.1 p.2)
    simp only [List.map_cons, List.prod_cons, poleSum_cons, List.length_cons]
    rw [pow_add]
    calc
      _ = ((Fock.contractionCoefficient p.2 p.1 : R) * (-1 : R) ^ (p.1 + p.2 + 1)) *
          ((P.map fun q => (Fock.contractionCoefficient q.2 q.1 : R)).prod * (-1 : R) ^ poleSum P) := by ring
      _ = _ := by rw [hp, ih, pow_succ]; ring

theorem full_pairing_constantTerm (L : ℕ) (P : List (ℕ × ℕ)) (d : ℕ)
    (hpole : poleSum P = d + 1) (hP : ∀ p ∈ P, p.1 < L) :
    (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => forwardTail R 0 L p.1 p.2).prod).coeff 0 -
      (-1 : R) ^ P.length *
        (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
          (P.map fun p => reverseTail R 0 L p.1 p.2).prod).coeff 0 =
      (P.map fun p => (Fock.contractionCoefficient p.1 p.2 : R)).prod := by
  rw [full_forward_constantTerm R L P d hpole, full_reverse_constantTerm R L P d hP]
  have hp := contraction_product_reversal R P
  rw [hpole] at hp
  have hs : (-1 : R) ^ P.length * (-1 : R) ^ P.length = 1 := by
    rw [← mul_pow]
    simp
  calc
    _ = (-1 : R) ^ P.length *
        ((P.map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod * (-1 : R) ^ (d + 1)) := by
      rw [pow_succ]
      ring
    _ = _ := by rw [hp, ← mul_assoc, hs, one_mul]

def pairedLeftWeight (P : List (ℕ × ℕ)) : ℕ := (P.map fun p => 2 * p.1 + 1).sum

def pairedRightWeight (P : List (ℕ × ℕ)) : ℕ := (P.map fun p => 2 * p.2 + 1).sum

theorem two_poleSum (P : List (ℕ × ℕ)) :
    2 * poleSum P = pairedLeftWeight P + pairedRightWeight P := by
  induction P with
  | nil => simp [poleSum, pairedLeftWeight, pairedRightWeight]
  | cons p P ih =>
    simp only [poleSum_cons, pairedLeftWeight, pairedRightWeight,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem pairedLeftWeight_positive {P : List (ℕ × ℕ)} (hP : P ≠ []) :
    0 < pairedLeftWeight P := by
  cases P with
  | nil => exact (hP rfl).elim
  | cons p P => simp only [pairedLeftWeight, List.map_cons, List.sum_cons]; omega

theorem pairedRightWeight_positive {P : List (ℕ × ℕ)} (hP : P ≠ []) :
    0 < pairedRightWeight P := by
  cases P with
  | nil => exact (hP rfl).elim
  | cons p P => simp only [pairedRightWeight, List.map_cons, List.sum_cons]; omega

theorem pairedLeftWeight_mem {P : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ P) :
    2 * p.1 + 1 ≤ pairedLeftWeight P := by
  change 2 * p.1 + 1 ≤ (P.map fun q => 2 * q.1 + 1).sum
  apply List.single_le_sum (fun x _ => Nat.zero_le x)
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

theorem pairedRightWeight_mem {P : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ P) :
    2 * p.2 + 1 ≤ pairedRightWeight P := by
  change 2 * p.2 + 1 ≤ (P.map fun q => 2 * q.2 + 1).sum
  apply List.single_le_sum (fun x _ => Nat.zero_le x)
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

theorem cutoff_partial_contraction_cancellation (L e W w d : ℕ) (P : List (ℕ × ℕ))
    (hpole : poleSum P ≤ d) (hdegree : 2 * d + 2 = W + w)
    (hleft : pairedLeftWeight P ≤ w) (hright : pairedRightWeight P ≤ W)
    (hw : w ≤ W) (hcut : e + W ≤ 2 * L)
    (v : LaurentPolynomial R)
    (hvUpper : UpperBound R v ((e : ℤ) - (w - pairedLeftWeight P : ℕ)))
    (hvLower : LowerBound R v (-(e : ℤ) - (w - pairedLeftWeight P : ℕ))) :
    (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => forwardTail R 0 L p.1 p.2).prod * v).coeff 0 -
      (-1 : R) ^ P.length *
        (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
          (P.map fun p => reverseTail R 0 L p.1 p.2).prod * v).coeff 0 = 0 := by
  classical
  by_cases hP : P = []
  · subst P
    simp
  have hleftPos := pairedLeftWeight_positive hP
  have hrightPos := pairedRightWeight_positive hP
  have hpoles := two_poleSum P
  let A := (pairedLeftWeight P - 1) / 2
  let B := (pairedRightWeight P - 1) / 2
  have hA : A < L := by dsimp [A]; omega
  have hB : B < L := by dsimp [B]; omega
  have hPA : ∀ p ∈ P, p.1 ≤ A := by
    intro p hp
    have h := pairedLeftWeight_mem hp
    dsimp [A]
    omega
  have hPB : ∀ p ∈ P, p.2 ≤ B := by
    intro p hp
    have h := pairedRightWeight_mem hp
    dsimp [B]
    omega
  apply partial_contraction_cancellation R L A B P d hpole hA hB hPA hPB v
    ((e : ℤ) - (w - pairedLeftWeight P : ℕ))
    (-(e : ℤ) - (w - pairedLeftWeight P : ℕ)) hvUpper hvLower
  · dsimp [A, B] at *
    omega
  · dsimp [A, B] at *
    omega

theorem cutoff_partial_replacements (L e W w d : ℕ) (P : List (ℕ × ℕ))
    (hpole : poleSum P ≤ d) (hdegree : 2 * d + 2 = W + w)
    (hleft : pairedLeftWeight P ≤ w) (hright : pairedRightWeight P ≤ W)
    (hw : w ≤ W) (hcut : e + W ≤ 2 * L)
    (v : LaurentPolynomial R)
    (hvUpper : UpperBound R v ((e : ℤ) - (w - pairedLeftWeight P : ℕ)))
    (hvLower : LowerBound R v (-(e : ℤ) - (w - pairedLeftWeight P : ℕ))) :
    ((((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => forwardTail R 0 L p.1 p.2).prod * v).coeff 0 =
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P) *
        (P.map (pairConstant R)).prod * v).coeff 0) ∧
    ((((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => reverseTail R 0 L p.1 p.2).prod * v).coeff 0 =
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P) *
        (P.map fun p => -pairConstant R p).prod * v).coeff 0) := by
  classical
  by_cases hP : P = []
  · subst P
    simp [poleSum]
  have hleftPos := pairedLeftWeight_positive hP
  have hrightPos := pairedRightWeight_positive hP
  have hpoles := two_poleSum P
  let A := (pairedLeftWeight P - 1) / 2
  let B := (pairedRightWeight P - 1) / 2
  have hA : A < L := by dsimp [A]; omega
  have hB : B < L := by dsimp [B]; omega
  have hPA : ∀ p ∈ P, p.1 ≤ A := by
    intro p hp
    have h := pairedLeftWeight_mem hp
    dsimp [A]
    omega
  have hPB : ∀ p ∈ P, p.2 ≤ B := by
    intro p hp
    have h := pairedRightWeight_mem hp
    dsimp [B]
    omega
  constructor
  · rw [weighted_product_factor R P ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1)
      (fun p => p.1 + p.2 + 1) (fun p => forwardTail R 0 L p.1 p.2) d hpole]
    apply forward_products_constantTerm R L B P hB hPB
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P)) v
      (2 * ((d - poleSum P : ℕ) : ℤ)) ((e : ℤ) - (w - pairedLeftWeight P : ℕ))
      (multiplier_upperBound R _) hvUpper
    dsimp [A, B] at *
    omega
  · rw [weighted_product_factor R P ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1)
      (fun p => p.1 + p.2 + 1) (fun p => reverseTail R 0 L p.1 p.2) d hpole]
    apply reverse_products_constantTerm R L A P hA hPA
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P)) v
      0 (-(e : ℤ) - (w - pairedLeftWeight P : ℕ)) (multiplier_lowerBound R _) hvLower
    dsimp [A, B] at *
    omega

end Lemmata.FockCircuits.FiniteIdentity
end

-- ORIGINAL MODULE Lemmata.FockCircuits.ExteriorMatching
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Matching

variable (R : Type*) [CommRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {α : Type*}

def word (x : α → M) (A : List α) : ExteriorAlgebra R M :=
  (A.map fun a => ExteriorAlgebra.ι R (x a)).prod

@[simp] theorem word_nil (x : α → M) : word R x [] = 1 := rfl

@[simp] theorem word_cons (x : α → M) (a : α) (A : List α) :
    word R x (a :: A) = ExteriorAlgebra.ι R (x a) * word R x A := rfl

theorem word_append (x : α → M) (A B : List α) :
    word R x (A ++ B) = word R x A * word R x B := by
  simp [word]

theorem word_eq_ιMulti (x : α → M) (A : List α) :
    word R x A = ExteriorAlgebra.ιMulti R A.length (fun j => x A[j]) := by
  rw [ExteriorAlgebra.ιMulti_apply]
  unfold word
  simp only [Fin.getElem_fin]
  exact congrArg List.prod
    (List.ofFn_getElem_eq_map A (fun a => ExteriorAlgebra.ι R (x a))).symm

theorem word_block_exchange (x : α → M) (A C : List α) :
    word R x A * word R x C =
      ((-1 : ℤˣ) ^ (A.length * C.length)) • (word R x C * word R x A) := by
  simp only [word_eq_ιMulti]
  simpa only [Nat.mul_comm] using
    ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm R (fun j : Fin A.length => x A[j])
      (fun j : Fin C.length => x C[j])

theorem contract_word (x : α → M) (d : Module.Dual R M) (A : List α) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d (word R x A) =
      ∑ j : Fin A.length, ((-1 : R) ^ (j : ℕ) * d (x A[j])) •
        word R x (A.eraseIdx j) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [word_cons, CliffordAlgebra.contractLeft_ι_mul, ih]
    simp only [List.length_cons]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero,
      List.eraseIdx_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      List.eraseIdx_cons_succ, word_cons, Finset.mul_sum, 
      Algebra.mul_smul_comm, pow_succ, mul_neg, neg_mul, mul_one, neg_smul,
      Finset.sum_neg_distrib]
    module

theorem contract_word_mul_of_zero (x : α → M) (d : Module.Dual R M)
    (A : List α) (y : ExteriorAlgebra R M) (hA : ∀ a ∈ A, d (x a) = 0) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d (word R x A * y) =
      (-1 : R) ^ A.length •
        (word R x A * CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d y) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have ha : d (x a) = 0 := hA a (by simp)
    have hA' : ∀ b ∈ A, d (x b) = 0 := fun b hb => hA b (List.mem_cons_of_mem _ hb)
    simp only [word_cons, mul_assoc, CliffordAlgebra.contractLeft_ι_mul,
      ha, zero_smul, zero_sub, ih hA', List.length_cons,
      Algebra.mul_smul_comm, pow_succ, mul_neg, mul_one, neg_smul]

theorem twist_word_of_zero (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (x : α → M) (A : List α) (hA : ∀ a ∈ A, ∀ b ∈ A, B (x a) (x b) = 0) :
    twist R B hB (word R x A) = word R x A := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have hAA : ∀ b ∈ A, ∀ c ∈ A, B (x b) (x c) = 0 :=
      fun b hb c hc => hA b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)
    have haA : ∀ b ∈ A, B (x a) (x b) = 0 :=
      fun b hb => hA a (by simp) b (List.mem_cons_of_mem _ hb)
    rw [word_cons, twist_ι_mul, ih hAA, contract_word]
    have hz : (∑ j : Fin A.length, ((-1 : R) ^ (j : ℕ) * B (x a) (x A[j])) •
        word R x (A.eraseIdx j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [haA A[j] (List.getElem_mem j.isLt), mul_zero, zero_smul]
    rw [hz, add_zero]

def exteriorEvaluate (κ : α → α → R) (x : α → M) (T : List (Term α)) :
    ExteriorAlgebra R M :=
  (T.map fun t => coefficient R κ t • word R x t.remaining).sum

@[simp] theorem exteriorEvaluate_nil (κ : α → α → R) (x : α → M) :
    exteriorEvaluate R κ x [] = 0 := rfl

@[simp] theorem exteriorEvaluate_cons (κ : α → α → R) (x : α → M)
    (t : Term α) (T : List (Term α)) :
    exteriorEvaluate R κ x (t :: T) = coefficient R κ t • word R x t.remaining +
      exteriorEvaluate R κ x T := rfl

theorem exteriorEvaluate_append (κ : α → α → R) (x : α → M)
    (T U : List (Term α)) :
    exteriorEvaluate R κ x (T ++ U) = exteriorEvaluate R κ x T + exteriorEvaluate R κ x U := by
  simp [exteriorEvaluate]

theorem exteriorEvaluate_unmatched (κ : α → α → R) (x : α → M)
    (a : α) (T : List (Term α)) :
    exteriorEvaluate R κ x (T.map (unmatched a)) =
      ExteriorAlgebra.ι R (x a) * exteriorEvaluate R κ x T := by
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons, exteriorEvaluate_cons, coefficient_unmatched,
      unmatched_remaining, word_cons, ih, mul_add, Algebra.mul_smul_comm]

theorem exteriorEvaluate_paired (κ : α → α → R) (x : α → M)
    (a b : α) (s : ℕ) (T : List (Term α)) :
    exteriorEvaluate R κ x (T.map (paired a b s)) =
      ((-1 : R) ^ s * κ a b) • exteriorEvaluate R κ x T := by
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons, exteriorEvaluate_cons, coefficient_paired,
      paired_remaining, smul_add, smul_smul, ih]

theorem exteriorEvaluate_flatten (κ : α → α → R) (x : α → M)
    (T : List (List (Term α))) :
    exteriorEvaluate R κ x T.flatten = (T.map fun t => exteriorEvaluate R κ x t).sum := by
  induction T with
  | nil => simp
  | cons t T ih => simp [exteriorEvaluate_append, ih]

theorem exteriorEvaluate_terms_cons (κ : α → α → R) (x : α → M)
    (a : α) (A B : List α) :
    exteriorEvaluate R κ x (terms (a :: A) B) =
      ExteriorAlgebra.ι R (x a) * exteriorEvaluate R κ x (terms A B) +
        ∑ j : Fin B.length, ((-1 : R) ^ (A.length + (j : ℕ)) * κ a B[j]) •
          exteriorEvaluate R κ x (terms A (B.eraseIdx j)) := by
  rw [terms, exteriorEvaluate_append, exteriorEvaluate_unmatched, exteriorEvaluate_flatten]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, exteriorEvaluate_paired]

theorem twist_word_product (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (x : α → M) (A C : List α)
    (hAA : ∀ a ∈ A, ∀ b ∈ A, B (x a) (x b) = 0)
    (hCC : ∀ a ∈ C, ∀ b ∈ C, B (x a) (x b) = 0) :
    twist R B hB (word R x A * word R x C) =
      exteriorEvaluate R (fun a b => B (x a) (x b)) x (terms A C) := by
  classical
  induction A generalizing C with
  | nil => simp [terms, exteriorEvaluate, coefficient, twist_word_of_zero R B hB x C hCC]
  | cons a A ih =>
    have hAA' : ∀ b ∈ A, ∀ c ∈ A, B (x b) (x c) = 0 :=
      fun b hb c hc => hAA b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)
    have haA : ∀ b ∈ A, B (x a) (x b) = 0 :=
      fun b hb => hAA a (by simp) b (List.mem_cons_of_mem _ hb)
    have hcomm : twist R B hB
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B (x a))
          (word R x A * word R x C)) =
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B (x a))
          (twist R B hB (word R x A * word R x C)) := by
      simpa only [twist] using CliffordAlgebra.changeForm_contractLeft
        (negative_form_zero R B hB) (B (x a)) (word R x A * word R x C)
    have hd : (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B (x a)))
        (twist R B hB (word R x A * word R x C)) =
        ∑ j : Fin C.length, ((-1 : R) ^ (A.length + (j : ℕ)) * B (x a) (x C[j])) •
          exteriorEvaluate R (fun b c => B (x b) (x c)) x (terms A (C.eraseIdx j)) := by
      rw [← hcomm, contract_word_mul_of_zero R x (B (x a)) A _ haA, contract_word]
      simp only [Finset.mul_sum, Algebra.mul_smul_comm, map_smul, map_sum,
        Finset.smul_sum, smul_smul, pow_add, mul_assoc]
      apply Finset.sum_congr rfl
      intro j hj
      have hCC' : ∀ b ∈ C.eraseIdx j, ∀ c ∈ C.eraseIdx j, B (x b) (x c) = 0 :=
        fun b hb c hc => hCC b (List.eraseIdx_subset hb) c (List.eraseIdx_subset hc)
      rw [ih (C.eraseIdx j) hAA' hCC']
    rw [word_cons, mul_assoc, twist_ι_mul, hd, ih C hAA' hCC, exteriorEvaluate_terms_cons]

theorem normalSymbol_exteriorEvaluate (κ : α → α → R)
    (x : α → OneParticle R × OneParticle R) (T : List (Term α)) (y : Fock R) :
    Fock.normalSymbol R (exteriorEvaluate R κ x T) y =
      evaluate R κ (fun a => (x a).1) (fun a => (x a).2) T y := by
  induction T with
  | nil => simp
  | cons t T ih =>
    rw [exteriorEvaluate_cons, map_add, map_smul]
    change coefficient R κ t • Fock.normalSymbol R (word R x t.remaining) y +
      Fock.normalSymbol R (exteriorEvaluate R κ x T) y = _
    rw [ih]
    congr 1
    have hm : (t.remaining.map fun a => ExteriorAlgebra.ι R (x a)) =
        ((t.remaining.map x).map (ExteriorAlgebra.ι R)) := by simp
    unfold word
    rw [hm, Fock.normalSymbol_word]

theorem exterior_matching_exchange (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (x : α → M) (A C : List α)
    (hAA : ∀ a ∈ A, ∀ b ∈ A, B (x a) (x b) = 0)
    (hCC : ∀ a ∈ C, ∀ b ∈ C, B (x a) (x b) = 0) :
    exteriorEvaluate R (fun a b => B (x a) (x b)) x (terms A C) =
      ((-1 : ℤˣ) ^ (A.length * C.length)) •
        exteriorEvaluate R (fun a b => B (x a) (x b)) x (terms C A) := by
  rw [← twist_word_product R B hB x A C hAA hCC,
    ← twist_word_product R B hB x C A hCC hAA, word_block_exchange]
  simp only [Units.smul_def, map_zsmul]

theorem normal_matching_exchange
    (B : LinearMap.BilinForm R (OneParticle R × OneParticle R)) (hB : B.IsAlt)
    (x : α → OneParticle R × OneParticle R) (A C : List α)
    (hAA : ∀ a ∈ A, ∀ b ∈ A, B (x a) (x b) = 0)
    (hCC : ∀ a ∈ C, ∀ b ∈ C, B (x a) (x b) = 0) (y : Fock R) :
    evaluate R (fun a b => B (x a) (x b)) (fun a => (x a).1) (fun a => (x a).2)
        (terms A C) y =
      ((-1 : ℤˣ) ^ (A.length * C.length)) •
        evaluate R (fun a b => B (x a) (x b)) (fun a => (x a).1) (fun a => (x a).2)
          (terms C A) y := by
  rw [← normalSymbol_exteriorEvaluate, ← normalSymbol_exteriorEvaluate,
    exterior_matching_exchange R B hB x A C hAA hCC]
  simp only [Units.smul_def, map_zsmul, LinearMap.smul_apply]

theorem full_matching_vacuum (u v : α → OneParticle R) (A C : List α) :
    Fock.augmentation R
        (Fock.normalList R (A.map fun a => (u a, v a))
          (Fock.normalList R (C.map fun a => (u a, v a)) 1)) =
      ((terms A C).map fun t =>
        if t.remaining = [] then
          coefficient R (fun a b => Fock.coordinateDual R (v a) (u b)) t else 0).sum := by
  rw [normalList_product]
  simp only [evaluate, map_list_sum, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  simp only [map_smul, Fock.augmentation_normalList_one, List.map_eq_nil_iff]
  by_cases h : t.remaining = [] <;> simp [h, smul_eq_mul]

end Lemmata.FockCircuits.Matching
end

-- ORIGINAL MODULE Lemmata.FockCircuits.KernelOperators
section


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

@[simp] theorem leftParticle_single (i : ℕ) (a : R) :
    leftParticle R (Finsupp.single i a) = a • Finsupp.single (2 * i) 1 := by
  simp [leftParticle]

theorem leftParticle_even (v : OneParticle R) (i : ℕ) :
    leftParticle R v (2 * i) = v i := by
  have h : (Finsupp.lapply (2 * i)).comp (leftParticle R) = Finsupp.lapply i := by
    apply (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ext
    intro j
    by_cases hji : j = i
    · subst j
      simp [Finsupp.lapply_apply]
    · have hne : 2 * j ≠ 2 * i := by omega
      simp [Finsupp.lapply_apply, hji, hne]
  exact LinearMap.congr_fun h v

theorem contract_right_word (i : ℕ) (J : List ℕ) :
    Fock.contract R (2 * i) (J.map (TwoColour.right R)).prod = 0 := by
  induction J with
  | nil => simp
  | cons j J ih =>
    simp only [List.map_cons, List.prod_cons, TwoColour.contract_left_right,
      ih, mul_zero, neg_zero]

theorem contract_leftInclusion_mul_right (i : ℕ) (x : Fock R) (J : Finset ℕ) :
    Fock.contract R (2 * i) (leftInclusion R x * colourBasis R (colourIndex ∅ J)) =
      leftInclusion R (Fock.contract R i x) * colourBasis R (colourIndex ∅ J) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, ← Algebra.smul_def, map_smul, colourBasis_right_word,
      contract_right_word]
    simp [Fock.contract, CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy =>
    simp only [map_add, add_mul, hx, hy]
  | ι_mul x v ih =>
    have hm (y z : Fock R) : leftInclusion R (y * z) =
        leftInclusion R y * leftInclusion R z := (leftInclusion R).map_mul y z
    have hι : leftInclusion R (ExteriorAlgebra.ι R v) =
        ExteriorAlgebra.ι R (leftParticle R v) :=
      ExteriorAlgebra.map_apply_ι _ _
    have hd (w : OneParticle R) (k : ℕ) (z : Fock R) :
        Fock.contract R k (ExteriorAlgebra.ι R w * z) =
          w k • z - ExteriorAlgebra.ι R w * Fock.contract R k z := by
      simpa only [Fock.contract, Finsupp.lapply_apply] using
        (CliffordAlgebra.contractLeft_ι_mul
          (Q := (0 : QuadraticForm R (OneParticle R))) (Finsupp.lapply k) w z)
    rw [hm, hι, mul_assoc, hd, leftParticle_even, ih, hd,
      map_sub, map_smul, hm, hι]
    simp only [smul_mul_assoc, sub_mul, mul_assoc]

noncomputable def finiteVector (L : ℕ) (a : Fin L → R) : OneParticle R :=
  ∑ i, a i • Finsupp.single (i : ℕ) (1 : R)

@[simp] theorem finiteVector_apply (L : ℕ) (a : Fin L → R) (i : Fin L) :
    finiteVector R L a i = a i := by
  simp [finiteVector, Finsupp.finsetSum_apply, 
    Finsupp.single_apply, smul_eq_mul, Fin.val_inj]

theorem coordinateDual_finiteVector (L : ℕ) (a b : Fin L → R) :
    Fock.coordinateDual R (finiteVector R L a) (finiteVector R L b) =
      ∑ i, a i * b i := by
  change Fock.coordinateDual R (∑ i : Fin L, a i • Finsupp.single (i : ℕ) (1 : R))
    (finiteVector R L b) = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Fock.coordinateDual_single, one_mul, finiteVector_apply, smul_eq_mul]

theorem leftParticle_finiteVector (L : ℕ) (a : Fin L → R) :
    leftParticle R (finiteVector R L a) = TwoColour.leftVector R L a := by
  simp [finiteVector, TwoColour.leftVector]

theorem contractVector_finiteVector (L : ℕ) (a : Fin L → R) (x : Fock R) :
    Fock.contractVector R (finiteVector R L a) x =
      ∑ i, a i • Fock.contract R i x := by
  let d : OneParticle R →ₗ[R] Fock R →ₗ[R] Fock R :=
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))).comp
      (Fock.coordinateDual R)
  change d (∑ i : Fin L, a i • Finsupp.single (i : ℕ) (1 : R)) x = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change a i • Fock.contractVector R (Finsupp.single (i : ℕ) (1 : R)) x = _
  rw [Fock.contractVector_single]

@[simp] theorem leftInclusion_ι (v : OneParticle R) :
    leftInclusion R (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι R (leftParticle R v) :=
  ExteriorAlgebra.map_apply_ι _ _

theorem createVector_leftInclusion_mul_right (L : ℕ) (a : Fin L → R)
    (x : Fock R) (J : Finset ℕ) :
    Fock.createVector R (TwoColour.leftVector R L a)
        (leftInclusion R x * colourBasis R (colourIndex ∅ J)) =
      leftInclusion R (Fock.createVector R (finiteVector R L a) x) *
        colourBasis R (colourIndex ∅ J) := by
  simp only [Fock.createVector_apply, map_mul, leftInclusion_ι,
    leftParticle_finiteVector, mul_assoc]

theorem contractVector_leftInclusion_mul_right (L : ℕ) (a : Fin L → R)
    (x : Fock R) (J : Finset ℕ) :
    Fock.contractVector R (TwoColour.leftVector R L a)
        (leftInclusion R x * colourBasis R (colourIndex ∅ J)) =
      leftInclusion R (Fock.contractVector R (finiteVector R L a) x) *
        colourBasis R (colourIndex ∅ J) := by
  rw [TwoColour.contractVector_left, contractVector_finiteVector]
  simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc,
    contract_leftInclusion_mul_right]

noncomputable def plainList (L : ℕ)
    (S : List ((Fin L → R) × (Fin L → R))) : List (OneParticle R × OneParticle R) :=
  S.map fun a => (finiteVector R L a.1, finiteVector R L a.2)

theorem normalList_leftInclusion_mul_right (L : ℕ)
    (S : List ((Fin L → R) × (Fin L → R))) (x : Fock R) (J : Finset ℕ) :
    Fock.normalList R (TwoColour.colouredList R L S)
        (leftInclusion R x * colourBasis R (colourIndex ∅ J)) =
      leftInclusion R (Fock.normalList R (plainList R L S) x) *
        colourBasis R (colourIndex ∅ J) := by
  induction S generalizing x with
  | nil => simp [TwoColour.colouredList, plainList]
  | cons a S ih =>
    simp only [TwoColour.colouredList, plainList, List.map_cons,
      Fock.normalList_cons, List.length_map]
    change Fock.createVector R (TwoColour.leftVector R L a.1)
        (Fock.normalList R (TwoColour.colouredList R L S)
          (leftInclusion R x * colourBasis R (colourIndex ∅ J))) +
        (-1 : R) ^ S.length • Fock.normalList R (TwoColour.colouredList R L S)
          (Fock.contractVector R (TwoColour.leftVector R L a.2)
            (leftInclusion R x * colourBasis R (colourIndex ∅ J))) = _
    rw [ih, createVector_leftInclusion_mul_right,
      contractVector_leftInclusion_mul_right, ih]
    simp only [map_add, map_smul, add_mul, smul_mul_assoc, plainList]

theorem normalList_kernel_coevaluation (L : ℕ)
    (S : List ((Fin L → R) × (Fin L → R))) :
    Fock.normalList R (TwoColour.colouredList R L S) (TwoColour.kernel R L) =
      ∑ J ∈ (Finset.range L).powerset, (dualSign J : R) •
        (leftInclusion R (Fock.normalList R (plainList R L S) (Fock.basis R J)) *
          colourBasis R (colourIndex ∅ J)) := by
  rw [kernel_coevaluation]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro J hJ
  congr 1
  rw [← colourBasis_split, ← leftInclusion_basis, normalList_leftInclusion_mul_right]

theorem normalList_kernel_coefficient (L : ℕ)
    (S : List ((Fin L → R) × (Fin L → R))) (I J : Index L) :
    (colourBasis R).repr
        (Fock.normalList R (TwoColour.colouredList R L S) (TwoColour.kernel R L))
        (colourIndex I.val J.val) =
      (dualSign J.val : R) *
        (Fock.basis R).repr (Fock.normalList R (plainList R L S) (Fock.basis R J.val)) I.val := by
  rw [normalList_kernel_coevaluation]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, leftInclusion_right_coefficient]
  simp

theorem matrix_single_eq_normalList (L : ℕ) (A I J : Index L) (c : R) :
    matrix R L (Pi.single A c) I J = c *
      (Fock.basis R).repr
        (Fock.normalList R (plainList R L (sourceWord R L A)) (Fock.basis R J.val)) I.val := by
  rw [matrix, kernel_single, map_smul, Finsupp.smul_apply, smul_eq_mul,
    normalList_kernel_coefficient]
  have hs : (dualSign J.val : R) * (dualSign J.val : R) = 1 := by
    have h := congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self J.val)
    simpa only [Int.cast_mul, Int.cast_one] using h
  calc
    _ = c * ((dualSign J.val : R) * (dualSign J.val : R)) *
        (Fock.basis R).repr
          (Fock.normalList R (plainList R L (sourceWord R L A)) (Fock.basis R J.val)) I.val := by ring
    _ = _ := by rw [hs, mul_one]

@[simp] theorem kernel_smul (L : ℕ) (c : R) (v : State R L) :
    kernel R L (c • v) = c • kernel R L v := by
  simp only [kernel, map_smul, smul_mul_assoc]

@[simp] theorem matrix_smul (L : ℕ) (c : R) (v : State R L) :
    matrix R L (c • v) = c • matrix R L v := by
  ext I J
  simp only [matrix, kernel_smul, map_smul, Finsupp.smul_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

noncomputable def matrixLinear (L : ℕ) : State R L →ₗ[R] Matrix (Index L) (Index L) R where
  toFun := matrix R L
  map_add' := matrix_add R L
  map_smul' c v := by simpa only [RingHom.id_apply] using matrix_smul R L c v

noncomputable def diagonalLinear (L : ℕ) (r : ℤ) :
    State R L →ₗ[R] Matrix (Index L) (Index L) R where
  toFun := diagonal R L r
  map_add' v w := by
    ext I J
    simp only [diagonal, matrix_add, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c v := by
    ext I J
    simp only [diagonal, matrix_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem state_eq_sum_single (L : ℕ) (v : State R L) :
    v = ∑ A : Index L, v A • Pi.single A (1 : R) := by
  classical
  ext A
  simp [Pi.single_apply]

theorem matrix_eq_sum_single (L : ℕ) (v : State R L) :
    matrix R L v = ∑ A : Index L, v A • matrix R L (Pi.single A (1 : R)) := by
  change matrixLinear R L v = _
  conv_lhs => rw [state_eq_sum_single R L v]
  simp only [map_sum, map_smul]; rfl

theorem diagonal_eq_sum_single (L : ℕ) (r : ℤ) (v : State R L) :
    diagonal R L r v = ∑ A : Index L, v A • diagonal R L r (Pi.single A (1 : R)) := by
  change diagonalLinear R L r v = _
  conv_lhs => rw [state_eq_sum_single R L v]
  simp only [map_sum, map_smul]; rfl

end Lemmata.FockCircuits.FiniteIdentity
end

-- ORIGINAL MODULE Lemmata.FockCircuits.KernelRectangle
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.KernelRectangle

noncomputable section

variable {R D E M X : Type*} [CommRing R] [Fintype D]
  [AddCommGroup M] [Module R M]

def projection (b : Module.Basis E R M) (index : D → E) : M →ₗ[R] M where
  toFun v := ∑ d, b.repr v (index d) • b (index d)
  map_add' x y := by
    simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum, RingHom.id_apply]

@[simp] theorem projection_apply (b : Module.Basis E R M) (index : D → E) (v : M) :
    projection b index v = ∑ d, b.repr v (index d) • b (index d) := rfl

@[simp] theorem projection_basis (b : Module.Basis E R M) (index : D → E)
    (hinj : Function.Injective index) (d : D) :
    projection b index (b (index d)) = b (index d) := by
  classical
  simp only [projection_apply, Module.Basis.repr_self_apply, hinj.eq_iff]
  simp

theorem projection_basis_outside (b : Module.Basis E R M) (index : D → E)
    {e : E} (he : ∀ d, e ≠ index d) : projection b index (b e) = 0 := by
  classical
  simp [projection_apply, he]

@[simp] theorem repr_projection (b : Module.Basis E R M) (index : D → E)
    (hinj : Function.Injective index) (v : M) (d : D) :
    b.repr (projection b index v) (index d) = b.repr v (index d) := by
  classical
  simp only [projection_apply, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self_apply, hinj.eq_iff]
  simp

theorem projection_idempotent (b : Module.Basis E R M) (index : D → E)
    (hinj : Function.Injective index) :
    (projection b index).comp (projection b index) = projection b index := by
  ext v
  change projection b index (projection b index v) = projection b index v
  rw [projection_apply]
  simpa only [repr_projection b index hinj] using (projection_apply b index v).symm

def coefficientMatrix (b : Module.Basis E R M) (index : D → E)
    (T : M →ₗ[R] M) (i j : D) : R := b.repr (T (b (index j))) (index i)

theorem coefficientMatrix_comp_projection (b : Module.Basis E R M) (index : D → E)
    (S T : M →ₗ[R] M) (i j : D) :
    coefficientMatrix b index (T.comp ((projection b index).comp S)) i j =
      ∑ k, coefficientMatrix b index S k j * coefficientMatrix b index T i k := by
  simp only [coefficientMatrix, LinearMap.comp_apply, projection_apply, map_sum, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

theorem coefficientMatrix_projection (b : Module.Basis E R M) (index : D → E)
    (hinj : Function.Injective index) (T : M →ₗ[R] M) :
    coefficientMatrix b index ((projection b index).comp T) = coefficientMatrix b index T := by
  funext i j
  exact repr_projection b index hinj _ _

theorem sum_mul_matrix {A : Type*} [Semiring A] [Algebra R A]
    (v : D → A) (S T : D → D → R) (i : D) :
    (∑ k, (∑ j, v j * algebraMap R A (S k j)) * algebraMap R A (T i k)) =
      ∑ j, v j * algebraMap R A (∑ k, S k j * T i k) := by
  simp only [Finset.sum_mul, map_sum, map_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

def Represents (b : Module.Basis E R M) (index : D → E)
    (bank p : CircuitFamily R X D) (T : M →ₗ[R] M) : Prop :=
  ∀ i, p.polynomial i = ∑ j, bank.polynomial j *
    algebraMap R (FreeAlgebra R X) (coefficientMatrix b index T i j)

theorem Represents.eval {b : Module.Basis E R M} {index : D → E}
    {bank p : CircuitFamily R X D} {T : M →ₗ[R] M}
    (hp : Represents b index bank p T)
    {A : Type*} [Semiring A] [Algebra R A] (x : X → A) (i : D) :
    p.eval (algebraMap R A) x i = ∑ j, bank.eval (algebraMap R A) x j *
      algebraMap R A (coefficientMatrix b index T i j) := by
  have h := congrArg (FreeAlgebra.lift R x) (hp i)
  simpa only [map_sum, map_mul, CircuitFamily.polynomial_lift, AlgHom.commutes] using h

theorem Represents.identity (b : Module.Basis E R M) (index : D → E)
    (hinj : Function.Injective index) (bank : CircuitFamily R X D) :
    Represents b index bank bank LinearMap.id := by
  classical
  intro i
  simp [coefficientMatrix, Finsupp.single_apply, hinj.eq_iff, eq_comm]

theorem Represents.comp {b : Module.Basis E R M} {index : D → E}
    {bank p q : CircuitFamily R X D} {S T : M →ₗ[R] M}
    (hp : Represents b index bank p S) (hq : Represents b index p q T) :
    Represents b index bank q (T.comp ((projection b index).comp S)) := by
  unfold Represents at hp hq ⊢
  intro i
  calc
    q.polynomial i = ∑ k, p.polynomial k *
        algebraMap R (FreeAlgebra R X) (coefficientMatrix b index T i k) := hq i
    _ = ∑ k, (∑ j, bank.polynomial j *
        algebraMap R (FreeAlgebra R X) (coefficientMatrix b index S k j)) *
        algebraMap R (FreeAlgebra R X) (coefficientMatrix b index T i k) := by simp_rw [hp]
    _ = ∑ j, bank.polynomial j * algebraMap R (FreeAlgebra R X)
        (∑ k, coefficientMatrix b index S k j * coefficientMatrix b index T i k) :=
      sum_mul_matrix _ _ _ _
    _ = _ := by simp only [coefficientMatrix_comp_projection]

theorem exists_projected_sparse_circuit (b : Module.Basis E R M) (index : D → E)
    (hinj : Function.Injective index) (S : M →ₗ[R] M) (bank : CircuitFamily R X D)
    (hsparse : ∀ j : D, ∃ e : E, ∃ c : R, S (b (index j)) = b (index j) + c • b e) :
    ∃ p : CircuitFamily R X D, p.size = bank.size + 2 * Fintype.card D ∧
      Represents b index bank p ((projection b index).comp S) := by
  classical
  have hcol (j : D) : ∃ k : D, ∃ c : R,
      ((projection b index).comp S) (b (index j)) = b (index j) + c • b (index k) := by
    obtain ⟨e, c, he⟩ := hsparse j
    by_cases hmem : ∃ k : D, index k = e
    · obtain ⟨k, hk⟩ := hmem
      refine ⟨k, c, ?_⟩
      simp only [LinearMap.comp_apply, he, map_add, map_smul, ← hk,
        projection_basis b index hinj]
    · refine ⟨j, 0, ?_⟩
      have hzero : projection b index (b e) = 0 := by
        apply projection_basis_outside
        intro k hk
        exact hmem ⟨k, hk.symm⟩
      simp only [LinearMap.comp_apply, he, map_add, map_smul,
        projection_basis b index hinj, hzero, smul_zero, add_zero, zero_smul]
  choose target c hc using hcol
  refine ⟨SparseCircuit.scatter bank target c, SparseCircuit.size_scatter _ _ _, ?_⟩
  intro i
  exact SparseCircuit.scatter_basis_matrix b index hinj ((projection b index).comp S)
    bank target c hc (FreeAlgebra.ι R) i

abbrev Index (U V : ℕ) := ↥(fullCutoff U) × ↥(fullCutoff V)

def basisIndex {U V : ℕ} (d : Index U V) : Finset (ℕ ⊕ₗ ℕ) :=
  FiniteIdentity.colourIndex d.1.val d.2.val

theorem basisIndex_injective (U V : ℕ) : Function.Injective (basisIndex (U := U) (V := V)) := by
  intro d e h
  have heq := (FiniteIdentity.colourIndex_eq_iff _ _ _ _).mp h
  exact Prod.ext (Subtype.ext heq.1) (Subtype.ext heq.2)

@[simp] theorem card_index (U V : ℕ) : Fintype.card (Index U V) = stateCount U * stateCount V := by
  simp only [Index, Fintype.card_prod, Fintype.card_coe, stateCount]

end

end Lemmata.FockCircuits.KernelRectangle
end

-- ORIGINAL MODULE Lemmata.FockCircuits.LaurentExterior
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

def DegreeBound (dir : ℤ) (p : LaurentPolynomial R) (a : ℤ) : Prop :=
  ∀ n ∈ p.coeff.support, dir * n ≤ a

@[simp] theorem degreeBound_zero (dir a : ℤ) : DegreeBound R dir 0 a := by
  simp [DegreeBound]

theorem degreeBound_mono {dir a b : ℤ} {p : LaurentPolynomial R}
    (hp : DegreeBound R dir p a) (hab : a ≤ b) : DegreeBound R dir p b :=
  fun n hn => (hp n hn).trans hab

theorem degreeBound_add {dir a : ℤ} {p q : LaurentPolynomial R}
    (hp : DegreeBound R dir p a) (hq : DegreeBound R dir q a) :
    DegreeBound R dir (p + q) a := by
  intro n hn
  have h : n ∈ p.coeff.support ∪ q.coeff.support :=
    Finsupp.support_add (by simpa only [AddMonoidAlgebra.coeff_add] using hn)
  rcases Finset.mem_union.mp h with hn | hn
  · exact hp n hn
  · exact hq n hn

theorem degreeBound_mul {dir a b : ℤ} {p q : LaurentPolynomial R}
    (hp : DegreeBound R dir p a) (hq : DegreeBound R dir q b) :
    DegreeBound R dir (p * q) (a + b) := by
  classical
  intro n hn
  by_contra h
  have hz : (p * q).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have hi' := hp i hi
    have hj' := hq j hj
    have hij : i + j ≠ n := by
      intro he
      subst n
      rw [mul_add] at h
      omega
    simp [hij]
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem degreeBound_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial R)
    (dir a : ℤ) (hf : ∀ i ∈ s, DegreeBound R dir (f i) a) :
    DegreeBound R dir (∑ i ∈ s, f i) a := by
  classical
  intro n hn
  by_contra h
  have hz : (∑ i ∈ s, f i).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hni
    exact h (hf i hi n (Finsupp.mem_support_iff.mpr hni))
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem degreeBound_zsmul {dir a : ℤ} {p : LaurentPolynomial R}
    (hp : DegreeBound R dir p a) (z : ℤ) : DegreeBound R dir (z • p) a := by
  intro n hn
  apply hp n
  apply Finsupp.mem_support_iff.mpr
  intro hz
  have h : (z • p).coeff n = 0 := by
    change z • p.coeff n = 0
    rw [hz, smul_zero]
  exact (Finsupp.mem_support_iff.mp hn) h

theorem degreeBound_monomial (dir : ℤ) (c : R) (n a : ℤ) (hn : dir * n ≤ a) :
    DegreeBound R dir (LaurentPolynomial.C c * LaurentPolynomial.T n) a := by
  intro i hi
  have he : i = n := Finset.mem_singleton.mp (LaurentPolynomial.support_C_mul_T c n hi)
  simpa only [he] using hn

variable {ι M : Type*} [LinearOrder ι] [AddCommGroup M] [Module (LaurentPolynomial R) M]

def exteriorWeight (ω : ι → ℤ) (I : Finset ι) : ℤ := ∑ i ∈ I, ω i

theorem exteriorWeight_union (ω : ι → ℤ) {I J : Finset ι} (hIJ : Disjoint I J) :
    exteriorWeight ω (I ∪ J) = exteriorWeight ω I + exteriorWeight ω J := by
  exact Finset.sum_union hIJ

def ExteriorBound (b : Module.Basis ι (LaurentPolynomial R) M) (dir : ℤ)
    (ω : ι → ℤ) (a : ℤ) (x : ExteriorAlgebra (LaurentPolynomial R) M) : Prop :=
  ∀ I, DegreeBound R dir (b.ExteriorAlgebra.repr x I) (exteriorWeight ω I + a)

@[simp] theorem exteriorBound_zero (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a : ℤ) : ExteriorBound R b dir ω a 0 := by
  intro I
  simp

theorem exteriorBound_add (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a : ℤ) {x y : ExteriorAlgebra (LaurentPolynomial R) M}
    (hx : ExteriorBound R b dir ω a x) (hy : ExteriorBound R b dir ω a y) :
    ExteriorBound R b dir ω a (x + y) := by
  intro I
  simp only [map_add, Finsupp.add_apply]
  exact degreeBound_add R (hx I) (hy I)

theorem exteriorBound_sum (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a : ℤ) {κ : Type*} (s : Finset κ)
    (f : κ → ExteriorAlgebra (LaurentPolynomial R) M)
    (hf : ∀ k ∈ s, ExteriorBound R b dir ω a (f k)) :
    ExteriorBound R b dir ω a (∑ k ∈ s, f k) := by
  intro I
  simp only [map_sum, Finsupp.finsetSum_apply]
  exact degreeBound_sum R s (fun k => b.ExteriorAlgebra.repr (f k) I) dir _
    (fun k hk => hf k hk I)

theorem exteriorBound_zsmul (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a : ℤ) {x : ExteriorAlgebra (LaurentPolynomial R) M}
    (hx : ExteriorBound R b dir ω a x) (z : ℤ) : ExteriorBound R b dir ω a (z • x) := by
  intro I
  simp only [map_zsmul, Finsupp.smul_apply]
  exact degreeBound_zsmul R (hx I) z

theorem exteriorBound_scalar_basis (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a : ℤ) (I : Finset ι) (c : LaurentPolynomial R)
    (hc : DegreeBound R dir c (exteriorWeight ω I + a)) :
    ExteriorBound R b dir ω a (c • b.ExteriorAlgebra I) := by
  classical
  intro J
  by_cases hIJ : I = J
  · subst J
    simpa only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply,
      ite_true, smul_eq_mul, mul_one] using hc
  · simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply,
      hIJ, ite_false, smul_eq_mul, mul_zero]
    exact degreeBound_zero R dir _

theorem exteriorBasis_product (b : Module.Basis ι (LaurentPolynomial R) M)
    {I J : Finset ι} (hIJ : Disjoint I J) :
    ∃ ε : ℤˣ, b.ExteriorAlgebra I * b.ExteriorAlgebra J = ε • b.ExteriorAlgebra (I ∪ J) := by
  have hd : Disjoint (Set.powersetCard.ofCard (s := I) rfl).val
      (Set.powersetCard.ofCard (s := J) rfl).val := hIJ
  refine ⟨(Set.powersetCard.permOfDisjoint hd).sign, ?_⟩
  simpa only [Set.powersetCard.coe_disjUnion, Finset.disjUnion_eq_union,
    Set.powersetCard.val_ofCard] using ExteriorAlgebra.basis_mul_of_disjoint b
      (Set.powersetCard.ofCard (s := I) rfl) (Set.powersetCard.ofCard (s := J) rfl) hd

theorem exteriorBound_scalar_basis_mul (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a a' : ℤ) (I J : Finset ι)
    (c d : LaurentPolynomial R)
    (hc : DegreeBound R dir c (exteriorWeight ω I + a))
    (hd : DegreeBound R dir d (exteriorWeight ω J + a')) :
    ExteriorBound R b dir ω (a + a')
      ((c • b.ExteriorAlgebra I) * (d • b.ExteriorAlgebra J)) := by
  classical
  by_cases hIJ : Disjoint I J
  · obtain ⟨ε, hε⟩ := exteriorBasis_product R b hIJ
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hε, Units.smul_def, smul_comm]
    apply exteriorBound_zsmul R b dir ω (a + a') _ (ε : ℤ)
    apply exteriorBound_scalar_basis R b dir ω (a + a') (I ∪ J) (c * d)
    have hp := degreeBound_mul R hc hd
    have he : exteriorWeight ω I + a + (exteriorWeight ω J + a') =
        exteriorWeight ω (I ∪ J) + (a + a') := by
      rw [exteriorWeight_union ω hIJ]
      ring
    simpa only [he] using hp
  · have hz : b.ExteriorAlgebra I * b.ExteriorAlgebra J = 0 := by
      exact ExteriorAlgebra.basis_mul_of_not_disjoint b
        (Set.powersetCard.ofCard (s := I) rfl) (Set.powersetCard.ofCard (s := J) rfl) hIJ
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hz, smul_zero]
    exact exteriorBound_zero R b dir ω (a + a')

theorem exteriorBound_mul (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) {a a' : ℤ} {x y : ExteriorAlgebra (LaurentPolynomial R) M}
    (hx : ExteriorBound R b dir ω a x) (hy : ExteriorBound R b dir ω a' y) :
    ExteriorBound R b dir ω (a + a') (x * y) := by
  classical
  have hex (z : ExteriorAlgebra (LaurentPolynomial R) M) : z =
      ∑ I ∈ (b.ExteriorAlgebra.repr z).support,
        b.ExteriorAlgebra.repr z I • b.ExteriorAlgebra I := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
      (b.ExteriorAlgebra.linearCombination_repr z).symm
  rw [hex x, hex y, Finset.sum_mul]
  apply exteriorBound_sum R b dir ω (a + a')
  intro I hI
  rw [Finset.mul_sum]
  apply exteriorBound_sum R b dir ω (a + a')
  intro J hJ
  exact exteriorBound_scalar_basis_mul R b dir ω a a' I J _ _ (hx I) (hy J)

noncomputable def colourParticleBasis :
    Module.Basis (ℕ ⊕ₗ ℕ) (LaurentPolynomial R) (OneParticle (LaurentPolynomial R)) :=
  (Finsupp.basisSingleOne : Module.Basis ℕ (LaurentPolynomial R)
    (OneParticle (LaurentPolynomial R))).reindex
      (Equiv.natSumNatEquivNat.symm.trans toLex)

def leftGrade (i : ℕ ⊕ₗ ℕ) : ℤ :=
  match ofLex i with
  | Sum.inl n => 2 * (n : ℤ) + 1
  | Sum.inr _ => 0

def rightGrade (i : ℕ ⊕ₗ ℕ) : ℤ :=
  match ofLex i with
  | Sum.inl _ => 0
  | Sum.inr n => 2 * (n : ℤ) + 1

def SourceBound (a : ℤ) (x : Fock (LaurentPolynomial R)) : Prop :=
  ExteriorBound R (colourParticleBasis R) 1 leftGrade (-a) x ∧
    ExteriorBound R (colourParticleBasis R) (-1) rightGrade a x

theorem sourceBound_add {a : ℤ} {x y : Fock (LaurentPolynomial R)}
    (hx : SourceBound R a x) (hy : SourceBound R a y) : SourceBound R a (x + y) :=
  ⟨exteriorBound_add R _ _ _ _ hx.1 hy.1, exteriorBound_add R _ _ _ _ hx.2 hy.2⟩

theorem sourceBound_sum {κ : Type*} (s : Finset κ) (f : κ → Fock (LaurentPolynomial R))
    (a : ℤ) (hf : ∀ i ∈ s, SourceBound R a (f i)) : SourceBound R a (∑ i ∈ s, f i) :=
  ⟨exteriorBound_sum R _ _ _ _ s f (fun i hi => (hf i hi).1),
    exteriorBound_sum R _ _ _ _ s f (fun i hi => (hf i hi).2)⟩

theorem sourceBound_mul {a b : ℤ} {x y : Fock (LaurentPolynomial R)}
    (hx : SourceBound R a x) (hy : SourceBound R b y) : SourceBound R (a + b) (x * y) := by
  refine ⟨?_, exteriorBound_mul R _ _ _ hx.2 hy.2⟩
  simpa only [neg_add] using exteriorBound_mul R _ _ _ hx.1 hy.1

theorem sourceBound_one : SourceBound R 0 1 := by
  have he : (colourParticleBasis R).ExteriorAlgebra ∅ = 1 := by
    exact (Fock.exteriorBasis_eq_sorted_prod (LaurentPolynomial R) _ ∅).trans (by simp)
  have hbound (dir : ℤ) (ω : (ℕ ⊕ₗ ℕ) → ℤ) :
      ExteriorBound R (colourParticleBasis R) dir ω 0 1 := by
    have hc : DegreeBound R dir (1 : LaurentPolynomial R) (exteriorWeight ω ∅ + 0) := by
      simpa only [exteriorWeight, Finset.sum_empty, zero_add,
        map_one, LaurentPolynomial.T_zero, one_mul] using
          degreeBound_monomial R dir 1 0 0 (by simp)
    simpa only [one_smul, he] using
      exteriorBound_scalar_basis R (colourParticleBasis R) dir ω 0 ∅ 1 hc
  exact ⟨by simpa only [neg_zero] using hbound 1 leftGrade, hbound (-1) rightGrade⟩

theorem colourBasis_left_singleton (k : ℕ) :
    (colourParticleBasis R).ExteriorAlgebra {toLex (Sum.inl k)} =
      TwoColour.left (LaurentPolynomial R) k := by
  rw [ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_singleton _)]
  simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, colourParticleBasis,
    Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.left, Fock.generator]

theorem colourBasis_right_singleton (k : ℕ) :
    (colourParticleBasis R).ExteriorAlgebra {toLex (Sum.inr k)} =
      TwoColour.right (LaurentPolynomial R) k := by
  rw [ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_singleton _)]
  simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, colourParticleBasis,
    Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.right, Fock.generator]

theorem sourceBound_left_monomial (k : ℕ) (a : ℤ) (c : R) (e : ℤ)
    (he : -a ≤ e ∧ e ≤ 2 * (k : ℤ) + 1 - a) :
    SourceBound R a
      ((LaurentPolynomial.C c * LaurentPolynomial.T e) • TwoColour.left (LaurentPolynomial R) k) := by
  rw [← colourBasis_left_singleton]
  constructor
  · apply exteriorBound_scalar_basis R (colourParticleBasis R) 1 leftGrade (-a)
    apply degreeBound_monomial
    simp only [exteriorWeight, Finset.sum_singleton, leftGrade, ofLex_toLex, one_mul]
    omega
  · apply exteriorBound_scalar_basis R (colourParticleBasis R) (-1) rightGrade a
    apply degreeBound_monomial
    simp only [exteriorWeight, Finset.sum_singleton, rightGrade, ofLex_toLex, zero_add]
    omega

theorem sourceBound_right_monomial (k : ℕ) (a : ℤ) (c : R) (e : ℤ)
    (he : -(2 * (k : ℤ) + 1) - a ≤ e ∧ e ≤ -a) :
    SourceBound R a
      ((LaurentPolynomial.C c * LaurentPolynomial.T e) • TwoColour.right (LaurentPolynomial R) k) := by
  rw [← colourBasis_right_singleton]
  constructor
  · apply exteriorBound_scalar_basis R (colourParticleBasis R) 1 leftGrade (-a)
    apply degreeBound_monomial
    simp only [exteriorWeight, Finset.sum_singleton, leftGrade, ofLex_toLex, zero_add, one_mul]
    exact he.2
  · apply exteriorBound_scalar_basis R (colourParticleBasis R) (-1) rightGrade a
    apply degreeBound_monomial
    simp only [exteriorWeight, Finset.sum_singleton, rightGrade, ofLex_toLex]
    omega

theorem sourceBound_left (k : ℕ) : SourceBound R 0 (TwoColour.left (LaurentPolynomial R) k) := by
  simpa using sourceBound_left_monomial R k 0 1 0 (by omega)

theorem sourceBound_right (k : ℕ) : SourceBound R 0 (TwoColour.right (LaurentPolynomial R) k) := by
  simpa using sourceBound_right_monomial R k 0 1 0 (by omega)

theorem sourceBound_kernel (L : ℕ) : SourceBound R 0 (TwoColour.kernel (LaurentPolynomial R) L) := by
  induction L with
  | zero => simpa using sourceBound_one R
  | succ L ih =>
    rw [TwoColour.kernel_succ]
    have hp : SourceBound R 0
        (TwoColour.left (LaurentPolynomial R) L * TwoColour.right (LaurentPolynomial R) L) := by
      simpa only [zero_add] using sourceBound_mul R (sourceBound_left R L) (sourceBound_right R L)
    simpa only [zero_add, TwoColour.factor] using
      sourceBound_mul R (sourceBound_add R (sourceBound_one R) hp) ih

noncomputable def scaledPositive (m k : ℕ) : LaurentPolynomial R :=
  LaurentPolynomial.C (positiveCoefficient m k : R) * LaurentPolynomial.T (2 * ((k : ℤ) - m))

noncomputable def scaledNegative (m k : ℕ) : LaurentPolynomial R :=
  LaurentPolynomial.C (negativeCoefficient m k : R) * LaurentPolynomial.T (-2 * ((k : ℤ) + m + 1))

noncomputable def scaledSymbol (L m : ℕ) : Fock (LaurentPolynomial R) :=
  ExteriorAlgebra.ι (LaurentPolynomial R)
      (TwoColour.leftVector (LaurentPolynomial R) L (fun k => scaledPositive R m k)) +
    ExteriorAlgebra.ι (LaurentPolynomial R)
      (TwoColour.rightVector (LaurentPolynomial R) L (fun k => scaledNegative R m k))

noncomputable def unscaledSymbol (L m : ℕ) : Fock (LaurentPolynomial R) :=
  ExteriorAlgebra.ι (LaurentPolynomial R)
      (TwoColour.leftVector (LaurentPolynomial R) L
        (fun k => LaurentPolynomial.C (positiveCoefficient m k : R))) +
    ExteriorAlgebra.ι (LaurentPolynomial R)
      (TwoColour.rightVector (LaurentPolynomial R) L
        (fun k => LaurentPolynomial.C (negativeCoefficient m k : R)))

theorem sourceBound_scaledSymbol (L m : ℕ) :
    SourceBound R (2 * (m : ℤ) + 1) (scaledSymbol R L m) := by
  unfold scaledSymbol
  rw [TwoColour.createVector_left, TwoColour.createVector_right]
  apply sourceBound_add R
  · apply sourceBound_sum R Finset.univ _ (2 * (m : ℤ) + 1)
    intro k hk
    exact sourceBound_left_monomial R k (2 * (m : ℤ) + 1) _ _ (by omega)
  · apply sourceBound_sum R Finset.univ _ (2 * (m : ℤ) + 1)
    intro k hk
    exact sourceBound_right_monomial R k (2 * (m : ℤ) + 1) _ _ (by omega)

theorem sourceBound_unscaledSymbol (L m : ℕ) : SourceBound R 0 (unscaledSymbol R L m) := by
  unfold unscaledSymbol
  rw [TwoColour.createVector_left, TwoColour.createVector_right]
  apply sourceBound_add R
  · apply sourceBound_sum R Finset.univ _ 0
    intro k hk
    simpa using sourceBound_left_monomial R k 0 (positiveCoefficient m k : R) 0 (by omega)
  · apply sourceBound_sum R Finset.univ _ 0
    intro k hk
    simpa using sourceBound_right_monomial R k 0 (negativeCoefficient m k : R) 0 (by omega)

def sourceWeight (i : ℕ ⊕ ℕ) : ℤ :=
  match i with
  | Sum.inl m => 2 * (m : ℤ) + 1
  | Sum.inr _ => 0

noncomputable def sourceSymbol (L : ℕ) (i : ℕ ⊕ ℕ) : Fock (LaurentPolynomial R) :=
  match i with
  | Sum.inl m => scaledSymbol R L m
  | Sum.inr m => unscaledSymbol R L m

theorem sourceBound_sourceSymbol (L : ℕ) (i : ℕ ⊕ ℕ) :
    SourceBound R (sourceWeight i) (sourceSymbol R L i) := by
  cases i with
  | inl m => exact sourceBound_scaledSymbol R L m
  | inr m => exact sourceBound_unscaledSymbol R L m

theorem sourceBound_product (L : ℕ) (A : List (ℕ ⊕ ℕ)) :
    SourceBound R (A.map sourceWeight).sum (A.map (sourceSymbol R L)).prod := by
  induction A with
  | nil => simpa using sourceBound_one R
  | cons a A ih =>
    simpa only [List.map_cons, List.sum_cons, List.prod_cons] using
      sourceBound_mul R (sourceBound_sourceSymbol R L a) ih

theorem sourceBound_remainder (L : ℕ) (A : List (ℕ ⊕ ℕ)) :
    SourceBound R (A.map sourceWeight).sum
      ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L) := by
  simpa only [add_zero] using
    sourceBound_mul R (sourceBound_product R L A) (sourceBound_kernel R L)

theorem colour_images_disjoint (I J : Finset ℕ) :
    Disjoint (I.image fun i => toLex (Sum.inl i : ℕ ⊕ ℕ))
      (J.image fun j => toLex (Sum.inr j : ℕ ⊕ ℕ)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hx'
  have h := congrArg ofLex he
  cases h

theorem exteriorWeight_left_colourIndex (I J : Finset ℕ) :
    exteriorWeight leftGrade (colourIndex I J) = (doubledEnergy I : ℤ) := by
  have hL : Function.Injective (fun i : ℕ => toLex (Sum.inl i : ℕ ⊕ ℕ)) := by
    intro i j h
    exact Sum.inl.inj (congrArg ofLex h)
  have hR : Function.Injective (fun i : ℕ => toLex (Sum.inr i : ℕ ⊕ ℕ)) := by
    intro i j h
    exact Sum.inr.inj (congrArg ofLex h)
  unfold exteriorWeight colourIndex
  rw [Finset.sum_union (colour_images_disjoint I J),
    Finset.sum_image (fun _ _ _ _ h => hL h), Finset.sum_image (fun _ _ _ _ h => hR h)]
  simp only [leftGrade, ofLex_toLex, Finset.sum_const_zero, add_zero,
    doubledEnergy, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  simp only [Nat.cast_one]

theorem exteriorWeight_right_colourIndex (I J : Finset ℕ) :
    exteriorWeight rightGrade (colourIndex I J) = (doubledEnergy J : ℤ) := by
  have hL : Function.Injective (fun i : ℕ => toLex (Sum.inl i : ℕ ⊕ ℕ)) := by
    intro i j h
    exact Sum.inl.inj (congrArg ofLex h)
  have hR : Function.Injective (fun i : ℕ => toLex (Sum.inr i : ℕ ⊕ ℕ)) := by
    intro i j h
    exact Sum.inr.inj (congrArg ofLex h)
  unfold exteriorWeight colourIndex
  rw [Finset.sum_union (colour_images_disjoint I J),
    Finset.sum_image (fun _ _ _ _ h => hL h), Finset.sum_image (fun _ _ _ _ h => hR h)]
  simp only [rightGrade, ofLex_toLex, Finset.sum_const_zero, zero_add,
    doubledEnergy, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  simp only [Nat.cast_one]

theorem remainder_coefficient_bounds (L : ℕ) (A : List (ℕ ⊕ ℕ)) (I J : Finset ℕ) :
    UpperBound R
      ((colourBasis (LaurentPolynomial R)).repr
        ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J))
      ((doubledEnergy I : ℤ) - (A.map sourceWeight).sum) ∧
    LowerBound R
      ((colourBasis (LaurentPolynomial R)).repr
        ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J))
      (-(doubledEnergy J : ℤ) - (A.map sourceWeight).sum) := by
  have h := sourceBound_remainder R L A
  constructor
  · intro n hn
    have hn' : n ∈ ((colourParticleBasis R).ExteriorAlgebra.repr
        ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J)).coeff.support := hn
    have he := h.1 (colourIndex I J) n hn'
    rw [exteriorWeight_left_colourIndex] at he
    simpa only [one_mul, sub_eq_add_neg] using he
  · intro n hn
    have hn' : n ∈ ((colourParticleBasis R).ExteriorAlgebra.repr
        ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J)).coeff.support := hn
    have he := h.2 (colourIndex I J) n hn'
    rw [exteriorWeight_right_colourIndex] at he
    omega

noncomputable def sourceCoefficients (L : ℕ) (i : ℕ ⊕ ℕ) :
    (Fin L → LaurentPolynomial R) × (Fin L → LaurentPolynomial R) :=
  match i with
  | Sum.inl m => (fun k => scaledPositive R m k, fun k => scaledNegative R m k)
  | Sum.inr m => (fun k => LaurentPolynomial.C (positiveCoefficient m k : R),
      fun k => LaurentPolynomial.C (negativeCoefficient m k : R))

theorem normal_remainder_kernel (L : ℕ) (A : List (ℕ ⊕ ℕ)) :
    Fock.normalList (LaurentPolynomial R)
        (TwoColour.colouredList (LaurentPolynomial R) L (A.map (sourceCoefficients R L)))
        (TwoColour.kernel (LaurentPolynomial R) L) =
      (A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L := by
  rw [TwoColour.normalList_kernel]
  congr 1
  unfold TwoColour.colouredProduct
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  cases i <;> rfl

theorem normal_remainder_coefficient_bounds (L : ℕ) (A : List (ℕ ⊕ ℕ)) (I J : Finset ℕ) :
    let p := (colourBasis (LaurentPolynomial R)).repr
      (Fock.normalList (LaurentPolynomial R)
        (TwoColour.colouredList (LaurentPolynomial R) L (A.map (sourceCoefficients R L)))
        (TwoColour.kernel (LaurentPolynomial R) L)) (colourIndex I J)
    UpperBound R p ((doubledEnergy I : ℤ) - (A.map sourceWeight).sum) ∧
      LowerBound R p (-(doubledEnergy J : ℤ) - (A.map sourceWeight).sum) := by
  dsimp only
  rw [normal_remainder_kernel]
  exact remainder_coefficient_bounds R L A I J

end Lemmata.FockCircuits.FiniteIdentity
end

-- ORIGINAL MODULE Lemmata.FockCircuits.MatchingResidue
section


set_option autoImplicit false

open scoped BigOperators TensorProduct

namespace Lemmata.FockCircuits.Matching

variable (R : Type*) [CommRing R]

noncomputable def poleSelector (s : R) (d : ℕ) : Polynomial R →ₗ[R] R :=
  ∑ j ∈ Finset.range (d + 1), s ^ (d - j) • Polynomial.lcoeff R j

theorem poleSelector_monomial (s c : R) (d j : ℕ) :
    poleSelector R s d (Polynomial.monomial j c) =
      if j ≤ d then s ^ (d - j) * c else 0 := by
  classical
  simp [poleSelector, Polynomial.lcoeff_apply, 
    Finsupp.single_apply, mul_ite, mul_zero, Finset.mem_range, smul_eq_mul]

variable {α : Type*}

noncomputable def sourceNormalMap (x : α → OneParticle R × OneParticle R) :
    ExteriorAlgebra R (α →₀ R) →ₗ[R] Module.End R (Fock R) :=
  (Fock.normalSymbol R).comp
    (ExteriorAlgebra.map (Finsupp.linearCombination R x)).toLinearMap

theorem sourceNormalMap_word (x : α → OneParticle R × OneParticle R) (A : List α) :
    sourceNormalMap R x (word R (fun i => Finsupp.single i 1) A) =
      Fock.normalList R (A.map x) := by
  change Fock.normalSymbol R
    (ExteriorAlgebra.map (Finsupp.linearCombination R x)
      (word R (fun i => Finsupp.single i 1) A)) = _
  have he : ExteriorAlgebra.map (Finsupp.linearCombination R x)
      (word R (fun i => Finsupp.single i 1) A) =
      ((A.map x).map (ExteriorAlgebra.ι R)).prod := by
    unfold word
    simp only [map_list_prod, List.map_map, Function.comp_def,
      ExteriorAlgebra.map_apply_ι, Finsupp.linearCombination_single, one_smul]
  rw [he, Fock.normalSymbol_word]

noncomputable def residueMap (s : R) (d : ℕ) (x : α → OneParticle R × OneParticle R) :
    ExteriorAlgebra (Polynomial R) (Polynomial R ⊗[R] (α →₀ R)) →ₗ[R]
      Module.End R (Fock R) :=
  (TensorProduct.lid R (Module.End R (Fock R))).toLinearMap.comp
    ((TensorProduct.map (poleSelector R s d) (sourceNormalMap R x)).comp
      (LinearMap.restrictScalars R
        (ExteriorAlgebra.baseChangeEquiv R (α →₀ R) (Polynomial R)).symm.toLinearMap))

noncomputable def extendedSource (i : α) : Polynomial R ⊗[R] (α →₀ R) :=
  (1 : Polynomial R) ⊗ₜ[R] Finsupp.single i 1

theorem baseChange_generator (i : α) :
    (ExteriorAlgebra.baseChangeEquiv R (α →₀ R) (Polynomial R)).symm
        (ExteriorAlgebra.ι (Polynomial R) (extendedSource R i)) =
      (1 : Polynomial R) ⊗ₜ[R] ExteriorAlgebra.ι R (Finsupp.single i 1) := by
  simpa only [extendedSource] using
    ExteriorAlgebra.baseChangeEquiv_symm_apply R (α →₀ R) (Polynomial R)
      (1 : Polynomial R) (Finsupp.single i 1)

theorem baseChange_word (A : List α) :
    (ExteriorAlgebra.baseChangeEquiv R (α →₀ R) (Polynomial R)).symm
        (word (Polynomial R) (extendedSource R) A) =
      (1 : Polynomial R) ⊗ₜ[R] word R (fun i => Finsupp.single i 1) A := by
  induction A with
  | nil => simp [Algebra.TensorProduct.one_def]
  | cons a A ih =>
    rw [word_cons, map_mul, baseChange_generator, ih,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, word_cons]

theorem residueMap_smul_word (s : R) (d : ℕ)
    (x : α → OneParticle R × OneParticle R) (p : Polynomial R) (A : List α) :
    residueMap R s d x (p • word (Polynomial R) (extendedSource R) A) =
      poleSelector R s d p • Fock.normalList R (A.map x) := by
  unfold residueMap
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AlgEquiv.toLinearMap_apply, map_smul, baseChange_word,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.map_tmul,
    sourceNormalMap_word]
  rfl

noncomputable def extendedBasis :
    Module.Basis α (Polynomial R) (Polynomial R ⊗[R] (α →₀ R)) :=
  (Finsupp.basisSingleOne : Module.Basis α R (α →₀ R)).baseChange (Polynomial R)

@[simp] theorem extendedBasis_apply (i : α) :
    extendedBasis R i = extendedSource R i := by
  simp [extendedBasis, Module.Basis.baseChange_apply, extendedSource]

noncomputable def sourceForm (κ : α → α → Polynomial R) :
    LinearMap.BilinForm (Polynomial R) (Polynomial R ⊗[R] (α →₀ R)) :=
  (extendedBasis R).constr (Polynomial R)
    (fun i => (extendedBasis R).constr (Polynomial R) (κ i))

@[simp] theorem sourceForm_apply (κ : α → α → Polynomial R) (i j : α) :
    sourceForm R κ (extendedSource R i) (extendedSource R j) = κ i j := by
  rw [← extendedBasis_apply, ← extendedBasis_apply]
  simp only [sourceForm, Module.Basis.constr_basis]

def crossGamma (γ : ℕ → ℕ → R) (i j : ℕ ⊕ ℕ) : R :=
  match i, j with
  | Sum.inl m, Sum.inr n => γ m n
  | Sum.inr n, Sum.inl m => -γ m n
  | _, _ => 0

def crossPole (i j : ℕ ⊕ ℕ) : ℕ :=
  Sum.elim id id i + Sum.elim id id j + 1

noncomputable def forwardPolynomial (γ : ℕ → ℕ → R) (i j : ℕ ⊕ ℕ) : Polynomial R :=
  match i, j with
  | Sum.inl m, Sum.inr n => Polynomial.monomial (m + n + 1) (γ m n)
  | _, _ => 0

noncomputable def commonForm (γ : ℕ → ℕ → R) :
    LinearMap.BilinForm (Polynomial R) (Polynomial R ⊗[R] ((ℕ ⊕ ℕ) →₀ R)) :=
  alternatingPart (Polynomial R) (sourceForm R (forwardPolynomial R γ))

theorem commonForm_isAlt (γ : ℕ → ℕ → R) : (commonForm R γ).IsAlt :=
  alternatingPart_isAlt (Polynomial R) _

theorem commonForm_apply (γ : ℕ → ℕ → R) (i j : ℕ ⊕ ℕ) :
    commonForm R γ (extendedSource R i) (extendedSource R j) =
      Polynomial.monomial (crossPole i j) (crossGamma R γ i j) := by
  simp only [commonForm, alternatingPart_apply, sourceForm_apply]
  cases i <;> cases j <;>
    simp [forwardPolynomial, crossGamma, crossPole, Nat.add_comm]

theorem prod_monomials {β : Type*} (P : List β) (p : β → ℕ) (c : β → R) :
    (P.map fun x => Polynomial.monomial (p x) (c x)).prod =
      Polynomial.monomial (P.map p).sum (P.map c).prod := by
  induction P with
  | nil => simp
  | cons x P ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih,
      Polynomial.monomial_mul_monomial]

theorem coefficient_monomial (γ : α → α → R) (p : α → α → ℕ) (t : Term α) :
    coefficient (Polynomial R) (fun i j => Polynomial.monomial (p i j) (γ i j)) t =
      Polynomial.monomial (t.pairs.map fun q => p q.1 q.2).sum (coefficient R γ t) := by
  have hs : (t.sign : Polynomial R) = Polynomial.C (t.sign : R) := by simp
  unfold coefficient
  rw [hs, prod_monomials, ← Polynomial.monomial_zero_left,
    Polynomial.monomial_mul_monomial, zero_add]

theorem selected_coefficient (s : R) (d : ℕ) (γ : α → α → R)
    (p : α → α → ℕ) (t : Term α) :
    poleSelector R s d
        (coefficient (Polynomial R) (fun i j => Polynomial.monomial (p i j) (γ i j)) t) =
      if (t.pairs.map fun q => p q.1 q.2).sum ≤ d then
        s ^ (d - (t.pairs.map fun q => p q.1 q.2).sum) * coefficient R γ t else 0 := by
  rw [coefficient_monomial, poleSelector_monomial]

theorem residueMap_exteriorEvaluate (s : R) (d : ℕ)
    (x : α → OneParticle R × OneParticle R) (κ : α → α → Polynomial R)
    (T : List (Term α)) :
    residueMap R s d x (exteriorEvaluate (Polynomial R) κ (extendedSource R) T) =
      (T.map fun t => poleSelector R s d (coefficient (Polynomial R) κ t) •
        Fock.normalList R (t.remaining.map x)).sum := by
  simp only [exteriorEvaluate, map_list_sum, List.map_map, Function.comp_def,
    residueMap_smul_word]

noncomputable def selectedEvaluate (s : R) (d : ℕ) (γ : α → α → R)
    (p : α → α → ℕ) (x : α → OneParticle R × OneParticle R) (T : List (Term α)) :
    Module.End R (Fock R) :=
  (T.map fun t =>
    (if (t.pairs.map fun q => p q.1 q.2).sum ≤ d then
      s ^ (d - (t.pairs.map fun q => p q.1 q.2).sum) * coefficient R γ t else 0) •
        Fock.normalList R (t.remaining.map x)).sum

theorem residueMap_selectedEvaluate (s : R) (d : ℕ)
    (x : α → OneParticle R × OneParticle R) (γ : α → α → R) (p : α → α → ℕ)
    (T : List (Term α)) :
    residueMap R s d x
        (exteriorEvaluate (Polynomial R)
          (fun i j => Polynomial.monomial (p i j) (γ i j)) (extendedSource R) T) =
      selectedEvaluate R s d γ p x T := by
  rw [residueMap_exteriorEvaluate]
  simp only [selectedEvaluate, selected_coefficient]

theorem selected_matching_exchange (s : R) (d : ℕ) (γ : ℕ → ℕ → R)
    (x : (ℕ ⊕ ℕ) → OneParticle R × OneParticle R) (A C : List ℕ) :
    selectedEvaluate R s d (crossGamma R γ) crossPole x
        (terms (A.map Sum.inl) (C.map Sum.inr)) =
      ((-1 : ℤˣ) ^ (A.length * C.length)) •
        selectedEvaluate R s d (crossGamma R γ) crossPole x
          (terms (C.map Sum.inr) (A.map Sum.inl)) := by
  have hAA : ∀ a ∈ A.map Sum.inl, ∀ b ∈ A.map Sum.inl,
      commonForm R γ (extendedSource R a) (extendedSource R b) = 0 := by
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    rw [commonForm_apply]
    simp [crossGamma]
  have hCC : ∀ a ∈ C.map Sum.inr, ∀ b ∈ C.map Sum.inr,
      commonForm R γ (extendedSource R a) (extendedSource R b) = 0 := by
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    rw [commonForm_apply]
    simp [crossGamma]
  have he := exterior_matching_exchange (Polynomial R) (commonForm R γ)
    (commonForm_isAlt R γ) (extendedSource R) (A.map Sum.inl) (C.map Sum.inr) hAA hCC
  have h := congrArg (residueMap R s d x) he
  simpa only [commonForm_apply, residueMap_selectedEvaluate, List.length_map,
    Units.smul_def, map_zsmul] using h

end Lemmata.FockCircuits.Matching
end

-- ORIGINAL MODULE Lemmata.FockCircuits.OperatorMatrix
section


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Lemmata.FockCircuits.FiniteIdentity

open scoped BigOperators

noncomputable section

variable (R : Type*) [CommRing R]

def finiteProjection (L : ℕ) : Fock R →ₗ[R] Fock R :=
  KernelRectangle.projection (Fock.basis R) (fun I : Index L => I.val)

theorem finiteProjection_basis {L : ℕ} (I : Finset ℕ) (hI : I ⊆ Finset.range L) :
    finiteProjection R L (Fock.basis R I) = Fock.basis R I :=
  KernelRectangle.projection_basis (Fock.basis R) (fun I : Index L => I.val)
    Subtype.val_injective ⟨I, Finset.mem_powerset.mpr hI⟩

theorem finiteProjection_create_basis {L i : ℕ} (hi : i < L) (I : Index L) :
    finiteProjection R L (Fock.create R i (Fock.basis R I.val)) =
      Fock.create R i (Fock.basis R I.val) := by
  by_cases hmem : i ∈ I.val
  · simp only [Fock.create_basis_of_mem R hmem, map_zero]
  · obtain ⟨ε, hε⟩ := Fock.create_basis_of_not_mem R hmem
    rw [hε, Units.smul_def, map_zsmul]
    rw [finiteProjection_basis R (insert i I.val)
      (Finset.insert_subset (Finset.mem_range.mpr hi) (Finset.mem_powerset.mp I.property))]

theorem finiteProjection_contract_basis {L : ℕ} (i : ℕ) (I : Index L) :
    finiteProjection R L (Fock.contract R i (Fock.basis R I.val)) =
      Fock.contract R i (Fock.basis R I.val) := by
  by_cases hmem : i ∈ I.val
  · obtain ⟨ε, hε⟩ := Fock.contract_basis_of_mem R hmem
    rw [hε, Units.smul_def, map_zsmul]
    rw [finiteProjection_basis R (I.val.erase i)
      ((Finset.erase_subset i I.val).trans (Finset.mem_powerset.mp I.property))]
  · simp only [Fock.contract_basis_of_not_mem R hmem, map_zero]

theorem finiteProjection_operator {L : ℕ} (T : Fock R →ₗ[R] Fock R)
    (hT : ∀ I : Index L,
      finiteProjection R L (T (Fock.basis R I.val)) = T (Fock.basis R I.val))
    (v : Fock R) (hv : finiteProjection R L v = v) :
    finiteProjection R L (T v) = T v := by
  have hh := congrArg T hv
  calc
    finiteProjection R L (T v) = finiteProjection R L (T (finiteProjection R L v)) :=
      congrArg (finiteProjection R L) hh.symm
    _ = T (finiteProjection R L v) := by
      change finiteProjection R L (T (∑ I : Index L,
        (Fock.basis R).repr v I.val • Fock.basis R I.val)) =
        T (∑ I : Index L, (Fock.basis R).repr v I.val • Fock.basis R I.val)
      simp only [map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro I hI
      rw [hT I]
    _ = T v := hh

theorem finiteProjection_create {L i : ℕ} (hi : i < L) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.create R i v) = Fock.create R i v :=
  finiteProjection_operator R (Fock.create R i) (finiteProjection_create_basis R hi) v hv

theorem finiteProjection_contract {L : ℕ} (i : ℕ) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.contract R i v) = Fock.contract R i v :=
  finiteProjection_operator R (Fock.contract R i) (finiteProjection_contract_basis R i) v hv

theorem createVector_finiteVector (L : ℕ) (a : Fin L → R) (v : Fock R) :
    Fock.createVector R (finiteVector R L a) v = ∑ i, a i • Fock.create R i v := by
  simp only [Fock.createVector_apply, finiteVector, map_sum, map_smul,
    Finset.sum_mul, smul_mul_assoc, Fock.create_apply, Fock.generator]

theorem finiteProjection_createVector {L : ℕ} (a : Fin L → R) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.createVector R (finiteVector R L a) v) =
      Fock.createVector R (finiteVector R L a) v := by
  simp only [createVector_finiteVector, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [finiteProjection_create R i.isLt v hv]

theorem finiteProjection_contractVector {L : ℕ} (a : Fin L → R) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.contractVector R (finiteVector R L a) v) =
      Fock.contractVector R (finiteVector R L a) v := by
  simp only [contractVector_finiteVector, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [finiteProjection_contract R i v hv]

theorem finiteProjection_normalList {L : ℕ}
    (S : List ((Fin L → R) × (Fin L → R))) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.normalList R (plainList R L S) v) =
      Fock.normalList R (plainList R L S) v := by
  induction S generalizing v with
  | nil => simpa only [plainList, List.map_nil, Fock.normalList_nil, LinearMap.id_apply] using hv
  | cons a S ih =>
      simp only [plainList] at ih
      simp only [plainList, List.map_cons, Fock.normalList_cons, List.length_map, map_add, map_smul]
      rw [finiteProjection_createVector R a.1 _ (ih v hv)]
      rw [ih _ (finiteProjection_contractVector R a.2 v hv)]

def plainOperator (L : ℕ) (A : Index L) : Fock R →ₗ[R] Fock R :=
  Fock.normalList R (plainList R L (sourceWord R L A))

theorem finiteProjection_plainOperator {L : ℕ} (A : Index L) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (plainOperator R L A v) = plainOperator R L A v :=
  finiteProjection_normalList R _ v hv

theorem matrix_single_one_eq_operator {L : ℕ} (A I J : Index L) :
    matrix R L (Pi.single A 1) I J =
      (Fock.basis R).repr (plainOperator R L A (Fock.basis R J.val)) I.val := by
  simpa only [plainOperator, one_mul] using matrix_single_eq_normalList R L A I J 1

theorem matrix_single_mul {L : ℕ} (A B I J : Index L) :
    (matrix R L (Pi.single A 1) * matrix R L (Pi.single B 1)) I J =
      (Fock.basis R).repr
        (plainOperator R L A (plainOperator R L B (Fock.basis R J.val))) I.val := by
  classical
  rw [Matrix.mul_apply]
  simp_rw [matrix_single_one_eq_operator]
  have hcomp := KernelRectangle.coefficientMatrix_comp_projection (Fock.basis R)
    (fun I : Index L => I.val) (plainOperator R L B) (plainOperator R L A) I J
  have hfixed := finiteProjection_plainOperator R B (Fock.basis R J.val)
    (finiteProjection_basis R J.val (Finset.mem_powerset.mp J.property))
  change (Fock.basis R).repr (plainOperator R L A
    (finiteProjection R L (plainOperator R L B (Fock.basis R J.val)))) I.val = _ at hcomp
  rw [hfixed] at hcomp
  rw [hcomp]
  apply Finset.sum_congr rfl
  intro k hk
  exact mul_comm _ _

end

end Lemmata.FockCircuits.FiniteIdentity
end

-- ORIGINAL MODULE Lemmata.FockCircuits.KernelScaling
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

noncomputable def colourParticles : Module.Basis (ℕ ⊕ₗ ℕ) R (OneParticle R) :=
  (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).reindex
    (Equiv.natSumNatEquivNat.symm.trans toLex)

def balanceGrade (i : ℕ ⊕ₗ ℕ) : ℤ := leftGrade i - rightGrade i

noncomputable def dilationParticleBy (ω : (ℕ ⊕ₗ ℕ) → ℤ) :
    OneParticle R →ₗ[R] OneParticle (LaurentPolynomial R) :=
  (colourParticles R).constr R
    (fun i => LaurentPolynomial.T (R := R) (ω i) • colourParticles (LaurentPolynomial R) i)

noncomputable def dilationBy (ω : (ℕ ⊕ₗ ℕ) → ℤ) :
    Fock R →ₐ[R] Fock (LaurentPolynomial R) :=
  ExteriorAlgebra.lift R
    ⟨((ExteriorAlgebra.ι (LaurentPolynomial R)).restrictScalars R).comp (dilationParticleBy R ω),
      fun m => ExteriorAlgebra.ι_sq_zero (R := LaurentPolynomial R) (dilationParticleBy R ω m)⟩

theorem dilationBy_colour_generator (ω : (ℕ ⊕ₗ ℕ) → ℤ) (i : ℕ ⊕ₗ ℕ) :
    dilationBy R ω (ExteriorAlgebra.ι R (colourParticles R i)) =
      LaurentPolynomial.T (R := R) (ω i) •
        ExteriorAlgebra.ι (LaurentPolynomial R) (colourParticles (LaurentPolynomial R) i) := by
  simp only [dilationBy, ExteriorAlgebra.lift_ι_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, dilationParticleBy, Module.Basis.constr_basis, map_smul]

theorem dilationBy_colour_word (ω : (ℕ ⊕ₗ ℕ) → ℤ) (A : List (ℕ ⊕ₗ ℕ)) :
    dilationBy R ω (A.map fun i => ExteriorAlgebra.ι R (colourParticles R i)).prod =
      LaurentPolynomial.T (R := R) (A.map ω).sum •
        (A.map fun i => ExteriorAlgebra.ι (LaurentPolynomial R)
          (colourParticles (LaurentPolynomial R) i)).prod := by
  induction A with
  | nil => simp
  | cons i A ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul,
      dilationBy_colour_generator, ih, smul_mul_assoc, mul_smul_comm,
      smul_smul, LaurentPolynomial.T_add]
    congr 1
    ring

theorem dilationBy_colourBasis (ω : (ℕ ⊕ₗ ℕ) → ℤ) (I : Finset (ℕ ⊕ₗ ℕ)) :
    dilationBy R ω (colourBasis R I) =
      LaurentPolynomial.T (R := R) (exteriorWeight ω I) •
        colourBasis (LaurentPolynomial R) I := by
  change dilationBy R ω ((colourParticles R).ExteriorAlgebra I) =
    LaurentPolynomial.T (R := R) (exteriorWeight ω I) •
      (colourParticles (LaurentPolynomial R)).ExteriorAlgebra I
  rw [Fock.exteriorBasis_eq_sorted_prod R,
    Fock.exteriorBasis_eq_sorted_prod (LaurentPolynomial R), dilationBy_colour_word]
  have hs : exteriorWeight ω I = (I.sort.map ω).sum := by
    simpa only [exteriorWeight, Finset.sort_toFinset] using
      List.sum_toFinset ω (I.sort_nodup (· ≤ ·))
  rw [← hs]

theorem dilationBy_coefficient (ω : (ℕ ⊕ₗ ℕ) → ℤ) (x : Fock R) (I : Finset (ℕ ⊕ₗ ℕ)) :
    (colourBasis (LaurentPolynomial R)).repr (dilationBy R ω x) I =
      LaurentPolynomial.C ((colourBasis R).repr x I) *
        LaurentPolynomial.T (R := R) (exteriorWeight ω I) := by
  let f : Fock R →ₗ[R] LaurentPolynomial R :=
    (Finsupp.lapply I).comp
      (((colourBasis (LaurentPolynomial R)).repr.toLinearMap.restrictScalars R).comp
        (dilationBy R ω).toLinearMap)
  let g : Fock R →ₗ[R] LaurentPolynomial R :=
    (LinearMap.mulRight R (LaurentPolynomial.T (R := R) (exteriorWeight ω I))).comp
      ((Algebra.linearMap R (LaurentPolynomial R)).comp ((colourBasis R).coord I))
  have hfg : f = g := by
    apply (colourBasis R).ext
    intro J
    change (colourBasis (LaurentPolynomial R)).repr (dilationBy R ω (colourBasis R J)) I =
      algebraMap R (LaurentPolynomial R) ((colourBasis R).repr (colourBasis R J) I) *
        LaurentPolynomial.T (R := R) (exteriorWeight ω I)
    rw [dilationBy_colourBasis]
    simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, smul_eq_mul]
    by_cases hJI : J = I
    · subst J
      simp
    · simp [hJI]
  have he := LinearMap.congr_fun hfg x
  change (colourBasis (LaurentPolynomial R)).repr (dilationBy R ω x) I =
    algebraMap R (LaurentPolynomial R) ((colourBasis R).repr x I) *
      LaurentPolynomial.T (R := R) (exteriorWeight ω I) at he
  simpa only [LaurentPolynomial.C_eq_algebraMap] using he

noncomputable abbrev dilation := dilationBy R balanceGrade

theorem dilation_colour_generator (i : ℕ ⊕ₗ ℕ) :
    dilation R (ExteriorAlgebra.ι R (colourParticles R i)) =
      LaurentPolynomial.T (R := R) (balanceGrade i) •
        ExteriorAlgebra.ι (LaurentPolynomial R) (colourParticles (LaurentPolynomial R) i) :=
  dilationBy_colour_generator R balanceGrade i

theorem dilation_coefficient (x : Fock R) (I : Finset (ℕ ⊕ₗ ℕ)) :
    (colourBasis (LaurentPolynomial R)).repr (dilation R x) I =
      LaurentPolynomial.C ((colourBasis R).repr x I) *
        LaurentPolynomial.T (R := R) (exteriorWeight balanceGrade I) :=
  dilationBy_coefficient R balanceGrade x I

theorem shifted_dilation_generator (i : ℕ ⊕ₗ ℕ) (a : ℤ) (c : R) :
    LaurentPolynomial.T (R := R) (-a) •
        dilation R (c • ExteriorAlgebra.ι R (colourParticles R i)) =
      (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (balanceGrade i - a)) •
        ExteriorAlgebra.ι (LaurentPolynomial R) (colourParticles (LaurentPolynomial R) i) := by
  rw [map_smul, dilation_colour_generator]
  have htower (u : LaurentPolynomial R) (z : Fock (LaurentPolynomial R)) :
      c • (u • z) = (LaurentPolynomial.C c * u) • z := by
    have hc : c • u = LaurentPolynomial.C c * u := by
      rw [Algebra.smul_def, LaurentPolynomial.C_eq_algebraMap]
    calc
      _ = (c • u) • z := (smul_assoc c u z).symm
      _ = _ := by rw [hc]
  rw [htower, smul_smul]
  have hs : LaurentPolynomial.T (R := R) (-a) *
      (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (balanceGrade i)) =
      LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (balanceGrade i - a) := by
    calc
      _ = LaurentPolynomial.C c *
          (LaurentPolynomial.T (R := R) (-a) * LaurentPolynomial.T (R := R) (balanceGrade i)) := by ring
      _ = _ := by rw [← LaurentPolynomial.T_add]; congr 2; omega
  rw [hs]

theorem shifted_dilation_left (k : ℕ) (a : ℤ) (c : R) :
    LaurentPolynomial.T (R := R) (-a) • dilation R (c • TwoColour.left R k) =
      (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (2 * (k : ℤ) + 1 - a)) •
        TwoColour.left (LaurentPolynomial R) k := by
  simpa [colourParticles, balanceGrade, leftGrade, rightGrade,
    Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.left, Fock.generator] using
      shifted_dilation_generator R (toLex (Sum.inl k)) a c

theorem shifted_dilation_right (k : ℕ) (a : ℤ) (c : R) :
    LaurentPolynomial.T (R := R) (-a) • dilation R (c • TwoColour.right R k) =
      (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (-(2 * (k : ℤ) + 1) - a)) •
        TwoColour.right (LaurentPolynomial R) k := by
  simpa [colourParticles, balanceGrade, leftGrade, rightGrade,
    Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.right, Fock.generator] using
      shifted_dilation_generator R (toLex (Sum.inr k)) a c

theorem dilation_left (k : ℕ) :
    dilation R (TwoColour.left R k) =
      LaurentPolynomial.T (R := R) (2 * (k : ℤ) + 1) • TwoColour.left (LaurentPolynomial R) k := by
  simpa using shifted_dilation_left R k 0 1

theorem dilation_right (k : ℕ) :
    dilation R (TwoColour.right R k) =
      LaurentPolynomial.T (R := R) (-(2 * (k : ℤ) + 1)) • TwoColour.right (LaurentPolynomial R) k := by
  simpa using shifted_dilation_right R k 0 1

theorem dilation_kernel (L : ℕ) :
    dilation R (TwoColour.kernel R L) = TwoColour.kernel (LaurentPolynomial R) L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [TwoColour.kernel_succ, map_mul, ih, TwoColour.kernel_succ]
    congr 1
    simp only [TwoColour.factor, map_add, map_one, map_mul, dilation_left, dilation_right,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← LaurentPolynomial.T_add,
      neg_add_cancel, LaurentPolynomial.T_zero, one_smul]

noncomputable def plainSymbol (L m : ℕ) : Fock R :=
  ExteriorAlgebra.ι R (TwoColour.leftVector R L (fun k => (positiveCoefficient m k : R))) +
    ExteriorAlgebra.ι R (TwoColour.rightVector R L (fun k => (negativeCoefficient m k : R)))

theorem scaledSymbol_eq_dilation (L m : ℕ) :
    scaledSymbol R L m = LaurentPolynomial.T (R := R) (-(2 * (m : ℤ) + 1)) •
      dilation R (plainSymbol R L m) := by
  unfold scaledSymbol plainSymbol
  simp only [TwoColour.createVector_left, TwoColour.createVector_right,
    map_add, map_sum, smul_add, Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have he : 2 * ((k : ℤ) - m) = 2 * (k : ℤ) + 1 - (2 * (m : ℤ) + 1) := by ring
    simpa only [scaledPositive, he] using
      (shifted_dilation_left R k (2 * (m : ℤ) + 1) (positiveCoefficient m k : R)).symm
  · apply Finset.sum_congr rfl
    intro k hk
    have he : -2 * ((k : ℤ) + m + 1) = -(2 * (k : ℤ) + 1) - (2 * (m : ℤ) + 1) := by ring
    simpa only [scaledNegative, he] using
      (shifted_dilation_right R k (2 * (m : ℤ) + 1) (negativeCoefficient m k : R)).symm

def wordWeight (A : List ℕ) : ℤ := (A.map fun m : ℕ => 2 * (m : ℤ) + 1).sum

@[simp] theorem wordWeight_cons (m : ℕ) (A : List ℕ) :
    wordWeight (m :: A) = 2 * (m : ℤ) + 1 + wordWeight A := rfl

theorem scaledProduct_eq_dilation (L : ℕ) (A : List ℕ) :
    (A.map (scaledSymbol R L)).prod = LaurentPolynomial.T (R := R) (-wordWeight A) •
      dilation R (A.map (plainSymbol R L)).prod := by
  induction A with
  | nil => simp [wordWeight]
  | cons m A ih =>
    simp only [List.map_cons, List.prod_cons, scaledSymbol_eq_dilation, ih, map_mul,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← LaurentPolynomial.T_add,
      wordWeight_cons]
    congr 2
    ring

theorem scaledKernelWord_eq_dilation (L : ℕ) (A : List ℕ) :
    (A.map (scaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L =
      LaurentPolynomial.T (R := R) (-wordWeight A) •
        dilation R ((A.map (plainSymbol R L)).prod * TwoColour.kernel R L) := by
  rw [scaledProduct_eq_dilation, smul_mul_assoc, map_mul, dilation_kernel]

theorem balanceGrade_colourIndex (I J : Finset ℕ) :
    exteriorWeight balanceGrade (colourIndex I J) =
      (doubledEnergy I : ℤ) - (doubledEnergy J : ℤ) := by
  simp only [exteriorWeight, balanceGrade, Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (exteriorWeight_left_colourIndex I J)
    (exteriorWeight_right_colourIndex I J)

theorem scaledKernelWord_coefficient (L : ℕ) (A : List ℕ) (I J : Finset ℕ) :
    (colourBasis (LaurentPolynomial R)).repr
        ((A.map (scaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J) =
      LaurentPolynomial.C
          ((colourBasis R).repr ((A.map (plainSymbol R L)).prod * TwoColour.kernel R L)
            (colourIndex I J)) *
        LaurentPolynomial.T (R := R) ((doubledEnergy I : ℤ) - doubledEnergy J - wordWeight A) := by
  rw [scaledKernelWord_eq_dilation, map_smul, Finsupp.smul_apply, smul_eq_mul,
    dilation_coefficient, balanceGrade_colourIndex]
  calc
    _ = LaurentPolynomial.C _ *
        (LaurentPolynomial.T (R := R) (-wordWeight A) *
          LaurentPolynomial.T (R := R) ((doubledEnergy I : ℤ) - doubledEnergy J)) := by ring
    _ = _ := by rw [← LaurentPolynomial.T_add]; congr 2; omega

noncomputable abbrev constantEmbedding := dilationBy R (fun _ => 0)

theorem constantEmbedding_coefficient (x : Fock R) (I : Finset (ℕ ⊕ₗ ℕ)) :
    (colourBasis (LaurentPolynomial R)).repr (constantEmbedding R x) I =
      LaurentPolynomial.C ((colourBasis R).repr x I) := by
  simpa only [exteriorWeight, Finset.sum_const_zero, LaurentPolynomial.T_zero, mul_one] using
    dilationBy_coefficient R (fun _ => 0) x I

theorem constantEmbedding_left (k : ℕ) :
    constantEmbedding R (TwoColour.left R k) = TwoColour.left (LaurentPolynomial R) k := by
  simpa [colourParticles, Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.left, Fock.generator] using
      dilationBy_colour_generator R (fun _ => 0) (toLex (Sum.inl k))

theorem constantEmbedding_right (k : ℕ) :
    constantEmbedding R (TwoColour.right R k) = TwoColour.right (LaurentPolynomial R) k := by
  simpa [colourParticles, Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.right, Fock.generator] using
      dilationBy_colour_generator R (fun _ => 0) (toLex (Sum.inr k))

theorem constantEmbedding_kernel (L : ℕ) :
    constantEmbedding R (TwoColour.kernel R L) = TwoColour.kernel (LaurentPolynomial R) L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [TwoColour.kernel_succ, map_mul, ih, TwoColour.kernel_succ]
    simp only [TwoColour.factor, map_add, map_one, map_mul,
      constantEmbedding_left, constantEmbedding_right]

theorem constantEmbedding_plainSymbol (L m : ℕ) :
    constantEmbedding R (plainSymbol R L m) = unscaledSymbol R L m := by
  have hc (c : R) (z : Fock (LaurentPolynomial R)) :
      LaurentPolynomial.C c • z = c • z := by
    simpa only [LaurentPolynomial.C_eq_algebraMap] using
      IsScalarTower.algebraMap_smul (LaurentPolynomial R) c z
  simp only [plainSymbol, unscaledSymbol, TwoColour.createVector_left,
    TwoColour.createVector_right, map_add, map_sum, map_smul,
    constantEmbedding_left, constantEmbedding_right, hc]

theorem constantKernelWord_coefficient (L : ℕ) (A : List ℕ) (I J : Finset ℕ) :
    (colourBasis (LaurentPolynomial R)).repr
        ((A.map (unscaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J) =
      LaurentPolynomial.C
        ((colourBasis R).repr ((A.map (plainSymbol R L)).prod * TwoColour.kernel R L)
          (colourIndex I J)) := by
  have he : (A.map (unscaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L =
      constantEmbedding R ((A.map (plainSymbol R L)).prod * TwoColour.kernel R L) := by
    simp only [map_mul, map_list_prod, List.map_map, Function.comp_def,
      constantEmbedding_plainSymbol, constantEmbedding_kernel]
  rw [he, constantEmbedding_coefficient]

theorem plainProduct_kernel (L : ℕ) (A : Index L) :
    kernel R L (Pi.single A 1) =
      (A.val.sort.map (plainSymbol R L)).prod * TwoColour.kernel R L := by
  rw [kernel, realize_single, one_smul, substitution_basis]
  congr 1
  unfold TwoColour.colouredProduct sourceWord
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro m hm
  rfl

theorem wordWeight_eq_natSum (A : List ℕ) :
    wordWeight A = ((A.map fun m : ℕ => 2 * m + 1).sum : ℤ) := by
  induction A with
  | nil => simp [wordWeight]
  | cons m A ih =>
    simp only [wordWeight_cons, List.map_cons, List.sum_cons, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ih]

theorem wordWeight_sort (I : Finset ℕ) : wordWeight I.sort = (doubledEnergy I : ℤ) := by
  rw [wordWeight_eq_natSum]
  apply congrArg (fun n : ℕ => (n : ℤ))
  simpa only [Finset.sort_toFinset, doubledEnergy] using
    (List.sum_toFinset (fun m : ℕ => 2 * m + 1) (I.sort_nodup (· ≤ ·))).symm

noncomputable def scaledMatrix (L : ℕ) (A : Index L) :
    Matrix (Index L) (Index L) (LaurentPolynomial R) :=
  fun I J => (dualSign J.val : LaurentPolynomial R) *
    (colourBasis (LaurentPolynomial R)).repr
      ((A.val.sort.map (scaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
      (colourIndex I.val J.val)

theorem scaledMatrix_eq_monomial (L : ℕ) (A I J : Index L) :
    scaledMatrix R L A I J =
      LaurentPolynomial.C (matrix R L (Pi.single A 1) I J) *
        LaurentPolynomial.T (R := R)
          ((doubledEnergy I.val : ℤ) - doubledEnergy J.val - doubledEnergy A.val) := by
  rw [scaledMatrix, scaledKernelWord_coefficient, wordWeight_sort, ← plainProduct_kernel]
  simp only [matrix, map_mul, map_intCast, mul_assoc]

theorem unscaledMatrix_eq_constant (L : ℕ) (A I J : Index L) :
    (dualSign J.val : LaurentPolynomial R) *
        (colourBasis (LaurentPolynomial R)).repr
          ((A.val.sort.map (unscaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
          (colourIndex I.val J.val) =
      LaurentPolynomial.C (matrix R L (Pi.single A 1) I J) := by
  rw [constantKernelWord_coefficient, ← plainProduct_kernel]
  simp only [matrix, map_mul, map_intCast]

end Lemmata.FockCircuits.FiniteIdentity
end

-- ORIGINAL MODULE Lemmata.FockCircuits.Duality
section


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

open scoped BigOperators

noncomputable def rightParticle : OneParticle R →ₗ[R] OneParticle R :=
  Finsupp.linearCombination R fun n : ℕ =>
    if n % 2 = 1 then Finsupp.single (n / 2) (1 : R) else 0

noncomputable def rightProjection : Fock R →ₐ[R] Fock R :=
  ExteriorAlgebra.map (rightParticle R)

@[simp] theorem rightProjection_left (i : ℕ) :
    rightProjection R (TwoColour.left R i) = 0 := by
  have hm : (2 * i) % 2 ≠ 1 := by omega
  simp [rightProjection, TwoColour.left, Fock.generator, rightParticle]

@[simp] theorem rightProjection_right (i : ℕ) :
    rightProjection R (TwoColour.right R i) = Fock.generator R i := by
  have hm : (2 * i + 1) % 2 = 1 := by omega
  have hd : (2 * i + 1) / 2 = i := by omega
  simp [rightProjection, TwoColour.right, Fock.generator, rightParticle, hm, hd]

theorem rightProjection_left_word (I : Finset ℕ) :
    rightProjection R (colourBasis R (colourIndex I ∅)) = if I = ∅ then 1 else 0 := by
  rw [colourBasis_left_word, map_list_prod, List.map_map]
  cases h : I.sort with
  | nil =>
    have hI : I = ∅ := by
      have hs := congrArg List.toFinset h
      simpa using hs
    simp [hI]
  | cons i rest =>
    have hI : I ≠ ∅ := by
      intro hI
      subst I
      simp at h
    simp [hI, Function.comp_def]

theorem rightProjection_right_word (I : Finset ℕ) :
    rightProjection R (colourBasis R (colourIndex ∅ I)) = Fock.basis R I := by
  rw [colourBasis_right_word, map_list_prod, List.map_map]
  simp only [Function.comp_def, rightProjection_right]
  exact (Fock.basis_eq_sorted_prod R I).symm

theorem rightProjection_colourBasis (I J : Finset ℕ) :
    rightProjection R (colourBasis R (colourIndex I J)) =
      if I = ∅ then Fock.basis R J else 0 := by
  have hm (x y : Fock R) : rightProjection R (x * y) =
      rightProjection R x * rightProjection R y := (rightProjection R).map_mul x y
  rw [← colourBasis_split, hm, rightProjection_left_word, rightProjection_right_word]
  split_ifs <;> simp

theorem colourIndex_surjective (K : Finset (ℕ ⊕ₗ ℕ)) :
    ∃ I J : Finset ℕ, colourIndex I J = K := by
  classical
  let S : Finset (ℕ ⊕ ℕ) := K.image ofLex
  refine ⟨S.toLeft, S.toRight, ?_⟩
  ext z
  cases h : ofLex z with
  | inl i =>
    have hz : z = toLex (Sum.inl i) := by
      simpa only [toLex_ofLex] using congrArg toLex h
    rw [hz]
    simp [colourIndex, S]
  | inr j =>
    have hz : z = toLex (Sum.inr j) := by
      simpa only [toLex_ofLex] using congrArg toLex h
    rw [hz]
    simp [colourIndex, S]

theorem rightProjection_coefficient (x : Fock R) (J : Finset ℕ) :
    (Fock.basis R).repr (rightProjection R x) J =
      (colourBasis R).repr x (colourIndex ∅ J) := by
  classical
  let F : Fock R →ₗ[R] R :=
    (Finsupp.lapply J).comp ((Fock.basis R).repr.toLinearMap.comp (rightProjection R).toLinearMap)
  let G : Fock R →ₗ[R] R :=
    (Finsupp.lapply (colourIndex ∅ J)).comp (colourBasis R).repr.toLinearMap
  have h : F = G := by
    apply (colourBasis R).ext
    intro K
    obtain ⟨I, T, rfl⟩ := colourIndex_surjective K
    by_cases hI : I = ∅ <;>
      simp [F, G, hI, rightProjection_colourBasis, Finsupp.single_apply,
        colourIndex_eq_iff, eq_comm]
  simpa [F, G] using LinearMap.congr_fun h x

@[simp] theorem rightProjection_kernel (L : ℕ) :
    rightProjection R (TwoColour.kernel R L) = 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hm (x y : Fock R) : rightProjection R (x * y) =
        rightProjection R x * rightProjection R y := (rightProjection R).map_mul x y
    rw [TwoColour.kernel_succ, hm, ih]
    simp [TwoColour.factor]

@[simp] theorem rightParticle_leftVector (L : ℕ) (a : Fin L → R) :
    rightParticle R (TwoColour.leftVector R L a) = 0 := by
  simp [TwoColour.leftVector, rightParticle]

@[simp] theorem rightParticle_rightVector (L : ℕ) (a : Fin L → R) :
    rightParticle R (TwoColour.rightVector R L a) = finiteVector R L a := by
  have hm (i : Fin L) : (2 * (i : ℕ) + 1) % 2 = 1 := by omega
  have hd (i : Fin L) : (2 * (i : ℕ) + 1) / 2 = i := by omega
  simp [TwoColour.rightVector, rightParticle, finiteVector, hm, hd]

noncomputable def positiveMap (L : ℕ) : OneParticle R →ₗ[R] OneParticle R :=
  Finsupp.linearCombination R fun m : ℕ =>
    finiteVector R L (fun k => (positiveCoefficient m k : R))

theorem rightParticle_positiveLeft (L : ℕ) :
    (rightParticle R).comp (positiveLeft R L) = 0 := by
  apply (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ext
  intro m
  simp [positiveLeft]

theorem rightParticle_positiveRight (L : ℕ) :
    (rightParticle R).comp (positiveRight R L) = positiveMap R L := by
  apply (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ext
  intro m
  simp [positiveRight, positiveMap]

theorem rightParticle_substitution (L : ℕ) :
    (rightParticle R).comp (substitution R L) =
      (positiveMap R L).comp (Fock.pascal R).toLinearMap := by
  rw [substitution_eq, LinearMap.comp_add, ← LinearMap.comp_assoc,
    rightParticle_positiveLeft, rightParticle_positiveRight, zero_add]

theorem positiveMap_single {L m : ℕ} (hm : m < L) :
    positiveMap R L (Finsupp.single m 1) =
      Fock.finitePascal R L (Finsupp.single m 1) := by
  simp only [positiveMap, Finsupp.linearCombination_single, one_smul,
    Fock.finitePascal_single, ite_eq_left hm, finiteVector, positiveCoefficient,
    Int.cast_natCast]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => (k.choose m : R) • Finsupp.single k (1 : R)) L

theorem positiveMap_basis {L : ℕ} (I : Finset ℕ) (hI : ∀ i ∈ I, i < L) :
    ExteriorAlgebra.map (positiveMap R L) (Fock.basis R I) =
      ExteriorAlgebra.map (Fock.finitePascal R L) (Fock.basis R I) := by
  simp only [Fock.basis_eq_sorted_prod, map_list_prod, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_def, Fock.generator, ExteriorAlgebra.map_apply_ι,
    positiveMap_single R (hI i (by simpa only [Finset.mem_sort] using hi))]

theorem rightProjection_kernel_state (L : ℕ) (v : State R L) :
    rightProjection R (kernel R L v) =
      ExteriorAlgebra.map (positiveMap R L) (Fock.pascalExterior R (realize R L v)) := by
  have hm (x y : Fock R) : rightProjection R (x * y) =
      rightProjection R x * rightProjection R y := (rightProjection R).map_mul x y
  rw [kernel, hm, rightProjection_kernel, mul_one]
  change ExteriorAlgebra.map (rightParticle R)
      (ExteriorAlgebra.map (substitution R L) (realize R L v)) = _
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, rightParticle_substitution,
    ← ExteriorAlgebra.map_comp_map]
  rfl

theorem finiteProjection_energy {L E : ℕ} (hEL : E ≤ 2 * L) :
    (finiteProjection R L).comp (Fock.energyProjection R E) =
      Fock.energyProjection R E := by
  apply (Fock.basis R).ext
  intro I
  by_cases hI : doubledEnergy I ≤ E
  · have hIL : I ⊆ Finset.range L := by
      intro i hi
      have hb := Finset.single_le_sum (f := fun j : ℕ => 2 * j + 1)
        (fun j _ => Nat.zero_le _) hi
      change 2 * i + 1 ≤ doubledEnergy I at hb
      exact Finset.mem_range.mpr (by omega)
    simp only [LinearMap.comp_apply, Fock.energyProjection_basis, ite_eq_left hI,
      finiteProjection_basis R I hIL]
  · simp [hI]

theorem finiteProjection_of_energy {L E : ℕ} (hEL : E ≤ 2 * L) (x : Fock R)
    (hx : Fock.energyProjection R E x = x) : finiteProjection R L x = x := by
  have h := LinearMap.congr_fun (finiteProjection_energy R hEL) x
  simpa only [LinearMap.comp_apply, hx] using h

noncomputable def dualState (L : ℕ) (I : Finset ℕ) : State R L :=
  fun J => (Fock.basis R).repr (Fock.pascalExteriorInverse R (Fock.basis R I)) J.val

theorem realize_dualState {L : ℕ} (I : Finset ℕ) (hI : doubledEnergy I ≤ 2 * L) :
    realize R L (dualState R L I) = Fock.pascalExteriorInverse R (Fock.basis R I) := by
  change finiteProjection R L (Fock.pascalExteriorInverse R (Fock.basis R I)) = _
  exact finiteProjection_of_energy R hI _ (Fock.pascalExteriorInverse_basis_energy R I)

theorem dualState_energy {L : ℕ} (I : Finset ℕ) (J : Index L)
    (hJ : doubledEnergy I < doubledEnergy J.val) : dualState R L I J = 0 := by
  have h := congrArg (fun x : Fock R => (Fock.basis R).repr x J.val)
    (Fock.pascalExteriorInverse_basis_energy R I)
  rw [Fock.energyProjection_coefficient, ite_eq_right (by omega)] at h
  exact h.symm

theorem dualState_parity {L : ℕ} (I : Finset ℕ) (J : Index L)
    (hI : ∀ i ∈ I, i < L)
    (hJ : doubledEnergy J.val % 2 ≠ doubledEnergy I % 2) : dualState R L I J = 0 := by
  have h := congrArg (fun x : Fock R => (Fock.basis R).repr x J.val)
    (Fock.pascalExteriorInverse_basis_parity R I hI)
  rw [Fock.parityProjection_coefficient, ite_eq_right hJ] at h
  exact h.symm

theorem dualState_supported {L : ℕ} (I : Index L) (J : Index L)
    (hJ : dualState R L I.val J ≠ 0) :
    doubledEnergy J.val ≤ doubledEnergy I.val ∧
      doubledEnergy J.val % 2 = doubledEnergy I.val % 2 := by
  constructor
  · by_contra h
    exact hJ (dualState_energy R I.val J (by omega))
  · by_contra h
    exact hJ (dualState_parity R I.val J
      (fun i hi => Finset.mem_range.mp (Finset.mem_powerset.mp I.property hi)) h)

theorem dual_kernel_coefficient {L : ℕ} (I J : Index L)
    (hI : doubledEnergy I.val ≤ 2 * L)
    (henergy : doubledEnergy I.val = doubledEnergy J.val) :
    (colourBasis R).repr (kernel R L (dualState R L I.val)) (colourIndex ∅ J.val) =
      if I = J then 1 else 0 := by
  classical
  rw [← rightProjection_coefficient, rightProjection_kernel_state,
    realize_dualState R I.val hI, Fock.pascalExterior_inverse,
    positiveMap_basis R I.val (fun i hi =>
      Finset.mem_range.mp (Finset.mem_powerset.mp I.property hi))]
  have h := congrArg (fun x : Fock R => (Fock.basis R).repr x J.val)
    (Fock.finitePascal_homogeneous_diagonal R L I.val)
  rw [Fock.energyProjection_coefficient, ite_eq_left (by omega)] at h
  simpa only [Module.Basis.repr_self_apply, Subtype.val_inj, eq_comm] using h

theorem dual_matrix_vacuum {L : ℕ} (I J : Index L)
    (hI : doubledEnergy I.val ≤ 2 * L)
    (henergy : doubledEnergy I.val = doubledEnergy J.val) :
    matrix R L (dualState R L I.val) ⟨∅, by simp⟩ J =
      if I = J then (dualSign J.val : R) else 0 := by
  rw [matrix, dual_kernel_coefficient R I J hI henergy]
  split_ifs <;> simp

theorem dual_matrix_normalized {L : ℕ} (I J : Index L)
    (hI : doubledEnergy I.val ≤ 2 * L)
    (henergy : doubledEnergy I.val = doubledEnergy J.val) :
    (dualSign J.val : R) * matrix R L (dualState R L I.val) ⟨∅, by simp⟩ J =
      if I = J then 1 else 0 := by
  rw [dual_matrix_vacuum R I J hI henergy]
  split_ifs
  · simpa only [Int.cast_mul, Int.cast_one] using
      congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self J.val)
  · simp

theorem exists_dual_family (H L n : ℕ) (hH : 0 < H) (hHL : H ≤ L)
    (hcapacity : 2 * H * n ≤ stateCount H - 1) :
    ∃ (W : ℕ) (B : Fin n → Index L),
      0 < W ∧ W ≤ 2 * H ∧ Function.Injective B ∧
      (∀ i, doubledEnergy (B i).val = W) ∧
      (∀ i j, (dualSign (B j).val : R) *
        matrix R L (dualState R L (B i).val) ⟨∅, by simp⟩ (B j) =
          if i = j then 1 else 0) := by
  classical
  obtain ⟨W, S, hW, hWH, hcard, hS⟩ := exists_homogeneous_family H n hH hcapacity
  let e : Fin n ≃ S := (Finset.equivFinOfCardEq hcard).symm
  have hSL (I : S) : I.val ⊆ Finset.range L := by
    intro i hi
    have henergy := hS I.val I.property
    have hb := Finset.single_le_sum (f := fun j : ℕ => 2 * j + 1)
      (fun j _ => Nat.zero_le _) hi
    change 2 * i + 1 ≤ doubledEnergy I.val at hb
    exact Finset.mem_range.mpr (by omega)
  let B : Fin n → Index L := fun i => ⟨(e i).val, Finset.mem_powerset.mpr (hSL (e i))⟩
  have hB : Function.Injective B := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun x : Index L => x.val) hij
  have hBW (i : Fin n) : doubledEnergy (B i).val = W := hS (e i).val (e i).property
  refine ⟨W, B, hW, hWH, hB, hBW, ?_⟩
  intro i j
  rw [dual_matrix_normalized R (B i) (B j) (by rw [hBW]; omega) (by rw [hBW, hBW])]
  simp only [hB.eq_iff]

end Lemmata.FockCircuits.FiniteIdentity
end

-- ORIGINAL MODULE Lemmata.FockCircuits.SignedKernel
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

abbrev SourceIndex := ℕ ⊕ ℕ

def derivative (i : SourceIndex) : ℕ := Sum.elim id id i

def leftSourceWeight (i : SourceIndex) : ℕ :=
  match i with
  | Sum.inl m => 2 * m + 1
  | Sum.inr _ => 0

def rightSourceWeight (i : SourceIndex) : ℕ :=
  match i with
  | Sum.inl _ => 0
  | Sum.inr m => 2 * m + 1

def sourceEnergy (A : List ℕ) : ℕ := Matching.weight id A

@[simp] theorem sourceEnergy_nil : sourceEnergy [] = 0 := rfl

@[simp] theorem sourceEnergy_cons (m : ℕ) (A : List ℕ) :
    sourceEnergy (m :: A) = 2 * m + 1 + sourceEnergy A := rfl

def IsCrossPair (p : SourceIndex × SourceIndex) : Prop :=
  (∃ m n, p = (Sum.inl m, Sum.inr n)) ∨ (∃ m n, p = (Sum.inr n, Sum.inl m))

def orientPair (p : SourceIndex × SourceIndex) : ℕ × ℕ :=
  match p.1, p.2 with
  | Sum.inr n, Sum.inl m => (m, n)
  | i, j => (derivative i, derivative j)

def orientedPairs (t : Matching.Term SourceIndex) : List (ℕ × ℕ) := t.pairs.map orientPair

theorem orientPair_pole (p : SourceIndex × SourceIndex) :
    (orientPair p).1 + (orientPair p).2 + 1 = derivative p.1 + derivative p.2 + 1 := by
  rcases p with ⟨i, j⟩
  cases i <;> cases j <;> simp [orientPair, derivative, Nat.add_comm]

theorem orientPair_left (p : SourceIndex × SourceIndex) (hp : IsCrossPair p) :
    2 * (orientPair p).1 + 1 = leftSourceWeight p.1 + leftSourceWeight p.2 := by
  rcases hp with ⟨m, n, rfl⟩ | ⟨m, n, rfl⟩ <;>
    simp [orientPair, derivative, leftSourceWeight]

theorem orientPair_right (p : SourceIndex × SourceIndex) (hp : IsCrossPair p) :
    2 * (orientPair p).2 + 1 = rightSourceWeight p.1 + rightSourceWeight p.2 := by
  rcases hp with ⟨m, n, rfl⟩ | ⟨m, n, rfl⟩ <;>
    simp [orientPair, derivative, rightSourceWeight]

theorem orientedPairs_pole (t : Matching.Term SourceIndex) :
    poleSum (orientedPairs t) = Matching.pole derivative t := by
  simp only [poleSum, orientedPairs, Matching.pole, List.map_map, Function.comp_def,
    orientPair_pole]

theorem orientedPairs_left (t : Matching.Term SourceIndex)
    (ht : ∀ p ∈ t.pairs, IsCrossPair p) :
    pairedLeftWeight (orientedPairs t) =
      (t.pairs.map fun p => leftSourceWeight p.1 + leftSourceWeight p.2).sum := by
  simp only [pairedLeftWeight, orientedPairs, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun p hp => orientPair_left p (ht p hp)

theorem orientedPairs_right (t : Matching.Term SourceIndex)
    (ht : ∀ p ∈ t.pairs, IsCrossPair p) :
    pairedRightWeight (orientedPairs t) =
      (t.pairs.map fun p => rightSourceWeight p.1 + rightSourceWeight p.2).sum := by
  simp only [pairedRightWeight, orientedPairs, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun p hp => orientPair_right p (ht p hp)

theorem forward_pairs_cross {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    ∀ p ∈ t.pairs, IsCrossPair p := by
  intro p hp
  have hs := Matching.pair_mem_sources ht hp
  obtain ⟨m, hm, he⟩ := List.mem_map.mp hs.1
  obtain ⟨n, hn, hf⟩ := List.mem_map.mp hs.2
  left
  refine ⟨m, n, ?_⟩
  exact Prod.ext he.symm hf.symm

theorem reverse_pairs_cross {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    ∀ p ∈ t.pairs, IsCrossPair p := by
  intro p hp
  have hs := Matching.pair_mem_sources ht hp
  obtain ⟨n, hn, he⟩ := List.mem_map.mp hs.1
  obtain ⟨m, hm, hf⟩ := List.mem_map.mp hs.2
  right
  refine ⟨m, n, ?_⟩
  exact Prod.ext he.symm hf.symm

theorem forward_left_conservation {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    (t.remaining.map leftSourceWeight).sum + pairedLeftWeight (orientedPairs t) = sourceEnergy A := by
  have h := Matching.term_weight_conservation leftSourceWeight ht
  rw [← orientedPairs_left t (forward_pairs_cross ht)] at h
  simpa [sourceEnergy, Matching.weight, List.map_map, Function.comp_def, leftSourceWeight] using h

theorem forward_right_conservation {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    (t.remaining.map rightSourceWeight).sum + pairedRightWeight (orientedPairs t) = sourceEnergy B := by
  have h := Matching.term_weight_conservation rightSourceWeight ht
  rw [← orientedPairs_right t (forward_pairs_cross ht)] at h
  simpa [sourceEnergy, Matching.weight, List.map_map, Function.comp_def, rightSourceWeight] using h

theorem reverse_left_conservation {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    (t.remaining.map leftSourceWeight).sum + pairedLeftWeight (orientedPairs t) = sourceEnergy A := by
  have h := Matching.term_weight_conservation leftSourceWeight ht
  rw [← orientedPairs_left t (reverse_pairs_cross ht)] at h
  simpa [sourceEnergy, Matching.weight, List.map_map, Function.comp_def, leftSourceWeight] using h

theorem reverse_right_conservation {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    (t.remaining.map rightSourceWeight).sum + pairedRightWeight (orientedPairs t) = sourceEnergy B := by
  have h := Matching.term_weight_conservation rightSourceWeight ht
  rw [← orientedPairs_right t (reverse_pairs_cross ht)] at h
  simpa [sourceEnergy, Matching.weight, List.map_map, Function.comp_def, rightSourceWeight] using h

theorem sourceWeight_sum (A : List SourceIndex) :
    (A.map sourceWeight).sum = ((A.map leftSourceWeight).sum : ℤ) := by
  induction A with
  | nil => simp
  | cons i A ih =>
    cases i <;> simp [sourceWeight, leftSourceWeight, ih, Nat.cast_add,
      Nat.cast_mul, Nat.cast_one]

theorem forward_unmatched_weight {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    (t.remaining.map sourceWeight).sum =
      ((sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ) : ℤ) := by
  rw [sourceWeight_sum]
  have h := forward_left_conservation ht
  have he : (t.remaining.map leftSourceWeight).sum =
      sourceEnergy A - pairedLeftWeight (orientedPairs t) := by omega
  rw [he]

theorem reverse_unmatched_weight {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    (t.remaining.map sourceWeight).sum =
      ((sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ) : ℤ) := by
  rw [sourceWeight_sum]
  have h := reverse_left_conservation ht
  have he : (t.remaining.map leftSourceWeight).sum =
      sourceEnergy A - pairedLeftWeight (orientedPairs t) := by omega
  rw [he]

theorem sourceEnergy_mod_two (A : List ℕ) : sourceEnergy A % 2 = A.length % 2 := by
  induction A with
  | nil => simp
  | cons m A ih =>
    rw [sourceEnergy_cons, List.length_cons]
    omega

theorem weight_derivative_left (A : List ℕ) :
    Matching.weight derivative (A.map Sum.inl) = sourceEnergy A := by
  simp [Matching.weight, sourceEnergy, List.map_map, Function.comp_def, derivative]

theorem weight_derivative_right (A : List ℕ) :
    Matching.weight derivative (A.map Sum.inr) = sourceEnergy A := by
  simp [Matching.weight, sourceEnergy, List.map_map, Function.comp_def, derivative]

theorem forward_partial_pole {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr))
    (hne : t.remaining ≠ []) (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    poleSum (orientedPairs t) ≤ d := by
  have hparity : Even ((A.map (Sum.inl : ℕ → SourceIndex)).length +
      (B.map (Sum.inr : ℕ → SourceIndex)).length) := by
    rw [Nat.even_iff]
    simp only [List.length_map]
    have hA := sourceEnergy_mod_two A
    have hB := sourceEnergy_mod_two B
    omega
  have h := Matching.incomplete_pole_bound derivative ht hparity hne
  rw [weight_derivative_left, weight_derivative_right, ← orientedPairs_pole] at h
  omega

theorem reverse_partial_pole {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl))
    (hne : t.remaining ≠ []) (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    poleSum (orientedPairs t) ≤ d := by
  have hparity : Even ((B.map (Sum.inr : ℕ → SourceIndex)).length +
      (A.map (Sum.inl : ℕ → SourceIndex)).length) := by
    rw [Nat.even_iff]
    simp only [List.length_map]
    have hA := sourceEnergy_mod_two A
    have hB := sourceEnergy_mod_two B
    omega
  have h := Matching.incomplete_pole_bound derivative ht hparity hne
  rw [weight_derivative_right, weight_derivative_left, ← orientedPairs_pole] at h
  omega

theorem forward_full_pole {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr))
    (hempty : t.remaining = []) (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    poleSum (orientedPairs t) = d + 1 := by
  have h := Matching.term_energy derivative ht
  rw [hempty, Matching.weight_nil, weight_derivative_left, weight_derivative_right,
    ← orientedPairs_pole] at h
  omega

theorem reverse_full_pole {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl))
    (hempty : t.remaining = []) (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    poleSum (orientedPairs t) = d + 1 := by
  have h := Matching.term_energy derivative ht
  rw [hempty, Matching.weight_nil, weight_derivative_right, weight_derivative_left,
    ← orientedPairs_pole] at h
  omega

variable (R : Type*) [CommRing R]

noncomputable def normalCoefficient (L : ℕ) (A : List SourceIndex) (I J : Finset ℕ) :
    LaurentPolynomial R :=
  (colourBasis (LaurentPolynomial R)).repr
    (Fock.normalList (LaurentPolynomial R)
      (TwoColour.colouredList (LaurentPolynomial R) L (A.map (sourceCoefficients R L)))
      (TwoColour.kernel (LaurentPolynomial R) L)) (colourIndex I J)

theorem forward_partial_coefficient_bounds (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr))
    (I J : Finset ℕ) (hIJ : doubledEnergy I = doubledEnergy J) :
    UpperBound R (normalCoefficient R L t.remaining I J)
        ((doubledEnergy I : ℤ) -
          (sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ)) ∧
      LowerBound R (normalCoefficient R L t.remaining I J)
        (-(doubledEnergy I : ℤ) -
          (sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ)) := by
  have h := normal_remainder_coefficient_bounds R L t.remaining I J
  dsimp only at h
  rw [forward_unmatched_weight ht, ← hIJ] at h
  exact h

theorem reverse_partial_coefficient_bounds (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl))
    (I J : Finset ℕ) (hIJ : doubledEnergy I = doubledEnergy J) :
    UpperBound R (normalCoefficient R L t.remaining I J)
        ((doubledEnergy I : ℤ) -
          (sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ)) ∧
      LowerBound R (normalCoefficient R L t.remaining I J)
        (-(doubledEnergy I : ℤ) -
          (sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ)) := by
  have h := normal_remainder_coefficient_bounds R L t.remaining I J
  dsimp only at h
  rw [reverse_unmatched_weight ht, ← hIJ] at h
  exact h

theorem coordinateDual_leftVectors (L : ℕ) (a b : Fin L → R) :
    Fock.coordinateDual R (TwoColour.leftVector R L a) (TwoColour.leftVector R L b) =
      ∑ i, a i * b i := by
  change Fock.coordinateDual R (∑ i : Fin L, a i • Finsupp.single (2 * (i : ℕ)) (1 : R))
    (TwoColour.leftVector R L b) = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Fock.coordinateDual_single, one_mul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← leftParticle_finiteVector, leftParticle_even, finiteVector_apply]

noncomputable def normalSource (L : ℕ) (i : SourceIndex) :
    OneParticle (LaurentPolynomial R) × OneParticle (LaurentPolynomial R) :=
  (TwoColour.leftVector (LaurentPolynomial R) L (sourceCoefficients R L i).1,
    TwoColour.leftVector (LaurentPolynomial R) L (sourceCoefficients R L i).2)

theorem normalSource_forward (L m n : ℕ) :
    Fock.coordinateDual (LaurentPolynomial R) (normalSource R L (Sum.inl m)).2
        (normalSource R L (Sum.inr n)).1 = forwardTail R 0 L m n := by
  rw [normalSource, normalSource, coordinateDual_leftVectors]
  change (∑ k : Fin L, scaledNegative R m k *
      LaurentPolynomial.C (positiveCoefficient n k : R)) = forwardTail R 0 L m n
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => scaledNegative R m k * LaurentPolynomial.C (positiveCoefficient n k : R)) L]
  simp only [forwardTail, Nat.Ico_zero_eq_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [scaledNegative, forwardMonomial, Int.cast_mul, map_mul]
  ring

theorem normalSource_reverse (L m n : ℕ) :
    Fock.coordinateDual (LaurentPolynomial R) (normalSource R L (Sum.inr n)).2
        (normalSource R L (Sum.inl m)).1 = reverseTail R 0 L m n := by
  rw [normalSource, normalSource, coordinateDual_leftVectors]
  change (∑ k : Fin L, LaurentPolynomial.C (negativeCoefficient n k : R) *
      scaledPositive R m k) = reverseTail R 0 L m n
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => LaurentPolynomial.C (negativeCoefficient n k : R) * scaledPositive R m k) L]
  simp only [reverseTail, Nat.Ico_zero_eq_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [scaledPositive, reverseMonomial, Int.cast_mul, map_mul]
  ring

theorem normalSource_list (L : ℕ) (A : List SourceIndex) :
    A.map (normalSource R L) =
      TwoColour.colouredList (LaurentPolynomial R) L (A.map (sourceCoefficients R L)) := by
  simp only [TwoColour.colouredList, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro i hi
  rfl

theorem forward_matching_coefficient (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    Matching.coefficient (LaurentPolynomial R)
        (fun i j => Fock.coordinateDual (LaurentPolynomial R)
          (normalSource R L i).2 (normalSource R L j).1) t =
      LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => forwardTail R 0 L p.1 p.2).prod := by
  unfold Matching.coefficient
  have hs : (t.sign : LaurentPolynomial R) = LaurentPolynomial.C (t.sign : R) := by simp
  rw [hs]
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨m, hm, hi⟩ := List.mem_map.mp h.1
  obtain ⟨n, hn, hj⟩ := List.mem_map.mp h.2
  simp only [Function.comp_apply]
  have hp' : p = (Sum.inl m, Sum.inr n) := Prod.ext hi.symm hj.symm
  rw [hp']
  simpa [orientPair, derivative] using normalSource_forward R L m n

theorem reverse_matching_coefficient (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    Matching.coefficient (LaurentPolynomial R)
        (fun i j => Fock.coordinateDual (LaurentPolynomial R)
          (normalSource R L i).2 (normalSource R L j).1) t =
      LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => reverseTail R 0 L p.1 p.2).prod := by
  unfold Matching.coefficient
  have hs : (t.sign : LaurentPolynomial R) = LaurentPolynomial.C (t.sign : R) := by simp
  rw [hs]
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨n, hn, hi⟩ := List.mem_map.mp h.1
  obtain ⟨m, hm, hj⟩ := List.mem_map.mp h.2
  simp only [Function.comp_apply]
  have hp' : p = (Sum.inr n, Sum.inl m) := Prod.ext hi.symm hj.symm
  rw [hp']
  simpa [orientPair, derivative] using normalSource_reverse R L m n

theorem forward_term_replacement (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) (hne : t.remaining ≠ [])
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        ((orientedPairs t).map fun p => forwardTail R 0 L p.1 p.2).prod *
        normalCoefficient R L t.remaining I J).coeff 0 =
      ((LaurentPolynomial.T (R := R) 2 - 1) ^ (d - poleSum (orientedPairs t)) *
        ((orientedPairs t).map (pairConstant R)).prod *
        normalCoefficient R L t.remaining I J).coeff 0) := by
  have hleft := forward_left_conservation ht
  have hright := forward_right_conservation ht
  have hv := forward_partial_coefficient_bounds R L ht I J hIJ
  exact (cutoff_partial_replacements R L (doubledEnergy I) (sourceEnergy B)
    (sourceEnergy A) d (orientedPairs t) (forward_partial_pole ht hne d hdegree)
    (by omega) (by omega) (by omega) hw hcut _ hv.1 hv.2).1

theorem reverse_term_replacement (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) (hne : t.remaining ≠ [])
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        ((orientedPairs t).map fun p => reverseTail R 0 L p.1 p.2).prod *
        normalCoefficient R L t.remaining I J).coeff 0 =
      ((LaurentPolynomial.T (R := R) 2 - 1) ^ (d - poleSum (orientedPairs t)) *
        ((orientedPairs t).map fun p => -pairConstant R p).prod *
        normalCoefficient R L t.remaining I J).coeff 0) := by
  have hleft := reverse_left_conservation ht
  have hright := reverse_right_conservation ht
  have hv := reverse_partial_coefficient_bounds R L ht I J hIJ
  exact (cutoff_partial_replacements R L (doubledEnergy I) (sourceEnergy B)
    (sourceEnergy A) d (orientedPairs t) (reverse_partial_pole ht hne d hdegree)
    (by omega) (by omega) (by omega) hw hcut _ hv.1 hv.2).2

theorem matrix_single_vacuum (L : ℕ) (A B : Index L) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B =
      Fock.augmentation R
        (Fock.normalList R (plainList R L (sourceWord R L A)) (Fock.basis R B.val)) := by
  rw [matrix_single_eq_normalList, one_mul, Fock.augmentation_eq_basis_empty]

theorem constantTerm_C_mul (c : R) (p : LaurentPolynomial R) :
    (LaurentPolynomial.C c * p).coeff 0 = c * p.coeff 0 := by
  simp only [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero, zero_add]

theorem normalCoefficient_nil (L : ℕ) (I J : Finset ℕ) :
    normalCoefficient R L [] I J =
      LaurentPolynomial.C ((colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) := by
  simp only [normalCoefficient, List.map_nil, TwoColour.colouredList,
    Fock.normalList_nil, LinearMap.id_coe, id_eq, kernel_diagonal_coefficient]
  by_cases hIJ : I = J
  · subst J
    by_cases hI : I ⊆ Finset.range L <;> simp [hI]
  · simp [hIJ]

theorem full_forward_term_zero (L : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) (hempty : t.remaining = [])
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) (I J : Finset ℕ) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        Matching.coefficient (LaurentPolynomial R)
          (fun i j => Fock.coordinateDual (LaurentPolynomial R)
            (normalSource R L i).2 (normalSource R L j).1) t *
        normalCoefficient R L t.remaining I J).coeff 0 = 0 := by
  rw [forward_matching_coefficient R L ht, hempty, normalCoefficient_nil]
  have hpoly : (LaurentPolynomial.T (R := R) 2 - 1) ^ d *
      (LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => forwardTail R 0 L p.1 p.2).prod) *
      LaurentPolynomial.C ((colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) =
      LaurentPolynomial.C
        ((t.sign : R) * (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          ((orientedPairs t).map fun p => forwardTail R 0 L p.1 p.2).prod) := by
    rw [map_mul]
    ring
  rw [hpoly, constantTerm_C_mul,
    full_forward_constantTerm R L (orientedPairs t) d (forward_full_pole ht hempty d hdegree),
    mul_zero]

theorem full_reverse_term_value (L : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) (hempty : t.remaining = [])
    (d : ℕ) (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        Matching.coefficient (LaurentPolynomial R)
          (fun i j => Fock.coordinateDual (LaurentPolynomial R)
            (normalSource R L i).2 (normalSource R L j).1) t *
        normalCoefficient R L t.remaining I J).coeff 0 =
      ((t.sign : R) * (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) *
        ((-1 : R) ^ d *
          ((orientedPairs t).map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod) := by
  have hleft := reverse_left_conservation ht
  have hP : ∀ p ∈ orientedPairs t, p.1 < L := by
    intro p hp
    have h := pairedLeftWeight_mem hp
    omega
  rw [reverse_matching_coefficient R L ht, hempty, normalCoefficient_nil]
  have hpoly : (LaurentPolynomial.T (R := R) 2 - 1) ^ d *
      (LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => reverseTail R 0 L p.1 p.2).prod) *
      LaurentPolynomial.C ((colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) =
      LaurentPolynomial.C
        ((t.sign : R) * (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          ((orientedPairs t).map fun p => reverseTail R 0 L p.1 p.2).prod) := by
    rw [map_mul]
    ring
  rw [hpoly, constantTerm_C_mul, full_reverse_constantTerm R L (orientedPairs t) d hP]

noncomputable def kernelEntry (L : ℕ) (I J : Finset ℕ) :
    Module.End (LaurentPolynomial R) (Fock (LaurentPolynomial R)) →ₗ[LaurentPolynomial R]
      LaurentPolynomial R :=
  (Finsupp.lapply (colourIndex I J)).comp
    ((colourBasis (LaurentPolynomial R)).repr.toLinearMap.comp
      (LinearMap.applyₗ (R := LaurentPolynomial R) (TwoColour.kernel (LaurentPolynomial R) L)))

theorem kernelEntry_normalList (L : ℕ) (A : List SourceIndex) (I J : Finset ℕ) :
    kernelEntry R L I J (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))) =
      normalCoefficient R L A I J := by
  change (colourBasis (LaurentPolynomial R)).repr
    (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))
      (TwoColour.kernel (LaurentPolynomial R) L)) (colourIndex I J) = _
  rw [normalSource_list]
  rfl

theorem crossPole_sum (t : Matching.Term SourceIndex) :
    (t.pairs.map fun p => Matching.crossPole p.1 p.2).sum = poleSum (orientedPairs t) := by
  rw [orientedPairs_pole]
  rfl

noncomputable def commonTerm (L d : ℕ) (t : Matching.Term SourceIndex) (I J : Finset ℕ) :
    LaurentPolynomial R :=
  (if poleSum (orientedPairs t) ≤ d then
    (LaurentPolynomial.T (R := R) 2 - 1) ^ (d - poleSum (orientedPairs t)) *
      Matching.coefficient (LaurentPolynomial R)
        (Matching.crossGamma (LaurentPolynomial R)
          (fun m n => (Fock.contractionCoefficient m n : LaurentPolynomial R))) t else 0) *
    normalCoefficient R L t.remaining I J

theorem kernelEntry_selectedEvaluate (L d : ℕ) (T : List (Matching.Term SourceIndex))
    (I J : Finset ℕ) :
    kernelEntry R L I J
        (Matching.selectedEvaluate (LaurentPolynomial R)
          (LaurentPolynomial.T (R := R) 2 - 1) d
          (Matching.crossGamma (LaurentPolynomial R)
            (fun m n => (Fock.contractionCoefficient m n : LaurentPolynomial R)))
          Matching.crossPole (normalSource R L) T) =
      (T.map fun t => commonTerm R L d t I J).sum := by
  simp only [Matching.selectedEvaluate, map_list_sum, List.map_map, Function.comp_def,
    map_smul, kernelEntry_normalList, crossPole_sum, commonTerm, smul_eq_mul]

theorem common_sum_exchange (L d : ℕ) (A B : List ℕ) (I J : Finset ℕ) :
    ((Matching.terms (A.map Sum.inl) (B.map Sum.inr)).map
      fun t => commonTerm R L d t I J).sum =
      ((-1 : ℤˣ) ^ (A.length * B.length)) •
        ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
          fun t => commonTerm R L d t I J).sum := by
  have h := Matching.selected_matching_exchange (LaurentPolynomial R)
    (LaurentPolynomial.T (R := R) 2 - 1) d
    (fun m n => (Fock.contractionCoefficient m n : LaurentPolynomial R))
    (normalSource R L) A B
  have he := congrArg (kernelEntry R L I J) h
  simpa only [Units.smul_def, map_zsmul, kernelEntry_selectedEvaluate] using he

theorem forward_common_coefficient {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    Matching.coefficient (LaurentPolynomial R)
        (Matching.crossGamma (LaurentPolynomial R)
          (fun m n => (Fock.contractionCoefficient m n : LaurentPolynomial R))) t =
      LaurentPolynomial.C (t.sign : R) * ((orientedPairs t).map (pairConstant R)).prod := by
  unfold Matching.coefficient
  have hs : (t.sign : LaurentPolynomial R) = LaurentPolynomial.C (t.sign : R) := by simp
  rw [hs]
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨m, hm, hi⟩ := List.mem_map.mp h.1
  obtain ⟨n, hn, hj⟩ := List.mem_map.mp h.2
  have hp' : p = (Sum.inl m, Sum.inr n) := Prod.ext hi.symm hj.symm
  rw [hp']
  simp [Matching.crossGamma, orientPair, derivative, pairConstant]

theorem reverse_common_coefficient {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    Matching.coefficient (LaurentPolynomial R)
        (Matching.crossGamma (LaurentPolynomial R)
          (fun m n => (Fock.contractionCoefficient m n : LaurentPolynomial R))) t =
      LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => -pairConstant R p).prod := by
  unfold Matching.coefficient
  have hs : (t.sign : LaurentPolynomial R) = LaurentPolynomial.C (t.sign : R) := by simp
  rw [hs]
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨n, hn, hi⟩ := List.mem_map.mp h.1
  obtain ⟨m, hm, hj⟩ := List.mem_map.mp h.2
  have hp' : p = (Sum.inr n, Sum.inl m) := Prod.ext hi.symm hj.symm
  rw [hp']
  simp [Matching.crossGamma, orientPair, pairConstant]

theorem constantTerm_weighted_C (c : R) (s p v : LaurentPolynomial R) :
    (s * (LaurentPolynomial.C c * p) * v).coeff 0 = c * (s * p * v).coeff 0 := by
  have he : s * (LaurentPolynomial.C c * p) * v = LaurentPolynomial.C c * (s * p * v) := by ring
  rw [he, constantTerm_C_mul]

noncomputable def actualTerm (L d : ℕ) (t : Matching.Term SourceIndex) (I J : Finset ℕ) :
    LaurentPolynomial R :=
  (LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    Matching.coefficient (LaurentPolynomial R)
      (fun i j => Fock.coordinateDual (LaurentPolynomial R)
        (normalSource R L i).2 (normalSource R L j).1) t *
    normalCoefficient R L t.remaining I J

theorem forward_term_constantTerm (L : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr))
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (actualTerm R L d t I J).coeff 0 = (commonTerm R L d t I J).coeff 0 := by
  classical
  by_cases hempty : t.remaining = []
  · have hp := forward_full_pole ht hempty d hdegree
    have hnot : ¬poleSum (orientedPairs t) ≤ d := by omega
    rw [actualTerm, full_forward_term_zero R L ht hempty d hdegree I J]
    simp only [commonTerm, hnot, ite_false, zero_mul, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]
  · have hp := forward_partial_pole ht hempty d hdegree
    rw [actualTerm, forward_matching_coefficient R L ht,
      constantTerm_weighted_C, commonTerm, ite_eq_left hp,
      forward_common_coefficient R ht, constantTerm_weighted_C]
    rw [forward_term_replacement R L ht hempty d hdegree hw I J hIJ hcut]

noncomputable def reverseScalar (L d : ℕ) (t : Matching.Term SourceIndex) (I J : Finset ℕ) : R :=
  if t.remaining = [] then
    ((t.sign : R) * (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) *
      ((-1 : R) ^ d *
        ((orientedPairs t).map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod)
  else 0

theorem reverse_term_constantTerm (L : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl))
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (actualTerm R L d t I J).coeff 0 =
      (commonTerm R L d t I J).coeff 0 + reverseScalar R L d t I J := by
  classical
  by_cases hempty : t.remaining = []
  · have hp := reverse_full_pole ht hempty d hdegree
    have hnot : ¬poleSum (orientedPairs t) ≤ d := by omega
    rw [actualTerm, full_reverse_term_value R L ht hempty d hw I J hcut]
    simp only [commonTerm, hnot, ite_false, zero_mul, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, reverseScalar, hempty, ite_true, zero_add]
  · have hp := reverse_partial_pole ht hempty d hdegree
    rw [actualTerm, reverse_matching_coefficient R L ht,
      constantTerm_weighted_C, commonTerm, ite_eq_left hp,
      reverse_common_coefficient R ht, constantTerm_weighted_C,
      reverseScalar, ite_eq_right hempty, add_zero]
    rw [reverse_term_replacement R L ht hempty d hdegree hw I J hIJ hcut]

noncomputable def colourEntry (I J : Finset ℕ) :
    Fock (LaurentPolynomial R) →ₗ[LaurentPolynomial R] LaurentPolynomial R :=
  (Finsupp.lapply (colourIndex I J)).comp (colourBasis (LaurentPolynomial R)).repr.toLinearMap

theorem colourEntry_normalList (L : ℕ) (A : List SourceIndex) (I J : Finset ℕ) :
    colourEntry R I J
        (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))
          (TwoColour.kernel (LaurentPolynomial R) L)) = normalCoefficient R L A I J := by
  change kernelEntry R L I J
    (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))) = _
  exact kernelEntry_normalList R L A I J

noncomputable def productPolynomial (L d : ℕ) (A B : List SourceIndex) (I J : Finset ℕ) :
    LaurentPolynomial R :=
  (LaurentPolynomial.T (R := R) 2 - 1) ^ d * colourEntry R I J
    (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))
      (Fock.normalList (LaurentPolynomial R) (B.map (normalSource R L))
        (TwoColour.kernel (LaurentPolynomial R) L)))

theorem productPolynomial_eq_sum (L d : ℕ) (A B : List SourceIndex) (I J : Finset ℕ) :
    productPolynomial R L d A B I J =
      ((Matching.terms A B).map fun t => actualTerm R L d t I J).sum := by
  let wEntry : Fock (LaurentPolynomial R) →ₗ[LaurentPolynomial R] LaurentPolynomial R :=
    (LinearMap.mulLeft (LaurentPolynomial R) ((LaurentPolynomial.T (R := R) 2 - 1) ^ d)).comp
      (colourEntry R I J)
  change wEntry
    (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))
      (Fock.normalList (LaurentPolynomial R) (B.map (normalSource R L))
        (TwoColour.kernel (LaurentPolynomial R) L))) = _
  rw [Matching.normalList_product]
  unfold Matching.evaluate
  rw [map_list_sum]
  simp only [List.map_map, Function.comp_def, map_smul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have heta : t.remaining.map (fun a => ((normalSource R L a).1, (normalSource R L a).2)) =
      t.remaining.map (normalSource R L) := by
    apply List.map_congr_left
    intro a ha
    cases a <;> rfl
  rw [heta]
  simp only [wEntry, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    colourEntry_normalList, smul_eq_mul, actualTerm]
  ring

theorem constantTerm_list_sum (P : List (LaurentPolynomial R)) :
    P.sum.coeff 0 = (P.map fun p => p.coeff 0).sum := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      ih, List.map_cons]

theorem forward_product_constantTerm (L : ℕ) (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (productPolynomial R L d (A.map Sum.inl) (B.map Sum.inr) I J).coeff 0 =
      (((Matching.terms (A.map Sum.inl) (B.map Sum.inr)).map
        fun t => commonTerm R L d t I J).sum).coeff 0 := by
  rw [productPolynomial_eq_sum, constantTerm_list_sum, constantTerm_list_sum]
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  exact forward_term_constantTerm R L ht d hdegree hw I J hIJ hcut

theorem reverse_product_constantTerm (L : ℕ) (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (productPolynomial R L d (B.map Sum.inr) (A.map Sum.inl) I J).coeff 0 =
      (((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
        fun t => commonTerm R L d t I J).sum).coeff 0 +
      ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
        fun t => reverseScalar R L d t I J).sum := by
  rw [productPolynomial_eq_sum, constantTerm_list_sum, constantTerm_list_sum]
  simp only [List.map_map, Function.comp_def]
  have he : ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
      fun t => (actualTerm R L d t I J).coeff 0).sum =
      ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
        fun t => (commonTerm R L d t I J).coeff 0 + reverseScalar R L d t I J).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    exact reverse_term_constantTerm R L ht d hdegree hw I J hIJ hcut
  rw [he, List.sum_map_add]

theorem product_residue (L : ℕ) (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (productPolynomial R L d (A.map Sum.inl) (B.map Sum.inr) I J).coeff 0 -
        ((-1 : ℤˣ) ^ (A.length * B.length)) •
          (productPolynomial R L d (B.map Sum.inr) (A.map Sum.inl) I J).coeff 0 =
      - (((-1 : ℤˣ) ^ (A.length * B.length)) •
        ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
          fun t => reverseScalar R L d t I J).sum) := by
  have hc : (((Matching.terms (A.map Sum.inl) (B.map Sum.inr)).map
      fun t => commonTerm R L d t I J).sum).coeff 0 =
      ((-1 : ℤˣ) ^ (A.length * B.length)) •
        (((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
          fun t => commonTerm R L d t I J).sum).coeff 0 := by
    simpa only [Units.smul_def, AddMonoidAlgebra.coeff_smul_apply] using
      congrArg (fun p : LaurentPolynomial R => p.coeff 0) (common_sum_exchange R L d A B I J)
  rw [forward_product_constantTerm R L A B d hdegree hw I J hIJ hcut,
    reverse_product_constantTerm R L A B d hdegree hw I J hIJ hcut, hc, smul_add]
  abel

noncomputable def augmentationEntry : Module.End R (Fock R) →ₗ[R] R :=
  (Fock.augmentation R).toLinearMap.comp (LinearMap.applyₗ (R := R) (1 : Fock R))

theorem augmentationEntry_normalList (A : List (OneParticle R × OneParticle R)) :
    augmentationEntry R (Fock.normalList R A) = if A = [] then 1 else 0 :=
  Fock.augmentation_normalList_one R A

noncomputable def fullMatchingSum (γ : SourceIndex → SourceIndex → R)
    (T : List (Matching.Term SourceIndex)) : R :=
  (T.map fun t => if t.remaining = [] then Matching.coefficient R γ t else 0).sum

theorem augmentationEntry_selected (D : ℕ) (γ : SourceIndex → SourceIndex → R)
    (x : SourceIndex → OneParticle R × OneParticle R) (T : List (Matching.Term SourceIndex))
    (hfull : ∀ t ∈ T, t.remaining = [] → poleSum (orientedPairs t) = D) :
    augmentationEntry R (Matching.selectedEvaluate R 0 D γ Matching.crossPole x T) =
      fullMatchingSum R γ T := by
  simp only [Matching.selectedEvaluate, fullMatchingSum, map_list_sum,
    List.map_map, Function.comp_def, map_smul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [augmentationEntry_normalList]
  simp only [List.map_eq_nil_iff]
  by_cases he : t.remaining = []
  · have hp := hfull t ht he
    simp [crossPole_sum, hp, he, smul_eq_mul]
  · simp [he, smul_eq_mul]

theorem fullMatchingSum_exchange (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    fullMatchingSum R (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
        (Matching.terms (A.map Sum.inl) (B.map Sum.inr)) =
      ((-1 : ℤˣ) ^ (A.length * B.length)) •
        fullMatchingSum R (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
          (Matching.terms (B.map Sum.inr) (A.map Sum.inl)) := by
  let x : SourceIndex → OneParticle R × OneParticle R := fun _ => (0, 0)
  have h := Matching.selected_matching_exchange R 0 (d + 1)
    (fun m n => (Fock.contractionCoefficient m n : R)) x A B
  have he := congrArg (augmentationEntry R) h
  rw [Units.smul_def, map_zsmul,
    augmentationEntry_selected R (d + 1) _ x _
      (fun t ht hempty => forward_full_pole ht hempty d hdegree),
    augmentationEntry_selected R (d + 1) _ x _
      (fun t ht hempty => reverse_full_pole ht hempty d hdegree)] at he
  simpa only [Units.smul_def] using he

theorem finiteVector_single (L : ℕ) (i : Fin L) :
    finiteVector R L (Pi.single i (1 : R)) = Finsupp.single (i : ℕ) 1 := by
  classical
  simp [finiteVector, Pi.single_apply]

noncomputable def vacuumSource (L : ℕ) (i : SourceIndex) : OneParticle R × OneParticle R :=
  match i with
  | Sum.inl m =>
    (finiteVector R L (fun k => (positiveCoefficient m k : R)),
      finiteVector R L (fun k => (negativeCoefficient m k : R)))
  | Sum.inr n => (Finsupp.single n 1, 0)

theorem vacuumSource_forward (L m n : ℕ) (hn : n < L) :
    Fock.coordinateDual R (vacuumSource R L (Sum.inl m)).2
        (vacuumSource R L (Sum.inr n)).1 = (Fock.contractionCoefficient m n : R) := by
  change Fock.coordinateDual R (finiteVector R L (fun k => (negativeCoefficient m k : R)))
    (Finsupp.single n 1) = _
  rw [← finiteVector_single R L ⟨n, hn⟩, coordinateDual_finiteVector]
  simp [Pi.single_apply, negativeCoefficient, Fock.contractionCoefficient, Nat.add_comm]

theorem vacuumSource_left_list (L : ℕ) (A : Index L) :
    ((A.val.sort.map Sum.inl).map (vacuumSource R L)) = plainList R L (sourceWord R L A) := by
  simp only [plainList, sourceWord, List.map_map, Function.comp_def, vacuumSource]

theorem vacuumSource_right_vacuum (L : ℕ) (B : Index L) :
    Fock.normalList R ((B.val.sort.map Sum.inr).map (vacuumSource R L)) 1 = Fock.basis R B.val := by
  rw [Fock.normalList_one, Fock.basis_eq_sorted_prod]
  simp only [List.map_map, Function.comp_def, vacuumSource]
  rfl

theorem vacuum_matching_coefficient (L : ℕ) (A B : Index L) {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr)) :
    Matching.coefficient R
        (fun i j => Fock.coordinateDual R (vacuumSource R L i).2 (vacuumSource R L j).1) t =
      Matching.coefficient R
        (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R))) t := by
  unfold Matching.coefficient
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨m, hm, hi⟩ := List.mem_map.mp h.1
  obtain ⟨n, hn, hj⟩ := List.mem_map.mp h.2
  have hnB : n ∈ B.val := by simpa only [Finset.mem_sort] using hn
  have hnL : n < L := Finset.mem_range.mp (Finset.mem_powerset.mp B.property hnB)
  have hp' : p = (Sum.inl m, Sum.inr n) := Prod.ext hi.symm hj.symm
  rw [hp']
  simp only [vacuumSource_forward R L m n hnL, Matching.crossGamma]

theorem matrix_single_vacuum_eq_fullMatchingSum (L : ℕ) (A B : Index L) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B =
      fullMatchingSum R
        (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
        (Matching.terms (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr)) := by
  rw [matrix_single_vacuum, ← vacuumSource_left_list, ← vacuumSource_right_vacuum]
  have h := Matching.full_matching_vacuum R
    (fun i => (vacuumSource R L i).1) (fun i => (vacuumSource R L i).2)
    (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr)
  change Fock.augmentation R
    (Fock.normalList R ((A.val.sort.map Sum.inl).map (vacuumSource R L))
      (Fock.normalList R ((B.val.sort.map Sum.inr).map (vacuumSource R L)) 1)) = _
  rw [h]
  unfold fullMatchingSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [vacuum_matching_coefficient R L A B ht]

theorem reverse_gamma_coefficient {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    Matching.coefficient R
        (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R))) t =
      (t.sign : R) *
        ((orientedPairs t).map fun p => -(Fock.contractionCoefficient p.1 p.2 : R)).prod := by
  unfold Matching.coefficient
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨n, hn, hi⟩ := List.mem_map.mp h.1
  obtain ⟨m, hm, hj⟩ := List.mem_map.mp h.2
  have hp' : p = (Sum.inr n, Sum.inl m) := Prod.ext hi.symm hj.symm
  rw [hp']
  simp only [Matching.crossGamma, Function.comp_def, orientPair]

theorem neg_contraction_product (P : List (ℕ × ℕ)) :
    (P.map fun p => -(Fock.contractionCoefficient p.1 p.2 : R)).prod =
      (P.map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod * (-1 : R) ^ poleSum P := by
  have hn : (P.map fun p => -(Fock.contractionCoefficient p.1 p.2 : R)).prod =
      (-1 : R) ^ P.length * (P.map fun p => (Fock.contractionCoefficient p.1 p.2 : R)).prod := by
    simpa only [List.map_map, Function.comp_def, List.length_map] using
      List.prod_map_neg (P.map fun p => (Fock.contractionCoefficient p.1 p.2 : R))
  rw [hn]
  exact (contraction_product_reversal R P).symm

noncomputable def reverseFullSum (A B : List ℕ) : R :=
  ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map fun t =>
    if t.remaining = [] then
      (t.sign : R) *
        ((orientedPairs t).map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod
    else 0).sum

theorem reverse_fullMatchingSum (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    fullMatchingSum R (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
        (Matching.terms (B.map Sum.inr) (A.map Sum.inl)) =
      (-1 : R) ^ (d + 1) * reverseFullSum R A B := by
  unfold fullMatchingSum reverseFullSum
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  by_cases hempty : t.remaining = []
  · have hp := reverse_full_pole ht hempty d hdegree
    rw [ite_eq_left hempty, ite_eq_left hempty, reverse_gamma_coefficient R ht,
      neg_contraction_product, hp]
    ring
  · simp only [hempty, ite_false, mul_zero]

theorem reverseScalar_sum (L d : ℕ) (A B : List ℕ) (I J : Finset ℕ) :
    ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
        fun t => reverseScalar R L d t I J).sum =
      (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J) *
        ((-1 : R) ^ d * reverseFullSum R A B) := by
  unfold reverseScalar reverseFullSum
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  by_cases hempty : t.remaining = []
  · simp only [hempty, ite_true]
    ring
  · simp only [hempty, ite_false, mul_zero]

theorem product_residue_scalar_lists (L : ℕ) (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (productPolynomial R L d (A.map Sum.inl) (B.map Sum.inr) I J).coeff 0 -
        ((-1 : ℤˣ) ^ (A.length * B.length)) •
          (productPolynomial R L d (B.map Sum.inr) (A.map Sum.inl) I J).coeff 0 =
      (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J) *
        fullMatchingSum R
          (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
          (Matching.terms (A.map Sum.inl) (B.map Sum.inr)) := by
  rw [product_residue R L A B d hdegree hw I J hIJ hcut,
    reverseScalar_sum, fullMatchingSum_exchange R A B d hdegree,
    reverse_fullMatchingSum R A B d hdegree]
  simp only [Units.smul_def, zsmul_eq_mul]
  rw [pow_succ]
  ring

theorem product_residue_scalar (L : ℕ) (A B : Index L) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hw : sourceEnergy A.val.sort ≤ sourceEnergy B.val.sort) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B.val.sort ≤ 2 * L) :
    (productPolynomial R L d (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr) I J).coeff 0 -
        ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
          (productPolynomial R L d (B.val.sort.map Sum.inr) (A.val.sort.map Sum.inl) I J).coeff 0 =
      (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J) *
        matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  rw [matrix_single_vacuum_eq_fullMatchingSum]
  generalize ha : A.val.sort = a at hdegree hw ⊢
  generalize hb : B.val.sort = b at hdegree hw hcut ⊢
  exact product_residue_scalar_lists R L a b d hdegree hw I J hIJ hcut

noncomputable def normalMatrix (L : ℕ) (S : List ((Fin L → R) × (Fin L → R))) :
    Matrix (Index L) (Index L) R :=
  fun I J => (Fock.basis R).repr
    (Fock.normalList R (plainList R L S) (Fock.basis R J.val)) I.val

theorem normalMatrix_mul {L : ℕ} (S T : List ((Fin L → R) × (Fin L → R))) (I J : Index L) :
    (normalMatrix R L S * normalMatrix R L T) I J =
      (Fock.basis R).repr
        (Fock.normalList R (plainList R L S)
          (Fock.normalList R (plainList R L T) (Fock.basis R J.val))) I.val := by
  classical
  rw [Matrix.mul_apply]
  simp only [normalMatrix]
  have hcomp := KernelRectangle.coefficientMatrix_comp_projection (Fock.basis R)
    (fun I : Index L => I.val) (Fock.normalList R (plainList R L T))
    (Fock.normalList R (plainList R L S)) I J
  have hfixed := finiteProjection_normalList R T (Fock.basis R J.val)
    (finiteProjection_basis R J.val (Finset.mem_powerset.mp J.property))
  change (Fock.basis R).repr (Fock.normalList R (plainList R L S)
    (finiteProjection R L (Fock.normalList R (plainList R L T) (Fock.basis R J.val)))) I.val = _ at hcomp
  rw [hfixed] at hcomp
  rw [hcomp]
  apply Finset.sum_congr rfl
  intro k hk
  exact mul_comm _ _

theorem kernel_normalMatrix {L : ℕ} (S : List ((Fin L → R) × (Fin L → R))) (I J : Index L) :
    (dualSign J.val : R) * (colourBasis R).repr
        (Fock.normalList R (TwoColour.colouredList R L S) (TwoColour.kernel R L))
        (colourIndex I.val J.val) = normalMatrix R L S I J := by
  rw [normalList_kernel_coefficient]
  have hs : (dualSign J.val : R) * (dualSign J.val : R) = 1 := by
    have h := congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self J.val)
    simpa only [Int.cast_mul, Int.cast_one] using h
  change (dualSign J.val : R) * ((dualSign J.val : R) * _) = _
  rw [← mul_assoc, hs, one_mul]
  rfl

theorem normalLists_kernel_coefficient {L : ℕ}
    (S T : List ((Fin L → R) × (Fin L → R))) (I J : Index L) :
    (colourBasis R).repr
        (Fock.normalList R (TwoColour.colouredList R L S)
          (Fock.normalList R (TwoColour.colouredList R L T) (TwoColour.kernel R L)))
        (colourIndex I.val J.val) =
      (dualSign J.val : R) * (normalMatrix R L S * normalMatrix R L T) I J := by
  rw [normalList_kernel_coevaluation, normalMatrix_mul]
  simp only [map_sum, map_smul, normalList_leftInclusion_mul_right,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    leftInclusion_right_coefficient]
  simp

theorem normalMatrix_scaled {L : ℕ} (A I J : Index L) :
    normalMatrix (LaurentPolynomial R) L
        ((A.val.sort.map Sum.inl).map (sourceCoefficients R L)) I J =
      scaledMatrix R L A I J := by
  rw [← kernel_normalMatrix, normal_remainder_kernel]
  simp only [List.map_map, Function.comp_def, sourceSymbol, scaledMatrix]

theorem normalMatrix_unscaled {L : ℕ} (B I J : Index L) :
    normalMatrix (LaurentPolynomial R) L
        ((B.val.sort.map Sum.inr).map (sourceCoefficients R L)) I J =
      LaurentPolynomial.C (matrix R L (Pi.single B 1) I J) := by
  rw [← kernel_normalMatrix, normal_remainder_kernel]
  simpa only [List.map_map, Function.comp_def, sourceSymbol] using
    unscaledMatrix_eq_constant R L B I J

theorem sourceEnergy_sort (I : Finset ℕ) : sourceEnergy I.sort = doubledEnergy I := by
  simpa only [sourceEnergy, Matching.weight, doubledEnergy, id_eq, Finset.sort_toFinset] using
    (List.sum_toFinset (fun m : ℕ => 2 * m + 1) (I.sort_nodup (· ≤ ·))).symm

theorem blockSign_smul (A B : List ℕ)
    (hparity : sourceEnergy A % 2 = sourceEnergy B % 2) (c : R) :
    ((-1 : ℤˣ) ^ (A.length * B.length)) • c = (sigma (sourceEnergy B) : R) * c := by
  have hA := sourceEnergy_mod_two A
  have hB := sourceEnergy_mod_two B
  have hlen : A.length % 2 = B.length % 2 := by omega
  have hmod : (A.length * B.length) % 2 = sourceEnergy B % 2 := by
    rw [hB, Nat.mul_mod, hlen]
    have h01 : B.length % 2 = 0 ∨ B.length % 2 = 1 := by omega
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  have hp : (-1 : R) ^ (A.length * B.length) = (-1 : R) ^ sourceEnergy B := by
    calc
      _ = (-1 : R) ^ ((A.length * B.length) % 2) := neg_one_pow_eq_pow_mod_two _
      _ = (-1 : R) ^ (sourceEnergy B % 2) := by rw [hmod]
      _ = _ := (neg_one_pow_eq_pow_mod_two _).symm
  have hu : (((-1 : ℤˣ) ^ (A.length * B.length) : ℤˣ) : ℤ) =
      (-1 : ℤ) ^ (A.length * B.length) := by simp
  simp only [Units.smul_def, zsmul_eq_mul, hu, sigma, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [hp]

noncomputable def constantMatrix (L : ℕ) (B : Index L) :
    Matrix (Index L) (Index L) (LaurentPolynomial R) :=
  fun I J => LaurentPolynomial.C (matrix R L (Pi.single B 1) I J)

theorem productPolynomial_normalMatrix (L d : ℕ) (A B : List SourceIndex) (I J : Index L) :
    productPolynomial R L d A B I.val J.val =
      (dualSign J.val : LaurentPolynomial R) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (normalMatrix (LaurentPolynomial R) L (A.map (sourceCoefficients R L)) *
            normalMatrix (LaurentPolynomial R) L (B.map (sourceCoefficients R L))) I J) := by
  change (LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (colourBasis (LaurentPolynomial R)).repr
      (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))
        (Fock.normalList (LaurentPolynomial R) (B.map (normalSource R L))
          (TwoColour.kernel (LaurentPolynomial R) L))) (colourIndex I.val J.val) = _
  rw [normalSource_list, normalSource_list, normalLists_kernel_coefficient]
  ring

theorem forward_productPolynomial_matrix (L d : ℕ) (A B I J : Index L) :
    productPolynomial R L d (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr) I.val J.val =
      (dualSign J.val : LaurentPolynomial R) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (scaledMatrix R L A * constantMatrix R L B) I J) := by
  rw [productPolynomial_normalMatrix]
  simp only [Matrix.mul_apply, normalMatrix_scaled, normalMatrix_unscaled, constantMatrix]

theorem reverse_productPolynomial_matrix (L d : ℕ) (A B I J : Index L) :
    productPolynomial R L d (B.val.sort.map Sum.inr) (A.val.sort.map Sum.inl) I.val J.val =
      (dualSign J.val : LaurentPolynomial R) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (constantMatrix R L B * scaledMatrix R L A) I J) := by
  rw [productPolynomial_normalMatrix]
  simp only [Matrix.mul_apply, normalMatrix_scaled, normalMatrix_unscaled, constantMatrix]

theorem kernel_coefficient_identity {L : ℕ} (I J : Index L) :
    (dualSign J.val : R) * (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I.val J.val) =
      if I = J then 1 else 0 := by
  have h := kernel_normalMatrix R (L := L) [] I J
  simp only [TwoColour.colouredList, List.map_nil, Fock.normalList_nil,
    LinearMap.id_apply, normalMatrix, plainList, Module.Basis.repr_self_apply] at h
  have he : J.val = I.val ↔ I = J := by
    constructor
    · intro h
      exact Subtype.ext h.symm
    · intro h
      subst J
      rfl
  simpa only [he] using h

theorem weighted_matrix_residue (L : ℕ) (A B I J : Index L) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hw : sourceEnergy A.val.sort ≤ sourceEnergy B.val.sort)
    (hIJ : doubledEnergy I.val = doubledEnergy J.val)
    (hcut : doubledEnergy I.val + sourceEnergy B.val.sort ≤ 2 * L) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        (scaledMatrix R L A * constantMatrix R L B) I J).coeff 0 -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (constantMatrix R L B * scaledMatrix R L A) I J).coeff 0 =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  let a := ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (scaledMatrix R L A * constantMatrix R L B) I J).coeff 0
  let b := ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (constantMatrix R L B * scaledMatrix R L A) I J).coeff 0
  let ε : R := (dualSign J.val : R)
  let u : ℤˣ := (-1) ^ (A.val.sort.length * B.val.sort.length)
  let k : R := (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I.val J.val)
  let l : R := matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B
  have h := product_residue_scalar R L A B d hdegree hw I.val J.val hIJ hcut
  rw [forward_productPolynomial_matrix, reverse_productPolynomial_matrix] at h
  have hC : (dualSign J.val : LaurentPolynomial R) = LaurentPolynomial.C (dualSign J.val : R) := by simp
  rw [hC, constantTerm_C_mul, constantTerm_C_mul] at h
  change ε * a - u • (ε * b) = k * l at h
  have he := congrArg (fun z : R => ε * z) h
  have hs : ε * ε = 1 := by
    simpa only [ε, Int.cast_mul, Int.cast_one] using
      congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self J.val)
  have hk : ε * k = if I = J then 1 else 0 := kernel_coefficient_identity R I J
  change a - u • b = (if I = J then (1 : R) else 0) * l
  simp only [Units.smul_def, zsmul_eq_mul] at he ⊢
  have hleft : ε * (ε * a - (((u : ℤ) : R) * (ε * b))) =
      (ε * ε) * (a - ((u : ℤ) : R) * b) := by ring
  have hright : ε * (k * l) = (ε * k) * l := by ring
  rw [hleft, hs, one_mul, hright, hk] at he
  exact he

end Lemmata.FockCircuits.FiniteIdentity
end

-- ORIGINAL MODULE Lemmata.FockCircuits.MarkedIdentity
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

theorem weightPolynomial_product_constantTerm (W w : ℕ) (r : ℤ) (a b : R) :
    (weightPolynomial R W w *
      ((LaurentPolynomial.C a * LaurentPolynomial.T (R := R) (r - w)) *
        LaurentPolynomial.C b)).coeff 0 =
      ∑ k : Fin W, if r = shift W k then (weightCoefficient W w k : R) * (a * b) else 0 := by
  have he : (LaurentPolynomial.C a * LaurentPolynomial.T (R := R) (r - w)) *
      LaurentPolynomial.C b =
      LaurentPolynomial.C (a * b) * LaurentPolynomial.T (R := R) (r - w) := by
    rw [map_mul]
    ring
  rw [he, weightPolynomial_constantTerm]

theorem forward_weighted_matrix_constantTerm (L W : ℕ) (A B I J : Index L)
    (hW : 0 < W) (hw : doubledEnergy A.val ≤ W)
    (hparity : doubledEnergy A.val % 2 = W % 2)
    (hIJ : doubledEnergy I.val = doubledEnergy J.val) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ ((W + doubledEnergy A.val) / 2 - 1) *
        (scaledMatrix R L A * constantMatrix R L B) I J).coeff 0 =
      ∑ k : Fin W, (weightCoefficient W (doubledEnergy A.val) k : R) *
        (diagonal R L (shift W k) (Pi.single A 1) *
          diagonal R L (-shift W k) (Pi.single B 1)) I J := by
  classical
  rw [← weightPolynomial_eq_power R W (doubledEnergy A.val) hW hw hparity,
    Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [scaledMatrix_eq_monomial, constantMatrix, weightPolynomial_product_constantTerm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K hK
  by_cases he : (doubledEnergy I.val : ℤ) - doubledEnergy K.val = shift W k
  · have he' : (doubledEnergy K.val : ℤ) - doubledEnergy J.val = -shift W k := by omega
    simp only [he, ite_true, diagonal, he']
  · have he' : (doubledEnergy K.val : ℤ) - doubledEnergy J.val ≠ -shift W k := by omega
    simp only [he, ite_false, diagonal, he', mul_zero]

theorem reverse_weighted_matrix_constantTerm (L W : ℕ) (A B I J : Index L)
    (hW : 0 < W) (hw : doubledEnergy A.val ≤ W)
    (hparity : doubledEnergy A.val % 2 = W % 2)
    (hIJ : doubledEnergy I.val = doubledEnergy J.val) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ ((W + doubledEnergy A.val) / 2 - 1) *
        (constantMatrix R L B * scaledMatrix R L A) I J).coeff 0 =
      ∑ k : Fin W, (weightCoefficient W (doubledEnergy A.val) k : R) *
        (diagonal R L (-shift W k) (Pi.single B 1) *
          diagonal R L (shift W k) (Pi.single A 1)) I J := by
  classical
  rw [← weightPolynomial_eq_power R W (doubledEnergy A.val) hW hw hparity,
    Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm (K : Index L) :
      (weightPolynomial R W (doubledEnergy A.val) *
        (constantMatrix R L B I K * scaledMatrix R L A K J)).coeff 0 =
      ∑ k : Fin W, if (doubledEnergy K.val : ℤ) - doubledEnergy J.val = shift W k then
        (weightCoefficient W (doubledEnergy A.val) k : R) *
          (matrix R L (Pi.single B 1) I K * matrix R L (Pi.single A 1) K J) else 0 := by
    rw [constantMatrix, scaledMatrix_eq_monomial]
    have he : LaurentPolynomial.C (matrix R L (Pi.single B 1) I K) *
        (LaurentPolynomial.C (matrix R L (Pi.single A 1) K J) *
          LaurentPolynomial.T (R := R)
            ((doubledEnergy K.val : ℤ) - doubledEnergy J.val - doubledEnergy A.val)) =
        LaurentPolynomial.C
            (matrix R L (Pi.single B 1) I K * matrix R L (Pi.single A 1) K J) *
          LaurentPolynomial.T (R := R)
            ((doubledEnergy K.val : ℤ) - doubledEnergy J.val - doubledEnergy A.val) := by
      rw [map_mul]
      ring
    rw [he, weightPolynomial_constantTerm]
  simp only [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K hK
  by_cases he : (doubledEnergy K.val : ℤ) - doubledEnergy J.val = shift W k
  · have he' : (doubledEnergy I.val : ℤ) - doubledEnergy K.val = -shift W k := by omega
    simp only [he, ite_true, diagonal, he']
  · have he' : (doubledEnergy I.val : ℤ) - doubledEnergy K.val ≠ -shift W k := by omega
    simp only [he, ite_false, diagonal, he', mul_zero]

theorem marked_supercommutator_cast (W w : ℕ) (k : Fin W) (x y : R) :
    (markCoefficient W w k : R) * (y - (sigma W : R) * x) =
      (weightCoefficient W w k : R) * (x - (sigma W : R) * y) := by
  have hm : (markCoefficient W w k : R) =
      -(sigma W : R) * (weightCoefficient W w k : R) := by
    simpa only [Int.coe_castRingHom, Int.cast_mul, Int.cast_neg, weightCoefficient] using
      congrArg (Int.castRingHom R) (markCoefficient_eq_neg_sigma W w k)
  have hs : (sigma W : R) * (sigma W : R) = 1 := by
    simpa only [Int.coe_castRingHom, Int.cast_mul, Int.cast_one] using
      congrArg (Int.castRingHom R) (sigma_mul_self W)
  rw [hm]
  calc
    _ = ((sigma W : R) * (sigma W : R)) * (weightCoefficient W w k : R) * x -
        (sigma W : R) * (weightCoefficient W w k : R) * y := by ring
    _ = _ := by rw [hs]; ring

theorem mark_single (L W : ℕ) (k : Fin W) (A : Index L) :
    mark R L W k (Pi.single A 1) =
      (markCoefficient W (doubledEnergy A.val) k : R) • Pi.single A 1 := by
  classical
  ext B
  by_cases h : B = A
  · subst B
    simp [mark_apply, Pi.smul_apply, smul_eq_mul]
  · simp [mark_apply, Pi.smul_apply, smul_eq_mul, h]

theorem diagonal_mark_single (L W : ℕ) (k : Fin W) (r : ℤ) (A : Index L) :
    diagonal R L r (mark R L W k (Pi.single A 1)) =
      (markCoefficient W (doubledEnergy A.val) k : R) • diagonal R L r (Pi.single A 1) := by
  rw [mark_single]
  change diagonalLinear R L r
      ((markCoefficient W (doubledEnergy A.val) k : R) • Pi.single A 1) =
    (markCoefficient W (doubledEnergy A.val) k : R) • diagonalLinear R L r (Pi.single A 1)
  simpa only [RingHom.id_apply] using (diagonalLinear R L r).map_smul
    (markCoefficient W (doubledEnergy A.val) k : R) (Pi.single A 1)

theorem marked_entry (L W : ℕ) (A B I J : Index L) (k : Fin W) :
    (diagonal R L (-shift W k) (Pi.single B 1) *
        diagonal R L (shift W k) (mark R L W k (Pi.single A 1))) I J -
      (sigma W : R) *
        (diagonal R L (shift W k) (mark R L W k (Pi.single A 1)) *
          diagonal R L (-shift W k) (Pi.single B 1)) I J =
      (weightCoefficient W (doubledEnergy A.val) k : R) *
        ((diagonal R L (shift W k) (Pi.single A 1) *
            diagonal R L (-shift W k) (Pi.single B 1)) I J -
          (sigma W : R) *
            (diagonal R L (-shift W k) (Pi.single B 1) *
              diagonal R L (shift W k) (Pi.single A 1)) I J) := by
  rw [diagonal_mark_single, mul_smul_comm, smul_mul_assoc]
  simp only [Matrix.smul_apply, smul_eq_mul]
  calc
    _ = (markCoefficient W (doubledEnergy A.val) k : R) *
        ((diagonal R L (-shift W k) (Pi.single B 1) *
            diagonal R L (shift W k) (Pi.single A 1)) I J -
          (sigma W : R) *
            (diagonal R L (shift W k) (Pi.single A 1) *
              diagonal R L (-shift W k) (Pi.single B 1)) I J) := by ring
    _ = _ := marked_supercommutator_cast R W (doubledEnergy A.val) k _ _

theorem opposite_diagonal_product_zero (L : ℕ) (r : ℤ) (v w : State R L) (I J : Index L)
    (hIJ : doubledEnergy I.val ≠ doubledEnergy J.val) :
    (diagonal R L r v * diagonal R L (-r) w) I J = 0 := by
  classical
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro K hK
  by_cases h : (doubledEnergy I.val : ℤ) - doubledEnergy K.val = r
  · have h' : (doubledEnergy K.val : ℤ) - doubledEnergy J.val ≠ -r := by omega
    simp [diagonal, h, h']
  · simp [diagonal, h]

theorem singleton_signed_identity (L W : ℕ) (A B I J : Index L)
    (hW : 0 < W) (hB : doubledEnergy B.val = W) (hA : doubledEnergy A.val ≤ W)
    (hparity : doubledEnergy A.val % 2 = W % 2)
    (hcut : doubledEnergy J.val + W ≤ 2 * L) :
    (∑ k : Fin W,
      ((diagonal R L (-shift W k) (Pi.single B 1) *
          diagonal R L (shift W k) (mark R L W k (Pi.single A 1))) I J -
        (sigma W : R) *
          (diagonal R L (shift W k) (mark R L W k (Pi.single A 1)) *
            diagonal R L (-shift W k) (Pi.single B 1)) I J)) =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  classical
  by_cases hIJ : doubledEnergy I.val = doubledEnergy J.val
  · let d := (W + doubledEnergy A.val) / 2 - 1
    have hsum := source_sum_two_le hW hparity
    have hdegree : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort := by
      rw [sourceEnergy_sort, sourceEnergy_sort, hB]
      dsimp [d]
      omega
    have hw : sourceEnergy A.val.sort ≤ sourceEnergy B.val.sort := by
      simpa only [sourceEnergy_sort, hB] using hA
    have hc : doubledEnergy I.val + sourceEnergy B.val.sort ≤ 2 * L := by
      simpa only [sourceEnergy_sort, hB, hIJ] using hcut
    have h := weighted_matrix_residue R L A B I J d hdegree hw hIJ hc
    have hp : sourceEnergy A.val.sort % 2 = sourceEnergy B.val.sort % 2 := by
      simpa only [sourceEnergy_sort, hB] using hparity
    have hsign := blockSign_smul R
      (A.val.sort (fun i j : ℕ => i ≤ j)) (B.val.sort (fun i j : ℕ => i ≤ j)) hp
      (((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        (constantMatrix R L B * scaledMatrix R L A) I J).coeff 0)
    rw [hsign] at h
    simp only [sourceEnergy_sort, hB] at h
    dsimp only [d] at h
    rw [forward_weighted_matrix_constantTerm R L W A B I J hW hA hparity hIJ,
      reverse_weighted_matrix_constantTerm R L W A B I J hW hA hparity hIJ] at h
    calc
      _ = ∑ k : Fin W, (weightCoefficient W (doubledEnergy A.val) k : R) *
          ((diagonal R L (shift W k) (Pi.single A 1) *
              diagonal R L (-shift W k) (Pi.single B 1)) I J -
            (sigma W : R) *
              (diagonal R L (-shift W k) (Pi.single B 1) *
                diagonal R L (shift W k) (Pi.single A 1)) I J) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact marked_entry R L W A B I J k
      _ = _ := by
        rw [← h]
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        ring
  · have hne : I ≠ J := by
      intro he
      subst J
      exact hIJ rfl
    rw [ite_eq_right hne, zero_mul]
    apply Finset.sum_eq_zero
    intro k hk
    have h₁ := opposite_diagonal_product_zero R L (-shift W k) (Pi.single B 1)
      (mark R L W k (Pi.single A 1)) I J hIJ
    have h₂ := opposite_diagonal_product_zero R L (shift W k)
      (mark R L W k (Pi.single A 1)) (Pi.single B 1) I J hIJ
    simp only [neg_neg] at h₁
    rw [h₁, h₂, mul_zero, sub_self]

end Lemmata.FockCircuits.FiniteIdentity
end

-- ORIGINAL MODULE Lemmata.FockCircuits.StateIdentity
section


set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

noncomputable def matrixEntry (L : ℕ) (I J : Index L) : Matrix (Index L) (Index L) R →ₗ[R] R where
  toFun M := M I J
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def signedEntry (L W : ℕ) (B I J : Index L) : State R L →ₗ[R] R :=
  ∑ k : Fin W, (matrixEntry R L I J).comp
    (((LinearMap.mulLeft R (diagonal R L (-shift W k) (Pi.single B 1))) -
        (sigma W : R) • LinearMap.mulRight R (diagonal R L (-shift W k) (Pi.single B 1))).comp
      ((diagonalLinear R L (shift W k)).comp (mark R L W k)))

theorem signedEntry_apply (L W : ℕ) (B I J : Index L) (v : State R L) :
    signedEntry R L W B I J v =
      ∑ k : Fin W,
        ((diagonal R L (-shift W k) (Pi.single B 1) *
            diagonal R L (shift W k) (mark R L W k v)) I J -
          (sigma W : R) *
            (diagonal R L (shift W k) (mark R L W k v) *
              diagonal R L (-shift W k) (Pi.single B 1)) I J) := by
  unfold signedEntry
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rfl

theorem state_signed_identity (L W : ℕ) (v : State R L) (B I J : Index L)
    (hW : 0 < W) (hB : doubledEnergy B.val = W)
    (hv : ∀ A, v A ≠ 0 → doubledEnergy A.val ≤ W ∧ doubledEnergy A.val % 2 = W % 2)
    (hcut : doubledEnergy J.val + W ≤ 2 * L) :
    (∑ k : Fin W,
      ((diagonal R L (-shift W k) (Pi.single B 1) *
          diagonal R L (shift W k) (mark R L W k v)) I J -
        (sigma W : R) *
          (diagonal R L (shift W k) (mark R L W k v) *
            diagonal R L (-shift W k) (Pi.single B 1)) I J)) =
      (if I = J then (1 : R) else 0) * matrix R L v ⟨∅, by simp⟩ B := by
  classical
  let rhsEntry : State R L →ₗ[R] R :=
    (LinearMap.mulLeft R (if I = J then (1 : R) else 0)).comp
      ((matrixEntry R L ⟨∅, by simp⟩ B).comp (matrixLinear R L))
  rw [← signedEntry_apply]
  change signedEntry R L W B I J v = rhsEntry v
  conv_lhs => rw [state_eq_sum_single R L v]
  conv_rhs => rw [state_eq_sum_single R L v]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro A hA
  by_cases hzero : v A = 0
  · simp only [hzero, zero_mul]
  · have hsource := hv A hzero
    have he : signedEntry R L W B I J (Pi.single A 1) = rhsEntry (Pi.single A 1) := by
      rw [signedEntry_apply]
      exact singleton_signed_identity R L W A B I J hW hB hsource.1 hsource.2 hcut
    rw [he]

end Lemmata.FockCircuits.FiniteIdentity
end

-- ORIGINAL MODULE Lemmata.FockCircuits.Families
section


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace Lemmata.FockCircuits.Families

open FiniteIdentity CrossingCircuit

variable (R : Type*) [CommRing R]

noncomputable def dualFamily {I : Type*} {L : ℕ} (B : I → Index L) (i : I) : State R L :=
  dualState R L (B i).val

noncomputable def bareFamily {I : Type*} {L : ℕ} (B : I → Index L) (i : I) : State R L :=
  (dualSign (B i).val : R) • Pi.single (B i) 1

theorem oppositeMode_bareFamily {I : Type*} {L W : ℕ}
    (B : I → Index L) (i : I) (r : Fin W) :
    oppositeMode R L W r (bareFamily R B i) =
      (dualSign (B i).val : R) • oppositeMode R L W r (Pi.single (B i) 1) := by
  change diagonalLinear R L (-shift W r)
      ((dualSign (B i).val : R) • Pi.single (B i) 1) =
    (dualSign (B i).val : R) • diagonalLinear R L (-shift W r) (Pi.single (B i) 1)
  simpa only [RingHom.id_apply] using (diagonalLinear R L (-shift W r)).map_smul
    (dualSign (B i).val : R) (Pi.single (B i) 1)

theorem family_signed_identity {I J : Type*} [DecidableEq I] [DecidableEq J] {L W : ℕ}
    (B : I ↪ Index L) (action : J ↪ Index L) (hW : 0 < W) (hWL : W ≤ 2 * L)
    (hBW : ∀ i, doubledEnergy (B i).val = W)
    (hcut : ∀ j, doubledEnergy (action j).val + W ≤ 2 * L)
    (i k : I) (j l : J) :
    (∑ r : Fin W,
      ((oppositeMode R L W r (bareFamily R B k) *
          markedMode R L W r (dualFamily R B i)) (action l) (action j) -
        (sigma W : R) *
          ((markedMode R L W r (dualFamily R B i) *
            oppositeMode R L W r (bareFamily R B k)) (action l) (action j)))) =
      if i = k then (if j = l then 1 else 0) else 0 := by
  classical
  have hsupport (A : Index L) (hA : dualState R L (B i).val A ≠ 0) :
      doubledEnergy A.val ≤ W ∧ doubledEnergy A.val % 2 = W % 2 := by
    simpa only [hBW i] using dualState_supported R (B i) A hA
  have h := state_signed_identity R L W (dualState R L (B i).val) (B k)
    (action l) (action j) hW (hBW k) hsupport (hcut j)
  have hnormal := dual_matrix_normalized R (B i) (B k)
    (by rw [hBW]; exact hWL) (by rw [hBW, hBW])
  calc
    _ = (dualSign (B k).val : R) *
        (∑ r : Fin W,
          ((diagonal R L (-shift W r) (Pi.single (B k) 1) *
              diagonal R L (shift W r) (mark R L W r (dualState R L (B i).val)))
                (action l) (action j) -
            (sigma W : R) *
              (diagonal R L (shift W r) (mark R L W r (dualState R L (B i).val)) *
                diagonal R L (-shift W r) (Pi.single (B k) 1)) (action l) (action j))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [oppositeMode_bareFamily]
      simp only [dualFamily, markedMode, oppositeMode, mul_smul_comm, smul_mul_assoc,
        Matrix.smul_apply, smul_eq_mul]
      ring
    _ = (if action l = action j then (1 : R) else 0) *
        ((dualSign (B k).val : R) *
          matrix R L (dualState R L (B i).val) ⟨∅, by simp⟩ (B k)) := by rw [h]; ring
    _ = _ := by
      rw [hnormal]
      simp only [B.injective.eq_iff, action.injective.eq_iff]
      by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl, eq_comm]

theorem family_coefficient_identity {I J ρ : Type*} [Fintype I] [Fintype J] [Fintype ρ]
    [DecidableEq I] [DecidableEq J] {L E W : ℕ}
    (B : I ↪ Index L) (action : J ↪ Index L) (middle : ρ ↪ Index L)
    (hW : 0 < W) (hBW : ∀ i, doubledEnergy (B i).val = W)
    (haction : ∀ j, doubledEnergy (action j).val ≤ 2 * E)
    (hcover : ∀ s : Index L, doubledEnergy s.val ≤ 2 * L → s ∈ Set.range middle)
    (hcut : 2 * E + W ≤ 2 * L) (i k : I) (j l : J) :
    (∑ s : Fin W × ρ,
      coefficientA R (dualFamily R B) action middle s i j *
        coefficientB R (bareFamily R B) action middle s k l) -
      (sigma W : R) * (∑ s : Fin W × ρ,
        coefficientC R (dualFamily R B) action middle s i l *
          coefficientD R (bareFamily R B) action middle s k j) =
      if i = k then (if j = l then 1 else 0) else 0 := by
  apply coefficient_identity_of_signed R (dualFamily R B) (bareFamily R B)
    action middle haction hcover hcut
  intro i k j l
  exact family_signed_identity R B action hW (by omega) hBW
    (fun j => by have hj := haction j; omega) i k j l

end Lemmata.FockCircuits.Families
end
