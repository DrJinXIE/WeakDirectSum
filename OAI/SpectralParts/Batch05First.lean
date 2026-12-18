module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Source sections preserved. Import the prerequisites for this group once.
public import Mathlib
public import OAI.SpectralParts.Batch01
public import OAI.SpectralParts.Batch03
public import Lean.Elab.Tactic.Omega
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import OAI.SpectralParts.Batch02
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Ring
public import OAI.SpectralParts.Batch04
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Tactic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.NormNum

@[expose] public section

-- PART OAI.SpectralParts.P15
section


-- MODULE OAI.Geometry.HyperbolicGroups.IndexedFillingValue
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction

namespace PictureSwitch

section
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

lemma cycles_equiv (f : Perm D) (g : Perm E) (e : D ≃ E)
    (h : ∀ x, e (f x) = g (e x)) : cycles f = cycles g := by
  have hs : ∀ x, e.symm (g x) = f (e.symm x) := by
    intro x
    apply e.injective
    simp only [apply_symm_apply,h]
  let q : Quotient (SameCycle.setoid f) ≃ Quotient (SameCycle.setoid g) := {
    toFun := Quotient.map e (fun _ _ => semiconj_perm_sameCycle h)
    invFun := Quotient.map e.symm (fun _ _ => semiconj_perm_sameCycle hs)
    left_inv := by
      intro x; induction x using Quotient.inductionOn with
      | h x => simp only [Quotient.map_mk,symm_apply_apply]
    right_inv := by
      intro x; induction x using Quotient.inductionOn with
      | h x => simp only [Quotient.map_mk,apply_symm_apply] }
  rw [cycles_eq_card_classes,cycles_eq_card_classes]
  exact_mod_cast Nat.card_congr q

end

section
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
namespace PictureMap
variable (M : PictureMap D) (N : PictureMap E) (e : D ≃ E)
  (hf : ∀ x, e (M.face x) = N.face (e x)) (he : ∀ x, e (M.edge x) = N.edge (e x))

include hf he

lemma euler_equiv : M.euler = N.euler := by
  have hv : ∀ x, e (M.vertex x) = N.vertex (e x) := by
    intro x; simp only [vertex,mul_apply,hf,he]
  rw [euler,euler,cycles_equiv M.vertex N.vertex e hv,cycles_equiv M.face N.face e hf,
    Fintype.card_congr e]

omit [DecidableEq D] [DecidableEq E] in
lemma components_equiv (x y : D) : M.components x y ↔ N.components (e x) (e y) := by
  have h₁ : M.components ≤ N.components.comap e := by
    apply M.components_le
    · intro x; change N.components (e x) (e (M.face x)); rw [hf]
      exact N.face_le_components SameCycle.rfl.apply_right
    · intro x; change N.components (e x) (e (M.edge x)); rw [he]
      exact N.edge_le_components SameCycle.rfl.apply_right
  have hf' : ∀ x, e.symm (N.face x) = M.face (e.symm x) := by
    intro x; apply e.injective; simp only [apply_symm_apply,hf]
  have he' : ∀ x, e.symm (N.edge x) = M.edge (e.symm x) := by
    intro x; apply e.injective; simp only [apply_symm_apply,he]
  have h₂ : N.components ≤ M.components.comap e.symm := by
    apply N.components_le
    · intro x; change M.components (e.symm x) (e.symm (N.face x)); rw [hf']
      exact M.face_le_components SameCycle.rfl.apply_right
    · intro x; change M.components (e.symm x) (e.symm (N.edge x)); rw [he']
      exact M.edge_le_components SameCycle.rfl.apply_right
  exact ⟨fun h => h₁ h,fun h => by simpa only [Setoid.comap_rel,symm_apply_apply] using h₂ h⟩

omit [DecidableEq D] [DecidableEq E] in
lemma components_card_equiv : Nat.card (Quotient M.components) = Nat.card (Quotient N.components) := by
  let q : Quotient M.components ≃ Quotient N.components := {
    toFun := Quotient.map e (fun _ _ h => (components_equiv M N e hf he _ _).mp h)
    invFun := Quotient.map e.symm (by
      intro x y h
      apply (components_equiv M N e hf he _ _).mpr
      simpa only [apply_symm_apply] using h)
    left_inv := by
      intro x; induction x using Quotient.inductionOn with
      | h x => simp only [Quotient.map_mk,symm_apply_apply]
    right_inv := by
      intro x; induction x using Quotient.inductionOn with
      | h x => simp only [Quotient.map_mk,apply_symm_apply] }
  exact Nat.card_congr q

lemma genusZero_equiv : M.GenusZero ↔ N.GenusZero := by
  simp only [GenusZero,euler_equiv M N e hf he,components_card_equiv M N e hf he]

end PictureMap
end

end PictureSwitch

namespace CurvatureComparison

/-! A continuous midpoint-convex function on the unit interval lies below
its endpoint chord. The elementary maximum-principle proof avoids invoking
any curvature globalization theorem. -/
open Set
lemma midpoint_nonpos {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hmid : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      f ((s+t)/2) ≤ (f s+f t)/2) (h0 : f 0 ≤ 0) (h1 : f 1 ≤ 0) :
    ∀ t ∈ Icc (0:ℝ) 1, f t ≤ 0 := by
  intro t ht
  by_contra! hpos
  let ε := f t / 2
  have he : 0 < ε := by dsimp [ε]; positivity
  let g : ℝ → ℝ := fun s => f s+ε*s^2
  have hg : ContinuousOn g (Icc 0 1) :=
    hf.add ((continuous_const.mul (continuous_id.pow 2)).continuousOn)
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)) hg
  have hlarge : ε < g x := by
    have h := hm ht
    have hn : 0 ≤ ε*t^2 := mul_nonneg he.le (sq_nonneg t)
    dsimp [g,ε] at *
    linarith
  have hx0 : 0 < x := by
    by_contra hh
    have heq : x=0 := le_antisymm (not_lt.mp hh) hx.1
    subst x
    simp only [g,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hlarge
    linarith
  have hx1 : x < 1 := by
    by_contra hh
    have heq : x=1 := le_antisymm hx.2 (not_lt.mp hh)
    subst x
    simp only [g,one_pow,mul_one] at hlarge
    linarith
  let r := min x (1-x) / 2
  have hr : 0 < r := by dsimp [r]; exact div_pos (lt_min hx0 (sub_pos.mpr hx1)) (by norm_num)
  have hrx : r ≤ x := by
    have h := min_le_left x (1-x)
    dsimp [r]
    linarith
  have hr1 : r ≤ 1-x := by
    have h := min_le_right x (1-x)
    dsimp [r]
    linarith
  have hl : x-r ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hu : x+r ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hcv := hmid (x-r) hl (x+r) hu
  rw [show ((x-r)+(x+r))/2=x by ring] at hcv
  have hml := hm hl
  have hmu := hm hu
  have hp : 0 < ε*r^2 := mul_pos he (sq_pos_of_pos hr)
  dsimp [g] at hml hmu
  nlinarith

end CurvatureComparison

section
open Set Real CurvatureComparison
variable {X : Type*} [MetricSpace X]

lemma IsSegment.continuousOn {γ : ℝ → X} {x y : X} (h : IsSegment γ x y) :
    ContinuousOn γ (Icc 0 1) := by
  apply LipschitzOnWith.continuousOn (K := ⟨dist x y,dist_nonneg⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [h.2.2 s hs t ht,Real.dist_eq]
  exact le_of_eq (mul_comm _ _)

end

section

/-! Local CAT(0) comparison globalizes once the geodesic producer has supplied
radial Busemann contraction. This is the exact small-scale CN argument; it does
not assume global CAT(0), properness, or a Cartan--Hadamard theorem. -/
open Set
variable {X : Type*} [MetricSpace X]

lemma IsSegment.reparam {γ : ℝ → X} {x y : X} (h : IsSegment γ x y)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    IsSegment (fun u => γ ((1-u)*s+u*t)) (γ s) (γ t) := by
  refine ⟨by simp,by simp,?_⟩
  intro u hu v hv
  have hm (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : (1-a)*s+a*t ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg (by linarith [ha.2]) hs.1) (mul_nonneg ha.1 ht.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hs.2),
        mul_nonneg ha.1 (sub_nonneg.mpr ht.2)]
  rw [h.2.2 _ (hm u hu) _ (hm v hv),h.2.2 s hs t ht]
  rw [show (1-u)*s+u*t-((1-v)*s+v*t)=(u-v)*(t-s) by ring,abs_mul,abs_sub_comm t s]
  ring

lemma IsSegment.dist_from_source {γ : ℝ → X} {x y : X} (h : IsSegment γ x y)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist x (γ t)=t*dist x y := by
  have hh := h.2.2 0 (by norm_num) t ht
  simpa only [h.1,zero_sub,abs_neg,abs_of_nonneg ht.1] using hh

lemma catZero_of_segment_midpoint (g : IsGeodesic X)
    (h : ∀ {γ : ℝ → X} {x y : X}, IsSegment γ x y → ∀ z : X,
      dist z (γ (1/2))^2 ≤ (dist z x^2+dist z y^2)/2-dist x y^2/4) : CATZero X := by
  intro x y
  obtain ⟨γ,hγ⟩ := g x y
  refine ⟨γ,hγ,fun z t ht => ?_⟩
  let F : ℝ → ℝ := fun s => dist z (γ s)^2-
    ((1-s)*dist z x^2+s*dist z y^2-s*(1-s)*dist x y^2)
  have hF : ContinuousOn F (Icc 0 1) := by
    apply ContinuousOn.sub
    · exact (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hγ.continuousOn)).pow 2
    · fun_prop
  have hf0 : F 0≤0 := by simp [F,hγ.1]
  have hf1 : F 1≤0 := by simp [F,hγ.2.1]
  have hm : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, F ((a+b)/2)≤(F a+F b)/2 := by
    intro a ha b hb
    have hh := h (hγ.reparam ha hb) z
    simp only [show (1-(1/2:ℝ))*a+(1/2)*b=(a+b)/2 by ring] at hh
    rw [hγ.2.2 a ha b hb,mul_pow,sq_abs] at hh
    dsimp [F]
    nlinarith
  have hh := CurvatureComparison.midpoint_nonpos hF hm hf0 hf1 t ht
  dsimp [F] at hh
  linarith

/-- Radial comparison for any two constant-speed geodesics with common start. -/
def RadialBusemann (X : Type*) [MetricSpace X] : Prop :=
  ∀ (o x y : X) (α β : ℝ → X), IsSegment α o x → IsSegment β o y →
    ∀ t ∈ Icc (0:ℝ) 1, dist (α t) (β t) ≤ t*dist x y

end

end HyperbolicObstruction

end

end OAI
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.Arithmetic.Programs
section
namespace OAI

/-! Division-free arithmetic programs over a field and their operation counts. -/

noncomputable section

namespace MatrixMultiplication.Arithmetic

namespace Gate

variable {F : Type*} [Field F] {Input R S : Type*}

def mapRegister (f : R → S) : Gate F Input R → Gate F Input S
  | .constant z => .constant z
  | .input i => .input i
  | .add i j => .add (f i) (f j)
  | .sub i j => .sub (f i) (f j)
  | .mul i j => .mul (f i) (f j)

theorem eval_mapRegister (g : Gate F Input R) (f : R → S)
    (inputs : Input → F) (registers : S → F) :
    (g.mapRegister f).eval inputs registers = g.eval inputs (fun i => registers (f i)) := by
  cases g <;> rfl

omit [Field F] in
@[simp] theorem cost_mapRegister (g : Gate F Input R) (f : R → S) :
    (g.mapRegister f).cost = g.cost := by
  cases g <;> rfl

end Gate

namespace Program

variable {F : Type*} [Field F] {Input : Type*}

def oldIndex (r s : ℕ) (i : Fin r) : Fin (r + s) := ⟨s + i.val, by omega⟩

def newIndex (r s : ℕ) (i : Fin s) : Fin (r + s) := ⟨i.val, by omega⟩

@[simp] theorem oldIndex_zero (r : ℕ) (i : Fin r) : oldIndex r 0 i = i := by
  apply Fin.ext
  simp [oldIndex]

@[simp] theorem oldIndex_succ (r s : ℕ) (i : Fin r) :
    oldIndex r (s + 1) i = (oldIndex r s i).succ := by
  apply Fin.ext
  simp only [oldIndex, Fin.val_succ]
  omega

@[simp] theorem newIndex_zero (r s : ℕ) : newIndex r (s + 1) 0 = 0 := by
  apply Fin.ext
  rfl

@[simp] theorem newIndex_succ (r s : ℕ) (i : Fin s) :
    newIndex r (s + 1) i.succ = (newIndex r s i).succ := by
  apply Fin.ext
  rfl

def append {r : ℕ} (p : Program F Input r) : {s : ℕ} → Program F Input s → Program F Input (r + s)
  | 0, .nil => p
  | s + 1, .step q g => (p.append q).step (g.mapRegister (newIndex r s))

theorem eval_append_new {r s : ℕ} (p : Program F Input r) (q : Program F Input s)
    (inputs : Input → F) :
    ∀ i : Fin s, (p.append q).eval inputs (newIndex r s i) = q.eval inputs i := by
  induction q with
  | nil => intro i; exact Fin.elim0 i
  | @step s q g ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [append, newIndex_zero, eval_step_zero, Gate.eval_mapRegister]
      rw [funext ih]
    · simpa only [append, newIndex_succ, eval_step_succ] using ih j

theorem eval_append_old {r s : ℕ} (p : Program F Input r) (q : Program F Input s)
    (inputs : Input → F) :
    ∀ i : Fin r, (p.append q).eval inputs (oldIndex r s i) = p.eval inputs i := by
  induction q with
  | nil => intro i; simp [append]
  | @step s q g ih =>
    intro i
    simpa only [append, oldIndex_succ, eval_step_succ] using ih i

omit [Field F] in
@[simp] theorem cost_append {r s : ℕ} (p : Program F Input r) (q : Program F Input s) :
    (p.append q).cost = p.cost + q.cost := by
  induction q with
  | nil => simp [append, cost]
  | @step s q g ih => simp [append, ih, Nat.add_assoc]

end Program

inductive Expression (F Input : Type*) where
  | constant : F → Expression F Input
  | input : Input → Expression F Input
  | add : Expression F Input → Expression F Input → Expression F Input
  | sub : Expression F Input → Expression F Input → Expression F Input
  | mul : Expression F Input → Expression F Input → Expression F Input

namespace Expression

variable {F : Type*} [Field F] {Input : Type*}

def cost : Expression F Input → ℕ
  | .constant _ => 0
  | .input _ => 0
  | .add e f => e.cost + f.cost + 1
  | .sub e f => e.cost + f.cost + 1
  | .mul e f => e.cost + f.cost + 1

def eval (inputs : Input → F) : Expression F Input → F
  | .constant z => z
  | .input i => inputs i
  | .add e f => e.eval inputs + f.eval inputs
  | .sub e f => e.eval inputs - f.eval inputs
  | .mul e f => e.eval inputs * f.eval inputs

-- Keep the matcher name referenced by existing compiled modules.
set_option linter.auxLemma false in
abbrev eval.match_1 := @cost.match_1

structure Compiled (e : Expression F Input) where
  registers : ℕ
  program : Program F Input registers
  output : Fin registers
  correct : ∀ inputs, program.eval inputs output = e.eval inputs
  cost_eq : program.cost = e.cost

def compile : (e : Expression F Input) → Compiled e
  | .constant z =>
    { registers := 1
      program := Program.nil.step (.constant z)
      output := 0
      correct := fun _ => rfl
      cost_eq := rfl }
  | .input i =>
    { registers := 1
      program := Program.nil.step (.input i)
      output := 0
      correct := fun _ => rfl
      cost_eq := rfl }
  | .add e f =>
    let p := compile e
    let q := compile f
    { registers := p.registers + q.registers + 1
      program := (p.program.append q.program).step
        (.add (Program.oldIndex _ _ p.output) (Program.newIndex _ _ q.output))
      output := 0
      correct := by
        intro inputs
        simp only [Program.eval_step_zero, Gate.eval, Program.eval_append_old,
          Program.eval_append_new, p.correct, q.correct, eval]
      cost_eq := by
        simp only [Program.cost_step, Program.cost_append, Gate.cost, p.cost_eq, q.cost_eq, cost] }
  | .sub e f =>
    let p := compile e
    let q := compile f
    { registers := p.registers + q.registers + 1
      program := (p.program.append q.program).step
        (.sub (Program.oldIndex _ _ p.output) (Program.newIndex _ _ q.output))
      output := 0
      correct := by
        intro inputs
        simp only [Program.eval_step_zero, Gate.eval, Program.eval_append_old,
          Program.eval_append_new, p.correct, q.correct, eval]
      cost_eq := by
        simp only [Program.cost_step, Program.cost_append, Gate.cost, p.cost_eq, q.cost_eq, cost] }
  | .mul e f =>
    let p := compile e
    let q := compile f
    { registers := p.registers + q.registers + 1
      program := (p.program.append q.program).step
        (.mul (Program.oldIndex _ _ p.output) (Program.newIndex _ _ q.output))
      output := 0
      correct := by
        intro inputs
        simp only [Program.eval_step_zero, Gate.eval, Program.eval_append_old,
          Program.eval_append_new, p.correct, q.correct, eval]
      cost_eq := by
        simp only [Program.cost_step, Program.cost_append, Gate.cost, p.cost_eq, q.cost_eq, cost] }

end Expression
end MatrixMultiplication.Arithmetic

namespace LinearAlgebra.SpectralBooks

open MatrixMultiplication.Arithmetic MvPolynomial

variable {F I : Type*} [Field F]

/-- The formal polynomial represented by an arithmetic expression. Kept with `Expression.cost`
so Lean compiles the two recursions with the same matcher as the ArithmeticHierarchy challenge. -/
def expressionPolynomial : Expression F I → MvPolynomial I F
  | .constant z => C z
  | .input i => X i
  | .add e f => expressionPolynomial e + expressionPolynomial f
  | .sub e f => expressionPolynomial e - expressionPolynomial f
  | .mul e f => expressionPolynomial e * expressionPolynomial f

end LinearAlgebra.SpectralBooks

end

end OAI
end
end

-- PART OAI.SpectralParts.P16
section


-- MODULE OAI.Fused.B0049
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.TrivialSlots
section
/-! # Extending a tensor by one-dimensional slots -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

open scoped BigOperators Classical
universe v u w z

noncomputable section

variable {S : Type u} (O : Type z) {K : Type w}

/-- Adjoin one scalar leg at every site outside the occupied set. -/
def withTrivial (X : Raw.{v} S K) : Raw.{v} (S ⊕ O) K where
  Leg := Sum.elim X.Leg (fun _ => PUnit)
  finiteLeg := Sum.rec (fun s => X.finiteLeg s) (fun _ => inferInstanceAs (Fintype PUnit))
  coeff x := X.coeff (fun s => x (.inl s))

/-- Reading the occupied coordinates is a bijection on basis positions. -/
def withTrivialIndex (X : Raw.{v} S K) :
    (∀ i, (withTrivial O X).Leg i) ≃ (∀ s, X.Leg s) where
  toFun x s := x (.inl s)
  invFun x := Sum.rec x fun _ => PUnit.unit
  left_inv x := by funext i; cases i <;> rfl
  right_inv _ := rfl

variable [Fintype S] [Fintype O] [CommSemiring K]

/-- A restriction on the occupied sites acts as identity on the scalar slots. -/
theorem withTrivial_restricts {X Y : Raw.{v} S K} (h : X.Restricts Y) :
    (withTrivial O X).Restricts (withTrivial O Y) := by
  classical
  let : DecidableEq (S ⊕ O) := Classical.decEq _
  obtain ⟨M, hM⟩ := h
  let N (i : S ⊕ O) : (withTrivial O X).Leg i → (withTrivial O Y).Leg i → K :=
    match i with
    | .inl s => M s
    | .inr _ => fun _ _ => 1
  refine ⟨N, fun x => ?_⟩
  rw [show (withTrivial O X).coeff x = _ from hM (fun s => x (.inl s))]
  exact Fintype.sum_equiv (withTrivialIndex O Y).symm _ _ (fun a => by
    simp [withTrivialIndex, withTrivial, Fintype.prod_sum_type, N]
    rfl)

/-- Extension preserves grouped tensor products up to local reindexing. -/
theorem withTrivial_mul_equivalent (X Y : Raw.{v} S K) :
    (withTrivial O (mul X Y)).Equivalent (mul (withTrivial O X) (withTrivial O Y)) := by
  let e (i : S ⊕ O) : (withTrivial O (mul X Y)).Leg i ≃
      (mul (withTrivial O X) (withTrivial O Y)).Leg i := match i with
    | .inl _ => Equiv.refl _
    | .inr _ => ⟨fun _ => (PUnit.unit, PUnit.unit), fun _ => PUnit.unit, fun _ => rfl, fun _ => rfl⟩
  exact reindex_equivalent e (fun _ => rfl)

theorem withTrivial_one_equivalent :
    (withTrivial O (one S K : Raw.{v} S K)).Equivalent (one (S ⊕ O) K) := by
  apply reindex_equivalent (fun i => ?_)
  · intro x; rfl
  · cases i <;> exact Equiv.refl _

end
end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TrivialSlotsAdd
section
/-! # Direct sums with one-dimensional slots

On each unoccupied site the local addition map sends both scalar blocks
to the single scalar slot. The occupied sites retain their two blocks.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

open scoped BigOperators Classical
universe v u w z

variable {S : Type u} (O : Type z) {K : Type w} [Fintype S] [Fintype O] [CommSemiring K]

/-- Extension by scalar slots takes a direct sum on the occupied sites to a
restriction of the direct sum on all sites. -/
theorem withTrivial_add_restricts (X Y : Raw.{v} S K) :
    (withTrivial O (add X Y)).Restricts (add (withTrivial O X) (withTrivial O Y)) := by
  classical
  let : DecidableEq (S ⊕ O) := Classical.decEq _
  let M (i : S ⊕ O) : (withTrivial O (add X Y)).Leg i →
      (add (withTrivial O X) (withTrivial O Y)).Leg i → K := match i with
    | .inl _ => fun x a => if a = x then 1 else 0
    | .inr _ => fun _ _ => 1
  refine ⟨M, fun x => ?_⟩
  change sumCoeff X.coeff Y.coeff (fun s => x (.inl s)) =
    ∑ a, sumCoeff (withTrivial O X).coeff (withTrivial O Y).coeff a *
      ∏ i, M i (x i) (a i)
  simp only [sumCoeff, add_mul, Finset.sum_add_distrib]
  rw [sum_pushCoeff_mul, sum_pushCoeff_mul]
  have weight {B : S → Type v} (a b : ∀ i, B i) (q : K) :
      (@ite K (a = b) (Classical.propDecidable _) q 0) = q * ∏ i, (if a i = b i then (1 : K) else 0) := by
    simp [Fintype.prod_boole, ← funext_iff, mul_ite]
  congr 1
  · unfold pushCoeff
    refine Fintype.sum_equiv (withTrivialIndex O X).symm _ _ (fun a => ?_)
    simp only [withTrivial, withTrivialIndex, Fintype.prod_sum_type, M, Finset.prod_const_one,
      mul_one]
    exact weight (B := fun s => X.Leg s ⊕ Y.Leg s) (fun s => .inl (a s)) (fun s => x (.inl s)) (X.coeff a)
  · unfold pushCoeff
    refine Fintype.sum_equiv (withTrivialIndex O Y).symm _ _ (fun a => ?_)
    simp only [withTrivial, withTrivialIndex, Fintype.prod_sum_type, M, Finset.prod_const_one,
      mul_one]
    exact weight (B := fun s => X.Leg s ⊕ Y.Leg s) (fun s => .inr (a s)) (fun s => x (.inl s)) (Y.coeff a)

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0082x2
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementNewWeightPadding
section
/-! # Removing the padded exterior indices after tree replacement

An exterior assignment outside the original alphabet has an illegal label at
the tail stub of some wire. The open value of its patch is zero, so the entire
product vanishes. On the remaining assignments restriction of the alphabet is
a bijection, including when there are no exterior wires.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped Classical BigOperators

namespace PortGraph.StubPairing

universe u
variable {J : Type u} {S : J → Type u} [Fintype J]
variable (C : StubPairing S) {R : Type*} [CommSemiring R] {q D : ℕ}

/-- Restrict the exterior state sum to the embedded original alphabet. -/
theorem sum_boundary_castLE (hq : q ≤ D) (U : (j : J) → (S j → Fin D) → R)
    (hzero : ∀ j y s, q ≤ (y s).val → U j y = 0) :
    (∑ x : C.Wire → Fin D, ∏ j, U j (fun s => x (C.ends.symm ⟨j,s⟩).1)) =
      ∑ x : C.Wire → Fin q, ∏ j, U j (fun s => (x (C.ends.symm ⟨j,s⟩).1).castLE hq) := by
  symm
  let emb (x : C.Wire → Fin q) (e : C.Wire) := (x e).castLE hq
  apply Fintype.sum_of_injective emb
  · intro x y h
    funext e
    exact Fin.castLE_injective hq (congrFun h e)
  · intro y hy
    have hex : ∃ e, q ≤ (y e).val := by
      by_contra! h
      exact hy ⟨fun e => ⟨(y e).val,h e⟩,rfl⟩
    obtain ⟨e,he⟩ := hex
    let p := C.ends (e,false)
    apply Finset.prod_eq_zero (Finset.mem_univ p.1)
    apply hzero p.1 _ p.2
    simpa [p] using he
  · intro x
    rfl

/-- Replace the open evaluations by their original-alphabet values when they
agree on embedded tuples and vanish on every out-of-range tuple. -/
theorem sum_boundary_eq_original (hq : q ≤ D) (U : (j : J) → (S j → Fin D) → R)
    (V : (j : J) → (S j → Fin q) → R)
    (hzero : ∀ j y s, q ≤ (y s).val → U j y = 0)
    (hlegal : ∀ j x, U j (fun s => (x s).castLE hq) = V j x) :
    (∑ x : C.Wire → Fin D, ∏ j, U j (fun s => x (C.ends.symm ⟨j,s⟩).1)) =
      ∑ x : C.Wire → Fin q, ∏ j, V j (fun s => x (C.ends.symm ⟨j,s⟩).1) := by
  rw [C.sum_boundary_castLE hq U hzero]
  exact Finset.sum_congr rfl (fun x _ => Finset.prod_congr rfl (fun j _ =>
    hlegal j (fun s => x (C.ends.symm ⟨j,s⟩).1)))

end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementDecoder
section
/-! # Decoding a locally labelled tree replacement

The template index contains both the old patch record and its chosen list index.
A vertex of the new graph gives only its template index and its role. The port
numbers at that role determine which actual ports are internal and which are old
stubs. The two ends of each wire then check the internal pairing or the old
edge predicate. We allow the same template to occur in several components.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph

/-- Combinatorial data fixed for a record and list index. The root here orients
the parent paths in the *tree*; a marked root of the whole map may be tracked
by the vertex type test. -/
structure ReplacementTemplate where
  Role : Type*
  Wire : Type*
  Stub : Type*
  graph : PortGraph Role Wire
  root : Role
  tree : RootedTreeData graph root
  attach : Stub → Role
  direction : Stub → Bool

namespace ReplacementTemplate

variable {J : Type*} (T : J → ReplacementTemplate)

/-- A named end of an internal wire or an old stub of a replacement. -/
abbrev End := ((Σ j, (T j).Wire) × Bool) ⊕ (Σ j, (T j).Stub)

/-- Each end belongs to a specified role of a specified template. -/
def owner : End T → Σ j, (T j).Role
  | .inl (⟨j, d⟩, b) => ⟨j, (T j).graph.vertex d b⟩
  | .inr ⟨j, s⟩ => ⟨j, (T j).attach s⟩

/-- Actual directions must agree with internal directions and with the saved
directions on old stubs. -/
def side : End T → Bool
  | .inl (_, b) => b
  | .inr ⟨j, s⟩ => (T j).direction s

abbrev RolePort (a : Σ j, (T j).Role) := {u : End T // owner T u = a}

/-- The fixed port order at a tree role. -/
abbrev Numbering := (a : Σ j, (T j).Role) → RolePort T a ↪ Fin 4

variable {V E : Type*} {H : PortGraph V E} (num : H.FourPortNumbering)
  (slot : Numbering T) (z : V → Σ j, (T j).Role)

/-- At each role the occupied numbered slots and their directions agree.
The mark and the other vertex tests on a record can be checked separately. -/
def VertexTest (v : V) : Prop :=
  ∀ (i : Fin 4) (b : Bool),
    (∃ p : H.Port v, num v p = i ∧ p.val.2 = b) ↔
      ∃ u : RolePort T (z v), slot _ u = i ∧ side T u.val = b

variable {T num slot z} (hv : ∀ v, VertexTest T num slot z v)

/-- The role and the actual port number recover the named end at a dart. -/
def readPort {v : V} (p : H.Port v) : RolePort T (z v) :=
  ((hv v _ _).mp ⟨p, rfl, rfl⟩).choose

theorem readPort_spec {v : V} (p : H.Port v) :
    slot _ (readPort hv p) = num v p ∧ side T (readPort hv p).val = p.val.2 :=
  ((hv v _ _).mp ⟨p, rfl, rfl⟩).choose_spec

/-- Every prescribed port occurs once at its role in the actual graph. -/
theorem readPort_bijective (v : V) :
    Function.Bijective (fun p : H.Port v => readPort hv p) := by
  constructor
  · intro p q he
    exact (num v).injective (((readPort_spec hv p).1.symm.trans
      (congrArg (slot _) he)).trans (readPort_spec hv q).1)
  · intro u
    obtain ⟨p, hp, _⟩ := (hv v _ _).mpr ⟨u, rfl, rfl⟩
    exact ⟨p, (slot _).injective ((readPort_spec hv p).1.trans hp)⟩

/-- The actual wire and side suffice to read an endpoint. -/
def readEnd (e : E) (b : Bool) : End T :=
  (readPort hv (⟨(e, b), rfl⟩ : H.Port (H.vertex e b))).val

theorem owner_readEnd (e : E) (b : Bool) :
    owner T (readEnd hv e b) = z (H.vertex e b) :=
  (readPort hv (⟨(e, b), rfl⟩ : H.Port (H.vertex e b))).property

theorem readEnd_at {v : V} (p : H.Port v) :
    readEnd hv p.val.1 p.val.2 = (readPort hv p).val := by
  obtain ⟨⟨e, b⟩, rfl⟩ := p
  rfl

/-- The external predicate reads the two old stubs in tail-to-head order.
The separate patch identifier discards the list index. -/
def PairTest {I : Type*} (patchId : J → I) (oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop)
    (u w : End T) : Prop :=
  match u, w with
  | .inl (d, b), .inl (d', b') => d = d' ∧ b = false ∧ b' = true
  | .inr s, .inr t => patchId s.1 ≠ patchId t.1 ∧ oldEdge s t
  | _, _ => False

variable {I : Type*} {patchId : J → I} {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))

include he in
/-- Internal labels at the two ends of a wire determine each other. -/
theorem internal_iff (e : E) (d : Σ j, (T j).Wire) (b : Bool) :
    readEnd hv e false = .inl (d, false) ↔ readEnd hv e b = .inl (d, b) := by
  cases b with
  | false => rfl
  | true =>
    have h := he e
    cases ht : readEnd hv e false with
    | inl t =>
      obtain ⟨a, c⟩ := t
      cases hh : readEnd hv e true with
      | inl q =>
        obtain ⟨a', c'⟩ := q
        simp only [ht, hh, PairTest] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp
      | inr q => simp [ht, hh, PairTest] at h
    | inr t =>
      cases hh : readEnd hv e true <;> simp_all [PairTest]

/-- The vertices advertising a given record/list index, grouped by role. -/
abbrev TaggedVertex (j : J) := (w : (T j).Role) × {v : V // z v = ⟨j, w⟩}

/-- The actual internal wires advertising the prescribed index, grouped by
internal wire name. -/
abbrev TaggedWire (j : J) := (d : (T j).Wire) ×
  {e : E // readEnd hv e false = .inl (⟨j, d⟩, false)}

include he in
theorem tagged_incidence {j : J} (a : TaggedWire hv j) (b : Bool) :
    z (H.vertex a.2.val b) = ⟨j, (T j).graph.vertex a.1 b⟩ := by
  rw [← owner_readEnd hv, (internal_iff hv he _ _ b).mp a.2.property]
  rfl

/-- The graph on all vertices advertising the same record and list index,
retaining precisely wires recognized as internal. -/
def internalGraph (j : J) : PortGraph (TaggedVertex (T := T) (z := z) j) (TaggedWire hv j) where
  tail a := ⟨_, H.tail a.2.val, tagged_incidence hv he a false⟩
  head a := ⟨_, H.head a.2.val, tagged_incidence hv he a true⟩

theorem tagged_vertex {j : J} (a : TaggedWire hv j) (b : Bool) :
    (internalGraph hv he j).vertex a b =
      ⟨(T j).graph.vertex a.1 b, H.vertex a.2.val b, tagged_incidence hv he a b⟩ := by
  cases b <;> rfl

theorem taggedVertex_ext {j : J} {x y : TaggedVertex (T := T) (z := z) j}
    (h : x.2.val = y.2.val) : x = y := by
  obtain ⟨a, v, ha⟩ := x
  obtain ⟨b, w, hb⟩ := y
  obtain rfl : v = w := h
  obtain rfl : a = b := Sigma.mk.inj_iff.mp (ha.symm.trans hb) |>.2 |> eq_of_heq
  rfl

/-- The vertex slot test supplies all the lifts required by the local tree
cover. No assumption on the global components of the decorated graph enters. -/
def covering (j : J) : Covering (internalGraph hv he j) (T j).graph where
  vertexName x := x.1
  edgeName a := a.1
  incidence a b := by rw [tagged_vertex]
  lift d b x hx := by
    obtain ⟨w, v, hz⟩ := x
    change w = _ at hx
    subst w
    let target : RolePort T (z v) := ⟨.inl (⟨j,d⟩, b), hz.symm⟩
    obtain ⟨p, hp⟩ := (readPort_bijective hv v).2 target
    change readPort hv p = target at hp
    have hb : p.val.2 = b := by
      rw [← (readPort_spec hv p).2, hp]
      rfl
    have hc : readEnd hv p.val.1 b = .inl (⟨j,d⟩, b) := by
      exact (congrArg (readEnd hv p.val.1) hb.symm).trans ((readEnd_at hv p).trans
        (congrArg Subtype.val hp))
    let a : TaggedWire hv j := ⟨d, p.val.1, (internal_iff hv he _ _ b).mpr hc⟩
    refine ⟨a, ⟨taggedVertex_ext ?_, rfl⟩, ?_⟩
    · rw [tagged_vertex]
      exact hb ▸ p.property
    · rintro ⟨d', e, ht⟩ ⟨h₁, h₂⟩
      change d' = d at h₂
      subst d'
      rw [tagged_vertex] at h₁
      have hve : H.vertex e b = v := congrArg (fun x => x.2.val) h₁
      let q : H.Port v := ⟨(e,b), hve⟩
      have hq : readPort hv q = target := Subtype.ext
        ((readEnd_at hv q).symm.trans ((internal_iff hv he e _ b).mp ht))
      have eqp := (readPort_bijective hv v).1 (hq.trans hp.symm)
      have eqe : e = p.val.1 := congrArg (fun k : H.Port v => k.val.1) eqp
      subst e
      rfl

/-- Every internal component contains exactly one copy of every role and
internal wire in its selected tree. -/
theorem component_bijections {j : J} (v : TaggedVertex (T := T) (z := z) j) :
    Function.Bijective (fun x : (internalGraph hv he j).ComponentVertex v => x.val.1) ∧
    Function.Bijective (fun a : (internalGraph hv he j).ComponentEdge v => a.val.1) :=
  (covering hv he j).bijective_component_names_of_tree (T j).tree v

/-- A copy of a template is indexed by the actual vertex carrying its root
role. This distinguishes disconnected uses of the very same record and index. -/
abbrev Copies (z : V → Σ j, (T j).Role) := (j : J) × {v : V // z v = ⟨j, (T j).root⟩}

private theorem walk_symm {A B : Type*} {G : PortGraph A B} {x y : A}
    (h : Relation.ReflTransGen G.Adj x y) : Relation.ReflTransGen G.Adj y x := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih =>
    obtain ⟨e, b, ha, hb⟩ := hadj
    exact (Relation.ReflTransGen.single ⟨e, !b, hb, by simpa using ha⟩).trans ih

abbrev Root (j : J) := {v : V // z v = ⟨j, (T j).root⟩}

abbrev atRoot {j : J} (r : Root (z := z) j) : TaggedVertex (z := z) j :=
  ⟨(T j).root, r⟩

theorem uniqueRoot {j : J} (v : TaggedVertex (z := z) j) :
    ∃! r : Root (z := z) j, Relation.ReflTransGen (internalGraph hv he j).Adj v (atRoot r) := by
  let G := internalGraph hv he j
  have h := (component_bijections hv he v).1
  obtain ⟨⟨⟨w, x, hx⟩, hr⟩, hw⟩ := h.2 (T j).root
  change w = (T j).root at hw
  subst w
  refine ⟨⟨x,hx⟩, hr, fun r' hr' => ?_⟩
  have eqv := h.1 (a₁ := (⟨atRoot r', hr'⟩ : G.ComponentVertex v))
    (a₂ := ⟨atRoot ⟨x,hx⟩, hr⟩) rfl
  exact Subtype.ext (congrArg (fun u => u.val.2.val) eqv)

def rootOf {j : J} (x : TaggedVertex (z := z) j) : Root (z := z) j :=
  (uniqueRoot hv he x).choose

theorem rootOf_iff {j : J} (x : TaggedVertex (z := z) j) (r : Root (z := z) j) :
    rootOf hv he x = r ↔ Relation.ReflTransGen (internalGraph hv he j).Adj (atRoot r) x := by
  constructor
  · rintro rfl
    exact walk_symm (uniqueRoot hv he x).choose_spec.1
  · intro h
    exact ((uniqueRoot hv he x).choose_spec.2 r (walk_symm h)).symm

private theorem rootOf_eq_of_walk {j : J} {x y : TaggedVertex (z := z) j}
    (h : Relation.ReflTransGen (internalGraph hv he j).Adj x y) : rootOf hv he y = rootOf hv he x :=
  (rootOf_iff hv he _ _).mpr (((rootOf_iff hv he x _).mp rfl).trans h)

/-- Within one tag, the root copy together with a role is a complete coordinate
for an actual vertex. -/
def tagVertexEquiv (j : J) :
    TaggedVertex (z := z) j ≃ Root (z := z) j × (T j).Role :=
  Equiv.ofBijective (fun x => (rootOf hv he x, x.1)) <| by
    constructor
    · intro x y h
      let r := rootOf hv he x
      have hx := (rootOf_iff hv he x r).mp rfl
      have hy := (rootOf_iff hv he y r).mp (congrArg Prod.fst h).symm
      have hi := (component_bijections hv he (atRoot r)).1.1
        (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (congrArg Prod.snd h)
      exact congrArg Subtype.val hi
    · rintro ⟨r,w⟩
      obtain ⟨⟨v, hr⟩, hw⟩ := (component_bijections hv he (atRoot r)).1.2 w
      exact ⟨v, Prod.ext ((rootOf_iff hv he _ _).mpr hr) hw⟩

def tagWireEquiv (j : J) :
    TaggedWire hv j ≃ Root (z := z) j × (T j).Wire :=
  let G := internalGraph hv he j
  Equiv.ofBijective (fun e => (rootOf hv he (G.tail e), e.1)) <| by
    constructor
    · intro e f h
      let r := rootOf hv he (G.tail e)
      have hx := (rootOf_iff hv he (G.tail e) r).mp rfl
      have hy := (rootOf_iff hv he (G.tail f) r).mp (congrArg Prod.fst h).symm
      have hi := (component_bijections hv he (atRoot r)).2.1
        (a₁ := ⟨e, hx⟩) (a₂ := ⟨f, hy⟩) (congrArg Prod.snd h)
      exact congrArg Subtype.val hi
    · rintro ⟨r,w⟩
      obtain ⟨⟨a, hr⟩, hw⟩ := (component_bijections hv he (atRoot r)).2.2 w
      exact ⟨a, Prod.ext ((rootOf_iff hv he _ _).mpr hr) hw⟩

def groupCopies {F : J → Type*} :
    ((j : J) × (Root (z := z) j × F j)) ≃ ((c : Copies (T := T) z) × F c.1) where
  toFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def allTaggedVertices : ((j : J) × TaggedVertex (z := z) j) ≃ V :=
  Equiv.ofBijective (fun x => x.2.2.val) <| by
    constructor
    · rintro ⟨j,w,v,hv'⟩ ⟨k,t,u,hu⟩ h
      change v = u at h
      subst u
      cases hv'.symm.trans hu
      rfl
    · intro v
      exact ⟨⟨(z v).1, (z v).2, v, rfl⟩, rfl⟩

/-- Vertex coordinates in disjoint copies of the selected replacement trees. -/
def vertexEquiv : V ≃ ((c : Copies (T := T) z) × (T c.1).Role) :=
  allTaggedVertices.symm.trans ((Equiv.sigmaCongrRight (tagVertexEquiv hv he)).trans groupCopies)

private theorem vertexEquiv_tagged {j : J} (x : TaggedVertex (z := z) j) :
    vertexEquiv hv he x.2.val = ⟨⟨j, rootOf hv he x⟩, x.1⟩ := by
  change vertexEquiv hv he (allTaggedVertices (z := z) ⟨j,x⟩) = _
  simp only [vertexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The patch tag and role read from the decoded vertex are exactly the advertised ones. -/
theorem vertexEquiv_role (v : V) :
    (⟨(vertexEquiv hv he v).1.1, (vertexEquiv hv he v).2⟩ : Σ j, (T j).Role) = z v := by
  rw [vertexEquiv_tagged hv he (⟨(z v).2,v,rfl⟩ : TaggedVertex (z := z) (z v).1)]

abbrev InsideEdge := {e : E // ∃ d, readEnd hv e false = .inl (d, false)}

abbrev OutsideEdge := {e : E // ∃ s, readEnd hv e false = .inr s}

def allTaggedWires : ((j : J) × TaggedWire hv j) ≃ InsideEdge hv :=
  Equiv.ofBijective (fun x => ⟨x.2.2.val, ⟨⟨x.1,x.2.1⟩, x.2.2.property⟩⟩) <| by
    constructor
    · rintro ⟨j,d,e,ha⟩ ⟨k,f,u,hb⟩ h
      have eqe : e = u := congrArg Subtype.val h
      subst u
      have eqd := congrArg Prod.fst (Sum.inl.inj (ha.symm.trans hb))
      cases eqd
      rfl
    · rintro ⟨e, ⟨⟨j,d⟩, hd⟩⟩
      exact ⟨⟨j, d, e, hd⟩, rfl⟩

/-- Wire coordinates in the same disjoint family of copies. -/
def wireEquiv : InsideEdge hv ≃ ((c : Copies (T := T) z) × (T c.1).Wire) :=
  (allTaggedWires hv).symm.trans ((Equiv.sigmaCongrRight (tagWireEquiv hv he)).trans groupCopies)

private theorem wireEquiv_tagged {j : J} (a : TaggedWire hv j) :
    wireEquiv hv he (allTaggedWires hv ⟨j,a⟩) =
      ⟨⟨j, rootOf hv he ((internalGraph hv he j).tail a)⟩,a.1⟩ := by
  simp only [wireEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Forgetting the copy of an internal wire gives the wire name and side
prescribed by the actual vertex role. -/
theorem readEnd_wire (e : InsideEdge hv) (b : Bool) :
    readEnd hv e.val b = .inl (⟨(wireEquiv hv he e).1.1, (wireEquiv hv he e).2⟩, b) := by
  obtain ⟨⟨j,a⟩, rfl⟩ := (allTaggedWires hv).surjective e
  rw [wireEquiv_tagged]
  exact (internal_iff hv he _ _ b).mp a.2.property

/-- Internal vertex and wire coordinates preserve both endpoint incidences. -/
theorem wire_incidence (e : InsideEdge hv) (b : Bool) :
    vertexEquiv hv he (H.vertex e.val b) =
      ⟨(wireEquiv hv he e).1, (T _).graph.vertex (wireEquiv hv he e).2 b⟩ := by
  obtain ⟨⟨j,a⟩, rfl⟩ := (allTaggedWires hv).surjective e
  let G := internalGraph hv he j
  have hw : rootOf hv he (G.vertex a b) = rootOf hv he (G.tail a) := by
    apply rootOf_eq_of_walk
    cases b with
    | false => exact .refl
    | true => exact .single ⟨a, false, rfl, rfl⟩
  have hv' := vertexEquiv_tagged hv he (G.vertex a b)
  rw [hw] at hv'
  rw [show G.vertex a b = _ from tagged_vertex hv he a b] at hv'
  rw [wireEquiv_tagged]
  exact hv'


/-- Delete the stub-to-stub wires, keeping all actual vertices. -/
def internalSubgraph : PortGraph V (InsideEdge hv) where
  tail e := H.tail e.val
  head e := H.head e.val

private theorem internalSubgraph_vertex (e : InsideEdge hv) (b : Bool) :
    (internalSubgraph hv).vertex e b = H.vertex e.val b := by cases b <;> rfl

/-- Two actual vertices receive the same copy index precisely when they
belong to the same component after deleting the external wires. -/
theorem same_copy_iff (v w : V) :
    (vertexEquiv hv he v).1 = (vertexEquiv hv he w).1 ↔
      Relation.ReflTransGen (internalSubgraph hv).Adj v w := by
  constructor
  · intro h
    obtain ⟨⟨j,x⟩,rfl⟩ := (allTaggedVertices (z := z)).surjective v
    obtain ⟨⟨k,y⟩,rfl⟩ := (allTaggedVertices (z := z)).surjective w
    change (vertexEquiv hv he x.2.val).1 = (vertexEquiv hv he y.2.val).1 at h
    rw [vertexEquiv_tagged, vertexEquiv_tagged] at h
    obtain rfl : j = k := congrArg Sigma.fst h
    have hr : rootOf hv he x = rootOf hv he y := (Sigma.mk.inj_iff.mp h).2.eq
    have hxy := (walk_symm ((rootOf_iff hv he x _).mp hr)).trans ((rootOf_iff hv he y _).mp rfl)
    apply Relation.ReflTransGen.lift (fun v : TaggedVertex (z := z) j => v.2.val) _ _ _ hxy
    rintro u v ⟨e,b,h₁,h₂⟩
    refine ⟨allTaggedWires hv ⟨j,e⟩, b, ?_, ?_⟩
    · rw [internalSubgraph_vertex]
      rw [tagged_vertex] at h₁
      exact congrArg (fun v => v.2.val) h₁
    · rw [internalSubgraph_vertex]
      rw [tagged_vertex] at h₂
      exact congrArg (fun v => v.2.val) h₂
  · intro h
    induction h with
    | refl => rfl
    | tail _ hs ih =>
      obtain ⟨e,b,rfl,rfl⟩ := hs
      apply ih.trans
      rw [internalSubgraph_vertex, internalSubgraph_vertex, wire_incidence, wire_incidence]

/-- Every actual wire is classified exactly once by its tail role. -/
def edgePartition : OutsideEdge hv ⊕ InsideEdge hv ≃ E :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) <| by
    have disj {e : E} (ha : ∃ s, readEnd hv e false = .inr s)
        (hb : ∃ d, readEnd hv e false = .inl (d,false)) : False := by
      obtain ⟨s,hs⟩ := ha
      obtain ⟨d,hd⟩ := hb
      simp [hs] at hd
    constructor
    · rintro (⟨e,ha⟩ | ⟨e,ha⟩) (⟨u,hb⟩ | ⟨u,hb⟩) h <;>
        change e = u at h <;> subst u
      · rfl
      · exact (disj ha hb).elim
      · exact (disj hb ha).elim
      · rfl
    · intro e
      cases h : readEnd hv e false with
      | inl p =>
        obtain ⟨d,b⟩ := p
        have hd := (readPort_spec hv (⟨(e,false),rfl⟩ : H.Port (H.tail e))).2
        change side T (readEnd hv e false) = false at hd
        rw [h] at hd
        change b = false at hd
        subst b
        exact ⟨.inr ⟨e, d, h⟩, rfl⟩
      | inr s => exact ⟨.inl ⟨e, s, h⟩, rfl⟩

include he in
theorem external_iff (e : E) (b : Bool) :
    (∃ s, readEnd hv e false = .inr s) ↔ ∃ s, readEnd hv e b = .inr s := by
  cases b with
  | false => rfl
  | true =>
    have h := he e
    cases ht : readEnd hv e false <;> cases hh : readEnd hv e true <;> simp_all [PairTest]

abbrev TaggedStub (j : J) := (s : (T j).Stub) ×
  {p : E × Bool // readEnd hv p.1 p.2 = .inr ⟨j,s⟩}

def taggedStubVertex {j : J} (a : TaggedStub hv j) : TaggedVertex (z := z) j :=
  ⟨(T j).attach a.1, H.vertex a.2.val.1 a.2.val.2, by
    rw [← owner_readEnd hv, a.2.property]
    rfl⟩

theorem dart_injective_at {p q : E × Bool}
    (h : H.vertex p.1 p.2 = H.vertex q.1 q.2) (hc : readEnd hv p.1 p.2 = readEnd hv q.1 q.2) :
    p = q := by
  let u : H.Port (H.vertex q.1 q.2) := ⟨p, h⟩
  let w : H.Port (H.vertex q.1 q.2) := ⟨q, rfl⟩
  have heq : readPort hv u = readPort hv w := Subtype.ext
    (((readEnd_at hv u).symm.trans hc).trans (readEnd_at hv w))
  exact congrArg Subtype.val ((readPort_bijective hv _).1 heq)

def tagStubEquiv (j : J) :
    TaggedStub hv j ≃ Root (z := z) j × (T j).Stub :=
  Equiv.ofBijective (fun a => (rootOf hv he (taggedStubVertex hv a), a.1)) <| by
    constructor
    · rintro ⟨s,p,hp⟩ ⟨t,q,hq⟩ h
      have hst : s = t := congrArg Prod.snd h
      subst t
      let x : TaggedStub hv j := ⟨s,p,hp⟩
      let y : TaggedStub hv j := ⟨s,q,hq⟩
      have hroots : rootOf hv he (taggedStubVertex hv x) = rootOf hv he (taggedStubVertex hv y) :=
        congrArg Prod.fst h
      have hxy : taggedStubVertex hv x = taggedStubVertex hv y :=
        (tagVertexEquiv hv he j).injective (Prod.ext hroots rfl)
      have eqp := dart_injective_at hv (congrArg (fun a => a.2.val) hxy) (hp.trans hq.symm)
      subst q
      rfl
    · rintro ⟨r,s⟩
      obtain ⟨⟨w,v,hz⟩, h⟩ := (tagVertexEquiv hv he j).surjective (r,(T j).attach s)
      have hw : w = (T j).attach s := congrArg Prod.snd h
      subst w
      let u : RolePort T (z v) := ⟨.inr ⟨j,s⟩, hz.symm⟩
      obtain ⟨p, hp⟩ := (readPort_bijective hv v).2 u
      have hc := (readEnd_at hv p).trans (congrArg Subtype.val hp)
      let a : TaggedStub hv j := ⟨s,p.val,hc⟩
      have ha : taggedStubVertex hv a = ⟨(T j).attach s, v, hz⟩ := taggedVertex_ext p.property
      exact ⟨a, Prod.ext ((congrArg (rootOf hv he) ha).trans (congrArg Prod.fst h)) rfl⟩

def allTaggedStubs : ((j : J) × TaggedStub hv j) ≃ (OutsideEdge hv × Bool) :=
  Equiv.ofBijective
    (fun x => (⟨x.2.2.val.1, (external_iff hv he _ _).mpr ⟨⟨x.1,x.2.1⟩, x.2.2.property⟩⟩,
      x.2.2.val.2)) <| by
    constructor
    · rintro ⟨j,s,⟨e,b⟩,ha⟩ ⟨k,t,⟨f,c⟩,hb⟩ h
      have hef : e = f := congrArg (fun p => p.1.val) h
      have hbc : b = c := congrArg Prod.snd h
      subst f
      subst c
      cases Sum.inr.inj (ha.symm.trans hb)
      rfl
    · rintro ⟨⟨e,h⟩,b⟩
      obtain ⟨⟨j,s⟩, hs⟩ := (external_iff hv he e b).mp h
      exact ⟨⟨j,s,(e,b),hs⟩, rfl⟩

/-- The two ends of all exterior wires are exactly the old stubs, one of
each in each reconstructed copy. -/
def endsEquiv : OutsideEdge hv × Bool ≃ ((c : Copies (T := T) z) × (T c.1).Stub) :=
  (allTaggedStubs hv he).symm.trans ((Equiv.sigmaCongrRight (tagStubEquiv hv he)).trans groupCopies)

private theorem endsEquiv_tagged {j : J} (a : TaggedStub hv j) :
    endsEquiv hv he (allTaggedStubs hv he ⟨j,a⟩) =
      ⟨⟨j, rootOf hv he (taggedStubVertex hv a)⟩, a.1⟩ := by
  simp only [endsEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The incidence of an actual exterior wire is the attachment of its old
stub in the decoded copy. -/
theorem stub_incidence (e : OutsideEdge hv) (b : Bool) :
    vertexEquiv hv he (H.vertex e.val b) =
      ⟨(endsEquiv hv he (e,b)).1, (T _).attach (endsEquiv hv he (e,b)).2⟩ := by
  generalize h : (e,b) = p
  change vertexEquiv hv he (H.vertex (e,b).1.val (e,b).2) = _
  rw [h]
  obtain ⟨⟨j,a⟩, rfl⟩ := (allTaggedStubs hv he).surjective p
  rw [endsEquiv_tagged]
  exact vertexEquiv_tagged hv he (taggedStubVertex hv a)

/-- Erasing the copy coordinate recovers the actual advertised stub. -/
theorem readEnd_stub (e : OutsideEdge hv) (b : Bool) :
    readEnd hv e.val b = .inr ⟨(endsEquiv hv he (e,b)).1.1, (endsEquiv hv he (e,b)).2⟩ := by
  generalize h : (e,b) = p
  change readEnd hv (e,b).1.val (e,b).2 = _
  rw [h]
  obtain ⟨⟨j,a⟩, rfl⟩ := (allTaggedStubs hv he).surjective p
  rw [endsEquiv_tagged]
  exact a.2.property

/-- Each recovered stub has the saved direction of the old port. -/
theorem stub_direction (e : OutsideEdge hv) (b : Bool) :
    (T (endsEquiv hv he (e,b)).1.1).direction (endsEquiv hv he (e,b)).2 = b := by
  have hd := (readPort_spec hv (⟨(e.val,b),rfl⟩ : H.Port (H.vertex e.val b))).2
  change side T (readEnd hv e.val b) = b at hd
  rwa [readEnd_stub hv he] at hd

/-- The actual edge tests certify distinct patch identifiers and the old
edge predicate on the paired stubs. -/
theorem stub_tests (e : OutsideEdge hv) :
    patchId (endsEquiv hv he (e,false)).1.1 ≠ patchId (endsEquiv hv he (e,true)).1.1 ∧
    oldEdge ⟨(endsEquiv hv he (e,false)).1.1,(endsEquiv hv he (e,false)).2⟩
      ⟨(endsEquiv hv he (e,true)).1.1,(endsEquiv hv he (e,true)).2⟩ := by
  have h := he e.val
  rw [readEnd_stub hv he e false, readEnd_stub hv he e true] at h
  exact h

/-- The fixed port number of a prescribed template end. -/
def endNumber (slot : Numbering T) (u : End T) : Fin 4 := slot _ ⟨u, rfl⟩

private theorem number_rolePort {a : Σ j, (T j).Role} (u : RolePort T a) :
    endNumber slot u.val = slot a u := by
  obtain ⟨u,rfl⟩ := u
  rfl

theorem number_readEnd (e : E) (b : Bool) :
    endNumber slot (readEnd hv e b) =
      num (H.vertex e b) ⟨(e,b),rfl⟩ :=
  (number_rolePort (readPort hv (⟨(e,b),rfl⟩ : H.Port (H.vertex e b)))).trans
    (readPort_spec hv _).1

/-- Internal incidence preserves each numbered slot, including its side. -/
theorem wire_number (e : InsideEdge hv) (b : Bool) :
    endNumber slot (.inl (⟨(wireEquiv hv he e).1.1, (wireEquiv hv he e).2⟩, b)) =
      num (H.vertex e.val b) ⟨(e.val,b),rfl⟩ := by
  rw [← readEnd_wire hv he e b]
  exact number_readEnd hv e.val b

/-- The decoded stub occupies the original numbered slot at this actual dart. -/
theorem stub_number (e : OutsideEdge hv) (b : Bool) :
    endNumber slot (.inr ⟨(endsEquiv hv he (e,b)).1.1, (endsEquiv hv he (e,b)).2⟩) =
      num (H.vertex e.val b) ⟨(e.val,b),rfl⟩ := by
  rw [← readEnd_stub hv he e b]
  exact number_readEnd hv e.val b

/-- A local root flag test recognizes the distinguished vertex in the assembled
replacement, even when many different trees have a chosen internal root role. -/
theorem root_flag {r : V} (marked : (Σ j, (T j).Role) → Prop)
    (check : ∀ v, marked (z v) ↔ v = r) (v : V) :
    marked ⟨(vertexEquiv hv he v).1.1, (vertexEquiv hv he v).2⟩ ↔ v = r := by
  rw [vertexEquiv_role]
  exact check v

end ReplacementTemplate
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementEncoder
section
/-! # Labelling a forward tree replacement

Each occurrence chooses its record and list index. The occurrence identifier
is recoverable from this tag since distinct old patches have distinct patch
identifiers. Ports inherit their numbers from the chosen trees and each paired
stub retains its saved direction. These data give the local decoder tests on
the assembled graph and recover the original occurrences and boundary pairing.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate

universe u
variable {O J : Type u} {T : J → ReplacementTemplate.{u,u,u}}
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]

/-- The open combinatorial piece associated to a tree template. -/
def piece (t : ReplacementTemplate.{u,u,u}) [Fintype t.Role] [Fintype t.Wire] : OpenPiece t.Stub where
  Vertex := t.Role
  Edge := t.Wire
  graph := t.graph
  attach := t.attach

namespace Forward

variable (tag : O ↪ J) (C : StubPairing (fun i => (T (tag i)).Stub))

abbrev pieces (i : O) := piece (T (tag i))

abbrev graph := C.assemble (pieces (T := T) tag)

/-- The forward decoration retains the list index inside the tag, while
erasing the separate occurrence coordinate. -/
def label (v : StubPairing.Vertex (pieces (T := T) tag)) : Σ j, (T j).Role :=
  ⟨tag v.1,v.2⟩

/-- Retain the template tag on an occurrence-indexed name. -/
def liftTag (F : J → Type u) : (Σ i, F (tag i)) ↪ (Σ j, F j) :=
  tag.sigmaMap (fun _ => Function.Embedding.refl _)

/-- The tree dart or old stub named by an assembled dart. -/
def namedEnd : C.Edge (pieces (T := T) tag) × Bool → End T
  | (.inl e,b) => .inr (liftTag tag _ (C.ends (e,b)))
  | (.inr q,b) => .inl (liftTag tag _ q,b)

theorem namedEnd_inj : Function.Injective (namedEnd tag C) := by
  rintro ⟨(e | d), b⟩ ⟨(f | a), c⟩ h
  · have h' := C.ends.injective ((liftTag tag _).injective (Sum.inr.inj h))
    cases h'
    rfl
  · simp [namedEnd] at h
  · simp [namedEnd] at h
  · have hd : d = a := (liftTag tag _).injective (congrArg Prod.fst (Sum.inl.inj h))
    have hb : b = c := congrArg Prod.snd (Sum.inl.inj h)
    cases hd
    cases hb
    rfl

theorem namedEnd_owner (q : C.Edge (pieces (T := T) tag) × Bool) :
    owner T (namedEnd tag C q) = label tag ((graph tag C).vertex q.1 q.2) := by
  rcases q with ⟨(e | ⟨i,d⟩), b⟩ <;> cases b <;> rfl

/-- The map to template ends from the ports at an assembled vertex. -/
def portRole (v : StubPairing.Vertex (pieces (T := T) tag)) :
    (graph tag C).Port v ↪ RolePort T (label tag v) where
  toFun p := ⟨namedEnd tag C p.val,
    (namedEnd_owner tag C p.val).trans (congrArg (label tag) p.property)⟩
  inj' _ _ h := Subtype.ext (namedEnd_inj tag C (congrArg Subtype.val h))

private theorem portRole_surj (v : StubPairing.Vertex (pieces (T := T) tag)) :
    Function.Surjective (portRole tag C v) := by
  obtain ⟨i,w⟩ := v
  rintro ⟨(⟨⟨j,d⟩,b⟩ | ⟨j,s⟩), h⟩
  · change (⟨j, (T j).graph.vertex d b⟩ : Σ j, (T j).Role) = ⟨tag i,w⟩ at h
    obtain rfl : j = tag i := congrArg Sigma.fst h
    have hw : (T (tag i)).graph.vertex d b = w := (Sigma.mk.inj_iff.mp h).2.eq
    exact ⟨⟨(.inr ⟨i,d⟩,b), (C.vertex_internal (pieces (T := T) tag) i d b).trans (congrArg (Sigma.mk i) hw)⟩, rfl⟩
  · change (⟨j, (T j).attach s⟩ : Σ j, (T j).Role) = ⟨tag i,w⟩ at h
    obtain rfl : j = tag i := congrArg Sigma.fst h
    have hw : (T (tag i)).attach s = w := (Sigma.mk.inj_iff.mp h).2.eq
    let q := C.ends.symm ⟨i,s⟩
    have hq : C.ends (q.1,q.2) = ⟨i,s⟩ := C.ends.apply_symm_apply _
    have hport : (graph tag C).vertex (.inl q.1) q.2 = ⟨i,w⟩ := by
      rw [StubPairing.vertex_exterior]
      unfold StubPairing.outside
      rw [hq]
      exact congrArg (Sigma.mk i) hw
    refine ⟨⟨(.inl q.1,q.2),hport⟩, Subtype.ext ?_⟩
    change Sum.inr (liftTag tag (fun j => (T j).Stub) (C.ends (q.1,q.2))) = _
    rw [hq]
    rfl

variable (slot : Numbering T)

/-- The numbered slots on the assembled vertices read the slots of the
underlying numbered tree role. -/
def numbering : (graph tag C).FourPortNumbering :=
  fun v => (portRole tag C v).trans (slot _)

variable (orient : ∀ (e : C.Wire) (b : Bool),
  (T (tag (C.ends (e,b)).1)).direction (C.ends (e,b)).2 = b)

include orient in
private theorem namedEnd_side (q : C.Edge (pieces (T := T) tag) × Bool) :
    side T (namedEnd tag C q) = q.2 := by
  rcases q with ⟨(e | ⟨i,d⟩), b⟩
  · exact orient e b
  · rfl

include orient in
/-- Every actual slot with its direction, and every prescribed slot, pass
the fixed-tree vertex test. -/
theorem vertexTests (v) : VertexTest T (numbering tag C slot) slot (label tag) v := by
  intro i b
  constructor
  · rintro ⟨p,ha,hb⟩
    exact ⟨portRole tag C v p, ha, (namedEnd_side tag C orient p.val).trans hb⟩
  · rintro ⟨s,ha,hb⟩
    obtain ⟨p,rfl⟩ := portRole_surj tag C v s
    exact ⟨p, ha, (namedEnd_side tag C orient p.val).symm.trans hb⟩

/-- Reading the forward decoration as the decoder does recovers the named
end actually used to define the wiring. -/
theorem readEnd_eq (q : C.Edge (pieces (T := T) tag) × Bool) :
    readEnd (vertexTests tag C slot orient) q.1 q.2 = namedEnd tag C q := by
  let p : (graph tag C).Port ((graph tag C).vertex q.1 q.2) := ⟨q,rfl⟩
  exact congrArg Subtype.val ((slot _).injective
    (readPort_spec (vertexTests tag C slot orient) p).1)

variable {I : Type*} (patchId : J → I) (old : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop)
  (distinct : Function.Injective (patchId ∘ tag))
  (old_pass : ∀ e : C.Wire, old (liftTag tag _ (C.ends (e,false))) (liftTag tag _ (C.ends (e,true))))

include distinct old_pass in
/-- On an internal wire both endpoints read the same record, index and wire.
On an exterior wire the saved old pair passes the boundary tests. -/
theorem edgeTests (e : C.Edge (pieces (T := T) tag)) :
    PairTest patchId old (readEnd (vertexTests tag C slot orient) e false)
      (readEnd (vertexTests tag C slot orient) e true) := by
  rw [readEnd_eq tag C slot orient (e,false), readEnd_eq tag C slot orient (e,true)]
  cases e with
  | inl e => exact ⟨fun h => C.cross e (distinct h), old_pass e⟩
  | inr a => exact ⟨rfl,rfl,rfl⟩

/-- The decoder indices recover the occurrences by taking the actual vertex
carrying the designated root role of that tree. -/
def occurrences : O ≃ Copies (label (T := T) tag) where
  toFun i := ⟨tag i, ⟨i, (T (tag i)).root⟩, rfl⟩
  invFun c := c.2.val.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j,⟨i,w⟩,h⟩
    change (⟨tag i,w⟩ : Σ j, (T j).Role) = ⟨j,(T j).root⟩ at h
    obtain rfl : j = tag i := (congrArg Sigma.fst h).symm
    obtain rfl : w = (T (tag i)).root := (Sigma.mk.inj_iff.mp h).2.eq
    rfl

private def copyTags : Copies (label (T := T) tag) ↪ J :=
  ⟨Sigma.fst, by
    intro c d h
    obtain ⟨i,rfl⟩ := (occurrences (T := T) tag).surjective c
    obtain ⟨k,rfl⟩ := (occurrences (T := T) tag).surjective d
    exact congrArg (occurrences (T := T) tag) (tag.injective h)⟩

local notation "validV" => vertexTests tag C slot orient
local notation "validE" => edgeTests tag C slot orient patchId old distinct old_pass

/-- The decoded vertex coordinate is its original occurrence and its original
role, including for a one-vertex tree. -/
theorem vertex_roundTrip (v : StubPairing.Vertex (pieces (T := T) tag)) :
    vertexEquiv validV validE v = ⟨occurrences tag v.1, v.2⟩ :=
  (liftTag (copyTags tag) (fun j => (T j).Role)).injective (vertexEquiv_role validV validE v)

/-- The classified outside wires are the very wires of the given pairing. -/
def exterior : C.Wire ≃ OutsideEdge validV :=
  Equiv.ofBijective (fun e => ⟨.inl e, _, readEnd_eq tag C slot orient (.inl e,false)⟩) <| by
    constructor
    · intro e f h
      exact Sum.inl.inj (congrArg Subtype.val h)
    · rintro ⟨(e | a),hs⟩
      · exact ⟨e,rfl⟩
      · obtain ⟨s,h⟩ := hs
        rw [readEnd_eq tag C slot orient (.inr a,false)] at h
        contradiction

/-- The classified internal wires recover the original occurrence and its
internal wire. -/
def interior : ((i : O) × (T (tag i)).Wire) ≃ InsideEdge validV :=
  Equiv.ofBijective (fun d => ⟨.inr d, _, readEnd_eq tag C slot orient (.inr d,false)⟩) <| by
    constructor
    · intro a d h
      exact Sum.inr.inj (congrArg Subtype.val h)
    · rintro ⟨(e | a),hs⟩
      · obtain ⟨d,h⟩ := hs
        rw [readEnd_eq tag C slot orient (.inl e,false)] at h
        contradiction
      · exact ⟨a,rfl⟩

/-- Decoding a paired endpoint preserves its original old stub, occurrence,
patch record and chosen list index. Thus the boundary pairings agree under
the explicit occurrence and exterior-wire equivalences. -/
theorem ends_roundTrip (e : C.Wire) (b : Bool) :
    endsEquiv validV validE (exterior tag C slot orient e,b) =
      ⟨occurrences tag (C.ends (e,b)).1, (C.ends (e,b)).2⟩ := by
  apply (liftTag (copyTags tag) (fun j => (T j).Stub)).injective
  apply Sum.inr.inj (α := (Σ j, (T j).Wire) × Bool)
  exact (readEnd_stub validV validE (exterior tag C slot orient e) b).symm.trans
    (readEnd_eq tag C slot orient (.inl e,b))

/-- Decoding an internal wire retains its identity within the occurrence. -/
theorem wire_roundTrip (a : (i : O) × (T (tag i)).Wire) :
    wireEquiv validV validE (interior tag C slot orient a) = ⟨occurrences tag a.1,a.2⟩ := by
  apply (liftTag (copyTags tag) (fun j => (T j).Wire)).injective
  have h := (readEnd_wire validV validE (interior tag C slot orient a) false).symm.trans
    (readEnd_eq tag C slot orient (.inr a,false))
  exact congrArg Prod.fst (Sum.inl.inj h)

end Forward
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementSmallShape
section
/-! # Numbered replacement ports and the single-role template

The tag in a catalogue port determines one replacement. Within that
replacement the port is exactly one of the internal incidences or one of
the attached old stubs. For a one-vertex replacement only the stubs occur.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
namespace PortGraph.ReplacementTemplate

/-- Internal ports and attached stubs, with the catalogue tag omitted. -/
abbrev LocalPort (t : ReplacementTemplate) (v : t.Role) :=
  t.graph.Port v ⊕ {s : t.Stub // t.attach s = v}

variable {J : Type*} (T : J → ReplacementTemplate)

/-- Reinserting the catalogue tag in a port of one replacement. -/
def tagPort (j : J) (v : (T j).Role) : LocalPort (T j) v → RolePort T ⟨j,v⟩
  | .inl p => ⟨.inl (⟨j,p.val.1⟩,p.val.2), congrArg (Sigma.mk j) p.property⟩
  | .inr s => ⟨.inr ⟨j,s.val⟩, congrArg (Sigma.mk j) s.property⟩

theorem tagPort_bijective (j : J) (v : (T j).Role) : Function.Bijective (tagPort T j v) := by
  constructor
  · rintro (p|s) (q|t) h
    · have e := Sum.inl.inj (congrArg Subtype.val h)
      have hw := (Sigma.mk.inj_iff.mp (congrArg Prod.fst e)).2.eq
      have hb := congrArg (fun z : (Σ j, (T j).Wire) × Bool => z.2) e
      exact congrArg Sum.inl (Subtype.ext (Prod.ext hw hb))
    · have hh := congrArg Subtype.val h
      contradiction
    · have hh := congrArg Subtype.val h
      contradiction
    · exact congrArg Sum.inr (Subtype.ext (Sigma.mk.inj_iff.mp (Sum.inr.inj (congrArg Subtype.val h))).2.eq)
  · rintro ⟨(⟨⟨k,e⟩,b⟩ | ⟨k,s⟩), h⟩
    · obtain rfl : k = j := congrArg Sigma.fst h
      exact ⟨.inl ⟨(e,b),(Sigma.mk.inj_iff.mp h).2.eq⟩,rfl⟩
    · obtain rfl : k = j := congrArg Sigma.fst h
      exact ⟨.inr ⟨s,(Sigma.mk.inj_iff.mp h).2.eq⟩,rfl⟩

/-- The interface between a catalogue coefficient and a table on one template. -/
def localPortEquiv (a : Σ j, (T j).Role) : RolePort T a ≃ LocalPort (T a.1) a.2 :=
  (Equiv.ofBijective (tagPort T a.1 a.2) (tagPort_bijective T a.1 a.2)).symm

@[simp] theorem localPortEquiv_symm_apply (j : J) (v : (T j).Role) (p : LocalPort (T j) v) :
    (localPortEquiv T ⟨j,v⟩).symm p = tagPort T j v p := rfl

/-- Direction of a local incidence, including the saved old polarity on stubs. -/
def localSide (t : ReplacementTemplate) {v : t.Role} : LocalPort t v → Bool :=
  Sum.elim (fun p => p.val.2) (fun s => t.direction s.val)

@[simp] theorem localPortEquiv_side (a : Σ j, (T j).Role) (p : RolePort T a) :
    localSide (T a.1) (localPortEquiv T a p) = side T p.val := by
  obtain ⟨p,rfl⟩ := (localPortEquiv T a).symm.surjective p
  rw [Equiv.apply_symm_apply]
  cases p <;> rfl

/-- Combine the fixed local numberings of a mixed catalogue into the
port-number lookup used by the replacement decoder. -/
def catalogueNumbering (slot : (a : Σ j, (T j).Role) → LocalPort (T a.1) a.2 ↪ Fin 4) :
    Numbering T := fun a => (localPortEquiv T a).toEmbedding.trans (slot a)

variable {B : Type} (direction : B → Bool)

def singleGraph : PortGraph Unit Empty := ⟨Empty.elim, Empty.elim⟩

def singleTree : RootedTreeData singleGraph () where
  edge := {
    toFun v := (v.property (Subsingleton.elim _ _)).elim
    invFun := Empty.elim
    left_inv v := (v.property (Subsingleton.elim _ _)).elim
    right_inv e := nomatch e }
  side _ := false
  at_child v := (v.property (Subsingleton.elim _ _)).elim
  depth _ := 0
  toward_root v := (v.property (Subsingleton.elim _ _)).elim

/-- The direct term of a patch with at most three stubs. Its only role
holds the entire open tensor and every stub retains its old polarity. -/
def singleRole : ReplacementTemplate.{0,0,0} where
  Role := Unit
  Wire := Empty
  Stub := B
  graph := singleGraph
  root := ()
  tree := singleTree
  attach _ := ()
  direction := direction

instance : Fintype (singleRole direction).Role := inferInstanceAs (Fintype Unit)
instance : Fintype (singleRole direction).Wire := inferInstanceAs (Fintype Empty)
instance [Fintype B] : Fintype (singleRole direction).Stub := inferInstanceAs (Fintype B)

@[simp] theorem single_direction (s : B) : (singleRole direction).direction s = direction s := rfl

theorem single_role_count {b : ℕ} (hb : b ≤ 3) :
    Fintype.card (singleRole direction).Role = max 1 (b-2) := by
  change Fintype.card Unit = _
  rw [Fintype.card_unit]
  omega

/-- Every incident port of the single role is one specified exterior stub. -/
def singlePortEquiv (v : Unit) : LocalPort (singleRole direction) v ≃ B where
  toFun
    | .inl p => nomatch p.val.1
    | .inr s => s.val
  invFun s := .inr ⟨s,show () = v from Subsingleton.elim _ _⟩
  left_inv
    | .inl p => nomatch p.val.1
    | .inr _ => rfl
  right_inv _ := rfl

/-- Number the stub ports in their prescribed linear order. -/
def singleNumbering {b : ℕ} (order : B ≃ Fin b) (v : Unit) :
    LocalPort (singleRole direction) v ≃ Fin b := (singlePortEquiv direction v).trans order

@[simp] theorem singleNumbering_stub {b : ℕ} (order : B ≃ Fin b) (v : Unit)
    (s : {s : B // (singleRole direction).attach s = v}) :
    singleNumbering direction order v (.inr s) = order s.val := rfl

/-- This vertex owns the mark exactly when the old patch contained the root. -/
def singleRoleType {b : ℕ} (order : B ≃ Fin b) (hb : b ≤ 3) (marked : Bool) : MapType where
  degree := ⟨b, by omega⟩
  root := marked
  direction i := direction (order.symm i)

@[simp] theorem singleRoleType_root {b : ℕ} (order : B ≃ Fin b) (hb : b ≤ 3) (marked : Bool) :
    (singleRoleType direction order hb marked).root = marked := rfl

@[simp] theorem singleRoleType_direction {b : ℕ} (order : B ≃ Fin b) (hb : b ≤ 3) (marked : Bool)
    (s : B) : (singleRoleType direction order hb marked).direction (order s) = direction s := by
  exact congrArg direction (order.symm_apply_apply s)

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteSliceRestriction
section
/-!
# Private slice restrictions with individual sites

The common site receives the pair of basis labels. Every matrix at a private
site is an identity, including when its basis indices are multidimensional.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation
open scoped Classical

variable {K S R U I J : Type*} [Field K] [Fintype S] [Fintype R]
  {X : S → Type*} {Y : R → Type*}
  [∀ s, Fintype (X s)] [∀ r, Fintype (Y r)] [Fintype I] [Fintype J]

/-- A matrix at the common site is an ordinary restriction at the full site set. -/
theorem siteRestriction_central_map {V : Type*} [Fintype V]
    (T : Tensor K U (∀ s, X s) (∀ r, Y r))
    (P : Tensor K V (∀ s, X s) (∀ r, Y r)) (A : U → V → K)
    (hA : ∀ u x y, ∑ v, A u v * P v x y = T u x y) : SiteRestriction T P := by
  classical
  refine ⟨A, fun _ x' x => if x = x' then 1 else 0,
    fun _ y' y => if y = y' then 1 else 0, ?_⟩
  funext u x y
  simp only [Tensor.restrict]
  simp_rw [Fintype.prod_boole, ← funext_iff]
  simpa [mul_ite, ite_mul] using (hA u x y).symm

/-- The private slice product restricts to the original tensor by maps at the
individual sites of `S` and `R` and one arbitrary matrix at their common site. -/
theorem siteRestriction_private_slice_product
    (T : Tensor K U (∀ s, X s) (∀ r, Y r))
    (left : Module.Basis I K (leftSliceSpace T))
    (right : Module.Basis J K (rightSliceSpace T)) :
    SiteRestriction T
      (fun (p : I × J) x y => (left p.1).val x * (right p.2).val y) := by
  obtain ⟨A, hA⟩ := sliceProduct_coefficients T left right
  apply siteRestriction_central_map _ _ A
  simpa only [Fintype.sum_prod_type] using hA

/-- Every tensor is a local restriction of the product of two copies: one
with all `R` indices at the common site, the other with all `S` indices there.
This uses the literal coordinate slices as the two private tensors. -/
theorem siteRestriction_grouped_product [Fintype U]
    (T : Tensor K U (∀ s, X s) (∀ r, Y r)) :
    SiteRestriction T
      (fun (p : (U × (∀ r, Y r)) × (U × (∀ s, X s))) x y =>
        T p.1.1 x p.1.2 * T p.2.1 p.2.2 y) := by
  classical
  let L : (U × (∀ r, Y r)) → (∀ s, X s) → K := fun p x => T p.1 x p.2
  let Rw : (U × (∀ s, X s)) → (∀ r, Y r) → K := fun p => T p.1 p.2
  let left := Module.finBasis K (leftSliceSpace T)
  let right := Module.finBasis K (rightSliceSpace T)
  obtain ⟨core, hcore⟩ := sliceProduct_coefficients T left right
  obtain ⟨P, hP⟩ := (groupedSliceBasis_mutualRestriction L left).2
  obtain ⟨Q, hQ⟩ := (groupedSliceBasis_mutualRestriction Rw right).2
  let A (u : U) (p : (U × (∀ r, Y r)) × (U × (∀ s, X s))) :=
    ∑ ij, core u ij * (P ij.1 p.1 * Q ij.2 p.2)
  apply siteRestriction_central_map _ _ A
  intro u x y
  change ∑ p, A u p * (L p.1 x * Rw p.2 y) = T u x y
  calc
    _ = ∑ ij, ∑ p : (U × (∀ r, Y r)) × (U × (∀ s, X s)),
        (core u ij * (P ij.1 p.1 * Q ij.2 p.2)) * (L p.1 x * Rw p.2 y) := by
      simp only [A, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∑ ij, core u ij * ((∑ s, P ij.1 s * L s x) * ∑ r, Q ij.2 r * Rw r y) := by
      apply Finset.sum_congr rfl
      intro ij _
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = T u x y := by
      simp_rw [hP, hQ]
      rw [Fintype.sum_prod_type]
      apply hcore

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GroupedProduct
section
/-!
# Collapsing two private sets in opposite directions

Each grouped placement is regarded as a private tensor on the original set of
sites, by inserting one-dimensional legs. The original tensor is a restriction
of the literal product of these two tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open MatrixMultiplication.Foundation
open scoped Classical BigOperators

section

variable {K : Type*} [Field K] {B C U : Type} [Fintype B] [Fintype C] [Fintype U]
  {X : B → Type} {Y : C → Type} [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

/-- Group all `C` indices at the common site and leave one coordinate there
for each original coordinate on `B`. -/
def groupRight (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    Tensor K (U × (∀ c, Y c)) (∀ b, X b) (C → Unit) := fun p x _ => T p.1 x p.2

/-- Group all `B` indices at the common site and retain the `C` coordinates. -/
def groupLeft (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    Tensor K (U × (∀ b, X b)) (B → Unit) (∀ c, Y c) := fun p _ y => T p.1 p.2 y

/-- Doubling, equation `doubling-slices`, at the level of restriction. The
tensor on the right is the sitewise product of the two collapsed placements. -/
theorem restricts_product_collapsed_placements (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    (bookRaw T).Restricts ((bookRaw (groupRight T)).mul (bookRaw (groupLeft T))) := by
  let P : Tensor K ((U × (∀ c, Y c)) × (U × (∀ b, X b))) (∀ b, X b) (∀ c, Y c) :=
    fun p x y => T p.1.1 x p.1.2 * T p.2.1 p.2.2 y
  have h := (siteRestriction_iff_isRestriction T P).mp (siteRestriction_grouped_product T)
  apply SiteTensor.restrict_trans h
  let e : ∀ i, bookLeg ((U × (∀ c, Y c)) × (U × (∀ b, X b))) X Y i ≃
      bookLeg (U × (∀ c, Y c)) X (fun _ : C => Unit) i ×
        bookLeg (U × (∀ b, X b)) (fun _ : B => Unit) Y i
    | .inl _ => Equiv.refl _
    | .inr (.inl b) => (Equiv.prodUnique (X b) Unit).symm
    | .inr (.inr c) => (Equiv.uniqueProd (Y c) Unit).symm
  exact SiteTensor.restrict_of_equiv e (fun _ => rfl)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SlicePrice
section
/-! # The sum of prices at the two collapsed placements

The product restriction gives an upper bound by the sum of prices of two
private tensors. In each collapsed placement the corresponding private tensor
is obtained by relabeling the coordinates at the common site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation PermutationStretch
open scoped Classical

variable {K : Type*} [Field K] {B C U : Type} [Fintype B] [Fintype C] [Fintype U]
  {X : B → Type} {Y : C → Type} [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

/-- Moving the `C` coordinates to the common site costs nothing for a
placement allowing grouped operations on `C`. -/
theorem SitePriceEval.MonoGroupedC.groupRight_le {p : SitePriceEval K B C}
    (hp : p.MonoGroupedC) (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    p.value (groupRight T) ≤ p.value T :=
  hp T (LinearMap.funLeft K K (Prod.fst : (U × (∀ c, Y c)) × (C → Unit) → U × (∀ c, Y c)))

/-- Moving the `B` coordinates to the common site in the second placement. -/
theorem SitePriceEval.MonoGroupedB.groupLeft_le {p : SitePriceEval K B C}
    (hp : p.MonoGroupedB) (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    p.value (groupLeft T) ≤ p.value T :=
  hp T (LinearMap.funLeft K K (Prod.fst : (U × (∀ b, X b)) × (B → Unit) → U × (∀ b, X b)))

/-- The collapsed-placement inequality `doubling-slices`. Private agreement
is only needed at the two private tensors obtained from `T`. -/
theorem collapsed_slice_price_le (a b c : SitePriceEval K B C)
    (ha : a.BinaryProductAdditive) (hb : b.MonoGroupedC) (hc : c.MonoGroupedB)
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (hT : T ≠ 0)
    (hagB : a.value (groupRight T) = b.value (groupRight T))
    (hagC : a.value (groupLeft T) = c.value (groupLeft T)) :
    a.value T ≤ b.value T + c.value T := by
  let P (p : U × (∀ c, Y c)) (x : ∀ b, X b) := T p.1 x p.2
  let Q (p : U × (∀ b, X b)) (y : ∀ c, Y c) := T p.1 p.2 y
  have hP : P ≠ 0 := fun h => hT (funext fun u => funext fun x => funext fun y =>
    congrFun (congrFun h (u, y)) x)
  have hQ : Q ≠ 0 := fun h => hT (funext fun u => funext fun x => funext fun y =>
    congrFun (congrFun h (u, x)) y)
  calc
    a.value T ≤ a.value (joinedPrivate P Q) := a.mono (siteRestriction_grouped_product T)
    _ = a.value (groupRight T) + a.value (groupLeft T) := value_joinedPrivate a ha P Q hP hQ
    _ = b.value (groupRight T) + c.value (groupLeft T) := by rw [hagB, hagC]
    _ ≤ b.value T + c.value T := add_le_add (hb.groupRight_le T) (hc.groupLeft_le T)

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.ComplexArithmetic.MatrixPadding
section
namespace OAI

/-! Complex arithmetic programs and asymptotic matrix multiplication costs. -/

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Foundation.Arithmetic

def zeroPadMatrix {n : ℕ} (m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun i j => if hi : i.val < n then
    if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
  else 0

@[simp] theorem zeroPadMatrix_castLE {n m : ℕ} (h : n ≤ m)
    (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    zeroPadMatrix m A (Fin.castLE h i) (Fin.castLE h j) = A i j := by
  simp [zeroPadMatrix, i.is_lt, j.is_lt]

theorem sum_fin_castLE_of_zero {n m : ℕ} (h : n ≤ m) (f : Fin m → ℂ)
    (hf : ∀ j : Fin m, n ≤ j.val → f j = 0) :
    (∑ j : Fin m, f j) = ∑ j : Fin n, f (Fin.castLE h j) := by
  symm
  refine Fintype.sum_of_injective (Fin.castLE h) ?_
    (fun j : Fin n => f (Fin.castLE h j)) f ?_ (fun _ => rfl)
  · intro i j hij
    exact Fin.ext (congrArg (fun v : Fin m => v.val) hij)
  · intro j hj
    exact hf j (le_of_not_gt fun hsmall => hj ⟨⟨j.val, hsmall⟩, Fin.ext rfl⟩)

theorem zeroPadMatrix_mul {n m : ℕ} (h : n ≤ m)
    (A B : Matrix (Fin n) (Fin n) ℂ) (i k : Fin n) :
    (zeroPadMatrix m A * zeroPadMatrix m B) (Fin.castLE h i) (Fin.castLE h k) =
      (A * B) i k := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  calc
    (∑ j : Fin m,
        zeroPadMatrix m A (Fin.castLE h i) j *
          zeroPadMatrix m B j (Fin.castLE h k)) =
        ∑ j : Fin n,
          zeroPadMatrix m A (Fin.castLE h i) (Fin.castLE h j) *
            zeroPadMatrix m B (Fin.castLE h j) (Fin.castLE h k) := by
      apply sum_fin_castLE_of_zero h
      intro j hj
      simp [zeroPadMatrix, not_lt_of_ge hj]
    _ = ∑ j : Fin n, A i j * B j k := by simp

def padSource {n m : ℕ} : MatrixInput m → MatrixInput n ⊕ ℂ
  | .inl (i, j) => if hi : i.val < n then
      if hj : j.val < n then .inl (.inl (⟨i.val, hi⟩, ⟨j.val, hj⟩)) else .inr 0
    else .inr 0
  | .inr (i, j) => if hi : i.val < n then
      if hj : j.val < n then .inl (.inr (⟨i.val, hi⟩, ⟨j.val, hj⟩)) else .inr 0
    else .inr 0

theorem padSource_eval {n m : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (fun x : MatrixInput m => Sum.elim (matrixInputs A B) id (padSource x)) =
      matrixInputs (zeroPadMatrix m A) (zeroPadMatrix m B) := by
  funext x
  rcases x with ⟨i, j⟩ | ⟨i, j⟩
  all_goals
    by_cases hi : i.val < n <;> by_cases hj : j.val < n <;>
      simp [padSource, matrixInputs, zeroPadMatrix, hi, hj]

namespace MatrixAlgorithm

def pad {n m : ℕ} (h : n ≤ m) (P : MatrixAlgorithm m) : MatrixAlgorithm n where
  registers := P.registers
  program := P.program.mapSource (padSource (n := n))
  output := fun i k => P.output (Fin.castLE h i) (Fin.castLE h k)

theorem pad_correct {n m : ℕ} (h : n ≤ m) {P : MatrixAlgorithm m}
    (hP : P.Correct) : (pad h P).Correct := by
  intro A B
  funext i k
  change (P.program.mapSource (padSource (n := n))).eval (matrixInputs A B)
    (P.output (Fin.castLE h i) (Fin.castLE h k)) = (A * B) i k
  rw [Program.eval_mapSource, padSource_eval]
  have hentry := congrFun (congrFun
    (hP (zeroPadMatrix m A) (zeroPadMatrix m B)) (Fin.castLE h i)) (Fin.castLE h k)
  exact hentry.trans (zeroPadMatrix_mul h A B i k)

@[simp] theorem pad_cost_eq {n m : ℕ} (h : n ≤ m) (P : MatrixAlgorithm m) :
    (pad h P).cost = P.cost :=
  Program.cost_mapSource (padSource (n := n)) P.program

theorem exists_restrict {n m : ℕ} (h : n ≤ m) (P : MatrixAlgorithm m)
    (hP : P.Correct) : ∃ Q : MatrixAlgorithm n, Q.Correct ∧ Q.cost ≤ P.cost :=
  ⟨pad h P, pad_correct h hP, (pad_cost_eq h P).le⟩

end MatrixAlgorithm

end MatrixMultiplication.Foundation.Arithmetic

end

end OAI
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.ComplexArithmetic.RecursiveBlockPrograms
section
namespace OAI

/-! Complex arithmetic programs and asymptotic matrix multiplication costs. -/

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Foundation.Arithmetic.RecursiveBlock

namespace LinearExpression

variable {Input : Type*}

def sumFin : (n : ℕ) → (Fin n → Expression Input) → Expression Input
  | 0, _ => .constant 0
  | n + 1, f => .add (f 0) (sumFin n (fun i => f i.succ))

theorem eval_sumFin (n : ℕ) (f : Fin n → Expression Input) (inputs : Input → ℂ) :
    (sumFin n f).eval inputs = ∑ i, (f i).eval inputs := by
  induction n with
  | zero => simp [sumFin, Expression.eval]
  | succ n ih =>
    simp only [sumFin, Expression.eval, ih, Fin.sum_univ_succ]

theorem cost_sumFin (n : ℕ) (f : Fin n → Expression Input) :
    (sumFin n f).cost = (∑ i, (f i).cost) + n := by
  induction n with
  | zero => simp [sumFin, Expression.cost]
  | succ n ih =>
    simp only [sumFin, Expression.cost, ih, Fin.sum_univ_succ]
    omega

def linear {Term : Type*} [Fintype Term] (a : Term → ℂ) (wire : Term → Input) :
    Expression Input :=
  sumFin (Fintype.card Term) (fun i =>
    .mul (.constant (a ((Fintype.equivFin Term).symm i)))
      (.input (wire ((Fintype.equivFin Term).symm i))))

theorem eval_linear {Term : Type*} [Fintype Term]
    (a : Term → ℂ) (wire : Term → Input) (inputs : Input → ℂ) :
    (linear a wire).eval inputs = ∑ i, a i * inputs (wire i) := by
  rw [linear, eval_sumFin]
  exact (Fintype.equivFin Term).symm.sum_comp (fun i => a i * inputs (wire i))

theorem cost_linear {Term : Type*} [Fintype Term]
    (a : Term → ℂ) (wire : Term → Input) :
    (linear a wire).cost = 2 * Fintype.card Term := by
  simp [linear, cost_sumFin, Expression.cost, two_mul]

end LinearExpression

structure Family (Input Output : Type*) where
  registers : ℕ
  program : Program Input registers
  output : Output → Fin registers

namespace Family

variable {Input Mid Output : Type*}

def eval (p : Family Input Output) (inputs : Input → ℂ) (o : Output) : ℂ :=
  p.program.eval inputs (p.output o)

def cost (p : Family Input Output) : ℕ := p.program.cost

def expressions [Fintype Output] (e : Output → Expression Input) : Family Input Output :=
  let p := Expression.compileFamily e
  ⟨p.registers, p.program, p.output⟩

theorem eval_expressions [Fintype Output] (e : Output → Expression Input)
    (inputs : Input → ℂ) (o : Output) :
    (expressions e).eval inputs o = (e o).eval inputs :=
  (Expression.compileFamily e).correct inputs o

theorem cost_expressions [Fintype Output] (e : Output → Expression Input) :
    (expressions e).cost = ∑ o, (e o).cost :=
  (Expression.compileFamily e).cost_eq

def compose (p : Family Input Mid) (q : Family Mid Output) : Family Input Output :=
  let s := p.program.substitute q.program p.output
  ⟨s.registers, s.program, fun o => s.output (q.output o)⟩

theorem eval_compose (p : Family Input Mid) (q : Family Mid Output)
    (inputs : Input → ℂ) (o : Output) :
    (compose p q).eval inputs o = q.eval (p.eval inputs) o :=
  (p.program.substitute q.program p.output).correct inputs (q.output o)

theorem cost_compose (p : Family Input Mid) (q : Family Mid Output) :
    (compose p q).cost = p.cost + q.cost :=
  (p.program.substitute q.program p.output).cost_eq

def mapInputs {NewInput : Type*} (f : Input → NewInput) (p : Family Input Output) :
    Family NewInput Output :=
  ⟨p.registers, p.program.mapInput f, p.output⟩

theorem eval_mapInputs {NewInput : Type*} (f : Input → NewInput)
    (p : Family Input Output) (inputs : NewInput → ℂ) (o : Output) :
    (p.mapInputs f).eval inputs o = p.eval (fun i => inputs (f i)) o := by
  exact Program.eval_mapInput f p.program inputs (p.output o)

theorem cost_mapInputs {NewInput : Type*} (f : Input → NewInput)
    (p : Family Input Output) : (p.mapInputs f).cost = p.cost := by
  exact Program.cost_mapInput f p.program

def parallel : (r : ℕ) → (Fin r → Family Input Output) → Family Input (Fin r × Output)
  | 0, _ => ⟨0, Program.nil, fun o => Fin.elim0 o.1⟩
  | r + 1, p =>
    let head := p 0
    let tail := parallel r (fun i => p i.succ)
    { registers := head.registers + tail.registers
      program := head.program.append tail.program
      output := fun o => Fin.cases
        (Program.oldIndex _ _ (head.output o.2))
        (fun i => Program.newIndex _ _ (tail.output (i, o.2))) o.1 }

theorem eval_parallel (r : ℕ) (p : Fin r → Family Input Output)
    (inputs : Input → ℂ) (o : Fin r × Output) :
    (parallel r p).eval inputs o = (p o.1).eval inputs o.2 := by
  induction r with
  | zero => exact Fin.elim0 o.1
  | succ r ih =>
    rcases o with ⟨i, o⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Program.eval_append_old _ _ inputs _
    · exact (Program.eval_append_new _ _ inputs _).trans
        (ih (fun j => p j.succ) (j, o))

theorem cost_parallel (r : ℕ) (p : Fin r → Family Input Output) :
    (parallel r p).cost = ∑ i, (p i).cost := by
  induction r with
  | zero => simp [parallel, cost, Program.cost]
  | succ r ih =>
    change ((p 0).program.append (parallel r (fun i => p i.succ)).program).cost = _
    rw [Program.cost_append]
    change (p 0).cost + (parallel r (fun i => p i.succ)).cost = _
    rw [ih, Fin.sum_univ_succ]

def copies (r : ℕ) (p : Family Input Output) :
    Family (Fin r × Input) (Fin r × Output) :=
  parallel r (fun i => p.mapInputs (fun x => (i, x)))

theorem eval_copies (r : ℕ) (p : Family Input Output)
    (inputs : Fin r × Input → ℂ) (o : Fin r × Output) :
    (copies r p).eval inputs o = p.eval (fun x => inputs (o.1, x)) o.2 := by
  rw [copies, eval_parallel, eval_mapInputs]

theorem cost_copies (r : ℕ) (p : Family Input Output) :
    (copies r p).cost = r * p.cost := by
  simp [copies, cost_parallel, cost_mapInputs]

def ofMatrix {m : ℕ} (p : MatrixAlgorithm m) :
    Family (MatrixInput m) (Fin m × Fin m) :=
  ⟨p.registers, p.program, fun o => p.output o.1 o.2⟩

@[simp] theorem cost_ofMatrix {m : ℕ} (p : MatrixAlgorithm m) :
    (ofMatrix p).cost = p.cost := rfl

theorem eval_ofMatrix {m : ℕ} (p : MatrixAlgorithm m) (hp : p.Correct)
    (inputs : MatrixInput m → ℂ) (o : Fin m × Fin m) :
    (ofMatrix p).eval inputs o =
      ∑ j, inputs (.inl (o.1, j)) * inputs (.inr (j, o.2)) := by
  have h := (MatrixAlgorithm.correct_iff_entries p).mp hp
    (fun i j => inputs (.inl (i, j))) (fun j k => inputs (.inr (j, k))) o.1 o.2
  have hi : matrixInputs (fun i j => inputs (.inl (i, j)))
      (fun j k => inputs (.inr (j, k))) = inputs := by
    funext x
    cases x <;> rfl
  rw [hi] at h
  exact h

end Family

section BlockIdentities

variable {n r m : ℕ}

def join (i : Fin n) (j : Fin m) : Fin (n * m) := finProdFinEquiv (i, j)

theorem rank_bilinear_identity
    (a b c : Fin r → Fin n × Fin n → ℂ)
    (h : Tensor.matrixMultiplication n n n =
      fun x y z => ∑ q, Tensor.rankOne (a q) (b q) (c q) x y z)
    (left right : Fin n × Fin n → ℂ) (i k : Fin n) :
    (∑ q, c q (k, i) * (∑ x, a q x * left x) * (∑ y, b q y * right y)) =
      ∑ j, left (i, j) * right (j, k) := by
  rw [← Tensor.contract_matrixCoefficients left right i k]
  change _ = Tensor.contract (Tensor.matrixMultiplication n n n) left right (k, i)
  rw [h]
  simp only [Tensor.contract, Tensor.rankOne, Finset.sum_mul, Finset.mul_sum]
  calc
    (∑ q, ∑ y, ∑ x, c q (k, i) * (a q x * left x) * (b q y * right y)) =
        ∑ q, ∑ x, ∑ y, c q (k, i) * (a q x * left x) * (b q y * right y) := by
      apply Finset.sum_congr rfl
      intro q hq
      exact Finset.sum_comm
    _ =
        ∑ x, ∑ q, ∑ y, c q (k, i) * (a q x * left x) * (b q y * right y) :=
      Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ q, a q x * b q y * c q (k, i) * left x * right y := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro q hq
      ring

def leftBlock (a : Fin r → Fin n × Fin n → ℂ)
    (A : Matrix (Fin (n * m)) (Fin (n * m)) ℂ) (q : Fin r) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun s t => ∑ x, a q x * A (join x.1 s) (join x.2 t)

def rightBlock (b : Fin r → Fin n × Fin n → ℂ)
    (B : Matrix (Fin (n * m)) (Fin (n * m)) ℂ) (q : Fin r) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun t u => ∑ y, b q y * B (join y.1 t) (join y.2 u)

theorem block_identity
    (a b c : Fin r → Fin n × Fin n → ℂ)
    (h : Tensor.matrixMultiplication n n n =
      fun x y z => ∑ q, Tensor.rankOne (a q) (b q) (c q) x y z)
    (A B : Matrix (Fin (n * m)) (Fin (n * m)) ℂ)
    (i k : Fin n) (s u : Fin m) :
    (∑ q, c q (k, i) * ((leftBlock a A q) * (rightBlock b B q)) s u) =
      (A * B) (join i s) (join k u) := by
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hlocal (t : Fin m) := rank_bilinear_identity a b c h
    (fun x => A (join x.1 s) (join x.2 t))
    (fun y => B (join y.1 t) (join y.2 u)) i k
  simp only [leftBlock, rightBlock]
  simp_rw [← mul_assoc, hlocal]
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type _).symm.trans
    (finProdFinEquiv.sum_comp (fun j => A (join i s) j * B j (join k u)))

end BlockIdentities

section BlockPrograms

variable {n r m : ℕ}

def inputExpressions (a b : Fin r → Fin n × Fin n → ℂ) :
    Fin r × MatrixInput m → Expression (MatrixInput (n * m))
  | (q, .inl (s, t)) => LinearExpression.linear (a q)
      (fun x => .inl (join x.1 s, join x.2 t))
  | (q, .inr (t, u)) => LinearExpression.linear (b q)
      (fun y => .inr (join y.1 t, join y.2 u))

def inputFamily (a b : Fin r → Fin n × Fin n → ℂ) :
    Family (MatrixInput (n * m)) (Fin r × MatrixInput m) :=
  Family.expressions (inputExpressions a b)

theorem inputFamily_eval (a b : Fin r → Fin n × Fin n → ℂ)
    (A B : Matrix (Fin (n * m)) (Fin (n * m)) ℂ) (q : Fin r) (x : MatrixInput m) :
    (inputFamily a b).eval (matrixInputs A B) (q, x) =
      matrixInputs (leftBlock a A q) (rightBlock b B q) x := by
  cases x with
  | inl x =>
    simp only [inputFamily, Family.eval_expressions, inputExpressions,
      LinearExpression.eval_linear, matrixInputs, leftBlock]
  | inr x =>
    simp only [inputFamily, Family.eval_expressions, inputExpressions,
      LinearExpression.eval_linear, matrixInputs, rightBlock]

theorem inputFamily_cost (a b : Fin r → Fin n × Fin n → ℂ) :
    (inputFamily (m := m) a b).cost = 4 * r * n ^ 2 * m ^ 2 := by
  rw [inputFamily, Family.cost_expressions]
  have hc (o : Fin r × MatrixInput m) : (inputExpressions a b o).cost = 2 * n ^ 2 := by
    rcases o with ⟨q, o⟩
    cases o <;> simp [inputExpressions, LinearExpression.cost_linear, pow_two]
  simp_rw [hc]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_sum, smul_eq_mul]
  ring

def recursiveProducts (a b : Fin r → Fin n × Fin n → ℂ) (p : MatrixAlgorithm m) :
    Family (MatrixInput (n * m)) (Fin r × (Fin m × Fin m)) :=
  (inputFamily a b).compose (Family.copies r (Family.ofMatrix p))

theorem recursiveProducts_eval (a b : Fin r → Fin n × Fin n → ℂ)
    (p : MatrixAlgorithm m) (hp : p.Correct)
    (A B : Matrix (Fin (n * m)) (Fin (n * m)) ℂ) (q : Fin r) (s u : Fin m) :
    (recursiveProducts a b p).eval (matrixInputs A B) (q, (s, u)) =
      ((leftBlock a A q) * (rightBlock b B q)) s u := by
  rw [recursiveProducts, Family.eval_compose, Family.eval_copies,
    Family.eval_ofMatrix _ hp]
  simp only [inputFamily_eval, matrixInputs, Matrix.mul_apply]

theorem recursiveProducts_cost (a b : Fin r → Fin n × Fin n → ℂ)
    (p : MatrixAlgorithm m) :
    (recursiveProducts a b p).cost = 4 * r * n ^ 2 * m ^ 2 + r * p.cost := by
  rw [recursiveProducts, Family.cost_compose, inputFamily_cost,
    Family.cost_copies, Family.cost_ofMatrix]

def outputExpressions (c : Fin r → Fin n × Fin n → ℂ) :
    Fin (n * m) × Fin (n * m) → Expression (Fin r × (Fin m × Fin m)) :=
  fun o => LinearExpression.linear
    (fun q => c q ((finProdFinEquiv.symm o.2).1, (finProdFinEquiv.symm o.1).1))
    (fun q => (q, ((finProdFinEquiv.symm o.1).2, (finProdFinEquiv.symm o.2).2)))

def outputFamily (c : Fin r → Fin n × Fin n → ℂ) :
    Family (Fin r × (Fin m × Fin m)) (Fin (n * m) × Fin (n * m)) :=
  Family.expressions (outputExpressions c)

theorem outputFamily_eval (c : Fin r → Fin n × Fin n → ℂ)
    (inputs : Fin r × (Fin m × Fin m) → ℂ) (i k : Fin n) (s u : Fin m) :
    (outputFamily c).eval inputs (join i s, join k u) =
      ∑ q, c q (k, i) * inputs (q, (s, u)) := by
  simp only [outputFamily, Family.eval_expressions, outputExpressions,
    LinearExpression.eval_linear, join, Equiv.symm_apply_apply]

theorem outputFamily_cost (c : Fin r → Fin n × Fin n → ℂ) :
    (outputFamily (m := m) c).cost = 2 * r * n ^ 2 * m ^ 2 := by
  simp only [outputFamily, Family.cost_expressions, outputExpressions,
    LinearExpression.cost_linear, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, smul_eq_mul]
  ring

def algorithm (a b c : Fin r → Fin n × Fin n → ℂ) (p : MatrixAlgorithm m) :
    MatrixAlgorithm (n * m) :=
  let f := (recursiveProducts a b p).compose (outputFamily c)
  ⟨f.registers, f.program, fun i k => f.output (i, k)⟩

theorem algorithm_correct
    (a b c : Fin r → Fin n × Fin n → ℂ)
    (h : Tensor.matrixMultiplication n n n =
      fun x y z => ∑ q, Tensor.rankOne (a q) (b q) (c q) x y z)
    (p : MatrixAlgorithm m) (hp : p.Correct) : (algorithm a b c p).Correct := by
  intro A B
  funext i k
  obtain ⟨⟨i, s⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨k, u⟩, rfl⟩ := finProdFinEquiv.surjective k
  change ((recursiveProducts a b p).compose (outputFamily c)).eval
    (matrixInputs A B) (join i s, join k u) = _
  rw [Family.eval_compose, outputFamily_eval]
  simp_rw [recursiveProducts_eval a b p hp A B]
  exact block_identity a b c h A B i k s u

theorem algorithm_cost (a b c : Fin r → Fin n × Fin n → ℂ)
    (p : MatrixAlgorithm m) :
    (algorithm a b c p).cost = r * p.cost + (6 * r * n ^ 2) * m ^ 2 := by
  change ((recursiveProducts a b p).compose (outputFamily c)).cost = _
  rw [Family.cost_compose, recursiveProducts_cost, outputFamily_cost]
  ring

theorem rank_block_step (h : Tensor.RankAtMost (Tensor.matrixMultiplication n n n) r)
    (p : MatrixAlgorithm m) (hp : p.Correct) :
    ∃ q : MatrixAlgorithm (n * m), q.Correct ∧
      q.cost = r * p.cost + (6 * r * n ^ 2) * m ^ 2 := by
  rcases h with ⟨a, b, c, h⟩
  exact ⟨algorithm a b c p, algorithm_correct a b c h p hp, algorithm_cost a b c p⟩

end BlockPrograms

end MatrixMultiplication.Foundation.Arithmetic.RecursiveBlock

end

end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SiteTensor.DiagonalRaw
section
/-! # Diagonal tensors and their direct sums -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor.Raw

universe v
variable (I K : Type*) [Fintype I] [CommSemiring K]

/-- The common-label diagonal only depends on the label type up to equivalence. -/
theorem diagonal_equiv {α β : Type v} [Fintype α] [Fintype β] (e : α ≃ β) :
    (diagonal I K α).Equivalent (diagonal I K β) := by
  classical
  apply reindex_equivalent (fun _ => e)
  intro (x : I → α)
  simp only [diagonal]
  refine Fintype.sum_equiv e _ _ fun a => ?_
  have h : (fun i => e (x i)) = (fun _ => e a) ↔ x = (fun _ => a) := by
    simp [funext_iff]
  congr! 1
  exact h.symm

/-- The empty diagonal is the zero tensor. -/
theorem diagonal_empty_equivalent :
    (diagonal I K PEmpty.{v + 1}).Equivalent (zero I K) := by
  classical
  apply reindex_equivalent (fun _ => Equiv.refl _)
  intro x
  simp [diagonal]

/-- The one-label diagonal is the scalar unit. -/
theorem diagonal_unit_equivalent :
    (diagonal I K PUnit.{v + 1}).Equivalent (one I K) := by
  classical
  apply reindex_equivalent (X := diagonal I K _) (Y := one I K) (fun _ => Equiv.refl _)
  intro (x : I → PUnit.{v + 1})
  simp [diagonal, one, Subsingleton.elim x (fun _ => PUnit.unit)]

private theorem push_constant_labels (α : Type v) [Fintype α] {Y : Type*}
    (f : (I → α) → Y) (y : Y) :
    pushCoeff f (diagonal I K α).coeff y =
      ∑ a : α, if f (fun _ => a) = y then 1 else 0 := by
  classical
  let c (a : α) : I → α := fun _ => a
  have hc : (diagonal I K α).coeff = pushCoeff c (fun _ => 1) := by
    funext x
    apply Finset.sum_congr rfl
    intro a _
    change (if x = c a then (1 : K) else 0) = (if c a = x then 1 else 0)
    congr! 1
    exact eq_comm
  rw [hc, pushCoeff_comp]
  rfl

/-- A direct sum of diagonals has all the labels of the disjoint union. -/
theorem diagonal_sum_equivalent (α β : Type v) [Fintype α] [Fintype β] :
    ((diagonal I K α).add (diagonal I K β)).Equivalent (diagonal I K (α ⊕ β)) := by
  classical
  apply reindex_equivalent (X := (diagonal I K α).add (diagonal I K β))
    (Y := diagonal I K (α ⊕ β)) (fun _ => Equiv.refl _)
  intro (x : I → α ⊕ β)
  let f (y : I → α) (i : I) : α ⊕ β := Sum.inl (y i)
  let g (y : I → β) (i : I) : α ⊕ β := Sum.inr (y i)
  change pushCoeff f (diagonal I K α).coeff x +
    pushCoeff g (diagonal I K β).coeff x = (diagonal I K (α ⊕ β)).coeff x
  rw [push_constant_labels I K α, push_constant_labels I K β]
  simp only [diagonal, Fintype.sum_sum_type]
  apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro a _ <;>
    congr! 1 <;> exact eq_comm

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.TensorSemiring
section
/-! # The semiring of tensors up to mutual restriction

The sites, coefficient semiring, and finite coordinate spaces at each site
are arbitrary. Addition is the block direct sum and multiplication is the
tensor product grouped at each site. Both operations preserve local restriction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

variable {I : Type u} {K : Type w} [Fintype I] [CommSemiring K]

noncomputable section

instance : Add (TensorClass.{v} I K) where
  add := Quotient.map₂ Raw.add fun _ _ h _ _ g =>
    ⟨restrict_sum h.1 g.1, restrict_sum h.2 g.2⟩

instance : Mul (TensorClass.{v} I K) where
  mul := Quotient.map₂ Raw.mul fun _ _ h _ _ g =>
    ⟨Raw.mul_restricts h.1 g.1, Raw.mul_restricts h.2 g.2⟩

instance : Zero (TensorClass.{v} I K) := ⟨ofRaw (Raw.zero I K)⟩
instance : One (TensorClass.{v} I K) := ⟨ofRaw (Raw.one I K)⟩

@[simp] theorem ofRaw_add (X Y : Raw.{v} I K) : ofRaw (X.add Y) = ofRaw X + ofRaw Y := rfl

@[simp] theorem ofRaw_mul (X Y : Raw.{v} I K) : ofRaw (X.mul Y) = ofRaw X * ofRaw Y := rfl

@[simp] theorem ofRaw_zero : ofRaw (Raw.zero.{v} I K) = 0 := rfl

@[simp] theorem ofRaw_one : ofRaw (Raw.one.{v} I K) = 1 := rfl

theorem class_add_comm (X Y : TensorClass.{v} I K) : X + Y = Y + X :=
  Quotient.inductionOn₂ X Y fun x y => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.sumComm _ _) (sumCoeff_comm x.coeff y.coeff)

theorem class_zero_add (X : TensorClass.{v} I K) : 0 + X = X := by
  let (i : I) : IsEmpty ((Raw.zero.{v} I K).Leg i) := inferInstanceAs (IsEmpty PEmpty)
  exact
  Quotient.inductionOn X fun x => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.emptySum _ _) (zero_sumCoeff x.coeff)

theorem class_mul_comm (X Y : TensorClass.{v} I K) : X * Y = Y * X :=
  Quotient.inductionOn₂ X Y fun x y => Quotient.sound (x.mul_comm_equivalent y)

theorem class_one_mul (X : TensorClass.{v} I K) : 1 * X = X :=
  Quotient.inductionOn X fun x => Quotient.sound (x.one_mul_equivalent)

variable [Nonempty I]

theorem class_zero_mul (X : TensorClass.{v} I K) : 0 * X = 0 :=
  Quotient.inductionOn X fun x => Quotient.sound (x.zero_mul_equivalent)

theorem class_left_distrib (X Y Z : TensorClass.{v} I K) :
    X * (Y + Z) = X * Y + X * Z :=
  Quotient.inductionOn₃ X Y Z fun x y z => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.prodSumDistrib _ _ _)
      (sumCoeff_product_distrib x.coeff y.coeff z.coeff)

/-- The restriction classes form the tensor semiring of the manuscript. -/
instance : CommSemiring (TensorClass.{v} I K) where
  add_assoc X Y Z := Quotient.inductionOn₃ X Y Z fun x y z => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.sumAssoc _ _ _) (sumCoeff_assoc x.coeff y.coeff z.coeff)
  add_comm := class_add_comm
  zero_add := class_zero_add
  add_zero X := (class_add_comm X 0).trans (class_zero_add X)
  nsmul := nsmulRec
  mul_assoc X Y Z := Quotient.inductionOn₃ X Y Z fun x y z =>
    Quotient.sound (x.mul_assoc_equivalent y z)
  mul_comm := class_mul_comm
  one_mul := class_one_mul
  mul_one X := (class_mul_comm X 1).trans (class_one_mul X)
  zero_mul := class_zero_mul
  mul_zero X := (class_mul_comm X 0).trans (class_zero_mul X)
  left_distrib := class_left_distrib
  right_distrib X Y Z := by rw [class_mul_comm, class_left_distrib, class_mul_comm Z X, class_mul_comm Z Y]

omit [Nonempty I] in
/-- Both arguments of block direct sum are monotone under restriction. -/
theorem add_mono {X Y U V : TensorClass.{v} I K} (h : X ≤ Y) (g : U ≤ V) :
    X + U ≤ Y + V := by
  induction X using Quotient.inductionOn
  induction Y using Quotient.inductionOn
  induction U using Quotient.inductionOn
  induction V using Quotient.inductionOn
  exact restrict_sum h g

omit [Nonempty I] in
/-- Both arguments of tensor product are monotone under restriction. -/
theorem mul_mono {X Y U V : TensorClass.{v} I K} (h : X ≤ Y) (g : U ≤ V) :
    X * U ≤ Y * V := by
  induction X using Quotient.inductionOn
  induction Y using Quotient.inductionOn
  induction U using Quotient.inductionOn
  induction V using Quotient.inductionOn
  exact Raw.mul_restricts h g

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.Fused.B0097x1
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookCubePrices
section
/-!
# Diagonal independence for the finite sites of two doubled cubes

The flat law on each doubled cube determines its diagonal price even after
inner corners and arbitrary sites of the cube have been adjoined. Together
with the joint corner price these facts imply equation `eq:book-independence`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Set
open scoped RealInnerProductSpace Classical

section

variable {ι : Type*} [Fintype ι]

theorem mem_coordinateCubeCorners_iff {a : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ coordinateCubeCorners ι a ↔ ∀ j, x j = -a ∨ x j = a := by
  rw [coordinateCubeCorners, Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    simpa using (Fintype.mem_piFinset.mp hy j)
  · intro h
    refine ⟨WithLp.ofLp x, Fintype.mem_piFinset.mpr (fun j ↦ ?_), rfl⟩
    simpa using h j

theorem coordinateCubeCorners_nonempty (ι : Type*) [Fintype ι] (a : ℝ) :
    (coordinateCubeCorners ι a).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ a), mem_coordinateCubeCorners_iff.mpr (fun _ ↦ Or.inr rfl)⟩

theorem doubled_cube_corners :
    coordinateCubeCorners ι 2 = (coordinateCubeCorners ι 1).image ((2 : ℝ) • ·) := by
  ext x
  rw [mem_coordinateCubeCorners_iff, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨(1 / 2 : ℝ) • x, mem_coordinateCubeCorners_iff.mpr (fun j ↦ ?_), ?_⟩
    · rcases hx j with h | h <;> simp [PiLp.smul_apply, h]
    · rw [smul_smul]; norm_num
  · rintro ⟨v, hv, rfl⟩ j
    rcases mem_coordinateCubeCorners_iff.mp hv j with h | h <;> simp [PiLp.smul_apply, h]

/-- The number designated by `D` in the cube construction. -/
def innerCubeWidth (ι : Type*) [Fintype ι] : ℝ :=
  meanWidth (coordinateCubeCorners ι 1) (coordinateCubeCorners_nonempty ι 1)

theorem meanWidth_doubled_cube_corners :
    meanWidth (coordinateCubeCorners ι 2) (coordinateCubeCorners_nonempty ι 2) =
      2 * innerCubeWidth ι := by
  simp only [doubled_cube_corners, innerCubeWidth]
  convert! (meanWidth_smul (coordinateCubeCorners ι 1) (coordinateCubeCorners_nonempty ι 1)
      (show (0 : ℝ) ≤ 2 by norm_num)) using 1
  congr! 3

variable {X : Type*} [DecidableEq X] {δ : Finset X → ℝ}

/-- In the two doubled cube charts, the flat law and the joint price on the
outer corners imply independence for all finite choices of sites. -/
theorem doubled_cube_diagonal_independence (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (f g : EuclideanSpace ℝ ι → X) (hcharts : (coordinateCube ι 1).EqOn f g)
    (hf : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty),
      (S : Set _) ⊆ coordinateCube ι 2 → δ (S.image f) = meanWidth S hS)
    (hg : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty),
      (S : Set _) ⊆ coordinateCube ι 2 → δ (S.image g) = meanWidth S hS)
    (hboth : δ ((coordinateCubeCorners ι 2).image f ∪ (coordinateCubeCorners ι 2).image g) =
      3 * innerCubeWidth ι)
    (L N : Finset (EuclideanSpace ℝ ι))
    (hL : (L : Set _) ⊆ coordinateCube ι 2) (hN : (N : Set _) ⊆ coordinateCube ι 2) :
    let K := (coordinateCubeCorners ι 1).image f
    δ (K ∪ L.image f ∪ N.image g) = δ (K ∪ L.image f) + δ (K ∪ N.image g) - δ K := by
  let V := coordinateCubeCorners ι 1
  let W := coordinateCubeCorners ι 2
  have hV := coordinateCubeCorners_nonempty ι 1
  have hW := coordinateCubeCorners_nonempty ι 2
  have hsmall : (V : Set _) ⊆ coordinateCube ι 1 := by
    rw [← convexHull_coordinateCubeCorners (zero_le_one' ℝ)]
    exact subset_convexHull _ _
  have hsmall' : (V : Set _) ⊆ coordinateCube ι 2 :=
    hsmall.trans (coordinateCube_one_subset_interior_two.trans interior_subset)
  have hlarge : (W : Set _) ⊆ coordinateCube ι 2 := by
    rw [← convexHull_coordinateCubeCorners (by norm_num : (0 : ℝ) ≤ 2)]
    exact subset_convexHull _ _
  have hside (k : EuclideanSpace ℝ ι → X) (hk : ∀ (S : Finset (EuclideanSpace ℝ ι))
      (hS : S.Nonempty), (S : Set _) ⊆ coordinateCube ι 2 → δ (S.image k) = meanWidth S hS)
      (T : Finset (EuclideanSpace ℝ ι)) (hT : (T : Set _) ⊆ coordinateCube ι 2) :
      δ (V.image k ∪ T.image k ∪ W.image k) = 2 * innerCubeWidth ι := by
    have hVT : (↑(V ∪ T) : Set _) ⊆ coordinateCube ι 2 := by
      simpa only [Finset.coe_union] using Set.union_subset hsmall' hT
    have hVT' : (↑(V ∪ T) : Set _) ⊆ convexHull ℝ (W : Set (EuclideanSpace ℝ ι)) := by
      simpa only [W, convexHull_coordinateCubeCorners (by norm_num : (0 : ℝ) ≤ 2)] using hVT
    have h := hk (W ∪ (V ∪ T)) (hW.mono Finset.subset_union_left)
      (by simpa only [Finset.coe_union] using Set.union_subset hlarge hVT)
    simp only [Finset.image_union] at h
    rw [Finset.union_comm (W.image k)] at h
    apply h.trans
    convert! (meanWidth_union_of_subset_convexHull hW hVT').trans meanWidth_doubled_cube_corners using 1
    congr! 3
  have hK : V.image f = V.image g := Finset.image_congr (fun x hx ↦ hcharts (hsmall hx))
  apply book_independence_of_corner_bounds hs hm (V.image f) (W.image f) (W.image g)
    (L.image f) (N.image g) (hV.image f) (innerCubeWidth ι)
  · exact hf V hV hsmall'
  · exact (hside f hf L hL).le
  · rw [hK]
    exact (hside g hg N hN).le
  · rw [← hboth]
    apply hm ((hW.image f).mono Finset.subset_union_left)
    exact Finset.union_subset_union_left Finset.subset_union_right

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookCornerIncrement
section
/-! # Diagonal price increments in the doubled cubes

Over any finite set in the second doubled cube containing the inner corners,
a fixed point of the first chart contributes precisely its increment over
the corners alone. Adjoining a point between two occupied sites has zero
increment.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set
open scoped Classical

variable {ι X : Type*} [Fintype ι] {δ : Finset X → ℝ}

/-- The corner independence equation gives a single additive increment for
adjoining the opposite tip to every finite configuration over the corners. -/
theorem opposite_tip_price_of_corner_prices (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (b c : EuclideanSpace ℝ ι → X) (hbc : (coordinateCube ι 1).EqOn b c)
    (hb : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty),
      (S : Set _) ⊆ coordinateCube ι 2 → δ (S.image b) = meanWidth S hS)
    (hc : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty),
      (S : Set _) ⊆ coordinateCube ι 2 → δ (S.image c) = meanWidth S hS)
    (hboth : δ ((coordinateCubeCorners ι 2).image b ∪ (coordinateCubeCorners ι 2).image c) =
      3 * innerCubeWidth ι)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ coordinateCube ι 2)
    {T : Finset (EuclideanSpace ℝ ι)} (hCT : coordinateCubeCorners ι 1 ⊆ T)
    (hT : (T : Set _) ⊆ coordinateCube ι 2) :
    let C := (coordinateCubeCorners ι 1).image b
    δ (insert (b z) (T.image c)) = δ (T.image c) + (δ (insert (b z) C) - δ C) := by
  let C := (coordinateCubeCorners ι 1).image b
  have hcorners : (↑(coordinateCubeCorners ι 1) : Set _) ⊆ coordinateCube ι 1 := by
    rw [← convexHull_coordinateCubeCorners (zero_le_one' ℝ)]
    exact subset_convexHull _ _
  have hsub : C ⊆ T.image c := by
    have heq : C = (coordinateCubeCorners ι 1).image c :=
      Finset.image_congr (fun x hx ↦ hbc (hcorners hx))
    exact heq ▸ Finset.image_subset_image hCT
  have h := doubled_cube_diagonal_independence hs hm b c hbc hb hc hboth {z} T
    (by simpa using hz) hT
  change δ (C ∪ ({z} : Finset _).image b ∪ T.image c) =
    δ (C ∪ ({z} : Finset _).image b) + δ (C ∪ T.image c) - δ C at h
  simp only [Finset.image_singleton, Finset.union_singleton, Finset.insert_union,
    Finset.union_eq_right.mpr hsub] at h
  dsimp only
  linarith

/-- A point between two occupied sites has zero marginal price. The two wire
prices sum to the wire price between the endpoints, so submodularity leaves
no room for a price increase. -/
theorem price_insert_of_dist_add [PseudoMetricSpace X] (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hp : ∀ u v : X, δ {u, v} = dist u v)
    (T : Finset X) {u v z : X} (hu : u ∈ T) (hv : v ∈ T)
    (hz : dist u z + dist z v = dist u v) :
    δ (insert z T) = δ T := by
  by_cases h : z ∈ T
  · simp [h]
  have he : ({u, v} : Finset X) ⊆ T := Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
  have hn : ({u, v} : Finset X).Nonempty := Finset.insert_nonempty ..
  have hi : ({z} : Finset X) ⊆ {u, z} ∩ {z, v} := by simp
  have hsub := hs ((Finset.singleton_nonempty z).mono hi)
  have h0 : δ {z} = 0 := by simpa using hp z z
  have hunion : ({u, z} : Finset X) ∪ {z, v} = insert z {u, v} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hunion, hp, hp, hz, ← hp u v] at hsub
  have hin := intersectingSubmodular_iff_diminishingIncrements.mp hs hn he h
  have hnonneg := hm (Finset.singleton_nonempty z) hi
  rw [h0] at hnonneg
  exact le_antisymm (by linarith) (hm ⟨u, hu⟩ (Finset.subset_insert ..))

/-- In a CAT(0) space, contracting an occupied site toward another occupied
site creates a point with zero marginal price. -/
theorem price_insert_catZero_segment [MetricSpace X] (hX : HyperbolicObstruction.CATZero X)
    (hs : IntersectingSubmodular δ) (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hp : ∀ u v : X, δ {u, v} = dist u v) (T : Finset X) (u v : X)
    (hu : u ∈ T) (hv : v ∈ T) (t : ℝ) (ht : t ∈ Icc 0 1) :
    δ (insert (HyperbolicObstruction.CATZero.segment hX u v t) T) = δ T := by
  apply price_insert_of_dist_add hs hm hp _ hu hv
  rw [HyperbolicObstruction.CATZero.segment_left hX _ _ ht,
    HyperbolicObstruction.CATZero.segment_right hX _ _ ht]
  ring

end SpectralBooks
end LinearAlgebra
end OAI
end
end
end

-- PART OAI.SpectralParts.P17
section


-- MODULE OAI.Fused.B0140
section
-- SOURCE OAI.Geometry.HyperbolicGroups.Moment
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α : Type*} [Fintype α]

def variance (μ : FiniteLaw α) (f : α → ℝ) : ℝ :=
  μ.expect (fun a => (f a - μ.expect f) ^ 2)

lemma variance_nonneg (μ : FiniteLaw α) (f : α → ℝ) : 0 ≤ μ.variance f :=
  μ.expect_nonneg (fun _ => sq_nonneg _)

lemma variance_eq (μ : FiniteLaw α) (f : α → ℝ) :
    μ.variance f = μ.expect (fun a => f a ^ 2) - μ.expect f ^ 2 := by
  unfold variance
  simp_rw [sub_sq, show ∀ a, 2 * f a * μ.expect f = (2 * μ.expect f) * f a by intro a; ring]
  rw [μ.expect_add, μ.expect_sub, μ.expect_mul, μ.expect_const]
  ring

lemma expect_abs_sub_le (μ : FiniteLaw α) (f : α → ℝ) :
    μ.expect (fun a => |f a - μ.expect f|) ≤ Real.sqrt (μ.variance f) := by
  simpa only [sq_abs, variance] using μ.expect_le_sqrt (fun a => |f a - μ.expect f|)

lemma markov (μ : FiniteLaw α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) {c : ℝ}
    (hc : 0 < c) : μ.prob (fun a => c ≤ f a) ≤ μ.expect f / c := by
  classical
  apply (le_div_iff₀ hc).mpr
  rw [prob]
  calc
    _ = μ.expect (fun a => c * if c ≤ f a then 1 else 0) := by
      rw [μ.expect_mul]; ring
    _ ≤ μ.expect f := μ.expect_mono fun a => by
      split_ifs with h <;> simp_all

lemma chebyshev (μ : FiniteLaw α) (f : α → ℝ) {c : ℝ} (hc : 0 < c) :
    μ.prob (fun a => c ≤ |f a - μ.expect f|) ≤ μ.variance f / c ^ 2 := by
  classical
  have he (a : α) : c ≤ |f a - μ.expect f| ↔ c ^ 2 ≤ (f a - μ.expect f) ^ 2 := by
    rw [← sq_abs (f a - μ.expect f)]
    exact (sq_le_sq₀ hc.le (abs_nonneg _)).symm
  simp_rw [he]
  exact μ.markov _ (fun _ => sq_nonneg _) (sq_pos_of_pos hc)

end FiniteLaw

namespace TableModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq A]

def candidateCount (support : R → Finset F) (C : Finset (F → A))
    (w : Entry (A := A) support → Bool) : ℕ := (C.filter (IsMatch support w)).card

omit [Fintype F] in
lemma expect_candidateCount (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (C : Finset (F → A)) :
    (law support p hp).expect (fun w => (candidateCount support C w : ℝ)) =
      C.card * ∏ r, p r := by
  classical
  have he (w : Entry (A := A) support → Bool) :
      (candidateCount support C w : ℝ) = ∑ σ ∈ C, if IsMatch support w σ then 1 else 0 := by
    simp [candidateCount]
  simp_rw [he]
  unfold FiniteLaw.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ σ ∈ C, (∏ r, p r) := by
      apply Finset.sum_congr rfl
      intro σ _
      exact prob_isMatch support p hp σ
    _ = _ := by simp

omit [Fintype F] in
lemma expect_candidateCount_sq (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (C : Finset (F → A)) :
    (law support p hp).expect (fun w => (candidateCount support C w : ℝ) ^ 2) =
      ∑ σ ∈ C, ∑ τ ∈ C,
        (law support p hp).prob (fun w => IsMatch support w σ ∧ IsMatch support w τ) := by
  classical
  have hc (w : Entry (A := A) support → Bool) :
      (candidateCount support C w : ℝ) ^ 2 =
      ∑ σ ∈ C, ∑ τ ∈ C, if IsMatch support w σ ∧ IsMatch support w τ then 1 else 0 := by
    have hcount : (candidateCount support C w : ℝ) =
        ∑ σ ∈ C, if IsMatch support w σ then 1 else 0 := by simp [candidateCount]
    rw [hcount, pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    by_cases hσ : IsMatch support w σ <;> by_cases hτ : IsMatch support w τ <;> simp [hσ, hτ]
  simp_rw [hc]
  unfold FiniteLaw.prob FiniteLaw.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_comm]

/-- Arbitrary fixed named fields, not pairwise-distinct numerical letters. -/
def pinCandidates (P : Finset F) (ξ : F → A) : Finset (F → A) :=
  Finset.univ.filter (fun σ => ∀ i ∈ P, σ i = ξ i)

lemma card_pinCandidates (P : Finset F) (ξ : F → A) :
    ((pinCandidates P ξ).card : ℝ) = (Fintype.card A : ℝ) ^ (Fintype.card F - P.card) := by
  rw [← sum_coincidence ξ P]
  simp [pinCandidates]

lemma sum_pin_coincidence (P W : Finset F) {σ ξ : F → A}
    (hσ : σ ∈ pinCandidates P ξ) :
    (∑ τ ∈ pinCandidates P ξ, if ∀ i ∈ W, σ i = τ i then (1 : ℝ) else 0) =
      (Fintype.card A : ℝ) ^ (Fintype.card F - (W ∪ P).card) := by
  classical
  have hp := (Finset.mem_filter.mp hσ).2
  rw [← sum_coincidence σ (W ∪ P)]
  unfold pinCandidates
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro τ _
  have he : (∀ i ∈ P, τ i = ξ i) ∧ (∀ i ∈ W, σ i = τ i) ↔
      ∀ i ∈ W ∪ P, τ i = σ i := by
    constructor
    · rintro ⟨h1,h2⟩ i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact (h2 i hi).symm
      · exact (h1 i hi).trans (hp i hi).symm
    · intro h
      exact ⟨fun i hi => (h i (Finset.mem_union_right W hi)).trans (hp i hi),
        fun i hi => (h i (Finset.mem_union_left P hi)).symm⟩
  rw [← ite_and]
  simp only [he]

lemma sum_pin_inverse_overlap (support : R → Finset F) (p : R → ℝ)
    (P : Finset F) {σ ξ : F → A} (hσ : σ ∈ pinCandidates P ξ) :
    (∑ τ ∈ pinCandidates P ξ, (∏ r ∈ overlapRows support σ τ, p r)⁻¹) =
      ∑ J : Finset R, (Fintype.card A : ℝ) ^
        (Fintype.card F - (J.biUnion support ∪ P).card) *
        ∏ r ∈ J, ((p r)⁻¹ - 1) := by
  classical
  simp_rw [inverse_overlap_expansion]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [← sum_pin_coincidence P (J.biUnion support) hσ, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro τ _
  split_ifs <;> simp_all

/-- Exact second moment, uniform in all pinned values. -/
lemma expect_pinCount_sq (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (hpos : ∀ r, 0 < p r)
    (P : Finset F) (ξ : F → A) :
    (law support p hp).expect (fun w => (candidateCount support (pinCandidates P ξ) w : ℝ) ^ 2) =
      (∏ r, p r) ^ 2 * (Fintype.card A : ℝ) ^ (Fintype.card F - P.card) *
      ∑ J : Finset R, (Fintype.card A : ℝ) ^
        (Fintype.card F - (J.biUnion support ∪ P).card) *
        ∏ r ∈ J, ((p r)⁻¹ - 1) := by
  classical
  rw [expect_candidateCount_sq]
  simp_rw [prob_pair support p hp hpos, div_eq_mul_inv, ← Finset.mul_sum]
  calc
    _ = (∏ r, p r) ^ 2 * ∑ σ ∈ pinCandidates P ξ,
        ∑ J : Finset R, (Fintype.card A : ℝ) ^
          (Fintype.card F - (J.biUnion support ∪ P).card) *
          ∏ r ∈ J, ((p r)⁻¹ - 1) := by
      congr 1
      apply Finset.sum_congr rfl
      intro σ hσ
      exact sum_pin_inverse_overlap support p P hσ
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_pinCandidates]; ring

/-- Every nonempty row overlap, and only those overlaps, contributes to variance. -/
lemma variance_pinCount (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (hpos : ∀ r, 0 < p r)
    (P : Finset F) (ξ : F → A) :
    (law support p hp).variance (fun w => (candidateCount support (pinCandidates P ξ) w : ℝ)) =
      (∏ r, p r) ^ 2 * (Fintype.card A : ℝ) ^ (Fintype.card F - P.card) *
      ∑ J ∈ (Finset.univ : Finset (Finset R)).erase ∅, (Fintype.card A : ℝ) ^
        (Fintype.card F - (J.biUnion support ∪ P).card) *
        ∏ r ∈ J, ((p r)⁻¹ - 1) := by
  rw [FiniteLaw.variance_eq, expect_pinCount_sq support p hp hpos,
    expect_candidateCount, card_pinCandidates]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset R))]
  simp only [Finset.biUnion_empty, Finset.empty_union, Finset.prod_empty, mul_one]
  ring

end TableModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Chernoff
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α : Type*} [Fintype α]

lemma prob_mono (μ : FiniteLaw α) {E F : α → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ a, E a → F a) : μ.prob E ≤ μ.prob F := by
  apply μ.expect_mono
  intro a
  by_cases he : E a
  · simp [he,h a he]
  · simp [he]
    split_ifs <;> norm_num

lemma prob_or_le (μ : FiniteLaw α) (E F : α → Prop) [DecidablePred E] [DecidablePred F] :
    μ.prob (fun a => E a ∨ F a) ≤ μ.prob E + μ.prob F := by
  rw [prob, prob, prob, ← μ.expect_add]
  apply μ.expect_mono
  intro a
  by_cases he : E a <;> by_cases hf : F a <;> simp [he,hf]

lemma bernoulli_centered_exp_le {p t : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : |t| ≤ 1) :
    (1-p)*Real.exp (t*(0-p)) + p*Real.exp (t*(1-p)) ≤ Real.exp (p*t^2) := by
  have he : Real.exp t - 1 - t ≤ t^2 :=
    (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ht)
  calc
    _ = Real.exp (-t*p) * (1+p*(Real.exp t-1)) := by
      rw [show t*(1-p) = -t*p+t by ring, show t*(0-p) = -t*p by ring, Real.exp_add]
      ring
    _ ≤ Real.exp (-t*p) * Real.exp (p*(Real.exp t-1)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have hh := Real.add_one_le_exp (p*(Real.exp t-1))
      linarith
    _ = Real.exp (p*(Real.exp t-1-t)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hp.1)

/-- The centered Bernoulli count in a specified trial set. Trials belonging to
other table entries are integrated out, not made dependent. -/
def centeredCount {I : Type*} [Fintype I] (p : I → ℝ) (S : Finset I) (w : I → Bool) : ℝ :=
  ∑ i ∈ S, ((if w i then (1:ℝ) else 0) - p i)

lemma centeredCount_mgf {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (S : Finset I) {t : ℝ} (ht : |t| ≤ 1) :
    (bernoulliProduct p hp).expect (fun w => Real.exp (t*centeredCount p S w)) ≤
      Real.exp ((∑ i ∈ S, p i)*t^2) := by
  classical
  have hx (w : I → Bool) : Real.exp (t*centeredCount p S w) =
      ∏ i, Real.exp (t*(if i ∈ S then (if w i then (1:ℝ) else 0)-p i else 0)) := by
    rw [← Real.exp_sum]
    congr 1
    simp only [centeredCount,Finset.mul_sum,mul_ite,mul_zero]
    simp only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  simp_rw [hx]
  rw [bernoulliProduct_expect_product p hp
    (fun i (b : Bool) => Real.exp (t*(if i ∈ S then (if b then (1:ℝ) else 0)-p i else 0)))]
  calc
    _ ≤ ∏ i, Real.exp (if i ∈ S then p i*t^2 else 0) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hp i).2) (Real.exp_pos _).le)
          (mul_nonneg (hp i).1 (Real.exp_pos _).le)
      · intro i _
        by_cases hi : i ∈ S
        · simpa [hi] using bernoulli_centered_exp_le (hp i) ht
        · simp [hi]
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp [Finset.sum_mul]

/-- Two-sided multiplicative Chernoff estimate, with an explicit constant 4.
It suffices for the simultaneous six-letter pair counts. -/
theorem centeredCount_chernoff {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (S : Finset I)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    (bernoulliProduct p hp).prob (fun w => ε*(∑ i ∈ S, p i) ≤ |centeredCount p S w|) ≤
      2*Real.exp (-ε^2*(∑ i ∈ S, p i)/4) := by
  classical
  let μ := bernoulliProduct p hp
  let m := ∑ i ∈ S, p i
  let t := ε/2
  have ht : 0 < t := half_pos hε
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have htail (s : ℝ) (hs : |s| = t) :
      μ.prob (fun w => t*ε*m ≤ s*centeredCount p S w) ≤ Real.exp (-ε^2*m/4) := by
    have hh := μ.markov (fun w => Real.exp (s*centeredCount p S w))
      (fun _ => (Real.exp_pos _).le) (Real.exp_pos (t*ε*m))
    have hm := centeredCount_mgf p hp S (show |s| ≤ 1 by rw [hs]; exact ht1)
    have hsq : s^2 = t^2 := by rw [← sq_abs,hs]
    have he : μ.prob (fun w => t*ε*m ≤ s*centeredCount p S w) =
        μ.prob (fun w => Real.exp (t*ε*m) ≤ Real.exp (s*centeredCount p S w)) := by
      congr 1; funext w; exact propext Real.exp_le_exp.symm
    rw [he]
    apply hh.trans
    apply (div_le_div_of_nonneg_right hm (Real.exp_pos _).le).trans
    rw [← Real.exp_sub,hsq]
    apply le_of_eq
    congr 1
    dsimp [t,m]
    ring
  have hu := htail t (abs_of_pos ht)
  have hl := htail (-t) (by rw [abs_neg,abs_of_pos ht])
  have hh : μ.prob (fun w => ε*m ≤ |centeredCount p S w|) ≤
      μ.prob (fun w => t*ε*m ≤ t*centeredCount p S w ∨ t*ε*m ≤ -t*centeredCount p S w) := by
    apply μ.prob_mono
    intro w hw
    rcases le_abs.mp hw with h | h
    · left; nlinarith
    · right; nlinarith
  exact hh.trans ((μ.prob_or_le _ _).trans (by linarith))

end FiniteLaw
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.GenericTable
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace BernoulliCandidates
variable {V S I A : Type*} [Fintype V] [Fintype S] [Fintype I] [Fintype A]
  [DecidableEq V] [DecidableEq S] [DecidableEq I] [DecidableEq A]

/-- Row positions of a candidate may belong to the same array. Actual trials,
not row positions, are the independent Bernoulli variables. -/
def Present (row : (V → A) → S → I) (w : I → Bool) (σ : V → A) : Prop :=
  ∀ s, w (row σ s) = true

instance (row : (V → A) → S → I) (w : I → Bool) (σ : V → A) :
    Decidable (Present row w σ) := inferInstanceAs (Decidable (∀ position, w (row σ position) = true))

def count (row : (V → A) → S → I) (C : Finset (V → A)) (w : I → Bool) : ℕ :=
  (C.filter (Present row w)).card

def shared (row : (V → A) → S → I) (σ τ : V → A) : Finset S :=
  Finset.univ.filter (fun s => ∃ r, row τ s = row σ r)

omit [Fintype V] [Fintype I] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma shared_image (row : (V → A) → S → I) (σ τ : V → A) :
    (Finset.univ.image (row σ)) ∩ (Finset.univ.image (row τ)) =
      (shared row σ τ).image (row τ) := by
  classical
  ext i
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
    shared, Finset.mem_filter]
  constructor
  · rintro ⟨⟨r,hr⟩,⟨s,hs⟩⟩
    exact ⟨s, ⟨r, hs.trans hr.symm⟩, hs⟩
  · rintro ⟨s, ⟨r,he⟩,hs⟩
    exact ⟨⟨r, he.symm.trans hs⟩,⟨s,hs⟩⟩

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma prob_present (row : (V → A) → S → I) (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (σ : V → A)
    (hi : Function.Injective (row σ)) :
    (FiniteLaw.bernoulliProduct p hp).prob (fun w => Present row w σ) =
      ∏ s, p (row σ s) := by
  classical
  have he (w : I → Bool) : Present row w σ ↔
      ∀ i ∈ Finset.univ.image (row σ), w i = true := by
    simp [Present]
  simp only [FiniteLaw.prob, he]
  rw [FiniteLaw.bernoulliProduct_all,
    Finset.prod_image (fun _ _ _ _ h => hi h)]

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma prob_pair (row : (V → A) → S → I) (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (σ τ : V → A)
    (hσ : Function.Injective (row σ)) (hτ : Function.Injective (row τ))
    (hpos : ∀ s, 0 < p (row τ s)) :
    (FiniteLaw.bernoulliProduct p hp).prob (fun w => Present row w σ ∧ Present row w τ) =
      (∏ s, p (row σ s)) * (∏ s, p (row τ s)) *
        (∏ s ∈ shared row σ τ, p (row τ s))⁻¹ := by
  classical
  have he (w : I → Bool) : Present row w σ ∧ Present row w τ ↔
      ∀ i ∈ Finset.univ.image (row σ) ∪ Finset.univ.image (row τ), w i = true := by
    simp only [Present, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hσ, hτ⟩ i (⟨r, hr⟩ | ⟨r, hr⟩)
      · simpa only [← hr] using hσ r
      · simpa only [← hr] using hτ r
    · intro hh
      exact ⟨fun r => hh _ (Or.inl ⟨r, rfl⟩), fun r => hh _ (Or.inr ⟨r, rfl⟩)⟩
  have hov : (∏ i ∈ (Finset.univ.image (row σ)) ∩ (Finset.univ.image (row τ)), p i) =
      ∏ s ∈ shared row σ τ, p (row τ s) := by
    rw [shared_image, Finset.prod_image (fun _ _ _ _ h => hτ h)]
  have hne : (∏ s ∈ shared row σ τ, p (row τ s)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun s _ => hpos s))
  apply (eq_mul_inv_iff_mul_eq₀ hne).mpr
  simp only [FiniteLaw.prob, he]
  rw [FiniteLaw.bernoulliProduct_all, ← hov, Finset.prod_union_inter,
    Finset.prod_image (fun _ _ _ _ h => hσ h),
    Finset.prod_image (fun _ _ _ _ h => hτ h)]

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma expect_count (row : (V → A) → S → I) (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (C : Finset (V → A))
    (hi : ∀ σ ∈ C, Function.Injective (row σ)) (q : S → ℝ)
    (hq : ∀ σ ∈ C, ∀ s, p (row σ s) = q s) :
    (FiniteLaw.bernoulliProduct p hp).expect (fun w => (count row C w : ℝ)) =
      C.card * ∏ s, q s := by
  classical
  have he (w : I → Bool) : (count row C w : ℝ) =
      ∑ σ ∈ C, if Present row w σ then 1 else 0 := by simp [count]
  simp_rw [he]
  unfold FiniteLaw.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ σ ∈ C, ∏ s, q s := by
      apply Finset.sum_congr rfl
      intro σ hσ
      change (FiniteLaw.bernoulliProduct p hp).prob _ = _
      rw [prob_present row p hp σ (hi σ hσ)]
      simp_rw [hq σ hσ]
    _ = _ := by simp

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma variance_count (row : (V → A) → S → I) (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (C : Finset (V → A))
    (hi : ∀ σ ∈ C, Function.Injective (row σ)) (q : S → ℝ) (hpos : ∀ s, 0 < q s)
    (hq : ∀ σ ∈ C, ∀ s, p (row σ s) = q s) :
    (FiniteLaw.bernoulliProduct p hp).variance (fun w => (count row C w : ℝ)) =
      (∏ s, q s) ^ 2 * ∑ σ ∈ C, ∑ τ ∈ C, ((∏ s ∈ shared row σ τ, q s)⁻¹ - 1) := by
  classical
  have hc (w : I → Bool) : (count row C w : ℝ) ^ 2 =
      ∑ σ ∈ C, ∑ τ ∈ C, if Present row w σ ∧ Present row w τ then 1 else 0 := by
    have hc : (count row C w : ℝ) = ∑ σ ∈ C, if Present row w σ then 1 else 0 := by simp [count]
    rw [hc, pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    by_cases hσ : Present row w σ <;> by_cases hτ : Present row w τ <;> simp [hσ,hτ]
  have hs : (FiniteLaw.bernoulliProduct p hp).expect (fun w => (count row C w : ℝ) ^ 2) =
      (∏ s, q s) ^ 2 * ∑ σ ∈ C, ∑ τ ∈ C, (∏ s ∈ shared row σ τ, q s)⁻¹ := by
    simp_rw [hc]
    unfold FiniteLaw.expect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro τ hτ
    change (FiniteLaw.bernoulliProduct p hp).prob _ = _
    rw [prob_pair row p hp σ τ (hi σ hσ) (hi τ hτ)
      (fun s => by rw [hq τ hτ]; exact hpos s)]
    simp_rw [hq σ hσ, hq τ hτ]
    ring
  rw [FiniteLaw.variance_eq, hs, expect_count row p hp C hi q hq]
  simp_rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- A fixed, finite overcount of all nonempty matching types. Types with
incompatible coordinate constraints simply have zero realizations. -/
abbrev OverlapType (S : Type*) [Fintype S] := {J : Finset S // J.Nonempty} × (S → S)

def OverlapEvent (row : (V → A) → S → I) (σ τ : V → A) (o : OverlapType S) : Prop :=
  ∀ s ∈ o.1.val, row τ s = row σ (o.2 s)

instance (row : (V → A) → S → I) (σ τ : V → A) (o : OverlapType S) :
    Decidable (OverlapEvent row σ τ o) := inferInstanceAs (Decidable (∀ s ∈ o.1.val, _))

omit [Fintype V] [Fintype I] [Fintype A] [DecidableEq V] [DecidableEq A] in
lemma inverse_overlap_le (row : (V → A) → S → I) (σ τ : V → A)
    (q : S → ℝ) (hq : ∀ s, 0 < q s) :
    (∏ s ∈ shared row σ τ, q s)⁻¹ - 1 ≤
      ∑ o : OverlapType S, if OverlapEvent row σ τ o then (∏ s ∈ o.1.val, q s)⁻¹ else 0 := by
  classical
  have hn (o : OverlapType S) :
      0 ≤ if OverlapEvent row σ τ o then (∏ s ∈ o.1.val, q s)⁻¹ else 0 := by
    split_ifs
    · exact inv_nonneg.mpr (Finset.prod_nonneg fun s _ => (hq s).le)
    · norm_num
  by_cases he : (shared row σ τ).Nonempty
  · let f (s : S) : S := if hs : ∃ r, row τ s = row σ r then Classical.choose hs else s
    let o : OverlapType S := (⟨shared row σ τ, he⟩, f)
    have ho : OverlapEvent row σ τ o := by
      intro s hs
      have hh : ∃ r, row τ s = row σ r := (Finset.mem_filter.mp hs).2
      exact by simpa [o,f,hh] using Classical.choose_spec hh
    have hsingle := Finset.single_le_sum (fun o _ => hn o) (Finset.mem_univ o)
    simp only [ho, ↓reduceIte] at hsingle
    exact (sub_le_self _ zero_le_one).trans hsingle
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp only [Finset.prod_empty, inv_one, sub_self]
    exact Finset.sum_nonneg fun o _ => hn o

omit [Fintype I] in
/-- Once one admissible second assignment is fixed, every other realization of
an overlap type agrees with it on the union of the selected row supports. This
is a counting fact, not an independence claim about different coordinate fields. -/
lemma overlap_assignment_count (row : (V → A) → S → I) (support : S → Finset V)
    (read : ∀ σ τ s, row σ s = row τ s → ∀ v ∈ support s, σ v = τ v)
    (C : Finset (V → A)) (σ : V → A) (o : OverlapType S) :
    (∑ τ ∈ C, if OverlapEvent row σ τ o then (1 : ℝ) else 0) ≤
      (Fintype.card A : ℝ) ^ (Fintype.card V - (o.1.val.biUnion support).card) := by
  classical
  by_cases he : ∃ τ ∈ C, OverlapEvent row σ τ o
  · obtain ⟨τ₀,hτ₀,he₀⟩ := he
    rw [← TableModel.sum_coincidence τ₀ (o.1.val.biUnion support)]
    calc
      _ ≤ ∑ τ ∈ C, if ∀ v ∈ o.1.val.biUnion support, τ v = τ₀ v then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro τ _
        by_cases hh : OverlapEvent row σ τ o
        · have hread : ∀ v ∈ o.1.val.biUnion support, τ v = τ₀ v := by
            intro v hv
            obtain ⟨s,hs,hv⟩ := Finset.mem_biUnion.mp hv
            exact read τ τ₀ s ((hh s hs).trans (he₀ s hs).symm) v hv
          rw [ite_eq_left hh, ite_eq_left hread]
        · simp only [hh, ↓reduceIte]
          split_ifs <;> norm_num
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
        (fun _ _ _ => by split_ifs <;> norm_num)
  · have hz : ∀ τ ∈ C, ¬OverlapEvent row σ τ o := by simpa using he
    simp only [Finset.sum_eq_zero (fun τ hτ => ite_eq_right (hz τ hτ))]
    positivity

end BernoulliCandidates
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Normalization
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β]

@[ext] lemma ext {μ ν : FiniteLaw α} (h : μ.mass = ν.mass) : μ = ν := by
  cases μ
  cases ν
  cases h
  rfl

/-- Normalization of nonnegative counts. Positivity is proved before this
construction is used to form the uniform present-star law. -/
def normalize (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (hz : 0 < ∑ a, f a) : FiniteLaw α where
  mass a := f a / ∑ a, f a
  nonneg a := div_nonneg (hf a) hz.le
  sum_one := by rw [← Finset.sum_div]; exact div_self (ne_of_gt hz)

lemma abs_sum_sub_const (f : α → ℝ) (c : ℝ) :
    |(∑ a, f a) - Fintype.card α * c| ≤ ∑ a, |f a - c| := by
  simpa [Finset.sum_sub_distrib] using Finset.abs_sum_le_sum_abs (fun a => f a - c) Finset.univ

/-- The exact deterministic normalization estimate
for branch fibers and for ordered-distinct leaf fibers. -/
theorem normalize_uniform_bound [Nonempty α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hz : 0 < ∑ a, f a) (c : ℝ) :
    (normalize f hf hz).totalVariation uniform ≤ (∑ a, |f a - c|) / ∑ a, f a := by
  let Z : ℝ := ∑ a, f a
  let n : ℝ := Fintype.card α
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := α)
  have hZ : 0 < Z := hz
  have hpoint (a : α) : |f a / Z - 1 / n| ≤ |f a - c| / Z + |c / Z - 1 / n| := by
    calc
      _ = |(f a - c) / Z + (c / Z - 1 / n)| := by congr 1; ring
      _ ≤ |(f a - c) / Z| + |c / Z - 1 / n| := abs_add_le _ _
      _ = _ := by rw [abs_div,abs_of_pos hZ]
  have hc : n * |c / Z - 1 / n| = |Z - n * c| / Z := by
    have he : n * (c / Z - 1 / n) = -(Z - n * c) / Z := by field_simp; ring
    calc
      _ = |n * (c / Z - 1 / n)| := by rw [abs_mul,abs_of_pos hn]
      _ = _ := by rw [he,abs_div,abs_of_pos hZ,abs_neg]
  have hs := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hpoint a)
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  change (∑ a, |f a / Z - 1 / n|) ≤ (∑ a, |f a - c|) / Z + n * |c / Z - 1 / n| at hs
  rw [hc] at hs
  have he := (div_le_div_of_nonneg_right (abs_sum_sub_const f c) hZ.le)
  change |Z - n * c| / Z ≤ (∑ a, |f a - c|) / Z at he
  unfold totalVariation normalize uniform
  change (∑ a, |f a / Z - 1 / n|) / 2 ≤ _
  linarith

lemma totalVariation_triangle (μ ν κ : FiniteLaw α) :
    μ.totalVariation κ ≤ μ.totalVariation ν + ν.totalVariation κ := by
  unfold totalVariation
  rw [← add_div,← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum fun a _ => abs_sub_le _ _ _

lemma totalVariation_map_le (μ ν : FiniteLaw α) (f : α → β) :
    (μ.map f).totalVariation (ν.map f) ≤ μ.totalVariation ν := by
  classical
  unfold totalVariation map
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b, ∑ a, |(if f a = b then μ.mass a else 0) - (if f a = b then ν.mass a else 0)| := by
      exact Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single (f a)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp

lemma map_map {γ : Type*} [Fintype γ] (μ : FiniteLaw α) (f : α → β) (g : β → γ) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  classical
  apply FiniteLaw.ext
  funext c
  unfold map
  simp only
  have hi (b : β) : (if g b = c then ∑ a, if f a = b then μ.mass a else 0 else 0) =
      ∑ a, if g b = c then (if f a = b then μ.mass a else 0) else 0 := by
    by_cases h : g b = c <;> simp [h]
  simp_rw [hi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have hj (b : β) : (if g b = c then (if f a = b then μ.mass a else 0) else 0) =
      (if f a = b then (if g (f a) = c then μ.mass a else 0) else 0) := by
    by_cases h : f a = b
    · subst b; simp
    · simp [h]
  simp_rw [hj]
  simp

lemma expect_abs_sub_le_relative (μ : FiniteLaw α) (f : α → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hm : 0 ≤ μ.expect f) (hv : μ.variance f ≤ r * μ.expect f ^ 2) :
    μ.expect (fun a => |f a - μ.expect f|) ≤ Real.sqrt r * μ.expect f := by
  calc
    _ ≤ Real.sqrt (μ.variance f) := μ.expect_abs_sub_le f
    _ ≤ Real.sqrt (r * μ.expect f ^ 2) := Real.sqrt_le_sqrt hv
    _ = _ := by rw [Real.sqrt_mul hr,Real.sqrt_sq hm]

end FiniteLaw
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.StarModel
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B A : Type*} [DecidableEq F]

/-- Actual amalgamated fields: one copy in U, one copy per branch outside U. -/
abbrev Var (U : Finset F) := U ⊕ (B × {f : F // f ∉ U})

/-- Actual amalgamated row positions; all positions still refer to the original
arrays, not to newly independent copies of an array. -/
abbrev Pos (support : R → Finset F) (U : Finset F) :=
  {r : R // support r ⊆ U} ⊕ (B × {r : R // ¬support r ⊆ U})

def coord (U : Finset F) (j : B) (f : F) : Var (B := B) U :=
  if h : f ∈ U then Sum.inl ⟨f,h⟩ else Sum.inr (j,⟨f,h⟩)

def field (U : Finset F) : Var (B := B) U → F
  | .inl f => f.val
  | .inr jf => jf.2.val

@[simp] lemma field_coord (U : Finset F) (j : B) (f : F) : field U (coord U j f) = f := by
  unfold coord
  split_ifs <;> rfl

lemma coord_injective (U : Finset F) (j : B) : Function.Injective (coord U j) := by
  intro f g h
  simpa using congrArg (field U) h

@[simp] lemma coord_in (U : Finset F) (j : B) (f : U) :
    coord U j f.val = Sum.inl f := by simp [coord, f.property]

@[simp] lemma coord_out (U : Finset F) (j : B) (f : {f : F // f ∉ U}) :
    coord U j f.val = Sum.inr (j,f) := by simp [coord, f.property]

def array (support : R → Finset F) (U : Finset F) : Pos (B := B) support U → R
  | .inl r => r.val
  | .inr jr => jr.2.val

def branch [Nonempty B] (support : R → Finset F) (U : Finset F) : Pos (B := B) support U → B
  | .inl _ => Classical.choice inferInstance
  | .inr jr => jr.1

def row [Nonempty B] (support : R → Finset F) (U : Finset F)
    (σ : Var (B := B) U → A) (s : Pos (B := B) support U) : TableModel.Entry (A := A) support :=
  ⟨array support U s, fun f => σ (coord U (branch support U s) f.val)⟩

def rowSupport [Nonempty B] [DecidableEq B] (support : R → Finset F) (U : Finset F)
    (s : Pos (B := B) support U) : Finset (Var (B := B) U) :=
  (support (array support U s)).image (coord U (branch support U s))

lemma read_row [Nonempty B] [DecidableEq B] (support : R → Finset F) (U : Finset F)
    (σ τ : Var (B := B) U → A) (s : Pos (B := B) support U)
    (h : row support U σ s = row support U τ s) :
    ∀ v ∈ rowSupport support U s, σ v = τ v := by
  intro v hv
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hv
  have he : (fun f : support (array support U s) => σ (coord U (branch support U s) f.val)) =
      (fun f : support (array support U s) => τ (coord U (branch support U s) f.val)) := by
    exact eq_of_heq (Sigma.mk.inj h).2
  exact congrFun he ⟨f,hf⟩

/-- The only injectivity imposed is within one field across branches. -/
def InjectiveFields (U : Finset F) (σ : Var (B := B) U → A) : Prop :=
  ∀ f : {f : F // f ∉ U}, Function.Injective (fun j => σ (Sum.inr (j,f)))

instance [Fintype F] [Fintype B] [DecidableEq B] [DecidableEq A]
    (U : Finset F) (σ : Var (B := B) U → A) : Decidable (InjectiveFields U σ) :=
  inferInstanceAs (Decidable (∀ field : {f : F // f ∉ U}, ∀ branch other,
    σ (Sum.inr (branch, field)) = σ (Sum.inr (other, field)) → branch = other))

lemma row_injective [Nonempty B] (support : R → Finset F) (U : Finset F)
    (σ : Var (B := B) U → A) (hσ : InjectiveFields U σ) :
    Function.Injective (row support U σ) := by
  intro s t he
  have ha : array support U s = array support U t := congrArg Sigma.fst he
  cases s with
  | inl r =>
    cases t with
    | inl q => exact congrArg Sum.inl (Subtype.ext ha)
    | inr jq => exact False.elim (jq.2.property ((show r.val = jq.2.val from ha) ▸ r.property))
  | inr jr =>
    cases t with
    | inl q => exact False.elim (jr.2.property ((show q.val = jr.2.val from ha.symm) ▸ q.property))
    | inr kq =>
      obtain ⟨j,r⟩ := jr
      obtain ⟨k,q⟩ := kq
      have hrq : r = q := Subtype.ext ha
      subst q
      have hf : ∃ f ∈ support r.val, f ∉ U := by simpa [Finset.subset_iff] using r.property
      obtain ⟨f,hf,hfu⟩ := hf
      have he' : (fun f : support r.val => σ (coord U j f.val)) =
          (fun f : support r.val => σ (coord U k f.val)) := eq_of_heq (Sigma.mk.inj he).2
      have hk := congrFun he' ⟨f,hf⟩
      have hjk : j = k := hσ ⟨f,hfu⟩ (by simpa [coord,hfu] using hk)
      subst k
      rfl

/-- Every actual branch is a master match exactly when every amalgamated row
trial is present. This identity permits the later coupling on actual matches. -/
lemma present_iff [Nonempty B] (support : R → Finset F) (U : Finset F)
    (σ : Var (B := B) U → A) (w : TableModel.Entry (A := A) support → Bool) :
    BernoulliCandidates.Present (row support U) w σ ↔
      ∀ j : B, TableModel.IsMatch support w (fun f => σ (coord U j f)) := by
  constructor
  · intro h j r
    by_cases hr : support r ⊆ U
    · have he : row support U σ (Sum.inl ⟨r,hr⟩) =
          TableModel.row support (fun f => σ (coord U j f)) r := by
        dsimp [row,TableModel.row,array,branch]
        congr 1
        funext f
        simp [coord,hr f.property]
      rw [← he]
      exact h _
    · exact h (Sum.inr (j,⟨r,hr⟩))
  · intro h s
    exact h (branch support U s) (array support U s)

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.StarModelFurther
section
namespace OAI

section
section
noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction

namespace StarModel
variable {F B A : Type*}

lemma fieldwise_iff (U : Finset F) (σ : Var (B := B) U → A) :
    PinnedAssignments.Fieldwise (field U) σ ↔ InjectiveFields U σ := by
  constructor
  · intro h f j k he
    have hh := h (.inr (j,f)) (.inr (k,f)) rfl he
    exact congrArg (fun v : B × {f : F // f ∉ U} => v.1) (Sum.inr.inj hh)
  · intro h v w ht he
    cases v with
    | inl f =>
      cases w with
      | inl g => exact congrArg Sum.inl (Subtype.ext ht)
      | inr kg => exact False.elim (kg.2.property ((show f.val = kg.2.val from ht) ▸ f.property))
    | inr jf =>
      cases w with
      | inl g => exact False.elim (jf.2.property ((show g.val = jf.2.val from ht.symm) ▸ g.property))
      | inr kg =>
        obtain ⟨j,f⟩ := jf
        obtain ⟨k,g⟩ := kg
        have hfg : f = g := Subtype.ext ht
        subst g
        exact congrArg (fun j => Sum.inr (j,f)) (h f he)

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.StarIncidence
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B : Type*} [DecidableEq F] [DecidableEq B]

def center (U : Finset F) (W : Finset (Var (B := B) U)) : Finset F :=
  W.toLeft.image Subtype.val

def wing (U : Finset F) (W : Finset (Var (B := B) U)) (j : B) : Finset F :=
  (W.toRight.filter (fun jf => jf.1 = j)).image (fun jf => jf.2.val)

omit [DecidableEq B] in
lemma center_subset (U : Finset F) (W : Finset (Var (B := B) U)) : center U W ⊆ U := by
  intro f hf
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hf
  exact v.property

lemma wing_disjoint (U : Finset F) (W : Finset (Var (B := B) U)) (j : B) :
    Disjoint U (wing U W j) := by
  apply Finset.disjoint_left.mpr
  intro f hf hg
  obtain ⟨⟨k,g⟩,_,hgf⟩ := Finset.mem_image.mp hg
  exact g.property (hgf ▸ hf)

omit [DecidableEq B] in
lemma mem_center (U : Finset F) (W : Finset (Var (B := B) U)) (f : U) :
    f.val ∈ center U W ↔ Sum.inl f ∈ W := by
  simp only [center, Finset.mem_image,Finset.mem_toLeft]
  constructor
  · rintro ⟨g,hg,he⟩
    simpa only [Subtype.ext he] using hg
  · exact fun h => ⟨f,h,rfl⟩

lemma mem_wing (U : Finset F) (W : Finset (Var (B := B) U)) (j : B) (f : {f : F // f ∉ U}) :
    f.val ∈ wing U W j ↔ Sum.inr (j,f) ∈ W := by
  simp only [wing,Finset.mem_image,Finset.mem_filter,Finset.mem_toRight]
  constructor
  · rintro ⟨⟨k,g⟩,⟨hg,hkj⟩,hgf⟩
    dsimp only at hkj hgf
    subst k
    simpa only [Subtype.ext hgf] using hg
  · exact fun h => ⟨(j,f),⟨h,rfl⟩,rfl⟩

lemma coord_mem (U : Finset F) (W : Finset (Var (B := B) U)) (j : B) (f : F) :
    coord U j f ∈ W ↔ f ∈ center U W ∪ wing U W j := by
  by_cases hf : f ∈ U
  · have hn : f ∉ wing U W j := fun h => Finset.disjoint_left.mp (wing_disjoint U W j) hf h
    simp only [coord,hf,↓reduceDIte,Finset.mem_union,hn,or_false]
    exact (mem_center U W ⟨f,hf⟩).symm
  · have hn : f ∉ center U W := fun h => hf (center_subset U W h)
    simp only [coord,hf,↓reduceDIte,Finset.mem_union,hn,false_or]
    exact (mem_wing U W j ⟨f,hf⟩).symm

omit [DecidableEq B] in
lemma card_center (U : Finset F) (W : Finset (Var (B := B) U)) :
    (center U W).card = W.toLeft.card := Finset.card_image_of_injective _ Subtype.val_injective

lemma card_wing (U : Finset F) (W : Finset (Var (B := B) U)) (j : B) :
    (wing U W j).card = (W.toRight.filter fun jf => jf.1 = j).card := by
  apply Finset.card_image_iff.mpr
  intro a ha b hb he
  apply Prod.ext
  · exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
  · exact Subtype.ext he

lemma card_decomposition [Fintype B] (U : Finset F) (W : Finset (Var (B := B) U)) :
    W.card = (center U W).card + ∑ j, (wing U W j).card := by
  rw [card_center]
  simp_rw [card_wing]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp only [Finset.mem_univ,Finset.filter_true]
  exact Finset.card_toLeft_add_card_toRight.symm

variable [Nonempty B]

lemma support_subset (support : R → Finset F) (U : Finset F)
    (W : Finset (Var (B := B) U)) (s : Pos (B := B) support U) :
    rowSupport support U s ⊆ W ↔
      support (array support U s) ⊆ center U W ∪ wing U W (branch support U s) := by
  rw [rowSupport,Finset.image_subset_iff]
  simp only [coord_mem]
  rfl

lemma center_support_subset (support : R → Finset F) (U : Finset F)
    (W : Finset (Var (B := B) U)) (r : {r : R // support r ⊆ U}) :
    rowSupport support U (Sum.inl r) ⊆ W ↔ support r.val ⊆ center U W := by
  rw [support_subset]
  constructor
  · intro h f hf
    rcases Finset.mem_union.mp (h hf) with hh | hh
    · exact hh
    · exact False.elim (Finset.disjoint_left.mp (wing_disjoint U W _) (r.property hf) hh)
  · exact fun h => h.trans Finset.subset_union_left

/-- A finite sum over an explicitly selected subtype, allowing the row array
cost to be expressed without introducing independent branch arrays. -/
lemma sum_subtype_ite {T : Type*} [Fintype T] (p : T → Prop) [DecidablePred p]
    (f : T → ℤ) : (∑ x : {x : T // p x}, f x.val) = ∑ x, if p x then f x else 0 := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by intro x; simp) f,
    Finset.sum_filter]

variable [Fintype F] [Fintype R] [Fintype B]

lemma saturated_cost (P : SparsePattern.Pattern F R) (U : Finset F)
    (W : Finset (Var (B := B) U)) :
    (∑ s : Pos (B := B) P.support U,
      if rowSupport P.support U s ⊆ W then P.cost (array P.support U s) else 0) =
      (∑ r, if P.support r ⊆ center U W then P.cost r else 0) +
      ∑ j, P.branchCost U (center U W) (wing U W j) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · simp_rw [center_support_subset]
    change (∑ r : {r : R // P.support r ⊆ U}, if P.support r.val ⊆ center U W then P.cost r.val else 0) = _
    rw [sum_subtype_ite (fun r => P.support r ⊆ U)
      (fun r => if P.support r ⊆ center U W then P.cost r else 0)]
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : P.support r ⊆ center U W
    · simp [h,h.trans (center_subset U W)]
    · simp [h]
  · apply Finset.sum_congr rfl
    intro j _
    simp_rw [support_subset]
    change (∑ r : {r : R // ¬P.support r ⊆ U},
      if P.support r.val ⊆ center U W ∪ wing U W j then P.cost r.val else 0) = _
    rw [sum_subtype_ite (fun r => ¬P.support r ⊆ U)
      (fun r => if P.support r ⊆ center U W ∪ wing U W j then P.cost r else 0)]
    unfold SparsePattern.Pattern.branchCost
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : P.support r ⊆ U <;>
      by_cases h' : P.support r ⊆ center U W ∪ wing U W j <;> simp [h,h']

lemma star_exponent_eq (P : SparsePattern.Pattern F R) (U : Finset F)
    (W : Finset (Var (B := B) U)) :
    P.starExponent U (center U W) (wing U W) = (W.card : ℤ) -
      ∑ s : Pos (B := B) P.support U,
        if rowSupport P.support U s ⊆ W then P.cost (array P.support U s) else 0 := by
  rw [saturated_cost,card_decomposition]
  simp only [Nat.cast_add,Nat.cast_sum,SparsePattern.Pattern.starExponent,
    SparsePattern.Pattern.exponent,Finset.sum_sub_distrib]
  ring

lemma selected_cost (P : SparsePattern.Pattern F R) (U : Finset F)
    (J : Finset (Pos (B := B) P.support U))
    (W : Finset (Var (B := B) U)) (hW : ∀ s ∈ J, rowSupport P.support U s ⊆ W) :
    (∑ s ∈ J, P.cost (array P.support U s)) ≤
      ∑ s : Pos (B := B) P.support U,
        if rowSupport P.support U s ⊆ W then P.cost (array P.support U s) else 0 := by
  calc
    _ = ∑ s ∈ J, if rowSupport P.support U s ⊆ W then P.cost (array P.support U s) else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      simp only [hW s hs,↓reduceIte]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun s _ _ => by split_ifs; exact P.nonneg _; rfl)

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.LeafMargin
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B : Type*} [Fintype F] [Fintype R] [Fintype B]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [Nonempty B]

omit [Fintype F] [Fintype B] [DecidableEq B] [Nonempty B] in
lemma coord_eq_inr (U : Finset F) {j k : B} {g : F} {f : {f : F // f ∉ U}}
    (h : coord U k g = Sum.inr (j,f)) : k = j ∧ g = f.val := by
  by_cases hg : g ∈ U
  · simp [coord,hg] at h
  · have hh : (k,(⟨g,hg⟩ : {f : F // f ∉ U})) = (j,f) := by
      exact Sum.inr.inj (by simpa only [coord,hg,↓reduceDIte] using h)
    exact ⟨congrArg Prod.fst hh,congrArg (fun q : B × {f : F // f ∉ U} => q.2.val) hh⟩

omit [Fintype F] [Fintype R] [Fintype B] [DecidableEq R] in
lemma rowSupport_nonempty (support : R → Finset F) (U : Finset F)
    (hn : ∀ r, (support r).Nonempty) (s : Pos (B := B) support U) :
    (rowSupport support U s).Nonempty := (hn _).image _

omit [Fintype F] [Fintype R] [Fintype B] [DecidableEq R] in
lemma selected_active (support : R → Finset F) (U : Finset F)
    (hsupp : ∀ r, 3 ≤ (support r).card)
    (J : Finset (Pos (B := B) support U)) (hJ : J.Nonempty) :
    let W := J.biUnion (rowSupport support U)
    center U W = ∅ →
      (∃ j, (wing U W j).Nonempty) ∧ ∀ j, (wing U W j).Nonempty → 3 ≤ (wing U W j).card := by
  dsimp only
  intro hctr
  have hW : ∀ s ∈ J, rowSupport support U s ⊆ J.biUnion (rowSupport support U) := by
    intro s hs
    exact Finset.subset_biUnion_of_mem (rowSupport support U) hs
  have hin (s : Pos (B := B) support U) (hs : s ∈ J) :
      support (array support U s) ⊆ wing U (J.biUnion (rowSupport support U)) (branch support U s) := by
    have hh := (support_subset support U _ s).mp (hW s hs)
    simpa only [hctr,Finset.empty_union] using hh
  constructor
  · obtain ⟨s,hs⟩ := hJ
    exact ⟨branch support U s,(Finset.card_pos.mp (by have := hsupp (array support U s); omega)).mono (hin s hs)⟩
  · intro j hj
    obtain ⟨f,hf⟩ := hj
    have hfu : f ∉ U := fun hfU => Finset.disjoint_left.mp (wing_disjoint U _ j) hfU hf
    have hm := (mem_wing U _ j ⟨f,hfu⟩).mp hf
    obtain ⟨s,hs,hv⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨g,hg,he⟩ := Finset.mem_image.mp hv
    have hbj := (coord_eq_inr U he).1
    exact (hsupp _).trans (Finset.card_le_card (by simpa only [hbj] using hin s hs))

/-- The entire e-field, in all branches, is pinned in the leaf count. -/
def leafPins (U : Finset F) (e : F) : Finset (Var (B := B) U) :=
  Finset.univ.filter (fun v => field U v = e)

omit [DecidableEq B] [Nonempty B] in
@[simp] lemma mem_leafPins (U : Finset F) (e : F) (v : Var (B := B) U) :
    v ∈ leafPins U e ↔ field U v = e := by
  simp only [leafPins,Finset.mem_filter,Finset.mem_univ,true_and]

lemma card_inter_leaf (U : Finset F) (e : F) (he : e ∉ U)
    (W : Finset (Var (B := B) U)) :
    (W ∩ leafPins U e).card = (Finset.univ.filter (fun j => e ∈ wing U W j)).card := by
  let f : B → Var (B := B) U := fun j => Sum.inr (j,⟨e,he⟩)
  have hi : Function.Injective f := by
    intro j k hjk
    exact congrArg Prod.fst (Sum.inr.inj hjk)
  have hm : W ∩ leafPins U e = (Finset.univ.filter (fun j => e ∈ wing U W j)).image f := by
    ext v
    cases v with
    | inl g =>
      have hge : g.val ≠ e := fun h => he (h ▸ g.property)
      simp only [Finset.mem_inter,mem_leafPins,field,hge,and_false,Finset.mem_image]
      simp [f]
    | inr jg =>
      obtain ⟨j,g⟩ := jg
      simp only [Finset.mem_inter,mem_leafPins,Finset.mem_filter,Finset.mem_univ,true_and,field,
        Finset.mem_image]
      constructor
      · rintro ⟨hv,hge⟩
        have hg : g = (⟨e,he⟩ : {f : F // f ∉ U}) := Subtype.ext hge
        subst g
        exact ⟨j,(mem_wing U W j ⟨e,he⟩).mpr hv,rfl⟩
      · rintro ⟨k,hk,hkv⟩
        have hjg : (k,(⟨e,he⟩ : {f : F // f ∉ U})) = (j,g) := Sum.inr.inj hkv
        have hj : k = j := congrArg Prod.fst hjg
        have hg : (⟨e,he⟩ : {f : F // f ∉ U}) = g := congrArg Prod.snd hjg
        subst k
        subst g
        exact ⟨(mem_wing U W j ⟨e,he⟩).mp hk,rfl⟩
  rw [hm,Finset.card_image_of_injective _ hi]

lemma free_card_leaf (U : Finset F) (e : F) (he : e ∉ U)
    (W : Finset (Var (B := B) U)) :
    ((W \ leafPins U e).card : ℤ) = (W.card : ℤ) - ∑ j : B, if e ∈ wing U W j then (1 : ℤ) else 0 := by
  have hh := Finset.card_sdiff_add_card_inter W (leafPins U e)
  rw [card_inter_leaf U e he] at hh
  have hi : ((Finset.univ.filter (fun j : B => e ∈ wing U W j)).card : ℤ) =
      ∑ j : B, if e ∈ wing U W j then (1 : ℤ) else 0 := by simp
  have hh' : ((W \ leafPins U e).card : ℤ) +
      ((Finset.univ.filter (fun j : B => e ∈ wing U W j)).card : ℤ) = W.card := by exact_mod_cast hh
  rw [hi] at hh'
  omega

omit [DecidableEq R] in
/-- Exact critical excess for the shared unconditioned entries in a leaf count.
Every nonempty selected set is a genuine union of row supports. -/
theorem leaf_critical_gap (P : SparsePattern.Pattern F R) (U : Finset F) (e : F) (he : e ∉ U)
    (budget : ∀ W : Finset F, (min 2 W.card : ℕ) ≤ P.exponent W)
    (supports : ∀ r, 3 ≤ (P.support r).card)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ P.exponent (U ∪ W) - P.exponent U)
    (J : Finset (Pos (B := B) P.support U)) (hJ : J.Nonempty) :
    1 ≤ (((J.biUnion (rowSupport P.support U)) \ leafPins U e).card : ℤ) -
      ∑ s ∈ J, P.cost (array P.support U s) := by
  let W := J.biUnion (rowSupport P.support U)
  have hl := P.leaf_margin (e := e) (center_subset U W) (wing_disjoint U W)
    budget supports gap (selected_active P.support U supports J hJ)
  rw [star_exponent_eq] at hl
  have hs := selected_cost P U J W (fun s hs => Finset.subset_biUnion_of_mem _ hs)
  have hc := free_card_leaf U e he W
  change 1 ≤ ((W \ leafPins U e).card : ℤ) - _
  omega

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ExtensionMargin
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B : Type*} [Fintype F] [Fintype R] [Fintype B]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [Nonempty B]

abbrev ExtPos (support : R → Finset F) (U : Finset F) (j₀ : B) :=
  {j : B // j ≠ j₀} × {r : R // ¬support r ⊆ U}

def extPos (support : R → Finset F) (U : Finset F) (j₀ : B)
    (s : ExtPos support U j₀) : Pos (B := B) support U := .inr (s.1.val,s.2)

omit [Fintype F] [Fintype R] [Fintype B] [DecidableEq F] [DecidableEq R]
  [DecidableEq B] [Nonempty B] in
lemma extPos_injective (support : R → Finset F) (U : Finset F) (j₀ : B) :
    Function.Injective (extPos support U j₀) := by
  intro s t h
  have hh := Sum.inr.inj h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (congrArg (fun q : B × {r : R // ¬support r ⊆ U} => q.2) hh)

/-- All fields belonging to the specified branch are fixed in an extension. -/
def branchPins (U : Finset F) (j₀ : B) : Finset (Var (B := B) U) :=
  Finset.univ.image (coord U j₀)

omit [Fintype B] [Nonempty B] in
@[simp] lemma mem_branchPins_inl (U : Finset F) (j₀ : B) (f : U) :
    Sum.inl f ∈ branchPins U j₀ := by
  exact Finset.mem_image.mpr ⟨f.val,Finset.mem_univ _,coord_in U j₀ f⟩

omit [Fintype B] [Nonempty B] in
@[simp] lemma mem_branchPins_inr (U : Finset F) (j₀ j : B) (f : {f : F // f ∉ U}) :
    Sum.inr (j,f) ∈ branchPins U j₀ ↔ j = j₀ := by
  constructor
  · intro h
    obtain ⟨g,_,hg⟩ := Finset.mem_image.mp h
    exact (coord_eq_inr U hg).1.symm
  · intro h
    subst j
    exact Finset.mem_image.mpr ⟨f.val,Finset.mem_univ _,coord_out U j₀ f⟩

omit [Nonempty B] in
lemma extension_free_card (U : Finset F) (j₀ : B) (W : Finset (Var (B := B) U)) :
    (W \ branchPins U j₀).card = ∑ j : {j : B // j ≠ j₀}, (wing U W j.val).card := by
  let e : {j : B // j ≠ j₀} × {f : F // f ∉ U} → Var (B := B) U :=
    fun jf => .inr (jf.1.val,jf.2)
  have hi : Function.Injective e := by
    intro a b h
    have hh := Sum.inr.inj h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (congrArg (fun q : B × {f : F // f ∉ U} => q.2) hh)
  let T : Finset ({j : B // j ≠ j₀} × {f : F // f ∉ U}) :=
    Finset.univ.filter (fun jf => e jf ∈ W)
  have he : W \ branchPins U j₀ = T.image e := by
    ext v
    cases v with
    | inl f => simp [T,e]
    | inr jf =>
      obtain ⟨j,f⟩ := jf
      simp only [Finset.mem_sdiff,mem_branchPins_inr,Finset.mem_image]
      constructor
      · rintro ⟨hm,hj⟩
        exact ⟨(⟨j,hj⟩,f),by simpa [T,e] using hm,rfl⟩
      · rintro ⟨⟨k,g⟩,hkg,hh⟩
        have hx : (k.val,g) = (j,f) := Sum.inr.inj hh
        obtain rfl : k.val = j := congrArg Prod.fst hx
        obtain rfl : g = f := congrArg Prod.snd hx
        exact ⟨by simpa [T,e] using hkg,k.property⟩
  rw [he,Finset.card_image_of_injective _ hi]
  have hcard := Finset.sum_card_fiberwise_eq_card_filter (s := T)
    (t := (Finset.univ : Finset {j : B // j ≠ j₀})) (g := Prod.fst)
  simp only [Finset.mem_univ,Finset.filter_true] at hcard
  rw [← hcard]
  apply Finset.sum_congr rfl
  intro j _
  let g : {f : F // f ∉ U} → {j : B // j ≠ j₀} × {f : F // f ∉ U} := fun f => (j,f)
  have hg : Function.Injective g := fun _ _ h => congrArg Prod.snd h
  have hf : T.filter (fun q => q.1 = j) = (Finset.univ.filter (fun f => f.val ∈ wing U W j.val)).image g := by
    ext q
    obtain ⟨k,f⟩ := q
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and,T,e]
    simp only [g,Prod.mk.injEq]
    constructor
    · rintro ⟨hm,hkj⟩
      subst k
      exact ⟨f,(mem_wing U W j.val f).mpr hm,rfl,rfl⟩
    · rintro ⟨f',hm,rfl,rfl⟩
      exact ⟨(mem_wing U W j.val f').mp hm,rfl⟩
  rw [hf,Finset.card_image_of_injective _ hg]
  have hj : wing U W j.val = (Finset.univ.filter (fun f : {f : F // f ∉ U} => f.val ∈ wing U W j.val)).image Subtype.val := by
    ext f
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro hf
      exact ⟨⟨f,fun h => Finset.disjoint_left.mp (wing_disjoint U W j.val) h hf⟩,hf,rfl⟩
    · rintro ⟨g,hg,rfl⟩
      exact hg
  exact (Finset.card_image_of_injective _ Subtype.val_injective).symm.trans (congrArg Finset.card hj.symm)

omit [Fintype F] [Fintype R] [Fintype B] [DecidableEq R] in
lemma extension_active (support : R → Finset F) (U : Finset F) (j₀ : B)
    (J : Finset (ExtPos support U j₀)) (hJ : J.Nonempty) :
    ∃ j : {j : B // j ≠ j₀}, (wing U (J.biUnion (fun s => rowSupport support U (extPos support U j₀ s))) j.val).Nonempty := by
  obtain ⟨⟨j,r⟩,hjr⟩ := hJ
  have hr : ∃ f ∈ support r.val, f ∉ U := by simpa [Finset.subset_iff] using r.property
  obtain ⟨f,hf,hfu⟩ := hr
  refine ⟨j,f,(mem_wing U _ j.val ⟨f,hfu⟩).mpr ?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨(j,r),hjr,?_⟩
  exact Finset.mem_image.mpr ⟨f,hf,coord_out U j.val ⟨f,hfu⟩⟩

omit [DecidableEq R] in
lemma extension_selected_cost (P : SparsePattern.Pattern F R) (U : Finset F) (j₀ : B)
    (J : Finset (ExtPos P.support U j₀)) :
    let W := J.biUnion (fun s => rowSupport P.support U (extPos P.support U j₀ s))
    (∑ s ∈ J, P.cost s.2.val) ≤ ∑ j : {j : B // j ≠ j₀}, P.branchCost U U (wing U W j.val) := by
  dsimp only
  let W := J.biUnion (fun s => rowSupport P.support U (extPos P.support U j₀ s))
  have hh : ∀ s ∈ J, P.support s.2.val ⊆ U ∪ wing U W s.1.val := by
    intro s hs
    have he := (support_subset P.support U W (extPos P.support U j₀ s)).mp
      (show rowSupport P.support U (extPos P.support U j₀ s) ⊆ W from Finset.subset_biUnion_of_mem (fun t : ExtPos P.support U j₀ => rowSupport P.support U (extPos P.support U j₀ t)) hs)
    exact he.trans (Finset.union_subset_union_left (center_subset U W))
  calc
    _ = ∑ s ∈ J, if P.support s.2.val ⊆ U ∪ wing U W s.1.val then P.cost s.2.val else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [ite_eq_left (hh s hs)]
    _ ≤ ∑ s : ExtPos P.support U j₀, if P.support s.2.val ⊆ U ∪ wing U W s.1.val then P.cost s.2.val else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intro s _ _; split_ifs; exact P.nonneg _; rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [sum_subtype_ite (fun r => ¬P.support r ⊆ U)
        (fun r => if P.support r ⊆ U ∪ wing U W j.val then P.cost r else 0)]
      change _ = P.branchCost U U (wing U W j.val)
      unfold SparsePattern.Pattern.branchCost
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : P.support r ⊆ U <;> by_cases h' : P.support r ⊆ U ∪ wing U W j.val <;> simp [h,h']

omit [DecidableEq R] in
lemma extension_critical_gap (P : SparsePattern.Pattern F R) (U : Finset F) (j₀ : B)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ P.exponent (U ∪ W) - P.exponent U)
    (J : Finset (ExtPos P.support U j₀)) (hJ : J.Nonempty) :
    1 ≤ (((J.biUnion (fun s => rowSupport P.support U (extPos P.support U j₀ s))) \ branchPins U j₀).card : ℤ) -
      ∑ s ∈ J, P.cost s.2.val := by
  let W := J.biUnion (fun s => rowSupport P.support U (extPos P.support U j₀ s))
  have hm := P.extension_margin (fun j : {j : B // j ≠ j₀} => wing_disjoint U W j.val)
    (extension_active P.support U j₀ J hJ) gap
  have hs := extension_selected_cost P U j₀ J
  rw [extension_free_card]
  push_cast
  simp only [Finset.sum_sub_distrib] at hm
  change 1 ≤ (∑ x : {j : B // j ≠ j₀}, ((wing U W x.val).card : ℤ)) - ∑ s ∈ J, P.cost s.2.val
  change (∑ s ∈ J, P.cost s.2.val) ≤ ∑ j : {j : B // j ≠ j₀}, P.branchCost U U (wing U W j.val) at hs
  omega

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FiberLaw
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

lemma uniform_map_mass [Nonempty α] (f : α → β) (b : β) :
    ((uniform : FiniteLaw α).map f).mass b = (Fintype.card {a // f a = b} : ℝ) / Fintype.card α := by
  classical
  unfold map uniform
  simp only
  have hi (a : α) : (if f a = b then 1 / (Fintype.card α : ℝ) else 0) =
      (if f a = b then (1 : ℝ) else 0) / Fintype.card α := by split_ifs <;> simp
  simp_rw [hi]
  rw [← Finset.sum_div]
  congr 1
  simp [Fintype.card_subtype]

lemma card_fibers (f : α → β) : ∑ b, Fintype.card {a // f a = b} = Fintype.card α := by
  classical
  simpa only [Fintype.card_sigma] using
    (Fintype.card_congr (Equiv.sigmaFiberEquiv f))

lemma uniform_map_eq_normalize [Nonempty α] (f : α → β) :
    (uniform : FiniteLaw α).map f =
      normalize (fun b => (Fintype.card {a // f a = b} : ℝ)) (fun _ => Nat.cast_nonneg _)
        (by rw [← Nat.cast_sum,card_fibers]; exact_mod_cast Fintype.card_pos (α := α)) := by
  apply ext
  funext b
  simp only [uniform_map_mass,normalize,← Nat.cast_sum,card_fibers]

lemma uniform_map_bound [Nonempty α] [Nonempty β] (f : α → β) (c : ℝ) :
    ((uniform : FiniteLaw α).map f).totalVariation uniform ≤
      (∑ b, |(Fintype.card {a // f a = b} : ℝ) - c|) / Fintype.card α := by
  rw [uniform_map_eq_normalize]
  simpa only [← Nat.cast_sum,card_fibers] using
    normalize_uniform_bound (fun b => (Fintype.card {a // f a = b} : ℝ)) (fun _ => Nat.cast_nonneg _)
      (by rw [← Nat.cast_sum,card_fibers]; exact_mod_cast Fintype.card_pos (α := α)) c

/-- The uniform law on a subset, included in the ambient finite set, differs
from the ambient uniform law by exactly the proportion excluded. -/
lemma uniform_subtype_tv [Nonempty α] (P : α → Prop) [DecidablePred P] [Nonempty {a // P a}] :
    ((uniform : FiniteLaw {a // P a}).map Subtype.val).totalVariation (uniform : FiniteLaw α) =
      1 - (Fintype.card {a // P a} : ℝ) / Fintype.card α := by
  classical
  let m : ℝ := Fintype.card {a // P a}
  let n : ℝ := Fintype.card α
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hmn : m ≤ n := by dsimp [m,n]; exact_mod_cast Fintype.card_subtype_le P
  have hrec : 1 / n ≤ 1 / m := one_div_le_one_div_of_le hm hmn
  have hmass (a : α) : ((uniform : FiniteLaw {a // P a}).map Subtype.val).mass a =
      if P a then 1 / m else 0 := by
    unfold map uniform
    dsimp only
    by_cases ha : P a
    · rw [Finset.sum_eq_single ⟨a,ha⟩]
      · simp [ha,m]
      · intro b _ hb; simp [show b.val ≠ a by intro hh; exact hb (Subtype.ext hh)]
      · simp
    · simp [ha,show ∀ b : {a // P a}, b.val ≠ a by intro b h; exact ha (h ▸ b.property)]
  unfold totalVariation
  simp_rw [hmass]
  change (∑ a, |(if P a then 1 / m else 0) - 1 / n|) / 2 = _
  have hi (a : α) : |(if P a then 1 / m else 0) - 1 / n| =
      (if P a then 1 / m - 2 / n else 0) + 1 / n := by
    split_ifs
    · rw [abs_of_nonneg (sub_nonneg.mpr hrec)]; ring
    · rw [zero_sub,abs_neg,abs_of_pos (one_div_pos.mpr hn)]; ring
  simp_rw [hi]
  rw [Finset.sum_add_distrib]
  have hs : (∑ a : α, if P a then 1 / m - 2 / n else 0) = m * (1 / m - 2 / n) := by
    simp [← Finset.sum_filter,Fintype.card_subtype,m]
    ring
  rw [hs]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change (m * (1 / m - 2 / n) + n * (1 / n)) / 2 = 1 - m / n
  field_simp
  ring

end FiniteLaw
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Distinct
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]

omit [DecidableEq α] in
lemma map_uniform_equiv [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (uniform : FiniteLaw α).map e = (uniform : FiniteLaw β) := by
  classical
  apply ext
  funext b
  unfold map uniform
  dsimp only
  rw [Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    simp [show e a ≠ b by intro h; exact ha (e.injective (h.trans (e.apply_symm_apply b).symm))]
  · simp

def embeddingSubtypeEquiv : (α ↪ β) ≃ {f : α → β // Function.Injective f} where
  toFun f := ⟨f,f.injective⟩
  invFun f := ⟨f.val,f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma distinct_tv [Nonempty β] [Nonempty (α ↪ β)] :
    ((uniform : FiniteLaw (α ↪ β)).map (fun f : α ↪ β => (f : α → β))).totalVariation
      (uniform : FiniteLaw (α → β)) =
      1 - ((Fintype.card β).descFactorial (Fintype.card α) : ℝ) /
        (Fintype.card β : ℝ) ^ Fintype.card α := by
  classical
  let e : (α ↪ β) ≃ {f : α → β // Function.Injective f} := embeddingSubtypeEquiv
  let : Nonempty {f : α → β // Function.Injective f} :=
    ⟨e (Classical.choice inferInstance)⟩
  have hh : (uniform : FiniteLaw (α ↪ β)).map (fun f : α ↪ β => (f : α → β)) =
      (uniform : FiniteLaw {f : α → β // Function.Injective f}).map Subtype.val := by
    rw [← map_uniform_equiv e,map_map]
    rfl
  rw [hh,uniform_subtype_tv]
  have hc : Fintype.card {f : α → β // Function.Injective f} =
      (Fintype.card β).descFactorial (Fintype.card α) :=
    (Fintype.card_congr e).symm.trans Fintype.card_embedding_eq
  simp only [hc,Fintype.card_fun,Nat.cast_pow]

/-- Distinct sampling and iid sampling have vanishing TV distance at each fixed
number of leaves. This uses the exact falling-factorial ratio. -/
theorem distinct_error_tendsto (t : ℕ) :
    Tendsto (fun N : ℕ => 1 - ((N.descFactorial t : ℕ) : ℝ) / (N : ℝ) ^ t) atTop (𝓝 0) := by
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hi (i : ℕ) : Tendsto (fun N : ℕ => 1 - (i : ℝ) / N) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub (hinv.const_mul (i : ℝ))
    simpa [div_eq_mul_inv] using h
  have hp : Tendsto (fun N : ℕ => ∏ i ∈ Finset.range t, (1 - (i : ℝ) / N)) atTop (𝓝 1) := by
    simpa using tendsto_finsetProd (Finset.range t) (fun i _ => hi i)
  have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hp
  apply (show Tendsto (fun N : ℕ => 1 - ∏ i ∈ Finset.range t, (1 - (i : ℝ) / N)) atTop (𝓝 0) by simpa using hh).congr'
  filter_upwards [eventually_ge_atTop (max t 1)] with N hN
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  congr 1
  rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  symm
  have he (i : ℕ) (hi : i ∈ Finset.range t) : ((N - i : ℕ) : ℝ) / N = 1 - (i : ℝ) / N := by
    have hni : i ≤ N := by have := Finset.mem_range.mp hi; omega
    rw [Nat.cast_sub hni,sub_div,div_self (ne_of_gt hn)]
  calc
    _ = ∏ i ∈ Finset.range t, ((N - i : ℕ) : ℝ) / N := by
      rw [Finset.prod_div_distrib]
      simp
    _ = _ := Finset.prod_congr rfl he

end FiniteLaw
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Conditioning
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {I : Type*} [DecidableEq I]

def joinTables (S : Finset I) (a : S → Bool) (b : {i : I // i ∉ S} → Bool) : I → Bool :=
  (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Bool)).symm (a,b)

@[simp] lemma joinTables_in (S : Finset I) (a : S → Bool) (b : {i : I // i ∉ S} → Bool)
    (i : S) : joinTables S a b i.val = a i := by
  simp [joinTables,Equiv.piEquivPiSubtypeProd_symm_apply,i.property]

@[simp] lemma joinTables_out (S : Finset I) (a : S → Bool) (b : {i : I // i ∉ S} → Bool)
    (i : {i : I // i ∉ S}) : joinTables S a b i.val = b i := by
  simp [joinTables,Equiv.piEquivPiSubtypeProd_symm_apply,i.property]

variable [Fintype I]

lemma bernoulliProduct_mass_join (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset I) (a : S → Bool) (b : {i : I // i ∉ S} → Bool) :
    (bernoulliProduct p hp).mass (joinTables S a b) =
      (bernoulliProduct (fun i : S => p i.val) (fun i => hp i.val)).mass a *
      (bernoulliProduct (fun i : {i : I // i ∉ S} => p i.val) (fun i => hp i.val)).mass b := by
  change (∏ i, if joinTables S a b i then p i else 1 - p i) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  simp only [joinTables_in,joinTables_out,bernoulliProduct]
  congr 1
  apply Finset.prod_congr (by ext; simp)
  intros
  rfl

lemma bernoulliProduct_expect_split (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset I) (f : (I → Bool) → ℝ) :
    (bernoulliProduct p hp).expect f =
      (bernoulliProduct (fun i : S => p i.val) (fun i => hp i.val)).expect (fun a =>
        (bernoulliProduct (fun i : {i : I // i ∉ S} => p i.val) (fun i => hp i.val)).expect
          (fun b => f (joinTables S a b))) := by
  unfold expect
  rw [← (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Bool)).symm.sum_comp
    (fun w => (bernoulliProduct p hp).mass w * f w),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change (bernoulliProduct p hp).mass (joinTables S a b) * f (joinTables S a b) = _
  rw [bernoulliProduct_mass_join]
  ring

/-- Exact independence of an arbitrary outside-trial statistic from the event
that every trial in S is present. -/
theorem bernoulliProduct_event_mul (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset I) (f : (I → Bool) → ℝ)
    (depends : ∀ w z, (∀ i, i ∉ S → w i = z i) → f w = f z) :
    (bernoulliProduct p hp).expect (fun w => if ∀ i ∈ S, w i = true then f w else 0) =
      (∏ i ∈ S, p i) * (bernoulliProduct p hp).expect f := by
  let μ₁ := bernoulliProduct (fun i : S => p i.val) (fun i => hp i.val)
  let μ₂ := bernoulliProduct (fun i : {i : I // i ∉ S} => p i.val) (fun i => hp i.val)
  let g (b : {i : I // i ∉ S} → Bool) := f (joinTables S (fun _ => true) b)
  have hf (a : S → Bool) (b : {i : I // i ∉ S} → Bool) : f (joinTables S a b) = g b := by
    apply depends
    intro i hi
    exact (joinTables_out S a b ⟨i,hi⟩).trans (joinTables_out S (fun _ => true) b ⟨i,hi⟩).symm
  have he (a : S → Bool) (b : {i : I // i ∉ S} → Bool) :
      (∀ i ∈ S, joinTables S a b i = true) ↔ ∀ i, a i = true := by
    constructor
    · intro h i
      simpa only [joinTables_in] using h i.val i.property
    · intro h i hi
      exact (joinTables_in S a b ⟨i,hi⟩).trans (h ⟨i,hi⟩)
  have hmean : (bernoulliProduct p hp).expect f = μ₂.expect g := by
    rw [bernoulliProduct_expect_split p hp S]
    simp only [hf]
    exact μ₁.expect_const _
  have hprob : μ₁.expect (fun a => if ∀ i, a i = true then (1 : ℝ) else 0) = ∏ i ∈ S, p i := by
    have h := bernoulliProduct_all p hp S
    rw [bernoulliProduct_expect_split p hp S] at h
    simp only [he] at h
    simp only [expect_const] at h
    exact h
  rw [bernoulliProduct_expect_split p hp S,hmean]
  simp only [hf,he]
  have hs : ∀ a : S → Bool,
      μ₂.expect (fun b => if ∀ i, a i = true then g b else 0) =
      (if ∀ i, a i = true then (1 : ℝ) else 0) * μ₂.expect g := by
    intro a
    split_ifs <;> simp [expect_const]
  change μ₁.expect (fun a => μ₂.expect (fun b => if ∀ i, a i = true then g b else 0)) = _
  simp_rw [hs]
  calc
    _ = μ₁.expect (fun a => μ₂.expect g * (if ∀ i, a i = true then (1 : ℝ) else 0)) := by
      congr 1; funext a; ring
    _ = μ₂.expect g * μ₁.expect (fun a => if ∀ i, a i = true then (1 : ℝ) else 0) := μ₁.expect_mul _ _
    _ = _ := by rw [hprob]; ring

end FiniteLaw
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.BoundaryList
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]

lemma bypass_formPerm_head (a : D) (xs : List D) (hn : (a::xs).Nodup) :
    bypass (a::xs).formPerm a = xs.formPerm := by
  cases xs with
  | nil => simp [bypass]; rfl
  | cons b xs =>
    rw [bypass,List.formPerm_apply_head _ _ _ hn,List.formPerm_cons_cons]
    rw [← mul_assoc,swap_mul_self,one_mul]

lemma bypassPair_formPerm_head (a b : D) (xs : List D) (hn : (a::b::xs).Nodup) :
    bypassPair (a::b::xs).formPerm a b = xs.formPerm := by
  rw [bypassPair,bypass_formPerm_head _ _ hn,bypass_formPerm_head _ _ hn.of_cons]

lemma bypassPair_formPerm (l r : List D) (a b : D) (hn : (l++a::b::r).Nodup) :
    bypassPair (l++a::b::r).formPerm a b = (l++r).formPerm := by
  have hr : (l++a::b::r) ~r (a::b::(r++l)) := by
    simpa using (List.isRotated_append : (l++a::b::r) ~r ((a::b::r)++l))
  have hn' : (a::b::(r++l)).Nodup := hr.nodup_iff.mp hn
  rw [List.formPerm_eq_of_isRotated hn hr,bypassPair_formPerm_head _ _ _ hn']
  exact List.formPerm_eq_of_isRotated hn'.of_cons.of_cons List.isRotated_append

/-- An enumerated literal face boundary; the empty outside is allowed. -/
structure IsBoundary (f : Perm D) (xs : List D) : Prop where
  nodup : xs.Nodup
  turn : ∀ x ∈ xs, f x = xs.formPerm x

lemma formPerm_map_apply {E : Type*} [DecidableEq E] (j : D → E)
    (hj : Function.Injective j) (xs : List D) (x : D) :
    (xs.map j).formPerm (j x) = j (xs.formPerm x) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      simp only [List.map_cons,List.formPerm_cons_cons,mul_apply] at ih ⊢
      rw [ih,← hj.map_swap]

namespace IsBoundary
variable {f : Perm D} {xs : List D} (h : IsBoundary f xs)
include h

lemma invariant {x : D} (hx : x ∈ xs) : f x ∈ xs := by
  rw [h.turn x hx]
  exact List.formPerm_apply_mem_of_mem hx

lemma iterate {x : D} (hx : x ∈ xs) (k : ℕ) :
    (f^k) x = (xs.formPerm^k) x := by
  have hk : ∀ i : ℕ, (xs.formPerm^i) x ∈ xs := by
    intro i
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [pow_succ',mul_apply]
      exact List.formPerm_apply_mem_of_mem ih
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',mul_apply,ih,h.turn _ (hk k),pow_succ',mul_apply]

lemma sameCycle {x y : D} (hx : x ∈ xs) (hy : y ∈ xs) : f.SameCycle x y := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hy
  have h0 : 0 < xs.length := by omega
  have hs : ∀ j (hj : j < xs.length), f.SameCycle xs[0] xs[j] := by
    intro j hj
    have he : (f^j) xs[0] = xs[j] := by
      rw [h.iterate (List.getElem_mem h0),List.formPerm_pow_apply_getElem _ h.nodup]
      simp only [Nat.zero_add,Nat.mod_eq_of_lt hj]
    exact he ▸ (SameCycle.rfl (f := f) (x := xs[0])).pow_right
  exact (hs i hi).symm.trans (hs j hj)

lemma mem_of_sameCycle {x y : D} (hx : x ∈ xs) (hxy : f.SameCycle x y) : y ∈ xs := by
  have hinv : ∀ z, f z ∈ xs ↔ z ∈ xs := by
    intro z
    constructor
    · intro hz
      have hh : xs.formPerm⁻¹ (f z) ∈ xs := by
        apply List.mem_of_formPerm_apply_mem
        simpa only [Perm.inv_def,Equiv.apply_symm_apply] using hz
      have he := h.turn _ hh
      simp only [Perm.inv_def,Equiv.apply_symm_apply] at he
      have he' : xs.formPerm⁻¹ (f z) = z := f.injective he
      rwa [he'] at hh
    · exact h.invariant
  obtain ⟨k,rfl⟩ := hxy
  have hmap : ∀ z, decide (f z ∈ xs) = decide (z ∈ xs) := fun z => by simp only [hinv z]
  have he := semiconj_perm_zpow (t := (1 : Perm Bool)) (j := fun z => decide (z ∈ xs)) hmap k x
  simpa only [one_zpow,one_apply,show decide (x ∈ xs) = true from decide_eq_true hx,decide_eq_true_eq] using he

lemma disjoint {ys : List D} (hg : IsBoundary f ys) {x y : D}
    (hx : x ∈ xs) (hy : y ∈ ys) (hne : ¬ f.SameCycle x y) :
    ∀ z ∈ xs, z ∉ ys := by
  intro z hz hzy
  exact hne ((h.sameCycle hx hz).trans (hg.sameCycle hzy hy))

lemma map {E : Type*} [DecidableEq E] {g : Perm E} (j : D → E)
    (hj : Function.Injective j) (hc : ∀ x, j (f x) = g (j x)) :
    IsBoundary g (xs.map j) := by
  refine ⟨h.nodup.map hj,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  rw [← hc,h.turn x hx,formPerm_map_apply j hj]

end IsBoundary
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end
end

-- MODULE OAI.Fused.B0141
section
-- SOURCE OAI.Geometry.HyperbolicGroups.EdgeMerge
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*}
namespace PictureMap
variable (M : PictureMap D) {a b : D}

/-- The common side of two distinct, non-monogon faces. These are local
incidence hypotheses, not any normalization or genus conclusion. -/
structure MergeSide (a b : D) : Prop where
  paired : M.edge a = b
  distinct_faces : ¬ M.face.SameCycle a b
  left_nonmonogon : M.face a ≠ a
  right_nonmonogon : M.face b ≠ b

namespace MergeSide
variable {M} (h : M.MergeSide a b)
include h
lemma ne : a ≠ b := fun he => M.edge_ne a (h.paired.trans he.symm)
lemma paired_back : M.edge b = a := by rw [← h.paired,M.edge_edge]
lemma face_left_ne_right : M.face a ≠ b := by
  intro he
  exact h.distinct_faces (he ▸ (SameCycle.rfl (x := a)).apply_right)
lemma face_right_ne_left : M.face b ≠ a := by
  intro he
  exact h.distinct_faces ((he ▸ (SameCycle.rfl (x := b)).apply_right).symm)
lemma edge_invariant (x : D) : OffPair a b (M.edge x) ↔ OffPair a b x := by
  change (M.edge x ≠ a ∧ M.edge x ≠ b) ↔ (x ≠ a ∧ x ≠ b)
  have h₁ : M.edge x = a ↔ x = b := by rw [← h.paired_back]; exact M.edge.apply_eq_iff_eq
  have h₂ : M.edge x = b ↔ x = a := by rw [← h.paired]; exact M.edge.apply_eq_iff_eq
  simp only [ne_eq,h₁,h₂,and_comm]

variable [DecidableEq D]

omit h in
lemma crossed_a : (M.face * swap a b) a = M.face b := by simp
lemma crossed_b : bypass (M.face * swap a b) a b = M.face a := by
  rw [bypass_away _ _ _ h.ne.symm]
  simp only [mul_apply,swap_apply_right,ite_eq_right h.left_nonmonogon]
omit [DecidableEq D] in
lemma vertex_a : M.vertex a = M.face b := by rw [vertex,mul_apply,h.paired]
lemma vertex_b : bypass M.vertex a b = M.face a := by
  rw [bypass_away _ _ _ h.ne.symm]
  have hb : M.vertex b = M.face a := by rw [vertex,mul_apply,h.paired_back]
  rw [hb,ite_eq_right h.left_nonmonogon]

/-- The exact permutation identity underlying deletion of a shared edge:
face cycles merge; the two endpoint vertex cycles only bypass the deleted
corners. Other contacts between the faces are immaterial. -/
lemma erase_identity :
    bypassPair (M.face * swap a b) a b * (swap a b * M.edge) =
      bypassPair M.vertex a b := by
  change swap b (bypass (M.face * swap a b) a b) *
    (swap a ((M.face * swap a b) a) * (M.face * swap a b)) * (swap a b * M.edge) =
    swap b (bypass M.vertex a b) * (swap a (M.vertex a) * M.vertex)
  rw [h.crossed_b,crossed_a,h.vertex_b,h.vertex_a]
  simp only [vertex,mul_assoc]
  rw [← mul_assoc (swap a b),swap_mul_self,one_mul]
end MergeSide

variable [DecidableEq D]

/-- Delete the paired sides and join the remaining oriented boundaries.
Unlike cancellation of an entire equal pair of cells, this works when the
remaining boundaries differ. -/
def mergeEdge (h : M.MergeSide a b) : PictureMap {x // OffPair a b x} where
  face := erasePair (M.face * swap a b) h.ne
  edge := M.edge.subtypePerm h.edge_invariant
  edge_sq := by ext x; exact M.edge_edge x.val
  edge_ne := by intro x he; exact M.edge_ne x.val (congrArg Subtype.val he)

lemma mergeEdge_vertex (h : M.MergeSide a b) :
    (M.mergeEdge h).vertex = erasePair M.vertex h.ne := by
  ext x
  change bypassPair (M.face * swap a b) a b (M.edge x.val) = bypassPair M.vertex a b x.val
  have hx := (h.edge_invariant x.val).mpr x.property
  have he := congrArg (fun p : Perm D => p x.val) h.erase_identity
  simpa only [mul_apply,swap_apply_of_ne_of_ne hx.1 hx.2] using he

variable [Fintype D]

lemma mergeEdge_faces (h : M.MergeSide a b) :
    cycles (M.mergeEdge h).face + 1 = cycles M.face := by
  have ha : (M.face * swap a b) a ≠ a := by rw [MergeSide.crossed_a]; exact h.face_right_ne_left
  have hb : bypass (M.face * swap a b) a b ≠ b := by rw [h.crossed_b]; exact h.face_left_ne_right
  change cycles (erasePair (M.face * swap a b) h.ne) + 1 = _
  rw [erasePair_cycles _ h.ne ha hb]
  exact cycles_merge_right M.face h.distinct_faces

lemma mergeEdge_vertices (h : M.MergeSide a b) :
    cycles (M.mergeEdge h).vertex = cycles M.vertex := by
  rw [mergeEdge_vertex]
  apply erasePair_cycles _ h.ne
  · rw [h.vertex_a]; exact h.face_right_ne_left
  · rw [h.vertex_b]; exact h.face_left_ne_right

lemma mergeEdge_euler (h : M.MergeSide a b) : (M.mergeEdge h).euler = M.euler := by
  have hf := M.mergeEdge_faces h
  have hv := M.mergeEdge_vertices h
  have hd := card_offPair h.ne
  have hde := M.card_darts_even
  have hde' := (M.mergeEdge h).card_darts_even
  rw [euler,euler,hv]
  obtain ⟨k,hk⟩ := hde
  obtain ⟨l,hl⟩ := hde'
  have hn : (Fintype.card {x // OffPair a b x} : ℤ) + 2 = Fintype.card D := by exact_mod_cast hd
  omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.EdgeMergeComponents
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
variable {M : PictureMap D} {a b : D} (h : M.MergeSide a b)
namespace MergeSide
include h

lemma old_face_le_crossed : SameCycle.setoid M.face ≤ SameCycle.setoid (M.face * swap a b) := by
  have hab : (M.face * swap a b).SameCycle a b := sameCycle_after_swap_right M.face h.distinct_faces
  apply sameCycle_le_of_apply
  intro x
  have ht := sameCycle_swap_le (s := SameCycle.setoid (M.face * swap a b)) hab (SameCycle.rfl (x := x)).apply_right
  have hf := (SameCycle.rfl (f := M.face * swap a b) (x := swap a b x)).apply_right
  have he : (M.face * swap a b) (swap a b x) = M.face x := by simp
  rw [he] at hf
  exact ht.trans hf

lemma crossed_le_components : SameCycle.setoid (M.face * swap a b) ≤ M.components := by
  apply sameCycle_mul_le M.face_le_components
  apply sameCycle_swap_le
  rw [← h.paired]
  exact M.edge_le_components SameCycle.rfl.apply_right

def representative (x : D) : {x // OffPair a b x} :=
  if hx : OffPair a b x then ⟨x,hx⟩ else
    ⟨M.face a,h.left_nonmonogon,h.face_left_ne_right⟩

omit [DecidableEq D] [Fintype D] in
lemma representative_kept (x : {x // OffPair a b x}) : h.representative x.val = x := by
  simp only [representative,dite_eq_left x.property]
omit [DecidableEq D] [Fintype D] in
lemma representative_a : h.representative a = ⟨M.face a,h.left_nonmonogon,h.face_left_ne_right⟩ := by
  simp [representative,OffPair]
omit [DecidableEq D] [Fintype D] in
lemma representative_b : h.representative b = ⟨M.face a,h.left_nonmonogon,h.face_left_ne_right⟩ := by
  simp [representative,OffPair]

lemma representative_crossed (x : D) :
    (M.face * swap a b).SameCycle x (h.representative x).val := by
  by_cases hx : OffPair a b x
  · simp only [representative,dite_eq_left hx]; exact SameCycle.rfl
  · have hh : x = a ∨ x = b := by unfold OffPair at hx; tauto
    rcases hh with rfl|rfl
    · rw [h.representative_a]
      exact h.old_face_le_crossed SameCycle.rfl.apply_right
    · rw [h.representative_b]
      exact (sameCycle_after_swap_right M.face h.distinct_faces).symm.trans
        (h.old_face_le_crossed SameCycle.rfl.apply_right)

lemma representative_face (x : D) :
    (M.mergeEdge h).face.SameCycle (h.representative x) (h.representative (M.face x)) := by
  change (erasePair (M.face * swap a b) h.ne).SameCycle _ _
  rw [erasePair_orbits]
  exact (h.representative_crossed x).symm.trans
    ((h.old_face_le_crossed SameCycle.rfl.apply_right).trans (h.representative_crossed (M.face x)))

omit [Fintype D] in
lemma representative_edge (x : D) :
    (M.mergeEdge h).components (h.representative x) (h.representative (M.edge x)) := by
  by_cases hx : OffPair a b x
  · have he := (h.edge_invariant x).mpr hx
    have hr : h.representative (M.edge x) = (M.mergeEdge h).edge (h.representative x) := by
      apply Subtype.ext
      simp only [representative,dite_eq_left hx,dite_eq_left he,mergeEdge,subtypePerm_apply]
    rw [hr]
    exact (M.mergeEdge h).edge_le_components SameCycle.rfl.apply_right
  · have hh : x = a ∨ x = b := by unfold OffPair at hx; tauto
    rcases hh with rfl|rfl
    · rw [h.paired,h.representative_a,h.representative_b]
    · rw [h.paired_back,h.representative_a,h.representative_b]

lemma retained_components :
    (M.mergeEdge h).components ≤ M.components.comap (Subtype.val : {x // OffPair a b x} → D) := by
  apply (M.mergeEdge h).components_le
  · intro x
    apply h.crossed_le_components
    apply (erasePair_orbits (M.face * swap a b) h.ne x ((M.mergeEdge h).face x)).mp
    exact SameCycle.rfl.apply_right
  · intro x
    exact M.edge_le_components (SameCycle.rfl (x := x.val)).apply_right

/-- No component is created or lost by deleting a common side of distinct
faces, even when their boundaries also touch elsewhere. -/
theorem component_card : Nat.card (Quotient (M.mergeEdge h).components) = Nat.card (Quotient M.components) := by
  let N := M.mergeEdge h
  let j : D → Quotient N.components := fun x => Quotient.mk _ (h.representative x)
  have hforward : M.components ≤ Setoid.ker j := by
    apply M.components_le
    · intro x
      exact Quotient.sound (N.face_le_components (h.representative_face x))
    · intro x
      exact Quotient.sound (h.representative_edge x)
  have hrel (x y : D) : M.components x y ↔ j x = j y := by
    constructor
    · intro hh; exact hforward hh
    · intro he
      have hn : N.components (h.representative x) (h.representative y) := Quotient.exact he
      have hh := h.retained_components hn
      exact M.components.trans' (h.crossed_le_components (h.representative_crossed x))
        (M.components.trans' hh (M.components.symm' (h.crossed_le_components (h.representative_crossed y))))
  have hj : Function.Surjective j := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      refine ⟨x.val,?_⟩
      change Quotient.mk N.components (h.representative x.val) = Quotient.mk N.components x
      rw [h.representative_kept]
  exact (card_quotient_of_classifier M.components j hrel hj).symm
end MergeSide

/-- The connected edge-cancellation surgery preserves literal genus zero
and removes exactly one face and two darts. -/
theorem mergeEdge_genusZero (hG : M.GenusZero) : (M.mergeEdge h).GenusZero := by
  change (M.mergeEdge h).euler = _
  rw [M.mergeEdge_euler h,h.component_card]
  exact hG

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.EdgeErase
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
namespace PictureMap
variable (M : PictureMap D) (a : D)

omit [DecidableEq D] [Fintype D] in
lemma eraseEdge_invariant (x : D) :
    OffPair a (M.edge a) (M.edge x) ↔ OffPair a (M.edge a) x := by
  have h₁ : M.edge x = a ↔ x = M.edge a := by
    constructor
    · intro h; simpa only [M.edge_edge] using congrArg M.edge h
    · intro h; rw [h,M.edge_edge]
  have h₂ : M.edge x = M.edge a ↔ x = a := M.edge.apply_eq_iff_eq
  simp only [OffPair,ne_eq,h₁,h₂,and_comm]

/-- Deletion of an actual paired edge: its incident face boundaries are
spliced and the two indexed sides erased. No label or surface premise is
hidden in this finite permutation construction. -/
def eraseEdge : PictureMap {x // OffPair a (M.edge a) x} where
  face := erasePair (M.face * swap a (M.edge a)) (M.edge_ne a).symm
  edge := M.edge.subtypePerm (M.eraseEdge_invariant a)
  edge_sq := by ext x; change M.edge (M.edge x.val) = x.val; exact M.edge_edge _
  edge_ne := fun x he => M.edge_ne x.val (congrArg Subtype.val he)

omit [Fintype D] in
lemma eraseEdge_vertex (x : {x // OffPair a (M.edge a) x}) :
    ((M.eraseEdge a).vertex x).val = (erasePair M.vertex (M.edge_ne a).symm x).val := by
  change bypassPair (M.face * swap a (M.edge a)) a (M.edge a) (M.edge x.val) =
    bypassPair M.vertex a (M.edge a) x.val
  have hx := (M.eraseEdge_invariant a x.val).mpr x.property
  rw [bypassPair,bypassPair,bypass_away _ _ _ hx.2,bypass_away _ _ _ x.property.2,
    bypass_away _ _ _ hx.1,bypass_away _ _ _ x.property.1]
  simp only [vertex,mul_apply,swap_apply_of_ne_of_ne hx.1 hx.2,swap_apply_left]
  have hh : bypass (M.face * swap a (M.edge a)) a (M.edge a) =
      bypass (M.face * M.edge) a (M.edge a) := by
    simp only [bypass_away _ _ _ (M.edge_ne a),mul_apply,swap_apply_right,
      swap_apply_left,M.edge_edge]
  rw [hh]

lemma eraseEdge_face_orbits (x y : {x // OffPair a (M.edge a) x}) :
    (M.eraseEdge a).face.SameCycle x y ↔
      (M.face * swap a (M.edge a)).SameCycle x.val y.val :=
  erasePair_orbits _ (M.edge_ne a).symm _ _

omit [Fintype D] in
lemma eraseEdge_vertex_perm : (M.eraseEdge a).vertex =
    erasePair M.vertex (M.edge_ne a).symm := by
  ext x
  exact M.eraseEdge_vertex a x

end PictureMap
end HyperbolicObstruction.PictureSwitch
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.EdgeEraseComponents
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D) (a : D)

/-- When the spliced face retains a side, deleting its paired edge cannot
create a new component. This is a quotient-of-darts proof, not a drawing. -/
lemma eraseEdge_components_le (c : {x // OffPair a (M.edge a) x})
    (ha : (M.face * swap a (M.edge a)).SameCycle a c.val)
    (hb : (M.face * swap a (M.edge a)).SameCycle (M.edge a) c.val) :
    Nat.card (Quotient (M.eraseEdge a).components) ≤ Nat.card (Quotient M.components) := by
  let rep : D → {x // OffPair a (M.edge a) x} :=
    fun x => if hx : OffPair a (M.edge a) x then ⟨x,hx⟩ else c
  let j : D → Quotient (M.eraseEdge a).components :=
    fun x => Quotient.mk _ (rep x)
  have hr (x : D) : (M.face * swap a (M.edge a)).SameCycle x (rep x).val := by
    by_cases hx : OffPair a (M.edge a) x
    · simp only [rep,dite_eq_left hx]; exact SameCycle.rfl
    · simp only [rep,dite_eq_right hx]
      have hx' : x = a ∨ x = M.edge a := by unfold OffPair at hx; tauto
      rcases hx' with rfl | rfl
      · exact ha
      · exact hb
  have hf : ∀ x y, (M.face * swap a (M.edge a)).SameCycle x y → j x = j y := by
    intro x y hxy
    apply Quotient.sound
    apply (M.eraseEdge a).face_le_components
    apply (M.eraseEdge_face_orbits a _ _).mpr
    exact (hr x).symm.trans (hxy.trans (hr y))
  have hrepA : rep a = c := dite_eq_right (fun h => h.1 rfl)
  have hrepB : rep (M.edge a) = c := dite_eq_right (fun h => h.2 rfl)
  have hswap : ∀ x, j (swap a (M.edge a) x) = j x := by
    intro x
    by_cases hxa : x = a
    · subst x
      rw [swap_apply_left]
      exact congrArg (Quotient.mk (M.eraseEdge a).components) (hrepB.trans hrepA.symm)
    by_cases hxb : x = M.edge a
    · subst x
      rw [swap_apply_right]
      exact congrArg (Quotient.mk (M.eraseEdge a).components) (hrepA.trans hrepB.symm)
    · rw [swap_apply_of_ne_of_ne hxa hxb]
  have he : ∀ x, j x = j (M.edge x) := by
    intro x
    by_cases hx : OffPair a (M.edge a) x
    · have hx' := (M.eraseEdge_invariant a x).mpr hx
      simp only [j,rep,dite_eq_left hx,dite_eq_left hx']
      apply Quotient.sound
      exact (M.eraseEdge a).edge_le_components (SameCycle.rfl (f := (M.eraseEdge a).edge) (x := ⟨x,hx⟩)).apply_right
    · have hx' : ¬ OffPair a (M.edge a) (M.edge x) :=
        fun h => hx ((M.eraseEdge_invariant a x).mp h)
      simp only [j,rep,dite_eq_right hx,dite_eq_right hx']
  have hj : M.components ≤ Setoid.ker j := by
    apply M.components_le
    · intro x
      have hh := hf (swap a (M.edge a) x) (M.face x) (by
        have hz := (SameCycle.rfl (f := M.face * swap a (M.edge a))
          (x := swap a (M.edge a) x)).apply_right
        simpa only [mul_apply,swap_apply_self] using hz)
      exact (hswap x).symm.trans hh
    · exact he
  let q : Quotient M.components → Quotient (M.eraseEdge a).components :=
    Quotient.lift j (fun _ _ h => hj h)
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x,rfl⟩ := Quotient.exists_rep y
    refine ⟨Quotient.mk _ x.val,?_⟩
    change j x.val = Quotient.mk _ x
    simp only [j,rep,dite_eq_left x.property]
  let : Fintype (Quotient M.components) := Fintype.ofFinite _
  let : Fintype (Quotient (M.eraseEdge a).components) := Fintype.ofFinite _
  simpa only [← Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective q hq

lemma eraseEdge_component_witness (hne : ¬ M.face.SameCycle a (M.edge a))
    (hfixed : ¬ (M.face a = a ∧ M.face (M.edge a) = M.edge a)) :
    ∃ c : {x // OffPair a (M.edge a) x},
      (M.face * swap a (M.edge a)).SameCycle a c.val ∧
      (M.face * swap a (M.edge a)).SameCycle (M.edge a) c.val := by
  have hab : (M.face * swap a (M.edge a)).SameCycle a (M.edge a) :=
    sameCycle_after_swap_right M.face hne
  have hfa : M.face a ≠ M.edge a := by
    intro he; apply hne; rw [← he]; exact SameCycle.rfl.apply_right
  have hfb : M.face (M.edge a) ≠ a := by
    intro he
    have hh := (SameCycle.rfl (f := M.face) (x := M.edge a)).apply_right
    rw [he] at hh
    exact hne hh.symm
  by_cases haa : M.face a = a
  · have hbb : M.face (M.edge a) ≠ M.edge a := fun h => hfixed ⟨haa,h⟩
    have hc : (M.face * swap a (M.edge a)).SameCycle a (M.face (M.edge a)) := by
      simpa only [mul_apply,swap_apply_left] using
        (SameCycle.rfl (f := M.face * swap a (M.edge a)) (x := a)).apply_right
    exact ⟨⟨M.face (M.edge a),hfb,hbb⟩,hc,hab.symm.trans hc⟩
  · have hc : (M.face * swap a (M.edge a)).SameCycle (M.edge a) (M.face a) := by
      simpa only [mul_apply,swap_apply_right] using
        (SameCycle.rfl (f := M.face * swap a (M.edge a)) (x := M.edge a)).apply_right
    exact ⟨⟨M.face a,haa,hfa⟩,hab.trans hc,hc⟩

end HyperbolicObstruction.PictureSwitch.PictureMap
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.EdgeEraseGenus
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D) (a : D)

lemma eraseEdge_euler (hne : ¬ M.face.SameCycle a (M.edge a))
    (hfixed : ¬ (M.face a = a ∧ M.face (M.edge a) = M.edge a)) :
    (M.eraseEdge a).euler = M.euler := by
  have hfa : M.face a ≠ M.edge a := by
    intro he; apply hne; rw [← he]; exact SameCycle.rfl.apply_right
  have hfb : M.face (M.edge a) ≠ a := by
    intro he
    have hh := (SameCycle.rfl (f := M.face) (x := M.edge a)).apply_right
    rw [he] at hh
    exact hne hh.symm
  have hv : M.vertex a ≠ a := hfb
  have hf : (M.face * swap a (M.edge a)) a ≠ a := by
    simpa only [mul_apply,swap_apply_left] using hfb
  have hbvp : bypass M.vertex a (M.edge a) ≠ M.edge a := by
    rw [bypass_away _ _ _ (M.edge_ne a)]
    simp only [vertex,mul_apply,M.edge_edge]
    by_cases h : M.face a = a
    · rw [ite_eq_left h]; exact fun hb => hfixed ⟨h,hb⟩
    · rw [ite_eq_right h]; exact hfa
  have hbfp : bypass (M.face * swap a (M.edge a)) a (M.edge a) ≠ M.edge a := by
    simpa only [bypass_away _ _ _ (M.edge_ne a),vertex,mul_apply,M.edge_edge,
      swap_apply_right,swap_apply_left] using hbvp
  have hcV := erasePair_cycles M.vertex (M.edge_ne a).symm hv hbvp
  have hcF := erasePair_cycles (M.face * swap a (M.edge a)) (M.edge_ne a).symm hf hbfp
  have hm := cycles_merge_right M.face hne
  have hD := card_offPair (M.edge_ne a).symm
  rw [euler,euler,M.eraseEdge_vertex_perm a,hcV]
  change cycles M.vertex + cycles (erasePair (M.face * swap a (M.edge a)) (M.edge_ne a).symm) - _ = _
  rw [hcF]
  omega

/-- Deleting an edge separating two distinct face cycles preserves actual
combinatorial genus zero, including the component consisting of two monogons. -/
theorem eraseEdge_genusZero (hG : M.GenusZero)
    (hne : ¬ M.face.SameCycle a (M.edge a)) : (M.eraseEdge a).GenusZero := by
  by_cases hfixed : M.face a = a ∧ M.face (M.edge a) = M.edge a
  · have hinv := offPair_invariant hfixed.1 hfixed.2
    have heq : M.eraseEdge a = M.restrict (OffPair a (M.edge a)) hinv (M.eraseEdge_invariant a) := by
      apply PictureMap.ext
      · ext x
        change bypassPair (M.face * swap a (M.edge a)) a (M.edge a) x.val = M.face x.val
        have hx := (hinv x.val).mpr x.property
        rw [bypassPair,bypass_away _ _ _ x.property.2,bypass_away _ _ _ x.property.1]
        simp only [mul_apply,swap_apply_of_ne_of_ne x.property.1 x.property.2,
          ite_eq_right hx.1,ite_eq_right hx.2]
      · rfl
    rw [heq]
    exact M.restrict_genusZero _ hG hinv (M.eraseEdge_invariant a)
  · obtain ⟨c,ha,hb⟩ := M.eraseEdge_component_witness a hne hfixed
    have hc := M.eraseEdge_components_le a c ha hb
    have he := M.eraseEdge_euler a hne hfixed
    have hh := (M.eraseEdge a).euler_le
    change M.euler = _ at hG
    change (M.eraseEdge a).euler = _
    omega

end HyperbolicObstruction.PictureSwitch.PictureMap
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.EdgeEraseCount
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

lemma erasePair_cycles_le (p : Perm D) {a b : D} (hab : a ≠ b) :
    cycles (erasePair p hab) ≤ cycles p := by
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
    rcases hx with hx | hx
    · rw [hx,hqA]
    · rw [hx,hqB]
  have hcard : Fintype.card {x : D // ¬ OffPair a b x} = 2 := by
    rw [Fintype.card_of_subtype ({a,b} : Finset D) (by intro x; simp only [Finset.mem_insert,Finset.mem_singleton,OffPair]; tauto)]
    simp [hab]
  have hsC : cycles s = 2 := by rw [hs]; simp [cycles,defect,hcard]
  have hqC : cycles q ≤ cycles p + 2 := by
    change cycles (bypass (bypass p a) b) ≤ _
    rw [bypass_cycles,bypass_cycles]
    split_ifs <;> omega
  rw [hsC] at hc
  omega

namespace PictureMap
lemma eraseEdge_faces_le (M : PictureMap D) (a : D)
    (hne : ¬ M.face.SameCycle a (M.edge a)) :
    cycles (M.eraseEdge a).face + 1 ≤ cycles M.face := by
  have h₁ := erasePair_cycles_le (M.face*swap a (M.edge a)) (M.edge_ne a).symm
  have h₂ := cycles_merge_right M.face hne
  change cycles (erasePair (M.face*swap a (M.edge a)) (M.edge_ne a).symm) + 1 ≤ _
  omega
end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FaceWalk
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D C V : Type*} [DecidableEq D] [Fintype D]
namespace PictureMap

/-- A literal closed target walk on each source face: the next side starts
where this side ends. This imposes no injectivity or normal form. -/
def FaceClosed (M : PictureMap D) (source target : D → V) : Prop :=
  ∀ x, source (M.face x) = target x

/-- The indexed target occurrence stays constant around each source face.
Distinct occurrence indices remain distinct even if their labels agree. -/
def FaceKind (M : PictureMap D) (kind : D → C) : Prop := ∀ x, kind (M.face x) = kind x

omit [DecidableEq D] in
lemma kind_cycle {M : PictureMap D} {kind : D → C} (hk : M.FaceKind kind)
    {a b : D} (h : M.face.SameCycle a b) : kind a = kind b := by
  exact (sameCycle_le_of_apply (s := Setoid.ker kind) (fun x => (hk x).symm)) h

omit [Fintype D] in
lemma splice_closed {M : PictureMap D} {source target : D → V}
    (hclosed : M.FaceClosed source target) {a b : D} (hab : target a = target b) :
    (M.splice a b).FaceClosed source target := by
  intro x
  change source (M.face (swap a b x)) = target x
  rw [hclosed,Equiv.apply_swap_eq_self hab]

omit [Fintype D] in
lemma splice_kind {M : PictureMap D} {kind : D → C} (hk : M.FaceKind kind)
    {a b : D} (hab : kind a = kind b) : (M.splice a b).FaceKind kind := by
  intro x
  change kind (M.face (swap a b x)) = kind x
  rw [hk,Equiv.apply_swap_eq_self hab]

/-- Split repeated vertex visits in selected kinds of closed polygon walks.
Only face permutations change; all oriented steps, occurrence indices, edge
pairings and therefore every additive cone-step chain are retained literally.
Unselected faces retain their entire cyclic parametrization. The normalization
is a finite maximization, not an assumed simple-polygon representative. -/
theorem normalize_simple_faces (M : PictureMap D) (hG : M.GenusZero)
    (source target : D → V) (hc : M.FaceClosed source target)
    (kind : D → C) (hk : M.FaceKind kind) (free : C → Bool) :
    ∃ N : PictureMap D,
      N.edge = M.edge ∧ N.GenusZero ∧ N.FaceClosed source target ∧ N.FaceKind kind ∧
      (∀ x, free (kind x) = false → N.face x = M.face x) ∧
      ∀ a b, free (kind a) = true → N.face.SameCycle a b → target a = target b → a = b := by
  classical
  let good : PictureMap D → Prop := fun N =>
    N.edge = M.edge ∧ N.GenusZero ∧ N.FaceClosed source target ∧ N.FaceKind kind ∧
      ∀ x, free (kind x) = false → N.face x = M.face x
  let := Fintype.ofFinite (PictureMap D)
  let s := Finset.univ.filter good
  have hm : M ∈ s := by
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨rfl,hG,hc,hk,fun _ _ => rfl⟩
  obtain ⟨N,hN,hmax⟩ := s.exists_max_image (fun N => cycles N.face) ⟨M,hm⟩
  have hn : good N := (Finset.mem_filter.mp hN).2
  refine ⟨N,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2,?_⟩
  intro a b ha hab ht
  by_contra hne
  have hk' : kind a = kind b := kind_cycle hn.2.2.2.1 hab
  have hsplit : good (N.splice a b) := by
    refine ⟨hn.1,N.split_genusZero hn.2.1 a b hne hab,
      splice_closed hn.2.2.1 ht,splice_kind hn.2.2.2.1 hk',?_⟩
    intro x hx
    have hxa : x ≠ a := by intro he; rw [he,ha] at hx; cases hx
    have hxb : x ≠ b := by intro he; rw [he,← hk',ha] at hx; cases hx
    change N.face (swap a b x) = M.face x
    rw [swap_apply_of_ne_of_ne hxa hxb]
    exact hn.2.2.2.2 x hx
  have hmem : N.splice a b ∈ s := by
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    exact hsplit
  have hbound := hmax (N.splice a b) hmem
  have hinc := cycles_split_right N.face hne hab
  change cycles (N.face * swap a b) ≤ cycles N.face at hbound
  omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkCell
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r

/-- Indexed oriented steps in polygonal cells, with selected cells permitted
to have arbitrary closed template walks. In the cone target these are precisely
top-cone walks; all fan triangles and decoration disks are frozen. Template
vertices retain their occurrence index, while `vertex` is their actual image
in the target one-skeleton. These are incidence definitions, not diagram or
normal-form hypotheses. -/
structure WalkCellTarget (S : Type v) (C : Type w) (W : Type z) (L : Type k)
    (V : Type t) (A : Type r) [AddCommMonoid A] where
  kind : S → C
  free : C → Bool
  front : S → W
  back : S → W
  vertex : W → V
  label : S → L
  start : L → V
  rev : L → L
  rev_rev : ∀ l, rev (rev l) = l
  front_label : ∀ s, start (label s) = vertex (front s)
  back_label : ∀ s, start (rev (label s)) = vertex (back s)
  opposite : S → S
  opposite_kind : ∀ s, kind (opposite s) = kind s
  opposite_front : ∀ s, front (opposite s) = back s
  opposite_back : ∀ s, back (opposite s) = front s
  opposite_label : ∀ s, label (opposite s) = rev (label s)
  loopless : ∀ s, free (kind s) = true → front s ≠ back s
  simple : ∀ s t, free (kind s) = true → kind s = kind t →
    front s = front t → back s = back t → s = t
  weight : S → A
  opposite_weight : ∀ s, free (kind s) = true → weight s + weight (opposite s) = 0

variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]

structure WalkPicture (T : WalkCellTarget S C W L V A) where
  Dart : Type u
  [finite : Fintype Dart]
  [decEq : DecidableEq Dart]
  pairing : PictureMap Dart
  index : Dart → S
  closed : pairing.FaceClosed (T.front ∘ index) (T.back ∘ index)
  kind : pairing.FaceKind (T.kind ∘ index)
  paired : ∀ x, T.label (index (pairing.edge x)) = T.rev (T.label (index x))
  genusZero : pairing.GenusZero
attribute [instance] WalkPicture.finite WalkPicture.decEq

namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

def chain : A := ∑ x : P.Dart, T.weight (P.index x)
def Simple : Prop := ∀ a b, T.free (T.kind (P.index a)) = true →
  P.pairing.face.SameCycle a b → T.back (P.index a) = T.back (P.index b) → a = b
def NoBigon : Prop := ∀ a, T.free (T.kind (P.index a)) = true →
  P.pairing.face (P.pairing.face a) ≠ a
def Reduced : Prop := ∀ a, T.free (T.kind (P.index a)) = true →
  P.index (P.pairing.edge a) ≠ T.opposite (P.index a)

/-- Retain every individual surviving step and EVERY frozen face. Only free
cone steps may disappear; on frozen faces the original cyclic indexing is
retained exactly, not just up to a word or a chain class. -/
structure Retains (Q : WalkPicture.{u} T) where
  map : Q.Dart → P.Dart
  injective : Function.Injective map
  index : ∀ x, Q.index x = P.index (map x)
  face : ∀ x, T.free (T.kind (Q.index x)) = false →
    map (Q.pairing.face x) = P.pairing.face (map x)
  complete : ∀ x, T.free (T.kind (P.index x)) = false → ∃ y, map y = x

def Retains.refl : P.Retains P :=
  ⟨id,Function.injective_id,fun _ => rfl,fun _ _ => rfl,fun x _ => ⟨x,rfl⟩⟩

def Retains.trans {Q R : WalkPicture.{u} T} (hPQ : P.Retains Q) (hQR : Q.Retains R) :
    P.Retains R := by
  refine ⟨hPQ.map ∘ hQR.map,hPQ.injective.comp hQR.injective,?_,?_,?_⟩
  · intro x; exact (hQR.index x).trans (hPQ.index (hQR.map x))
  · intro x hx
    change hPQ.map (hQR.map (R.pairing.face x)) = _
    rw [hQR.face x hx]
    exact hPQ.face (hQR.map x) (by rw [← hQR.index]; exact hx)
  · intro x hx
    obtain ⟨y,hy⟩ := hPQ.complete x hx
    obtain ⟨z,hz⟩ := hQR.complete y (by rw [hPQ.index,hy]; exact hx)
    exact ⟨z,by simp only [Function.comp_apply,hz,hy]⟩

lemma respects : P.pairing.Respects (T.label ∘ P.index) T.start T.rev := by
  constructor
  · intro x
    change T.start (T.label (P.index (P.pairing.face (P.pairing.edge x)))) = _
    have hc := P.closed (P.pairing.edge x)
    dsimp only [Function.comp_apply] at hc
    rw [T.front_label,hc,← T.back_label,P.paired,T.rev_rev]
    rfl
  · exact P.paired

lemma nonmonogon {x : P.Dart} (hx : T.free (T.kind (P.index x)) = true) :
    P.pairing.face x ≠ x := by
  intro he
  have hc := P.closed x
  change T.front (P.index (P.pairing.face x)) = T.back (P.index x) at hc
  rw [he] at hc
  exact T.loopless (P.index x) hx hc

lemma free_face {x : P.Dart} (hx : T.free (T.kind (P.index x)) = true) :
    T.free (T.kind (P.index (P.pairing.face x))) = true := by
  change T.free ((T.kind ∘ P.index) (P.pairing.face x)) = true
  rw [P.kind]; exact hx

lemma bigon_opposite {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (h₂ : P.pairing.face (P.pairing.face a) = a) :
    P.index (P.pairing.face a) = T.opposite (P.index a) := by
  apply T.simple _ _ (P.free_face ha)
  · exact (P.kind a).trans (T.opposite_kind (P.index a)).symm
  · exact (P.closed a).trans (T.opposite_front (P.index a)).symm
  · have hc := P.closed (P.pairing.face a)
    dsimp only [Function.comp_apply] at hc
    rw [← hc,h₂,T.opposite_back]

/-- The finite splitting producer acts on template vertices, NOT quotient
letter vertices. Consequently a top can never acquire a false repeated
visit merely because several numerical generator labels coincide. -/
theorem makeSimple : ∃ Q : WalkPicture.{u} T,
    Nonempty (P.Retains Q) ∧ Q.Simple ∧ Q.chain = P.chain := by
  obtain ⟨N,hE,hG,hC,hK,hF,hS⟩ := P.pairing.normalize_simple_faces P.genusZero
    (T.front ∘ P.index) (T.back ∘ P.index) P.closed (T.kind ∘ P.index) P.kind T.free
  let Q : WalkPicture.{u} T := {
    Dart := P.Dart
    pairing := N
    index := P.index
    closed := hC
    kind := hK
    paired := by intro x; rw [hE]; exact P.paired x
    genusZero := hG }
  exact ⟨Q,⟨⟨id,Function.injective_id,fun _ => rfl,hF,fun x _ => ⟨x,rfl⟩⟩⟩,hS,rfl⟩

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.MergeWalk
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D C L V : Type*} [DecidableEq D] [Fintype D]
namespace PictureMap
variable {M : PictureMap D} {a b : D} (h : M.MergeSide a b)

lemma mergeEdge_respects {label : D → L} {start : L → V} {rev : L → L}
    (hM : M.Respects label start rev) :
    (M.mergeEdge h).Respects (label ∘ Subtype.val) start rev := by
  constructor
  · intro x
    have hc : M.vertex.SameCycle x.val ((M.mergeEdge h).vertex x).val := by
      apply (erasePair_orbits M.vertex h.ne x ((M.mergeEdge h).vertex x)).mp
      rw [← M.mergeEdge_vertex h]
      exact SameCycle.rfl.apply_right
    exact ((sameCycle_le_of_apply (s := Setoid.ker (start ∘ label))
      (fun x => (hM.1 x).symm)) hc).symm
  · intro x
    exact hM.2 x.val

lemma mergeEdge_kind {kind : D → C} (hk : M.FaceKind kind) (hab : kind a = kind b) :
    (M.mergeEdge h).FaceKind (kind ∘ Subtype.val) := by
  intro x
  have hc : (M.splice a b).face.SameCycle x.val ((M.mergeEdge h).face x).val := by
    exact (erasePair_orbits (M.face * swap a b) h.ne x ((M.mergeEdge h).face x)).mp SameCycle.rfl.apply_right
  exact (kind_cycle (splice_kind hk hab) hc).symm

omit [Fintype D] in
lemma mergeEdge_face_of_away (x : {x // OffPair a b x})
    (ha : M.face x.val ≠ a) (hb : M.face x.val ≠ b) :
    ((M.mergeEdge h).face x).val = M.face x.val := by
  change bypass (bypass (M.face * swap a b) a) b x.val = M.face x.val
  rw [bypass_away _ _ _ x.property.2,bypass_away _ _ _ x.property.1]
  simp only [mul_apply,swap_apply_of_ne_of_ne x.property.1 x.property.2,ite_eq_right ha,ite_eq_right hb]

omit [Fintype D] in
lemma mergeEdge_face_hit_left (x : {x // OffPair a b x})
    (hx : M.face x.val = a) : ((M.mergeEdge h).face x).val = M.face b := by
  change bypass (bypass (M.face * swap a b) a) b x.val = M.face b
  rw [bypass_away _ _ _ x.property.2,bypass_away _ _ _ x.property.1]
  simp only [mul_apply,swap_apply_of_ne_of_ne x.property.1 x.property.2,hx,ite_eq_left,
    swap_apply_left,ite_eq_right h.right_nonmonogon]

omit [Fintype D] in
lemma mergeEdge_face_hit_right (x : {x // OffPair a b x})
    (hx : M.face x.val = b) : ((M.mergeEdge h).face x).val = M.face a := by
  change bypass (bypass (M.face * swap a b) a) b x.val = M.face a
  rw [bypass_away _ _ _ x.property.2,bypass_away _ _ _ x.property.1]
  simp only [mul_apply,swap_apply_of_ne_of_ne x.property.1 x.property.2,hx,ite_eq_right h.ne.symm,ite_eq_left]
  exact h.crossed_b

omit [Fintype D] in
/-- Closure in indexed template vertices is retained even though adjacent
polygons belonging to OTHER occurrences use different template vertex types.
Only the two cancelling sides need agree as opposite template steps. -/
lemma mergeEdge_closed_local {source target : D → V} (hc : M.FaceClosed source target)
    (ha : source a = target b) (hb : source b = target a) :
    (M.mergeEdge h).FaceClosed (source ∘ Subtype.val) (target ∘ Subtype.val) := by
  intro x
  change source ((M.mergeEdge h).face x).val = target x.val
  by_cases hxa : M.face x.val = a
  · rw [mergeEdge_face_hit_left h x hxa,hc,← ha]
    exact (congrArg source hxa).symm.trans (hc x.val)
  by_cases hxb : M.face x.val = b
  · rw [mergeEdge_face_hit_right h x hxb,hc,← hb]
    exact (congrArg source hxb).symm.trans (hc x.val)
  · rw [mergeEdge_face_of_away h x hxa hxb,hc]

omit [Fintype D] in
/-- Any frozen kind disjoint from the cancelled kind retains its complete
face cycles and side indices under the common-side cancellation. -/
lemma mergeEdge_face_frozen {kind : D → C} (hk : M.FaceKind kind)
    (free : C → Bool) (ha : free (kind a) = true) (hb : free (kind b) = true)
    (x : {x // OffPair a b x}) (hx : free (kind x.val) = false) :
    ((M.mergeEdge h).face x).val = M.face x.val := by
  apply mergeEdge_face_of_away h x
  · intro he
    have hh := congrArg free (hk x.val)
    rw [he,ha,hx] at hh
    cases hh
  · intro he
    have hh := congrArg free (hk x.val)
    rw [he,hb,hx] at hh
    cases hh

/-- Closed target face walks remain closed after deleting the common side.
This uses only edge reversal and original closure, and is unaffected by any
other common vertices or edges of the two polygons. -/
lemma mergeEdge_closed {source target : D → V} (hc : M.FaceClosed source target)
    (he : ∀ x, source (M.edge x) = target x) :
    (M.mergeEdge h).FaceClosed (source ∘ Subtype.val) (target ∘ Subtype.val) := by
  have hv : ∀ x, source (M.vertex x) = source x := by
    intro x
    change source (M.face (M.edge x)) = source x
    rw [hc,← he,M.edge_edge]
  intro x
  let y := (M.mergeEdge h).edge x
  have hcyc : M.vertex.SameCycle y.val ((M.mergeEdge h).vertex y).val := by
    apply (erasePair_orbits M.vertex h.ne y ((M.mergeEdge h).vertex y)).mp
    rw [← M.mergeEdge_vertex h]
    exact SameCycle.rfl.apply_right
  have hs := (sameCycle_le_of_apply (s := Setoid.ker source) (fun x => (hv x).symm)) hcyc
  have hface : (M.mergeEdge h).vertex y = (M.mergeEdge h).face x := by
    change (M.mergeEdge h).face ((M.mergeEdge h).edge ((M.mergeEdge h).edge x)) = _
    rw [edge_edge]
  change source ((M.mergeEdge h).face x).val = target x.val
  rw [hface] at hs
  exact hs.symm.trans (he x.val)

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.BigonRemove
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*}
namespace PictureMap
variable {M : PictureMap D} {a b : D}

structure Bigon (a b : D) : Prop where
  ne : a ≠ b
  forward : M.face a = b
  backward : M.face b = a

namespace Bigon
variable (h : M.Bigon a b)
include h

lemma face_invariant (x : D) : OffPair a b (M.face x) ↔ OffPair a b x := by
  have h₁ : M.face x = a ↔ x = b := by rw [← h.backward]; exact M.face.apply_eq_iff_eq
  have h₂ : M.face x = b ↔ x = a := by rw [← h.forward]; exact M.face.apply_eq_iff_eq
  simp only [OffPair,ne_eq,h₁,h₂,and_comm]

lemma switching_vertex : M.vertex.SameCycle a (M.edge b) := by
  have hh : M.vertex (M.edge b) = a := by rw [vertex,mul_apply,M.edge_edge,h.backward]
  exact (hh ▸ (SameCycle.rfl (x := M.edge b)).apply_right).symm

variable [DecidableEq D]

lemma switched_pair : (M.switch a (M.edge b)).edge a = b := by
  change swap a (M.edge b) (M.edge (swap a (M.edge b) a)) = b
  rw [swap_apply_left,M.edge_edge,swap_apply_of_ne_of_ne h.ne.symm (M.edge_ne b).symm]

lemma switched_back : (M.switch a (M.edge b)).edge b = a := by
  have hh := congrArg (M.switch a (M.edge b)).edge h.switched_pair
  simpa only [edge_edge] using hh.symm

lemma edge_invariant (x : D) : OffPair a b ((M.switch a (M.edge b)).edge x) ↔ OffPair a b x := by
  have h₁ : (M.switch a (M.edge b)).edge x = a ↔ x = b := by
    simpa only [h.switched_back] using ((M.switch a (M.edge b)).edge.apply_eq_iff_eq (x := x) (y := b))
  have h₂ : (M.switch a (M.edge b)).edge x = b ↔ x = a := by
    simpa only [h.switched_pair] using ((M.switch a (M.edge b)).edge.apply_eq_iff_eq (x := x) (y := a))
  simp only [OffPair,ne_eq,h₁,h₂,and_comm]

/-- The zero-chain backtracking bigon is first pinched off by a legal vertex
switch and then deleted as a whole component. Its other edge contacts need
not initially meet one another. -/
def remove : PictureMap {x // OffPair a b x} :=
  (M.switch a (M.edge b)).restrict (OffPair a b) h.face_invariant h.edge_invariant

lemma remove_face (x : {x // OffPair a b x}) : (h.remove.face x).val = M.face x.val := rfl

lemma remove_genusZero [Fintype D] (hG : M.GenusZero) : h.remove.GenusZero := by
  exact (M.switch a (M.edge b)).restrict_genusZero (OffPair a b)
    (M.switch_genusZero_general hG a (M.edge b) h.switching_vertex)
    h.face_invariant h.edge_invariant

lemma remove_respects {L V : Type*} {label : D → L} {start : L → V} {rev : L → L}
    (hM : M.Respects label start rev) (hab : label a = rev (label b)) :
    h.remove.Respects (label ∘ Subtype.val) start rev := by
  have hs := switch_respects hM (a := a) (b := M.edge b) (hab.trans (hM.2 b).symm)
  exact ⟨fun x => hs.1 x.val,fun x => hs.2 x.val⟩

lemma remove_closed {V : Type*} {source target : D → V}
    (hc : M.FaceClosed source target) : h.remove.FaceClosed (source ∘ Subtype.val) (target ∘ Subtype.val) :=
  fun x => hc x.val

lemma remove_kind {C : Type*} {kind : D → C} (hk : M.FaceKind kind) :
    h.remove.FaceKind (kind ∘ Subtype.val) := fun x => hk x.val

end Bigon
end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkCancel
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

lemma free_of_opposite {a b : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (hab : P.index b = T.opposite (P.index a)) : T.free (T.kind (P.index b)) = true := by
  rw [hab,T.opposite_kind]; exact ha

lemma reverse_label {a b : P.Dart} (hab : P.index b = T.opposite (P.index a)) :
    T.label (P.index a) = T.rev (T.label (P.index b)) := by
  rw [hab,T.opposite_label,T.rev_rev]

def deletedBigon {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (h₂ : P.pairing.face (P.pairing.face a) = a) : WalkPicture.{u} T := by
  let h : P.pairing.Bigon a (P.pairing.face a) :=
    ⟨(P.nonmonogon ha).symm,rfl,h₂⟩
  exact {
    Dart := {x : P.Dart // OffPair a (P.pairing.face a) x}
    pairing := h.remove
    index := P.index ∘ Subtype.val
    closed := h.remove_closed P.closed
    kind := h.remove_kind P.kind
    paired := (h.remove_respects P.respects (P.reverse_label (P.bigon_opposite ha h₂))).2
    genusZero := h.remove_genusZero P.genusZero }

lemma deletedBigon_retains {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (h₂ : P.pairing.face (P.pairing.face a) = a) :
    Nonempty (P.Retains (P.deletedBigon ha h₂)) := by
  refine ⟨⟨Subtype.val,Subtype.val_injective,fun _ => rfl,fun _ _ => rfl,?_⟩⟩
  intro x hx
  have hxa : x ≠ a := by intro he; rw [he,ha] at hx; cases hx
  have hxb : x ≠ P.pairing.face a := by intro he; rw [he,P.free_face ha] at hx; cases hx
  exact ⟨⟨x,hxa,hxb⟩,rfl⟩

lemma deletedBigon_chain {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (h₂ : P.pairing.face (P.pairing.face a) = a) : (P.deletedBigon ha h₂).chain = P.chain := by
  change (∑ x : {x : P.Dart // OffPair a (P.pairing.face a) x}, T.weight (P.index x.val)) =
    ∑ x : P.Dart, T.weight (P.index x)
  apply sum_offPair (P.nonmonogon ha).symm (T.weight ∘ P.index)
  change T.weight (P.index a) + T.weight (P.index (P.pairing.face a)) = 0
  rw [P.bigon_opposite ha h₂]
  exact T.opposite_weight _ ha

lemma mergeSide {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (hop : P.index (P.pairing.edge a) = T.opposite (P.index a))
    (hf : ¬ P.pairing.face.SameCycle a (P.pairing.edge a)) :
    P.pairing.MergeSide a (P.pairing.edge a) :=
  ⟨rfl,hf,P.nonmonogon ha,P.nonmonogon (P.free_of_opposite ha hop)⟩

def cancelledSide {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (hop : P.index (P.pairing.edge a) = T.opposite (P.index a))
    (hf : ¬ P.pairing.face.SameCycle a (P.pairing.edge a)) : WalkPicture.{u} T := by
  let h := P.mergeSide ha hop hf
  exact {
    Dart := {x : P.Dart // OffPair a (P.pairing.edge a) x}
    pairing := P.pairing.mergeEdge h
    index := P.index ∘ Subtype.val
    closed := PictureMap.mergeEdge_closed_local h P.closed
      (by change T.front (P.index a) = T.back (P.index (P.pairing.edge a)); rw [hop,T.opposite_back])
      (by change T.front (P.index (P.pairing.edge a)) = T.back (P.index a); rw [hop,T.opposite_front])
    kind := PictureMap.mergeEdge_kind h P.kind
      (by change T.kind (P.index a) = T.kind (P.index (P.pairing.edge a)); rw [hop,T.opposite_kind])
    paired := (PictureMap.mergeEdge_respects h P.respects).2
    genusZero := P.pairing.mergeEdge_genusZero h P.genusZero }

lemma cancelledSide_retains {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (hop : P.index (P.pairing.edge a) = T.opposite (P.index a))
    (hf : ¬ P.pairing.face.SameCycle a (P.pairing.edge a)) :
    Nonempty (P.Retains (P.cancelledSide ha hop hf)) := by
  refine ⟨⟨Subtype.val,Subtype.val_injective,fun _ => rfl,?_,?_⟩⟩
  · intro x hx
    exact PictureMap.mergeEdge_face_frozen (P.mergeSide ha hop hf) P.kind T.free ha
      (P.free_of_opposite ha hop) x hx
  · intro x hx
    have hxa : x ≠ a := by intro he; rw [he,ha] at hx; cases hx
    have hxb : x ≠ P.pairing.edge a := by
      intro he; rw [he,P.free_of_opposite ha hop] at hx; cases hx
    exact ⟨⟨x,hxa,hxb⟩,rfl⟩

lemma cancelledSide_chain {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (hop : P.index (P.pairing.edge a) = T.opposite (P.index a))
    (hf : ¬ P.pairing.face.SameCycle a (P.pairing.edge a)) :
    (P.cancelledSide ha hop hf).chain = P.chain := by
  change (∑ x : {x : P.Dart // OffPair a (P.pairing.edge a) x}, T.weight (P.index x.val)) =
    ∑ x : P.Dart, T.weight (P.index x)
  apply sum_offPair (P.pairing.edge_ne a).symm (T.weight ∘ P.index)
  change T.weight (P.index a) + T.weight (P.index (P.pairing.edge a)) = 0
  rw [hop]
  exact T.opposite_weight _ ha

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkNormal
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

lemma simple_front (hs : P.Simple) {a b : P.Dart}
    (ha : T.free (T.kind (P.index a)) = true)
    (hab : P.pairing.face.SameCycle a b)
    (he : T.front (P.index a) = T.front (P.index b)) : a = b := by
  apply P.pairing.face.symm.injective
  apply hs
  · have hk := P.kind (P.pairing.face.symm a)
    dsimp only [Function.comp_apply] at hk
    rw [Equiv.apply_symm_apply] at hk
    rw [← hk]; exact ha
  · exact hab.symm_apply_left.symm_apply_right
  · have hca := P.closed (P.pairing.face.symm a)
    have hcb := P.closed (P.pairing.face.symm b)
    dsimp only [Function.comp_apply] at hca hcb
    rw [Equiv.apply_symm_apply] at hca hcb
    exact hca.symm.trans (he.trans hcb)

lemma opposite_distinct_faces (hs : P.Simple) (hn : P.NoBigon) {a : P.Dart}
    (ha : T.free (T.kind (P.index a)) = true)
    (hop : P.index (P.pairing.edge a) = T.opposite (P.index a)) :
    ¬ P.pairing.face.SameCycle a (P.pairing.edge a) := by
  intro hf
  have h₁ : P.pairing.face a = P.pairing.edge a := by
    apply P.simple_front hs (P.free_face ha) hf.apply_left
    exact (P.closed a).trans (by change T.back (P.index a) = _; rw [hop,T.opposite_front])
  have h₂ : P.pairing.face (P.pairing.edge a) = a := by
    apply P.simple_front hs (P.free_face (P.free_of_opposite ha hop)) hf.symm.apply_left
    exact (P.closed (P.pairing.edge a)).trans (by change T.back (P.index (P.pairing.edge a)) = _; rw [hop,T.opposite_back])
  exact hn a ha (by rw [h₁,h₂])

/-- Top-walk surgery terminates on actual corner cardinality. It splits
repeated template vertices, removes free backtracks and cancels a shared
macro side of one occurrence even when the surrounding simple polygons
are different. There is no assumed minimality or desired normal form here.
All frozen faces and their individual side indices survive the surgery,
and the exact signed elementary cone chain is unchanged. -/
theorem normalize : ∃ Q : WalkPicture.{u} T,
    Nonempty (P.Retains Q) ∧ Q.Simple ∧ Q.NoBigon ∧ Q.Reduced ∧ Q.chain = P.chain := by
  classical
  have produce : ∀ n, ∀ P : WalkPicture.{u} T, Fintype.card P.Dart = n →
      ∃ Q : WalkPicture.{u} T,
        Nonempty (P.Retains Q) ∧ Q.Simple ∧ Q.NoBigon ∧ Q.Reduced ∧ Q.chain = P.chain := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro P hn
      obtain ⟨P',⟨hret⟩,hs,hc⟩ := P.makeSimple
      have hle : Fintype.card P'.Dart ≤ n := by
        rw [← hn]
        exact Fintype.card_le_of_injective _ hret.injective
      by_cases hnb : P'.NoBigon
      · by_cases hred : P'.Reduced
        · exact ⟨P',⟨hret⟩,hs,hnb,hred,hc⟩
        · obtain ⟨a,ha⟩ := not_forall.mp hred
          have ha : T.free (T.kind (P'.index a)) = true ∧
              P'.index (P'.pairing.edge a) = T.opposite (P'.index a) := by
            simpa only [Classical.not_imp,not_not] using ha
          have hf := P'.opposite_distinct_faces hs hnb ha.1 ha.2
          let P₀ := P'.cancelledSide ha.1 ha.2 hf
          have hsmall : Fintype.card P₀.Dart < n := by
            apply lt_of_lt_of_le _ hle
            exact Fintype.card_subtype_lt (x := a) (by intro h; exact h.1 rfl)
          obtain ⟨Q,⟨hq⟩,hqs,hqn,hqr,hqc⟩ := ih _ hsmall P₀ rfl
          obtain ⟨hcancel⟩ := P'.cancelledSide_retains ha.1 ha.2 hf
          exact ⟨Q,⟨Retains.trans P hret (Retains.trans P' hcancel hq)⟩,hqs,hqn,hqr,
            hqc.trans ((P'.cancelledSide_chain ha.1 ha.2 hf).trans hc)⟩
      · obtain ⟨a,ha⟩ := not_forall.mp hnb
        have ha : T.free (T.kind (P'.index a)) = true ∧
            P'.pairing.face (P'.pairing.face a) = a := by
          simpa only [Classical.not_imp,not_not] using ha
        let P₀ := P'.deletedBigon ha.1 ha.2
        have hsmall : Fintype.card P₀.Dart < n := by
          apply lt_of_lt_of_le _ hle
          exact Fintype.card_subtype_lt (x := a) (by intro h; exact h.1 rfl)
        obtain ⟨Q,⟨hq⟩,hqs,hqn,hqr,hqc⟩ := ih _ hsmall P₀ rfl
        obtain ⟨hdel⟩ := P'.deletedBigon_retains ha.1 ha.2
        exact ⟨Q,⟨Retains.trans P hret (Retains.trans P' hdel hq)⟩,hqs,hqn,hqr,
          hqc.trans ((P'.deletedBigon_chain ha.1 ha.2).trans hc)⟩
  exact produce (Fintype.card P.Dart) P rfl

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkRadial
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

def RadialInjective (apex : V → Bool) : Prop := ∀ a b,
  apex (T.start (T.label (P.index a))) = true → P.pairing.vertex.SameCycle a b →
    T.label (P.index a) = T.label (P.index b) → a = b

lemma makeSimpleRadial (apex : V → Bool)
    (hr : ∀ s, apex (T.start (T.label s)) = true →
      apex (T.start (T.rev (T.label s))) = false) :
    ∃ Q : WalkPicture.{u} T, Nonempty (P.Retains Q) ∧
      Q.Simple ∧ Q.RadialInjective apex ∧ Q.chain = P.chain := by
  obtain ⟨P',⟨hret⟩,hs,hc⟩ := P.makeSimple
  obtain ⟨N,hf,hN,hG,hinj⟩ := PictureMap.normalize_radial apex P'.respects P'.genusZero
    (fun x => hr (P'.index x))
  let Q : WalkPicture.{u} T := {
    Dart := P'.Dart
    pairing := N
    index := P'.index
    closed := by unfold PictureMap.FaceClosed; rw [hf]; exact P'.closed
    kind := by unfold PictureMap.FaceKind; rw [hf]; exact P'.kind
    paired := hN.2
    genusZero := hG }
  have hRQ : P'.Retains Q := {
    map := id
    injective := Function.injective_id
    index := fun _ => rfl
    face := fun x _ => congrArg (fun p : Perm P'.Dart => p x) hf
    complete := fun x _ => ⟨x,rfl⟩ }
  refine ⟨Q,⟨Retains.trans P hret hRQ⟩,?_,hinj,hc⟩
  change ∀ a b, _ → N.face.SameCycle a b → _ → a = b
  rw [hf]; exact hs

/-- Simultaneous macro simplicity, top-side cancellation, and radial-label
injectivity. Cross-pairing radial sides may create new cancellable macro
adjacencies; the induction re-tests and removes them rather than silently
assuming old reducedness survives a switch. -/
theorem normalize_radial (apex : V → Bool)
    (hr : ∀ s, apex (T.start (T.label s)) = true →
      apex (T.start (T.rev (T.label s))) = false) :
    ∃ Q : WalkPicture.{u} T, Nonempty (P.Retains Q) ∧ Q.Simple ∧ Q.NoBigon ∧
      Q.Reduced ∧ Q.RadialInjective apex ∧ Q.chain = P.chain := by
  classical
  have produce : ∀ n, ∀ P : WalkPicture.{u} T, Fintype.card P.Dart = n →
      ∃ Q : WalkPicture.{u} T, Nonempty (P.Retains Q) ∧ Q.Simple ∧ Q.NoBigon ∧
        Q.Reduced ∧ Q.RadialInjective apex ∧ Q.chain = P.chain := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro P hn
      obtain ⟨P',⟨hret⟩,hs,hrad,hc⟩ := P.makeSimpleRadial apex hr
      have hle : Fintype.card P'.Dart ≤ n := by
        rw [← hn]
        exact Fintype.card_le_of_injective _ hret.injective
      by_cases hnb : P'.NoBigon
      · by_cases hred : P'.Reduced
        · exact ⟨P',⟨hret⟩,hs,hnb,hred,hrad,hc⟩
        · obtain ⟨a,ha⟩ := not_forall.mp hred
          have ha : T.free (T.kind (P'.index a)) = true ∧
              P'.index (P'.pairing.edge a) = T.opposite (P'.index a) := by
            simpa only [Classical.not_imp,not_not] using ha
          have hf := P'.opposite_distinct_faces hs hnb ha.1 ha.2
          let P₀ := P'.cancelledSide ha.1 ha.2 hf
          have hsmall : Fintype.card P₀.Dart < n := by
            apply lt_of_lt_of_le _ hle
            exact Fintype.card_subtype_lt (x := a) (by intro h; exact h.1 rfl)
          obtain ⟨Q,⟨hq⟩,hqs,hqn,hqr,hqd,hqc⟩ := ih _ hsmall P₀ rfl
          obtain ⟨hcancel⟩ := P'.cancelledSide_retains ha.1 ha.2 hf
          exact ⟨Q,⟨Retains.trans P hret (Retains.trans P' hcancel hq)⟩,hqs,hqn,hqr,hqd,
            hqc.trans ((P'.cancelledSide_chain ha.1 ha.2 hf).trans hc)⟩
      · obtain ⟨a,ha⟩ := not_forall.mp hnb
        have ha : T.free (T.kind (P'.index a)) = true ∧
            P'.pairing.face (P'.pairing.face a) = a := by
          simpa only [Classical.not_imp,not_not] using ha
        let P₀ := P'.deletedBigon ha.1 ha.2
        have hsmall : Fintype.card P₀.Dart < n := by
          apply lt_of_lt_of_le _ hle
          exact Fintype.card_subtype_lt (x := a) (by intro h; exact h.1 rfl)
        obtain ⟨Q,⟨hq⟩,hqs,hqn,hqr,hqd,hqc⟩ := ih _ hsmall P₀ rfl
        obtain ⟨hdel⟩ := P'.deletedBigon_retains ha.1 ha.2
        exact ⟨Q,⟨Retains.trans P hret (Retains.trans P' hdel hq)⟩,hqs,hqn,hqr,hqd,
          hqc.trans ((P'.deletedBigon_chain ha.1 ha.2).trans hc)⟩
  exact produce (Fintype.card P.Dart) P rfl

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkClasses
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

abbrev Face := Quotient (SameCycle.setoid P.pairing.face)
abbrev Vertex := Quotient (SameCycle.setoid P.pairing.vertex)
noncomputable instance : Fintype P.Face := Fintype.ofFinite _
noncomputable instance : Fintype P.Vertex := Fintype.ofFinite _

def faceClass (x : P.Dart) : P.Face := Quotient.mk _ x
def vertexClass (x : P.Dart) : P.Vertex := Quotient.mk _ x

lemma faceClass_eq {x y : P.Dart} : P.faceClass x = P.faceClass y ↔ P.pairing.face.SameCycle x y :=
  Quotient.eq
lemma vertexClass_eq {x y : P.Dart} : P.vertexClass x = P.vertexClass y ↔ P.pairing.vertex.SameCycle x y :=
  Quotient.eq

lemma faceClass_out (x : P.Face) : P.faceClass x.out = x := Quotient.out_eq _
lemma vertexClass_out (x : P.Vertex) : P.vertexClass x.out = x := Quotient.out_eq _

lemma kind_cycle {x y : P.Dart} (h : P.pairing.face.SameCycle x y) :
    T.kind (P.index x) = T.kind (P.index y) := by
  exact sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm C)) P.kind h)

def faceKind : P.Face → C := Quotient.lift (T.kind ∘ P.index) (fun _ _ h => P.kind_cycle h)
lemma faceKind_mk (x : P.Dart) : P.faceKind (P.faceClass x) = T.kind (P.index x) := rfl

abbrev Link (z : P.Vertex) := {x : P.Dart // P.vertexClass x = z}

def linkNext (z : P.Vertex) : Perm (P.Link z) := P.pairing.vertex⁻¹.subtypePerm (by
  intro x
  have he : P.vertexClass (P.pairing.vertex⁻¹ x) = P.vertexClass x :=
    (P.vertexClass_eq).mpr (sameCycle_inv.mp ((SameCycle.rfl (x := x)).apply_left))
  rw [he])

lemma linkNext_val (z : P.Vertex) (x : P.Link z) : (P.linkNext z x).val = P.pairing.vertex⁻¹ x.val := rfl

lemma link_cyclic (z : P.Vertex) (x y : P.Link z) : ∃ k : ℕ, (P.linkNext z ^ k) x = y := by
  have hh : P.pairing.vertex⁻¹.SameCycle x.val y.val :=
    sameCycle_inv.mpr ((P.vertexClass_eq).mp (x.property.trans y.property.symm))
  have h : (P.linkNext z).SameCycle x y := hh.subtypePerm
  obtain ⟨k,_,_,hk⟩ := h.exists_pow_eq
  exact ⟨k,hk⟩

lemma link_card (z : P.Vertex) :
    Fintype.card (P.Link z) = Fintype.card {x : P.Dart // P.pairing.vertex.SameCycle z.out x} := by
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  rw [← P.vertexClass_eq,P.vertexClass_out]
  exact eq_comm

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.BoundaryFold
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
variable (M : PictureMap D) {a b : D} (hab : a ≠ b) (hnext : M.face a = b)

/-- Pinch the two consecutive boundary sides off as a genuine bigon. The
other side pairs are unchanged, and the remaining boundary bypasses them. -/
def boundaryPinch (_ : a ≠ b) (_ : M.face a = b) : PictureMap D := M.splice b (M.face⁻¹ a)

omit [Fintype D] in
lemma boundaryPinch_bigon : (M.boundaryPinch hab hnext).Bigon a b := by
  have har : a ≠ M.face⁻¹ a := by
    intro h
    have hh := congrArg M.face h
    simp only [Perm.inv_def,Equiv.apply_symm_apply] at hh
    exact hab (hnext.symm.trans hh).symm
  refine ⟨hab,?_,?_⟩
  · change M.face (swap b (M.face⁻¹ a) a) = b
    rw [swap_apply_of_ne_of_ne hab har,hnext]
  · change M.face (swap b (M.face⁻¹ a) b) = a
    rw [swap_apply_left,Perm.inv_def,Equiv.apply_symm_apply]

lemma boundaryPinch_genusZero (hG : M.GenusZero) : (M.boundaryPinch hab hnext).GenusZero := by
  by_cases he : b = M.face⁻¹ a
  · have he' : M.boundaryPinch hab hnext = M := by
      apply PictureMap.ext
      · ext x
        simp [boundaryPinch,splice,he]
      · rfl
    rwa [he']
  · apply M.split_genusZero hG b (M.face⁻¹ a) he
    have h₁ : M.face.SameCycle a b := hnext ▸ (SameCycle.rfl (f := M.face) (x := a)).apply_right
    have h₂ : M.face.SameCycle (M.face⁻¹ a) a := by
      simpa only [Perm.inv_def,Equiv.apply_symm_apply] using (SameCycle.rfl (f := M.face) (x := M.face⁻¹ a)).apply_right
    exact h₁.symm.trans h₂.symm

variable {L V : Type*} {label : D → L} {start : L → V} {rev : L → L}

omit [Fintype D] in
lemma boundaryPinch_respects (hM : M.Respects label start rev)
    (hc : label a = rev (label b)) :
    (M.boundaryPinch hab hnext).Respects label start rev := by
  have hr : start (label (M.edge (M.face⁻¹ a))) = start (label a) := by
    have h := hM.1 (M.edge (M.face⁻¹ a))
    simpa only [vertex,mul_apply,M.edge_edge,Perm.inv_def,Equiv.apply_symm_apply] using h.symm
  have hv : start (label (M.edge b)) = start (label (M.edge (M.face⁻¹ a))) := by
    rw [hr,hM.2 b,← hc]
  constructor
  · intro x
    rw [boundaryPinch,M.splice_vertex,mul_apply,hM.1]
    exact Equiv.apply_swap_eq_self (v := start ∘ label) hv x
  · exact hM.2

/-- Literal free boundary cancellation, valid even when either canceled
side was paired to an interior side or to another part of the outside.
It is a genus-zero operation, not an assumed disk replacement. -/
def boundaryFold : PictureMap {x // OffPair a b x} :=
  (M.boundaryPinch_bigon hab hnext).remove

lemma boundaryFold_genusZero (hG : M.GenusZero) : (M.boundaryFold hab hnext).GenusZero :=
  (M.boundaryPinch_bigon hab hnext).remove_genusZero (M.boundaryPinch_genusZero hab hnext hG)

omit [Fintype D] in
lemma boundaryFold_respects (hM : M.Respects label start rev)
    (hc : label a = rev (label b)) :
    (M.boundaryFold hab hnext).Respects (label ∘ Subtype.val) start rev :=
  (M.boundaryPinch_bigon hab hnext).remove_respects (M.boundaryPinch_respects hab hnext hM hc) hc

omit [Fintype D] in
lemma boundaryFold_face (x : {x // OffPair a b x}) :
    (M.boundaryFold hab hnext).face x = erasePair M.face hab x := by
  apply Subtype.ext
  change M.face (swap b (M.face⁻¹ a) x.val) = bypassPair M.face a b x.val
  rw [bypassPair,bypass_away _ b x.val x.property.2,bypass_away M.face a x.val x.property.1]
  by_cases hx : M.face x.val = a
  · have hxr : x.val = M.face⁻¹ a := M.face.injective (by simpa only [Perm.inv_def,Equiv.apply_symm_apply] using hx)
    have hba : M.face b ≠ a := by
      intro h
      exact x.property.2 (M.face.injective (hx.trans h.symm))
    rw [ite_eq_left hx,hnext,ite_eq_left rfl,bypass_away M.face a b hab.symm,ite_eq_right hba,
      hxr,swap_apply_right]
  · have hxr : x.val ≠ M.face⁻¹ a := by intro h; apply hx; rw [h,Perm.inv_def,Equiv.apply_symm_apply]
    have hxb : M.face x.val ≠ b := by
      intro h
      exact x.property.1 (M.face.injective (h.trans hnext.symm))
    rw [swap_apply_of_ne_of_ne x.property.2 hxr,ite_eq_right hx,ite_eq_right hxb]

lemma boundaryFold_face_orbits (x y : {x // OffPair a b x}) :
    (M.boundaryFold hab hnext).face.SameCycle x y ↔ M.face.SameCycle x.val y.val := by
  have he : (M.boundaryFold hab hnext).face = erasePair M.face hab := by
    apply Equiv.ext
    exact M.boundaryFold_face hab hnext
  rw [he]
  exact erasePair_orbits M.face hab x y

omit [Fintype D] in
/-- No cell-side index on another face changes. This is the compatibility
needed to turn algebraic free reduction into an actual mapped disk picture. -/
lemma boundaryFold_other_face (x : {x // OffPair a b x})
    (hx : ¬ M.face.SameCycle a x.val) :
    ((M.boundaryFold hab hnext).face x).val = M.face x.val := by
  change M.face (swap b (M.face⁻¹ a) x.val) = M.face x.val
  apply congrArg M.face
  apply swap_apply_of_ne_of_ne x.property.2
  intro he
  apply hx
  rw [he]
  have hr : M.face.SameCycle (M.face⁻¹ a) a := by
    simpa only [Perm.inv_def,Equiv.apply_symm_apply] using
      (SameCycle.rfl (f := M.face) (x := M.face⁻¹ a)).apply_right
  exact hr.symm

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FrozenWalk
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]

/-- Additional literal boundary indexing for the cells which are not free
macro walks. No normalization property is packaged into this data. -/
structure FrozenTarget (T : WalkCellTarget S C W L V A) where
  next : Perm S
  reverse : Perm S
  reverse_eq : ∀ s, reverse s = T.opposite s
  reverse_sq : reverse * reverse = 1
  reverse_next : ∀ s, reverse (next s) = next⁻¹ (reverse s)
  opposite_cycle : ∀ s, ¬ next.SameCycle s (reverse s)
  opposite_weight : ∀ s, T.weight s + T.weight (reverse s) = 0

namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

abbrev FrozenDart := {x : P.Dart // T.free (T.kind (P.index x)) = false}

def frozenFace : Perm P.FrozenDart := P.pairing.face.subtypePerm (by
  intro x
  change T.free ((T.kind ∘ P.index) (P.pairing.face x)) = false ↔ _
  rw [P.kind]; rfl)

lemma frozenFace_val (x : P.FrozenDart) : (P.frozenFace x).val = P.pairing.face x.val := rfl

/-- Frozen source faces use one complete indexed side cycle, without wrapping.
This property is imposed on raw cellular face maps, not on their reducedness. -/
def FrozenMapped (B : FrozenTarget T) : Prop :=
  IndexedFaceMap P.frozenFace B.next (P.index ∘ Subtype.val)

/-- Retain every surviving step, without changing any surviving frozen face.
Unlike the stronger `Retains`, this permits cancellation of entire frozen
faces. Protected outside faces will be retained separately at that boundary. -/
structure Survives (Q : WalkPicture.{u} T) where
  map : Q.Dart → P.Dart
  injective : Function.Injective map
  index : ∀ x, Q.index x = P.index (map x)
  face : ∀ x, T.free (T.kind (Q.index x)) = false →
    map (Q.pairing.face x) = P.pairing.face (map x)

variable {P}
def Retains.survives {Q : WalkPicture.{u} T} (h : P.Retains Q) : P.Survives Q :=
  ⟨h.map,h.injective,h.index,h.face⟩

variable (P)
def Survives.refl : P.Survives P :=
  ⟨id,Function.injective_id,fun _ => rfl,fun _ _ => rfl⟩

def Survives.trans {Q R : WalkPicture.{u} T} (hPQ : P.Survives Q) (hQR : Q.Survives R) :
    P.Survives R := by
  refine ⟨hPQ.map ∘ hQR.map,hPQ.injective.comp hQR.injective,?_,?_⟩
  · intro x; exact (hQR.index x).trans (hPQ.index (hQR.map x))
  · intro x hx
    change hPQ.map (hQR.map (R.pairing.face x)) = _
    rw [hQR.face x hx]
    exact hPQ.face (hQR.map x) (by rw [← hQR.index]; exact hx)

lemma Survives.frozenMapped {Q : WalkPicture.{u} T} (h : P.Survives Q)
    (B : FrozenTarget T) (hm : P.FrozenMapped B) : Q.FrozenMapped B := by
  let j : Q.FrozenDart → P.FrozenDart := fun x =>
    ⟨h.map x.val,by rw [← h.index]; exact x.property⟩
  have hj : ∀ x, j (Q.frozenFace x) = P.frozenFace (j x) := by
    intro x; apply Subtype.ext; exact h.face x.val x.property
  constructor
  · intro x
    change Q.index (Q.pairing.face x.val) = B.next (Q.index x.val)
    rw [h.index,h.face x.val x.property,h.index x.val]
    exact hm.commute (j x)
  · intro x y hxy he
    apply Subtype.ext
    apply h.injective
    have hh := hm.injective (semiconj_perm_sameCycle hj hxy)
    apply congrArg Subtype.val (hh ?_)
    change P.index (h.map x.val) = P.index (h.map y.val)
    rw [← h.index,← h.index]
    exact he

lemma opposite_frozen {a b : P.Dart} (ha : T.free (T.kind (P.index a)) = false)
    (hop : P.index b = T.opposite (P.index a)) : T.free (T.kind (P.index b)) = false := by
  rw [hop,T.opposite_kind]; exact ha

/-- Opposite frozen indexed sides determine the COMPLETE opposite faces,
inside the ambient mixed free/frozen picture. -/
theorem frozen_opposite_faces (B : FrozenTarget T) (hm : P.FrozenMapped B)
    (a b : P.Dart) (ha : T.free (T.kind (P.index a)) = false)
    (hop : P.index b = T.opposite (P.index a)) :
    let a' : P.FrozenDart := ⟨a,ha⟩
    let I := {x : P.FrozenDart // P.frozenFace.SameCycle a' x}
    ∃ q : Perm I, ∃ v : I → P.Dart,
      PictureMap.OppositeFaces P.pairing.face q (fun x => x.val.val) v ∧
      v ⟨a',SameCycle.rfl⟩ = b ∧ ∀ x, P.index (v x) = T.opposite (P.index x.val.val) := by
  dsimp only
  let a' : P.FrozenDart := ⟨a,ha⟩
  let b' : P.FrozenDart := ⟨b,P.opposite_frozen ha hop⟩
  obtain ⟨q,v,hF,hb,hv⟩ := hm.opposite_faces B.reverse B.reverse_sq B.reverse_next
    B.opposite_cycle a' b' (by change P.index b = B.reverse (P.index a); rw [B.reverse_eq]; exact hop)
  refine ⟨q,fun x => (v x).val,?_,congrArg Subtype.val hb,?_⟩
  · refine ⟨Subtype.val_injective.comp Subtype.val_injective,
      Subtype.val_injective.comp hF.b_inj,?_,?_,?_,hF.cyclic⟩
    · intro x y he
      exact hF.disjoint x y (Subtype.ext he)
    · intro x
      exact congrArg Subtype.val (hF.a_face x)
    · intro x
      exact congrArg Subtype.val (hF.b_face x)
  · intro x
    exact (hv x).trans (B.reverse_eq _)

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end
end
end

