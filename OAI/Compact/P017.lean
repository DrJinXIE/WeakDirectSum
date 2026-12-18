module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import OAI.Compact.P009
public import OAI.Compact.P005
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import OAI.Compact.P007
public import Mathlib.Data.Fintype.EquivFin
public import Lemmata.FockCircuits.Core
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.Embedding
public import OAI.Compact.P004
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.CastCard
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Order.ConditionallyCompleteLattice.Group
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Fintype.Prod
public import OAI.Fused.B0104
public import OAI.Compact.P013
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.LinearAlgebra.Matrix.Rank
public import OAI.Compact.P012
public import Mathlib.Logic.Equiv.Set

@[expose] public section

-- ORIGINAL MODULE OAI.Computability.VPVNP.CircuitGrammarSpan
section


/-!
# Eliminating same-degree dependencies in a circuit

For degrees at least two, every homogeneous piece of a gate lies in the linear span
of products of two positive-degree pieces of circuit nodes. Constants, additions,
subtractions and degree-zero factors can thus be absorbed into the scalar labels
of the graded grammar in Section 8.1 of *VP and VNP differ over every field*.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {R V H : Type*} [CommRing R] {n : ℕ}

private theorem positive_component_C (a : R) {k : ℕ} (hk : k ≠ 0) :
    homogeneousComponent k (C a : MvPolynomial V R) = 0 := by
  simp [homogeneousComponent_of_mem (isHomogeneous_C V a), hk]

/-- The start state, all variable inputs and one state per binary gate. -/
abbrev Circuit.GrammarSlots (V : Type*) (n : ℕ) := Option (V ⊕ Fin n)

/-- Read the polynomial at a grammar slot, returning the circuit output at the start slot, `X
v` at a variable slot, or the computed gate polynomial at a gate slot. -/
noncomputable def Circuit.slotPolynomial (c : Circuit R V n) :
    Circuit.GrammarSlots V n → MvPolynomial V R
  | none => c.polynomial
  | some (.inl v) => X v
  | some (.inr j) => c.program.run C X j

private theorem Ref.read_mem_or_constant {p : Program R V n} (r : Ref R V n)
    (v : H → MvPolynomial V R) (hX : ∀ a, X a ∈ Set.range v)
    (hp : ∀ j, p.run C X j ∈ Set.range v) :
    r.read C X (p.run C X) ∈ Set.range v ∨ ∃ a, r.read C X (p.run C X) = C a := by
  cases r with
  | const a => exact Or.inr ⟨a, rfl⟩
  | var x => exact Or.inl (hX x)
  | gate j => exact Or.inl (hp j)

private theorem Ref.component_mem {p : Program R V n} (r : Ref R V n)
    (M : Submodule R (MvPolynomial V R)) {d : ℕ} (hd : 1 < d)
    (hp : ∀ j, homogeneousComponent d (p.run C X j) ∈ M) :
    homogeneousComponent d (r.read C X (p.run C X)) ∈ M := by
  cases r with
  | const a => simp [Ref.read, positive_component_C a (by omega : d ≠ 0)]
  | var x =>
    rw [Ref.read, homogeneousComponent_of_mem (isHomogeneous_X R x)]
    split
    · omega
    · exact M.zero_mem
  | gate j => exact hp j

private theorem component_product_mem {d : ℕ} (p q : MvPolynomial V R)
    (M : Submodule R (MvPolynomial V R)) (v : H → MvPolynomial V R)
    (hp : homogeneousComponent d p ∈ M) (hq : homogeneousComponent d q ∈ M)
    (hpv : p ∈ Set.range v ∨ ∃ a, p = C a) (hqv : q ∈ Set.range v ∨ ∃ a, q = C a)
    (hprod : ∀ i j a b, 0 < a → 0 < b → a + b = d →
      homogeneousComponent a (v i) * homogeneousComponent b (v j) ∈ M) :
    homogeneousComponent d (p * q) ∈ M := by
  rw [homogeneousComponent_mul]
  apply M.sum_mem
  rintro ⟨a, b⟩ hab
  have hab' : a + b = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  by_cases ha : a = 0
  · subst a
    simp only [zero_add] at hab'
    subst b
    simpa only [homogeneousComponent_zero, smul_eq_C_mul] using M.smul_mem (p.coeff 0) hq
  by_cases hb : b = 0
  · subst b
    simp only [add_zero] at hab'
    subst a
    simpa only [homogeneousComponent_zero, smul_eq_C_mul, mul_comm] using M.smul_mem (q.coeff 0) hp
  rcases hpv with ⟨i, rfl⟩ | ⟨x, rfl⟩
  · rcases hqv with ⟨j, rfl⟩ | ⟨y, rfl⟩
    · exact hprod i j a b (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) hab'
    · simp [positive_component_C y hb]
  · simp [positive_component_C x ha]

private theorem Program.components_mem (p : Program R V n) (M : Submodule R (MvPolynomial V R))
    (v : H → MvPolynomial V R) {d : ℕ} (hd : 1 < d) (hX : ∀ a, X a ∈ Set.range v)
    (hprod : ∀ i j a b, 0 < a → 0 < b → a + b = d →
      homogeneousComponent a (v i) * homogeneousComponent b (v j) ∈ M)
    (hp : ∀ j, p.run C X j ∈ Set.range v) :
    ∀ j, homogeneousComponent d (p.run C X j) ∈ M := by
  induction p with
  | nil => exact fun j ↦ j.elim0
  | snoc p op a b ih =>
    have hprev : ∀ j, p.run C X j ∈ Set.range v := fun j ↦
      by simpa only [Program.run, Fin.lastCases_castSucc] using hp j.castSucc
    have ha := a.component_mem M hd (ih hprev)
    have hb := b.component_mem M hd (ih hprev)
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Program.run, Fin.lastCases_last]
      cases op with
      | add => simpa only [BinOp.apply, map_add] using M.add_mem ha hb
      | sub => simpa only [BinOp.apply, map_sub] using M.sub_mem ha hb
      | mul =>
        exact component_product_mem _ _ M v ha hb (a.read_mem_or_constant v hX hprev)
          (b.read_mem_or_constant v hX hprev) hprod
    · simpa only [Program.run, Fin.lastCases_castSucc] using ih hprev i

/-- Every graded state of degree above one is in the span of lower-degree productions,
using the specified slots for this very circuit, including its output slot. -/
theorem Circuit.slot_component_mem (c : Circuit R V n) {d : ℕ} (hd : 1 < d)
    (M : Submodule R (MvPolynomial V R))
    (hprod : ∀ i j a b, 0 < a → 0 < b → a + b = d →
      homogeneousComponent a (c.slotPolynomial i) * homogeneousComponent b (c.slotPolynomial j)
        ∈ M) :
    ∀ h, homogeneousComponent d (c.slotPolynomial h) ∈ M := by
  have hX : ∀ a, X a ∈ Set.range c.slotPolynomial := fun a ↦ ⟨some (.inl a), rfl⟩
  have hp : ∀ j, c.program.run C X j ∈ Set.range c.slotPolynomial :=
    fun j ↦ ⟨some (.inr j), rfl⟩
  have hgate := c.program.components_mem M c.slotPolynomial hd hX hprod hp
  rintro (_ | (a | j))
  · exact c.output.component_mem M hd hgate
  · exact (Ref.var a : Ref R V n).component_mem M hd hgate
  · exact hgate j

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.HCForwardSpanning
section


/-! The assignment traversal connects all track and clause vertices in one directed cycle. -/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open Equiv.Perm

variable {k h c : ℕ} (occ : Fin h → Fin k × Fin c × Bool) (x : Fin k → Bool) (hx : Exact occ x)

private theorem same_of_step {a b : Vertex k h c} (e : nextVertex occ x hx a = b) :
    (cycleOfAssignment occ x hx).SameCycle a b := by
  change cycleOfAssignment occ x hx a = b at e
  rw [← e]
  exact (SameCycle.refl _ _).apply_right

theorem cycleOfAssignment_buffers (i : Fin k) (j : Fin (h+1)) :
    (cycleOfAssignment occ x hx).SameCycle (prevPort i j) (.buffer i j) ∧
      (cycleOfAssignment occ x hx).SameCycle (.buffer i j) (nextPort i j) := by
  cases hi : x i with
  | false =>
    refine ⟨(same_of_step occ x hx ?_).symm,
      (same_of_step occ x hx (nextVertex_nextPort occ x hx hi j)).symm⟩
    simp [nextVertex, hi]
  | true =>
    refine ⟨same_of_step occ x hx (nextVertex_prevPort occ x hx hi j), same_of_step occ x hx ?_⟩
    simp [nextVertex, hi]

theorem cycleOfAssignment_slots (i : Fin k) (j : Fin h) :
    (cycleOfAssignment occ x hx).SameCycle (.port i j false) (.port i j true) := by
  have cross : (cycleOfAssignment occ x hx).SameCycle (.port i j (!x i)) (.port i j (x i)) := by
    by_cases ha : (occ j).1 = i ∧ (occ j).2.2 = x i
    · have hin : nextVertex occ x hx (.port i j (!x i)) = .clause (occ j).2.1 := by
        rw [nextVertex_ingress, ite_eq_left ha]
      exact (same_of_step occ x hx hin).trans (same_of_step occ x hx (nextVertex_clause_of_active occ x hx ha))
    · exact same_of_step occ x hx (by rw [nextVertex_ingress, ite_eq_right ha])
  cases hi : x i
  · simpa [hi] using cross.symm
  · simpa [hi] using cross

theorem cycleOfAssignment_enter (i : Fin k) :
    ∃ b, (cycleOfAssignment occ x hx).SameCycle (.sep i) (.endpoint i b) :=
  ⟨!x i, same_of_step occ x hx rfl⟩

theorem cycleOfAssignment_exit (i : Fin k) :
    ∃ b, (cycleOfAssignment occ x hx).SameCycle (.endpoint i b) (.sep (finRotate k i)) :=
  ⟨x i, same_of_step occ x hx (by simp [nextVertex])⟩

theorem cycleOfAssignment_clauses (a : Fin c) :
    ∃ i j b, (cycleOfAssignment occ x hx).SameCycle (.port i j b) (.clause a) := by
  let j := chosen occ x hx a
  have hc := chosen_spec occ x hx a
  refine ⟨(occ j).1, j, !x (occ j).1, same_of_step occ x hx ?_⟩
  rw [nextVertex_ingress, ite_eq_left ⟨rfl, hc.2.symm⟩, hc.1]

/-- Every exact-one assignment yields a spanning directed cycle using allowed arcs. -/
theorem cycleOfAssignment_spanning (hk : 0 < k) :
    (cycleOfAssignment occ x hx).IsCycleOn Set.univ :=
  isCycleOn_of_track_connections _ hk (cycleOfAssignment_buffers occ x hx)
    (cycleOfAssignment_slots occ x hx) (cycleOfAssignment_enter occ x hx)
    (cycleOfAssignment_exit occ x hx) (cycleOfAssignment_clauses occ x hx)

end HCGadget

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.TableCompiler
section


/-!
# Deterministic finite controls as literal transition tables

A control reads the head of the first tape and either halts or moves that head.
The compiled two-tape table preserves both tapes' symbols and the second head's
position. The ordering of the running states puts the given start state first.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TableCompiler

open UniversalMachine

/-- A deterministic read-only control action that halts with an acceptance bit or enters
another state with a specified motion of the first tape head. -/
inductive Step (Q : Type*) where
  | halt (accept : Bool)
  | move (next : Q) (dir : Fin 3)

variable {Q : Type*} [Fintype Q]

theorem card_pos (start : Q) : 0 < Fintype.card Q :=
  Fintype.card_pos_iff.mpr ⟨start⟩

noncomputable def numbering (start : Q) : Q ≃ Fin (Fintype.card Q) :=
  (Fintype.equivFin Q).trans (Equiv.swap (Fintype.equivFin Q start) ⟨0, card_pos start⟩)

private theorem numbering_start (start : Q) : (numbering start start).val = 0 := by
  simp [numbering]

noncomputable def stateNumber (start q : Q) : Fin (Fintype.card Q + 2) :=
  ⟨(numbering start q).val + 2, Nat.add_lt_add_right (numbering start q).isLt 2⟩

noncomputable def instruction (start : Q) (s : Step Q) (first second : Symbol) :
    Instruction (Fintype.card Q) :=
  match s with
  | .halt accept => ⟨⟨if accept then 1 else 0, by split <;> omega⟩, first, 0, second, 0⟩
  | .move next dir => ⟨stateNumber start next, first, dir, second, 0⟩

def rowState (i : Fin (Fintype.card Q * 9)) : Fin (Fintype.card Q) :=
  ⟨i.val / 9, by omega⟩

def rowFirst {m : ℕ} (i : Fin (m * 9)) : Symbol := ⟨i.val % 9 / 3, by omega⟩
def rowSecond {m : ℕ} (i : Fin (m * 9)) : Symbol := ⟨i.val % 3, by omega⟩

noncomputable def row (start : Q) (f : Q → Symbol → Step Q)
    (i : Fin (Fintype.card Q * 9)) : Branches (Fintype.card Q) :=
  .one (instruction start (f ((numbering start).symm (rowState i)) (rowFirst i))
    (rowFirst i) (rowSecond i))

/-- The nine rows per running state, in the order used by the literal machine. -/
noncomputable abbrev compile (start : Q) (f : Q → Symbol → Step Q) : UniversalMachine.Program :=
  ⟨Fintype.card Q, List.ofFn (row start f), List.length_ofFn⟩

/-- Running configuration corresponding to a finite control state. -/
noncomputable def running (start q : Q) (tape work : Turing.Tape Symbol) : Config (Fintype.card Q) :=
  ⟨stateNumber start q, tape, work⟩

/-- Motion of the read-only head, with the literal codes stay, left, right. -/
def moveTape (tape : Turing.Tape Symbol) (dir : Fin 3) : Turing.Tape Symbol :=
  match dir.val with
  | 0 => tape
  | 1 => tape.move .left
  | _ => tape.move .right

theorem initial_eq_running (start : Q) (f : Q → Symbol → Step Q) (input : Word) :
    initial (compile start f) input =
      running start start (Turing.Tape.mk₁ (input.map fun b => if b then 2 else 1))
        (Turing.Tape.mk₁ []) := by
  unfold initial running
  congr 1
  apply Fin.ext
  simp [compile, (card_pos start).ne', stateNumber, numbering_start]

private theorem lookup (start : Q) (f : Q → Symbol → Step Q) (q : Q)
    (tape work : Turing.Tape Symbol) :
    branches (compile start f) (running start q tape work) =
      .one (instruction start (f q tape.head) tape.head work.head) := by
  let j := (numbering start q).val * 9 + tape.head.val * 3 + work.head.val
  have hj : j < Fintype.card Q * 9 := by
    have := (numbering start q).isLt
    have := tape.head.isLt
    have := work.head.isLt
    dsimp [j]
    omega
  let i : Fin (Fintype.card Q * 9) := ⟨j, hj⟩
  have hs : rowState i = numbering start q := by
    apply Fin.ext
    change j / 9 = _
    have := tape.head.isLt
    have := work.head.isLt
    dsimp [j]
    omega
  have hfirst : rowFirst i = tape.head := by
    apply Fin.ext
    change j % 9 / 3 = _
    have := tape.head.isLt
    have := work.head.isLt
    dsimp [j]
    omega
  have hsecond : rowSecond i = work.head := by
    apply Fin.ext
    change j % 3 = _
    have := work.head.isLt
    dsimp [j]
    omega
  have hrow : row start f i = .one (instruction start (f q tape.head) tape.head work.head) := by
    simp [row, hs, hfirst, hsecond]
  unfold branches compile running stateNumber
  simp only [Nat.add_sub_cancel]
  change (List.ofFn (row start f))[j]?.getD .stop = _
  rw [List.getElem?_eq_getElem (by simpa using hj)]
  simpa only [Option.getD_some, List.getElem_ofFn] using hrow

theorem paths_running_succ (start : Q) (f : Q → Symbol → Step Q) (q : Q)
    (tape work : Turing.Tape Symbol) (fuel : ℕ) :
    paths (compile start f) (fuel + 1) (running start q tape work) =
      match f q tape.head with
      | .halt b => if b then 1 else 0
      | .move next dir => paths (compile start f) fuel (running start next (moveTape tape dir) work) := by
  have h1 : (running start q tape work).state.val ≠ 1 := by
    change (numbering start q).val + 2 ≠ 1
    omega
  have h0 : (running start q tape work).state.val ≠ 0 := by
    change (numbering start q).val + 2 ≠ 0
    omega
  rw [paths]
  simp only [ite_eq_right h1, ite_eq_right h0, lookup]
  cases f q tape.head with
  | halt b =>
    cases b
    · exact paths_reject _ _ rfl _
    · exact paths_accept _ _ rfl _
  | move next dir =>
    congr 1

end TableCompiler

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.ExteriorLevels
section


/-!
# Finite exterior levels for wire relocation

The two summands in Appendix A.2 factor through the neighboring exterior
levels. The restricted creation and contraction matrices retain the integral
anticommutation identity in their ordered subset bases.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.ExteriorLevels

open Lemmata.FockCircuits

/-- The coordinate indices for the degree-`b` exterior power on `Q` generators. -/
def Level (Q b : ℕ) := {s : Finset (Fin Q) // s.card = b}

instance (Q b : ℕ) : DecidableEq (Level Q b) :=
  inferInstanceAs (DecidableEq {s : Finset (Fin Q) // s.card = b})

instance (Q b : ℕ) : Fintype (Level Q b) :=
  inferInstanceAs (Fintype {s : Finset (Fin Q) // s.card = b})

@[simp] theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  calc
    Fintype.card (Level Q b) = Fintype.card {s : Finset (Fin Q) // s.card = b} :=
      Fintype.card_congr (Equiv.refl _)
    _ = Q.choose b := by
      simpa only [Fintype.card_fin] using Fintype.card_finset_len (α := Fin Q) b

/-- Realize bounded generator indices as natural-number indices. -/
def indexSet {Q b : ℕ} (s : Level Q b) : Finset ℕ := s.val.map Fin.valEmbedding

@[simp] theorem card_indexSet {Q b : ℕ} (s : Level Q b) : (indexSet s).card = b :=
  (Finset.card_map _).trans s.property

@[simp] theorem mem_indexSet {Q b : ℕ} (s : Level Q b) (i : Fin Q) :
    i.val ∈ indexSet s ↔ i ∈ s.val :=
  Finset.mem_map' _

theorem lt_of_mem_indexSet {Q b i : ℕ} (s : Level Q b) (hi : i ∈ indexSet s) : i < Q := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  exact j.isLt

theorem indexSet_injective {Q b : ℕ} : Function.Injective (@indexSet Q b) := by
  intro s t h
  exact Subtype.ext (Finset.map_injective Fin.valEmbedding h)

variable (R : Type*) [CommRing R]

/-- Rectangular matrix of an exterior operator between two finite levels. -/
noncomputable def entry {Q a b : ℕ} (f : Fock R →ₗ[R] Fock R)
    (β : Level Q b) (α : Level Q a) : R :=
  (Fock.basis R).repr (f (Fock.basis R (indexSet α))) (indexSet β)

private theorem level_expansion {Q b : ℕ} (x : Fock R)
    (hx : x = 0 ∨ ∃ (γ : Level Q b) (c : R), x = c • Fock.basis R (indexSet γ)) :
    ∑ γ : Level Q b, (Fock.basis R).repr x (indexSet γ) • Fock.basis R (indexSet γ) = x := by
  classical
  rcases hx with rfl | ⟨δ, c, rfl⟩
  · simp
  · rw [Finset.sum_eq_single δ]
    · simp
    · intro γ _ hγ
      simp [Ne.symm (indexSet_injective.ne hγ)]
    · simp

private theorem create_level {Q b : ℕ} (i : Fin Q) (α : Level Q b) :
    Fock.create R i (Fock.basis R (indexSet α)) = 0 ∨
      ∃ (γ : Level Q (b+1)) (c : R),
        Fock.create R i (Fock.basis R (indexSet α)) = c • Fock.basis R (indexSet γ) := by
  classical
  by_cases hi : i ∈ α.val
  · exact Or.inl (Fock.create_basis_of_mem R ((mem_indexSet α i).2 hi))
  · obtain ⟨ε, hε⟩ := Fock.create_basis_of_not_mem R (i := i.val) ((mem_indexSet α i).not.mpr hi)
    let γ : Level Q (b+1) := ⟨insert i α.val, by rw [Finset.card_insert_of_notMem hi, α.property]⟩
    have hγ : indexSet γ = insert i.val (indexSet α) := Finset.map_insert Fin.valEmbedding _ _
    exact Or.inr ⟨γ, (ε.val : R), by rw [hγ, hε, Units.smul_def, Int.cast_smul_eq_zsmul]⟩

private theorem contract_level {Q b : ℕ} (i : Fin Q) (α : Level Q b) :
    Fock.contract R i (Fock.basis R (indexSet α)) = 0 ∨
      ∃ (γ : Level Q (b-1)) (c : R),
        Fock.contract R i (Fock.basis R (indexSet α)) = c • Fock.basis R (indexSet γ) := by
  classical
  by_cases hi : i ∈ α.val
  · obtain ⟨ε, hε⟩ := Fock.contract_basis_of_mem R ((mem_indexSet α i).2 hi)
    let γ : Level Q (b-1) := ⟨α.val.erase i, by rw [Finset.card_erase_of_mem hi, α.property]⟩
    have hγ : indexSet γ = (indexSet α).erase i.val := by
      exact Finset.map_erase Fin.valEmbedding α.val i
    exact Or.inr ⟨γ, (ε.val : R), by rw [hγ, hε, Units.smul_def, Int.cast_smul_eq_zsmul]⟩
  · exact Or.inl (Fock.contract_basis_of_not_mem R ((mem_indexSet α i).not.mpr hi))

private theorem entry_comp {Q a b c : ℕ} (f g : Fock R →ₗ[R] Fock R)
    (β : Level Q c) (α : Level Q a)
    (hg : g (Fock.basis R (indexSet α)) = 0 ∨
      ∃ (γ : Level Q b) (r : R), g (Fock.basis R (indexSet α)) = r • Fock.basis R (indexSet γ)) :
    ∑ γ : Level Q b, entry R f β γ * entry R g γ α =
      entry R (f.comp g) β α := by
  let ev := ((Fock.basis R).coord (indexSet β)).comp f
  have hx := congrArg ev (level_expansion R _ hg)
  simp only [map_sum, map_smul, smul_eq_mul] at hx
  simpa only [entry, ev, LinearMap.comp_apply, Module.Basis.coord_apply, mul_comm] using hx

/-- Equation (A.1) in the bounded subset basis. The two intermediate sums
have `Q.choose (b+1)` and `Q.choose (b-1)` terms, respectively. -/
theorem matrix_car {Q b : ℕ} (i j : Fin Q) (β α : Level Q b) :
    (∑ γ : Level Q (b+1), entry R (Fock.contract R j) β γ * entry R (Fock.create R i) γ α) +
    (∑ γ : Level Q (b-1), entry R (Fock.create R i) β γ * entry R (Fock.contract R j) γ α) =
      if i = j ∧ β = α then 1 else 0 := by
  classical
  rw [entry_comp R _ _ _ _ (create_level R i α), entry_comp R _ _ _ _ (contract_level R j α)]
  have h := congrArg ((Fock.basis R).coord (indexSet β))
    (Fock.contract_create_add_create_contract R j i (Fock.basis R (indexSet α)))
  simp only [map_add, Module.Basis.coord_apply] at h
  unfold entry
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h]
  by_cases hij : i = j
  · subst j
    simp [Finsupp.single_apply, indexSet_injective.eq_iff, eq_comm]
  · simp [Ne.symm (Fin.val_injective.ne hij), hij]

/-- A single pair of integer matrix families gives (A.1) after base change
to any commutative ring, including fields of characteristic two. -/
theorem int_matrix_car {Q b : ℕ} (i j : Fin Q) (β α : Level Q b) :
    (∑ γ : Level Q (b+1), (entry ℤ (Fock.contract ℤ j) β γ : R) *
      (entry ℤ (Fock.create ℤ i) γ α : R)) +
    (∑ γ : Level Q (b-1), (entry ℤ (Fock.create ℤ i) β γ : R) *
      (entry ℤ (Fock.contract ℤ j) γ α : R)) =
      if i = j ∧ β = α then 1 else 0 := by
  have h := congrArg (Int.castRingHom R) (matrix_car ℤ i j β α)
  simpa only [map_add, map_sum, map_mul, apply_ite, map_one, map_zero, Int.coe_castRingHom] using h

/-- Contracting the old marked index against the two orders in (A.1) gives
the original coefficient at the new index times the identity wire. -/
theorem matrix_car_apply {Q b : ℕ} (T : Fin Q → R) (i : Fin Q) (β α : Level Q b) :
    (∑ j, T j * ∑ γ : Level Q (b+1),
      entry R (Fock.contract R j) β γ * entry R (Fock.create R i) γ α) +
    (∑ j, T j * ∑ γ : Level Q (b-1),
      entry R (Fock.create R i) β γ * entry R (Fock.contract R j) γ α) =
      if β = α then T i else 0 := by
  rw [← Finset.sum_add_distrib]
  simp_rw [← mul_add, matrix_car]
  by_cases h : β = α <;> simp [h]

end WireTensor.ExteriorLevels

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.CircuitGrammar
section


/-!
# Graded parse labels for exact circuits

An exact circuit determines one assignment of the labels of the grammar of Section 8.1
of *VP and VNP differ over every field*. This assignment works simultaneously for all
homogeneous pieces up to the prescribed cutoff and for all gate, variable and output
states. It allows arbitrary field constants and does not require homogeneous intermediate
gate computations.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial ParseGrammar

variable {R V H : Type*} [CommRing R] [Fintype V] [Fintype H] {n D : ℕ}

omit [Fintype V] in
private theorem Circuit.exists_production_labels (c : Circuit R V n)
    (state : H → Circuit.GrammarSlots V n) (surj : Function.Surjective state)
    (d : Fin D) (h : H) (hd : d.val ≠ 0) :
    ∃ w : Fin d.val → H → H → R, homogeneousComponent (d.val + 1) (c.slotPolynomial (state h)) =
      ∑ b, ∑ i, ∑ j, C (w b i j) *
        homogeneousComponent ((leftDegree d b).val + 1) (c.slotPolynomial (state i)) *
        homogeneousComponent ((rightDegree d b).val + 1) (c.slotPolynomial (state j)) := by
  classical
  let prod (s : Fin d.val × H × H) : MvPolynomial V R :=
    homogeneousComponent ((leftDegree d s.1).val + 1) (c.slotPolynomial (state s.2.1)) *
    homogeneousComponent ((rightDegree d s.1).val + 1) (c.slotPolynomial (state s.2.2))
  have hmem : homogeneousComponent (d.val + 1) (c.slotPolynomial (state h)) ∈
      Submodule.span R (Set.range prod) := by
    apply c.slot_component_mem (by omega)
    intro i j a b ha hb hab
    obtain ⟨i', rfl⟩ := surj i
    obtain ⟨j', rfl⟩ := surj j
    let split : Fin d.val := ⟨a - 1, by omega⟩
    have hl : (leftDegree d split).val + 1 = a := by change a - 1 + 1 = a; omega
    have hr : (rightDegree d split).val + 1 = b := by
      have htotal := split_degrees d split
      omega
    rw [← hl, ← hr]
    exact Submodule.subset_span (Set.mem_range_self (split, i', j') : prod _ ∈ _)
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hmem
  refine ⟨fun b i j ↦ w (b, i, j), ?_⟩
  simpa only [Fintype.sum_prod_type, prod, smul_eq_C_mul, mul_assoc] using hw.symm

/-- A single assignment of the scalar labels represents the given circuit at every
state and every degree up to `D`. The state list can contain extra copies of any slot. -/
theorem Circuit.exists_parseGrammar_on (c : Circuit R V n) (D : ℕ)
    (state : H → Circuit.GrammarSlots V n) (surj : Function.Surjective state) :
    ∃ G : ParseGrammar R V H D, ∀ d h,
      G.eval d h = homogeneousComponent (d.val + 1) (c.slotPolynomial (state h)) := by
  classical
  let binary (d : Fin D) (h : H) : Fin d.val → H → H → R :=
    if hd : d.val ≠ 0 then (c.exists_production_labels state surj d h hd).choose
    else fun _ _ _ ↦ 0
  let G : ParseGrammar R V H D :=
    ⟨fun h v ↦ (c.slotPolynomial (state h)).coeff (Finsupp.single v 1), binary⟩
  refine ⟨G, G.eval_eq_of_recurrence _ ?_ ?_⟩
  · intro d h hd
    simpa only [hd, zero_add] using homogeneousComponent_one_eq_sum (c.slotPolynomial (state h))
  · intro d h hd
    simpa only [G, binary, dite_eq_left hd] using
      (c.exists_production_labels state surj d h hd).choose_spec

/-- The start state computes the requested piece of the exact output polynomial. -/
theorem Circuit.exists_parseGrammar (c : Circuit R V n) (D : ℕ) :
    ∃ G : ParseGrammar R V (Circuit.GrammarSlots V n) D, ∀ d,
      G.eval d none = homogeneousComponent (d.val + 1) c.polynomial := by
  obtain ⟨G, hG⟩ := c.exists_parseGrammar_on D id Function.surjective_id
  exact ⟨G, fun d ↦ hG d none⟩

/-- The state count is one plus the number of variables and binary gates. -/
theorem Circuit.card_grammarSlots (V : Type*) [Fintype V] (n : ℕ) :
    Fintype.card (Circuit.GrammarSlots V n) = Fintype.card V + n + 1 := by
  simp [GrammarSlots]

/-- The prescribed rectangular table can be padded to any sufficiently large width.
The start slot is number zero (number one in the paper). -/
theorem Circuit.exists_parseGrammar_fin (c : Circuit R V n) (D S : ℕ)
    (hS : Fintype.card V + n + 1 ≤ S) :
    ∃ G : ParseGrammar R V (Fin S) D, ∀ d,
      G.eval d ⟨0, by omega⟩ = homogeneousComponent (d.val + 1) c.polynomial := by
  classical
  obtain ⟨e⟩ : Nonempty (Circuit.GrammarSlots V n ↪ Fin S) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [card_grammarSlots, Fintype.card_fin])
  let start : Fin S := ⟨0, by omega⟩
  let switch := Equiv.swap (e none) start
  let state : Fin S → Circuit.GrammarSlots V n := Function.invFun e ∘ switch
  have hs : Function.Surjective state :=
    (Function.leftInverse_invFun e.injective).surjective.comp switch.surjective
  obtain ⟨G, hG⟩ := c.exists_parseGrammar_on D state hs
  have hstart : state start = none := by
    simp only [state, switch, Function.comp_apply, Equiv.swap_apply_right]
    exact Function.leftInverse_invFun e.injective none
  exact ⟨G, fun d ↦ by simpa only [hstart, slotPolynomial] using hG d start⟩

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.AdviceCircuitCompiler
section


/-!
# Translating coefficient verifiers to bit-stack interpreter advice

The initial valuation stack holds zero, one, the query word, and the candidate
witness, in that order. A gate pushes its result, so a reference to an earlier
gate is addressed from the newest gate backwards. Two final NOT instructions
copy the designated output to the top, including for circuits with no gates.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace AdviceCircuit

variable {u w n : ℕ}

/-- Initial valuation in stack order, with false and true followed by the query bits and the
candidate witness bits. -/
def inputs (x : Fin u → Bool) (bits : Fin w → Bool) : List Bool :=
  false :: true :: (List.ofFn x ++ List.ofFn bits)

def valuation (x : Fin u → Bool) (bits : Fin w → Bool) (gates : Fin n → Bool) :
    List Bool := (List.ofFn gates).reverse ++ inputs x bits

/-- Address in the valuation stack after `n` instructions. -/
def address : Ref Bool (Fin u ⊕ Fin w) n → ℕ
  | .const b => n + b.toNat
  | .var (.inl i) => n + 2 + i.val
  | .var (.inr j) => n + 2 + u + j.val
  | .gate i => n - 1 - i.val

private theorem address_lt (r : Ref Bool (Fin u ⊕ Fin w) n) :
    address r < n + 2 + u + w := by
  cases r with
  | var i => cases i with
    | inl i => dsimp [address]; have := i.isLt; omega
    | inr i => dsimp [address]; have := i.isLt; omega
  | const b => cases b <;> simp [address] <;> omega
  | gate i => dsimp [address]; omega

private theorem read_address (x : Fin u → Bool) (bits : Fin w → Bool) (g : Fin n → Bool)
    (r : Ref Bool (Fin u ⊕ Fin w) n) :
    (valuation x bits g)[address r]? = some (r.read id (Sum.elim x bits) g) := by
  cases r with
  | const b =>
    cases b <;> simp [valuation, address, inputs, Ref.read]
  | var z =>
    cases z with
    | inl i =>
      simp only [valuation, address, Ref.read, Sum.elim_inl]
      rw [show n + 2 + i.val = n + (i.val + 1 + 1) by omega,
        List.getElem?_append_right (by simp)]
      simp [inputs, List.getElem?_append, i.isLt]
    | inr j =>
      simp only [valuation, address, Ref.read, Sum.elim_inr]
      rw [show n + 2 + u + j.val = n + (u + j.val + 1 + 1) by omega,
        List.getElem?_append_right (by simp)]
      simp [inputs]
  | gate i =>
    have hi : n-1-i.val < n := by have := i.isLt; omega
    have hr : n-1-(n-1-i.val) = i.val := by have := i.isLt; omega
    simp [valuation, address, List.getElem?_append, hi, hr, Ref.read]

def emit : BooleanTranscript.Gate (Fin u ⊕ Fin w) n → Instruction
  | .not a => .not (address a)
  | .and a b => .and (address a) (address b)

private theorem emit_value (x : Fin u → Bool) (bits : Fin w → Bool) (g : Fin n → Bool)
    (a : BooleanTranscript.Gate (Fin u ⊕ Fin w) n) :
    (emit a).value (valuation x bits g) = some (a.eval (Sum.elim x bits) g) := by
  cases a <;> simp [emit, Instruction.value, read_address, BooleanTranscript.Gate.eval]

/-- Compile the gates of a Boolean transcript program into unary-address instructions in gate
order. -/
def instructions : {n : ℕ} → BooleanTranscript.Program (Fin u ⊕ Fin w) n → List Instruction
  | _, .nil => []
  | _, .snoc p g => instructions p ++ [emit g]

private theorem valuation_snoc (x : Fin u → Bool) (bits : Fin w → Bool) (g : Fin n → Bool) (b : Bool) :
    valuation x bits (Fin.snoc g b) = b :: valuation x bits g := by
  simp only [valuation, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append,
    List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]

theorem instructions_run (p : BooleanTranscript.Program (Fin u ⊕ Fin w) n)
    (x : Fin u → Bool) (bits : Fin w → Bool) :
    run (instructions p) (inputs x bits) = some (valuation x bits (p.run (Sum.elim x bits))) := by
  induction p with
  | nil => simp [instructions, valuation]
  | snoc p g ih =>
    simp only [instructions, run_append, ih, Option.bind_some, BooleanTranscript.Program.run,
      valuation_snoc]
    exact run_cons (emit_value x bits _ g)

/-- Compile all gates and copy the designated output to the top. -/
def compile (c : BooleanTranscript.Circuit (Fin u ⊕ Fin w) n) : List Instruction :=
  instructions c.program ++ [.not (address c.output), .not 0]

theorem compile_run (c : BooleanTranscript.Circuit (Fin u ⊕ Fin w) n)
    (x : Fin u → Bool) (bits : Fin w → Bool) :
    ∃ tail, run (compile c) (inputs x bits) = some (c.eval (Sum.elim x bits) :: tail) := by
  let g := c.program.run (Sum.elim x bits)
  let b := c.eval (Sum.elim x bits)
  have first : (Instruction.not (address c.output)).value (valuation x bits g) = some (!b) := by
    simp [Instruction.value, read_address, b, g, BooleanTranscript.Circuit.eval]
  have second : (Instruction.not 0).value ((!b) :: valuation x bits g) = some b := by simp [Instruction.value]
  refine ⟨(!b) :: valuation x bits g, ?_⟩
  rw [compile, run_append, instructions_run, Option.bind_some, run_cons first, run_cons second, run_nil]

@[simp] theorem instructions_length (p : BooleanTranscript.Program (Fin u ⊕ Fin w) n) :
    (instructions p).length = n := by induction p <;> simp_all [instructions]

@[simp] theorem compile_length (c : BooleanTranscript.Circuit (Fin u ⊕ Fin w) n) :
    (compile c).length = n + 2 := by simp [compile]

private theorem emit_length (a : BooleanTranscript.Gate (Fin u ⊕ Fin w) n) :
    (emit a).encode.length ≤ 2*(n+u+w+2)+3 := by
  cases a with
  | not r => have := address_lt r; simp [emit, Instruction.encode, unary]; omega
  | and r s => have := address_lt r; have := address_lt s; simp [emit, Instruction.encode, unary]; omega

private theorem instructions_size (p : BooleanTranscript.Program (Fin u ⊕ Fin w) n) :
    (encode (instructions p)).length ≤ n*(2*(n+u+w+2)+3) := by
  induction p with
  | nil => simp [encode, instructions]
  | @snoc n p g ih =>
    have hs := emit_length g
    have hm := Nat.mul_le_mul_left n (show 2*(n+u+w+2)+3 ≤ 2*(n+1+u+w+2)+3 by omega)
    simp only [instructions, encode, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append]
    change (encode (instructions p)).length + (emit g).encode.length ≤ (n+1)*(2*(n+1+u+w+2)+3)
    rw [Nat.succ_mul]
    omega

/-- Unary addresses make the bit length quadratic in the combined input and gate bound. -/
theorem compile_size (c : BooleanTranscript.Circuit (Fin u ⊕ Fin w) n) :
    (encode (compile c)).length ≤ (n+2)*(2*(n+u+w+2)+3) := by
  have hg := instructions_size c.program
  have ho := address_lt c.output
  simp only [compile, encode, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.length_append]
  change (encode (instructions c.program)).length + _ ≤ _
  simp [Instruction.encode, unary, Nat.add_mul]
  omega

end AdviceCircuit

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0086
section


-- SOURCE OAI.Computability.VPVNP.MarkedTensor
section
/-!
# Local operations on marked tensor indices

In Appendix A, the same coefficient table can place its marked indices at
different parties. Each party retains its background basis while receiving one
factor for each marked role assigned to it. These local operations describe
the arrays in the two orders of the exterior-algebra splitting identity.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v w r

variable {k : Type u} {J : Type v} {R : Type r}

/-- A table on the background bases and additional marked indices. -/
abbrev MarkedArray (k : Type*) (B : J → Type*) (I : R → Type*) :=
  ((j : J) → B j) → ((r : R) → I r) → k

/-- Place all marked indices while retaining the original background basis at
 each party. This applies when multiple roles have the same party. -/
noncomputable def placedWith [Fintype R] (B : J → Type*) [∀ j, Fintype (B j)]
    (I : R → Type*) [∀ r, Fintype (I r)] (place : R → J) (T : MarkedArray k B I) : Tensor k J where
  Basis j := B j × ((r : R) → j = place r → I r)
  finiteBasis _ := by classical exact inferInstance
  coeff x := T (fun j ↦ (x j).1) (fun r ↦ (x (place r)).2 r rfl)

/-- One marked index, keeping the background bases unchanged. -/
noncomputable def marked (B : J → Type*) [∀ j, Fintype (B j)]
    (I : Type*) [Fintype I] (a : J) (T : ((j : J) → B j) → I → k) : Tensor k J where
  Basis j := B j × (j = a → I)
  finiteBasis _ := by classical exact inferInstance
  coeff x := T (fun j ↦ (x j).1) ((x a).2 rfl)

/-- A complete assignment of local indices to a placed tensor is equivalently
an assignment of the background indices and one index per role. -/
def placedWithEquiv (B : J → Type*) (I : R → Type*) (place : R → J) :
    (((j : J) → B j) × ((r : R) → I r)) ≃ ((j : J) → B j × ((r : R) → j = place r → I r)) where
  toFun xy j := (xy.1 j, fun r _ ↦ xy.2 r)
  invFun x := (fun j ↦ (x j).1, fun r ↦ (x (place r)).2 r rfl)
  left_inv _ := rfl
  right_inv x := by
    funext j
    refine Prod.ext ?_ ?_
    · rfl
    funext r h
    subst j
    rfl

/-- Move one extra factor into party `a`'s local basis, carrying it there as a function on the
equality witness. -/
def markedEquiv (B : J → Type*) (I : Type*) (a : J) :
    (((j : J) → B j) × I) ≃ ((j : J) → B j × (j = a → I)) where
  toFun xy j := (xy.1 j, fun _ ↦ xy.2)
  invFun x := (fun j ↦ (x j).1, (x a).2 rfl)
  left_inv _ := rfl
  right_inv x := by
    funext j
    refine Prod.ext ?_ ?_
    · rfl
    funext h
    subst j
    rfl

/-- Regroup role-indexed factors by their assigned parties, with one factor for each role
placed at a given party. -/
def placedEquiv (I : R → Type*) (place : R → J) :
    ((r : R) → I r) ≃ ((j : J) → (r : R) → j = place r → I r) where
  toFun x _ r _ := x r
  invFun x r := x (place r) r rfl
  left_inv _ := rfl
  right_inv x := by
    funext j r h
    subst j
    rfl

/-- Identity matrix on the background and new marked indices, and a local
pairing between the old marked index of the tensor and that of an operator. -/
theorem contract_marked_operator [Fintype J] [Fintype R] [CommSemiring k]
    (B : J → Type*) [∀ j, Fintype (B j)] (I : R → Type w) [∀ r, Fintype (I r)]
    (K : Type w) [Fintype K] (a : J) (place : R → J)
    (T : ((j : J) → B j) → K → k) (A : ((r : R) → I r) → K → k) :
    Restricts (tensorProduct (marked B K a T)
      (placedTensor (fun e ↦ e.elim a place) (cutBasis I K) (fun z ↦ A (fun r ↦ z (some r)) (z none))))
      (placedWith B I place (fun b y ↦ ∑ i, T b i * A y i)) := by
  classical
  let L (j : J) (out : B j × ((r : R) → j = place r → I r))
      (p : (B j × (j = a → K)) × ((e : Option R) → j = e.elim a place → cutBasis I K e)) : k :=
    if out.1 = p.1.1 ∧ (∀ r (h : j = place r), out.2 r h = p.2 (some r) h) ∧
      (∀ h : j = a, p.1.2 h = p.2 none h) then 1 else 0
  refine ⟨L, ?_⟩
  funext out
  let e₁ := markedEquiv B K a
  let e₂ := placedEquiv (cutBasis I K) (fun e ↦ e.elim a place)
  let e₃ : (K × ((r : R) → I r)) ≃ ((e : Option R) → cutBasis I K e) :=
    { toFun := fun xy e ↦ match e with | none => xy.1 | some r => xy.2 r
      invFun := fun x ↦ (x none, fun r ↦ x (some r))
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by funext e; cases e <;> rfl }
  let Y := tensorProduct (marked B K a T)
    (placedTensor (fun e ↦ e.elim a place) (cutBasis I K)
      (fun z ↦ A (fun r ↦ z (some r)) (z none)))
  let ei : ((((j : J) → B j) × K) × (K × ((r : R) → I r))) ≃ ((j : J) → Y.Basis j) :=
    (e₁.prodCongr (e₃.trans e₂)).trans (Equiv.arrowProdEquivProdArrow J _ _).symm
  let f (x : (j : J) → Y.Basis j) := (∏ j, L j (out j) (x j)) * Y.coeff x
  calc
    _ = ∑ x : (j : J) → Y.Basis j, f x := rfl
    _ = ∑ xy, f (ei xy) := (ei.sum_comp f).symm
    _ = _ := ?_
  let bg := fun j ↦ (out j).1
  let vals := fun r ↦ (out (place r)).2 r rfl
  have hh (b : (j : J) → B j) (k₁ k₂ : K) (y : (r : R) → I r) :
      f (ei ((b,k₁),(k₂,y))) =
        (if bg = b ∧ vals = y ∧ k₁ = k₂ then 1 else 0) * (T b k₁ * A y k₂) := by
    dsimp only [f, Y, tensorProduct, marked, placedTensor, L, ei, e₁, e₂, e₃, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.arrowProdEquivProdArrow, Equiv.symm, Equiv.coe_fn_mk, markedEquiv, placedEquiv]
    rw [Fintype.prod_boole]
    congr 2
    apply propext
    change (∀ j, (out j).1 = b j ∧ (∀ r (h : j = place r), (out j).2 r h = y r) ∧
      (∀ _h : j = a, k₁ = k₂)) ↔ _
    constructor
    · intro h
      exact ⟨funext (fun j ↦ (h j).1), funext (fun r ↦ (h (place r)).2.1 r rfl), (h a).2.2 rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩ j
      refine ⟨rfl, ?_, fun _ ↦ rfl⟩
      intro r h
      subst j
      rfl
  simp_rw [Fintype.sum_prod_type]
  simp_rw [hh]
  simp [ite_mul, ite_and, bg, vals, placedWith]

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MarkedSplitIdentity
section
/-!
# Splitting a marked tensor times an identity wire

In Appendix A.2 the new marked index is placed at the intermediate party. The
column of the exterior operator stays at the first endpoint and its row at
the second. These three roles retain their own local factors even when their
parties coincide.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe w

variable {J k : Type*}

/-- The new marked index, the exterior column, and the exterior row. -/
abbrev tripleBasis (I H : Type w) := cutBasis (fun _ : Bool ↦ H) I

/-- Place the new index at `x`, the column at `a`, and the row at `b`. -/
def triplePlace (x a b : J) : Option Bool → J
  | none => x
  | some false => a
  | some true => b

/-- Place the table indexed by the new index, row, and column, in that order. -/
noncomputable abbrev threeMarked (B : J → Type*) [∀ j, Fintype (B j)]
    (I H : Type w) [Fintype I] [Fintype H] (x a b : J)
    (S : ((j : J) → B j) → I → H → H → k) : Tensor k J :=
  placedWith B (tripleBasis I H) (triplePlace x a b)
    (fun bg y ↦ S bg (y none) (y (some true)) (y (some false)))

/-- Contract the old marked index against one of the two exterior-operator orders. -/
noncomputable abbrev splitMarkedTerm [CommSemiring k] (B : J → Type*) [∀ j, Fintype (B j)]
    (I H : Type w) [Fintype I] [Fintype H] (x a b : J)
    (T : ((j : J) → B j) → I → k) (M : I → I → H → H → k) : Tensor k J :=
  threeMarked B I H x a b (fun bg i β α ↦ ∑ j, T bg j * M i j β α)

open scoped Classical in
/-- Grouping the three indices of the marked tensor and the wire gives the
coefficient of the marked tensor times the row-column Kronecker delta. -/
theorem marked_wire_mutual [CommSemiring k] [Fintype J]
    (B : J → Type*) [∀ j, Fintype (B j)] (I H : Type w) [Fintype I] [Fintype H]
    (x a b : J) (T : ((j : J) → B j) → I → k) :
    let X := tensorProduct (marked B I x T) (wire a b H)
    let Y := threeMarked B I H x a b
      (fun bg i β α ↦ T bg i * (if α = β then 1 else 0))
    Restricts X Y ∧ Restricts Y X := by
  let e (j : J) : (B j × ((r : Option Bool) → j = triplePlace x a b r → tripleBasis I H r)) ≃
      (B j × (j = x → I)) × ((j = a → H) × (j = b → H)) :=
    { toFun z := ((z.1, z.2 none), z.2 (some false), z.2 (some true))
      invFun p := (p.1.1, fun r ↦ match r with
        | none => p.1.2
        | some false => p.2.1
        | some true => p.2.2)
      left_inv z := by
        refine Prod.ext ?_ ?_
        · rfl
        funext r
        rcases r with _ | (_ | _) <;> rfl
      right_inv _ := rfl }
  exact restricts_of_reindex e (fun _ ↦ rfl)

open scoped Classical in
/-- The two contracted arrays dominate the product of the marked tensor and
its identity wire under direct sum. -/
theorem marked_split_restricts [CommSemiring k] [Fintype J]
    (B : J → Type*) [∀ j, Fintype (B j)] (I H : Type w) [Fintype I] [Fintype H]
    (x a b : J) (T : ((j : J) → B j) → I → k) (P M : I → I → H → H → k)
    (h : ∀ i j β α, P i j β α + M i j β α = if i = j ∧ β = α then 1 else 0) :
    Restricts (directSum (splitMarkedTerm B I H x a b T P) (splitMarkedTerm B I H x a b T M))
      (tensorProduct (marked B I x T) (wire a b H)) := by
  let L := splitMarkedTerm B I H x a b T P
  let R := splitMarkedTerm B I H x a b T M
  let Y := threeMarked B I H x a b (fun bg i β α ↦ T bg i * (if α = β then 1 else 0))
  let LC : Array k L.Basis := L.coeff
  let RC : Array k L.Basis := R.coeff
  let YC : Array k L.Basis := Y.coeff
  have hsum : LC + RC = YC := by
    funext z
    let bg := fun j ↦ (z j).1
    let i : I := (z x).2 none rfl
    let α : H := (z a).2 (some false) rfl
    let β : H := (z b).2 (some true) rfl
    change (∑ j, T bg j * P i j β α) + (∑ j, T bg j * M i j β α) =
      T bg i * (if α = β then 1 else 0)
    rw [← Finset.sum_add_distrib]
    simp_rw [← mul_add, h]
    by_cases he : β = α <;> simp [he, eq_comm (a := α) (b := β)]
  refine (directSum_restricts_add LC RC).trans ?_
  rw [hsum]
  exact (marked_wire_mutual B I H x a b T).2

open scoped Classical in
/-- Applying the spectral point gives the subadditivity step of the relocation inequality. -/
theorem value_marked_wire_le_split [Field k] [Fintype J] (F : SpectralPoint k J)
    (B : J → Type) [∀ j, Fintype (B j)] (I H : Type) [Fintype I] [Fintype H]
    (x a b : J) (T : ((j : J) → B j) → I → k) (P M : I → I → H → H → k)
    (h : ∀ i j β α, P i j β α + M i j β α = if i = j ∧ β = α then 1 else 0) :
    F.value (marked B I x T) * F.value (wire a b H) ≤
      F.value (splitMarkedTerm B I H x a b T P) + F.value (splitMarkedTerm B I H x a b T M) := by
  rw [← F.value_tensorProduct, ← F.value_directSum]
  exact F.monotone (marked_split_restricts B I H x a b T P M h)

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MarkedPowers
section
/-!
# Tensor powers of a marked index

In the proof of Lemma A.1, the same tensor power is placed at three different
parties. Regrouping the marked indices of its copies gives a single index of
dimension `q ^ n`, with the same coefficient table at each placement. The
rounded exterior levels then bound both terms of the split by the same geometric
mean to the power `n`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v
variable {k : Type u} {J : Type v}

/-- The product of `n` copies of the coefficient table, with their marked indices
grouped separately from the background coordinates. -/
def markedPowerTable [CommMonoid k] {B : J → Type} {I : Type} (n : ℕ)
    (T : ((j : J) → B j) → I → k) (b : (j : J) → Fin n → B j) (i : Fin n → I) : k :=
  ∏ t, T (fun j ↦ b j t) (i t)


/-- Moving a marked index preserves whether the coefficient array is zero. -/
theorem marked_coeff_eq_zero_iff [Zero k] (B : J → Type) [∀ j, Fintype (B j)]
    (I : Type) [Fintype I] (a : J) (T : ((j : J) → B j) → I → k) :
    (marked B I a T).coeff = 0 ↔ T = 0 := by
  constructor
  · intro h
    funext b i
    exact congrFun h (fun j ↦ (b j, fun _ ↦ i))
  · rintro rfl
    rfl

variable [Field k] [Fintype J]

/-- The regrouped marked array and the product of the original tensors have
mutually invertible local changes of basis, including for the zeroth power. -/
theorem marked_power_mutual (B : J → Type) [∀ j, Fintype (B j)] (I : Type) [Fintype I]
    (a : J) (T : ((j : J) → B j) → I → k) (n : ℕ) :
    let P := marked (fun j ↦ Fin n → B j) (Fin n → I) a (markedPowerTable n T)
    let U := tensorFamilyProduct (fun _ : Fin n ↦ marked B I a T)
    Restricts P U ∧ Restricts U P := by
  let e (j : J) : (Fin n → B j × (j = a → I)) ≃ (Fin n → B j) × (j = a → Fin n → I) :=
    { toFun := fun x ↦ (fun t ↦ (x t).1, fun h t ↦ (x t).2 h)
      invFun := fun x t ↦ (x.1 t, fun h ↦ x.2 h t)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact restricts_of_reindex e (fun _ ↦ rfl)

/-- Spectral values of the regrouped marked table are the powers of the values
at the original placement. -/
theorem SpectralPoint.value_markedPower (F : SpectralPoint k J) (B : J → Type)
    [∀ j, Fintype (B j)] (I : Type) [Fintype I] (a : J) (T : ((j : J) → B j) → I → k)
    (n : ℕ) :
    F.value (marked (fun j ↦ Fin n → B j) (Fin n → I) a (markedPowerTable n T)) =
      F.value (marked B I a T) ^ n := by
  rw [F.value_eq_of_mutual (marked_power_mutual B I a T n), F.value_tensorFamilyProduct]
  simp

/-- Relabeling the marked index preserves the tensor up to invertible local
changes of basis. The background coordinates are arbitrary. -/
theorem marked_reindex_mutual (B : J → Type) [∀ j, Fintype (B j)] {I K : Type}
    [Fintype I] [Fintype K] (e : I ≃ K) (a : J) (T : ((j : J) → B j) → I → k) :
    Restricts (marked B I a T) (marked B K a (fun b i ↦ T b (e.symm i))) ∧
      Restricts (marked B K a (fun b i ↦ T b (e.symm i))) (marked B I a T) := by
  let f (j : J) : (B j × (j = a → K)) ≃ (B j × (j = a → I)) :=
    { toFun := fun x ↦ (x.1, fun h ↦ e.symm (x.2 h))
      invFun := fun x ↦ (x.1, fun h ↦ e (x.2 h))
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp }
  exact restricts_of_reindex f (fun _ ↦ rfl)

/-- The index set used for the exterior operators on the powered tensor. -/
noncomputable def markedPowerIndex (I : Type) [Fintype I] (n : ℕ) :
    (Fin n → I) ≃ Fin (Fintype.card I ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The coefficient table with the marked tuples numbered from zero to `q ^ n - 1`
has the original spectral value to the `n`th power at every placement. -/
theorem SpectralPoint.value_markedPower_fin (F : SpectralPoint k J) (B : J → Type)
    [∀ j, Fintype (B j)] (I : Type) [Fintype I] (a : J) (T : ((j : J) → B j) → I → k)
    (n : ℕ) :
    F.value (marked (fun j ↦ Fin n → B j) (Fin (Fintype.card I ^ n)) a
      (fun b i ↦ markedPowerTable n T b ((markedPowerIndex I n).symm i))) =
        F.value (marked B I a T) ^ n := by
  rw [← F.value_eq_of_mutual (marked_reindex_mutual _ (markedPowerIndex I n) a (markedPowerTable n T))]
  exact F.value_markedPower B I a T n

open VPVNP.ExteriorLevelRates

/-- Moving the index in both directions puts the balancing exponent in the
interval of exponents attainable by exterior powers. -/
theorem relocation_log_bounds {q : ℕ} {y z t : ℝ} (hq : 2 ≤ q)
    (hy : 0 < y) (hz : 0 < z) (ht : 0 < t)
    (hzy : z ≤ (q : ℝ) ^ t * y) (hyz : y ≤ (q : ℝ) ^ t * z) :
    -1 ≤ Real.logb q (z / y) / t ∧ Real.logb q (z / y) / t ≤ 1 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  have upper := (Real.logb_le_iff_le_rpow hq' (div_pos hz hy)).2 ((div_le_iff₀ hy).2 hzy)
  have lower := (Real.logb_le_iff_le_rpow hq' (div_pos hy hz)).2 ((div_le_iff₀ hz).2 hyz)
  rw [Real.logb_div hz.ne' hy.ne'] at upper ⊢
  rw [Real.logb_div hy.ne' hz.ne'] at lower
  exact ⟨(le_div_iff₀ ht).2 (by linarith), (div_le_iff₀ ht).2 (by linarith)⟩

/-- Compare a contribution from one endpoint to the target using its
logarithmic dimension bound. -/
private theorem exterior_term_le {q a d w e m : ℝ} {n : ℕ}
    (hq : 1 < q) (ha : 0 < a) (hd : 0 < d) (hw : 0 < w) (he : 0 ≤ e)
    (hlog : Real.logb q d ≤ m * n)
    (hbal : Real.logb q a + e * m = Real.logb q w) :
    a ^ n * d ^ e ≤ w ^ n := by
  by_contra! h
  have hstrict := (Real.logb_lt_logb_iff hq (pow_pos hw n)
    (mul_pos (pow_pos ha n) (Real.rpow_pos_of_pos hd _))).2 h
  rw [Real.logb_mul (pow_ne_zero _ ha.ne') (Real.rpow_pos_of_pos hd _).ne',
    Real.logb_pow, Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos hd, ← hbal] at hstrict
  nlinarith only [hstrict, mul_le_mul_of_nonneg_left hlog he]

/-- The positive powers and the two adjacent binomial ratios imply the
geometric interpolation inequality for the marked tensor. -/
theorem relocation_of_power_bounds {q : ℕ} {x y z u t : ℝ} (hq : 2 ≤ q)
    (hy : 0 < y) (hz : 0 < z) (ht : 0 < t) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hs₀ : -1 ≤ Real.logb q (z / y) / t) (hs₁ : Real.logb q (z / y) / t ≤ 1)
    (hpow : ∀ n : ℕ, 1 ≤ n → ∀ b : ℕ, 1 ≤ b → b < q ^ n →
      x ^ n ≤ y ^ n * (((q ^ n).choose (b + 1) : ℝ) / (q ^ n).choose b) ^ ((1 - u) * t) +
        z ^ n * (((q ^ n).choose (b - 1) : ℝ) / (q ^ n).choose b) ^ (u * t)) :
    x ≤ z ^ (1 - u) * y ^ u := by
  let w := z ^ (1 - u) * y ^ u
  let s := Real.logb q (z / y) / t
  have hw : 0 < w := mul_pos (Real.rpow_pos_of_pos hz _) (Real.rpow_pos_of_pos hy _)
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  have hst : t * s = Real.logb q z - Real.logb q y := by
    dsimp [s]
    rw [Real.logb_div hz.ne' hy.ne']
    field_simp
  have hwlog : Real.logb q w = (1 - u) * Real.logb q z + u * Real.logb q y := by
    dsimp [w]
    rw [Real.logb_mul (Real.rpow_pos_of_pos hz _).ne' (Real.rpow_pos_of_pos hy _).ne',
      Real.logb_rpow_eq_mul_logb_of_pos hz, Real.logb_rpow_eq_mul_logb_of_pos hy]
  by_contra! hx
  obtain ⟨n, hn', hn⟩ := ((Filter.eventually_ge_atTop (1 : ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hw).2 hx)).eventually_gt_atTop 2)).exists
  change 2 < (x / w) ^ n at hn
  let b := powerLevel q s n
  obtain ⟨hb, hbQ, ⟨_, hup⟩, ⟨_, hdown⟩⟩ := powerLevel_log_bounds hq hn' hs₀ hs₁
  obtain ⟨hbpos, huppos, hdownpos⟩ := choose_adjacent_pos hb hbQ
  have hden : (0 : ℝ) < (q ^ n).choose b := by exact_mod_cast hbpos
  have hup_pos : (0 : ℝ) < (q ^ n).choose (b + 1) := by exact_mod_cast huppos
  have hdown_pos : (0 : ℝ) < (q ^ n).choose (b - 1) := by exact_mod_cast hdownpos
  have hup_term := exterior_term_le hq' hy (div_pos hup_pos hden) hw
    (mul_nonneg (sub_nonneg.mpr hu₁) ht.le) hup (by rw [hwlog]; nlinarith [congrArg (· * u) hst])
  have hdown_term := exterior_term_le hq' hz (div_pos hdown_pos hden) hw
    (mul_nonneg hu₀ ht.le) hdown (by rw [hwlog]; nlinarith [congrArg (· * u) hst])
  rw [div_pow, lt_div_iff₀ (pow_pos hw n)] at hn
  linarith only [hn, hpow n hn' b hb hbQ, hup_term, hdown_term]

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MarkedMove
section
/-!
# Moving one marked tensor index along an identity wire

Appendix A.2 of *VP and VNP differ over every field* bounds the cost of moving
an index of dimension `q` by `q ^ d(a,b)`. The local maps copy the background
indices, pass the wire endpoint at the destination to the output, and pair the
other endpoint with the marked index at its original party. These operations
also apply when both endpoints are at the same party.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v w

variable {k : Type u} {J : Type v} [Fintype J]

/-- An identity wire supplies a local restriction moving the marked index
from `b` to `a`, over any commutative semiring. -/
theorem marked_restricts_move [CommSemiring k] (B : J → Type*) [∀ j, Fintype (B j)]
    (I : Type*) [Fintype I] (a b : J) (T : ((j : J) → B j) → I → k) :
    Restricts (tensorProduct (marked B I b T) (wire a b I)) (marked B I a T) := by
  classical
  let L (j : J) (out : B j × (j = a → I))
      (p : (B j × (j = b → I)) × ((j = a → I) × (j = b → I))) : k :=
    if out.1 = p.1.1 ∧ (∀ h, out.2 h = p.2.1 h) ∧ (∀ h, p.1.2 h = p.2.2 h) then 1 else 0
  refine ⟨L, ?_⟩
  funext out
  let i := (out a).2 rfl
  let lift (j : J) : (B j × (j = b → I)) × ((j = a → I) × (j = b → I)) :=
    (((out j).1, fun _ ↦ i), (fun _ ↦ i, fun _ ↦ i))
  simp only [applyLocal, tensorProduct, marked, wire, L, Fintype.prod_boole]
  rw [Finset.sum_eq_single lift]
  · have h : ∀ j : J, (out j).1 = (lift j).1.1 ∧
        (∀ h : j = a, (out j).2 h = (lift j).2.1 h) ∧
        (∀ h : j = b, (lift j).1.2 h = (lift j).2.2 h) :=
      fun _ ↦ ⟨rfl, by rintro rfl; rfl, fun _ ↦ rfl⟩
    rw [ite_eq_left h, ite_eq_left (show (lift a).2.1 rfl = (lift b).2.2 rfl from rfl), mul_one, one_mul]
  · intro x _ hx
    split_ifs with hloc hw
    · exfalso
      apply hx
      have ha : (x a).2.1 rfl = i := ((hloc a).2.1 rfl).symm
      have hb : (x b).2.2 rfl = i := hw.symm.trans ha
      funext j
      refine Prod.ext (Prod.ext ((hloc j).1.symm) ?_) (Prod.ext ?_ ?_)
      · funext h
        subst j
        exact ((hloc b).2.2 rfl).trans hb
      · funext h
        subst j
        exact ha
      · funext h
        subst j
        exact hb
    all_goals simp
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

namespace SpectralPoint

variable [Field k] (F : SpectralPoint k J)
variable (B : J → Type) [∀ j, Fintype (B j)] (I : Type) [Fintype I]
variable (a b : J) (T : ((j : J) → B j) → I → k)

/-- The wire's spectral value bounds the factor required to move a marked index. -/
theorem value_marked_le_wire_mul :
    F.value (marked B I a T) ≤ F.value (wire a b I) * F.value (marked B I b T) := by
  simpa only [F.value_tensorProduct, mul_comm] using F.monotone (marked_restricts_move B I a b T)

/-- The elementary index-moving bound of Appendix A.2. -/
theorem value_marked_move_le [Nonempty I] :
    (F.value (marked B I a T) : ℝ) ≤ (Fintype.card I : ℝ) ^ F.wireDistance a b *
      (F.value (marked B I b T) : ℝ) := by
  have h := NNReal.coe_le_coe.mpr (F.value_marked_le_wire_mul B I a b T)
  rw [NNReal.coe_mul, F.value_wire_equiv a b (Fintype.equivFin I),
    F.value_wire_eq_rpow a b Fintype.card_pos] at h
  exact h

/-- Vanishing of the marked tensor's spectral value is independent of the placement. -/
theorem value_marked_eq_zero_iff :
    F.value (marked B I a T) = 0 ↔ F.value (marked B I b T) = 0 := by
  constructor
  · intro h
    have H := F.value_marked_le_wire_mul B I b a T
    simpa [h] using H
  · intro h
    have H := F.value_marked_le_wire_mul B I a b T
    simpa [h] using H

/-- Moving a marked index between parties at zero wire distance preserves its value. -/
theorem value_marked_eq_of_dist_zero (hab : F.wireDistance a b = 0) :
    F.value (marked B I a T) = F.value (marked B I b T) := by
  rcases isEmpty_or_nonempty I with hI | hI
  · have hz (j : J) : F.value (marked B I j T) = 0 :=
      F.value_zero _ (funext fun x ↦ isEmptyElim ((x j).2 rfl))
    rw [hz, hz]
  · have h₁ := F.value_marked_move_le B I a b T
    have h₂ := F.value_marked_move_le B I b a T
    rw [F.wireDistance_comm b a, hab, Real.rpow_zero, one_mul] at h₂
    rw [hab, Real.rpow_zero, one_mul] at h₁
    exact NNReal.coe_injective (le_antisymm h₁ h₂)

/-- The placement of a one-dimensional marked index has no effect on its value. -/
theorem value_marked_eq_of_card_one (hI : Fintype.card I = 1) :
    F.value (marked B I a T) = F.value (marked B I b T) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (hI ▸ Nat.one_pos)
  have h₁ := F.value_marked_move_le B I a b T
  have h₂ := F.value_marked_move_le B I b a T
  simp only [hI, Nat.cast_one, Real.one_rpow, one_mul] at h₁ h₂
  exact NNReal.coe_injective (le_antisymm h₁ h₂)

end SpectralPoint
end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MarkedSplitBound
section
/-!
# Cost of the two orders of a marked-index operator

Appendix A.2 places the exterior column and row at fixed endpoints, with an
old index and a newly exposed index. The two matrix orders pair these four
roles in opposite ways. Local restriction first realizes the factorization
and then contracts the old index against the background tensor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

variable {k J : Type*} [Field k] [Fintype J]

private def operatorSide (reverse : Bool) : Option (Option Bool) → Bool
  | none => !reverse
  | some none => reverse
  | some (some side) => side

private theorem value_wire_card (F : SpectralPoint k J) (a b : J)
    (I : Type) [Fintype I] [Nonempty I] :
    (F.value (wire a b I) : ℝ) = (Fintype.card I : ℝ) ^ F.wireDistance a b := by
  rw [F.value_wire_equiv a b (Fintype.equivFin I)]
  exact F.value_wire_eq_rpow a b Fintype.card_pos

private theorem value_splitMarkedTerm_le_factor (F : SpectralPoint k J)
    (B : J → Type) [∀ j, Fintype (B j)] (I H K : Type) [Fintype I] [Fintype H] [Fintype K]
    (x a b old : J) (T : ((j : J) → B j) → I → k) (M : I → I → H → H → k)
    (side : Option (Option Bool) → Bool) (center : Bool → J)
    (L : ((r : Option (Option Bool)) → side r = false → cutBasis (tripleBasis I H) I r) → K → k)
    (D : ((r : Option (Option Bool)) → side r = true → cutBasis (tripleBasis I H) I r) → K → k)
    (h : ∀ t : (r : Option (Option Bool)) → cutBasis (tripleBasis I H) I r,
      M (t (some none)) (t none) (t (some (some true))) (t (some (some false))) =
        ∑ z, L (fun r _ ↦ t r) z * D (fun r _ ↦ t r) z) :
    F.value (splitMarkedTerm B I H x a b T M) ≤
      F.value (marked B I old T) * (F.value (wire (center false) (center true) K) *
        ∏ r : Option (Option Bool), F.value (wire (r.elim old (triplePlace x a b))
          (center (side r)) (cutBasis (tripleBasis I H) I r))) := by
  let A (t : (r : Option Bool) → tripleBasis I H r) (j : I) :=
    M (t none) j (t (some true)) (t (some false))
  let op := placedTensor (fun r ↦ r.elim old (triplePlace x a b)) (cutBasis (tripleBasis I H) I)
    (fun t ↦ A (fun r ↦ t (some r)) (t none))
  have he : F.value (splitMarkedTerm B I H x a b T M) ≤ F.value (marked B I old T) * F.value op := by
    rw [← F.value_tensorProduct]
    exact F.monotone (contract_marked_operator B (tripleBasis I H) I old (triplePlace x a b) T A)
  refine he.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  have hh := F.value_cutFactorization_le (fun r ↦ r.elim old (triplePlace x a b)) side center
    (cutBasis (tripleBasis I H) I) K L D
  convert hh using 2
  apply congrArg _
  funext t
  exact h _

/-- The old index pairs with the row, and the new index pairs with the column. -/
theorem value_splitMarkedTerm_le_plus (F : SpectralPoint k J) (B : J → Type) [∀ j, Fintype (B j)]
    (I H K : Type) [Fintype I] [Fintype H] [Fintype K] [Nonempty I] [Nonempty H] [Nonempty K]
    (x a b old : J) (T : ((j : J) → B j) → I → k) (M : I → I → H → H → k)
    (L D : I → H → K → k) (h : ∀ i j β α, M i j β α = ∑ z, L i α z * D j β z) :
    (F.value (splitMarkedTerm B I H x a b T M) : ℝ) ≤ F.value (marked B I old T) *
      ((Fintype.card K : ℝ) ^ F.wireDistance x old * (Fintype.card H : ℝ) ^ F.wireDistance a x *
        (Fintype.card H : ℝ) ^ F.wireDistance b old) := by
  let center := fun s : Bool ↦ if s then old else x
  have bound := value_splitMarkedTerm_le_factor F B I H K x a b old T M (operatorSide false) center
    (fun t ↦ L (t (some none) rfl) (t (some (some false)) rfl))
    (fun t ↦ D (t none rfl) (t (some (some true)) rfl))
    (fun t ↦ h _ _ _ _)
  rw [Fintype.prod_option, Fintype.prod_option, Fintype.prod_bool] at bound
  change F.value _ ≤ F.value _ * (F.value (wire x old K) * (F.value (wire old old I) *
    (F.value (wire x x I) * (F.value (wire b old H) * F.value (wire a x H))))) at bound
  have bound' := NNReal.coe_le_coe.mpr bound
  simpa only [NNReal.coe_mul, value_wire_card, F.wireDistance_self, Real.rpow_zero,
    one_mul, mul_assoc, mul_left_comm, mul_comm] using bound'

/-- The old index pairs with the column, and the new index pairs with the row. -/
theorem value_splitMarkedTerm_le_minus (F : SpectralPoint k J) (B : J → Type) [∀ j, Fintype (B j)]
    (I H K : Type) [Fintype I] [Fintype H] [Fintype K] [Nonempty I] [Nonempty H] [Nonempty K]
    (x a b old : J) (T : ((j : J) → B j) → I → k) (M : I → I → H → H → k)
    (L D : I → H → K → k) (h : ∀ i j β α, M i j β α = ∑ z, L j α z * D i β z) :
    (F.value (splitMarkedTerm B I H x a b T M) : ℝ) ≤ F.value (marked B I old T) *
      ((Fintype.card K : ℝ) ^ F.wireDistance old x * (Fintype.card H : ℝ) ^ F.wireDistance a old *
        (Fintype.card H : ℝ) ^ F.wireDistance b x) := by
  let center := fun s : Bool ↦ if s then x else old
  have bound := value_splitMarkedTerm_le_factor F B I H K x a b old T M (operatorSide true) center
    (fun t ↦ L (t none rfl) (t (some (some false)) rfl))
    (fun t ↦ D (t (some none) rfl) (t (some (some true)) rfl))
    (fun t ↦ h _ _ _ _)
  rw [Fintype.prod_option, Fintype.prod_option, Fintype.prod_bool] at bound
  change F.value _ ≤ F.value _ * (F.value (wire old x K) * (F.value (wire old old I) *
    (F.value (wire x x I) * (F.value (wire b x H) * F.value (wire a old H))))) at bound
  have bound' := NNReal.coe_le_coe.mpr bound
  simpa only [NNReal.coe_mul, value_wire_card, F.wireDistance_self, Real.rpow_zero,
    one_mul, mul_assoc, mul_left_comm, mul_comm] using bound'

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MarkedExteriorBound
section
/-! # Finite exterior bound for a marked tensor

In Appendix A.2 the degree-`h` exterior identity gives two orders of the
creation and contraction operators. Placing the old marked index at opposite
endpoints bounds the two orders by wire costs through degrees `h+1` and `h-1`.
The matrices are the same integral matrices over every field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

open ExteriorLevels Lemmata.FockCircuits

/-- The finite, unpowered inequality underlying the relocation estimate in
Lemma A.1. The parties `x`, `a`, and `b` may coincide. -/
theorem value_marked_exterior_bound {k J : Type*} [Field k] [Fintype J]
    (F : SpectralPoint k J) (B : J → Type) [∀ j, Fintype (B j)] {Q h : ℕ}
    (hh : 1 ≤ h) (hQ : h < Q) (x a b : J) (T : ((j : J) → B j) → Fin Q → k) :
    (F.value (marked B (Fin Q) x T) : ℝ) * (Q.choose h : ℝ) ^ F.wireDistance a b ≤
      F.value (marked B (Fin Q) b T) * (Q.choose h : ℝ) ^ F.wireDistance a x *
        (Q.choose (h + 1) : ℝ) ^ F.wireDistance x b +
      F.value (marked B (Fin Q) a T) * (Q.choose (h - 1) : ℝ) ^ F.wireDistance a x *
        (Q.choose h : ℝ) ^ F.wireDistance x b := by
  classical
  have : Nonempty (Fin Q) := ⟨⟨0, by omega⟩⟩
  have level_nonempty (r : ℕ) (hr : r ≤ Q) : Nonempty (Level Q r) :=
    Fintype.card_pos_iff.mp (by simpa only [card_level] using Nat.choose_pos hr)
  have : Nonempty (Level Q h) := level_nonempty h hQ.le
  have : Nonempty (Level Q (h + 1)) := level_nonempty _ hQ
  have : Nonempty (Level Q (h - 1)) := level_nonempty _ (by omega)
  let createUp (i : Fin Q) (α : Level Q h) (z : Level Q (h + 1)) : k :=
    entry ℤ (Fock.create ℤ i) z α
  let contractDown (j : Fin Q) (β : Level Q h) (z : Level Q (h + 1)) : k :=
    entry ℤ (Fock.contract ℤ j) β z
  let contractLow (j : Fin Q) (α : Level Q h) (z : Level Q (h - 1)) : k :=
    entry ℤ (Fock.contract ℤ j) z α
  let createBack (i : Fin Q) (β : Level Q h) (z : Level Q (h - 1)) : k :=
    entry ℤ (Fock.create ℤ i) β z
  let P i j β α := ∑ z, createUp i α z * contractDown j β z
  let M i j β α := ∑ z, contractLow j α z * createBack i β z
  have hcar (i j : Fin Q) (β α : Level Q h) : P i j β α + M i j β α =
      if i = j ∧ β = α then 1 else 0 := by
    simpa only [P, M, createUp, contractDown, contractLow, createBack, mul_comm] using
      int_matrix_car k i j β α
  have hsplit := NNReal.coe_le_coe.mpr
    (value_marked_wire_le_split F B (Fin Q) (Level Q h) x a b T P M (fun i j β α ↦ by
      by_cases he : i = j ∧ β = α <;> simpa only [he, ite_true, ite_false] using hcar i j β α))
  rw [NNReal.coe_mul, NNReal.coe_add, F.value_wire_equiv a b (Fintype.equivFin (Level Q h)),
    F.value_wire_eq_rpow a b Fintype.card_pos, card_level] at hsplit
  have hp := F.value_splitMarkedTerm_le_plus B (Fin Q) (Level Q h) (Level Q (h + 1))
    x a b b T P createUp contractDown (fun _ _ _ _ ↦ rfl)
  have hm := F.value_splitMarkedTerm_le_minus B (Fin Q) (Level Q h) (Level Q (h - 1))
    x a b a T M contractLow createBack (fun _ _ _ _ ↦ rfl)
  simpa only [card_level, F.wireDistance_self, F.wireDistance_comm b x, Real.rpow_zero,
    one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using hsplit.trans (add_le_add hp hm)

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SubpartyEmbedding
section
/-!
# Trivial legs outside a subset of parties

Section 2.2 of *VP and VNP differ over every field* restricts a spectral
point to a smaller party set, with a one-dimensional leg at every remaining
party. The embedding preserves products and restrictions. The embedded
direct sum is a restriction of the full-party direct sum.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

variable {k : Type u} {I : Type v} {O : Type w}

/-- Extend a tensor to the disjoint union of its parties with a new set, giving each new party
a one-dimensional leg. -/
def trivialExtension (O : Type w) (T : Tensor.{u, v, 0} k I) :
    Tensor.{u, max v w, 0} k (I ⊕ O) where
  Basis
    | .inl i => T.Basis i
    | .inr _ => PUnit
  finiteBasis
    | .inl _ => inferInstance
    | .inr _ => inferInstance
  coeff x := T.coeff (fun i ↦ x (.inl i))

private def extendTuple (T : Tensor.{u, v, 0} k I) (x : ∀ i, T.Basis i) :
    (j : I ⊕ O) → (trivialExtension O T).Basis j
  | .inl i => x i
  | .inr _ => .unit

private def tupleEquiv (T : Tensor.{u, v, 0} k I) :
    ((j : I ⊕ O) → (trivialExtension O T).Basis j) ≃ ((i : I) → T.Basis i) where
  toFun x i := x (.inl i)
  invFun := extendTuple T
  left_inv x := by
    funext j
    cases j with
    | inl i => rfl
    | inr o => exact Subsingleton.elim (α := PUnit) _ _
  right_inv _ := rfl

variable [Fintype I] [Fintype O] [Field k]

/-- Local maps supported on the old parties act on the original tensor. -/
private theorem applyLocal_trivialExtension (T : Tensor.{u, v, 0} k I) {C : I ⊕ O → Type}
    (L : ∀ j, C j → (trivialExtension O T).Basis j → k)
    (hout : ∀ (o : O) c b, L (.inr o) c b = 1) (c : ∀ j, C j) :
    applyLocal L (trivialExtension O T).coeff c =
      applyLocal (fun i ↦ L (.inl i)) T.coeff (fun i ↦ c (.inl i)) := by
  classical
  let : DecidableEq (I ⊕ O) := Classical.decEq _
  unfold applyLocal
  apply Fintype.sum_equiv (tupleEquiv T)
  intro x
  rw [Fintype.prod_sum_type]
  simp [hout, tupleEquiv, trivialExtension]
  rfl

/-- Local restrictions extend to the larger set of parties. -/
theorem trivialExtension_restricts {T U : Tensor.{u, v, 0} k I} (h : Restricts T U) :
    Restricts (trivialExtension O T) (trivialExtension O U) := by
  obtain ⟨L, hL⟩ := h
  let K : ∀ j, (trivialExtension O U).Basis j → (trivialExtension O T).Basis j → k :=
    fun j ↦ match j with
    | .inl i => L i
    | .inr _ => fun _ _ ↦ 1
  refine ⟨K, ?_⟩
  funext c
  exact (applyLocal_trivialExtension T K (fun _ _ _ ↦ rfl) c).trans (congrFun hL _)

/-- Extension commutes with the tensor product after identifying singleton factors. -/
theorem trivialExtension_product (T U : Tensor.{u, v, 0} k I) :
    Restricts (trivialExtension O (tensorProduct T U))
      (tensorProduct (trivialExtension O T) (trivialExtension O U)) ∧
    Restricts (tensorProduct (trivialExtension O T) (trivialExtension O U))
      (trivialExtension O (tensorProduct T U)) := by
  apply restricts_of_reindex (fun j ↦ match j with
    | .inl _ => Equiv.refl _
    | .inr _ => Equiv.prodPUnit PUnit)
  intro c
  rfl

theorem trivialExtension_unit :
    Restricts (trivialExtension O (unit (k := k) (J := I))) (unit.{u, max v w, 0}) ∧
    Restricts (unit.{u, max v w, 0}) (trivialExtension O (unit (k := k) (J := I))) := by
  apply restricts_of_reindex (fun j ↦ match j with
    | .inl _ => Equiv.refl _
    | .inr _ => Equiv.refl _)
  intro c
  rfl

/-- Merging the two singleton blocks at each outside party produces the
embedded direct sum on the old parties. -/
theorem trivialExtension_directSum (T U : Tensor.{u, v, 0} k I) :
    Restricts (directSum (trivialExtension O T) (trivialExtension O U))
      (trivialExtension O (directSum T U)) := by
  classical
  let L : ∀ j, (trivialExtension O (directSum T U)).Basis j →
      ((trivialExtension O T).Basis j ⊕ (trivialExtension O U).Basis j) → k :=
    fun j ↦ match j with
    | .inl _ => fun c b ↦ if c = b then 1 else 0
    | .inr _ => fun _ _ ↦ 1
  refine ⟨L, ?_⟩
  refine (applyLocal_directSum (trivialExtension O T) (trivialExtension O U) L).trans ?_
  funext c
  rw [Pi.add_apply, applyLocal_trivialExtension T _ (fun _ _ _ ↦ rfl),
    applyLocal_trivialExtension U _ (fun _ _ _ ↦ rfl)]
  simp only [L, trivialExtension, directSum, Pi.add_apply]
  congr 1 <;> congr 2 <;> funext i c b <;> split_ifs with hb <;> simp [hb]

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpanningStar
section
/-! # Diameter of a spectral configuration on all parties

A star joining a central party to every party restricts to the all-parties
diagonal. The loop at the central party has spectral wire distance zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

open scoped NNReal

variable {k : Type u} {J : Type v} [Fintype J]

/-- At each party keep the basis vectors whose incident wire labels are all
the output coordinate. Along a spanning star these restrictions impose the
all-parties diagonal. -/
theorem starNetwork_restricts_diagonal [CommSemiring k] {E : Type*} [Fintype E]
    (center : J) (leaf : E → J) (hcover : Function.Surjective leaf)
    (I : Type w) [Fintype I] :
    Restricts (wireNetwork (k := k) (fun _ ↦ center) leaf (fun _ ↦ I)) (diagonal I) := by
  classical
  let W := wireNetwork (k := k) (fun _ : E ↦ center) leaf (fun _ ↦ I)
  let select (j : J) (i : I) : W.Basis j := ⟨fun _ _ ↦ i, fun _ _ ↦ i⟩
  refine ⟨_, (applyLocal_pullback select W.coeff).trans ?_⟩
  funext x
  simp only [W, select, wireNetwork, diagonal]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨x center, fun j ↦ by obtain ⟨e, rfl⟩ := hcover j; exact (h e).symm⟩
  · rintro ⟨i, hi⟩ e
    exact (hi center).trans (hi (leaf e)).symm

namespace SpectralPoint

variable [Field k] (F : SpectralPoint k J)

/-- The total wire distance along the spanning star is at least one. -/
theorem one_le_sum_wireDistance (center : J) : 1 ≤ ∑ j, F.wireDistance center j := by
  have : Nonempty J := ⟨center⟩
  let leaf := (Fintype.equivFin J).symm
  have h := F.monotone (starNetwork_restricts_diagonal (k := k) center leaf leaf.surjective (Fin 2))
  rw [F.value_diagonal_fin, F.value_wireNetwork] at h
  have hprod : (2 : ℝ) ≤ ∏ i, F.wireDimension center (leaf i) 2 := by
    change (2 : ℝ) ≤ ∏ i, (F.value (wire center (leaf i) (Fin 2)) : ℝ)
    exact_mod_cast h
  have hpos (j : J) : 0 < F.wireDimension center j 2 :=
    zero_lt_one.trans_le (F.one_le_wireDimension center j (by decide))
  have hlog := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hprod
  rw [Real.log_prod fun i _ ↦ (hpos (leaf i)).ne',
    leaf.sum_comp (fun j ↦ Real.log (F.wireDimension center j 2))] at hlog
  simp only [wireDistance, ← Finset.sum_div]
  exact (one_le_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog

include F in
/-- A nonempty party set admitting a spectral point has at least two parties.
For a singleton, the star sum would vanish. -/
theorem nontrivial_parties [Nonempty J] : Nontrivial J := by
  by_contra! h
  have : Subsingleton J := h
  let center : J := Classical.ofNonempty
  have hzero (j : J) : F.wireDistance center j = 0 := by
    rw [Subsingleton.elim center j, F.wireDistance_self]
  simpa only [hzero, Finset.sum_const_zero, not_le.mpr zero_lt_one] using
    F.one_le_sum_wireDistance center

/-- The sharp normalization bound for the diameter of any configuration whose
labels cover all parties. -/
theorem inv_card_sub_one_le_wire_diameter {ι : Type*} [Fintype ι] [Nonempty ι]
    (label : ι → J) (hlabel : Function.Surjective label) (hcard : 1 < Fintype.card J) :
    1 / ((Fintype.card J : ℝ) - 1) ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : ι × ι ↦ F.wireDistance (label i.1) (label i.2)) := by
  classical
  let c : ι := Classical.ofNonempty
  let center := label c
  let diam := Finset.univ.sup' Finset.univ_nonempty
    (fun i : ι × ι ↦ F.wireDistance (label i.1) (label i.2))
  have hdist (j : J) : F.wireDistance center j ≤ diam := by
    obtain ⟨i, rfl⟩ := hlabel j
    exact Finset.le_sup' (fun i : ι × ι ↦ F.wireDistance (label i.1) (label i.2))
      (Finset.mem_univ (c, i))
  have hpos : (0 : ℝ) < Fintype.card J - 1 := sub_pos.mpr (by exact_mod_cast hcard)
  apply (div_le_iff₀ hpos).mpr
  calc
    1 ≤ ∑ j, F.wireDistance center j := F.one_le_sum_wireDistance center
    _ = ∑ j ∈ Finset.univ.erase center, F.wireDistance center j := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ center), F.wireDistance_self, add_zero]
    _ ≤ ∑ _j ∈ Finset.univ.erase center, diam := Finset.sum_le_sum fun j _ ↦ hdist j
    _ = diam * ((Fintype.card J : ℝ) - 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.cast_card_erase_of_mem (Finset.mem_univ center),
        Finset.card_univ, mul_comm]

end SpectralPoint
end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectrumCompactness
section
/-!
# Compactness of the tensor spectrum

Section 2 of *VP and VNP differ over every field* uses the topology of
pointwise convergence on spectral points. Their defining equations and
restriction inequalities cut out a closed subset of a product of compact
intervals. The upper endpoints are the coordinate rank bounds.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

open scoped NNReal
open Set

namespace WireTensor.SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

/-- The defining conditions of spectral points are closed under pointwise limits. -/
theorem isClosed_range_value : IsClosed (range (value (k := k) (J := J))) := by
  let A := Tensor.{u,v,0} k J
  have hrange : range (value (k := k) (J := J)) =
      {f : A → ℝ≥0 | (∀ Y X, Restricts Y X → f X ≤ f Y) ∧ f unit = 1 ∧
        (∀ T, T.coeff = 0 → f T = 0) ∧
        (∀ T U, f (directSum T U) = f T + f U) ∧
        (∀ T U, f (tensorProduct T U) = f T * f U)} := by
    ext f
    constructor
    · rintro ⟨F, rfl⟩
      exact ⟨fun _ _ h ↦ F.monotone h, F.value_unit, F.value_zero,
        F.value_directSum, F.value_tensorProduct⟩
    · rintro ⟨hm, hu, hz, hs, hp⟩
      exact ⟨⟨f, fun {Y X} ↦ hm Y X, hu, hz, hs, hp⟩, rfl⟩
  rw [hrange]
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun Y ↦ isClosed_iInter fun X ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_apply X) (continuous_apply Y)).inter ?_
  refine (isClosed_eq (continuous_apply unit) continuous_const).inter ?_
  refine (isClosed_iInter fun T ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_apply T) continuous_const).inter ?_
  exact (isClosed_iInter fun T ↦ isClosed_iInter fun U ↦ isClosed_eq
    (continuous_apply (directSum T U)) ((continuous_apply T).add (continuous_apply U))).inter
    (isClosed_iInter fun T ↦ isClosed_iInter fun U ↦ isClosed_eq
      (continuous_apply (tensorProduct T U)) ((continuous_apply T).mul (continuous_apply U)))

/-- The spectrum of tensors on a finite nonempty party set is compact for the
topology of pointwise convergence. -/
theorem isCompact_range_value [Nonempty J] : IsCompact (range (value (k := k) (J := J))) := by
  let bound (T : Tensor.{u,v,0} k J) : ℝ≥0 := ↑(∏ j, Fintype.card (T.Basis j) : ℕ)
  have hc := isCompact_pi_infinite (fun T ↦ isCompact_Icc (a := (0 : ℝ≥0)) (b := bound T))
  apply hc.of_isClosed_subset isClosed_range_value
  rintro _ ⟨F, rfl⟩ T
  exact ⟨zero_le, F.value_le_basis_product T⟩

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ConfigurationLimits
section
/-! # Limits of scaled finite spectral configurations

The compactness step in Lemma 2.3 uses a positive lower bound on the diameter
of a normalized configuration. For a fixed set of `k ≥ 2` used parties, the
spanning-tree estimate supplies the lower bound `1 / (k - 1)`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Set
open scoped Topology

/-- A nonzero coordinatewise limit of scaled configurations is realized by a
point of the same compact spectrum at a positive scale. The coordinates can
be the ordered pairs of a finite label set. -/
theorem exists_scaled_configuration_limit {ι K : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace K] {spectrum : Set K} (hcompact : IsCompact spectrum)
    (wire : K → ι → ℝ) (hwire : ∀ i, Continuous (fun k ↦ wire k i))
    {x : ℕ → K} {r : ℕ → ℝ} (hx : ∀ m, x m ∈ spectrum) (hr : ∀ m, 0 ≤ r m)
    {δ : ℝ} (hδ : 0 < δ)
    (hnorm : ∀ m, δ ≤ Finset.univ.sup' Finset.univ_nonempty (wire (x m)))
    {v : ι → ℝ} (hv : v ≠ 0)
    (hlim : ∀ i, Tendsto (fun m ↦ r m * wire (x m) i) atTop (𝓝 (v i))) :
    ∃ k ∈ spectrum, ∃ t : ℝ, 0 < t ∧ ∀ i, t * wire k i = v i := by
  classical
  let diameter (y : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty y
  have hdiam : Tendsto (fun m ↦ diameter (fun i ↦ r m * wire (x m) i)) atTop
      (𝓝 (diameter v)) :=
    Tendsto.finset_sup'_nhds_apply Finset.univ_nonempty fun i _ ↦ hlim i
  obtain ⟨U, hU⟩ := hdiam.bddAbove_range
  have hscale (m : ℕ) : r m ∈ Icc 0 (U / δ) := by
    obtain ⟨i, hi, hiδ⟩ := (Finset.le_sup'_iff Finset.univ_nonempty).mp (hnorm m)
    refine ⟨hr m, (le_div_iff₀ hδ).2 ?_⟩
    calc
      r m * δ ≤ r m * wire (x m) i := mul_le_mul_of_nonneg_left hiδ (hr m)
      _ ≤ diameter (fun j ↦ r m * wire (x m) j) := Finset.le_sup' (fun j ↦ r m * wire (x m) j) hi
      _ ≤ U := hU ⟨m, rfl⟩
  let realize (p : K × ℝ) : ι → ℝ := fun i ↦ p.2 * wire p.1 i
  have hrealize : Continuous realize := continuous_pi fun i ↦
    continuous_snd.mul ((hwire i).comp continuous_fst)
  have hclosed : IsClosed (realize '' (spectrum ×ˢ Icc 0 (U / δ))) :=
    ((hcompact.prod isCompact_Icc).image hrealize).isClosed
  have hmem := hclosed.mem_of_tendsto (tendsto_pi_nhds.mpr hlim) <|
    Eventually.of_forall fun m ↦ ⟨(x m, r m), ⟨hx m, hscale m⟩, rfl⟩
  obtain ⟨⟨k, t⟩, ⟨hk, ht⟩, heq⟩ := hmem
  refine ⟨k, hk, t, lt_of_le_of_ne ht.1 ?_, fun i ↦ congrFun heq i⟩
  rintro rfl
  apply hv
  funext i
  simpa [realize] using congrFun heq.symm i

end Spectral

namespace WireTensor.SpectralPoint

open Filter Set
open scoped NNReal Topology

universe u v

variable {k : Type u} [Field k] {J : Type v} [Fintype J] [Nonempty J]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A nonzero coordinatewise limit of normalized configurations on fixed
parties is realized on the same parties. Labels may repeat. -/
theorem exists_wire_configuration_limit (label : ι → J) (F : ℕ → SpectralPoint k J)
    {r : ℕ → ℝ} (hr : ∀ m, 0 ≤ r m) {δ : ℝ} (hδ : 0 < δ)
    (hnorm : ∀ m, δ ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : ι × ι ↦ (F m).wireDistance (label i.1) (label i.2)))
    {d : ι × ι → ℝ} (hd : d ≠ 0)
    (hlim : ∀ i : ι × ι, Tendsto (fun m ↦ r m * (F m).wireDistance (label i.1) (label i.2))
      atTop (𝓝 (d i))) :
    ∃ G : SpectralPoint k J, ∃ t : ℝ, 0 < t ∧ ∀ i : ι × ι,
      t * G.wireDistance (label i.1) (label i.2) = d i := by
  let extended (g : Tensor.{u,v,0} k J → ℝ≥0) (i : ι × ι) :=
    Real.logb 2 (max 1 (g (wire (label i.1) (label i.2) (Fin 2)) : ℝ))
  have hcontinuous (i : ι × ι) : Continuous (extended · i) := by
    let W := wire (k := k) (label i.1) (label i.2) (Fin 2)
    have hW : Continuous (fun g : Tensor.{u,v,0} k J → ℝ≥0 ↦ (g W : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_apply W)
    exact (continuous_const.max hW).logb
      fun _ ↦ (zero_lt_one.trans_le (le_max_left 1 _)).ne'
  have hdist (G : SpectralPoint k J) (i : ι × ι) :
      extended G.value i = G.wireDistance (label i.1) (label i.2) := by
    change Real.logb 2 (max 1 (G.wireDimension (label i.1) (label i.2) 2)) = _
    rw [max_eq_right (G.one_le_wireDimension _ _ (by decide))]
    rfl
  obtain ⟨_, ⟨G, rfl⟩, t, ht, hGt⟩ := VPVNP.Spectral.exists_scaled_configuration_limit
    (isCompact_range_value (k := k) (J := J)) extended hcontinuous
    (x := fun m ↦ (F m).value) (fun m ↦ mem_range_self (F m)) hr hδ
    (by simpa only [hdist] using hnorm) hd (by simpa only [hdist] using hlim)
  exact ⟨G, t, ht, by simpa only [hdist] using hGt⟩

/-- A matrix of labeled wire distances realized at one spectral point and one
positive common scale. -/
def Realizes (k : Type u) [Field k] {J : Type v} [Fintype J] {ι : Type*}
    (label : ι → J) (d : ι × ι → ℝ) : Prop :=
  ∃ G : SpectralPoint k J, ∃ t : ℝ, 0 < t ∧ ∀ i : ι × ι,
    t * G.wireDistance (label i.1) (label i.2) = d i

omit [Fintype ι] in
/-- After normalization on the used parties, there are finitely many label
patterns. One pattern occurs along an infinite subsequence, so its spectrum
realizes the nonzero limiting configuration. -/
theorem realizes_limit_of_finite_patterns [Finite ι] {P : Type*} [Finite P] (parties : P → Type v)
    [∀ p, Fintype (parties p)] (labels : ∀ p, ι → parties p)
    (hcover : ∀ p, Function.Surjective (labels p)) {d : ι × ι → ℝ} (hd : d ≠ 0)
    (seq : ℕ → ι × ι → ℝ) (hseq : ∃ᶠ m in atTop, ∃ p, Realizes k (labels p) (seq m))
    (hlim : ∀ i, Tendsto (fun m ↦ seq m i) atTop (𝓝 (d i))) :
    ∃ p, Realizes k (labels p) d := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨p, hp⟩ := frequently_exists.mp hseq
  obtain ⟨φ, hφ, hreal⟩ := extraction_of_frequently_atTop hp
  choose G r hr heq using hreal
  have : Nonempty (parties p) := ⟨labels p Classical.ofNonempty⟩
  have hsub (i : ι × ι) : Tendsto
      (fun m ↦ r m * (G m).wireDistance (labels p i.1) (labels p i.2)) atTop (𝓝 (d i)) :=
    ((hlim i).comp hφ.tendsto_atTop).congr fun m ↦ (heq m i).symm
  have hcard := Fintype.one_lt_card_iff_nontrivial.mpr (G 0).nontrivial_parties
  have hden : 0 < (Fintype.card (parties p) : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hcard)
  exact ⟨p, exists_wire_configuration_limit (labels p) G (fun m ↦ (hr m).le)
    (one_div_pos.mpr hden) (fun m ↦ (G m).inv_card_sub_one_le_wire_diameter _ (hcover p) hcard)
    hd hsub⟩

omit [Nonempty J] [Fintype ι] [Nonempty ι] in
/-- Repeating one party realizes the zero configuration at unit scale. -/
theorem zero_wire_configuration (G : SpectralPoint k J) (a : J) :
    ∃ label : ι → J, ∀ i : ι × ι, G.wireDistance (label i.1) (label i.2) = 0 :=
  ⟨fun _ ↦ a, fun _ ↦ G.wireDistance_self a⟩

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralRelabel
section
/-!
# Relabeling the parties of a spectral point

In Lemma 2.3 of *VP and VNP differ over every field*, the parties used by a
fixed pattern of labels are identified across different realizations. A
bijection of party sets transports all local restrictions and both tensor
operations, so it gives a spectral point with the corresponding wire distances.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v v' w

namespace WireTensor

variable {k : Type u} {J : Type v} {R : Type v'}

/-- Use a bijection to rename every party of a tensor. The finite local bases
are the same bases, indexed by the new party names. -/
def relabelTensor (e : J ≃ R) (T : Tensor.{u,v',w} k R) : Tensor.{u,v,w} k J where
  Basis j := T.Basis (e j)
  finiteBasis j := T.finiteBasis (e j)
  coeff x := T.coeff (Equiv.piCongrLeft T.Basis e x)

private theorem relabelTensor_coeff (e : J ≃ R) (T : Tensor.{u,v',w} k R)
    (x : (r : R) → T.Basis r) :
    (relabelTensor e T).coeff (fun j ↦ x (e j)) = T.coeff x :=
  congrArg T.coeff ((Equiv.piCongrLeft T.Basis e).apply_symm_apply x)

section
variable [CommSemiring k] [Fintype J] [Fintype R]

/-- Local contractions agree after reindexing the sum of basis assignments and
the product of local matrix entries. -/
private theorem applyLocal_relabel (e : J ≃ R) {B C : R → Type*} [∀ r, Fintype (B r)]
    (L : ∀ r, C r → B r → k) (f : Array k B) (c : (r : R) → C r) :
    applyLocal (B := fun j ↦ B (e j)) (C := fun j ↦ C (e j))
      (fun j ↦ L (e j)) (fun b ↦ f (Equiv.piCongrLeft B e b)) (fun j ↦ c (e j)) =
      applyLocal L f c := by
  classical
  unfold applyLocal
  symm
  apply Fintype.sum_equiv (Equiv.piCongrLeft B e).symm
  intro b
  simp only [Equiv.apply_symm_apply, Equiv.piCongrLeft_symm_apply]
  exact congrArg (· * f b) (e.prod_comp (fun r ↦ L r (c r) (b r))).symm

theorem Restricts.relabelTensor {T U : Tensor.{u,v',w} k R} (h : Restricts T U) (e : J ≃ R) :
    Restricts (relabelTensor e T) (relabelTensor e U) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨fun j ↦ L (e j), ?_⟩
  funext x
  obtain ⟨c, rfl⟩ := (Equiv.piCongrLeft U.Basis e).symm.surjective x
  exact (applyLocal_relabel e L T.coeff c).trans ((congrFun hL c).trans (relabelTensor_coeff e U c).symm)

theorem relabelTensor_directSum (e : J ≃ R) (T U : Tensor.{u,v',w} k R) :
    Restricts (relabelTensor e (directSum T U)) (directSum (relabelTensor e T) (relabelTensor e U)) ∧
    Restricts (directSum (relabelTensor e T) (relabelTensor e U)) (relabelTensor e (directSum T U)) := by
  classical
  apply restricts_of_reindex (T := relabelTensor e (directSum T U))
    (U := directSum (relabelTensor e T) (relabelTensor e U)) (fun _ ↦ Equiv.refl _)
  intro x
  obtain ⟨c, rfl⟩ := (Equiv.piCongrLeft (fun r ↦ T.Basis r ⊕ U.Basis r) e).symm.surjective x
  have h₁ := applyLocal_relabel e (fun r (c : T.Basis r ⊕ U.Basis r) b ↦
    if c = Sum.inl b then 1 else 0) T.coeff c
  have h₂ := applyLocal_relabel e (fun r (c : T.Basis r ⊕ U.Basis r) b ↦
    if c = Sum.inr b then 1 else 0) U.coeff c
  exact (congrArg₂ (· + ·) h₁ h₂).trans (relabelTensor_coeff e (directSum T U) c).symm

omit [Fintype R] in
theorem relabelTensor_tensorProduct (e : J ≃ R) (T U : Tensor.{u,v',w} k R) :
    Restricts (relabelTensor e (tensorProduct T U)) (tensorProduct (relabelTensor e T) (relabelTensor e U)) ∧
    Restricts (tensorProduct (relabelTensor e T) (relabelTensor e U)) (relabelTensor e (tensorProduct T U)) := by
  apply restricts_of_reindex (T := relabelTensor e (tensorProduct T U))
    (U := tensorProduct (relabelTensor e T) (relabelTensor e U)) (fun _ ↦ Equiv.refl _)
  intro x
  obtain ⟨c, rfl⟩ := (Equiv.piCongrLeft (fun r ↦ T.Basis r × U.Basis r) e).symm.surjective x
  exact (congrArg₂ (· * ·) (relabelTensor_coeff e T (fun r ↦ (c r).1))
    (relabelTensor_coeff e U (fun r ↦ (c r).2))).trans (relabelTensor_coeff e (tensorProduct T U) c).symm

omit [Fintype R] in
private theorem relabelTensor_wire (e : J ≃ R) (a b : J) (I : Type w) [Fintype I] :
    Restricts (relabelTensor e (wire (k := k) (e a) (e b) I)) (wire a b I) ∧
    Restricts (wire (k := k) a b I) (relabelTensor e (wire (e a) (e b) I)) := by
  let q (j a : J) : (j = a → I) ≃ (e j = e a → I) :=
    { toFun := fun f h ↦ f (e.injective h)
      invFun := fun f h ↦ f (congrArg e h)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex (fun j ↦ (q j a).prodCongr (q j b))
  intro x
  let B (r : R) := (r = e a → I) × (r = e b → I)
  let y (j : J) : B (e j) := (q j a (x j).1, q j b (x j).2)
  classical
  change (if (x a).1 rfl = (x b).2 rfl then (1 : k) else 0) =
    if (Equiv.piCongrLeft B e y (e a)).1 rfl = (Equiv.piCongrLeft B e y (e b)).2 rfl then 1 else 0
  rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
  rfl
end

namespace SpectralPoint
variable [Field k] [Fintype J] [Fintype R]

/-- Pull a spectral point back along a bijection of its party labels. -/
noncomputable def relabel (F : SpectralPoint k J) (e : R ≃ J) : SpectralPoint k R where
  value T := F.value (relabelTensor e.symm T)
  monotone h := F.monotone (h.relabelTensor e.symm)
  value_unit := F.value_unit
  value_zero T h := F.value_zero _ (funext fun x ↦ congrFun h (Equiv.piCongrLeft T.Basis e.symm x))
  value_directSum T U := (F.value_eq_of_mutual (relabelTensor_directSum e.symm T U)).trans
    (F.value_directSum _ _)
  value_tensorProduct T U := (F.value_eq_of_mutual (relabelTensor_tensorProduct e.symm T U)).trans
    (F.value_tensorProduct _ _)

/-- Wire distances follow the party labels under a bijection. -/
theorem wireDistance_relabel (F : SpectralPoint k J) (e : R ≃ J) (a b : R) :
    (F.relabel e).wireDistance a b = F.wireDistance (e a) (e b) := by
  have h := relabelTensor_wire (k := k) e.symm (e a) (e b) (Fin 2)
  simp only [Equiv.symm_apply_apply] at h
  exact congrArg (fun v : NNReal ↦ Real.log v / Real.log 2) (F.value_eq_of_mutual h)

end SpectralPoint
end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StarContraction
section
/-!
# Transport of a center covector

For the extension in Theorem 2.4, a covector on the output of a restriction
pulls back through the matrix at the new party. The matrices at the old
parties act after this contraction. Direct sums split the pulled-back
covector into its two coordinate blocks. An embedded old tensor has a
singleton center basis, so it factors through an arbitrary contraction.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w w'

namespace WireTensor

variable {k : Type u} {J : Type v} [CommSemiring k]

section Local

variable [Fintype J]

/-- The center covector pulled back through a local restriction matrix. -/
def pullCovector {A B : Type*} [Fintype B] (L : B → A → k) (ξ : B → k) (a : A) : k :=
  ∑ b, ξ b * L b a

open scoped Classical in
/-- Split the center index out of a sum over all local basis tuples. -/
private theorem sum_withCenter {A : Option J → Type*} [∀ j, Fintype (A j)]
    (f : ((j : Option J) → A j) → k) :
    ∑ a, f a = ∑ t, ∑ b : (j : J) → A (some j), f (withCenter t b) := by
  classical
  rw [← Fintype.sum_prod_type']
  refine ((Equiv.piOptionEquivProd (β := A)).symm.sum_comp f).symm.trans ?_
  apply Finset.sum_congr rfl
  intro z _
  apply congrArg f
  funext j
  cases j <;> rfl

/-- The matrix at the center acts on its covector, and all other matrices act
on the resulting old-party array. -/
theorem contractCenter_applyLocal {A : Option J → Type w} {B : Option J → Type w'}
    [a : ∀ j, Fintype (A j)] [b : ∀ j, Fintype (B j)]
    (L : ∀ j, B j → A j → k) (T : Array k A) (ξ : B none → k) :
    (contractCenter (.mk B b (applyLocal L T)) ξ).coeff =
      applyLocal (fun j ↦ L (some j))
        (contractCenter (.mk A a T) (pullCovector (L none) ξ)).coeff := by
  classical
  funext x
  change (j : J) → B (some j) at x
  simp only [contractCenter, applyLocal, pullCovector]
  have split (c : B none) := sum_withCenter (A := A)
    (fun z ↦ (∏ j, L j (withCenter c x j) (z j)) * T z)
  calc
    _ = ∑ c, ξ c * ∑ t, ∑ y : (j : J) → A (some j),
          (∏ j, L j (withCenter c x j) (withCenter t y j)) * T (withCenter t y) := by
      apply Finset.sum_congr rfl
      intro c _
      apply congrArg (ξ c * ·)
      convert! split c using 2
      ext z
      simp
    _ = _ := ?_
  simp_rw [Fintype.prod_option]
  simp only [withCenter, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun y t ↦
    ∑ c, (∏ j, L (some j) (x j) (y j)) * (ξ c * L none c t * T (withCenter t y)))]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro c _
  ac_rfl

/-- Every contraction of the demand tensor is obtained by restricting a
contraction of the supply tensor. The pulled-back covector can be entangled
across all factors at the center. -/
theorem contractCenter_restricts {Y : Tensor.{u,v,w} k (Option J)}
    {X : Tensor.{u,v,w'} k (Option J)} (h : Restricts Y X) (ξ : X.Basis none → k) :
    ∃ η, Restricts (contractCenter Y η) (contractCenter X ξ) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨pullCovector (L none) ξ, fun j ↦ L (some j), ?_⟩
  have hcoeff := (contractCenter_applyLocal L Y.coeff ξ).symm
  rw [hL] at hcoeff
  exact hcoeff

/-- Each coordinate block of the center covector contracts its own summand.
The old-party bases still form a direct sum. -/
theorem contractCenter_directSum (T : Tensor.{u,v,w} k (Option J))
    (U : Tensor.{u,v,w'} k (Option J)) (ξ : (directSum T U).Basis none → k) :
    contractCenter (directSum T U) ξ =
      directSum (contractCenter T (fun x ↦ ξ (.inl x))) (contractCenter U (fun y ↦ ξ (.inr y))) := by
  classical
  let B (j : Option J) := T.Basis j ⊕ U.Basis j
  let l (j : Option J) (c : B j) (x : T.Basis j) : k := if c = Sum.inl x then 1 else 0
  let r (j : Option J) (c : B j) (x : U.Basis j) : k := if c = Sum.inr x then 1 else 0
  have hl : pullCovector (l none) ξ = fun x ↦ ξ (.inl x) := by
    funext x
    unfold pullCovector
    rw [Finset.sum_eq_single (Sum.inl x)]
    · simp [l]
    · intro z _ hz
      simp [l, hz]
    · simp
  have hr : pullCovector (r none) ξ = fun y ↦ ξ (.inr y) := by
    funext y
    unfold pullCovector
    rw [Finset.sum_eq_single (Sum.inr y)]
    · simp [r]
    · intro z _ hz
      simp [r, hz]
    · simp
  have hlt := contractCenter_applyLocal l T.coeff ξ
  have hrt := contractCenter_applyLocal r U.coeff ξ
  rw [hl] at hlt
  rw [hr] at hrt
  unfold contractCenter directSum
  congr 1
  funext x
  change (j : J) → B (some j) at x
  change (∑ c, ξ c * ((applyLocal l T.coeff) (withCenter c x) +
      (applyLocal r U.coeff) (withCenter c x))) = _
  simp only [mul_add, Finset.sum_add_distrib, Pi.add_apply]
  exact congrArg₂ (· + ·) (congrFun hlt x) (congrFun hrt x)

/-- The old-party maps after restricting an extended direct sum act on the
contracted branches separately, with ordinary addition of their output arrays. -/
theorem contractCenter_restricted_directSum (T : Tensor.{u,v,w} k (Option J))
    (U : Tensor.{u,v,w'} k (Option J)) {X : Tensor k (Option J)}
    (h : Restricts (directSum T U) X) (ξ : X.Basis none → k) :
    ∃ (η : T.Basis none → k) (θ : U.Basis none → k)
        (L : ∀ j : J, X.Basis (some j) → T.Basis (some j) → k)
        (M : ∀ j : J, X.Basis (some j) → U.Basis (some j) → k),
      (contractCenter X ξ).coeff =
        applyLocal L (contractCenter T η).coeff + applyLocal M (contractCenter U θ).coeff := by
  obtain ⟨γ, hγ⟩ := contractCenter_restricts h ξ
  rw [contractCenter_directSum] at hγ
  obtain ⟨K, hK⟩ := hγ
  refine ⟨_, _, _, _, hK.symm.trans (applyLocal_directSum _ _ K)⟩

/-- An extended tensor can supply any center contraction with the trivial leg
restored. This lets an extending spectral point bound the old spectral value
of every contraction. -/
theorem restricts_embedOld_contractCenter (T : Tensor.{u,v,w} k (Option J))
    (ξ : T.Basis none → k) : Restricts T (embedOld (contractCenter T ξ)) := by
  classical
  let L (j : Option J) : (embedOld (contractCenter T ξ)).Basis j → T.Basis j → k :=
    match j with
    | none => fun _ t ↦ ξ t
    | some i => fun c t ↦ if c = t then 1 else 0
  refine ⟨L, ?_⟩
  funext x
  unfold applyLocal
  calc
    _ = ∑ t, ∑ y : (j : J) → T.Basis (some j),
          (∏ j, L j (x j) (withCenter t y j)) * T.coeff (withCenter t y) := by
      convert! sum_withCenter (A := T.Basis) (fun z ↦ (∏ j, L j (x j) (z j)) * T.coeff z) using 2
      ext z
      simp
    _ = _ := by
      let y₀ : (j : J) → T.Basis (some j) := fun j ↦ x (some j)
      simp only [Fintype.prod_option, L, withCenter, embedOld, contractCenter]
      apply Finset.sum_congr rfl
      intro t _
      change (∑ y, (ξ t * ∏ j, if y₀ j = y j then 1 else 0) * T.coeff (withCenter t y)) =
        ξ t * T.coeff (withCenter t y₀)
      simp [Fintype.prod_boole, ← funext_iff, mul_ite, ite_mul]

/-- Adding a trivial party preserves local restriction. -/
theorem embedOld_restricts {T : Tensor.{u,v,w} k J} {U : Tensor.{u,v,w'} k J}
    (h : Restricts T U) : Restricts (embedOld T) (embedOld U) := by
  classical
  obtain ⟨L, hL⟩ := h
  let M (j : Option J) : (embedOld U).Basis j → (embedOld T).Basis j → k :=
    match j with
    | none => fun _ _ ↦ 1
    | some i => L i
  refine ⟨M, ?_⟩
  funext x
  unfold applyLocal
  calc
    _ = ∑ t, ∑ y : (j : J) → (embedOld T).Basis (some j),
          (∏ j, M j (x j) (withCenter t y j)) * (embedOld T).coeff (withCenter t y) := by
      convert! sum_withCenter (A := (embedOld T).Basis)
        (fun z ↦ (∏ j, M j (x j) (z j)) * (embedOld T).coeff z) using 2
      ext z
      simp
    _ = _ := by
      change (∑ t : PUnit, ∑ y : (j : J) → T.Basis j,
        (∏ j, M j (x j) (withCenter t y j)) * (embedOld T).coeff (withCenter t y)) = _
      simpa only [Fintype.sum_unique, Fintype.prod_option, M, withCenter, embedOld, one_mul, applyLocal] using
        congrFun hL (fun j ↦ x (some j))

/-- Parallel products of embedded old tensors differ from the embedded
product only by the canonical bijection of their singleton center bases. -/
theorem embedOld_product_mutual (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J) :
    Restricts (embedOld (tensorProduct T U)) (tensorProduct (embedOld T) (embedOld U)) ∧
      Restricts (tensorProduct (embedOld T) (embedOld U)) (embedOld (tensorProduct T U)) := by
  let e (j : Option J) : (tensorProduct (embedOld T) (embedOld U)).Basis j ≃
      (embedOld (tensorProduct T U)).Basis j :=
    match j with
    | none => (⟨fun _ ↦ .unit, fun _ ↦ (.unit, .unit), fun p ↦ by cases p; rfl,
        fun _ ↦ rfl⟩ : (PUnit × PUnit) ≃ PUnit)
    | some _ => Equiv.refl _
  exact restricts_of_reindex e (fun _ ↦ rfl)

end Local

/-- Evaluating the embedded singleton leg at one returns the old tensor. -/
theorem contractCenter_embedOld_one (T : Tensor.{u,v,w} k J) :
    contractCenter (embedOld T) (fun _ ↦ 1) = T := by
  cases T with
  | mk A a T =>
    unfold contractCenter embedOld
    congr 1
    funext x
    change (∑ _ : PUnit.{w+1}, 1 * T x) = T x
    rw [Fintype.sum_unique, one_mul]

/-- A scalar multiple of an old tensor is a local restriction: one old
party absorbs the scalar into its identity matrix. -/
theorem restricts_contractCenter_embedOld [Fintype J] [Nonempty J]
    (T : Tensor.{u,v,w} k J) (ξ : (embedOld T).Basis none → k) :
    Restricts T (contractCenter (embedOld T) ξ) := by
  classical
  let p : J := Classical.choice inferInstance
  let L (j : J) (c b : T.Basis j) : k :=
    if c = b then (if j = p then ξ PUnit.unit else 1) else 0
  refine ⟨L, ?_⟩
  funext x
  change (j : J) → T.Basis j at x
  change (∑ b, (∏ j, L j (x j) (b j)) * T.coeff b) =
    ∑ t : PUnit.{w+1}, ξ t * T.coeff x
  rw [Finset.sum_eq_single x, Fintype.sum_unique]
  · simp [L, Finset.prod_ite_eq']
  · intro b _ hb
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ b j := Classical.not_forall.mp (fun he ↦ hb (funext he).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [L, hj]), zero_mul]
  · simp

/-- A general covector on the center leg of an old tensor times an extended
tensor leaves the old tensor intact. -/
theorem contractCenter_old_product (T : Tensor.{u,v,w} k J)
    (U : Tensor.{u,v,w'} k (Option J)) (ξ : (tensorProduct (embedOld T) U).Basis none → k) :
    contractCenter (tensorProduct (embedOld T) U) ξ =
      tensorProduct T (contractCenter U (fun y ↦ ξ (PUnit.unit, y))) := by
  classical
  unfold contractCenter tensorProduct embedOld
  congr 1
  funext x
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, Finset.mul_sum, withCenter, mul_left_comm]
  apply Finset.sum_congr rfl
  intro y _
  congr 2
  apply congrArg U.coeff
  funext j
  cases j <;> rfl

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ContractionValue
section
/-!
# Supremum of spectral values of center contractions

In the proof of Theorem 2.4 of *VP and VNP differ over every field*, the
center contraction may use any covector, including on products of several
wires. Its supremal spectral value is monotone under local restrictions.
Direct sums separate into independent blocks, and an embedded old factor
can be evaluated separately.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor.SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- Supremum over all covectors on the center, before acting at the old parties. -/
noncomputable def contractionValue (T : Tensor.{u,v,0} k (Option J)) : ℝ≥0 :=
  ⨆ ξ, F.value (contractCenter T ξ)

/-- A common bound for all contractions depends only on the dimensions at the old parties. -/
theorem contractionValues_bddAbove [Nonempty J] (T : Tensor.{u,v,0} k (Option J)) :
    BddAbove (Set.range (fun ξ ↦ F.value (contractCenter T ξ))) := by
  refine ⟨((∏ j : J, Fintype.card (T.Basis (some j)) : ℕ) : ℝ≥0), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact F.value_le_basis_product (contractCenter T ξ)

variable [Nonempty J]

theorem value_le_contractionValue (T : Tensor.{u,v,0} k (Option J)) (ξ : T.Basis none → k) :
    F.value (contractCenter T ξ) ≤ F.contractionValue T :=
  le_ciSup (F.contractionValues_bddAbove T) ξ

theorem contractionValue_le_basis_product (T : Tensor.{u,v,0} k (Option J)) :
    F.contractionValue T ≤ (∏ j : J, Fintype.card (T.Basis (some j)) : ℕ) :=
  ciSup_le fun ξ ↦ F.value_le_basis_product (contractCenter T ξ)

/-- The real least upper bound used in the root-limit estimates. -/
theorem isLUB_contractionValue (T : Tensor.{u,v,0} k (Option J)) :
    IsLUB (Set.range (fun ξ ↦ (F.value (contractCenter T ξ) : ℝ))) (F.contractionValue T : ℝ) := by
  rw [contractionValue, NNReal.coe_iSup]
  apply isLUB_ciSup
  refine ⟨(F.contractionValue T : ℝ), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact NNReal.coe_le_coe.mpr (F.value_le_contractionValue T ξ)

/-- A restriction can only decrease the supremal contraction value. -/
theorem contractionValue_mono {Y X : Tensor.{u,v,0} k (Option J)} (h : Restricts Y X) :
    F.contractionValue X ≤ F.contractionValue Y := by
  apply ciSup_le
  intro ξ
  obtain ⟨η, hη⟩ := contractCenter_restricts h ξ
  exact (F.monotone hη).trans (F.value_le_contractionValue Y η)

omit [Nonempty J] in
/-- Each contraction of a zero array is zero. -/
theorem contractionValue_zero (T : Tensor.{u,v,0} k (Option J)) (hT : T.coeff = 0) :
    F.contractionValue T = 0 := by
  apply le_antisymm _ bot_le
  apply ciSup_le
  intro ξ
  apply (F.value_zero _ ?_).le
  funext x
  simp [contractCenter, hT]

/-- Contracting the unit by the all-ones covector attains the dimensional upper bound. -/
theorem contractionValue_unit : F.contractionValue unit = 1 := by
  apply le_antisymm
  · refine (F.contractionValue_le_basis_product _).trans_eq ?_
    change ((∏ _ : J, Fintype.card PUnit.{1} : ℕ) : ℝ≥0) = 1
    simp
  · have hu : contractCenter (unit.{u,v,0} (k := k) (J := Option J)) (fun _ ↦ 1) = unit := by
      unfold contractCenter unit
      congr 1
      funext x
      simp
    rw [← F.value_unit, ← hu]
    exact F.value_le_contractionValue _ _

/-- A nonzero extended tensor has a center contraction of supremal value at least one. -/
theorem one_le_contractionValue (T : Tensor.{u,v,0} k (Option J)) (hT : T.coeff ≠ 0) :
    1 ≤ F.contractionValue T := by
  rw [← F.contractionValue_unit]
  exact F.contractionValue_mono (restricts_unit_of_ne_zero T hT)

/-- The two blocks of the center admit independent covectors, so the
supremum of contractions is additive on direct sums. -/
theorem contractionValue_directSum (T U : Tensor.{u,v,0} k (Option J)) :
    F.contractionValue (directSum T U) = F.contractionValue T + F.contractionValue U := by
  apply le_antisymm
  · apply ciSup_le
    intro ξ
    rw [contractCenter_directSum, F.value_directSum]
    exact add_le_add (F.value_le_contractionValue T _) (F.value_le_contractionValue U _)
  · apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_add, contractionValue, NNReal.coe_iSup]
    apply ciSup_add_ciSup_le
    intro ξ η
    have h := F.value_le_contractionValue (directSum T U) (Sum.elim ξ η)
    rw [contractCenter_directSum T U (Sum.elim ξ η), F.value_directSum] at h
    change F.value (contractCenter T ξ) + F.value (contractCenter U η) ≤ F.contractionValue _ at h
    simpa only [contractionValue, NNReal.coe_iSup, NNReal.coe_add] using (NNReal.coe_le_coe.mpr h)

omit [Nonempty J] in
/-- A spectral extension dominates every old contraction of an extended tensor. -/
theorem contractionValue_le_extension (H : SpectralPoint k (Option J))
    (hH : ∀ T, H.value (embedOld T) = F.value T) (U : Tensor.{u,v,0} k (Option J)) :
    F.contractionValue U ≤ H.value U := by
  apply ciSup_le
  intro ξ
  rw [← hH]
  exact H.monotone (restricts_embedOld_contractCenter U ξ)

/-- The unit center leg on an embedded old tensor can be contracted with coefficient one. -/
theorem contractionValue_embedOld (T : Tensor.{u,v,0} k J) :
    F.contractionValue (embedOld T) = F.value T := by
  apply le_antisymm
  · exact ciSup_le fun ξ ↦ F.monotone (restricts_contractCenter_embedOld T ξ)
  · have h := F.value_le_contractionValue (embedOld T) (fun _ ↦ 1)
    rwa [contractCenter_embedOld_one] at h

/-- Embedded old tensors multiply the contraction value by their spectral value. -/
theorem contractionValue_old_product (T : Tensor.{u,v,0} k J) (U : Tensor.{u,v,0} k (Option J)) :
    F.contractionValue (tensorProduct (embedOld T) U) = F.value T * F.contractionValue U := by
  apply le_antisymm
  · apply ciSup_le
    intro ξ
    rw [contractCenter_old_product, F.value_tensorProduct]
    exact mul_le_mul_right (F.value_le_contractionValue U _) _
  · apply NNReal.mul_iSup_le
    intro η
    have h := F.value_le_contractionValue (tensorProduct (embedOld T) U) (fun z ↦ η z.2)
    rwa [contractCenter_old_product, F.value_tensorProduct] at h

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.BalancedCoefficients
section
/-!
# Splitting a coefficient over a cut of the parties

In §4 of *VP and VNP differ over every field*, a homogeneous product contributes
to the coefficient tensor through a sum of products across party cuts. Choosing one
variable at each party makes the queried monomial squarefree. The degree of the first
factor fixes the size of the first side of the cut.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {I J R : Type*}

/-- Exponent vector selecting the variable `(i, a i)` for each party `i ∈ S`. -/
noncomputable def partyExponent (S : Finset I) (a : I → J) : (I × J) →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single (i, a i) 1

/-- An exponent on one side of the cut depends only on assignments on that side. -/
theorem partyExponent_congr (S : Finset I) {a b : I → J} (h : ∀ i ∈ S, a i = b i) :
    partyExponent S a = partyExponent S b := by
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]

@[simp] theorem degree_partyExponent (S : Finset I) (a : I → J) :
    (partyExponent S a).degree = S.card := by
  simp [partyExponent, Finsupp.degree_single]

variable [CommSemiring R] [Fintype I] [DecidableEq I]

/-- Coefficient of a product on all parties, expressed as a sum over cuts of the
parties themselves. Each term uses the assignments on its respective sides. -/
theorem coeff_mul_partyExponent (f g : MvPolynomial (I × J) R) (a : I → J) :
    (f * g).coeff (partyExponent Finset.univ a) =
      ∑ S : Finset I, f.coeff (partyExponent S a) * g.coeff (partyExponent Sᶜ a) := by
  classical
  let e : I ↪ I × J := ⟨fun i ↦ (i, a i), fun _ _ h ↦ congrArg Prod.fst h⟩
  have hdeg (S : Finset I) : partyExponent S a = squarefreeDegree (S.map e) := by
    simp only [partyExponent, squarefreeDegree, Finset.sum_map]
    rfl
  have hsets : (Finset.univ.map e).powerset = Finset.univ.image (Finset.map e) := by
    simp [Finset.map_eq_image, Finset.powerset_image]
    congr 1
    funext S
    exact (Finset.map_eq_image e S).symm
  rw [hdeg, coeff_mul_squarefree, hsets, Finset.sum_image]
  · refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.map_sdiff, ← hdeg, ← hdeg]
    rfl
  · exact fun _ _ _ _ h ↦ Finset.map_injective e h

/-- If the first factor is homogeneous of degree `d`, only cuts of size `d`
contribute. The product for each such cut is separated across its two sides. -/
theorem coeff_mul_partyExponent_homogeneous (f g : MvPolynomial (I × J) R) {d : ℕ}
    (hf : f.IsHomogeneous d) (a : I → J) :
    (f * g).coeff (partyExponent Finset.univ a) =
      ∑ S : Finset I with S.card = d,
        f.coeff (partyExponent S a) * g.coeff (partyExponent Sᶜ a) := by
  classical
  rw [coeff_mul_partyExponent, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S.card = d
  · simp [hS]
  · have hz : f.coeff (partyExponent S a) = 0 := by
      apply IsWeightedHomogeneous.coeff_eq_zero hf
      change Finsupp.weight (fun _ ↦ 1) (partyExponent S a) ≠ d
      rwa [← Finsupp.degree_eq_weight_one, degree_partyExponent]
    simp [hS, hz]

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.QueryControl
section


/-!
# Read a query bit on the literal machine's tape

A control records the remaining number of queries, the query-program state, and a phase.
Phase zero scans right until the blank immediately after the input. A query for suffix bit
`i` then moves left by `k - i` cells. Phase one reads the selected symbol and starts the next
query. The input and work tapes are preserved throughout the simulation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace QueryMachine

open UniversalMachine TableCompiler QueryTape

/-- Control state recording the remaining query budget, the query-program state, and the
tape-scan phase. -/
abbrev Control (t k : ℕ) (Q : Type*) := Fin (t + 1) × Q × Fin (k + 1)

/-- Decrease a bounded counter by one, saturating at zero. -/
def predFin {n : ℕ} (a : Fin (n + 1)) : Fin (n + 1) := ⟨a.val - 1, by omega⟩

/-- Distance from the blank after the payload to bit `i` of its `k`-bit suffix. -/
def offset {k : ℕ} (i : Fin k) : Fin (k + 1) := ⟨k - i.val, by omega⟩

variable {k : ℕ} {Q : Type*} (p : QueryProgram k Q) (t : ℕ)

/-- Start at the query program's initial state with all `t` queries available and scan phase
zero. -/
def start : Control t k Q := (Fin.last t, p.start, 0)

/-- Take one tape-control step toward the requested bit, branch on its value when reached, or
halt with the query result. -/
def command (c : Control t k Q) (a : Symbol) : Step (Control t k Q) :=
  let (r, q, phase) := c
  match p.step q with
  | .halt b => .halt b
  | .read i low high =>
    if r.val = 0 then .halt false else
    if phase.val = 0 then
      if a = 0 then .move (r, q, offset i) 1 else .move (r, q, 0) 2
    else if phase.val = 1 then .move (predFin r, if a = 2 then high else low, 0) 0
    else .move (r, q, predFin phase) 1

variable [Fintype Q]

/-- Compile the bounded binary query controller into the universal machine's instruction table. -/
noncomputable def machine : UniversalMachine.Program := compile (start p t) (command p t)

/-- Count accepting paths with the specified tick budget, control state, input-head position,
and initially blank work tape. -/
noncomputable def countAt (input : Word) (pos : ℕ) (c : Control t k Q) (ticks : ℕ) : ℕ :=
  paths (machine p t) ticks
    (running (start p t) c (atPosition input pos) (Turing.Tape.mk₁ []))

theorem countAt_step (input : Word) (pos : ℕ) (c : Control t k Q) (ticks : ℕ) :
    countAt p t input pos c (ticks + 1) =
      match command p t c (atPosition input pos).head with
      | .halt b => if b then 1 else 0
      | .move next dir => paths (machine p t) ticks
          (running (start p t) next (moveTape (atPosition input pos) dir) (Turing.Tape.mk₁ [])) :=
  by
    have h := paths_running_succ (start p t) (command p t) c (atPosition input pos) (Turing.Tape.mk₁ []) ticks
    cases hc : command p t c (atPosition input pos).head <;> simp only [hc] at h <;> exact h

end QueryMachine

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.QueryScan
section


/-!
# Traversal time for a payload query

The rightward scan stops on the blank after the entire input. The leftward scan
then counts down to phase one, when the selected payload bit is under the head.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace QueryMachine

open UniversalMachine TableCompiler QueryTape

variable {k : ℕ} {Q : Type*} [Fintype Q] (p : QueryProgram k Q) (t : ℕ) (input : Word)
  {r : Fin (t + 1)} {q : Q} {i : Fin k} {low high : Q}

/-- Phase zero scans each remaining input bit in one transition. -/
theorem scanRight (hr : r.val ≠ 0) (h : p.step q = .read i low high)
    (pos dist budget : ℕ) (hend : pos + dist = input.length) :
    countAt p t input pos (r, q, 0) (dist + budget) =
      countAt p t input input.length (r, q, 0) budget := by
  induction dist generalizing pos with
  | zero => simpa using congrArg (fun j => countAt p t input j (r, q, 0) budget) hend
  | succ dist ih =>
    have hpos : pos < input.length := by omega
    have hbit : (atPosition input pos).head ≠ 0 := by
      rw [head_atPosition_of_lt _ _ hpos]
      split <;> decide
    have hcommand : command p t (r, q, 0) (atPosition input pos).head =
        .move (r, q, 0) 2 := by simp [command, h, hr, hbit]
    rw [Nat.succ_add, countAt_step, hcommand]
    change paths (machine p t) (dist + budget)
      (running (start p t) (r, q, 0) ((atPosition input pos).move .right) _) = _
    rw [move_right_atPosition]
    exact ih (pos + 1) (by omega)

/-- Each left move lowers the phase counter by one until the read phase. -/
theorem scanLeft (hr : r.val ≠ 0) (h : p.step q = .read i low high)
    (base rem budget : ℕ) (hrem : rem + 1 < k + 1) :
    countAt p t input (base + rem) (r, q, ⟨rem + 1, hrem⟩) (rem + budget) =
      countAt p t input base (r, q, ⟨1, by omega⟩) budget := by
  induction rem with
  | zero => simp
  | succ rem ih =>
    have hprev : rem + 1 < k + 1 := by omega
    have hcommand (a : Symbol) : command p t (r, q, ⟨rem.succ + 1, hrem⟩) a =
        .move (r, q, ⟨rem + 1, hprev⟩) 1 := by
      simp [command, h, hr, predFin]
    rw [Nat.succ_add rem budget, countAt_step, hcommand]
    change paths (machine p t) (rem + budget)
      (running (start p t) (r, q, ⟨rem + 1, hprev⟩)
        ((atPosition input ((base + rem) + 1)).move .left) _) = _
    rw [move_left_atPosition_succ]
    exact ih hprev

end QueryMachine

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0137
section


-- SOURCE OAI.Computability.VPVNP.RAMTapeISAPorts
section
/-!
# Stack bank and returning routines for fixed RAM instruction tables

The program counter is in finite control. Registers, the persistent word and
public words have distinct stack labels. The three stored private-log streams
share the address-log convention. Work ports 14 and 15 serve as scratch for
operand copies, independently of the arithmetic and address-log routines.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- A finite control packaged with its entry, so separately typed opcode
routines can form a single fixed program by sequencing. -/
structure FiniteRoutine (K : Type) where
  /-- Finite control-state type of the returning stack routine. -/
  State : Type
  [finiteState : Fintype State]
  /-- Stack routine on the specified ports and finite control states. -/
  body : Routine K State

attribute [instance] FiniteRoutine.finiteState

namespace FiniteRoutine

variable {K L Q : Type}

/-- Package a returning stack routine with its finite control-state type. -/
def ofRoutine [Fintype Q] (r : Routine K Q) : FiniteRoutine K := ⟨Q, r⟩

/-- Sequence two finite routines so the return from the first enters the second. -/
def followedBy (a b : FiniteRoutine K) : FiniteRoutine K := ofRoutine (a.body.followedBy b.body)

/-- The finite routine that immediately returns. -/
def ret : FiniteRoutine K := ofRoutine Routine.ret

/-- Execution of the routine from the input bank to the output bank in the given number of
steps. -/
abbrev Runs [DecidableEq K] (a : FiniteRoutine K) (n : ℕ) (s t : Stacks K) := a.body.Runs n s t

theorem Runs.followedBy [DecidableEq K] {a b : FiniteRoutine K} {m n : ℕ} {s t u : Stacks K}
    (ha : a.Runs m s t) (hb : b.Runs n t u) : (a.followedBy b).Runs (m + n) s u :=
  Routine.Runs.followedBy ha hb

/-- Redirect the normal halts of a finite subprogram into the caller. Rejection
remains a rejecting halt. No extra step is charged for a normal return. -/
def ofStackCode [Fintype Q] (src : StackCode K Q) (ports : K → L) (entry : Q)
    (normal : Q → Bool) : FiniteRoutine L := ofRoutine {
  entry := entry
  code := fun q => if normal q then .goto none else
    (src q).rename ports (fun j => if normal j then none else some j) }

theorem runs_ofStackCode [Fintype Q] [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {ports : K → L} (hp : Function.Injective ports) {entry exit : Q}
    {normal : Q → Bool} (he : normal entry = false) (hx : normal exit = true)
    (hs : ∀ q, normal q = true → (src q).returns = true) (base : Stacks L)
    {t : ℕ} {s u : Stacks K} (h : StackRuns src t entry s exit u) :
    (ofStackCode src ports entry normal).Runs t (installStacks ports base s) (installStacks ports base u) := by
  let labels (q : Q) : Option Q := if normal q then none else some q
  let target := (ofStackCode src ports entry normal).body.standalone
  have hc (q : Q) (hn : (src q).returns = false) : target (labels q) = (src q).rename ports labels := by
    have hq : normal q = false := by
      cases h : normal q with
      | false => rfl
      | true => exact Bool.noConfusion ((hs q h).symm.trans hn)
    simp [target, labels, ofStackCode, ofRoutine, Routine.standalone, Routine.close, hq]
  have lifted := h.lift ports hp labels base hc
  simp only [labels, he, hx, Bool.false_eq_true, ite_false, ite_true] at lifted
  exact lifted

end FiniteRoutine

namespace ISA

open BurstRAM PrivateRAM

/-- Architectural, public, persistent, scratch, and private write-log stack labels for a fixed
instruction table. -/
inductive Port (r k : ℕ) where
  | reg (i : Fin r) | pub (i : Fin k) | persistent | work (i : Fin 16) | logPort (i : AddressLog.Port)
  deriving DecidableEq, Fintype

variable {r k w p : ℕ}

/-- Encode a private write log by its keys, values, and occupancy marks, with the other log
ports empty. -/
def logStacks (log : WriteLog w) : Stacks AddressLog.Port
  | .keys => AddressLog.keys log
  | .values => AddressLog.values log
  | .occupied => List.replicate log.length true
  | _ => []

/-- Between instructions, every work stack and address-log scratch stack is
empty. The architectural bank is independent of the program-counter label. -/
def bank (pub : Fin k → Word w) (persistent : Word w) (reg : Fin r → Word w) (log : WriteLog w) :
    Stacks (Port r k)
  | .reg i => wordBits (reg i)
  | .pub i => wordBits (pub i)
  | .persistent => wordBits persistent
  | .work _ => []
  | .logPort i => logStacks log i

/-- Encode the public words, persistent state, registers, and writes of a RAM configuration as
a stack bank. -/
def configBank (pub : Fin k → Word w) (c : LogConfig w p r) := bank pub c.persistent c.reg c.writes

theorem bank_updateReg (pub : Fin k → Word w) (persistent : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (i : Fin r) (v : Word w) :
    Function.update (bank pub persistent reg log) (.reg i) (wordBits v) =
      bank pub persistent (Function.update reg i v) log := by
  funext j
  cases j with
  | reg j => by_cases he : j = i <;> simp [bank, he]
  | pub | persistent | work | logPort => simp [bank]

end ISA
end RAMTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeISAOperand
section
/-!
# Architectural operand staging and scratch cleanup

Copies may read architectural, public, or temporary stacks. Two reserved
work stacks hold the reversed source and output during a copy. A same-register
copy is a separate no-op in the instruction dispatcher. Other instructions
stage their inputs before writing a destination that aliases an input.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM

variable {r k w : ℕ}

/-- The port avoids work stacks 14 and 15, both reserved by operand copying. -/
def copySafe (i : Port r k) := i ≠ .work 14 ∧ i ≠ .work 15

/-- Route a copying scan to the source, destination, and the two reserved work stacks. -/
def copyPorts (src dst : Port r k) : ScanPort → Port r k
  | .left => src
  | .right => .work 14
  | .tmp => .work 15
  | .out => dst

theorem copyPorts_injective {src dst : Port r k} (hd : src ≠ dst) (hs : copySafe src)
    (ht : copySafe dst) : Function.Injective (copyPorts src dst) := by
  obtain ⟨hs₁, hs₂⟩ := hs
  obtain ⟨ht₁, ht₂⟩ := ht
  have hw : (Port.work 14 : Port r k) ≠ .work 15 := fun he => (by decide : (14 : Fin 16) ≠ 15) (Port.work.inj he)
  intro i j he
  cases i <;> cases j <;> simp_all [copyPorts]

private theorem install_copy {src dst : Port r k} (hd : src ≠ dst) (hs : copySafe src) (ht : copySafe dst)
    (s : Stacks (Port r k)) (h14 : s (.work 14) = []) (h15 : s (.work 15) = []) (out : List Bool) :
    installStacks (copyPorts src dst) s (scanStacks (s src) [] [] out) = Function.update s dst out := by
  have hp := copyPorts_injective hd hs ht
  funext j
  by_cases h : ∃ i, copyPorts src dst i = j
  · obtain ⟨i, rfl⟩ := h
    rw [installStacks_at hp]
    cases i <;> simp [copyPorts, scanStacks, Function.update, hd, Ne.symm ht.1, Ne.symm ht.2, h14, h15]
  · have hj : j ≠ dst := fun he => h ⟨.out, he.symm⟩
    rw [installStacks_outside _ _ (not_exists.mp h), Function.update_of_ne hj]

def operandReturn {A : Type} : Operand.State A → Bool
  | .done _ => true
  | _ => false

private theorem operandReturn_halts {A : Type} (step : A → Bool → Bool × A) :
    ∀ q, operandReturn q = true → ((Operand.code step) q).returns = true := by
  intro q h
  cases q <;> simp_all [operandReturn, Operand.code]

/-- Copy a word from the source port to the destination with the finite operand scan. -/
def loadOperand (src dst : Port r k) : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode (Operand.code Operand.copyBit) (copyPorts src dst) (.clear ()) operandReturn

theorem loadOperand_runs {src dst : Port r k} (hd : src ≠ dst) (hs : copySafe src) (ht : copySafe dst)
    (s : Stacks (Port r k)) (h14 : s (.work 14) = []) (h15 : s (.work 15) = []) :
    (loadOperand src dst).Runs ((s dst).length + 7 * (s src).length + 3) s (Function.update s dst (s src)) := by
  have h := FiniteRoutine.runs_ofStackCode (copyPorts_injective hd hs ht) (normal := operandReturn)
    rfl rfl (operandReturn_halts _) s (Operand.copy_run (s src) (s dst))
  rwa [install_copy hd hs ht s h14 h15, Function.update_eq_self, install_copy hd hs ht s h14 h15] at h

/-- Clear a stack by popping until the first empty test. -/
def clearPort (i : Port r k) : FiniteRoutine (Port r k) := FiniteRoutine.ofRoutine {
  entry := ()
  code := fun _ => .pop i fun b => b.map fun _ => () }

theorem clearPort_runs (i : Port r k) (s : Stacks (Port r k)) :
    (clearPort i).Runs ((s i).length + 1) s (Function.update s i []) := by
  suffices h : ∀ xs (t : Stacks (Port r k)), t i = xs →
      (clearPort i).Runs (xs.length + 1) t (Function.update t i []) by exact h _ s rfl
  intro xs
  induction xs with
  | nil =>
    intro t he
    have hs := StackStep.pop (s := t) (code := (clearPort i).body.standalone)
      (q := some (clearPort i).body.entry)
      (show (clearPort i).body.standalone (some (clearPort i).body.entry) =
          .pop i (fun b => b.map fun _ => ()) from rfl)
    rw [he] at hs
    exact .cons hs (.nil ..)
  | cons b xs ih =>
    intro t he
    have hs := StackStep.pop (s := t) (code := (clearPort i).body.standalone)
      (q := some (clearPort i).body.entry)
      (show (clearPort i).body.standalone (some (clearPort i).body.entry) =
          .pop i (fun b => b.map fun _ => ()) from rfl)
    rw [he] at hs
    have hr := ih (Function.update t i xs) (Function.update_self ..)
    rw [Function.update_idem] at hr
    exact .cons hs hr

/-- Load a fixed natural literal into the destination register using the persistent word to
determine the bit width. -/
def loadLiteral (n : ℕ) (dst : Fin r) : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode (Operand.code (Operand.literalBit n)) (copyPorts .persistent (.reg dst))
    (.clear (Fin.last n)) operandReturn

theorem loadLiteral_run (n : ℕ) (dst : Fin r) (pub : Fin k → Word w) (persist : Word w)
    (reg : Fin r → Word w) (log : PrivateRAM.WriteLog w) :
    (loadLiteral n dst).Runs (8*w+3) (bank pub persist reg log)
      (bank pub persist (Function.update reg dst (Fin.ofNat (2^w) n)) log) := by
  let s := bank pub persist reg log
  obtain ⟨exit, h⟩ := Operand.literal_run n persist (s (.reg dst))
  have hd : (Port.persistent : Port r k) ≠ .reg dst := by simp
  have hs : copySafe (Port.persistent : Port r k) := by simp [copySafe]
  have ht : copySafe (Port.reg dst : Port r k) := by simp [copySafe]
  have hr := FiniteRoutine.runs_ofStackCode (copyPorts_injective hd hs ht) (normal := operandReturn)
    rfl (exit := .done exit) rfl (operandReturn_halts _) s h
  change (loadLiteral n dst).Runs ((s (.reg dst)).length + 7*w+3)
    (installStacks (copyPorts .persistent (.reg dst)) s (scanStacks (s .persistent) [] [] (s (.reg dst))))
    (installStacks (copyPorts .persistent (.reg dst)) s (scanStacks (s .persistent) [] [] (wordBits (Fin.ofNat _ n)))) at hr
  rw [install_copy hd hs ht s rfl rfl, Function.update_eq_self, install_copy hd hs ht s rfl rfl] at hr
  dsimp only [s] at hr
  rw [bank_updateReg] at hr
  convert hr using 1
  change 8*w+3 = (wordBits (reg dst)).length + 7*w+3
  rw [length_wordBits]
  omega

/-- A fresh call may initially have empty registers. The width template in
the persistent port determines the literal independently of the old register. -/
theorem loadLiteral_at (n : ℕ) (dst : Fin r) (s : Stacks (Port r k)) (persist : Word w)
    (hp : s .persistent = wordBits persist) (h14 : s (.work 14) = []) (h15 : s (.work 15) = []) :
    (loadLiteral n dst).Runs ((s (.reg dst)).length + 7*w+3) s
      (Function.update s (.reg dst) (wordBits (Fin.ofNat (2^w) n))) := by
  obtain ⟨exit, h⟩ := Operand.literal_run n persist (s (.reg dst))
  have hd : (Port.persistent : Port r k) ≠ .reg dst := by simp
  have hs : copySafe (Port.persistent : Port r k) := by simp [copySafe]
  have ht : copySafe (Port.reg dst : Port r k) := by simp [copySafe]
  have hr := FiniteRoutine.runs_ofStackCode (copyPorts_injective hd hs ht) (normal := operandReturn)
    rfl (exit := .done exit) rfl (operandReturn_halts _) s h
  rw [← hp] at hr
  rw [install_copy hd hs ht s h14 h15, Function.update_eq_self, install_copy hd hs ht s h14 h15] at hr
  exact hr

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeRoutinePorts
section
/-! # Preserving the caller's other stacks when running a finite routine -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K L Q : Type}

/-- Run an existing routine at the caller's physical port names. The control
states, including the normal return, are copied verbatim. -/
def FiniteRoutine.onPorts (r : FiniteRoutine K) (ports : K → L) : FiniteRoutine L :=
  .ofRoutine ⟨r.body.entry, fun q => (r.body.code q).rename ports id⟩

theorem FiniteRoutine.runs_onPorts [DecidableEq K] [DecidableEq L] (r : FiniteRoutine K)
    {ports : K → L} (hp : Function.Injective ports) (base : Stacks L) {t : ℕ} {s out : Stacks K}
    (h : r.Runs t s out) :
    (r.onPorts ports).Runs t (installStacks ports base s) (installStacks ports base out) := by
  have hh (q : Option r.State) (_ : (r.body.standalone q).returns = false) :
      (r.onPorts ports).body.standalone (id q) = (r.body.standalone q).rename ports id := by
    cases q <;> rfl
  exact h.lift ports hp id base hh

theorem installStacks_frame {ports : K → L} (hp : Function.Injective ports)
    {base target : Stacks L} {small : Stacks K} (hin : ∀ k, target (ports k) = small k)
    (hout : ∀ l, (∀ k, ports k ≠ l) → target l = base l) : installStacks ports base small = target := by
  funext l
  by_cases h : ∃ k, ports k = l
  · obtain ⟨k, rfl⟩ := h
    exact (installStacks_at hp base small k).trans (hin k).symm
  · exact (installStacks_outside base small (not_exists.mp h)).trans (hout l (not_exists.mp h)).symm

theorem FiniteRoutine.runs_onPorts_framed [DecidableEq K] [DecidableEq L] (r : FiniteRoutine K)
    {ports : K → L} (hp : Function.Injective ports) {s u : Stacks L} {small out : Stacks K}
    {t : ℕ} (h : r.Runs t small out) (hin : ∀ k, s (ports k) = small k)
    (hu : ∀ k, u (ports k) = out k) (hout : ∀ l, (∀ k, ports k ≠ l) → u l = s l) :
    (r.onPorts ports).Runs t s u := by
  have hrun := r.runs_onPorts hp s h
  rwa [installStacks_frame hp hin (fun _ _ => rfl), installStacks_frame hp hu hout] at hrun

theorem FiniteRoutine.runs_ofStackCode_framed [Fintype Q] [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {ports : K → L} (hp : Function.Injective ports) {entry exit : Q}
    {normal : Q → Bool} (he : normal entry = false) (hx : normal exit = true)
    (hs : ∀ q, normal q = true → (src q).returns = true) {s u : Stacks L} {small out : Stacks K}
    {t : ℕ} (h : StackRuns src t entry small exit out) (hin : ∀ k, s (ports k) = small k)
    (hu : ∀ k, u (ports k) = out k) (hout : ∀ l, (∀ k, ports k ≠ l) → u l = s l) :
    (ofStackCode src ports entry normal).Runs t s u := by
  have hrun := runs_ofStackCode hp he hx hs s h
  rwa [installStacks_frame hp hin (fun _ _ => rfl), installStacks_frame hp hu hout] at hrun

end RAMTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapePrivateISABank
section
/-!
# Staging registers on the private-log ports

The private load and store routines share two staging words. All remaining
architectural ports retain their values while the log kernel is running.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

/-- A bank in which the query and output log ports are occupied. -/
def stagedBank (pub : Fin k → Word w) (persistent : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out : List Bool) : Stacks (Port r k)
  | .logPort .query => query
  | .logPort .out => out
  | port => bank pub persistent reg log port

@[simp] theorem stagedBank_empty (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) : stagedBank pub s reg log [] [] = bank pub s reg log := by
  funext j
  cases j with
  | logPort j => cases j <;> rfl
  | _ => rfl

theorem stagedBank_update_query (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out x : List Bool) :
    Function.update (stagedBank pub s reg log query out) (.logPort .query) x =
      stagedBank pub s reg log x out := by
  funext j
  cases j with
  | logPort j => cases j <;> rfl
  | _ => rfl

theorem stagedBank_update_out (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out x : List Bool) :
    Function.update (stagedBank pub s reg log query out) (.logPort .out) x =
      stagedBank pub s reg log query x := by
  funext j
  cases j with
  | logPort j => cases j <;> rfl
  | _ => rfl

theorem stagedBank_update_reg (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out : List Bool) (i : Fin r) (v : Word w) :
    Function.update (stagedBank pub s reg log query out) (.reg i) (wordBits v) =
      stagedBank pub s (Function.update reg i v) log query out := by
  funext j
  cases j with
  | reg j => by_cases h : j = i <;> simp [stagedBank, bank, h]
  | logPort j => cases j <;> rfl
  | _ => rfl

theorem logPort_injective : Function.Injective (@Port.logPort r k) := fun _ _ => Port.logPort.inj

/-- Installing the ten streams of a native log routine replaces precisely
the staged query, output, and log. The ambient registers are preserved. -/
theorem install_logBank (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (baseLog : WriteLog w) (a : Word w) (out : List Bool) (log : WriteLog w) :
    installStacks Port.logPort (bank pub s reg baseLog) (AddressLog.bank a out log).stacks =
      stagedBank pub s reg log (wordBits a) out := by
  funext j
  cases j with
  | logPort j =>
    rw [installStacks_at logPort_injective]
    cases j <;> rfl
  | reg | pub | persistent | work =>
    rw [installStacks_outside _ _ (by simp)]
    rfl

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SliceArithmeticCallClear
section
/-! # Reclaiming the finite workspace of a slice-field multiplication call -/

namespace OAI
namespace Computability
namespace VPVNP

namespace SliceArithmetic.CallClear

open RAMTape

variable {K : Type} [DecidableEq K]

/-- Discard the bits on one port and return on the first empty pop. -/
def clear (k : K) : FiniteRoutine K := FiniteRoutine.ofRoutine {
  entry := ()
  code := fun _ => .pop k fun b => b.map fun _ => () }

theorem clear_runs (k : K) (s : Stacks K) :
    (clear k).Runs ((s k).length + 1) s (Function.update s k []) := by
  generalize h : s k = bits
  induction bits generalizing s with
  | nil =>
    have step := StackStep.pop (s := s) (code := (clear k).body.standalone)
      (q := some ()) (show (clear k).body.standalone (some ()) = .pop k (fun b => b.map fun _ => ()) from rfl)
    rw [h] at step
    exact .cons step (.nil ..)
  | cons b bs ih =>
    have step := StackStep.pop (s := s) (code := (clear k).body.standalone)
      (q := some ()) (show (clear k).body.standalone (some ()) = .pop k (fun x => x.map fun _ => ()) from rfl)
    rw [h] at step
    have run := ih (Function.update s k bs) (Function.update_self ..)
    rw [Function.update_idem] at run
    exact .cons step run

/-- A fixed table of ports to erase before a normal return. -/
def cleanup : List K → FiniteRoutine K
  | [] => .ret
  | i :: is => (clear i).followedBy (cleanup is)

/-- Stack bank obtained by emptying the specified ports and retaining all other contents. -/
def erased (ks : List K) (s : Stacks K) : Stacks K :=
  fun k => if k ∈ ks then [] else s k

theorem cleanup_runs (ks : List K) (s : Stacks K) (bound : ℕ)
    (h : ∀ i ∈ ks, (s i).length ≤ bound) :
    ∃ t ≤ ks.length * (bound + 1) + 1, (cleanup ks).Runs t s (erased ks s) := by
  induction ks generalizing s with
  | nil =>
    have he : erased [] s = s := by funext k; simp [erased]
    exact ⟨1, by simp, he.symm ▸ Routine.runs_ret s⟩
  | cons k ks ih =>
    obtain ⟨n, hn, tail⟩ := ih (Function.update s k []) (by
      intro j hj
      by_cases he : j = k
      · simp [he]
      · simpa [Function.update_of_ne he] using h j (List.mem_cons_of_mem k hj))
    have he : erased ks (Function.update s k []) = erased (k :: ks) s := by
      funext j
      by_cases h₁ : j = k <;> by_cases h₂ : j ∈ ks <;> simp [erased, h₁, h₂]
    rw [he] at tail
    have hk := h k (List.mem_cons_self ..)
    refine ⟨_, ?_, (clear_runs k s).followedBy tail⟩
    rw [List.length_cons, Nat.succ_mul]
    omega

end SliceArithmetic.CallClear

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.AdviceReturnBit
section
/-!
# Returning the result bit of a circuit evaluation

The interpreter leaves the last gate value on top of the stack of intermediate
values. The caller needs that one bit on its result stack and the valuation
stack empty for the next evaluation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AdviceReturnBit

inductive Control where
  | read | drain (bit : Bool) | write (bit : Bool) | reject
  deriving Fintype

variable {K : Type}

def body (src dst : K) : Routine K Control where
  entry := .read
  code
    | .read => .pop src fun b => some (b.elim .reject .drain)
    | .drain bit => .pop src fun b => some (b.elim (.write bit) fun _ => .drain bit)
    | .write bit => .push dst bit none
    | .reject => .halt false

/-- Save the head bit, drain the source stack and prepend that bit to the
destination. An empty source rejects. -/
def takeTopAndClear (src dst : K) : FiniteRoutine K := .ofRoutine (body src dst)

variable [DecidableEq K] {src dst : K}

private theorem drain_runs (hne : src ≠ dst) (s : Stacks K) (bit : Bool) (tail : List Bool) :
    StackRuns (body src dst).standalone (tail.length + 2) (some (.drain bit))
      (Function.update s src tail) none (Function.update (Function.update s src []) dst (bit :: s dst)) := by
  induction tail with
  | nil =>
    apply StackRuns.cons (.pop rfl)
    simp only [Function.update_self, List.head?_nil, List.tail_nil, Option.elim_none, Function.update_idem]
    simpa only [List.length_nil, Function.update_of_ne hne.symm] using
      (StackRuns.cons (StackStep.push (code := (body src dst).standalone) (s := Function.update s src [])
        (q := some (.write bit)) rfl) (.nil ..))
  | cons b tail ih =>
    apply StackRuns.cons (.pop rfl)
    simpa only [List.length_cons, Function.update_self, List.head?_cons, List.tail_cons, Option.elim_some,
      Function.update_idem] using ih

/-- Each discarded bit costs one pop. The other three steps read the answer,
test the empty source and push the answer on the destination. -/
theorem takeTopAndClear_runs (hne : src ≠ dst) (s : Stacks K) (bit : Bool) (tail : List Bool)
    (hsrc : s src = bit :: tail) :
    (takeTopAndClear src dst).Runs (tail.length + 3) s
      (Function.update (Function.update s src []) dst (bit :: s dst)) := by
  change StackRuns (body src dst).standalone _ (some .read) s none _
  apply StackRuns.cons (.pop rfl)
  simpa only [hsrc, List.head?_cons, List.tail_cons, Option.elim_some] using drain_runs hne s bit tail

end RAMTape.AdviceReturnBit

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSuccessorFields
section
/-!
# Splitting the successor wire on the physical incident tape

One unary width stack supplies a count for each of the eight words. After each
word, the reader restores this count and reverses the saved bits into their
destination stack, preserving the least-significant-bit-first representation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorFields

/-- Stacks for extracting one fixed-width word from the incident bit stream. -/
inductive WordPort where
  | input | width | tmp | out
  deriving DecidableEq

instance : Fintype WordPort := derive_fintype% _

/-- Control states for collecting a word, restoring its unary width, and rejecting an exhausted
incident stream. -/
inductive Phase where
  | collect | readBit | save (bit : Bool) | restore | put (bit : Bool) | mark | done | reject
  deriving DecidableEq, Fintype

/-- Read one field of the width given in unary, then restore its markers for the next field. -/
def wordCode : StackCode WordPort Phase
  | .collect => .pop .width fun mark => mark.elim .restore fun _ => .readBit
  | .readBit => .pop .input fun b => b.elim .reject .save
  | .save b => .push .tmp b .collect
  | .restore => .pop .tmp fun b => b.elim .done .put
  | .put b => .push .out b .mark
  | .mark => .push .width true .restore
  | .done => .halt true
  | .reject => .halt false

private def wordStacks (input width tmp out : List Bool) : Stacks WordPort
  | .input => input
  | .width => width
  | .tmp => tmp
  | .out => out

private theorem update_wordStacks (input width tmp out new : List Bool) (k : WordPort) :
    Function.update (wordStacks input width tmp out) k new = match k with
      | .input => wordStacks new width tmp out
      | .width => wordStacks input new tmp out
      | .tmp => wordStacks input width new out
      | .out => wordStacks input width tmp new := by
  funext j
  cases k <;> cases j <;> rfl

local macro "field_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [wordStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none, update_wordStacks])

private theorem collect_runs (data suffix tmp out : List Bool) :
    StackRuns wordCode (3 * data.length + 1) .collect
      (wordStacks (data ++ suffix) (List.replicate data.length true) tmp out)
      .restore (wordStacks suffix [] (data.reverse ++ tmp) out) := by
  induction data generalizing tmp with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil, List.replicate_zero,
      Nat.mul_zero, Nat.zero_add]
    field_step
    exact .nil ..
  | cons b data ih =>
    simp only [List.length_cons, List.cons_append, List.replicate_succ, List.reverse_cons,
      List.append_assoc, Nat.mul_succ]
    field_step
    field_step
    field_step
    exact ih (b :: tmp)

private theorem restore_runs (input width tmp out : List Bool) :
    StackRuns wordCode (3 * tmp.length + 1) .restore (wordStacks input width tmp out)
      .done (wordStacks input (List.replicate tmp.length true ++ width) [] (tmp.reverse ++ out)) := by
  induction tmp generalizing width out with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil, List.replicate_zero,
      Nat.mul_zero, Nat.zero_add]
    field_step
    exact .nil ..
  | cons b tmp ih =>
    simp only [List.length_cons, List.replicate_succ', List.reverse_cons, List.append_assoc,
      List.singleton_append, Nat.mul_succ]
    field_step
    field_step
    field_step
    exact ih (true :: width) (b :: out)

/-- Extract the given word in its original order, restoring its unary width. -/
theorem word_runs (s : Stacks WordPort) (data suffix : List Bool)
    (hin : s .input = data ++ suffix) (hw : s .width = List.replicate data.length true)
    (ht : s .tmp = []) :
    StackRuns wordCode (6 * data.length + 2) .collect s .done
      (Function.update (Function.update s .input suffix) .out (data ++ s .out)) := by
  have hc := collect_runs data suffix [] (s .out)
  simp only [List.append_nil] at hc
  have hr := restore_runs suffix [] data.reverse (s .out)
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at hr
  have hs : wordStacks (data ++ suffix) (List.replicate data.length true) [] (s .out) = s := by
    funext k
    cases k <;> simp [wordStacks, hin, hw, ht]
  have hf : wordStacks suffix (List.replicate data.length true) [] (data ++ s .out) =
      Function.update (Function.update s .input suffix) .out (data ++ s .out) := by
    funext k
    cases k <;> simp [wordStacks, hw, ht]
  rw [hs] at hc
  rw [hf] at hr
  convert hc.trans hr using 1
  omega

/-- Shared input, width, and scratch stacks and the eight individual successor word stacks. -/
inductive Port where
  | input | width | tmp | word (index : Fin 8)
  deriving DecidableEq, Fintype

def wordPorts (i : Fin 8) : WordPort → Port
  | .input => .input
  | .width => .width
  | .tmp => .tmp
  | .out => .word i

private theorem wordPorts_injective (i : Fin 8) : Function.Injective (wordPorts i) := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

def wordReturn (q : Phase) := decide (q = .done)

def one (i : Fin 8) : FiniteRoutine Port :=
  FiniteRoutine.ofStackCode wordCode (wordPorts i) .collect wordReturn

private theorem one_runs (i : Fin 8) (s : Stacks Port) (data suffix : List Bool)
    (hin : s .input = data ++ suffix) (hw : s .width = List.replicate data.length true)
    (ht : s .tmp = []) : (one i).Runs (6 * data.length + 2) s
      (Function.update (Function.update s .input suffix) (.word i) (data ++ s (.word i))) := by
  let small := s ∘ wordPorts i
  apply FiniteRoutine.runs_ofStackCode_framed (wordPorts_injective i) (normal := wordReturn)
    (entry := .collect) (exit := .done) rfl rfl
    (fun q h => by have hq : q = .done := of_decide_eq_true h; subst q; rfl)
    (word_runs small data suffix hin hw ht) (fun _ => rfl)
  · intro k
    cases k <;> simp [wordPorts, small]
  · intro l hl
    have ho : l ≠ .word i := Ne.symm (hl .out)
    have hi : l ≠ .input := Ne.symm (hl .input)
    simp [ho, hi]

/-- The indices of the eight words are fixed in the finite control. -/
def indices := List.ofFn (id : Fin 8 → Fin 8)

def readList : List (Fin 8) → FiniteRoutine Port
  | [] => FiniteRoutine.ret
  | i :: is => (one i).followedBy (readList is)

private def afterList (s : Stacks Port) (data : Fin 8 → List Bool)
    (is : List (Fin 8)) (suffix : List Bool) : Stacks Port
  | .input => suffix
  | .word i => if i ∈ is then data i ++ s (.word i) else s (.word i)
  | .tmp => s .tmp
  | .width => s .width

private theorem readList_runs
    (w : ℕ) (data : Fin 8 → List Bool) (hdata : ∀ i, (data i).length = w)
    (is : List (Fin 8)) (hd : is.Nodup) (s : Stacks Port) (suffix : List Bool)
    (hin : s .input = is.flatMap data ++ suffix) (hw : s .width = List.replicate w true)
    (ht : s .tmp = []) :
    (readList is).Runs (is.length * (6*w+2) + 1) s (afterList s data is suffix) := by
  induction is generalizing s with
  | nil =>
    have he : afterList s data [] suffix = s := by
      funext k
      cases k <;> simp_all [afterList]
    rw [he]
    rw [List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact Routine.runs_ret s
  | cons i is ih =>
    let rest := is.flatMap data ++ suffix
    let mid := Function.update (Function.update s .input rest) (.word i) (data i ++ s (.word i))
    have h₁ : (one i).Runs (6*w+2) s mid := by
      rw [← hdata i]
      exact one_runs i s (data i) rest (by simpa [rest, List.append_assoc] using hin)
        (by simpa [hdata] using hw) ht
    have h₂ := ih (List.nodup_cons.mp hd).2 mid (by simp [mid, rest])
      (by simpa [mid] using hw) (by simpa [mid] using ht)
    have he : afterList mid data is suffix = afterList s data (i :: is) suffix := by
      have hi := (List.nodup_cons.mp hd).1
      funext k
      cases k with
      | word j =>
        by_cases hj : j = i
        · subst j
          simp [afterList, mid, hi]
        · simp [afterList, mid, hj]
      | input | width | tmp => simp [afterList, mid]
    rw [he] at h₂
    change ((one i).followedBy (readList is)).Runs ((is.length+1)*(6*w+2)+1) s _
    rw [Nat.succ_mul, show is.length * (6*w+2) + (6*w+2) + 1 =
      (6*w+2) + (is.length * (6*w+2) + 1) by omega]
    exact h₁.followedBy h₂

/-- After reading, the next field starts at the top of the input stack. The
public width and the scratch stack have their original contents. -/
def result (s : Stacks Port) (data : Fin 8 → List Bool) (suffix : List Bool) : Stacks Port
  | .input => suffix
  | .word i => data i ++ s (.word i)
  | .width => s .width
  | .tmp => s .tmp

private theorem readEight_runs
    (w : ℕ) (data : Fin 8 → List Bool) (hdata : ∀ i, (data i).length = w)
    (s : Stacks Port) (suffix : List Bool) (hin : s .input = (List.ofFn data).flatten ++ suffix)
    (hw : s .width = List.replicate w true) (ht : s .tmp = []) :
    (readList indices).Runs (8*(6*w+2)+1) s (result s data suffix) := by
  have hi : indices.flatMap data = (List.ofFn data).flatten := by
    rw [List.flatMap_def, indices, List.map_ofFn]
    rfl
  have he : afterList s data indices suffix = result s data suffix := by
    funext k
    cases k with
    | word i =>
      have hm : i ∈ indices := List.mem_ofFn.mpr ⟨i, rfl⟩
      simp [afterList, result, hm]
    | input | tmp | width => rfl
  have h := readList_runs w data hdata indices (by decide) s suffix (hi ▸ hin) hw ht
  rwa [he, show indices.length = 8 from List.length_ofFn] at h

/-- The eight-word program is independent of the bit width and of all wire values. -/
def read {K : Type} (ports : Port → K) : FiniteRoutine K := (readList indices).onPorts ports

/-- Read an arbitrary successor field, including noncanonical encodings. The
same instruction count applies to every input with the public field lengths. -/
theorem read_runs {K : Type} [DecidableEq K] (ports : Port → K) (hp : Function.Injective ports)
    (s : Stacks K) (w : ℕ) (data : Fin 8 → List Bool) (suffix : List Bool)
    (hdata : ∀ i, (data i).length = w)
    (hin : s (ports .input) = (List.ofFn data).flatten ++ suffix)
    (hw : s (ports .width) = List.replicate w true) (ht : s (ports .tmp) = []) :
    (read ports).Runs (8*(6*w+2)+1) s (installStacks ports s (result (s ∘ ports) data suffix)) := by
  have run := (readList indices).runs_onPorts hp s
    (readEight_runs w data hdata (s ∘ ports) suffix hin hw ht)
  rwa [installStacks_eq hp s (s ∘ ports) (fun _ => rfl)] at run

/-- The physical input tape is the row-major concatenation of fixed-width fields. -/
theorem raw_eq_flatten {α : Type*} {k w : ℕ} (b : Fin (k * w) → α) :
    List.ofFn b = (List.ofFn fun i : Fin k =>
      List.ofFn fun j : Fin w => b (finProdFinEquiv (i, j))).flatten := by
  simpa only [finProdFinEquiv, Equiv.coe_fn_mk, Nat.mul_comm w, Nat.add_comm] using List.ofFn_mul b

/-- Decoding the word array preserves every bit, including for malformed successor messages. -/
theorem raw_eq_flatten_words {k w : ℕ} (b : Fin (k * w) → Bool) :
    List.ofFn b = (List.ofFn fun i : Fin k =>
      BurstRAM.wordBits ((RAMSerialization.arrayBits k w).symm b i)).flatten := by
  rw [raw_eq_flatten]
  congr 1
  apply congrArg List.ofFn
  funext i
  unfold BurstRAM.wordBits
  apply congrArg List.ofFn
  funext j
  simpa only [Equiv.apply_symm_apply] using
    RAMSerialization.arrayBits_at ((RAMSerialization.arrayBits k w).symm b) i j

/-- Specialization to a successor wire in the serial transcript. -/
theorem read_raw_runs {K : Type} [DecidableEq K] (ports : Port → K) (hp : Function.Injective ports)
    (s : Stacks K) {w : ℕ} (bits : Fin (8*w) → Bool) (suffix : List Bool)
    (hin : s (ports .input) = List.ofFn bits ++ suffix)
    (hw : s (ports .width) = List.replicate w true) (ht : s (ports .tmp) = []) :
    (read ports).Runs (8*(6*w+2)+1) s (installStacks ports s (result (s ∘ ports)
      (fun i => BurstRAM.wordBits ((RAMSerialization.arrayBits 8 w).symm bits i)) suffix)) := by
  apply read_runs ports hp s w _ suffix (fun _ => BurstRAM.length_wordBits _)
  · rwa [← raw_eq_flatten_words]
  · exact hw
  · exact ht

open RAMLayout

/-- The incident stack exposes its send field, then its receive field, then
the unchanged sorting wires. This includes both zero-clamped boundary fields. -/
theorem incident_prefix {α : Type*} {d H w : ℕ} (inc : Fin (width d H w) → α) :
    List.ofFn inc =
      List.ofFn (fun j => inc (offset d H w (.inl (0, j)))) ++
      List.ofFn (fun j => inc (offset d H w (.inl (1, j)))) ++
      (List.ofFn inc).drop (16*w) := by
  let head := fun i : Fin (2*(8*w)) => inc (Fin.castAdd (layerCount d * (2*blockBits H w)) i)
  let tail := fun i : Fin (layerCount d * (2*blockBits H w)) => inc (Fin.natAdd (2*(8*w)) i)
  have hs : List.ofFn inc = List.ofFn head ++ List.ofFn tail := List.ofFn_add
  have hd : (List.ofFn inc).drop (16*w) = List.ofFn tail := by
    rw [hs, show 16*w = (List.ofFn head).length by simp [head]; omega, List.drop_left]
  rw [hd, hs, raw_eq_flatten head]
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

end RAMTape.SuccessorFields

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowAddressScan
section
/-! # Indexed bit reads and stride-bit flips in the row address machine -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRowAddress.IndexScan

open TapeWord

/-- Read a little-endian bit with zero extension. -/
def read : ℕ → List Bool → Bool
  | _, [] => false
  | 0, b :: _ => b
  | j+1, _ :: bs => read j bs

/-- Toggle a bit within a fixed width. An out-of-range index preserves the word. -/
def flip : ℕ → List Bool → List Bool
  | _, [] => []
  | 0, b :: bs => (!b) :: bs
  | j+1, b :: bs => b :: flip j bs

@[simp] theorem length_flip (j : ℕ) (xs : List Bool) : (flip j xs).length = xs.length := by
  induction xs generalizing j with
  | nil => simp [flip]
  | cons b xs ih => cases j <;> simp [flip, ih]

theorem read_value (j : ℕ) (xs : List Bool) : read j xs = (value xs).testBit j := by
  induction xs generalizing j with
  | nil => simp [value, read]
  | cons b xs ih =>
    have h : b.toNat < 2^1 := by cases b <;> decide
    rw [value, Nat.add_comm, ← pow_one (2 : ℕ), Nat.testBit_two_pow_mul_add _ h]
    cases j with
    | zero => cases b <;> rfl
    | succ j => simpa [read] using ih j

private theorem read_flip (j k : ℕ) (xs : List Bool) :
    read k (flip j xs) = (read k xs ^^ decide (j = k ∧ j < xs.length)) := by
  induction xs generalizing j k with
  | nil => simp [read, flip]
  | cons b xs ih =>
    cases j <;> cases k <;> simp [read, flip, ih]

theorem flip_value (j : ℕ) (xs : List Bool) :
    value (flip j xs) = if j < xs.length then RAMSort.partner j (value xs) else value xs := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [← read_value, read_flip, read_value]
  by_cases h : j < xs.length <;> simp [h, RAMSort.partner, Nat.testBit_two_pow]

/-- The bit stream, unary position counter, reverse buffer and one-bit result of an indexed
address scan. -/
inductive Port where | bits | count | rev | flag
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Control for consuming the unary index, recording or flipping the addressed bit, draining
the remaining stream and reporting the result. -/
inductive State where
  | scan | count (b : Bool) | write (b : Bool) (found : Option Bool)
  | rest (b : Bool) | clear (b : Bool) | report (b : Bool) | done
  deriving DecidableEq, Fintype

/-- The same scan is used in two modes. A read returns the observed bit.
A partner scan emits the modified word in high-to-low order and returns
whether the stride bit belongs to the row. -/
def code (peer : Bool) : StackCode Port State
  | .scan => .pop .bits fun x => x.elim (.clear false) .count
  | .count b => .pop .count fun x => x.elim (.write (!b) (some b)) (fun _ => .write b none)
  | .write b found =>
    let next := found.elim .scan .rest
    if peer then .push .rev b next else .goto next
  | .rest b => .pop .bits fun x => x.elim (.clear (peer || b)) (fun z => .write z (some b))
  | .clear b => .pop .count fun x => x.elim (.report b) (fun _ => .clear b)
  | .report b => .push .flag b .done
  | .done => .halt true

/-- Install the source bits, remaining count, reversed bits and result flag on their
indexed-scan ports. -/
def bank (xs count rev flag : List Bool) : Stacks Port
  | .bits => xs
  | .count => count
  | .rev => rev
  | .flag => flag

private theorem set_bank (xs n rev flag v : List Bool) (p : Port) :
    Function.update (bank xs n rev flag) p v = match p with
      | .bits => bank v n rev flag
      | .count => bank xs v rev flag
      | .rev => bank xs n v flag
      | .flag => bank xs n rev v := by
  cases p <;> funext k <;> cases k <;> rfl

local macro "scan_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_
         | refine StackRuns.cons (.goto rfl) ?_)
  <;> simp only [bank, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil,
    List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_bank])

private theorem clear_run (peer b : Bool) (j : ℕ) (rev flag : List Bool) :
    StackRuns (code peer) (j+2) (.clear b) (bank [] (List.replicate j true) rev flag)
      .done (bank [] [] rev (b :: flag)) := by
  induction j with
  | zero => scan_step; scan_step; exact .nil ..
  | succ j ih => scan_step; exact ih

private theorem rest_run (peer b : Bool) (xs rev flag : List Bool) :
    StackRuns (code peer) (2*xs.length+3) (.rest b) (bank xs [] rev flag)
      .done (bank [] [] (if peer then xs.reverse ++ rev else rev) ((peer || b) :: flag)) := by
  induction xs generalizing rev with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.reverse_nil, List.nil_append, ite_self]
    scan_step
    exact clear_run peer _ 0 _ _
  | cons c xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    scan_step
    cases peer <;> simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;> scan_step <;> exact ih _

theorem scan_run (peer : Bool) (j : ℕ) (xs rev flag : List Bool) :
    ∃ t ≤ 3*xs.length+j+3, StackRuns (code peer) t .scan (bank xs (List.replicate j true) rev flag)
      .done (bank [] [] (if peer then (flip j xs).reverse ++ rev else rev)
        ((if peer then decide (j < xs.length) else read j xs) :: flag)) := by
  induction xs generalizing j rev with
  | nil =>
    refine ⟨(j+2)+1, by simp, ?_⟩
    simp only [flip, read, List.length_nil, List.reverse_nil, List.nil_append, ite_self, Nat.not_lt_zero,
      decide_false]
    scan_step
    exact clear_run peer false j rev flag
  | cons c xs ih =>
    cases j with
    | zero =>
      refine ⟨2*xs.length+3+3, by simp; omega, ?_⟩
      simp only [read, flip, List.length_cons, Nat.zero_lt_succ, decide_true, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      scan_step
      scan_step
      cases peer <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> scan_step
      · simpa using rest_run false c xs rev flag
      · simpa using rest_run true c xs ((!c)::rev) flag
    | succ j =>
      let out := if peer then c :: rev else rev
      obtain ⟨t, ht, h⟩ := ih j out
      refine ⟨t+3, by simp; omega, ?_⟩
      simp only [read, flip, List.length_cons, Nat.succ_lt_succ_iff, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      scan_step
      scan_step
      cases peer <;> simp only [out, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> scan_step <;> exact h

/-- Read the requested bit with zero extension, or in peer mode toggle it when present and
produce the reversed partner bits and local-stride flag. -/
def routine (peer : Bool) : FiniteRoutine Port :=
  FiniteRoutine.ofStackCode (code peer) id .scan (· == .done)

theorem runs (peer : Bool) (j : ℕ) (xs : List Bool) :
    ∃ t ≤ 3*xs.length+j+3, (routine peer).Runs t (bank xs (List.replicate j true) [] [])
      (bank [] [] (if peer then (flip j xs).reverse else [])
        [if peer then decide (j < xs.length) else (value xs).testBit j]) := by
  obtain ⟨t, ht, run⟩ := scan_run peer j xs [] []
  simp only [List.append_nil, read_value] at run
  refine ⟨t, ht, ?_⟩
  exact FiniteRoutine.runs_ofStackCode_framed Function.injective_id rfl rfl
    (fun q h => by simp only [beq_iff_eq] at h; subst q; rfl) run (fun _ => rfl) (fun _ => rfl)
    (fun k h => (h k rfl).elim)

end RAMTape.SortRowAddress.IndexScan

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortSchedule
section
/-!
# Finite control for the bitonic phase and stride loops

Start with one unary mark for each bit of the global wire address. Each
outer pop advances the phase. A preserved copy of the new phase drives
the inner loop, which presents the exponents in descending order. The
layer routine sees the actual unary phase and stride while it works on
the site's bit stacks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortSchedule

open RAMSort Routine

/-- Unary loop counters and scratch stack for the phase and descending-stride loops of bitonic
sorting. -/
inductive Control | remaining | phase | stride | tmp
  deriving DecidableEq

instance : Fintype Control := derive_fintype% _

/-- Sorting schedule registers formed from the loop-control stacks and the caller's layer
registers. -/
abbrev Port (K : Type) := Control ⊕ K

/-- Initialize the remaining, phase, and stride stacks with unary marks, clear the temporary
stack, and retain the caller's data. -/
def bank {K : Type} (s : Stacks K) (left a j : ℕ) : Stacks (Port K)
  | .inl .remaining => List.replicate left true
  | .inl .phase => List.replicate a true
  | .inl .stride => List.replicate j true
  | .inl .tmp => []
  | .inr k => s k

variable {K : Type} [DecidableEq K]

def copyPhase : FiniteRoutine (Port K) :=
  (FiniteRoutine.ofRoutine (Tally.copyAdd Control.phase .stride .tmp)).onPorts Sum.inl

private theorem copyPhase_run (s : Stacks K) (left a : ℕ) :
    copyPhase.Runs (5*a+2) (bank s left a 0) (bank s left a a) := by
  let registers : Tally.State Control
    | .remaining => left
    | .phase => a
    | _ => 0
  have h := Tally.copyAdd_runs Control.phase .stride .tmp (by decide) (by decide) (by decide) registers rfl
  apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> simp [bank, Tally.encode, registers, Function.update]
  · rintro (i|k) h
    · exact (h i rfl).elim
    · rfl

private theorem change_left (s : Stacks K) (left next a j : ℕ) :
    Function.update (bank s left a j) (.inl .remaining) (List.replicate next true) = bank s next a j := by
  funext k; rcases k with c | k; cases c <;> simp [bank]; simp [bank]

private theorem change_stride (s : Stacks K) (left a j next : ℕ) :
    Function.update (bank s left a j) (.inl .stride) (List.replicate next true) = bank s left a next := by
  funext k; rcases k with c | k; cases c <;> simp [bank]; simp [bank]

private theorem incPhase_run (s : Stacks K) (left a : ℕ) :
    (push (Sum.inl Control.phase) true).Runs 1 (bank s left a 0) (bank s left (a+1) 0) := by
  convert runs_push (Sum.inl Control.phase) true (bank s left a 0) using 1
  funext i; rcases i with c | k; cases c <;> simp [bank, List.replicate_succ]; simp [bank]

variable (layer : FiniteRoutine (Port K))

def eachStride : FiniteRoutine (Port K) :=
  .ofRoutine (popLoop (.inl .stride) (fun _ => true) (halt false) layer.body)

def phaseBody : FiniteRoutine (Port K) :=
  ((FiniteRoutine.ofRoutine (push (Sum.inl Control.phase) true)).followedBy copyPhase).followedBy (eachStride layer)

/-- The stage counter lives on four bit stacks. Only the finite layer
control is incorporated into the surrounding transition table. -/
def program : FiniteRoutine (Port K) :=
  .ofRoutine (popLoop (.inl .remaining) (fun _ => true) (halt false) (phaseBody layer).body)

variable {X : Type*} {b : ℕ} (view : X → Stacks K) (next : X → Stage b → X) (limit : ℕ)

/-- The callback updates its data and preserves the phase and stride ports. -/
def LayerRuns : Prop :=
  ∀ (s : Stage b) (left : ℕ) (x : X), ∃ t ≤ limit,
    layer.Runs t (bank (view x) left s.phase s.stride) (bank (view (next x s)) left s.phase s.stride)

private theorem strides_run (h : LayerRuns layer view next limit) (a left : ℕ) (ha : a ≤ b)
    (k : ℕ) (hk : k ≤ a) (x : X) :
    ∃ t ≤ k*(limit+1)+1, (eachStride layer).Runs t (bank (view x) left a k)
      (bank (view ((strides b a ha k hk).foldl next x)) left a 0) := by
  induction k generalizing x with
  | zero =>
    simp only [strides, List.foldl_nil, eachStride, FiniteRoutine.Runs, FiniteRoutine.ofRoutine]
    exact ⟨1, by simp, Runs.popLoop_empty (Sum.inl Control.stride) (fun _ => true) (halt false) layer.body
      (s := bank (view x) left a 0) rfl⟩
  | succ k ih =>
    let s : Stage b := ⟨a, k, hk, ha⟩
    obtain ⟨u, hu, hc⟩ := h s left x
    obtain ⟨t, ht, htail⟩ := ih (by omega) (next x s)
    simp only [eachStride, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] at htail
    have hh : (bank (view x) left a (k+1)) (.inl .stride) = true :: List.replicate k true := List.replicate_succ
    have run := Runs.popLoop_true_continue (Sum.inl Control.stride) (fun _ => true) (halt false) layer.body hh rfl
      (by rw [change_stride]; exact hc) htail
    refine ⟨_, ?_, run⟩
    rw [Nat.succ_mul]
    omega

private theorem phase_run (h : LayerRuns layer view next limit) (a left : ℕ) (ha : a+1 ≤ b) (x : X) :
    ∃ t ≤ 1 + (5*(a+1)+2) + ((a+1)*(limit+1)+1),
      (phaseBody layer).Runs t (bank (view x) left a 0)
        (bank (view ((strides b (a+1) ha (a+1) le_rfl).foldl next x)) left (a+1) 0) := by
  obtain ⟨t, ht, hh⟩ := strides_run layer view next limit h (a+1) left ha (a+1) le_rfl x
  have inc : (FiniteRoutine.ofRoutine (push (.inl Control.phase) true)).Runs 1
      (bank (view x) left a 0) (bank (view x) left (a+1) 0) := incPhase_run ..
  exact ⟨_, by omega, (inc.followedBy (copyPhase_run (view x) left (a+1))).followedBy hh⟩

private theorem remaining_run (h : LayerRuns layer view next limit) (x : X) (left a : ℕ) (htotal : a+left=b) :
    ∃ t ≤ left*((limit+6)*b+5)+1,
      (program layer).Runs t (bank (view ((phases b a (by omega)).foldl next x)) left a 0)
        (bank (view ((phases b b le_rfl).foldl next x)) 0 b 0) := by
  induction left generalizing a with
  | zero =>
    simp only [Nat.add_zero] at htotal
    subst b
    exact ⟨1, by simp, Runs.popLoop_empty (Sum.inl Control.remaining) (fun _ => true) (halt false)
      (phaseBody layer).body (s := bank (view ((phases a a le_rfl).foldl next x)) 0 a 0) rfl⟩
  | succ left ih =>
    let y := (phases b a (by omega)).foldl next x
    obtain ⟨u, hu, hc⟩ := phase_run layer view next limit h a left (by omega) y
    obtain ⟨t, ht, tail⟩ := ih (a+1) (by omega)
    simp only [program, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] at tail
    have hs : (phases b (a+1) (by omega)).foldl next x = (strides b (a+1) (by omega) (a+1) le_rfl).foldl next y := by rw [phases, List.foldl_append]
    rw [hs] at tail
    have hh : bank (view y) (left+1) a 0 (.inl .remaining) = true :: List.replicate left true := List.replicate_succ
    have run := Runs.popLoop_true_continue (Sum.inl Control.remaining) (fun _ => true) (halt false)
      (phaseBody layer).body hh rfl (by rw [change_left]; exact hc) tail
    refine ⟨_, ?_, run⟩
    have hbound : 1+(1+(5*(a+1)+2)+((a+1)*(limit+1)+1)) ≤ (limit+6)*b+5 := calc
      _ = (limit+6)*(a+1)+5 := by ring
      _ ≤ _ := by gcongr; omega
    rw [Nat.succ_mul]
    omega

/-- From the initial unary global width, run every prescribed layer once
in chronological order. No address-width-dependent transition table is used. -/
theorem runs (h : LayerRuns layer view next limit) (x : X) :
    ∃ t ≤ b*((limit+6)*b+5)+1,
      (program layer).Runs t (bank (view x) b 0 0)
        (bank (view ((phases b b le_rfl).foldl next x)) 0 b 0) :=
  remaining_run layer view next limit h x b 0 (by omega)


/-- A bounded execution of each callback on the successive actual buffers.
This version permits callbacks whose run depends on having the appropriate
send and receive blocks at the front of the stream. -/
inductive Visits {b : ℕ} (layer : FiniteRoutine (Port K)) (limit : ℕ) :
    List (Stage b) → Stacks K → Stacks K → Prop
  | nil (x) : Visits layer limit [] x x
  | cons {s ss x y z t} (ht : t ≤ limit)
      (run : layer.Runs t (bank x (b-s.phase) s.phase s.stride) (bank y (b-s.phase) s.phase s.stride))
      (rest : Visits layer limit ss y z) : Visits layer limit (s::ss) x z

private theorem Visits.split {b : ℕ} {layer : FiniteRoutine (Port K)} {limit : ℕ}
    (ls rs : List (Stage b)) {x z : Stacks K} (h : Visits layer limit (ls++rs) x z) :
    ∃ y, Visits layer limit ls x y ∧ Visits layer limit rs y z := by
  induction ls generalizing x with
  | nil => exact ⟨x, .nil _, h⟩
  | cons s ss ih =>
    cases h with
    | cons ht run rest =>
      obtain ⟨y, first, tail⟩ := ih rest
      exact ⟨y, .cons ht run first, tail⟩

private theorem traceStrides {b limit : ℕ} (a : ℕ) (ha : a ≤ b) (k : ℕ) (hk : k ≤ a)
    {x z : Stacks K} (h : Visits layer limit (strides b a ha k hk) x z) :
    ∃ t ≤ k*(limit+1)+1, (eachStride layer).Runs t (bank x (b-a) a k) (bank z (b-a) a 0) := by
  induction k generalizing x with
  | zero =>
    cases h
    exact ⟨1, by simp, Runs.popLoop_empty (Sum.inl Control.stride) (fun _ => true) (halt false) layer.body
      (s := bank z (b-a) a 0) rfl⟩
  | succ k ih =>
    cases h with
    | @cons _ _ _ y _ u hu hc rest =>
      obtain ⟨t, ht, tail⟩ := ih (by omega) rest
      simp only [eachStride, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] at tail
      have hh : bank x (b-a) a (k+1) (.inl .stride) = true :: List.replicate k true := List.replicate_succ
      have run := Runs.popLoop_true_continue (Sum.inl Control.stride) (fun _ => true) (halt false) layer.body hh rfl
        (by rw [change_stride]; exact hc) tail
      refine ⟨_, ?_, run⟩
      rw [Nat.succ_mul]
      omega

/-- The unvisited phase suffix after finishing phase `a`. -/
private def future (b a : ℕ) : (k : ℕ) → a+k ≤ b → List (Stage b)
  | 0, _ => []
  | k+1, h =>
    strides b (a+1) (by omega) (a+1) le_rfl ++ future b (a+1) k (by omega)

private theorem phases_future (b a k : ℕ) (h : a+k ≤ b) :
    phases b a (by omega) ++ future b a k h = phases b (a+k) h := by
  induction k generalizing a with
  | zero => simp [future]
  | succ k ih =>
    rw [future, ← List.append_assoc, ← phases]
    simpa only [Nat.add_assoc, Nat.add_comm 1 k] using ih (a+1) (by omega)

private theorem traceFuture {b limit : ℕ} (a k : ℕ) (hk : a+k=b) {x z : Stacks K}
    (h : Visits layer limit (future b a k hk.le) x z) :
    ∃ t ≤ k*((limit+6)*b+5)+1, (program layer).Runs t (bank x k a 0) (bank z 0 b 0) := by
  induction k generalizing a x with
  | zero =>
    cases h
    simp only [Nat.add_zero] at hk
    subst b
    exact ⟨1, by simp, Runs.popLoop_empty (Sum.inl Control.remaining) (fun _ => true) (halt false)
      (phaseBody layer).body (s := bank z 0 a 0) rfl⟩
  | succ k ih =>
    rw [future] at h
    obtain ⟨y, first, rest⟩ := h.split _ _
    obtain ⟨t, ht, hstr⟩ := traceStrides layer (a+1) (by omega) (a+1) le_rfl first
    rw [show b-(a+1)=k by omega] at hstr
    have inc : (FiniteRoutine.ofRoutine (push (.inl Control.phase) true)).Runs 1
        (bank x k a 0) (bank x k (a+1) 0) := incPhase_run ..
    have body := (inc.followedBy (copyPhase_run x k (a+1))).followedBy hstr
    obtain ⟨v, hv, tail⟩ := ih (a+1) (by omega) rest
    simp only [program, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] at tail
    have hh : bank x (k+1) a 0 (.inl .remaining) = true :: List.replicate k true := List.replicate_succ
    have run := Runs.popLoop_true_continue (Sum.inl Control.remaining) (fun _ => true) (halt false)
      (phaseBody layer).body hh rfl (by rw [change_left]; exact body) tail
    refine ⟨_, ?_, run⟩
    have hbound : 1+(1+(5*(a+1)+2)+((a+1)*(limit+1)+1)) ≤ (limit+6)*b+5 := calc
      _ = (limit+6)*(a+1)+5 := by ring
      _ ≤ _ := by gcongr; omega
    rw [Nat.succ_mul k]
    omega

/-- Each callback need only run on the state it actually receives. -/
theorem runs_of_visits {b limit : ℕ} {x z : Stacks K} (h : Visits layer limit (phases b b le_rfl) x z) :
    ∃ t ≤ b*((limit+6)*b+5)+1, (program layer).Runs t (bank x b 0 0) (bank z 0 b 0) := by
  have eq : future b 0 b (by omega) = phases b b le_rfl := by
    simpa only [phases, List.nil_append, Nat.zero_add] using phases_future b 0 b (by omega)
  apply traceFuture layer 0 b (by omega)
  rwa [eq]


/-- Compose stage computations that consume a chronological suffix of the
incident stream. Local stages take an empty prefix. The final stage returns
whatever tail the caller placed after the sorting fields. -/
theorem Visits.of_stream {b limit : ℕ} (layer : FiniteRoutine (Port K)) {A : Type*}
    (data : A → List Bool → Stacks K) (update : A → Stage b → A) (field : Stage b → List Bool)
    (one : ∀ (x : A) (s : Stage b) (tail : List Bool), ∃ t ≤ limit,
      layer.Runs t (bank (data x (field s ++ tail)) (b-s.phase) s.phase s.stride)
        (bank (data (update x s) tail) (b-s.phase) s.phase s.stride))
    (ss : List (Stage b)) (x : A) (tail : List Bool) :
    Visits layer limit ss (data x (ss.flatMap field ++ tail)) (data (ss.foldl update x) tail) := by
  induction ss generalizing x with
  | nil => exact .nil _
  | cons s ss ih =>
    obtain ⟨t, ht, h⟩ := one x s (ss.flatMap field ++ tail)
    rw [List.flatMap_cons, List.append_assoc]
    exact .cons ht h (ih (update x s))

end RAMTape.SortSchedule

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortScheduleFields
section
/-!
# Streaming the physical exchange blocks in stage order

Local strides leave the incident stream untouched. At every cross-site
stride its next two whole blocks are the outgoing and incoming fields for
that layer. Thus one forward pass over the stream implements the address
formula of Lemma 10.1 without storing a numerical global wire address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortSchedule

open RAMSort RAMLayout

/-- Physical layer number, present only for cross-site comparisons. -/
def exchangeNumber {b : ℕ} (h : ℕ) (s : Stage b) : Option ℕ :=
  if h ≤ s.stride then some (layerCount (s.phase-h-1) + (s.phase-s.stride-1)) else none

theorem exchangeNumber_eq {h d : ℕ} (s : Stage (h+d)) (hc : h ≤ s.stride) :
    exchangeNumber h s = some (((crossStageEquiv h d).symm ⟨s,hc⟩).ordinal.val) := by
  simp [exchangeNumber, hc, crossStageEquiv, Layer.ordinal]

private theorem strides_numbers {b : ℕ} (h a : ℕ) (ha : a ≤ b) (k : ℕ) (hk : k ≤ a) :
    (strides b a ha k hk).filterMap (exchangeNumber h) =
      List.range' (layerCount (a-h-1)+(a-k)) (k-h) := by
  induction k with
  | zero => simp [strides]
  | succ k ih =>
    rw [strides, List.filterMap_cons]
    by_cases hc : h ≤ k
    · have hcount : k+1-h = (k-h)+1 := by omega
      have hpos : layerCount (a-h-1)+(a-(k+1))+1 = layerCount (a-h-1)+(a-k) := by omega
      simp only [exchangeNumber, hc, ite_true, ih (by omega), hcount, List.range', hpos]
      congr 2
    · simp only [exchangeNumber, hc, ite_false, ih (by omega)]
      rw [show k-h=0 by omega, show k+1-h=0 by omega]
      rfl

private theorem phases_numbers {b : ℕ} (h a : ℕ) (ha : a ≤ b) :
    (phases b a ha).filterMap (exchangeNumber h) = List.range' 0 (layerCount (a-h)) := by
  induction a with
  | zero => simp [phases, layerCount]
  | succ a ih =>
    rw [phases, List.filterMap_append, ih, strides_numbers]
    simp only [Nat.sub_self, Nat.add_zero]
    by_cases hle : h ≤ a
    · have he : a+1-h=(a-h)+1 := by omega
      rw [he, Nat.add_sub_cancel]
      have ht (v : ℕ) : layerCount (v+1) = layerCount v + (v+1) := by
        rw [layerCount, layerCount, Nat.choose_succ_succ (v+1) 1, Nat.choose_one_right, Nat.add_comm]
      rw [ht]
      simpa only [Nat.zero_add] using
        (List.range'_append_1 (s := 0) (m := layerCount (a-h)) (n := a-h+1))
    · rw [show a+1-h=0 by omega, show a-h=0 by omega]
      rfl

/-- Reading two consecutive blocks per cross stride visits physical layer
ordinals from zero up to the full incident width, in exactly that order. -/
theorem exchangeNumbers (h d : ℕ) :
    (phases (h+d) (h+d) le_rfl).filterMap (exchangeNumber h) = List.range (layerCount d) := by
  simpa only [Nat.add_sub_cancel_left, List.range_eq_range'] using phases_numbers h (h+d) le_rfl

/-- Concatenating the blocks in execution order gives the same input stream
as iterating over their physical field indices. -/
theorem exchangeStream (h d : ℕ) (field : ℕ → List Bool) :
    ((phases (h+d) (h+d) le_rfl).filterMap (exchangeNumber h)).flatMap field =
      (List.range (layerCount d)).flatMap field := by rw [exchangeNumbers]


variable {d H w : ℕ}

/-- The two contiguous directions reserved for a physical layer ordinal. -/
def fieldPair (incident : Fin (width d H w) → Bool) (i : ℕ) : List Bool :=
  if hi : i < layerCount d then
    let layer := (layerEquiv d).symm ⟨i, hi⟩
    (List.ofFn fun j : Fin (blockBits H w) => incident (offset d H w (.inr (layer, 0, j)))) ++
      (List.ofFn fun j : Fin (blockBits H w) => incident (offset d H w (.inr (layer, 1, j))))
  else []

private theorem two_fields {n : ℕ} (f : Fin (2*n) → Bool) :
    List.ofFn f = (List.ofFn fun j : Fin n => f (finProdFinEquiv (0, j))) ++
      (List.ofFn fun j : Fin n => f (finProdFinEquiv (1, j))) := by
  rw [SuccessorFields.raw_eq_flatten]
  simp [List.ofFn_succ]

private theorem ordinal_map {α : Type*} (f : ℕ → α) (n : ℕ) :
    (List.ofFn fun i : Fin n => f i.val) = (List.range n).map f := by
  apply List.ext_getElem (by simp)
  intros
  simp

/-- The tape bytes consumed by the successor pass and by the chronological
stage loop are exactly the supplied incident bit vector, including for
arbitrary malformed record encodings. -/
theorem incident_stream (h : ℕ) (incident : Fin (width d H w) → Bool) :
    List.ofFn incident =
      (List.ofFn fun j : Fin (8*w) => incident (offset d H w (.inl (0,j)))) ++
      (List.ofFn fun j : Fin (8*w) => incident (offset d H w (.inl (1,j)))) ++
      ((phases (h+d) (h+d) le_rfl).filterMap (exchangeNumber h)).flatMap (fieldPair incident) := by
  rw [exchangeNumbers, List.flatMap_def, ← ordinal_map]
  apply (List.ofFn_add (n := 2*(8*w)) (m := layerCount d * (2*blockBits H w)) (f := incident)).trans
  congr 1
  · exact two_fields _
  · rw [SuccessorFields.raw_eq_flatten]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    rw [fieldPair, dite_eq_left i.isLt]
    have he : layerEquiv d ((layerEquiv d).symm i) = i := Equiv.apply_symm_apply _ _
    have pair (dir : Fin 2) (j : Fin (blockBits H w)) :
        offset d H w (.inr ((layerEquiv d).symm i, dir, j)) =
          Fin.natAdd (2*(8*w)) (finProdFinEquiv (i,finProdFinEquiv (dir,j))) := by
      change Fin.natAdd _ (finProdFinEquiv (layerEquiv d ((layerEquiv d).symm i), _)) = _
      rw [he]
    simpa only [pair] using
      (two_fields (fun j : Fin (2*blockBits H w) =>
        incident (Fin.natAdd (2*(8*w)) (finProdFinEquiv (i,j)))))

end RAMTape.SortSchedule

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeRoutineTotalPorts
section
/-!
# All-branch stopping bounds for framed stack routines

Installing an injective port map preserves each stack transition and both branches of every
choice. The same residual fuel is passed to the continuation, with the local outputs written
back into the caller's untouched frame.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.FiniteRoutine

variable {K L : Type} [DecidableEq K] [DecidableEq L]

/-- Transport the continuation predicate through the installed ports, at any control label. -/
theorem allStopsFrom_onPorts (r : FiniteRoutine K) (ports : K → L) (hp : Function.Injective ports)
    (base : Stacks L) (c : ℕ → Stacks L → Prop) (n : ℕ) (q : Option r.State) (s : Stacks K) :
    (r.onPorts ports).body.AllStopsFrom c n q (installStacks ports base s) ↔
      r.body.AllStopsFrom (fun fuel out => c fuel (installStacks ports base out)) n q s := by
  induction n generalizing q s with
  | zero => cases q <;> rfl
  | succ n ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [Routine.AllStopsFrom]
      have hcode : (r.onPorts ports).body.code q = (r.body.code q).rename ports id := rfl
      rw [hcode]
      cases r.body.code q <;> simp [installStacks_at hp, installStacks_update hp, ih]

/-- The local machine starts with exactly the caller's stacks at its named ports. -/
theorem allStops_onPorts (r : FiniteRoutine K) (ports : K → L) (hp : Function.Injective ports)
    (base : Stacks L) (c : ℕ → Stacks L → Prop) (n : ℕ) :
    (r.onPorts ports).body.AllStops c n base ↔
      r.body.AllStops (fun fuel out => c fuel (installStacks ports base out)) n (base ∘ ports) := by
  have h := allStopsFrom_onPorts r ports hp base c n (some r.body.entry) (base ∘ ports)
  rwa [installStacks_eq hp base (base ∘ ports) (fun _ => rfl)] at h

end RAMTape.FiniteRoutine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.AdviceBitLookup
section
/-! # Reading a bit at a unary address in circuit advice

The instruction stream starts with one `true` per skipped value and a terminating
`false`. The routine saves the skipped prefix, copies the addressed bit to the
result stack, and restores the valuation stack in its original order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AdviceBitLookup

/-- The four stacks used to consume a unary address, inspect the valuation, save its skipped
prefix, and return the selected bit. -/
inductive Port where
  | stream | values | scratch | result
  deriving DecidableEq

instance : Fintype Port :=
  ⟨{.stream, .values, .scratch, .result}, fun p => by cases p <;> simp⟩

/-- Finite control for skipping valuation bits, reading the addressed bit, and restoring the
skipped prefix in its original order. -/
inductive State where
  | index | skip | save (b : Bool) | read | replace (b : Bool) | write (b : Bool)
  | restore | put (b : Bool) | done | reject
  deriving DecidableEq, Fintype

/-- Fixed finite control. A missing delimiter or an out-of-bounds address rejects. -/
def code : StackCode Port State
  | .index => .pop .stream fun b => b.elim .reject fun v => if v then .skip else .read
  | .skip => .pop .values fun b => b.elim .reject .save
  | .save b => .push .scratch b .index
  | .read => .pop .values fun b => b.elim .reject .replace
  | .replace b => .push .values b (.write b)
  | .write b => .push .result b .restore
  | .restore => .pop .scratch fun b => b.elim .done .put
  | .put b => .push .values b .restore
  | .done => .halt true
  | .reject => .halt false

/-- Assign the supplied instruction stream, valuation, saved prefix, and output to their
respective lookup stacks. -/
def store (stream values scratch result : List Bool) : Stacks Port
  | .stream => stream
  | .values => values
  | .scratch => scratch
  | .result => result

private theorem update_store (a v s r xs : List Bool) (p : Port) :
    Function.update (store a v s r) p xs = match p with
      | .stream => store xs v s r
      | .values => store a xs s r
      | .scratch => store a v xs r
      | .result => store a v s xs := by
  funext q
  cases p <;> cases q <;> simp [store, Function.update]

local macro "lookup_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [update_store, store, List.head?_cons, List.tail_cons,
    List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, ite_true, ite_false,
    Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true])

theorem scan (pre : List Bool) (bit : Bool) (rest stream saved result : List Bool) :
    StackRuns code (3 * pre.length + 4) .index
      (store (List.replicate pre.length true ++ false :: stream) (pre ++ bit :: rest) saved result)
      .restore (store stream (bit :: rest) (pre.reverse ++ saved) (bit :: result)) := by
  induction pre generalizing saved with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.replicate_zero, List.nil_append,
      List.reverse_nil]
    lookup_step; lookup_step; lookup_step; lookup_step
    exact .nil ..
  | cons a pre ih =>
    simp only [List.length_cons, Nat.mul_succ, List.replicate_succ, List.cons_append,
      List.reverse_cons, List.append_assoc]
    lookup_step; lookup_step; lookup_step
    exact ih (a :: saved)

theorem restore (stream values saved result : List Bool) :
    StackRuns code (2 * saved.length + 1) .restore (store stream values saved result)
      .done (store stream (saved.reverse ++ values) [] result) := by
  induction saved generalizing values with
  | nil =>
    lookup_step
    exact .nil ..
  | cons a saved ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    lookup_step; lookup_step
    exact ih (a :: values)

/-- A lookup takes exactly five instructions per skipped bit and five fixed
instructions. Both the remaining advice and the old result tail are preserved. -/
theorem lookup_runs (values streamTail resultTail : List Bool) (k : ℕ) (hk : k < values.length) :
    StackRuns code (5 * k + 5) .index
      (store (List.replicate k true ++ false :: streamTail) values [] resultTail)
      .done (store streamTail values [] (values[k] :: resultTail)) := by
  have length_pre : (values.take k).length = k := by simp [hk.le]
  have split : values.take k ++ values[k] :: values.drop (k + 1) = values := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have fwd := scan (values.take k) values[k] (values.drop (k + 1)) streamTail [] resultTail
  have rev := restore streamTail (values[k] :: values.drop (k + 1)) (values.take k).reverse
    (values[k] :: resultTail)
  simp only [length_pre, split, List.append_nil] at fwd
  simp only [List.length_reverse, List.reverse_reverse, length_pre, split] at rev
  simpa only [show 3 * k + 4 + (2 * k + 1) = 5 * k + 5 by omega] using fwd.trans rev

/-- A normal lookup returns to its caller. The malformed-input halt still rejects. -/
def routine : FiniteRoutine Port := FiniteRoutine.ofStackCode code id .index (fun q => decide (q = .done))

theorem routine_runs (values streamTail resultTail : List Bool) (k : ℕ) (hk : k < values.length) :
    routine.Runs (5 * k + 5)
      (store (List.replicate k true ++ false :: streamTail) values [] resultTail)
      (store streamTail values [] (values[k] :: resultTail)) := by
  apply FiniteRoutine.runs_ofStackCode_framed Function.injective_id rfl rfl
    (fun q h => by simp only [decide_eq_true_eq] at h; subst q; rfl) (lookup_runs ..)
  · exact fun _ => rfl
  · exact fun _ => rfl
  · intro q h
    exact (h q rfl).elim

end RAMTape.AdviceBitLookup

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.EvaluatorRoutineFrame
section
/-! # Framing nondeterministic evaluator callbacks

Renaming a returning routine into a larger bank of stacks leaves every other
stack available to the scheduler. Each binary choice retains its two slots,
and the continuation receives the residual fuel on that particular path.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.FiniteRoutine

variable {K L : Type} [DecidableEq K] [DecidableEq L]

/-- Exact continuation semantics on a disjoint set of named ports. -/
theorem countFrom_onPorts (r : FiniteRoutine K) (ports : K → L) (hp : Function.Injective ports)
    (base : Stacks L) (c : ℕ → Stacks L → ℕ) (n : ℕ) (q : Option r.State) (s : Stacks K) :
    (r.onPorts ports).body.countFrom c n q (installStacks ports base s) =
      r.body.countFrom (fun fuel out => c fuel (installStacks ports base out)) n q s := by
  induction n generalizing q s with
  | zero => cases q <;> rfl
  | succ n ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [Routine.countFrom]
      have hcode : (r.onPorts ports).body.code q = (r.body.code q).rename ports id := rfl
      rw [hcode]
      cases r.body.code q <;> simp [installStacks_at hp, installStacks_update hp, ih]

/-- The entry point of a framed routine can be invoked from an arbitrary caller state. -/
theorem count_onPorts (r : FiniteRoutine K) (ports : K → L) (hp : Function.Injective ports)
    (base : Stacks L) (c : ℕ → Stacks L → ℕ) (n : ℕ) :
    (r.onPorts ports).body.count c n base =
      r.body.count (fun fuel out => c fuel (installStacks ports base out)) n (base ∘ ports) := by
  have h := countFrom_onPorts r ports hp base c n (some r.body.entry) (base ∘ ports)
  rwa [installStacks_eq hp base (base ∘ ports) (fun _ => rfl)] at h

end RAMTape.FiniteRoutine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeWordISAClear
section
/-!
# Clearing a finite set of work stacks

An opcode may retain intermediate words at its return boundary. The caller
clears those stacks before the next instruction, using one pop per bit and
one empty-stack test per selected stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

variable {r k : ℕ}

/-- Clear each listed port by popping its bits until the stack is empty, then return. -/
def clearList : List (Port r k) → FiniteRoutine (Port r k)
  | [] => .ret
  | k :: ks => (clearPort k).followedBy (clearList ks)

/-- Clearing a stack twice has the same result as clearing it once. -/
def cleared (ks : List (Port r k)) (s : Stacks (Port r k)) : Stacks (Port r k) := fun i => if i ∈ ks then [] else s i

theorem clearList_runs (ks : List (Port r k)) (s : Stacks (Port r k)) (bound : ℕ)
    (h : ∀ i ∈ ks, (s i).length ≤ bound) :
    ∃ n ≤ ks.length * (bound + 1) + 1, (clearList ks).Runs n s (cleared ks s) := by
  induction ks generalizing s with
  | nil =>
    have he : cleared [] s = s := by funext i; simp [cleared]
    exact ⟨1, by simp, he.symm ▸ Routine.runs_ret s⟩
  | cons k ks ih =>
    obtain ⟨t, ht, run⟩ := ih (Function.update s k []) (by
      intro i hi
      by_cases he : i = k
      · simp [he]
      · simpa [Function.update_of_ne he] using h i (List.mem_cons_of_mem _ hi))
    have he : cleared ks (Function.update s k []) = cleared (k :: ks) s := by
      funext i
      by_cases hk : i = k <;> by_cases hi : i ∈ ks <;> simp [cleared, hk, hi]
    rw [he] at run
    refine ⟨(s k).length + 1 + t, ?_, (clearPort_runs k s).followedBy run⟩
    have hh := h k (by simp)
    simp only [List.length_cons, Nat.succ_mul]
    omega

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeWordShiftMove
section
/-!
# Stack transfers in the variable-shift machine

Each transfer pops the source and pushes its bits onto the destination.
The final empty-stack test accounts for one step beyond the two steps per
bit. Discarding the remaining shift amount needs only the pops.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Shift

open RAMTape

local macro "move_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none, update_store])

local macro "transfer_stack " src:Lean.Parser.Tactic.elimTarget " into " dst:ident : tactic => `(tactic|
  induction $src generalizing $dst with
  | nil => move_step; exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    move_step
    move_step
    exact ih (b :: $dst))

theorem prepare_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (2 * t.length + 1) .prepare (store a d t o s)
      .loop (store a (t.reverse ++ d) [] o s) := by
  transfer_stack t into d

theorem reverseData_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (2 * d.length + 1) .reverseData (store a d t o s)
      .restoreData (store a [] (d.reverse ++ t) o s) := by
  transfer_stack d into t

theorem restoreData_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (2 * t.length + 1) .restoreData (store a d t o s)
      .finish (store a d [] (t.reverse ++ o) s) := by
  transfer_stack t into o

theorem reverseOut_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (2 * o.length + 1) .reverseOut (store a d t o s)
      .done (store a d (o.reverse ++ t) [] s) := by
  transfer_stack o into t

theorem discard_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (a.length + 1) .discard (store a d t o s)
      .finish (store [] d t o s) := by
  induction a with
  | nil => move_step; exact .nil ..
  | cons b a ih =>
    simp only [List.length_cons]
    move_step
    exact ih

end TapeWord.Shift

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.QueryMachine
section


/-!
# Clocked simulation of a finite query program

For every query the head scans to the end of the input, then back to the selected payload
bit. The bound allows one final transition into a halting state, including on query timeout.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace QueryMachine

open UniversalMachine TableCompiler QueryTape

variable {k : ℕ} {Q : Type*} [Fintype Q] (p : QueryProgram k Q) (t : ℕ)

private theorem readAtEnd (pre : Word) (x : Fin k → Bool) (r : Fin (t + 1)) (q : Q)
    {i : Fin k} {low high : Q} (hr : r.val ≠ 0) (hq : p.step q = .read i low high)
    (budget : ℕ) :
    countAt p t (pre ++ List.ofFn x) (pre.length + k) (r, q, 0) (k - i.val + 1 + budget) =
      countAt p t (pre ++ List.ofFn x) (pre.length + i.val)
        (predFin r, if x i then high else low, 0) budget := by
  let input := pre ++ List.ofFn x
  let base := pre.length + i.val
  let rem := k - i.val - 1
  have hphase : rem + 1 < k + 1 := by dsimp [rem]; omega
  let one : Fin (k + 1) := ⟨1, by omega⟩
  have hlast : input.length = pre.length + k := by simp [input]
  have hblank : (atPosition input (pre.length + k)).head = 0 := hlast ▸ head_atPosition_length input
  have hpos : pre.length + k = (base + rem) + 1 := by dsimp [base, rem]; omega
  have hoff : offset i = ⟨rem + 1, hphase⟩ := by apply Fin.ext; dsimp [offset, rem]; omega
  have depart (j : ℕ) :
      countAt p t input (pre.length + k) (r, q, 0) (j + 1) =
        countAt p t input (base + rem) (r, q, ⟨rem + 1, hphase⟩) j := by
    rw [countAt_step, hblank]
    simp [command, hq, hr, hoff, moveTape, hpos, move_left_atPosition_succ, countAt]
  have read : countAt p t input base (r, q, one) (budget + 1) =
      countAt p t input base (predFin r, if x i then high else low, 0) budget := by
    rw [countAt_step, show (atPosition input base).head = _ from head_atPosition_suffix pre x i]
    cases x i <;> simp [command, hq, hr, one, countAt, moveTape]
  have htime : k - i.val + 1 + budget = (rem + (budget + 1)) + 1 := by dsimp [rem]; omega
  rw [htime]
  exact (depart _).trans ((scanLeft p t input hr hq base rem (budget + 1) hphase).trans read)

private theorem runAt (pre : Word) (x : Fin k → Bool) (d : ℕ) (r : Fin (t + 1))
    (hrd : r.val = d) (q : Q) (pos ticks : ℕ) (hpos : pos ≤ pre.length + k)
    (ht : d * (pre.length + k + k + 1) + 1 ≤ ticks) :
    countAt p t (pre ++ List.ofFn x) pos (r, q, 0) ticks = (p.eval x d q).toNat := by
  induction d generalizing r q pos ticks with
  | zero =>
    obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
    rw [countAt_step]
    cases hq : p.step q with
    | halt b => cases b <;> simp [command, hq, QueryProgram.eval]
    | read i low high => simp [command, hq, hrd, QueryProgram.eval]
  | succ d ih =>
    cases hq : p.step q with
    | halt b =>
      obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      rw [countAt_step]
      cases b <;> simp [command, hq, QueryProgram.eval]
    | read i low high =>
      let input := pre ++ List.ofFn x
      let dist := pre.length + k - pos
      let budget := ticks - (dist + (k - i.val + 1))
      have hr : r.val ≠ 0 := by omega
      have hlen : input.length = pre.length + k := by simp [input]
      have hend : pos + dist = input.length := by dsimp [dist]; omega
      rw [Nat.succ_mul] at ht
      have hbudget : d * (pre.length + k + k + 1) + 1 ≤ budget := by dsimp [budget, dist]; omega
      have htime : ticks = dist + (k - i.val + 1 + budget) := by dsimp [budget, dist]; omega
      have hpred : (predFin r).val = d := by dsimp [predFin]; omega
      simp only [QueryProgram.eval, hq]
      rw [htime, scanRight p t input hr hq pos dist _ hend, hlen, readAtEnd p t pre x r q hr hq]
      exact ih (predFin r) hpred _ (pre.length + i.val) budget (by omega) hbudget

/-- At every clock above the bound the literal table counts exactly the query result. -/
theorem correct (pre : Word) (x : Fin k → Bool) (ticks : ℕ)
    (ht : t * (pre.length + k + k + 1) + 1 ≤ ticks) :
    paths (machine p t) ticks (initial (machine p t) (pre ++ List.ofFn x)) =
      (p.eval x t p.start).toNat := by
  rw [machine, initial_eq_running]
  exact runAt p t pre x t (Fin.last t) rfl p.start 0 ticks (Nat.zero_le _) ht

end QueryMachine

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMTapeSortGatherWord
section


/-! # Moving one word of a sort block onto a reverse buffer

The input and buffer hold arbitrary bits. A separate unary word-width stack
is restored after the move so the same finite control can read all five
fields of a record and all records before the selected slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortGather

/-- Gather ports for the record block, unary offset and width, reversible width counter,
skipped and selected buffers and output. -/
inductive Port where
  | block | offset | width | widthBack | saved | recordBack | output
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

namespace WordMove

/-- The word mover's source block, reversible width tally and reverse destination buffer. -/
inductive Port where
  | block | width | widthBack | dest
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Control for moving a fixed-width word bit by bit, saving width markers, then restoring the
width tally. -/
inductive Phase where
  | tick | read | save (b : Bool) | mark | rewind | put | done | reject
  deriving DecidableEq, Fintype

/-- Use one width marker per bit moved from the block to the destination and restore all
markers at the end of the word. -/
def code : StackCode Port Phase
  | .tick => .pop .width fun m => m.elim .rewind fun _ => .read
  | .read => .pop .block fun b => b.elim .reject .save
  | .save b => .push .dest b .mark
  | .mark => .push .widthBack true .tick
  | .rewind => .pop .widthBack fun m => m.elim .done fun _ => .put
  | .put => .push .width true .rewind
  | .done => .halt true
  | .reject => .halt false

def bank (block width back dest : List Bool) : Stacks Port
  | .block => block
  | .width => width
  | .widthBack => back
  | .dest => dest

private theorem update_bank (block width back dest val : List Bool) (p : Port) :
    Function.update (bank block width back dest) p val = match p with
      | .block => bank val width back dest
      | .width => bank block val back dest
      | .widthBack => bank block width val dest
      | .dest => bank block width back val := by
  funext j
  cases p <;> cases j <;> rfl

local macro "move_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none, update_bank])

private theorem collect (data tail back dst : List Bool) :
    StackRuns code (4 * data.length + 1) .tick
      (bank (data ++ tail) (List.replicate data.length true) back dst)
      .rewind (bank tail [] (List.replicate data.length true ++ back) (data.reverse ++ dst)) := by
  induction data generalizing back dst with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.nil_append, List.reverse_nil,
      List.replicate_zero]
    move_step
    exact .nil ..
  | cons b bs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.cons_append, List.reverse_cons,
      List.append_assoc]
    rw [List.replicate_succ (n := bs.length)]
    move_step
    move_step
    move_step
    move_step
    have hr := ih (true :: back) (b :: dst)
    rw [← List.singleton_append (x := true), ← List.append_assoc, ← List.replicate_succ', List.replicate_succ] at hr
    exact hr

theorem restore (block width dest : List Bool) (n : ℕ) :
    StackRuns code (2*n+1) .rewind (bank block width (List.replicate n true) dest) .done
      (bank block (List.replicate n true ++ width) [] dest) := by
  induction n generalizing width with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.mul_zero, Nat.zero_add]
    move_step
    exact .nil ..
  | succ n ih =>
    rw [Nat.mul_succ, List.replicate_succ (n := n)]
    move_step
    move_step
    have hr := ih (true :: width)
    rw [← List.singleton_append (x := true), ← List.append_assoc, ← List.replicate_succ', List.replicate_succ] at hr
    exact hr

theorem runs (s : Stacks Port) (data tail : List Bool)
    (hb : s .block = data ++ tail) (hw : s .width = List.replicate data.length true)
    (ht : s .widthBack = []) :
    StackRuns code (6*data.length+2) .tick s .done
      (Function.update (Function.update s .block tail) .dest (data.reverse ++ s .dest)) := by
  have h₁ := collect data tail [] (s .dest)
  have h₂ := restore tail [] (data.reverse ++ s .dest) data.length
  simp only [List.append_nil] at h₁ h₂
  have hs : bank (data ++ tail) (List.replicate data.length true) [] (s .dest) = s := by
    funext p
    cases p <;> simp [bank, hb, hw, ht]
  have hu : bank tail (List.replicate data.length true) [] (data.reverse ++ s .dest) =
      Function.update (Function.update s .block tail) .dest (data.reverse ++ s .dest) := by
    funext p
    cases p <;> simp [bank, hw, ht]
  rw [hs] at h₁
  rw [hu] at h₂
  convert h₁.trans h₂ using 1
  omega

end WordMove

/-- Distinguish a word from a skipped record from one belonging to the selected record. -/
inductive Buffer where
  | skipped | selected
  deriving DecidableEq

/-- Use the saved-prefix port for skipped words and the selected-record reverse buffer for
selected words. -/
def Buffer.dest : Buffer → Port
  | .skipped => .saved
  | .selected => .recordBack

def wordPorts (b : Buffer) : WordMove.Port → Port
  | .block => .block
  | .width => .width
  | .widthBack => .widthBack
  | .dest => b.dest

private theorem injective_wordPorts (b : Buffer) : Function.Injective (wordPorts b) := by
  intro i j h
  cases b <;> cases i <;> cases j <;> first | rfl | cases h

/-- Move one width-delimited word from the current block to the named reverse buffer. -/
def word (b : Buffer) : FiniteRoutine Port :=
  .ofStackCode WordMove.code (wordPorts b) .tick fun q => decide (q = .done)

theorem word_runs (b : Buffer) (s : Stacks Port) (data tail : List Bool)
    (hb : s .block = data ++ tail) (hw : s .width = List.replicate data.length true)
    (ht : s .widthBack = []) :
    (word b).Runs (6*data.length+2) s
      (Function.update (Function.update s .block tail) b.dest (data.reverse ++ s b.dest)) := by
  let small := s ∘ wordPorts b
  unfold word
  apply FiniteRoutine.runs_ofStackCode_framed (src := WordMove.code) (injective_wordPorts b)
    (normal := fun q => decide (q = .done)) (entry := .tick) (exit := .done) rfl rfl
    (fun q h => by have hq : q = .done := of_decide_eq_true h; subst q; rfl)
    (WordMove.runs small data tail hb hw ht) (fun _ => rfl)
  · intro i
    cases b <;> cases i <;> simp [wordPorts, Buffer.dest, small]
  · intro j hj
    simp [show j ≠ b.dest from Ne.symm (hj .dest), show j ≠ .block from Ne.symm (hj .block)]

end RAMTape.SortGather

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.QueryPrefix
section


/-!
# Query predicates as coefficients of the explicit family

The literal encoding of a bounded query program supplies a fixed prefix.
Appending any payload computes its Boolean query result with the universal
coefficient machine's prescribed clock.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace QueryMachine

open UniversalMachine

/-- A single program prefix compiles the entire finite query program at a
given query budget. Every payload is interpreted with the fixed clock of §1.1. -/
theorem exists_prefix {k : ℕ} {Q : Type*} [Fintype Q] (p : QueryProgram k Q) (t : ℕ) :
    ∃ (l : ℕ) (bits : Fin l → Bool),
      l ≤ 1000 * ((t + 1) * Fintype.card Q * (k + 1) + 1) ^ 2 ∧
      ∀ x : Fin k → Bool, acceptingCount (Fin.append bits x) = (p.eval x t p.start).toNat := by
  let pre := programPrefix (machine p t)
  have hc : (machine p t).extra = (t + 1) * Fintype.card Q * (k + 1) := by
    simp [machine, TableCompiler.compile, Control, Nat.mul_assoc]
  refine ⟨pre.length, pre.get, (programPrefix_length_le _).trans_eq (by rw [hc]), ?_⟩
  intro x
  have hq : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨p.start⟩
  have hstates : t + 1 ≤ (machine p t).extra := by
    rw [hc]
    exact (Nat.le_mul_of_pos_right _ hq).trans (Nat.le_mul_of_pos_right _ (by omega))
  simp only [acceptingCount, List.ofFn_fin_append, List.ofFn_get, pre, decode_programPrefix]
  exact correct p t pre x _ (querySteps_le_clock rfl (queryPrefix_lower hstates))

end QueryMachine

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMTapeSortGatherScan
section


/-! # Scanning to a unary record offset

Five invocations of the word mover remove a physical record. An offset loop
repeats this fixed subprogram for the records preceding the selected one.
All skipped bits accumulate in reverse order for restoration.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortGather

open Routine

def words (b : Buffer) : ℕ → FiniteRoutine Port
  | 0 => .ret
  | n+1 => (word b).followedBy (words b n)

private theorem words_runs (b : Buffer) (w n : ℕ) (s : Stacks Port) (data tail : List Bool)
    (hlen : data.length = n*w) (hb : s .block = data ++ tail)
    (hw : s .width = List.replicate w true) (ht : s .widthBack = []) :
    (words b n).Runs (n*(6*w+2)+1) s
      (Function.update (Function.update s .block tail) b.dest (data.reverse ++ s b.dest)) := by
  induction n generalizing s data with
  | zero =>
    have hd : data = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst data
    simp only [List.nil_append] at hb
    simp only [words, Nat.zero_mul, Nat.zero_add, List.reverse_nil, List.nil_append, ← hb,
      Function.update_eq_self]
    exact runs_ret s
  | succ n ih =>
    let x := data.take w
    let xs := data.drop w
    have hs : x ++ xs = data := List.take_append_drop ..
    have hle : w ≤ data.length := by rw [hlen, Nat.succ_mul]; omega
    have hx : x.length = w := by simp [x, hle]
    have hxs : xs.length = n*w := by simp [xs, hlen, Nat.succ_mul]
    let mid := Function.update (Function.update s Port.block (xs ++ tail)) b.dest
      (x.reverse ++ s b.dest)
    have hm : s .block = x ++ (xs ++ tail) := by rw [← List.append_assoc, hs, hb]
    have first := word_runs b s x (xs++tail) hm (by rwa [hx]) ht
    have rest := ih mid xs hxs (by cases b <;> simp [mid, Buffer.dest])
      (by cases b <;> simp [mid, Buffer.dest, hw]) (by cases b <;> simp [mid, Buffer.dest, ht])
    have finish : Function.update (Function.update mid .block tail) b.dest (xs.reverse ++ mid b.dest) =
        Function.update (Function.update s .block tail) b.dest (data.reverse ++ s b.dest) := by
      rw [← hs, List.reverse_append, List.append_assoc]
      funext k
      cases b <;> cases k <;> simp [mid, Buffer.dest]
    rw [finish] at rest
    rw [hx] at first
    simpa only [words, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      FiniteRoutine.Runs.followedBy first rest

/-- Place the block, skipped prefix, selected record and output on their gather ports with
unary offset and width counters and empty width scratch. -/
def store (w i : ℕ) (block saved selected out : List Bool) : Stacks Port
  | .block => block
  | .offset => List.replicate i true
  | .width => List.replicate w true
  | .widthBack => []
  | .saved => saved
  | .recordBack => selected
  | .output => out

/-- The skipped prefix is saved bit-for-bit on a single reverse buffer. -/
def skip : FiniteRoutine Port := .ofRoutine
  (popLoop Port.offset (fun _ => true) (halt false) (words .skipped 5).body)

theorem skip_runs (w i : ℕ) (pre tail saved selected out : List Bool)
    (hlen : pre.length = i*(5*w)) :
    skip.Runs (i*(30*w+12)+1) (store w i (pre++tail) saved selected out)
      (store w 0 tail (pre.reverse++saved) selected out) := by
  induction i generalizing pre saved with
  | zero =>
    have h : pre = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst pre
    simp only [Nat.zero_mul, Nat.zero_add, List.nil_append, List.reverse_nil]
    exact Runs.popLoop_empty Port.offset (fun _ => true) (halt false) (words .skipped 5).body rfl
  | succ i ih =>
    let x := pre.take (5*w)
    let xs := pre.drop (5*w)
    have hs : x ++ xs = pre := List.take_append_drop ..
    have hle : 5*w ≤ pre.length := by rw [hlen, Nat.succ_mul i (5*w)]; omega
    have hx : x.length = 5*w := by simp [x, hle]
    have hxs : xs.length = i*(5*w) := by simp [xs, hlen, Nat.succ_mul]
    let start := store w (i+1) (pre++tail) saved selected out
    let one := store w i (pre++tail) saved selected out
    have head : start .offset = true :: List.replicate i true := List.replicate_succ
    have pop : Function.update start .offset (List.replicate i true) = one := by
      funext k
      cases k <;> rfl
    have hb := words_runs .skipped w 5 one x (xs++tail) hx
      (by change pre ++ tail = _; rw [← hs, List.append_assoc]) rfl rfl
    have hu : Function.update (Function.update one .block (xs++tail)) Buffer.skipped.dest
        (x.reverse ++ one Buffer.skipped.dest) = store w i (xs++tail) (x.reverse++saved) selected out := by
      funext k
      cases k <;> rfl
    rw [hu] at hb
    have rest := ih xs (x.reverse++saved) hxs
    have loop := Runs.popLoop_true_continue Port.offset (fun _ => true) (halt false)
      (words .skipped 5).body head rfl (by rw [pop]; exact hb) rest
    rw [show 1+(5*(6*w+2)+1)+(i*(30*w+12)+1) = (i+1)*(30*w+12)+1 by ring] at loop
    have hend : pre.reverse ++ saved = xs.reverse ++ (x.reverse ++ saved) := by
      rw [← hs, List.reverse_append, List.append_assoc]
    rw [hend]
    exact loop

/-- The selected record moves to its own reverse buffer, separate from the prefix. -/
def select : FiniteRoutine Port := words .selected 5

theorem select_runs (w i : ℕ) (data tail saved selected out : List Bool)
    (hlen : data.length = 5*w) :
    select.Runs (30*w+11) (store w i (data++tail) saved selected out)
      (store w i tail saved (data.reverse++selected) out) := by
  have h := words_runs .selected w 5 (store w i (data++tail) saved selected out) data tail hlen
    rfl rfl rfl
  have he : Function.update (Function.update (store w i (data++tail) saved selected out)
      .block tail) Buffer.selected.dest (data.reverse ++ selected) = store w i tail saved
      (data.reverse++selected) out := by
    funext k
    cases k <;> rfl
  change select.Runs _ _ (Function.update _ Buffer.selected.dest (data.reverse ++ selected)) at h
  rw [he, show 5*(6*w+2)+1 = 30*w+11 by ring] at h
  exact h

end RAMTape.SortGather

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.HardnessQuery
section


/-!
# Weighted Boolean predicates as projections of the universal family

A finite query program reads the bits of a proposed assignment. Each selected
bit contributes its assigned weight, which may be a scalar or a formal variable.
Pinning the literal program prefix and projecting the payload gives the sum of
those products over the accepted assignments, in every characteristic.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {R τ : Type*} [CommRing R] {k : ℕ}

/-- The formal generating polynomial of a Boolean predicate with variable or scalar weights. -/
noncomputable def weightedPredicate (accept : (Fin k → Bool) → Bool)
    (weight : Projection R (Fin k) τ) : MvPolynomial τ R :=
  ∑ x, if accept x then ∏ i, if x i then (weight i).elim X C else 1 else 0

theorem weightedPredicate_eq_projection (accept : (Fin k → Bool) → Bool)
    (weight : Projection R (Fin k) τ) :
    weight.hom (booleanPolynomial fun x => ((accept x).toNat : R)) =
      weightedPredicate accept weight := by
  classical
  simp only [Projection.hom, booleanPolynomial, weightedPredicate, map_sum, map_mul,
    map_prod, eval₂Hom_C, apply_ite, eval₂Hom_X', map_one]
  apply Finset.sum_congr rfl
  intro x _
  cases h : accept x <;> simp

/-- For a single weighted query program the source length is bounded explicitly
in its state count, query budget, and payload length. -/
theorem weightedQuery_projection {Q : Type*} [Fintype Q] (q : QueryProgram k Q)
    (fuel : ℕ) (weight : Projection R (Fin k) τ) :
    ∃ n, n ≤ 1000 * ((fuel + 1) * Fintype.card Q * (k + 1) + 1) ^ 2 + k ∧
      ∃ φ : Projection R (Fin n × Bool) τ,
        φ.hom (MvPolynomial.map (Int.castRingHom R) (P n)) =
          weightedPredicate (fun x => q.eval x fuel q.start) weight := by
  obtain ⟨l, bits, hsize, hcount⟩ := QueryMachine.exists_prefix q fuel
  let pin := pinVariables (R := R) bits (Equiv.refl (Fin k))
  have hp : pin.hom (MvPolynomial.map (Int.castRingHom R) (P (l + k))) =
      booleanPolynomial (fun x => ((q.eval x fuel q.start).toNat : R)) := by
    rw [map_P]
    apply pairedPolynomial_pin
    intro x
    exact congrArg (fun b : ℕ => (b : R)) (hcount x)
  refine ⟨l + k, Nat.add_le_add_right hsize k, weight.comp pin, ?_⟩
  rw [Projection.hom_comp, RingHom.comp_apply, hp, weightedPredicate_eq_projection]

/-- A polynomial-size family of query predicates gives one p-projection, including
all the finite initial lengths. Weights may be chosen independently at each length. -/
theorem weightedQuery_PProjects {F : Type*} [Field F] {τ : ℕ → Type}
    {k fuel : ℕ → ℕ} {Q : ℕ → Type} [∀ n, Fintype (Q n)]
    (q : ∀ n, QueryProgram (k n) (Q n)) (weights : ∀ n, Projection F (Fin (k n)) (τ n))
    (hk : PolynomiallyBounded k) (hf : PolynomiallyBounded fuel)
    (hq : PolynomiallyBounded fun n => Fintype.card (Q n)) :
    PProjects (fun n => weightedPredicate (fun x => (q n).eval x (fuel n) (q n).start) (weights n))
      (fun n => MvPolynomial.map (Int.castRingHom F) (P n)) := by
  choose r hr φ hφ using fun n => weightedQuery_projection (q n) (fuel n) (weights n)
  refine ⟨r, ?_, fun n => ⟨φ n, hφ n⟩⟩
  have hcontrols := ((hf.add (.const 1)).mul hq).mul (hk.add (.const 1))
  exact (((PolynomiallyBounded.const 1000).mul ((hcontrols.add (.const 1)).pow 2)).add hk).of_le hr

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMTapeSortGather
section


/-! # Fetching one record from an arbitrary physical sort block

The two reverse buffers restore the selected record and then the skipped
prefix. The selected record also goes to the operand stack in forward order.
The finite control depends only on the five-field record format. Neither the
word width nor the requested offset occurs in its states.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortGather

open Routine

def emit (x : Bool) := (push Port.block x).followedBy (push Port.output x)

def emitRecord : FiniteRoutine Port :=
  .ofRoutine (popLoop Port.recordBack (fun _ => true) (emit false) (emit true))

def rewindPrefix : FiniteRoutine Port :=
  .ofRoutine (popLoop Port.saved (fun _ => true) (push Port.block false) (push Port.block true))

private theorem set_block (w i : ℕ) (block saved selected out val : List Bool) :
    Function.update (store w i block saved selected out) .block val =
      store w i val saved selected out := by funext k; cases k <;> rfl

private theorem set_output (w i : ℕ) (block saved selected out val : List Bool) :
    Function.update (store w i block saved selected out) .output val =
      store w i block saved selected val := by funext k; cases k <;> rfl

private theorem set_saved (w i : ℕ) (block saved selected out val : List Bool) :
    Function.update (store w i block saved selected out) .saved val =
      store w i block val selected out := by funext k; cases k <;> rfl

private theorem set_recordBack (w i : ℕ) (block saved selected out val : List Bool) :
    Function.update (store w i block saved selected out) .recordBack val =
      store w i block saved val out := by funext k; cases k <;> rfl

private theorem emitRecord_runs (w i : ℕ) (block saved data out : List Bool) :
    emitRecord.Runs (3*data.length+1) (store w i block saved data out)
      (store w i (data.reverse++block) saved [] (data.reverse++out)) := by
  induction data generalizing block out with
  | nil =>
    exact Runs.popLoop_empty Port.recordBack (fun _ => true) (emit false) (emit true) rfl
  | cons b bs ih =>
    have pushB := runs_push Port.block b (store w i block saved bs out)
    have pushO := runs_push Port.output b (store w i (b::block) saved bs out)
    simp only [set_block, set_output, store] at pushB pushO
    have he := pushB.followedBy pushO
    have hh := Runs.popLoop_continue Port.recordBack (fun _ => true) (emit false) (emit true)
      (s := store w i block saved (b::bs) out) rfl rfl
      (by rw [set_recordBack]; cases b <;> exact he) (ih (b::block) (b::out))
    rw [show 1+(1+1)+(3*bs.length+1) = 3*(bs.length+1)+1 by omega] at hh
    simpa only [emitRecord, FiniteRoutine.ofRoutine, FiniteRoutine.Runs, List.reverse_cons,
      List.append_assoc, List.singleton_append, List.length_cons] using hh

private theorem rewindPrefix_runs (w i : ℕ) (block saved selected out : List Bool) :
    rewindPrefix.Runs (2*saved.length+1) (store w i block saved selected out)
      (store w i (saved.reverse++block) [] selected out) := by
  induction saved generalizing block with
  | nil =>
    exact Runs.popLoop_empty Port.saved (fun _ => true) (push Port.block false) (push Port.block true) rfl
  | cons b bs ih =>
    have hp := runs_push Port.block b (store w i block bs selected out)
    simp only [set_block, store] at hp
    have hh := Runs.popLoop_continue Port.saved (fun _ => true) (push Port.block false)
      (push Port.block true) (s := store w i block (b::bs) selected out) rfl rfl
      (by rw [set_saved]; cases b <;> exact hp) (ih (b::block))
    rw [show 1+1+(2*bs.length+1) = 2*(bs.length+1)+1 by omega] at hh
    simpa only [rewindPrefix, FiniteRoutine.ofRoutine, FiniteRoutine.Runs, List.reverse_cons,
      List.append_assoc, List.singleton_append, List.length_cons] using hh

/-- Consume a unary record offset, preserve its source block, and prepend the selected
record to the destination. All temporary stacks are cleared on return. -/
def fetch : FiniteRoutine Port :=
  ((skip.followedBy select).followedBy emitRecord).followedBy rewindPrefix

/-- Tick allowance to skip i five-word records, fetch the next one and restore both it and the
skipped prefix to the block. -/
def cost (i w : ℕ) := i*(40*w+12)+45*w+14

theorem fetch_runs (w i : ℕ) (s : Stacks Port) (pre data tail : List Bool)
    (hp : pre.length = i*(5*w)) (hd : data.length = 5*w)
    (hb : s .block = pre ++ data ++ tail) (hi : s .offset = List.replicate i true)
    (hw : s .width = List.replicate w true) (ht : s .widthBack = [])
    (hs : s .saved = []) (hr : s .recordBack = []) :
    fetch.Runs (cost i w) s
      (Function.update (Function.update s .offset []) .output (data ++ s .output)) := by
  have h₁ := skip_runs w i pre (data++tail) [] [] (s .output) hp
  have h₂ := select_runs w 0 data tail pre.reverse [] (s .output) hd
  have h₃ := emitRecord_runs w 0 tail pre.reverse data.reverse (s .output)
  have h₄ := rewindPrefix_runs w 0 (data++tail) pre.reverse [] (data++s .output)
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h₁ h₂ h₃ h₄
  have h := ((FiniteRoutine.Runs.followedBy h₁ h₂).followedBy h₃).followedBy h₄
  have hstart : store w i (pre ++ (data ++ tail)) [] [] (s .output) = s := by
    funext k
    cases k <;> simp [store, hb, hi, hw, ht, hs, hr, List.append_assoc]
  have hend : store w 0 (pre ++ (data ++ tail)) [] [] (data++s .output) =
      Function.update (Function.update s .offset []) .output (data++s .output) := by
    funext k
    cases k <;> simp [store, hb, hw, ht, hs, hr, List.append_assoc]
  rw [hstart, hend, hp, hd] at h
  unfold fetch
  convert h using 1
  unfold cost
  ring

open RAMSerialization

/-- In the physical block encoding the fetched bits are exactly the record slice,
including when the supplied bits encode a malformed record. -/
theorem fetch_slice_runs (H w : ℕ) (i : Fin (4*H)) (bits : Fin (RAMLayout.blockBits H w) → Bool)
    (s : Stacks Port) (hb : s .block = List.ofFn bits) (hi : s .offset = List.replicate i.val true)
    (hw : s .width = List.replicate w true) (ht : s .widthBack = [])
    (hs : s .saved = []) (hr : s .recordBack = []) :
    fetch.Runs (cost i.val w) s (Function.update (Function.update s .offset []) .output
      (List.ofFn (recordSlice H w bits i) ++ s .output)) := by
  let off := i.val*(5*w)
  let all := List.ofFn bits
  have hend : off+5*w ≤ all.length := by
    change i.val*(5*w)+5*w ≤ (List.ofFn bits).length
    rw [List.length_ofFn, RAMLayout.blockBits, Nat.mul_assoc, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ i.isLt
  have hpre : (all.take off).length = off := by simp [List.length_take, show off ≤ all.length by omega]
  have hdata : ((all.drop off).take (5*w)).length = 5*w := by
    simp [List.length_take, List.length_drop, show 5*w ≤ all.length-off by omega]
  have heq : (all.drop off).take (5*w) = List.ofFn (recordSlice H w bits i) := by
    apply List.ext_getElem (by simp [hdata])
    intro k hk _
    rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
    unfold recordSlice
    apply congrArg bits
    apply Fin.ext
    simp only [off, Nat.mul_assoc]
  have split : s .block = all.take off ++ (all.drop off).take (5*w) ++ (all.drop off).drop (5*w) := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop, hb]
  have h := fetch_runs w i.val s (all.take off) ((all.drop off).take (5*w))
    ((all.drop off).drop (5*w)) hpre hdata split hi hw ht hs hr
  rwa [heq] at h

end RAMTape.SortGather

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0110x2
section


-- SOURCE OAI.Computability.VPVNP.HardnessWeights
section
/-!
# Generating polynomials of satisfying assignments

Weights may live in any commutative semiring. When each weight is a variable or
a scalar, the literal CNF test realizes this polynomial by a projection of the
universal integer family. Its source index is polynomial when the number of
Boolean variables and the total number of literals are polynomial.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HardnessCNF

open MvPolynomial
open scoped Classical

/-- Sum of assignment weights over the satisfying assignments of a CNF. -/
noncomputable def weightedCNF {R : Type*} [CommSemiring R] {k : ℕ}
    (φ : CNF k) (weight : Fin k → R) : R :=
  ∑ x, if Satisfies φ x then ∏ i, if x i then weight i else 1 else 0

theorem weightedCNF_eq_query {R τ : Type*} [CommRing R] {k : ℕ}
    (φ : CNF k) (weight : Projection R (Fin k) τ) :
    weightedCNF φ (fun i => (weight i).elim X C) =
      weightedPredicate (fun x => (query φ).eval x (literalCount φ) (query φ).start) weight := by
  unfold weightedPredicate weightedCNF
  apply Finset.sum_congr rfl
  intro x _
  simp only [query_eval_iff φ x le_rfl]

theorem weightedCNF_PProjects {F : Type*} [Field F] {τ : ℕ → Type} {k : ℕ → ℕ}
    (φ : ∀ n, CNF (k n)) (weights : ∀ n, Projection F (Fin (k n)) (τ n))
    (hk : PolynomiallyBounded k) (hsize : PolynomiallyBounded fun n => literalCount (φ n)) :
    PProjects (fun n => weightedCNF (φ n) (fun i => (weights n i).elim X C))
      (fun n => MvPolynomial.map (Int.castRingHom F) (P n)) := by
  simp_rw [weightedCNF_eq_query]
  apply weightedQuery_PProjects (hk := hk) (hf := hsize)
  simpa only [card_state] using (PolynomiallyBounded.const 2).add hsize

end HardnessCNF

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ExactOneSize
section
/-!
# Size of the exact-one verifier

A clause with `m` occurrences has `m` selector bits and `m²` filler bits.
The selector clause has `m` literals, and each of its `m²` pair clauses has at
most three literals. Summing over the original clauses gives quadratic bounds
in the total number of literal occurrences, even in the presence of empty clauses.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF

variable {k : ℕ}

/-- Sum of the clause lengths in their indexed presentation. -/
theorem sum_lengths (φ : CNF k) : (∑ c : Fin φ.length, φ[c].length) = literalCount φ := by
  rw [← Fin.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map φ List.length)

private theorem sum_squares_le (φ : CNF k) :
    (∑ c : Fin φ.length, φ[c].length ^ 2) ≤ literalCount φ ^ 2 := by
  calc
    _ ≤ ∑ c : Fin φ.length, φ[c].length * literalCount φ := by
      apply Finset.sum_le_sum
      intro c hc
      rw [pow_two, ← sum_lengths]
      exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun i _ => Nat.zero_le (φ[i].length)) hc)
    _ = _ := by rw [← Finset.sum_mul, sum_lengths, pow_two]

/-- The selectors and fillers use at most `L + L²` new variables. -/
theorem width_le (φ : CNF k) : width φ ≤ k + literalCount φ + literalCount φ ^ 2 := by
  simp only [width, Slot, Occ, PairOcc, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Fintype.card_prod, ← pow_two, sum_lengths, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left (sum_squares_le φ) _) _

private theorem rows_length (φ : CNF k) (c : Fin φ.length) :
    (rows φ c).length = 1 + φ[c].length ^ 2 := by
  simp [rows, List.length_flatMap, pow_two, Nat.add_comm]

/-- One selector clause is retained per original clause, including empty ones. -/
theorem length_augment_le (φ : CNF k) : (augment φ).length ≤ φ.length + literalCount φ ^ 2 := by
  rw [augment, List.length_flatMap, ← Fin.sum_univ_def]
  simp only [rows_length, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  exact Nat.add_le_add_left (sum_squares_le φ) _

private theorem literalCount_flatMap {A : Type*} (xs : List A) (f : A → CNF k) :
    literalCount (xs.flatMap f) = (xs.map fun a => literalCount (f a)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [literalCount] using ih

private theorem pairClause_length_le (φ : CNF k) (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    (pairClause φ c i j).length ≤ 3 := by
  by_cases h : j ≤ i <;> simp [pairClause, h]

private theorem literalCount_rows_le (φ : CNF k) (c : Fin φ.length) :
    literalCount (rows φ c) ≤ φ[c].length + 3 * φ[c].length ^ 2 := by
  change (selectorClause φ c).length + literalCount _ ≤ _
  simp only [selectorClause, List.length_map, List.length_finRange, literalCount_flatMap,
    ← Fin.sum_univ_def]
  apply Nat.add_le_add_left
  have h (i : Fin (φ[c].length)) : literalCount ((List.finRange _).map (pairClause φ c i)) ≤
      φ[c].length * 3 := by
    simp only [literalCount, List.map_map, ← Fin.sum_univ_def]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => pairClause_length_le φ c i j)
  simpa [pow_two, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

/-- A bound depending only on literal occurrences, even with arbitrarily many empty clauses. -/
theorem literalCount_augment_le (φ : CNF k) :
    literalCount (augment φ) ≤ literalCount φ + 3 * literalCount φ ^ 2 := by
  rw [augment, literalCount_flatMap, ← Fin.sum_univ_def]
  calc
    _ ≤ ∑ c : Fin φ.length, (φ[c].length + 3 * φ[c].length ^ 2) :=
      Finset.sum_le_sum (fun c _ => literalCount_rows_le φ c)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, sum_lengths, ← Finset.mul_sum]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_squares_le φ)) _

/-- Polynomially bounded families of CNF verifiers retain polynomial width and literal count. -/
theorem polynomial_bounds {k : ℕ → ℕ} (φ : ∀ n, CNF (k n))
    (hk : PolynomiallyBounded k) (hL : PolynomiallyBounded fun n => literalCount (φ n)) :
    PolynomiallyBounded (fun n => width (φ n)) ∧
      PolynomiallyBounded (fun n => literalCount (augment (φ n))) :=
  ⟨((hk.add hL).add (hL.pow 2)).of_le (fun n => width_le (φ n)),
    (hL.add ((PolynomiallyBounded.const 3).mul (hL.pow 2))).of_le
      (fun n => literalCount_augment_le (φ n))⟩

end ExactOne

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ExactOneOccurrences
section
/-!
# Flattening exact-one literal occurrences for the graph reductions

The graph for Hamiltonian cycles and the graph for cycle covers have one indexed
occurrence per literal position. Each occurrence retains its variable, clause,
and polarity. Multiple occurrences of the same literal stay distinct.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF

variable {k : ℕ}

theorem card_occ (φ : CNF k) : Fintype.card (Occ φ) = literalCount φ := by
  simp only [Occ, Fintype.card_sigma, Fintype.card_fin, sum_lengths]

/-- The graph may number occurrences by any bijection. -/
noncomputable def occurrenceIndex (φ : CNF k) : Fin (literalCount φ) ≃ Occ φ :=
  (Fintype.equivFinOfCardEq (card_occ φ)).symm

/-- The variable, clause and satisfying bit of occurrence `j`. -/
noncomputable def occurrences (φ : CNF k) (j : Fin (literalCount φ)) :
    Fin k × Fin φ.length × Bool :=
  let z := occurrenceIndex φ j
  let lit := φ[z.1][z.2]
  (lit.1, z.1, lit.2)

private theorem countP_eq_one_iff_position {A : Type*} (c : List A) (f : A → Bool) :
    c.countP f = 1 ↔ ∃! j : Fin c.length, f c[j] = true := by
  have hc : (List.finRange c.length).map (fun i : Fin c.length => c[i]) = c := by
    rw [← List.ofFn_eq_map]
    exact List.ofFn_getElem
  have h := countP_finRange_eq_one (fun i : Fin c.length => f c[i])
  have eqCount := congrArg (List.countP f) hc
  rw [List.countP_map] at eqCount
  rw [← eqCount]
  exact h

private theorem existsUnique_occ_iff (φ : CNF k) (x : Fin k → Bool) (a : Fin φ.length) :
    (∃! z : Occ φ, z.1 = a ∧ x (φ[z.1][z.2]).1 = (φ[z.1][z.2]).2) ↔
      ∃! i : Fin φ[a].length, x (φ[a][i]).1 = (φ[a][i]).2 := by
  constructor
  · rintro ⟨⟨c, i⟩, ⟨rfl, hi⟩, hu⟩
    refine ⟨i, hi, fun j hj => ?_⟩
    exact eq_of_heq (Sigma.mk.inj_iff.mp (hu ⟨c, j⟩ ⟨rfl, hj⟩)).2
  · rintro ⟨i, hi, hu⟩
    refine ⟨⟨a, i⟩, ⟨rfl, hi⟩, ?_⟩
    rintro ⟨c, j⟩ ⟨rfl, hj⟩
    exact congrArg (Sigma.mk c) (hu j hj)

/-- Exact-one satisfaction is equivalent to one true numbered occurrence in each clause. -/
theorem holds_iff_unique_occurrence (φ : CNF k) (x : Fin k → Bool) :
    Holds φ x ↔ ∀ a : Fin φ.length, ∃! j : Fin (literalCount φ),
      (occurrences φ j).2.1 = a ∧ x (occurrences φ j).1 = (occurrences φ j).2.2 := by
  simp only [Holds, List.forall_mem_iff_get]
  apply forall_congr'
  intro a
  rw [countP_eq_one_iff_position]
  simp only [beq_iff_eq]
  exact (existsUnique_occ_iff φ x a).symm.trans
    (occurrenceIndex φ).existsUnique_congr_right.symm

/-- Any family member containing an empty clause has zero satisfying assignments. -/
theorem not_holds_of_nil_mem {φ : CNF k} (h : [] ∈ φ) (x : Fin k → Bool) : ¬ Holds φ x := by
  intro hx
  simpa using hx [] h

/-- Without empty clauses the graph's number of clause vertices is at most the literal count. -/
theorem length_le_literalCount_of_nil_notMem {φ : CNF k} (h : [] ∉ φ) :
    φ.length ≤ literalCount φ := by
  rw [← sum_lengths]
  have hpos (c : Fin φ.length) : 1 ≤ φ[c].length := by
    have hc : φ[c] ≠ [] := fun he => h (he ▸ List.getElem_mem _)
    exact List.length_pos_iff.mpr hc
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun c _ => hpos c)

end ExactOne

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentClauseChoices
section
/-!
# Clause choices in the cycle-cover reduction

In an exact-one assignment each clause has a unique chosen occurrence. Conversely,
matching all chosen occurrences against the active arcs of the variable rings forces
that assignment to satisfy the exact-one conditions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open HardnessCNF ExactOne

variable {k m c : ℕ}

/-- Each clause chooses an occurrence which belongs to it. -/
def ownerOK (occ : Fin m → Fin k × Fin c × Bool) (y : Fin c → Fin m) : Prop :=
  ∀ a, (occ (y a)).2.1 = a

/-- The occurrence numbered `j` is the choice of its clause. -/
def selected (occ : Fin m → Fin k × Fin c × Bool) (y : Fin c → Fin m) (j : Fin m) : Prop :=
  y (occ j).2.1 = j

private def compatible (occ : Fin m → Fin k × Fin c × Bool)
    (x : Fin k → Bool) (y : Fin c → Fin m) : Prop :=
  ownerOK occ y ∧ ∀ j, selected occ y j ↔ x (occ j).1 = (occ j).2.2

private theorem unique_in_clause (occ : Fin m → Fin k × Fin c × Bool)
    (x : Fin k → Bool) (y : Fin c → Fin m) (hy : compatible occ x y) (a : Fin c) :
    ∃! j, (occ j).2.1 = a ∧ x (occ j).1 = (occ j).2.2 := by
  refine ⟨y a, ⟨hy.1 a, (hy.2 _).mp ?_⟩, ?_⟩
  · exact congrArg y (hy.1 a)
  · rintro j ⟨hj, h⟩
    have hs := (hy.2 j).mpr h
    simpa [selected, hj] using hs.symm

private theorem unique_selection (occ : Fin m → Fin k × Fin c × Bool)
    (x : Fin k → Bool)
    (h : ∀ a, ∃! j, (occ j).2.1 = a ∧ x (occ j).1 = (occ j).2.2) :
    ∃! y, compatible occ x y := by
  classical
  choose y hy hu using h
  have hcomp : compatible occ x y := by
    refine ⟨fun a => (hy a).1, fun j => ?_⟩
    constructor
    · intro hj
      have ha := (hy (occ j).2.1).2
      rwa [hj] at ha
    · intro hj
      exact (hu (occ j).2.1 j ⟨rfl, hj⟩).symm
  refine ⟨y, hcomp, ?_⟩
  intro z hz
  funext a
  apply hu a (z a)
  exact ⟨hz.1 a, (hz.2 _).mp (congrArg z (hz.1 a))⟩

open scoped Classical in
/-- The clause selector contributes precisely one copy of a compatible weight. -/
theorem sum_clause_choices {R : Type*} [CommSemiring R]
    (φ : CNF k) (x : Fin k → Bool) (weight : R) :
    (∑ y : Fin φ.length → Fin (literalCount φ),
      if (∀ a, (occurrences φ (y a)).2.1 = a) ∧
          (∀ j, y (occurrences φ j).2.1 = j ↔ x (occurrences φ j).1 = (occurrences φ j).2.2)
      then weight else 0) = if Holds φ x then weight else 0 := by
  classical
  trans (∑ y, if compatible (occurrences φ) x y then weight else 0)
  · apply Finset.sum_congr rfl
    intro y _
    by_cases hy : compatible (occurrences φ) x y <;>
      simp only [compatible, ownerOK, selected] at hy ⊢ <;> simp [hy]
  by_cases h : Holds φ x
  · obtain ⟨y, hy, hu⟩ := unique_selection (occurrences φ) x ((holds_iff_unique_occurrence φ x).mp h)
    have eq_choice (z : Fin φ.length → Fin (literalCount φ)) :
        compatible (occurrences φ) x z ↔ z = y := ⟨hu z, fun hz => hz ▸ hy⟩
    simp [eq_choice, h]
  · have no_choice (y : Fin φ.length → Fin (literalCount φ)) :
        ¬ compatible (occurrences φ) x y := fun hy =>
      h ((holds_iff_unique_occurrence φ x).mpr (unique_in_clause _ _ y hy))
    simp [no_choice, h]

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.CNFNormalization
section
/-!
# Bounding the number of clauses by the number of literals

A single empty clause rejects every assignment. Replacing an inconsistent
formula containing an empty clause by that clause alone controls its clause
count even when the input length bound counts only literal occurrences.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HardnessCNF

variable {k : ℕ}

/-- Keep a single empty clause when the input contains one. -/
def normalizeClauses (φ : CNF k) : CNF k :=
  if [] ∈ φ then [[]] else φ

@[simp] theorem satisfies_normalizeClauses (φ : CNF k) (x : Fin k → Bool) :
    Satisfies (normalizeClauses φ) x ↔ Satisfies φ x := by
  by_cases h : [] ∈ φ
  · have hfalse : ¬ Satisfies φ x := fun hs => by simpa using hs [] h
    rw [iff_false_intro hfalse, normalizeClauses, ite_eq_left h]
    simp [Satisfies]
  · simp [normalizeClauses, h]

@[simp] theorem weightedCNF_normalizeClauses {R : Type*} [CommSemiring R] (φ : CNF k)
    (w : Fin k → R) : weightedCNF (normalizeClauses φ) w = weightedCNF φ w := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : Satisfies φ x
  · rw [ite_eq_left ((satisfies_normalizeClauses φ x).mpr hx), ite_eq_left hx]
  · rw [ite_eq_right (fun h => hx ((satisfies_normalizeClauses φ x).mp h)), ite_eq_right hx]

theorem literalCount_normalizeClauses_le (φ : CNF k) :
    literalCount (normalizeClauses φ) ≤ literalCount φ := by
  by_cases h : [] ∈ φ <;> simp [normalizeClauses, h, literalCount]

theorem length_normalizeClauses_le (φ : CNF k) :
    (normalizeClauses φ).length ≤ literalCount φ + 1 := by
  by_cases h : [] ∈ φ
  · simp [normalizeClauses, h]
  · simpa [normalizeClauses, h] using (ExactOne.length_le_literalCount_of_nil_notMem h).trans (Nat.le_succ _)

/-- For a family bounded in literal occurrences, both normalized size measures
are polynomially bounded. -/
theorem normalizeClauses_polynomial_bounds {k : ℕ → ℕ} (φ : ∀ n, CNF (k n))
    (h : PolynomiallyBounded fun n => literalCount (φ n)) :
    PolynomiallyBounded (fun n => literalCount (normalizeClauses (φ n))) ∧
      PolynomiallyBounded (fun n => (normalizeClauses (φ n)).length) :=
  ⟨h.of_le (fun n => literalCount_normalizeClauses_le (φ n)),
    (h.add (.const 1)).of_le (fun n => length_normalizeClauses_le (φ n))⟩

end HardnessCNF

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentInterior
section
/-!
# The squarefree interior coefficient of a cycle-cover term

Once the directions of the ring rows and the choices of the clause rows
are fixed, each occurrence gadget sees two incoming bits. Its internal
rows cancel unless these bits agree. When they agree, the coefficient
retains the two exit columns precisely for the selected occurrence.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped Classical

variable {k m c : ℕ} {R : Type*} [CommRing R]

theorem rowProduct_eq_expandedSum (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R)
    (b : R) :
    sumAlgEquiv R (Interior m) (Exterior k m c) (rowProduct (graphMatrix occ w b)) =
      ∑ a : RingRow k m → Bool, ∑ y : Fin c → Fin m, expandedTerm occ w b a y := by
  rw [rowProduct_split]
  simp only [Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul, expandedTerm]
  exact Finset.sum_comm

private theorem rearrange {A : Type*} [CommMonoid A] (g s d v z : A) :
    g * (s * (d * v)) * z = (s * d) * (g * v * z) := by ac_rfl

/-- Extracting the interior coefficient enforces both occurrence ownership and
agreement between the two incoming ports. -/
theorem coeff_expandedTerm (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R)
    (b : R) (hb : -2 * b = 1) (a : RingRow k m → Bool) (y : Fin c → Fin m) :
    (expandedTerm occ w b a y).coeff (fullDegree (Interior m)) =
      if ownerOK occ y ∧
        (∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g) then
        C (∏ u, ringWeight w u (a u)) *
          (directProduct occ a * ∏ g, if a (markedPosition occ g) = (occ g).2.2
            then X (ringExit occ g) * X (clauseExit occ g) else 1)
      else 0 := by
  by_cases hy : ownerOK occ y
  · let active (g : Fin m) := decide (a (markedPosition occ g) = (occ g).2.2)
    let picked (g : Fin m) := decide (y (occ g).2.1 = g)
    let scalar : MvPolynomial (Exterior k m c) R := C (∏ u, ringWeight w u (a u)) * directProduct occ a
    have hclause :
        (∏ i, if (occ (y i)).2.1 = i then X (y i, 1) else 0) =
          (∏ g, if picked g then X (g, (1 : Fin 3)) else 1 :
            MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R)) := by
      have own (i : Fin c) := hy i
      simp only [own, ite_true, picked, decide_eq_true_eq]
      exact prod_clause_ports y (fun g => (occ g).2.1) hy
        (fun g => (X (g, 1) : MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R)))
    have hweight :
        (∏ u, C (C (ringWeight w u (a u)))) =
          (C (C (∏ u, ringWeight w u (a u))) :
            MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R)) := by
      simp only [map_prod]
    have he :
        expandedTerm occ w b a y =
          C scalar * ((∏ g, rename (Prod.mk g)
            (equalityRows (C b) (X (ringExit occ g)) (X (clauseExit occ g)))) *
            (∏ g, if active g then X (g, (0 : Fin 3)) else 1) *
            (∏ g, if picked g then X (g, (1 : Fin 3)) else 1)) := by
      rw [expandedTerm, Finset.prod_mul_distrib, hweight, ringEntry_product, hclause]
      simp only [scalar, map_mul, active, decide_eq_true_eq]
      exact rearrange _ _ _ _ _
    have hb' : -2 * (C b : MvPolynomial (Exterior k m c) R) = 1 := by
      simpa [map_ofNat] using congrArg (C (σ := Exterior k m c)) hb
    have hagree : (∀ g, active g = picked g) ↔
        ∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g := by
      simp [active, picked]
    rw [he, coeff_C_mul, coeff_portProduct _ hb']
    simp only [hagree, active, decide_eq_true_eq, hy, true_and, scalar]
    split_ifs <;> simp [mul_assoc]
  · have hbad : ∃ i, (occ (y i)).2.1 ≠ i := not_forall.mp hy
    obtain ⟨i, hi⟩ := hbad
    have hzero :
        (∏ j, if (occ (y j)).2.1 = j then X (y j, (1 : Fin 3)) else 0 :
            MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [expandedTerm, hzero, hy]

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ExactOneSolutions
section
/-!
# The parsimonious conversion from CNF to exact-one constraints

For a satisfying assignment, the selector in each clause marks its first
satisfied literal. This fixes the filler of every implication. Conversely an
assignment meeting the exact-one constraints must use these same selectors
and fillers. Restricting to the input bits therefore gives a bijection.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF

variable {k : ℕ}

def hit (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length) (i : Fin (φ[c].length)) :
    Bool := y (φ[c][i]).1 == (φ[c][i]).2

private theorem satisfies_iff_hits (φ : CNF k) (y : Fin k → Bool) :
    Satisfies φ y ↔ ∀ c : Fin φ.length, ∃ i, hit φ y c i = true := by
  simp only [Satisfies, List.forall_mem_iff_get, List.exists_mem_iff_get, hit, beq_iff_eq]
  rfl

private theorem firstMatch_iff_needed (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length)
    (i : Fin (φ[c].length)) :
    firstMatch (hit φ y c) i = true ↔ ∀ j ≤ i, needed φ y c i j = true := by
  rw [firstMatch_iff]
  constructor
  · rintro ⟨hi, hprefix⟩ j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · simpa [needed, hit] using hi
    · have h := hprefix j hlt
      simpa [needed, hit, hlt.ne] using h
  · intro h
    refine ⟨by simpa [needed, hit] using h i le_rfl, fun j hj => ?_⟩
    simpa [needed, hit, hj.ne] using h j hj.le

/-- The unique extension of a satisfying assignment sets the first-match selectors
and the complementary filler in each active implication. -/
noncomputable def encode (φ : CNF k) (y : Fin k → Bool) : Fin (width φ) → Bool :=
  fun v => ((index φ).symm v).elim y (Sum.elim
    (fun ⟨c, i⟩ => firstMatch (hit φ y c) i)
    (fun ⟨c, i, j⟩ => if j ≤ i then needed φ y c i j && !(firstMatch (hit φ y c) i) else false))

@[simp] private theorem encode_data (φ : CNF k) (y : Fin k → Bool) (v : Fin k) :
    encode φ y (data φ v) = y v := by simp [encode, data]

@[simp] theorem original_encode (φ : CNF k) (y : Fin k → Bool) :
    original φ (encode φ y) = y := by funext i; exact encode_data _ _ i

@[simp] private theorem encode_selector (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length)
    (i : Fin (φ[c].length)) : encode φ y (selector φ c i) = firstMatch (hit φ y c) i := by
  simp [encode, selector]

@[simp] private theorem encode_filler (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length)
    (i j : Fin (φ[c].length)) :
    encode φ y (filler φ c i j) =
      if j ≤ i then needed φ y c i j && !(firstMatch (hit φ y c) i) else false := by
  simp [encode, filler]

theorem holds_encode (φ : CNF k) (y : Fin k → Bool) (hy : Satisfies φ y) :
    Holds (augment φ) (encode φ y) := by
  apply (holds_augment_iff φ _).2
  refine ⟨fun c => ?_, fun c i j => ?_⟩
  · simp only [selectedOnce, encode_selector, countP_finRange_eq_one]
    exact existsUnique_firstMatch _ ((satisfies_iff_hits φ y).1 hy c)
  · simp only [original_encode, encode_selector, encode_filler]
    by_cases hji : j ≤ i
    · simp only [hji, ite_true, and_true]
      exact fun hs => (firstMatch_iff_needed φ y c i).1 hs j hji
    · simp [hji]

private theorem selector_is_first (φ : CNF k) (x : Fin (width φ) → Bool)
    (hx : Holds (augment φ) x) (c : Fin φ.length) (i : Fin (φ[c].length)) :
    x (selector φ c i) = firstMatch (hit φ (original φ x) c) i := by
  obtain ⟨honce, hpairs⟩ := (holds_augment_iff φ x).1 hx
  have hfirst (a : Fin (φ[c].length)) (ha : x (selector φ c a) = true) :
      firstMatch (hit φ (original φ x) c) a = true := by
    apply (firstMatch_iff_needed _ _ _ _).2
    intro j hj
    have hp := hpairs c a j
    simp only [hj, ite_true] at hp
    exact hp.1 ha
  apply Bool.eq_iff_iff.mpr
  refine ⟨hfirst i, fun hi => ?_⟩
  obtain ⟨a, ha, _⟩ := (countP_finRange_eq_one _).1 (honce c)
  exact firstMatch_unique _ (hfirst a ha) hi ▸ ha

theorem satisfies_original (φ : CNF k) (x : Fin (width φ) → Bool)
    (hx : Holds (augment φ) x) : Satisfies φ (original φ x) := by
  apply (satisfies_iff_hits _ _).2
  intro c
  obtain ⟨i, hi, _⟩ :=
    (countP_finRange_eq_one _).1 (((holds_augment_iff φ x).1 hx).1 c)
  rw [selector_is_first _ _ hx] at hi
  exact ⟨i, ((firstMatch_iff _ _).1 hi).1⟩

theorem encode_original (φ : CNF k) (x : Fin (width φ) → Bool)
    (hx : Holds (augment φ) x) : encode φ (original φ x) = x := by
  funext v
  obtain ⟨s, rfl⟩ := (index φ).surjective v
  rcases s with v | ⟨c, i⟩ | ⟨c, i, j⟩
  · exact encode_data φ (original φ x) v
  · exact (encode_selector φ (original φ x) c i).trans (selector_is_first φ x hx c i).symm
  · change encode φ (original φ x) (filler φ c i j) = x (filler φ c i j)
    rw [encode_filler, ← selector_is_first φ x hx]
    have hf := ((holds_augment_iff φ x).1 hx).2 c i j
    by_cases hji : j ≤ i
    · simp only [hji, ite_true] at hf ⊢
      exact hf.2.symm
    · simp only [hji, ite_false] at hf ⊢
      exact hf.symm

/-- Each satisfying input has exactly one extension to the exact-one formula. -/
noncomputable def solutionsEquiv (φ : CNF k) :
    {x : Fin (width φ) → Bool // Holds (augment φ) x} ≃
      {y : Fin k → Bool // Satisfies φ y} where
  toFun x := ⟨original φ x.val, satisfies_original _ _ x.property⟩
  invFun y := ⟨encode φ y.val, holds_encode _ _ y.property⟩
  left_inv x := Subtype.ext (encode_original _ _ x.property)
  right_inv y := Subtype.ext (original_encode φ y.val)

@[simp] theorem solutionsEquiv_apply (φ : CNF k) (x) :
    (solutionsEquiv φ x).val = original φ x.val := rfl

end ExactOne

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ExactOneWeights
section
/-!
# Weighted exact-one reduction

The original variables retain their weights. Every selector and filler has
weight one, so the unique extension of an assignment preserves its contribution
over any commutative semiring.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF MvPolynomial
open scoped Classical

variable {k : ℕ} {R : Type*}

/-- Weighted generating function of assignments meeting each clause exactly once. -/
noncomputable def weightedExactOne [CommSemiring R] (φ : CNF k) (w : Fin k → R) : R :=
  ∑ x, if Holds φ x then ∏ i, if x i then w i else 1 else 0

/-- A selector or filler receives the supplied neutral label. -/
noncomputable def extendLabels {A : Type*} (φ : CNF k) (w : Fin k → A) (neutral : A)
    (i : Fin (width φ)) : A :=
  ((index φ).symm i).elim w (fun _ => neutral)

/-- Extend the weights to all Boolean variables of the exact-one instance. -/
noncomputable def augmentWeight [One R] (φ : CNF k) (w : Fin k → R) : Fin (width φ) → R :=
  extendLabels φ w 1

/-- The extension also preserves variable-or-constant projection labels. -/
noncomputable def augmentProjection {τ : Type*} [One R] (φ : CNF k)
    (w : Projection R (Fin k) τ) : Projection R (Fin (width φ)) τ :=
  extendLabels φ w (.inr 1)

theorem augmentProjection_eval {τ : Type*} [CommSemiring R] (φ : CNF k)
    (w : Projection R (Fin k) τ) (i : Fin (width φ)) :
    (augmentProjection φ w i).elim X C = augmentWeight φ (fun j => (w j).elim X C) i := by
  obtain ⟨s, rfl⟩ := (index φ).surjective i
  cases s <;> simp [augmentProjection, augmentWeight, extendLabels]

private theorem product_augmentWeight [CommSemiring R] (φ : CNF k)
    (w : Fin k → R) (x : Fin (width φ) → Bool) :
    (∏ i, if x i then augmentWeight φ w i else 1) =
      ∏ j, if original φ x j then w j else 1 := by
  rw [← (index φ).prod_comp (fun i => if x i then augmentWeight φ w i else 1),
    Fintype.prod_sum_type]
  simp [augmentWeight, extendLabels, original, data]
  rfl

theorem weightedExactOne_eq_sum [CommSemiring R] (φ : CNF k) (w : Fin k → R) :
    weightedExactOne φ w =
      ∑ x : {x : Fin k → Bool // Holds φ x}, ∏ i, if x.val i then w i else 1 := by
  rw [weightedExactOne, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

/-- The exact-one reduction preserves the entire generating polynomial. -/
theorem weightedExactOne_augment [CommSemiring R] (φ : CNF k) (w : Fin k → R) :
    weightedExactOne (augment φ) (augmentWeight φ w) = weightedCNF φ w := by
  have hcnf : weightedCNF φ w =
      ∑ y : {y : Fin k → Bool // Satisfies φ y}, ∏ j, if y.val j then w j else 1 := by
    rw [weightedCNF, ← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  rw [weightedExactOne_eq_sum, hcnf]
  rw [← (solutionsEquiv φ).sum_comp (fun y => ∏ j, if y.val j then w j else 1)]
  exact Finset.sum_congr rfl fun x _ => product_augmentWeight φ w x.val

end ExactOne

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.HCWeighted
section
/-!
# Exact-one generating polynomials as Hamiltonian-cycle projections

Each satisfying assignment yields one allowed spanning cycle. Its entry arcs
record the selected variable weights. Summing the weights of these cycles
therefore gives the weighted exact-one polynomial over any commutative ring.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open MvPolynomial Equiv
open scoped Classical

variable {R τ : Type*} [CommSemiring R] {k h c : ℕ}
variable (occ : Fin h → Fin k × Fin c × Bool)

/-- The entering arc records a true bit by its variable or scalar weight. All
other allowed arcs carry one. -/
def arcWeight (w : Projection R (Fin k) τ) : Vertex k h c → Vertex k h c → τ ⊕ R
  | .sep i, .endpoint _ false => w i
  | _, _ => .inr 1

theorem product_cycleOfAssignment (w : Projection R (Fin k) τ) (x : Fin k → Bool)
    (hx : Exact occ x) :
    (∏ v, (arcWeight w v (cycleOfAssignment occ x hx v)).elim X C) =
      ∏ i, if x i then (w i).elim X C else 1 := by
  classical
  let S : Finset (Vertex k h c) := Finset.univ.image Vertex.sep
  have toS : (∏ v, (arcWeight w v (cycleOfAssignment occ x hx v)).elim X C) =
      ∏ v ∈ S, (arcWeight w v (cycleOfAssignment occ x hx v)).elim X C := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro v _ hv
    cases v with
    | sep i => exact False.elim (hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    | endpoint | buffer | port | clause => simp [arcWeight]
  rw [toS, show S = _ from rfl, Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro i _
    cases hi : x i <;> simp [nextVertex, hi, arcWeight]
  · exact fun _ _ _ _ he => Vertex.sep.inj he

/-- Spanning cycles in the exact-one gadget that follow an allowed directed edge at every
vertex. -/
abbrev Admissible (occ : Fin h → Fin k × Fin c × Bool) :=
  {π : Perm (Vertex k h c) // π.IsCycleOn Set.univ ∧ ∀ v, Allowed occ v (π v)}

/-- Turn an exact satisfying assignment into its directed spanning cycle through the variable
tracks and clause vertices. -/
noncomputable def toCycle (hk : 0 < k) (x : {x : Fin k → Bool // Exact occ x}) : Admissible occ :=
  ⟨cycleOfAssignment occ x x.2, cycleOfAssignment_spanning occ x x.2 hk, nextVertex_allowed occ x x.2⟩

/-- The weight-preserving encoding of exact-one assignments as allowed Hamiltonian tours. -/
noncomputable def assignmentsEquiv (hk : 0 < k) :
    {x : Fin k → Bool // Exact occ x} ≃ Admissible occ :=
  Equiv.ofBijective (toCycle occ hk) ⟨
    fun _ _ e => cycleOfAssignment_injective occ (congrArg Subtype.val e),
    fun π => by
      obtain ⟨x, hx, he⟩ := exists_exact_assignment π.2.1 π.2.2
      exact ⟨⟨x, hx⟩, Subtype.ext he.symm⟩⟩

section

variable {S : Type*} [CommRing S]

theorem weightedProjectionSlots (hk : 0 < k) (w : Projection S (Fin k) τ) :
    ∃ ψ : Projection S (Fin (k * (3 * h + 4) + c) × Fin (k * (3 * h + 4) + c)) τ,
      ψ.hom (hamiltonianCyclePolynomial S (k * (3 * h + 4) + c)) =
        ∑ x : {x : Fin k → Bool // Exact occ x}, ∏ i, if x.val i then (w i).elim X C else 1 := by
  classical
  let e := (Fintype.equivFinOfCardEq (card_vertex k h c)).symm
  have hm : 0 < k * (3 * h + 4) + c := Nat.add_pos_left (Nat.mul_pos hk (by omega)) _
  obtain ⟨ψ, he⟩ := hamiltonian_projection_on_allowed e hm (Allowed occ) (arcWeight w)
  refine ⟨ψ, he.trans ?_⟩
  symm
  let aweight (x : {x : Fin k → Bool // Exact occ x}) :=
    ∏ i, if x.val i then (w i).elim X C else 1
  let cweight (π : Admissible occ) := ∏ v, (arcWeight w v (π.val v)).elim X C
  refine @Fintype.sum_equiv _ _ _ ?_ ?_ _ (assignmentsEquiv occ hk) aweight cweight ?_
  intro x
  exact (product_cycleOfAssignment occ w x.val x.2).symm

/-- Projection from a Hamiltonian polynomial of explicit order for any positive-width
exact-one formula, allowing repeated literals and empty clauses. -/
theorem weighted_projection (φ : HardnessCNF.CNF k) (hk : 0 < k) (w : Projection S (Fin k) τ) :
    ∃ ψ : Projection S (Fin (k * (3 * HardnessCNF.literalCount φ + 4) + φ.length) ×
        Fin (k * (3 * HardnessCNF.literalCount φ + 4) + φ.length)) τ,
      ψ.hom (hamiltonianCyclePolynomial S (k * (3 * HardnessCNF.literalCount φ + 4) + φ.length)) =
        ExactOne.weightedExactOne φ (fun i => (w i).elim X C) := by
  obtain ⟨ψ, he⟩ := weightedProjectionSlots (ExactOne.occurrences φ) hk w
  refine ⟨ψ, he.trans ?_⟩
  rw [ExactOne.weightedExactOne_eq_sum]
  let e : {x : Fin k → Bool // Exact (ExactOne.occurrences φ) x} ≃
      {x : Fin k → Bool // ExactOne.Holds φ x} := Equiv.subtypeEquivRight (fun x => (ExactOne.holds_iff_unique_occurrence φ x).symm)
  let wt (x : Fin k → Bool) : MvPolynomial τ S := ∏ i, if x i then (w i).elim X C else 1
  exact Fintype.sum_equiv e (fun x => wt x.val) (fun x => wt x.val) fun _ => rfl

end

end HCGadget

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentWeighted
section
/-!
# Weighted exact-one assignments as a projection of the permanent

The squarefree interior coefficient enforces the equality gadget for each literal.
The exterior coefficient enforces consistent orientations of the variable rings. Finally,
there is exactly one compatible choice in each clause of a satisfying assignment.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial HardnessCNF ExactOne
open scoped Classical

variable {k m c : ℕ} {R : Type*} [CommRing R]

private def compatibleChoices (occ : Fin m → Fin k × Fin c × Bool) (a : RingRow k m → Bool)
    (y : Fin c → Fin m) : Prop :=
  ownerOK occ y ∧ ∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g

private theorem coeff_both_blocks (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R)
    (b : R) (hb : -2 * b = 1) (a : RingRow k m → Bool) (y : Fin c → Fin m) :
    ((expandedTerm occ w b a y).coeff (fullDegree (Interior m))).coeff
        (fullDegree (Exterior k m c)) =
      if ∀ v j, a (v, j) = a (v, 0) then
        if compatibleChoices occ a y then ∏ u, ringWeight w u (a u) else 0
      else 0 := by
  rw [coeff_expandedTerm occ w b hb]
  split
  next h =>
    rw [coeff_C_mul, coeff_exterior_matched occ a y h.1 h.2]
    have h' : compatibleChoices occ a y := h
    rw [ite_eq_left h']
    split_ifs <;> simp
  next h =>
    have h' : ¬ compatibleChoices occ a y := h
    simp [h']

/-- The weighted graph computes exactly the generating polynomial of exact-one assignments. -/
theorem permanent_graph_eq_weighted (φ : CNF k) (w : Fin k → R) (b : R) (hb : -2 * b = 1) :
    (graphMatrix (occurrences φ) w b).permanent = weightedExactOne φ w := by
  let occ := occurrences φ
  let W (a : RingRow k (literalCount φ) → Bool) := ∑ y : Fin φ.length → Fin (literalCount φ),
    if compatibleChoices occ a y then ∏ u, ringWeight w u (a u) else 0
  rw [← coeff_rowProduct, coeff_fullDegree_sum, rowProduct_eq_expandedSum]
  simp only [coeff_sum, coeff_both_blocks _ w b hb]
  calc
    _ = ∑ a : RingRow k (literalCount φ) → Bool,
        if (∑ u, Finsupp.single (ringTarget u (a u)) 1) = fullDegree (RingRow k (literalCount φ))
        then W a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : ∀ v j, a (v, j) = a (v, 0) <;> simp [ringDegrees_eq_full_iff, h, W, occ]
    _ = ∑ x : Fin k → Bool, W (fun u => x u.1) := sum_ring_choices W
    _ = _ := by
      unfold weightedExactOne
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [W]
      rw [prod_ringWeight w (fun u : RingRow k (literalCount φ) => x u.1) x (fun _ _ => rfl)]
      convert! sum_clause_choices φ x (∏ i, if x i then w i else 1) using 2
      simp only [compatibleChoices, ownerOK, occ, markedPosition, iff_comm]
      split_ifs with h
      · exact ite_eq_left h
      · exact ite_eq_right h

/-- A p-projection with literal variable-or-constant entries, valid whenever the field's
characteristic is different from two. -/
theorem weighted_projection {F σ : Type*} [Field F] (q : ℕ) [CharP F q] (hq : q ≠ 2)
    (φ : CNF k) (w : Projection F (Fin k) σ) :
    let m := literalCount φ
    let n := 3 * m + k * (m + 2) + φ.length
    ∃ ρ : Projection F (Fin n × Fin n) σ, ρ.hom (permanentPolynomial F n) =
      weightedExactOne φ (fun i => (w i).elim X C) := by
  obtain ⟨ρ, hρ⟩ := weightedLabelsProjection (occurrences φ) w (-(2 : F)⁻¹)
  exact ⟨ρ, hρ.trans (permanent_graph_eq_weighted φ _ _ (map_neg_half_normalized q hq C))⟩

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ExactOnePadding
section
/-!
# A dummy variable for exact-one instances

The Hamiltonian graph needs at least one variable track. Adding a final variable
and a singleton negative clause gives each old assignment a unique extension
with the same weight, including when the original instance has no variables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF MvPolynomial
open scoped Classical

variable {k : ℕ} {R τ : Type*}

/-- Embed the old variables as the initial coordinates and force the final one to false. -/
def pad (φ : CNF k) : CNF (k + 1) :=
  [(Fin.last k, false)] :: φ.map (List.map fun l => (l.1.castSucc, l.2))

/-- The forced coordinate carries the unit label. -/
def padProjection [One R] (w : Projection R (Fin k) τ) : Projection R (Fin (k + 1)) τ :=
  Fin.snoc (α := fun _ => τ ⊕ R) w (.inr 1)

@[simp] theorem length_pad (φ : CNF k) : (pad φ).length = φ.length + 1 := by simp [pad]

@[simp] theorem literalCount_pad (φ : CNF k) : literalCount (pad φ) = literalCount φ + 1 := by
  simp [pad, literalCount, List.map_map, Function.comp_def, Nat.add_comm]

/-- The old coordinates retain all the old constraints. -/
theorem holds_pad_iff (φ : CNF k) (x : Fin (k + 1) → Bool) :
    Holds (pad φ) x ↔ x (Fin.last k) = false ∧ Holds φ (fun i => x i.castSucc) := by
  cases hx : x (Fin.last k) <;>
    simp [Holds, pad, List.countP_map, Function.comp_def, hx]

/-- The added variable has weight one in every satisfying product because it is forced false. -/
theorem weightedExactOne_pad [CommSemiring R] (φ : CNF k) (w : Fin (k + 1) → R) :
    weightedExactOne (pad φ) w = weightedExactOne φ (fun i => w i.castSucc) := by
  let e := Fin.snocEquiv (n := k) (fun _ => Bool)
  unfold weightedExactOne
  rw [← e.sum_comp (fun x => if Holds (pad φ) x then ∏ i, if x i then w i else 1 else 0),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [holds_pad_iff, e, Fin.snocEquiv_apply, Fin.snoc_last, Fin.snoc_castSucc,
    Bool.true_eq_false, false_and, ite_false, Finset.sum_const_zero, zero_add, true_and]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : Holds φ x
  · simp [hx, Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc]
  · simp [hx]

/-- Variable-or-constant labels of the original exact-one polynomial lift to the padded graph. -/
theorem weightedExactOne_padProjection [CommSemiring R] (φ : CNF k) (w : Projection R (Fin k) τ) :
    weightedExactOne (pad φ) (fun i => (padProjection w i).elim X C) =
      weightedExactOne φ (fun i => (w i).elim X C) := by
  simp [weightedExactOne_pad, padProjection]

end ExactOne

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.BalancedCircuit
section
/-!
# Balanced rank decompositions of exact circuits

In Theorem 4.2 of *VP and VNP differ over every field*, a monomial selects one variable
at each of the `ℓ` parties. Its circuit may use arbitrary intermediate monomials. Taking
the queried coefficients of a balanced product expansion yields one matrix on each party
cut. The sum of these matrices recovers the coefficient tensor, and the number of graded
circuit states bounds every matrix rank.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial ParseGrammar

variable {I J k : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Field k] {s : ℕ}

/-- An assignment to the selected parties, viewed as an exponent of the whole polynomial. -/
noncomputable def cutExponent (S : Finset I) (a : S → J) : (I × J) →₀ ℕ :=
  ∑ i : S, Finsupp.single (i.val, a i) 1

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem cutExponent_restrict (S : Finset I) (a : I → J) :
    cutExponent S (fun i ↦ a i.val) = partyExponent S a := by
  simpa only [cutExponent, partyExponent, ← Finset.attach_eq_univ] using
    (Finset.sum_attach S fun i ↦ Finsupp.single (i, a i) (1 : ℕ))

/-- Matrix of one cut, including the factorization through a finite state index. -/
structure CutFactors (S : Finset I) (B : Type*) (J k : Type*) where
  /-- Left factor of the cut matrix, with one row per assignment of labels in `J` to the
  parties of `S` and one column per state in `B`. -/
  left : Matrix (S → J) B k
  /-- Right factor of the cut matrix, with one row per state in `B` and one column per
  assignment of labels in `J` to the complementary parties. -/
  right : Matrix B (↥(Sᶜ : Finset I) → J) k

/-- Matrix on assignments to the two sides of the cut, obtained by multiplying the factors and
summing over the shared state index `B`. -/
noncomputable def CutFactors.matrix {S : Finset I} {B : Type*} [Fintype B]
    (F : CutFactors S B J k) : Matrix (S → J) (↥(Sᶜ : Finset I) → J) k :=
  F.left * F.right

theorem CutFactors.rank_le {S : Finset I} {B : Type*} [Fintype B]
    (F : CutFactors S B J k) : F.matrix.rank ≤ Fintype.card B :=
  (Matrix.rank_mul_le_left F.left F.right).trans F.left.rank_le_card_width

/-- The finite index of all balanced states, for a circuit on party-indexed variables. -/
abbrev Circuit.BalancedStates (I J : Type*) [Fintype I] (s : ℕ) :=
  BalancedIndex (Fintype.card I) (Circuit.GrammarSlots (I × J) s) (Fintype.card I)

theorem Circuit.card_balancedStates_le (I J : Type*) [Fintype I] [Fintype J] (s : ℕ) :
    Fintype.card (Circuit.BalancedStates I J s) ≤
      Fintype.card I * (Fintype.card I * Fintype.card J + s + 1) := by
  classical
  simpa only [Fintype.card_prod, Fintype.card_fin, Circuit.card_grammarSlots] using
    (Fintype.card_subtype_le
      (fun u : Fin (Fintype.card I) × Circuit.GrammarSlots (I × J) s ↦
        Fintype.card I ≤ 3 * (u.1.val + 1) ∧ 3 * (u.1.val + 1) ≤ 2 * Fintype.card I))

/-- Every coefficient selecting one variable per party is the sum of factored
cut matrices. An unbalanced cut contributes the zero matrix, and each factorization
uses only the balanced graded states of the given circuit. -/
theorem Circuit.exists_balanced_cutFactors (c : Circuit k (I × J) s)
    (hI : 3 ≤ Fintype.card I) :
    ∃ F : (S : Finset I) → CutFactors S (Circuit.BalancedStates I J s) J k,
      (∀ a : I → J, c.polynomial.coeff (partyExponent Finset.univ a) =
        ∑ S : Finset I, (F S).matrix (fun i ↦ a i.val) (fun i ↦ a i.val)) ∧
      (∀ S, ¬ (Fintype.card I ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * Fintype.card I) →
        (F S).matrix = 0) := by
  classical
  let ℓ := Fintype.card I
  let d : Fin ℓ := ⟨ℓ - 1, by dsimp [ℓ]; omega⟩
  have hd : d.val + 1 = ℓ := by dsimp [d, ℓ]; omega
  obtain ⟨G, hG⟩ := c.exists_parseGrammar ℓ
  obtain ⟨m, hm⟩ := G.exists_balanced_expansion ℓ hI d none (by rw [hd]; omega)
  let g (b : Circuit.BalancedStates I J s) := G.eval b.val.1 b.val.2
  let F (S : Finset I) : CutFactors S (Circuit.BalancedStates I J s) J k :=
    ⟨.of fun x b ↦ (g b).coeff (cutExponent S x),
     .of fun b y ↦ (m b).coeff (cutExponent Sᶜ y)⟩
  refine ⟨F, ?_, ?_⟩
  · intro a
    have hc := hG d
    rw [hd] at hc
    have hcoeff : (homogeneousComponent ℓ c.polynomial).coeff (partyExponent Finset.univ a) =
        c.polynomial.coeff (partyExponent Finset.univ a) := by
      simp only [coeff_homogeneousComponent, degree_partyExponent, Finset.card_univ, ℓ, ite_true]
    rw [← hcoeff, ← hc, hm, coeff_sum]
    simp_rw [mul_comm (m _) (G.eval _ _), coeff_mul_partyExponent]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [F, CutFactors.matrix, Matrix.mul_apply, Matrix.of_apply, cutExponent_restrict, g]
    rfl
  · intro S hS
    ext x y
    change ∑ b, (g b).coeff (cutExponent S x) * (m b).coeff (cutExponent Sᶜ y) = 0
    apply Finset.sum_eq_zero
    intro b _
    have hg := G.eval_isHomogeneous b.val.1 b.val.2
    have hdS : (cutExponent S x).degree = S.card := by
      simp [cutExponent, Finsupp.degree_single]
    have hn : S.card ≠ b.val.1.val + 1 := by
      intro h
      exact hS (h ▸ b.property)
    rw [show (g b).coeff (cutExponent S x) = 0 from
      IsWeightedHomogeneous.coeff_eq_zero hg _ (by
        change Finsupp.weight (fun _ : I × J ↦ (1 : ℕ)) (cutExponent S x) ≠ _
        rwa [← Finsupp.degree_eq_weight_one, hdS]),
      zero_mul]

/-- Grouping by cut gives the balanced flattening-rank estimate of Theorem 4.2. -/
theorem Circuit.exists_balanced_matrices (c : Circuit k (I × J) s) (hI : 3 ≤ Fintype.card I) :
    ∃ M : (S : Finset I) → Matrix (S → J) (↥(Sᶜ : Finset I) → J) k,
      (∀ a : I → J, c.polynomial.coeff (partyExponent Finset.univ a) =
        ∑ S : Finset I, M S (fun i ↦ a i.val) (fun i ↦ a i.val)) ∧
      (∀ S, ¬ (Fintype.card I ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * Fintype.card I) → M S = 0) ∧
      ∀ S, (M S).rank ≤ Fintype.card I * (Fintype.card I * Fintype.card J + s + 1) := by
  classical
  obtain ⟨F, hcoeff, hbal⟩ := c.exists_balanced_cutFactors hI
  exact ⟨fun S ↦ (F S).matrix, hcoeff, hbal,
    fun S ↦ (F S).rank_le.trans (card_balancedStates_le I J s)⟩

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SubpartyNormalization
section
/-!
# Normalizing a spectral point on fewer parties

Lemma 2.3 of *VP and VNP differ over every field* embeds tensors on the used
parties by trivial legs outside them. Raising the old values to the reciprocal
of the embedded diagonal exponent makes their direct sums additive and thus
defines a spectral point on the smaller set.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

open scoped NNReal

namespace WireTensor.SpectralPoint

open RestrictionClass

variable {k : Type u} {I : Type v} {O : Type w} [Field k] [Fintype I] [Nonempty I]
  [Fintype O] (F : SpectralPoint k (I ⊕ O))

/-- The old value on trivial extensions descends to the restriction classes
on the smaller party set. -/
noncomputable def embeddedValue : RestrictionClass k I →*₀ ℝ where
  toFun := Quotient.lift (fun T ↦ (F.value (trivialExtension O T) : ℝ))
    (fun _ _ h ↦ congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) <| F.value_eq_of_mutual
      ⟨trivialExtension_restricts h.1, trivialExtension_restricts h.2⟩)
  map_one' := by
    change (F.value (trivialExtension O unit) : ℝ) = 1
    rw [F.value_eq_of_mutual trivialExtension_unit, F.value_unit, NNReal.coe_one]
  map_zero' := by
    change (F.value (trivialExtension O (diagonal (Fin 0))) : ℝ) = 0
    rw [F.value_zero, NNReal.coe_zero]
    funext c
    simp [trivialExtension, diagonal]
  map_mul' a b := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    change (F.value (trivialExtension O (tensorProduct T U)) : ℝ) =
      (F.value (trivialExtension O T) : ℝ) * (F.value (trivialExtension O U) : ℝ)
    rw [F.value_eq_of_mutual (trivialExtension_product T U), F.value_tensorProduct, NNReal.coe_mul]

@[simp] theorem embeddedValue_ofTensor (T : Tensor.{u, v, 0} k I) :
    F.embeddedValue (ofTensor T) = F.value (trivialExtension O T) := rfl

theorem embeddedValue_nonneg (x : RestrictionClass k I) : 0 ≤ F.embeddedValue x := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  exact (F.value _).coe_nonneg

theorem embeddedValue_summand (x y : RestrictionClass k I) :
    F.embeddedValue x ≤ F.embeddedValue (x + y) := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  exact F.monotone (trivialExtension_restricts (directSum_restricts_left T U))

theorem embeddedValue_add_le (x y : RestrictionClass k I) :
    F.embeddedValue (x + y) ≤ F.embeddedValue x + F.embeddedValue y := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  exact_mod_cast (F.monotone (trivialExtension_directSum T U)).trans_eq (F.value_directSum _ _)

/-- Base-two logarithm of the value of the embedded two-dimensional diagonal. -/
noncomputable def subpartyExponent : ℝ := Real.log (F.embeddedValue 2) / Real.log 2

/-- The power law for local diagonal tensors on the used parties. -/
theorem embeddedValue_natCast {q : ℕ} (hq : 0 < q) :
    F.embeddedValue q = (q : ℝ) ^ F.subpartyExponent := by
  let g := F.embeddedValue.toMonoidHom.comp (Nat.castRingHom (RestrictionClass k I)).toMonoidHom
  have hg : Monotone g := by
    intro a b hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    change F.embeddedValue a ≤ F.embeddedValue (↑(a+c))
    simpa only [Nat.cast_add] using F.embeddedValue_summand a c
  exact monotone_dimension_power_law g hg hq

/-- The smaller-party spectral point, with the local diagonal normalized to
dimension. Its evaluations include every tensor supported on the used parties. -/
noncomputable def subpartyNormalization (hpos : 0 < F.subpartyExponent) : SpectralPoint k I where
  value T := F.value (trivialExtension O T) ^ F.subpartyExponent⁻¹
  monotone h :=
    NNReal.rpow_le_rpow (F.monotone (trivialExtension_restricts h)) (inv_nonneg.mpr hpos.le)
  value_unit := by rw [F.value_eq_of_mutual trivialExtension_unit, F.value_unit, NNReal.one_rpow]
  value_zero T hT := by
    rw [F.value_zero, NNReal.zero_rpow (inv_pos.mpr hpos).ne']
    funext c
    exact congrFun hT _
  value_tensorProduct T U := by
    rw [F.value_eq_of_mutual (trivialExtension_product T U), F.value_tensorProduct, NNReal.mul_rpow]
  value_directSum T U := by
    apply NNReal.eq
    simp only [NNReal.coe_rpow, NNReal.coe_add]
    apply Spectral.normalized_multiplicative_value_add F.embeddedValue F.embeddedValue_nonneg
      F.embeddedValue_summand F.embeddedValue_add_le hpos _ (ofTensor T) (ofTensor U)
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow hpos.ne']
    · exact F.embeddedValue_natCast hn

@[simp] theorem subpartyNormalization_value (hpos : 0 < F.subpartyExponent)
    (T : Tensor.{u, v, 0} k I) :
    (F.subpartyNormalization hpos).value T =
      F.value (trivialExtension O T) ^ F.subpartyExponent⁻¹ := rfl

omit [Nonempty I] in
/-- Keeping an old wire and adding trivial legs agrees with the same wire
between the included endpoints. -/
private theorem trivialExtension_wire (a b : I) (D : Type) [Fintype D] :
    Restricts (trivialExtension O (wire (k := k) a b D)) (wire (.inl a) (.inl b) D) ∧
    Restricts (wire (.inl a) (.inl b) D) (trivialExtension O (wire (k := k) a b D)) := by
  let e (j : I ⊕ O) :
      (wire (k := k) (Sum.inl a) (Sum.inl b) D).Basis j ≃
        (trivialExtension O (wire (k := k) a b D)).Basis j :=
    match j with
    | .inl i =>
      { toFun := fun x ↦ ⟨fun h ↦ x.1 (congrArg Sum.inl h), fun h ↦ x.2 (congrArg Sum.inl h)⟩
        invFun := fun x ↦ ⟨fun h ↦ x.1 (Sum.inl.inj h), fun h ↦ x.2 (Sum.inl.inj h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    | .inr o =>
      { toFun := fun _ ↦ .unit
        invFun := fun _ ↦ ⟨(fun h ↦ nomatch h), (fun h ↦ nomatch h)⟩
        left_inv := fun x ↦ Prod.ext (funext fun h ↦ nomatch h) (funext fun h ↦ nomatch h)
        right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex e
  intro c
  rfl

/-- Each wire on the used parties is a restriction of their local diagonal. -/
theorem wireDistance_le_subpartyExponent (a b : I) :
    F.wireDistance (.inl a) (.inl b) ≤ F.subpartyExponent := by
  have hval : F.wireDimension (.inl a) (.inl b) 2 ≤ F.embeddedValue 2 := by
    change (F.value (wire (.inl a) (.inl b) (Fin 2)) : ℝ) ≤
      F.value (trivialExtension O (diagonal (Fin 2)))
    rw [← F.value_eq_of_mutual (trivialExtension_wire a b (Fin 2))]
    exact F.monotone (trivialExtension_restricts (diagonal_restricts_wire a b (Fin 2)))
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : 1 < (2 : ℝ))).le
  exact Real.log_le_log (zero_lt_one.trans_le (F.one_le_wireDimension _ _ (by decide))) hval

/-- All wire distances are scaled by the same positive reciprocal diagonal
exponent upon passing to the smaller spectrum. -/
theorem subpartyNormalization_wireDistance (hpos : 0 < F.subpartyExponent) (a b : I) :
    (F.subpartyNormalization hpos).wireDistance a b =
      F.wireDistance (.inl a) (.inl b) / F.subpartyExponent := by
  change Real.log ((F.subpartyNormalization hpos).value (wire a b (Fin 2))) / Real.log 2 =
    (Real.log (F.value (wire (.inl a) (.inl b) (Fin 2))) / Real.log 2) / F.subpartyExponent
  rw [subpartyNormalization_value, F.value_eq_of_mutual (trivialExtension_wire a b (Fin 2)),
    NNReal.coe_rpow, Real.log_rpow]
  · ring
  · exact zero_lt_one.trans_le (F.one_le_wireDimension _ _ (by decide : 0 < 2))

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ConfigurationClosure
section
/-! # Closure of finite wire configurations under coordinatewise limits

Any assignment of the finite label set to ambient parties factors through a
surjection onto a numbered set of used parties. Their numbering may vary, but
there are only finitely many possible numbers and maps. Separating the used
parties from their complement allows the spectrum to be normalized on them.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open Filter Set
open scoped Topology

private abbrev PartyPattern (ι : Type*) [Fintype ι] :=
  (n : Fin (Fintype.card ι + 1)) × {f : ι → Fin n.val // Function.Surjective f}

private theorem exists_party_pattern {ι J : Type*} [Fintype ι] (f : ι → J) :
    ∃ p : PartyPattern ι, ∃ e : (Fin p.1.val ⊕ ((Set.range f)ᶜ : Set J)) ≃ J,
      ∀ i, e (.inl (p.2.1 i)) = f i := by
  classical
  let used := Set.range f
  let : Fintype used := Fintype.ofFinite used
  let e := Fintype.equivFin used
  let g := e ∘ Set.rangeFactorization f
  have hg : Function.Surjective g := e.surjective.comp Set.rangeFactorization_surjective
  have hcard : Fintype.card used ≤ Fintype.card ι :=
    Fintype.card_le_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
  refine ⟨⟨⟨Fintype.card used, by omega⟩, g, hg⟩,
    (Equiv.sumCongr e.symm (Equiv.refl _)).trans (Equiv.Set.sumCompl used), ?_⟩
  intro i
  simp [g, used]

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι]

private theorem normalize_realization {d : ι → ι → ℝ} (w : WireRealization k d)
    {a b : ι} (hab : d a b ≠ 0) :
    ∃ p : PartyPattern ι, SpectralPoint.Realizes k p.2.1 (fun i ↦ d i.1 i.2) := by
  classical
  obtain ⟨p, e, he⟩ := exists_party_pattern w.label
  have : Nonempty (Fin p.1.val) := ⟨p.2.1 a⟩
  let : Fintype ((range w.label)ᶜ : Set w.Parties) := Fintype.ofFinite _
  let H := w.spectrum.relabel e
  have hwire (i j : ι) : H.wireDistance (.inl (p.2.1 i)) (.inl (p.2.1 j)) =
      w.spectrum.wireDistance (w.label i) (w.label j) := by
    rw [show H = w.spectrum.relabel e from rfl, w.spectrum.wireDistance_relabel, he, he]
  have hpos : 0 < H.subpartyExponent := by
    have hw : 0 < w.spectrum.wireDistance (w.label a) (w.label b) := by
      refine lt_of_le_of_ne (w.spectrum.wireDistance_nonneg _ _) ?_
      intro hz
      exact hab (by rw [w.distances, ← hz, mul_zero])
    rw [← hwire] at hw
    exact hw.trans_le (H.wireDistance_le_subpartyExponent _ _)
  refine ⟨p, H.subpartyNormalization hpos, w.scale * H.subpartyExponent,
    mul_pos w.scale_pos hpos, ?_⟩
  rintro ⟨i, j⟩
  dsimp only
  rw [H.subpartyNormalization_wireDistance hpos, hwire, w.distances]
  field_simp [hpos.ne']

omit [Fintype ι] in
/-- Lemma 2.3. A coordinatewise limit of realizable wire configurations on a
fixed finite label set is realizable at a common positive scale. -/
theorem RealizableUpToScale.limit [Finite ι] {d : ι → ι → ℝ} (seq : ℕ → ι → ι → ℝ)
    (hseq : ∀ m, RealizableUpToScale k (seq m))
    (hlim : ∀ i j, Tendsto (fun m ↦ seq m i j) atTop (𝓝 (d i j))) : RealizableUpToScale k d := by
  classical
  let := Fintype.ofFinite ι
  by_cases hzero : ∀ i j, d i j = 0
  · obtain ⟨w⟩ := hseq 0
    let center : w.Parties := Classical.ofNonempty
    exact ⟨{
      Parties := w.Parties
      spectrum := w.spectrum
      label := fun _ ↦ center
      scale := 1
      scale_pos := zero_lt_one
      distances := fun i j ↦ by rw [hzero, w.spectrum.wireDistance_self, mul_zero] }⟩
  obtain ⟨a, ha⟩ := not_forall.mp hzero
  obtain ⟨b, hab⟩ := not_forall.mp ha
  have : Nonempty ι := ⟨a⟩
  have hd : (fun i : ι × ι ↦ d i.1 i.2) ≠ 0 := fun h ↦ hab (congrFun h (a, b))
  have hpatterns : ∃ᶠ m in atTop, ∃ p : PartyPattern ι,
      SpectralPoint.Realizes k p.2.1 (fun i ↦ seq m i.1 i.2) := by
    apply ((hlim a b).eventually_ne hab).frequently.mono
    intro m hm
    obtain ⟨w⟩ := hseq m
    exact normalize_realization w hm
  obtain ⟨p, G, t, ht, heq⟩ := SpectralPoint.realizes_limit_of_finite_patterns
    (fun p : PartyPattern ι ↦ Fin p.1.val) (fun p ↦ p.2.1) (fun p ↦ p.2.2)
    hd (fun m i ↦ seq m i.1 i.2) hpatterns (fun i ↦ hlim i.1 i.2)
  have : Nonempty (Fin p.1.val) := ⟨p.2.1 a⟩
  have : Nontrivial (Fin p.1.val) := G.nontrivial_parties
  exact ⟨{
    Parties := Fin p.1.val
    spectrum := G
    label := p.2.1
    scale := t
    scale_pos := ht
    distances := fun i j ↦ (heq (i, j)).symm }⟩

end WireTensor

end VPVNP
end Computability
end OAI
end
end
