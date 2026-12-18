module
-- Split at an original section boundary. See NOTICE and audit/line-limits.md.
public import OAI.Grouped.G008First

@[expose] public section
-- CLEAN MODULE OAI.Compact.P016
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.StackFrameMachine
section


/-!
# Finite-control execution of a binary stack program

The support computed from the syntax contains every reachable continuation,
including those reached by returning to a loop. Restricting labels to this
support preserves each transition and hence the exact execution time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open Turing RationalHitting.StackLanguage RationalHitting.TMTime
open BinPackingGames.Foundations.Complexity.CookLevin
open FiniteAlgebraicEnvelopes.MachineRealization

variable {K : Type} [DecidableEq K] [Fintype K]

/-- Finite binary-stack machine obtained by restricting the control of a program
to its syntactic support. Input and output registers may coincide. -/
abbrev finiteMachine (p : Program K) (ki ko : K) : FinTM2 where
  K := K
  k₀ := ki
  k₁ := ko
  Γ := fun _ => Bool
  Λ := ↥(support p)
  main := ⟨none, (machine_supported p).1⟩
  σ := Option Bool
  initialState := none
  m := FiniteTM2.machine (machine p) (support p) (machine_supported p)

private theorem absorbing_of_exec {A : Type*} (step : A → Option A)
    (n : ℕ) {a b : A} (he : exec step n a = some b) :
    (BoundedExecution.absorbingNext step)^[n] a = b := by
  induction n generalizing a with
  | zero => exact Option.some.inj he
  | succ n ih =>
    cases hs : step a with
    | none => simp [exec, hs] at he
    | some c =>
      rw [Function.iterate_succ_apply, BoundedExecution.absorbingNext_of_some step hs]
      exact ih (by simpa [exec, hs] using he)

private theorem embed_sticky (p : Program K) (ki ko : K) :
    Function.Semiconj (FiniteTM2.embedCfg (support p))
      (BoundedExecution.stickyNext (finiteMachine p ki ko))
      (BoundedExecution.absorbingNext (TM2.step (machine p))) := by
  intro c
  let f := FiniteTM2.embedCfg (Γ := fun _ : K => Bool) (σ := Option Bool) (support p)
  let step := TM2.step (FiniteTM2.machine (machine p) (support p) (machine_supported p))
  have hs : (step c).map f = TM2.step (machine p) (f c) :=
    FiniteTM2.embed_step (machine p) (support p) (machine_supported p) c
  change f ((step c).getD c) = (TM2.step (machine p) (f c)).getD (f c)
  rw [← hs]
  cases step c <;> rfl

/-- After a successful stack evaluation, the finite machine halts with exactly
the prescribed output and stays there at any later clock horizon. There are two
additional steps, for entry and halt. -/
theorem run_of_eval (p : Program K) (ki ko : K) {w y : List Bool} {t T : ℕ}
    (h : Eval p (single ki w) (single ko y) t) (ht : t ≤ T) :
    BoundedExecution.run (finiteMachine p ki ko) w (T+2) = haltList (finiteMachine p ki ko) y := by
  let tm := finiteMachine p ki ko
  let embed := FiniteTM2.embedCfg (Γ := fun _ : K => Bool) (σ := Option Bool) (support p)
  have hi : embed (initList tm w) = ⟨some none, none, single ki w⟩ := by
    apply congrArg (TM2.Cfg.mk _ _)
    funext k
    by_cases hk : k = ki
    · subst k; simp [initList, tm, finiteMachine, single]
    · simp [initList, tm, finiteMachine, single, hk]
  have ho : embed (haltList tm y) = ⟨none, none, single ko y⟩ := by
    apply congrArg (TM2.Cfg.mk _ _)
    funext k
    by_cases hk : k = ko
    · subst k; simp [haltList, tm, finiteMachine, single]
    · simp [haltList, tm, finiteMachine, single, hk]
  apply FiniteTM2.embedCfg_injective (support p)
  let raw := BoundedExecution.absorbingNext (TM2.step (machine p))
  change embed ((BoundedExecution.stickyNext tm)^[T+2] (initList tm w)) = embed (haltList tm y)
  calc
    _ = raw^[T+2] (embed (initList tm w)) :=
      (embed_sticky p ki ko).iterate_right (T+2) (initList tm w)
    _ = raw^[T+2] ⟨some none, none, single ki w⟩ := congrArg raw^[T+2] hi
    _ = ⟨none, none, single ko y⟩ := by
      have hs : raw^[t+2] ⟨some none, none, single ki w⟩ = ⟨none, none, single ko y⟩ :=
        absorbing_of_exec _ _ (complete_run h)
      rw [show T+2 = (T-t)+(t+2) by omega, Function.iterate_add_apply, hs]
      exact Function.iterate_fixed (BoundedExecution.absorbingNext_of_none _ rfl) _
    _ = embed (haltList tm y) := ho.symm

end StackFrame

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CrossingSplitQuery
section


/-!
# Signed universal projections of weighted Boolean query programs

The CNF interpreter leaves the work tape untouched, hence all its accepting
paths have sign plus one. Its literal table fits the shorter signed clock
at every length large enough to hold the prefix and the assignment bits.
Negative path weights can be supplied by projecting a transcript bit to `-1`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP MvPolynomial
open VPVNP.UniversalMachine
open VPVNP.TableCompiler

private theorem quietBranch {Q : Type*} [Fintype Q] (start : Q) (f : Q → Symbol → Step Q)
    (c : Config (Fintype.card Q)) (h : 2 ≤ c.state.val) :
    ∃ a, branches (compile start f) c = .one a ∧ a.secondSymbol = c.secondTape.head ∧
      a.secondMove = 0 := by
  let j := (c.state.val - 2) * 9 + c.firstTape.head.val * 3 + c.secondTape.head.val
  have hj : j < Fintype.card Q * 9 := by
    have := c.state.isLt
    have := c.firstTape.head.isLt
    have := c.secondTape.head.isLt
    dsimp [j]; omega
  have hj3 : j % 3 = c.secondTape.head.val := by
    have := c.secondTape.head.isLt
    dsimp [j]; omega
  unfold branches compile
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hj)]
  simp only [List.getElem_ofFn, Option.getD_some]
  refine ⟨_, rfl, ?_⟩
  generalize f _ _ = action
  cases action <;> exact ⟨Fin.ext hj3, rfl⟩

/-- A read-only compiled query control has the same signed and unsigned path counts
whenever its work head is clear of the negative-output marker. -/
theorem signedPaths_compile {Q : Type*} [Fintype Q] (start : Q) (f : Q → Symbol → Step Q)
    (fuel : ℕ) (c : Config (Fintype.card Q)) (hw : c.secondTape.head ≠ 2) :
    signedPaths (compile start f) fuel c = (paths (compile start f) fuel c : ℤ) := by
  induction fuel generalizing c with
  | zero =>
    by_cases ha : c.state.val = 1 <;> simp [signedPaths, haltOutput, paths, ha, hw]
  | succ fuel ih =>
    by_cases ha : c.state.val = 1
    · simp [signedPaths, paths, ha, haltOutput, hw]
    by_cases hr : c.state.val = 0
    · simp [signedPaths, paths, hr]
    obtain ⟨instr, hrow, hsymbol, hmove⟩ := quietBranch start f c (by omega)
    simp only [signedPaths, paths, ha, hr, ite_false, hrow]
    exact ih (advance c instr) (by simpa [advance, updateTape, hsymbol, hmove] using hw)

private theorem querySteps_le_signedClock {t k ℓ : ℕ} (ht : t + 2 ≤ ℓ) :
    t * (ℓ + k + k + 1) + 1 ≤ (ℓ + k) ^ 100 := by
  let n := ℓ + k
  have h2 : 2 ≤ n := by dsimp [n]; omega
  change t * (n + k + 1) + 1 ≤ n ^ 100
  calc
    _ ≤ (t + 1) * (n + k + 1) := by rw [Nat.succ_mul]; omega
    _ ≤ n * (2 * n) := Nat.mul_le_mul (by dsimp [n]; omega) (by dsimp [n]; omega)
    _ ≤ n * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
    _ = n ^ 3 := by simp [pow_succ, Nat.mul_assoc]
    _ ≤ n ^ 100 := Nat.pow_le_pow_right (by omega) (by decide)

/-- At any length holding the table and its payload, one literal projection from
the signed universal family gives the weighted formal polynomial of a query program. -/
theorem weightedQuery_projection_at_length {R V Q : Type*} [CommRing R] [Fintype Q]
    {k : ℕ} (p : QueryProgram k Q) (t : ℕ) (weight : Projection R (Fin k) V)
    (n : ℕ) (hsize : (programPrefix (QueryMachine.machine p t)).length + k ≤ n) :
    ∃ φ : Projection R (Fin n × Bool) V,
      φ.hom (MvPolynomial.map (Int.castRingHom R) (Pstar n)) =
        weightedPredicate (fun x => p.eval x t p.start) weight := by
  let q := QueryMachine.machine p t
  let pre := programPrefix q
  let padded := pre ++ List.replicate (n - (pre.length + k)) false
  have hn : n = padded.length + k := by
    have hs : pre.length + k ≤ n := hsize
    simp [padded]
    omega
  have hstates : t + 1 ≤ q.extra := by
    have hQ : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨p.start⟩
    change t + 1 ≤ Fintype.card (QueryMachine.Control t k Q)
    simp only [QueryMachine.Control, Fintype.card_prod, Fintype.card_fin, ← Nat.mul_assoc]
    exact (Nat.le_mul_of_pos_right _ hQ).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hpre : t + 2 ≤ padded.length := by
    have h := queryPrefix_lower hstates
    simpa only [padded, List.length_append] using h.trans (Nat.le_add_right _ _)
  have hp : (pinVariables (R := R) padded.get (Equiv.refl (Fin k))).hom
      (MvPolynomial.map (Int.castRingHom R) (Pstar (padded.length+k))) =
      booleanPolynomial fun x => ((p.eval x t p.start).toNat : R) := by
    rw [map_Pstar]
    apply pairedPolynomial_pin
    intro x
    have hd : decode (padded ++ List.ofFn x) = some q := by
      simp [padded, pre, List.append_assoc, decode_programPrefix]
    change (signedCount (Fin.append padded.get x) : R) = _
    simp only [signedCount, List.ofFn_fin_append, List.ofFn_get, hd]
    let ticks := (padded.length + k) ^ 100
    let initialConfig := initial q (padded ++ List.ofFn x)
    have hs : signedPaths q ticks initialConfig = (paths q ticks initialConfig : ℤ) :=
      signedPaths_compile (QueryMachine.start p t) (QueryMachine.command p t) ticks initialConfig
        (by change (0 : Symbol) ≠ 2; decide)
    have hu : paths q ticks initialConfig = (p.eval x t p.start).toNat :=
      QueryMachine.correct p t padded x _ (querySteps_le_signedClock hpre)
    change ((signedPaths q ticks initialConfig : ℤ) : R) = _
    rw [hs, hu]
    simp

  rw [hn]
  refine ⟨weight.comp (pinVariables padded.get (Equiv.refl (Fin k))), ?_⟩
  rw [Projection.hom_comp, RingHom.comp_apply, hp, weightedPredicate_eq_projection]

/-- Specializing the weighted query theorem to the CNF interpreter realizes a weighted
sum over satisfying assignments. The source length is bounded in the literal count and
the number of transcript bits. -/
theorem weightedCNF_projection_at_length {R V : Type*} [CommRing R] {k : ℕ}
    (c : HardnessCNF.CNF k) (weight : Projection R (Fin k) V) (n : ℕ)
    (hn : 1000 * ((HardnessCNF.literalCount c + 1) * (2 + HardnessCNF.literalCount c) *
      (k + 1) + 1) ^ 2 + k ≤ n) :
    ∃ φ : Projection R (Fin n × Bool) V,
      φ.hom (MvPolynomial.map (Int.castRingHom R) (Pstar n)) =
        HardnessCNF.weightedCNF c (fun i => (weight i).elim X C) := by
  rw [HardnessCNF.weightedCNF_eq_query]
  apply weightedQuery_projection_at_length
  refine le_trans (Nat.add_le_add_right (programPrefix_length_le _) k) ?_
  have hstates : HardnessCNF.stateCount c = 2 + HardnessCNF.literalCount c := by
    simpa only [HardnessCNF.State, Fintype.card_fin] using HardnessCNF.card_state c
  simpa only [QueryMachine.machine, TableCompiler.compile, QueryMachine.Control, Fintype.card_prod,
    Fintype.card_fin, hstates, Nat.mul_assoc] using hn

end Crossing

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.UnsignedTranscript
section


/-! # Clause constraints for the signed path transcript

The unsigned tabular verifier reads a proposed transcript. Each gate contributes
at most seven literals. The two constant slots are pinned to their Boolean values
by the caller. Thus the proof applies even when a gate references a constant.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TranscriptCNF

open VPVNP VPVNP.BooleanTranscript VPVNP.HardnessCNF

variable {k g : ℕ} {σ : Type*}

/-- The payload slot supplying a constant, input, or earlier gate. -/
def address (constant : Bool → Fin k) (input : σ → Fin k) (wire : Fin g → Fin k) :
    Ref Bool σ g → Fin k
  | .const b => constant b
  | .var i => input i
  | .gate j => wire j

/-- Reading the slot agrees with reading the reference after the constants have been pinned. -/
theorem address_read (constant : Bool → Fin k) (input : σ → Fin k) (wire : Fin g → Fin k)
    (x : Fin k → Bool) (hc : ∀ b, x (constant b) = b) (r : Ref Bool σ g) :
    x (address constant input wire r) = r.read id (x ∘ input) (x ∘ wire) := by
  cases r with
  | const b => exact hc b
  | var | gate => rfl

noncomputable def gateClauses (a : Ref Bool σ g → Fin k) (o : Fin k) : Gate σ g → CNF k
  | .and u v => matchClauses o (fun b : Bool => if b then a v else a u) (fun _ => true)
  | .not u => matchClauses o (fun _ : Unit => a u) (fun _ => false)

private theorem gateClauses_correct (c : Bool → Fin k) (i : σ → Fin k) (w : Fin g → Fin k)
    (o : Fin k) (h : Gate σ g) (x : Fin k → Bool) (hc : ∀ b, x (c b) = b) :
    Satisfies (gateClauses (address c i w) o h) x ↔ x o = h.eval (x ∘ i) (x ∘ w) := by
  cases h with
  | and a b =>
    rw [gateClauses, satisfies_matchClauses]
    rw [Bool.eq_iff_iff (a := x o) (b := (Gate.and a b).eval (x ∘ i) (x ∘ w))]
    simp [Gate.eval, address_read _ _ _ _ hc]
  | not a =>
    rw [gateClauses, satisfies_matchClauses]
    rw [Bool.eq_iff_iff (a := x o) (b := (Gate.not a).eval (x ∘ i) (x ∘ w))]
    simp [Gate.eval, address_read _ _ _ _ hc]

/-- Clause conjunction has additive literal count. -/
theorem literalCount_append (a b : CNF k) : literalCount (a ++ b) = literalCount a + literalCount b := by
  simp [literalCount]

/-- Conjunction of the gate clauses splits at a list concatenation. -/
theorem satisfies_append (a b : CNF k) (x : Fin k → Bool) :
    Satisfies (a ++ b) x ↔ Satisfies a x ∧ Satisfies b x := by
  exact List.forall_mem_append

/-- The local truth-table clauses of a shared Boolean program. -/
noncomputable def programClauses (constant : Bool → Fin k) (input : σ → Fin k) :
    {g : ℕ} → Program σ g → (Fin g → Fin k) → CNF k
  | _, .nil, _ => []
  | j+1, .snoc p h, w =>
    programClauses constant input p (w ∘ Fin.castSucc) ++
      gateClauses (address constant input (w ∘ Fin.castSucc)) (w (Fin.last j)) h

/-- The only satisfying assignment to the gate slots is the computed transcript. -/
theorem satisfies_programClauses (constant : Bool → Fin k) (input : σ → Fin k)
    (p : Program σ g) (wire : Fin g → Fin k) (x : Fin k → Bool) (hc : ∀ b, x (constant b) = b) :
    Satisfies (programClauses constant input p wire) x ↔ x ∘ wire = p.run (x ∘ input) := by
  induction p with
  | nil => simpa [programClauses, Satisfies] using (Subsingleton.elim (x ∘ wire) (Program.nil.run (x ∘ input)))
  | @snoc j p h ih =>
    rw [programClauses, satisfies_append, ih, gateClauses_correct _ _ _ _ _ _ hc]
    change (Fin.init (x ∘ wire) = p.run (x ∘ input) ∧
      x (wire (Fin.last j)) = h.eval (x ∘ input) (Fin.init (x ∘ wire))) ↔
      x ∘ wire = Fin.snoc (p.run (x ∘ input)) (h.eval (x ∘ input) (p.run (x ∘ input)))
    constructor
    · rintro ⟨hw,hl⟩
      rw [← hw, ← hl]
      exact (Fin.snoc_init_self (x ∘ wire)).symm
    · intro e
      have hw := congrArg Fin.init e
      have hl := congrFun e (Fin.last j)
      simp only [Fin.init_snoc] at hw
      exact ⟨hw, by simpa only [hw, Fin.snoc_last, Function.comp_apply] using hl⟩

/-- The conjunction uses at most seven literal occurrences per gate. -/
theorem literalCount_programClauses_le (constant : Bool → Fin k) (input : σ → Fin k)
    (p : Program σ g) (wire : Fin g → Fin k) :
    literalCount (programClauses constant input p wire) ≤ 7 * g := by
  induction p with
  | nil => simp [programClauses, literalCount]
  | @snoc j p h ih =>
    rw [programClauses, literalCount_append, Nat.mul_succ]
    apply Nat.add_le_add (ih _)
    cases h <;> simp [gateClauses, literalCount_matchClauses]

end TranscriptCNF

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0121
section


-- SOURCE OAI.Computability.BorderVNP.CrossingSignedModes
section
/-!
# Signed witnesses for the fermionic modes

For a fixed derivative order, one witness selects creation or deletion and a mode.
Reading the choices in the order of the normally ordered recursion erases one mode from
the desired output (creation) or from the input (deletion). The integer weight records the
binomial coefficient and the signs of the interchanges. This gives an explicit signed
expansion of the finite operator matrices in Appendix A.

The proofs use the exterior-algebra basis and its creation and contraction operators from
Kirill Khoruzhii's Lemmata entry
[Crossing Decomposition for Subquadratic Noncommutative Circuits](https://github.com/ZIB-IOL/lemmata/blob/a2dd430f283febd755a6ee6932d0b0fdabfb330c/docs/crossing-decomposition/index.md),
licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open scoped BigOperators

/-- Sign for moving the mode `k` past all earlier occupied modes. -/
def insertionSign (k : ℕ) (S : Finset ℕ) : ℤ := (-1) ^ (S.filter (· < k)).card

private theorem sign_sq (k : ℕ) (S : Finset ℕ) :
    insertionSign k S * insertionSign k S = 1 := by
  simp [insertionSign, ← mul_pow]

private theorem basis_insert_min (k : ℕ) (S : Finset ℕ) (h : ∀ j ∈ S, k < j) :
    Fock.basis ℤ (insert k S) = Fock.create ℤ k (Fock.basis ℤ S) := by
  rw [Fock.basis_eq_sorted_prod, Finset.sort_insert (· ≤ ·) (fun j hj => (h j hj).le)
    (fun hk => (h k hk).false), Fock.basis_eq_sorted_prod]
  rfl

/-- Creation on an unoccupied mode, with the explicit sign in the sorted basis. -/
theorem create_basis {k : ℕ} {S : Finset ℕ} (hk : k ∉ S) :
    Fock.create ℤ k (Fock.basis ℤ S) = insertionSign k S • Fock.basis ℤ (insert k S) := by
  induction S using Finset.induction_on_min with
  | empty => simp [insertionSign]
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => (ha a h).false
    have hkS : k ∉ S := fun h => hk (Finset.mem_insert_of_mem h)
    have hka : k ≠ a := fun h => hk (h ▸ Finset.mem_insert_self a S)
    by_cases h : k < a
    · have hall : ∀ j ∈ insert a S, k < j := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact h
        · exact h.trans (ha j hj)
      have hf : (insert a S).filter (· < k) = ∅ := Finset.filter_eq_empty_iff.mpr
        (fun j hj => (hall j hj).not_gt)
      rw [basis_insert_min k _ hall]
      simp [insertionSign, hf]
    · have hak : a < k := by omega
      have hsmall : ∀ j ∈ insert k S, a < j := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hak
        · exact ha j hj
      rw [basis_insert_min a S ha, eq_neg_of_add_eq_zero_left (Fock.create_anticommute ℤ k a _),
        ih hkS, map_smul, Finset.insert_comm k a, basis_insert_min a _ hsmall]
      simp [insertionSign, Finset.filter_insert, hak, haS, pow_succ, neg_smul]

/-- Deletion on an occupied mode has the same sign as its inverse creation. -/
theorem contract_basis {k : ℕ} {S : Finset ℕ} (hk : k ∈ S) :
    Fock.contract ℤ k (Fock.basis ℤ S) =
      insertionSign k (S.erase k) • Fock.basis ℤ (S.erase k) := by
  have h := create_basis (k := k) (S := S.erase k) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hk] at h
  have hinv : Fock.basis ℤ S =
      insertionSign k (S.erase k) • Fock.create ℤ k (Fock.basis ℤ (S.erase k)) := by
    rw [h, smul_smul, sign_sq, one_smul]
  rw [hinv, map_smul, Fock.contract_create, Fock.contract_basis_of_not_mem ℤ
    (Finset.notMem_erase k S)]
  simp

private theorem repr_create (x : Fock ℤ) (k : ℕ) (I : Finset ℕ) :
    (Fock.basis ℤ).repr (Fock.create ℤ k x) I =
      if k ∈ I then insertionSign k (I.erase k) * (Fock.basis ℤ).repr x (I.erase k) else 0 := by
  let coord (J : Finset ℕ) := (Finsupp.lapply J).comp (Fock.basis ℤ).repr.toLinearMap
  let lhs := (coord I).comp (Fock.create ℤ k)
  let rhs : Fock ℤ →ₗ[ℤ] ℤ :=
    if k ∈ I then insertionSign k (I.erase k) • coord (I.erase k) else 0
  have hr (y : Fock ℤ) : rhs y =
      if k ∈ I then insertionSign k (I.erase k) * (Fock.basis ℤ).repr y (I.erase k) else 0 := by
    by_cases hi : k ∈ I <;> simp [rhs, coord, hi]
  have h : lhs = rhs := by
    apply (Fock.basis ℤ).ext
    intro J
    change (Fock.basis ℤ).repr (Fock.create ℤ k (Fock.basis ℤ J)) I = rhs _
    rw [hr]
    by_cases hk : k ∈ J
    · have hn : J ≠ I.erase k := fun h => Finset.notMem_erase k I (h ▸ hk)
      rw [Fock.create_basis_of_mem ℤ hk, Module.Basis.repr_self_apply]
      simp [hn]
    · by_cases he : insert k J = I
      · subst I
        rw [create_basis hk, map_smul]
        simp [Finset.erase_insert hk]
      · have hn (hI : k ∈ I) : J ≠ I.erase k := fun h => he (h ▸ Finset.insert_erase hI)
        rw [create_basis hk, map_smul]
        by_cases hi : k ∈ I <;>
          simp [he, hi, hn]
  exact (LinearMap.congr_fun h x).trans (hr x)

/-- A word of `n` choices. Each choice takes one mode among `L`, with one bit for deletion. -/
def ModePath (L : ℕ) : ℕ → Type
  | 0 => Unit
  | n + 1 => (Bool × Fin L) × ModePath L n

instance instFintypeModePath (L : ℕ) (n : ℕ) : Fintype (ModePath L n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype ((Bool × Fin L) × ModePath L n))

/-- Integer weight of a particular path through a list of creation/deletion fields. -/
def modeWeight {L : ℕ} : (s : List ((Fin L → ℤ) × (Fin L → ℤ))) →
    ModePath L s.length → Finset ℕ → Finset ℕ → ℤ
  | [], _, I, J => if J = I then 1 else 0
  | a :: s, ((del, k), tail), I, J =>
    if del then
      if (k : ℕ) ∈ J then
        (-1 : ℤ) ^ s.length * a.2 k * insertionSign k (J.erase k) * modeWeight s tail I (J.erase k)
      else 0
    else
      if (k : ℕ) ∈ I then
        a.1 k * insertionSign k (I.erase k) * modeWeight s tail (I.erase k) J
      else 0

/-- The path sum equals the corresponding coefficient of the normally ordered operator. -/
theorem sum_modeWeight {L : ℕ} (s : List ((Fin L → ℤ) × (Fin L → ℤ))) (I J : Finset ℕ) :
    (Fock.basis ℤ).repr (Fock.normalList ℤ (plainList ℤ L s) (Fock.basis ℤ J)) I =
      ∑ p : ModePath L s.length, modeWeight s p I J := by
  induction s generalizing I J with
  | nil =>
    change _ = ∑ _ : Unit, if J = I then (1 : ℤ) else 0
    simp [plainList, Finsupp.single_apply]
  | cons a s ih =>
    change _ = ∑ p : (Bool × Fin L) × ModePath L s.length, _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [plainList, List.map_cons, Fock.normalList_cons, List.length_map, createVector_finiteVector,
      contractVector_finiteVector, map_sum, map_add, map_smul, Finsupp.smul_apply,
      Finsupp.finsetSum_apply, Finsupp.add_apply, smul_eq_mul, repr_create]
    rw [add_comm, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      by_cases h : (k : ℕ) ∈ J
      · simp only [contract_basis h, map_smul, Finsupp.smul_apply, smul_eq_mul, modeWeight, h,
          ite_true, ← Finset.mul_sum, ← ih, plainList]
        ring
      · simp [Fock.contract_basis_of_not_mem ℤ h, modeWeight, h]
    · apply Finset.sum_congr rfl
      intro k _
      by_cases h : (k : ℕ) ∈ I
      · simp only [modeWeight, h, ite_true, Bool.false_eq_true, ite_false, ← Finset.mul_sum,
          ← ih, plainList]
        ring
      · simp [modeWeight, h]

/-- A pure derivative state gives the signed mode-path expansion of its matrix entry. -/
theorem matrix_single_paths {L : ℕ} (A I J : Index L) (c : ℤ) :
    matrix ℤ L (Pi.single A c) I J =
      c * ∑ p : ModePath L (sourceWord ℤ L A).length, modeWeight (sourceWord ℤ L A) p I.val J.val := by
  rw [matrix_single_eq_normalList, sum_modeWeight]

/-- The finite derivative field word with executable integer coefficient functions. -/
def derivativeWord {L : ℕ} (A : Index L) : List ((Fin L → ℤ) × (Fin L → ℤ)) :=
  A.val.sort.map fun m =>
    ((fun k => positiveCoefficient m k), (fun k => negativeCoefficient m k))

/-- The guessed normal word uses at most one mode choice per available derivative. -/
theorem derivativeWord_length_le {L : ℕ} (A : Index L) : (derivativeWord A).length ≤ L := by
  simpa [derivativeWord] using Finset.card_le_card (Finset.mem_powerset.mp A.property)

/-- The number of possible mode paths, before the integer multiplicity witness. -/
theorem card_modePath (L n : ℕ) : Fintype.card (ModePath L n) = (2 * L) ^ n := by
  induction n with
  | zero => change Fintype.card Unit = _; simp
  | succ n ih =>
    change Fintype.card ((Bool × Fin L) × ModePath L n) = _
    simp [ih, pow_succ, mul_comm]

/-- A bound on each path separately. Every recursive factor is consumed exactly once. -/
theorem modeWeight_bound {L : ℕ} (s : List ((Fin L → ℤ) × (Fin L → ℤ))) (d : ℕ)
    (hs : ∀ a ∈ s, ∀ k : Fin L, (a.1 k).natAbs ≤ 2 ^ d ∧ (a.2 k).natAbs ≤ 2 ^ d)
    (p : ModePath L s.length) (I J : Finset ℕ) :
    (modeWeight s p I J).natAbs ≤ 2 ^ (d * s.length) := by
  induction s generalizing I J with
  | nil => by_cases h : J = I <;> simp [modeWeight, h]
  | cons a s ih =>
    obtain ⟨⟨del, k⟩, tail⟩ := p
    have htail := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)) tail
    have h := hs a List.mem_cons_self k
    cases del <;> simp only [modeWeight, Bool.false_eq_true, ite_false, ite_true]
    · split_ifs with hk
      · simpa [insertionSign, Int.natAbs_mul, Int.natAbs_pow, List.length_cons,
          Nat.mul_succ, pow_add, Nat.mul_comm] using Nat.mul_le_mul h.1 (htail (I.erase k) J)
      · simp
    · split_ifs with hk
      · simpa [insertionSign, Int.natAbs_mul, Int.natAbs_pow, List.length_cons,
          Nat.mul_succ, pow_add, Nat.mul_comm] using Nat.mul_le_mul h.2 (htail I (J.erase k))
      · simp

/-- The integral multiplicity on a pure mode path has at most a quadratic number of bits. -/
theorem derivativeWeight_bound {L : ℕ} (A : Index L) (p : ModePath L (derivativeWord A).length)
    (I J : Finset ℕ) : (modeWeight (derivativeWord A) p I J).natAbs ≤ 2 ^ (2 * L * L) := by
  apply (modeWeight_bound _ (2 * L) ?_ p I J).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (derivativeWord_length_le A)))
  intro a ha k
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
  have hmem : m ∈ A.val := (Finset.mem_sort _).mp hm
  have hmL := Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) hmem)
  have hkL := k.isLt
  simp only [positiveCoefficient, negativeCoefficient, Int.natAbs_natCast,
    Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
  exact ⟨(Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- A single bounded binary guess replaces an integer weight by signs. -/
def signedGuess (z : ℤ) (guess : ℕ) : ℤ := if guess < z.natAbs then z.sign else 0

/-- Summing the accepting signed guesses recovers the exact integer multiplicity. -/
theorem sum_signedGuess {z : ℤ} {b : ℕ} (h : z.natAbs ≤ b) :
    ∑ x ∈ Finset.range b, signedGuess z x = z := by
  rw [← Finset.sum_subset (Finset.range_mono h)]
  · calc
      _ = ∑ _ ∈ Finset.range z.natAbs, z.sign := Finset.sum_congr rfl fun x hx =>
        ite_eq_left (Finset.mem_range.mp hx)
      _ = z := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm, Int.sign_mul_natAbs]
  · intro x _ hx
    simp [signedGuess, Finset.mem_range.mpr.mt hx]

/-- Every individual guess contributes a sign or zero. -/
theorem signedGuess_values (z : ℤ) (x : ℕ) :
    signedGuess z x = -1 ∨ signedGuess z x = 0 ∨ signedGuess z x = 1 := by
  unfold signedGuess
  split_ifs
  · rcases lt_trichotomy z 0 with h | h | h
    · exact Or.inl (Int.sign_eq_neg_one_of_neg h)
    · simp [h]
    · exact Or.inr (Or.inr (Int.sign_eq_one_of_pos h))
  · simp

/-- A signed-count formula with an explicit bit budget for the multiplicity witness. -/
theorem matrix_single_signed {L : ℕ} (A I J : Index L) :
    matrix ℤ L (Pi.single A 1) I J =
      ∑ p : ModePath L (derivativeWord A).length,
        ∑ x ∈ Finset.range (2 ^ (2 * L * L)), signedGuess (modeWeight (derivativeWord A) p I.val J.val) x := by
  rw [matrix_single_paths, one_mul]
  apply Finset.sum_congr rfl
  intro p _
  exact (sum_signedGuess (derivativeWeight_bound A p I.val J.val)).symm

end Crossing.Signed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingDualPaths
section
/-!
# Signed paths for the dual fermion field

Appendix A replaces the factor indexed by `m` with the signed Pascal combination of all
orders at most `m`. This is the exterior action of the Pascal involution defining the
integral dual state. Evaluating its normally ordered creation factors on the vacuum gives
a finite path expansion with at most `L` choices and quadratic bit length per path weight.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open scoped BigOperators

/-- The ordered list of signed Pascal creation factors for the selected state. -/
def dualWord {L : ℕ} (A : Index L) : List ((Fin L → ℤ) × (Fin L → ℤ)) :=
  A.val.sort.map fun m => (fun k => pascalCoefficient m k, fun _ => 0)

private theorem finite_pascal {L m : ℕ} (hm : m < L) :
    finiteVector ℤ L (fun k => pascalCoefficient m k) = Fock.pascal ℤ (Finsupp.single m 1) := by
  ext j
  by_cases hj : j < L
  · exact (finiteVector_apply ℤ L _ ⟨j, hj⟩).trans (Fock.pascal_single_apply ℤ m j).symm
  · rw [Fock.pascal_single_eq_zero_of_lt ℤ (by omega)]
    simp only [finiteVector, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right (show (i : ℕ) ≠ j by have := i.isLt; omega), smul_zero]

private theorem dual_vacuum {L : ℕ} (A : Index L) :
    Fock.pascalExteriorInverse ℤ (Fock.basis ℤ A.val) =
      Fock.normalList ℤ (plainList ℤ L (dualWord A)) (Fock.basis ℤ ∅) := by
  rw [Fock.pascalExteriorInverse_eq, Fock.basis_eq_sorted_prod ℤ A.val, map_list_prod,
    Fock.basis_empty, Fock.normalList_one]
  simp only [dualWord, plainList, List.map_map, Function.comp_def]
  apply congrArg List.prod
  apply List.map_congr_left
  intro m hm
  have hmL := Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) ((Finset.mem_sort _).mp hm))
  rw [finite_pascal hmL]
  exact ExteriorAlgebra.map_apply_ι _ _

/-- The chosen derivative orders, including their exterior permutation signs, compute
exactly the coordinate used by the dual family in the integral crossing. -/
theorem dualState_paths {L : ℕ} (A J : Index L) :
    dualState ℤ L A.val J = ∑ p : ModePath L (dualWord A).length, modeWeight (dualWord A) p J.val ∅ := by
  unfold dualState
  rw [dual_vacuum A, sum_modeWeight]

/-- Each dual path contains at most `L` mode choices. -/
theorem dualWord_length_le {L : ℕ} (A : Index L) : (dualWord A).length ≤ L := by
  simpa [dualWord] using Finset.card_le_card (Finset.mem_powerset.mp A.property)

/-- Each signed multiplicity is representable with `L² + 1` bits. -/
theorem dualWeight_bound {L : ℕ} (A : Index L) (p : ModePath L (dualWord A).length) (J : Index L) :
    (modeWeight (dualWord A) p J.val ∅).natAbs ≤ 2 ^ (L * L) := by
  apply (modeWeight_bound _ L ?_ p J.val ∅).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (dualWord_length_le A)))
  intro a ha k
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
  have hmL := Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) ((Finset.mem_sort _).mp hm))
  simp only [pascalCoefficient, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
    Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast, Int.natAbs_zero, Nat.zero_le, and_true]
  exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hmL.le)

end Crossing.Signed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingPaddedModes
section
/-!
# Fixed-width witnesses for a variable derivative word

The order mask is input to the verifier. One fixed-width packet is reserved for every
possible derivative order. Inactive orders admit just the all-zero packet. This padding
allows a single Boolean circuit to evaluate any word while counting each witness once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.Padded

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open scoped BigOperators

/-- Number of bits reserved for each of the mode and multiplicity guesses. -/
abbrev width (L : ℕ) := 2 * L + 1

/-- One mode guess, deletion bit, and multiplicity guess. -/
abbrev Packet (L : ℕ) := Bool × Fin (2 ^ width L) × Fin (2 ^ width L)

/-- Unique legal padding for an unused derivative order. -/
def padding (L : ℕ) : Packet L := (false, 0, 0)

/-- Select a creation or a deletion coefficient in either the Pascal word or the derivative word. -/
def coefficient (dual del : Bool) (m k : ℕ) : ℤ :=
  if dual then (if del then 0 else pascalCoefficient m k)
  else (if del then negativeCoefficient m k else positiveCoefficient m k)

/-- Each local coefficient fits in the prescribed multiplicity width. -/
theorem coefficient_le {L m k : ℕ} (dual del : Bool) (hm : m < L) (hk : k < L) :
    (coefficient dual del m k).natAbs ≤ 2 ^ width L := by
  have hc (a b : ℕ) (ha : a ≤ width L) : a.choose b ≤ 2 ^ width L :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) ha)
  cases dual <;> cases del <;>
    simp only [coefficient, Bool.false_eq_true, ite_true, ite_false, pascalCoefficient, negativeCoefficient,
      positiveCoefficient, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
      Int.natAbs_natCast, one_pow, one_mul, Int.natAbs_zero, Nat.zero_le]
  all_goals apply hc; unfold width; omega

/-- A packet updates the appropriate endpoint by erasing its mode if the order is active. -/
def next {L : ℕ} (active : Bool) (g : Packet L) (I J : Finset ℕ) : Finset ℕ × Finset ℕ :=
  if active then
    if g.1 then (I, J.erase g.2.1.val) else (I.erase g.2.1.val, J)
  else (I, J)

/-- Local signed acceptance of a packet, including exterior and normal-ordering signs. -/
def localWeight {L : ℕ} (dual active : Bool) (m remaining : ℕ)
    (g : Packet L) (I J : Finset ℕ) : ℤ :=
  if active then
    let k := g.2.1.val
    let S := if g.1 then J else I
    if k < L ∧ k ∈ S then
      (if g.1 then (-1 : ℤ) ^ remaining else 1) * insertionSign k (S.erase k) *
        signedGuess (coefficient dual g.1 m k) g.2.2.val
    else 0
  else if g = padding L then 1 else 0

private theorem truncate {L M : ℕ} (h : L ≤ M) (f : ℕ → ℤ) :
    (∑ k : Fin M, if k.val < L then f k.val else 0) = ∑ k : Fin L, f k.val := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add]
  simp [Fin.natAdd, Fin.castAdd]

private theorem sum_packet {L m : ℕ} (hm : m < L) (dual : Bool) (remaining : ℕ) (I J : Finset ℕ)
    (f : Finset ℕ → Finset ℕ → ℤ) :
    (∑ g : Packet L, localWeight dual true m remaining g I J *
      f (next true g I J).1 (next true g I J).2) =
    ∑ dk : Bool × Fin L,
      if dk.1 then
        (if dk.2.val ∈ J then (-1 : ℤ)^remaining * coefficient dual true m dk.2.val *
          insertionSign dk.2.val (J.erase dk.2.val) * f I (J.erase dk.2.val) else 0)
      else
        (if dk.2.val ∈ I then coefficient dual false m dk.2.val * insertionSign dk.2.val
          (I.erase dk.2.val) * f (I.erase dk.2.val) J else 0) := by
  have hL : L ≤ 2 ^ width L := (Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold width; omega))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro del _
  rw [Fintype.sum_prod_type]
  let S := if del then J else I
  let v (k : ℕ) := (if del then (-1 : ℤ)^remaining else 1) * insertionSign k (S.erase k)
  let cont (k : ℕ) := if del then f I (J.erase k) else f (I.erase k) J
  have single (k : Fin (2 ^ width L)) :
      (∑ u : Fin (2 ^ width L), localWeight dual true m remaining (del,k,u) I J *
        f (next true (del,k,u) I J).1 (next true (del,k,u) I J).2) =
      if k.val < L then (if k.val ∈ S then v k * coefficient dual del m k * cont k else 0) else 0 := by
    by_cases h : k.val < L ∧ k.val ∈ S
    · have hu : (∑ u : Fin (2 ^ width L), signedGuess (coefficient dual del m k) u.val) =
            coefficient dual del m k := by
          rw [Fin.sum_univ_eq_sum_range, sum_signedGuess (coefficient_le dual del hm h.1)]
      cases del <;> simp_all [localWeight, v, cont, S, next, ← Finset.sum_mul, ← Finset.mul_sum]
    · cases del <;> simp_all [localWeight, S]
  simp_rw [single]
  rw [truncate hL (fun k => if k ∈ S then v k * coefficient dual del m k * cont k else 0)]
  apply Finset.sum_congr rfl
  intro k _
  cases del <;> simp only [S, v, cont, Bool.false_eq_true, ite_false, ite_true, one_mul] <;>
    split_ifs <;> ring

/-- List of actual factors in the order mask, omitting all inactive orders. -/
def word {L : ℕ} (dual : Bool) (A : Finset ℕ) (ms : List ℕ) :
    List ((Fin L → ℤ) × (Fin L → ℤ)) :=
  (ms.filter (· ∈ A)).map fun m =>
    (fun k => coefficient dual false m k, fun k => coefficient dual true m k)

/-- A witness with a fixed packet at each candidate order. -/
def value {L : ℕ} (dual : Bool) (A : Finset ℕ) : (ms : List ℕ) →
    (Fin ms.length → Packet L) → Finset ℕ → Finset ℕ → ℤ
  | [], _, I, J => if J = I then 1 else 0
  | m :: ms, gs, I, J =>
    let active := decide (m ∈ A)
    let ij := next active (gs 0) I J
    localWeight dual active m (ms.filter (· ∈ A)).length (gs 0) I J *
      value dual A ms (Fin.tail gs) ij.1 ij.2

/-- Summing fixed-width signed guesses gives the same coefficient as the sparse normally ordered word. -/
theorem value_sum {L : ℕ} (dual : Bool) (A : Finset ℕ) (ms : List ℕ)
    (hms : ∀ m ∈ ms, m < L) (I J : Finset ℕ) :
    (∑ gs : Fin ms.length → Packet L, value dual A ms gs I J) =
      ∑ p : ModePath L (word (L := L) dual A ms).length, modeWeight (word dual A ms) p I J := by
  induction ms generalizing I J with
  | nil =>
    change (∑ _ : Fin 0 → Packet L, if J = I then (1 : ℤ) else 0) =
      ∑ _ : Unit, if J = I then (1 : ℤ) else 0
    simp
  | cons m ms ih =>
    have htail := ih (fun a ha => hms _ (List.mem_cons_of_mem _ ha))
    change (∑ gs : Fin (ms.length + 1) → Packet L, value dual A (m :: ms) gs I J) = _
    rw [← (Fin.consEquiv (fun _ : Fin (ms.length+1) => Packet L)).sum_comp
      (fun gs => value dual A (m::ms) gs I J), Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, value, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum]
    by_cases ha : m ∈ A
    · simp only [ha, decide_true]
      rw [sum_packet (hms m List.mem_cons_self) dual _ I J
        (fun U V => ∑ gs : Fin ms.length → Packet L, value dual A ms gs U V)]
      let a : (Fin L → ℤ) × (Fin L → ℤ) := (fun k => coefficient dual false m k, fun k => coefficient dual true m k)
      have he : word (L := L) dual A (m :: ms) = a :: word dual A ms := by
        simp [word, ha, a]
      have hr := congrArg (fun s : List ((Fin L → ℤ) × (Fin L → ℤ)) =>
        ∑ p : ModePath L s.length, modeWeight s p I J) he
      refine Eq.trans ?_ hr.symm
      change _ = ∑ p : (Bool × Fin L) × ModePath L (word dual A ms).length, _
      conv_rhs => rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      rintro ⟨del,k⟩ _
      cases del <;> simp only [modeWeight, Bool.false_eq_true, ite_true, ite_false]
      all_goals split_ifs <;> simp [← Finset.mul_sum, htail, a, word]
    · have he : word (L := L) dual A (m :: ms) = word dual A ms := by
        simp [word, ha]
      have hr := congrArg (fun s : List ((Fin L → ℤ) × (Fin L → ℤ)) =>
        ∑ p : ModePath L s.length, modeWeight s p I J) he
      rw [← htail I J] at hr
      simpa [ha, localWeight, next] using hr.symm

end Crossing.Signed.Padded

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0274
section


-- SOURCE OAI.Computability.BorderVNP.ParseBatchSortCompare
section
/-!
# Boolean comparators for the batched parse table

A record is compared by reading its bits most significant first. The code of
a tuple of fields is their concatenation in sort-key order. The first unequal
bit decides the order, including the tag and request-number tie breakers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork

/-- Numeric value of a fixed-width binary record with most significant bit first. -/
def value : {w : ℕ} → (Fin w → Bool) → ℕ
  | 0, _ => 0
  | w + 1, x => (x 0).toNat * 2 ^ w + value (fun i => x i.succ)

/-- All fixed-width records fit in the corresponding range of natural numbers. -/
theorem value_lt {w : ℕ} (x : Fin w → Bool) : value x < 2 ^ w := by
  induction w with
  | zero => simp [value]
  | succ w ih =>
    have h := ih (fun i => x i.succ)
    cases hx : x 0 <;> simp only [value, hx, Bool.toNat_false, Bool.toNat_true,
      zero_mul, one_mul, zero_add, pow_succ] <;> omega

/-- Numeric sorting retains all bits, including fields used to break equal-key ties. -/
theorem value_injective (w : ℕ) : Function.Injective (@value w) := by
  induction w with
  | zero => exact fun _ _ _ => Subsingleton.elim ..
  | succ w ih =>
    intro x y h
    have hx := value_lt (fun i : Fin w => x i.succ)
    have hy := value_lt (fun i : Fin w => y i.succ)
    have hheads : x 0 = y 0 := by
      cases h₀ : x 0 <;> cases h₁ : y 0 <;> simp_all [value]
      omega
    have ht : (fun i : Fin w => x i.succ) = (fun i : Fin w => y i.succ) := by
      apply ih
      simpa only [value, hheads, Nat.add_right_inj] using h
    funext i
    exact Fin.cases hheads (fun j => congrFun ht j) i

def sameBit {ι : Type*} (a b : Expr ι) : Expr ι :=
  .or (.and a b) (.and (.not a) (.not b))

/-- Boolean expression comparing the two complete records. The recursive comparison
occurs only once in each bit's expression. -/
def leExpr {ι : Type*} : {w : ℕ} → (Fin w → ι) → (Fin w → ι) → Expr ι
  | 0, _, _ => .const true
  | _ + 1, x, y =>
    let a : Expr ι := .input (x 0)
    let b : Expr ι := .input (y 0)
    .or (.and (.not a) b) (.and (sameBit a b) (leExpr (fun i => x i.succ) (fun i => y i.succ)))

/-- Comparison costs a linear number of AND/OR/NOT expression nodes. -/
theorem leExpr_size {ι : Type*} {w : ℕ} (x y : Fin w → ι) :
    (leExpr x y).size = 15 * w + 1 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [leExpr, sameBit, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.size,
      ih, Nat.mul_succ]
    omega

/-- Evaluating the comparison gives the exact numerical order of the bit records. -/
theorem leExpr_eval {ι : Type*} {w : ℕ} (x y : Fin w → ι) (z : ι → Bool) :
    (leExpr x y).eval z = decide (value (z ∘ x) ≤ value (z ∘ y)) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have hx := value_lt (fun i : Fin w => z (x i.succ))
    have hy := value_lt (fun i : Fin w => z (y i.succ))
    cases ax : z (x 0) <;> cases ay : z (y 0) <;>
      simp [leExpr, sameBit, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
        ax, ay, ih, value, Function.comp_def] <;> omega

/-- Multiplexer over expressions. -/
def mux {ι : Type*} (flag yes no : Expr ι) : Expr ι :=
  .or (.and flag yes) (.and (.not flag) no)

/-- The two alternative fields of a multiplexer are selected by the comparator's decision. -/
theorem mux_eval {ι : Type*} (flag yes no : Expr ι) (x : ι → Bool) :
    (mux flag yes no).eval x = if flag.eval x then yes.eval x else no.eval x := by
  cases h : flag.eval x <;>
    simp [mux, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval, h]

end ParseBatchSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchSort
section
/-!
# Batched Boolean sorting of binary parse records

Each of Batcher's addressed layers emits one comparison per record and then
uses its shared output to multiplex every bit of that record. The resulting
ordered Boolean DAG has linear cost in the total number of bits per layer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP VPVNP.VerifierNetwork VPVNP.RAMSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Live bits in a padded batch of fixed-width records. -/
abbrev Pins (b w : ℕ) := Fin (2 ^ b) × Fin w

variable {σ : Type*} [Fintype σ] {b w : ℕ}

private theorem step_size {τ ρ : Type*} [Fintype τ] [Fintype ρ]
    (f : Frame σ τ) (es : ρ → Expr τ) :
    (f.step es).size = f.size + ∑ j, (es j).size := by
  simp only [Frame.step, Frame.size, CircuitBatch.Frame.step_gate_count_sum,
    StatementCircuit.Expr.size_rename]
  congr 1
  exact (Fintype.equivFin ρ).symm.sum_comp (fun j => (es j).size)

def mate (j : ℕ) (hj : j < b) (i : Fin (2 ^ b)) : Fin (2 ^ b) :=
  ⟨partner j i.val, partner_lt i.isLt hj⟩

def flags (j : ℕ) (hj : j < b) : Pins b w ⊕ Fin (2 ^ b) → Expr (Pins b w)
  | .inl z => .input z
  | .inr i => leExpr (fun k => (i, k)) (fun k => (mate j hj i, k))

def move (j : ℕ) (hj : j < b) (dir : ℕ → Bool) (i : Pins b w) :
    Expr (Pins b w ⊕ Fin (2 ^ b)) :=
  let p := mate j hj i.1
  let first := if i.1.val < p.val then dir i.1.val else !(dir i.1.val)
  let own : Expr (Pins b w ⊕ Fin (2 ^ b)) := .input (.inl i)
  let other : Expr (Pins b w ⊕ Fin (2 ^ b)) := .input (.inl (p, i.2))
  if first then mux (.input (.inr i.1)) own other else mux (.input (.inr i.1)) other own

/-- One addressed comparator layer. The first expression batch computes the
comparison flags. The second reads them by fanout to route each payload bit. -/
noncomputable def layer (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b)
    (dir : ℕ → Bool) : Frame σ (Pins b w) := (f.step (flags j hj)).step (move j hj dir)

private theorem flags_size (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b) :
    (f.step (flags j hj)).size = f.size + 2 ^ b * (16 * w + 1) := by
  rw [step_size, Fintype.sum_sum_type]
  simp only [flags, StatementCircuit.Expr.size, leExpr_size, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

private theorem move_size (j : ℕ) (hj : j < b) (dir : ℕ → Bool) (i : Pins b w) :
    (move j hj dir i).size = 8 := by
  dsimp only [move]
  split <;> split <;> rfl

/-- Exact gate count of a layer in the AND/OR/NOT fragment. -/
theorem layer_size (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b) (dir : ℕ → Bool) :
    (layer f j hj dir).size = f.size + 2 ^ b * (24 * w + 1) := by
  simp only [layer, step_size (f.step (flags j hj)), flags_size, move_size, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

/-- The live bits decode to the indicated integer array on the padded block. -/
def Represents (f : Frame σ (Pins b w)) (x : σ → Bool) (a : ℕ → ℕ) : Prop :=
  ∀ i : Fin (2 ^ b), value (fun k => f.eval x (i, k)) = a i.val

private theorem layer_row (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b)
    (dir : ℕ → Bool) (x : σ → Bool) (i : Fin (2 ^ b)) :
    (fun k => (layer f j hj dir).eval x (i, k)) =
      let p := mate j hj i
      let own := fun k => f.eval x (i, k)
      let other := fun k => f.eval x (p, k)
      let up := if i.val < p.val then dir i.val else !(dir i.val)
      if up then (if value own ≤ value other then own else other)
      else (if value own ≤ value other then other else own) := by
  dsimp only
  funext k
  simp only [layer, Frame.step_eval, move, apply_ite]
  split <;> simp [mux_eval, StatementCircuit.Expr.eval, flags, leExpr_eval, Function.comp_def, ite_apply]

/-- Bitwise routing realizes the integer compare-exchange layer at each occupied
and padding slot. -/
theorem represents_layer {f : Frame σ (Pins b w)} {x : σ → Bool} {a : ℕ → ℕ}
    (h : Represents f x a) (j : ℕ) (hj : j < b) (dir : ℕ → Bool) :
    Represents (layer f j hj dir) x (comparatorLayer j dir a) := by
  intro i
  rw [layer_row]
  dsimp only
  have hi' := h i
  have hp' := h (mate j hj i)
  simp only [hi', hp']
  cases hd : dir i.val <;> by_cases hi : i.val < (mate j hj i).val <;>
    by_cases hl : a i.val ≤ a (mate j hj i).val <;>
    simp only [mate] at hi hl hp' ⊢ <;>
    simp [hi, hl, hd, comparatorLayer, lower, upper, min_def, max_def, hi', hp']
  all_goals omega

/-- Compile the decreasing strides of one Batcher merge phase. -/
noncomputable def strides (dir : ℕ → Bool) : (k : ℕ) → k ≤ b →
    Frame σ (Pins b w) → Frame σ (Pins b w)
  | 0, _, f => f
  | k + 1, hk, f => strides dir k (by omega) (layer f k (by omega) dir)

/-- Compile all phases in increasing order of block size. -/
noncomputable def phases : (k : ℕ) → k ≤ b → Frame σ (Pins b w) → Frame σ (Pins b w)
  | 0, _, f => f
  | k + 1, hk, f => strides (phaseDirection (k + 1)) (k + 1) hk (phases k (by omega) f)

private theorem strides_size (dir : ℕ → Bool) (k : ℕ) (hk : k ≤ b) (f : Frame σ (Pins b w)) :
    (strides dir k hk f).size = f.size + k * (2 ^ b * (24 * w + 1)) := by
  induction k generalizing f with
  | zero => simp [strides]
  | succ k ih => rw [strides, ih, layer_size]; ring

private theorem represents_strides (dir : ℕ → Bool) (k : ℕ) (hk : k ≤ b)
    {f : Frame σ (Pins b w)} {x : σ → Bool} {a : ℕ → ℕ} (h : Represents f x a) :
    Represents (strides dir k hk f) x (runStrides k dir a) := by
  induction k generalizing f a with
  | zero => exact h
  | succ k ih => exact ih _ (represents_layer h k (by omega) dir)

private theorem represents_phases (k : ℕ) (hk : k ≤ b) {f : Frame σ (Pins b w)}
    {x : σ → Bool} {a : ℕ → ℕ} (h : Represents f x a) :
    Represents (phases k hk f) x (runPhases k a) := by
  induction k with
  | zero => exact h
  | succ k ih => exact represents_strides _ _ hk (ih (by omega))

/-- A sort uses at most a quadratic number of addressed layers. -/
theorem phases_size (k : ℕ) (hk : k ≤ b) (f : Frame σ (Pins b w)) :
    (phases k hk f).size ≤ f.size + k ^ 2 * (2 ^ b * (24 * w + 1)) := by
  induction k with
  | zero => simp [phases]
  | succ k ih =>
    rw [phases, strides_size]
    have hh := ih (by omega)
    calc
      _ ≤ (f.size + k ^ 2 * (2 ^ b * (24 * w + 1))) + (k + 1) * (2 ^ b * (24 * w + 1)) :=
        Nat.add_le_add_right hh _
      _ ≤ _ := by rw [Nat.add_assoc, ← Nat.add_mul]; gcongr; nlinarith

/-- The outputs of the Boolean DAG are the records of the ascending Batcher sort.
The earlier gates of an incoming frame remain shared by all outputs. -/
theorem phases_correct (f : Frame σ (Pins b w)) (x : σ → Bool) :
    (fun i : Fin (2 ^ b) => value (fun k => (phases b le_rfl f).eval x (i, k))) =
      sort b true (fun i => value (fun k => f.eval x (i, k))) := by
  let a (j : ℕ) := if h : j < 2 ^ b then value (fun k => f.eval x (⟨j,h⟩, k)) else 0
  have ha : Represents f x a := fun i => by simp [a, i.isLt]
  have he := represents_phases b le_rfl ha
  have hs := block_runPhases b 0 a
  simp only [Nat.zero_mod, decide_true] at hs
  have hab : block b 0 a = fun i => value (fun k => f.eval x (i, k)) := by
    funext i
    simp [block, a, i.isLt]
  rw [hab] at hs
  funext i
  exact (he i).trans (by simpa [block, a, i.isLt] using congrFun hs i)

end ParseBatchSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchWordArithmetic
section
/-! # Binary address arithmetic for parse-table records

Words are most significant bit first. The carry expression for any one position reads
each lower position with constant overhead, even when the Boolean expressions are
compiled as trees. An overflowing sum or difference is computed modulo the word size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {w : ℕ}

/-- Unsigned numerical interpretation of a word of Boolean formulas. -/
def wordValue (z : σ → Bool) (a : Fin w → Expr σ) : ℕ := value (fun i => (a i).eval z)

def xorBit (a b : Expr σ) : Expr σ := .and (.or a b) (.not (.and a b))

def nextCarry (a b c : Expr σ) : Expr σ :=
  .or (.and a b) (.and (.or a b) c)

private theorem bitSum (z : σ → Bool) (a b c : Expr σ) :
    2 * ((nextCarry a b c).eval z).toNat + ((xorBit (xorBit a b) c).eval z).toNat =
      (a.eval z).toNat + (b.eval z).toNat + (c.eval z).toNat := by
  cases ha : a.eval z <;> cases hb : b.eval z <;> cases hc : c.eval z <;>
    simp [nextCarry, xorBit, StatementCircuit.Expr.eval, ha, hb, hc]

/-- Carry out of a pair of words with a specified initial carry. -/
def carryWord (cin : Bool) : {w : ℕ} → (Fin w → Expr σ) → (Fin w → Expr σ) → Expr σ
  | 0, _, _ => .const cin
  | _+1, a, b => nextCarry (a 0) (b 0) (carryWord cin (fun i => a i.succ) (fun i => b i.succ))

/-- The low bits of a sum with a specified carry into the least significant bit. -/
def sumWord (cin : Bool) : {w : ℕ} → (Fin w → Expr σ) → (Fin w → Expr σ) → Fin w → Expr σ
  | 0, _, _ => fun i => i.elim0
  | _+1, a, b =>
    let atail := fun i => a i.succ
    let btail := fun i => b i.succ
    Fin.cons (xorBit (xorBit (a 0) (b 0)) (carryWord cin atail btail))
      (sumWord cin atail btail)

/-- Including the carry bit gives the exact sum of the two input values. -/
theorem sumWord_value_carry (z : σ → Bool) (cin : Bool) (a b : Fin w → Expr σ) :
    ((carryWord cin a b).eval z).toNat * 2^w + wordValue z (sumWord cin a b) =
      wordValue z a + wordValue z b + cin.toNat := by
  induction w with
  | zero => simp [carryWord, wordValue, value, StatementCircuit.Expr.eval]
  | succ w ih =>
    let atail := fun (i : Fin w) => a i.succ
    let btail := fun (i : Fin w) => b i.succ
    let c := carryWord cin atail btail
    have ht := ih atail btail
    change ((nextCarry (a 0) (b 0) c).eval z).toNat * 2^(w+1) +
      (((xorBit (xorBit (a 0) (b 0)) c).eval z).toNat * 2^w +
        wordValue z (sumWord cin atail btail)) =
      ((a 0).eval z).toNat * 2^w + wordValue z atail +
        (((b 0).eval z).toNat * 2^w + wordValue z btail) + cin.toNat
    calc
      _ = (2 * ((nextCarry (a 0) (b 0) c).eval z).toNat +
        ((xorBit (xorBit (a 0) (b 0)) c).eval z).toNat) * 2^w +
          wordValue z (sumWord cin atail btail) := by rw [pow_succ]; ring
      _ = ((a 0).eval z).toNat * 2^w + ((b 0).eval z).toNat * 2^w +
          ((c.eval z).toNat * 2^w + wordValue z (sumWord cin atail btail)) := by
        rw [bitSum]
        ring
      _ = _ := by dsimp only [c]; rw [ht]; ring

/-- Addition of two unsigned binary records. -/
def addWord (a b : Fin w → Expr σ) : Fin w → Expr σ := sumWord false a b

/-- The value of a sum when it fits in the record width. -/
theorem addWord_value (z : σ → Bool) (a b : Fin w → Expr σ)
    (h : wordValue z a + wordValue z b < 2^w) :
    wordValue z (addWord a b) = wordValue z a + wordValue z b := by
  have hsum := sumWord_value_carry z false a b
  cases hc : (carryWord false a b).eval z <;> simp [hc, addWord] at hsum ⊢ <;> omega

/-- Unsigned subtraction in two's complement, including the final carry into the low bit. -/
def subWord (a b : Fin w → Expr σ) : Fin w → Expr σ :=
  sumWord true a (fun i => .not (b i))

private theorem complement_value (z : σ → Bool) (a : Fin w → Expr σ) :
    wordValue z (fun i => StatementCircuit.Expr.not (a i)) + wordValue z a + 1 = 2^w := by
  induction w with
  | zero => simp [wordValue, value]
  | succ w ih =>
    have ht := ih (fun i => a i.succ)
    cases h : (a 0).eval z <;>
      simp only [wordValue, value, StatementCircuit.Expr.eval, h, Bool.not_true, Bool.not_false,
        Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, zero_add, pow_succ] at ht ⊢ <;> omega

/-- Exact value of subtraction for a non-underflowing pair of unsigned operands. -/
theorem subWord_value (z : σ → Bool) (a b : Fin w → Expr σ) (h : wordValue z b ≤ wordValue z a) :
    wordValue z (subWord a b) = wordValue z a - wordValue z b := by
  let neg := fun i => StatementCircuit.Expr.not (b i)
  have hc := complement_value z b
  have hs := sumWord_value_carry z true a neg
  have hl := value_lt (fun i => ((sumWord true a neg) i).eval z)
  change wordValue z (sumWord true a neg) < 2^w at hl
  change wordValue z neg + wordValue z b + 1 = 2^w at hc
  change wordValue z (sumWord true a neg) = _
  cases he : (carryWord true a neg).eval z <;> simp only [he, Bool.toNat_false, Bool.toNat_true,
    zero_mul, one_mul, zero_add] at hs <;> omega

/-- Increment an unsigned record using one carry into an all-zero second operand. -/
def incWord (a : Fin w → Expr σ) : Fin w → Expr σ := sumWord true a (fun _ => .const false)

private theorem zero_value (z : σ → Bool) : wordValue z (fun _ : Fin w => .const false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [wordValue, value, StatementCircuit.Expr.eval] using ih

/-- Increment computes successor whenever the result fits. -/
theorem incWord_value (z : σ → Bool) (a : Fin w → Expr σ) (h : wordValue z a + 1 < 2^w) :
    wordValue z (incWord a) = wordValue z a + 1 := by
  have hs := sumWord_value_carry z true a (fun _ => .const false)
  rw [zero_value] at hs
  cases he : (carryWord true a (fun _ => .const false)).eval z <;>
    simp only [he, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, zero_add, add_zero] at hs
  all_goals dsimp only [incWord]; omega

def firstBit : {w : ℕ} → (Fin w → Expr σ) → Expr σ
  | 0, _ => .const false
  | _+1, a => a 0

/-- Shift left by one. This is just rewiring followed by a zero in the low position. -/
def doubleWord : {w : ℕ} → (Fin w → Expr σ) → Fin w → Expr σ
  | 0, _ => fun i => i.elim0
  | _+1, a =>
    let tail := fun i => a i.succ
    Fin.cons (firstBit tail) (doubleWord tail)

private theorem double_value_carry (z : σ → Bool) (a : Fin w → Expr σ) :
    ((firstBit a).eval z).toNat * 2^w + wordValue z (doubleWord a) = 2 * wordValue z a := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have ht := ih (fun i => a i.succ)
    change ((a 0).eval z).toNat * 2^(w+1) + (((firstBit (fun i => a i.succ)).eval z).toNat * 2^w +
      wordValue z (doubleWord fun i => a i.succ)) =
      2 * (((a 0).eval z).toNat * 2^w + wordValue z (fun i => a i.succ))
    rw [ht, pow_succ]
    ring

/-- Doubling is exact when its high bit stays within the word. -/
theorem doubleWord_value (z : σ → Bool) (a : Fin w → Expr σ) (h : 2 * wordValue z a < 2^w) :
    wordValue z (doubleWord a) = 2 * wordValue z a := by
  have hd := double_value_carry z a
  cases he : (firstBit a).eval z <;> simp [he] at hd <;> omega

/-- The carry grows linearly with the word width when each input bit has bounded cost. -/
theorem carryWord_size_le (cin : Bool) (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) :
    (carryWord cin a b).size ≤ 1 + (4*D+4)*w := by
  induction w with
  | zero => simp [carryWord, StatementCircuit.Expr.size]
  | succ w ih =>
    have ht := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha i.succ) (fun i => hb i.succ)
    have := ha 0
    have := hb 0
    simp only [carryWord, nextCarry, StatementCircuit.Expr.size, Nat.mul_succ]
    omega

/-- Each output bit has linear expression cost in the width. -/
theorem sumWord_size_le (cin : Bool) (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) (i : Fin w) :
    (sumWord cin a b i).size ≤ (8*D+8)*w + 8*D + 14 := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have ht := carryWord_size_le cin (fun i => a i.succ) (fun i => b i.succ) D
        (fun i => ha i.succ) (fun i => hb i.succ)
      have := ha 0
      have := hb 0
      simp only [sumWord, Fin.cons_zero, xorBit, StatementCircuit.Expr.size, Nat.mul_succ]
      nlinarith
    · have ht := ih (fun i => a i.succ) (fun i => b i.succ)
        (fun i => ha i.succ) (fun i => hb i.succ) j
      simp only [sumWord, Fin.cons_succ, Nat.mul_succ]
      omega

/-- Subtraction's complement costs one extra NOT per input-bit occurrence. -/
theorem subWord_size_le (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) (i : Fin w) :
    (subWord a b i).size ≤ (8*(D+1)+8)*w + 8*(D+1) + 14 :=
  sumWord_size_le true a (fun j => .not (b j)) (D+1) (fun j => (ha j).trans (Nat.le_succ _))
    (fun j => Nat.succ_le_succ (hb j)) i

/-- Shifting only selects existing input bits or a single zero constant. -/
theorem doubleWord_size_le (a : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (i : Fin w) : (doubleWord a i).size ≤ max D 1 := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [doubleWord, Fin.cons_zero]
      cases w with
      | zero => exact Nat.le_max_right _ _
      | succ w => exact (ha (Fin.succ 0)).trans (Nat.le_max_left _ _)
    · simpa only [doubleWord, Fin.cons_succ] using ih (fun i => a i.succ) (fun i => ha i.succ) j

end ParseBatchSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierLeavesEncoding
section
/-!
# Padded leaf keys for a preorder query block

A key uses a dummy tag, the selected bit and the binary position. Internal
records and the unused sorting lanes have a single, fixed dummy code.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP BorderVNP.ParseRecords BorderVNP.ParseBatchSort

variable {α : Type*} {m g n rows cap : ℕ}

/-- Fill unused sorting lanes with one fixed value. -/
def pad (rows : Fin rows → α) (dummy : α) (i : Fin cap) : α :=
  if h : i.val < _ then rows ⟨i.val,h⟩ else dummy

private theorem ofFn_pad (a : Fin rows → α) (z : α) (h : rows ≤ cap) :
    List.ofFn (pad (cap := cap) a z) = List.ofFn a ++ List.replicate (cap-rows) z := by
  apply List.ext_getElem
  · simp; omega
  · intro j hj hk
    simp only [List.getElem_ofFn, pad, List.getElem_append, List.length_ofFn]
    split <;> simp_all

/-- The numeric position in a canonical record fits the word width. -/
theorem position_lt (g n : ℕ) (i : Fin m) : i.val < 2 ^ recordWidth m g n :=
  i.isLt.trans_le ((le_max_left ..).trans ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)))

/-- The prefix discriminates dummy keys and the selected bit. The position field
retains the same bit order as the physical record. -/
def keyBits (g n : ℕ) : Option (Fin m × Bool) → Fin (recordWidth m g n + 2) → Bool
  | none => Fin.cons true (fun _ => false)
  | some (i, b) => Fin.cons false (Fin.cons b (RAMSerialization.wordBits _ ⟨i.val, position_lt g n i⟩))

/-- Distinct labels, including the dummy, have distinct binary keys. -/
theorem keyBits_injective (m g n : ℕ) : Function.Injective (@keyBits m g n) := by
  rintro (_ | ⟨i,b⟩) (_ | ⟨j,c⟩) e
  · rfl
  · have h := congrFun e 0; simp [keyBits] at h
  · have h := congrFun e 0; simp [keyBits] at h
  · have h := Fin.cons_inj.mp e
    have ht := Fin.cons_inj.mp h.2
    have hij : i = j := Fin.ext (congrArg (fun z : Fin (2 ^ recordWidth m g n) => z.val) ((RAMSerialization.wordBits _).injective ht.2))
    rw [hij, ht.1]

/-- The two sorting arrays contain the same padded words exactly when the queried
variables have the multiset prescribed by the actual leaf records. -/
theorem padded_keys_iff (d : Fin n) (q : Fin m → Fin m × Bool)
    (records : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hd : rows = 2*d.val+1) (hm : m = d.val+1) (hcap : rows ≤ cap) :
    (List.ofFn fun i : Fin cap => value (keyBits g n (pad (terminal ∘ records) none i))).Perm
      (List.ofFn fun i : Fin cap => value (keyBits g n (pad (some ∘ q) none i))) ↔
        Matches d q (List.ofFn records) := by
  let K := value ∘ (@keyBits m g n)
  have hK : Function.Injective K := (value_injective _).comp (keyBits_injective m g n)
  have hrep : Multiset.replicate (cap - m) (none : Option (Fin m × Bool)) =
      Multiset.replicate d.val none + Multiset.replicate (cap - rows) none := by
    rw [← Multiset.replicate_add]
    congr 1; omega
  change (List.ofFn (K ∘ pad (cap := cap) (terminal ∘ records) none)).Perm
    (List.ofFn (K ∘ pad (cap := cap) (some ∘ q) none)) ↔ _
  rw [← List.map_ofFn, ← List.map_ofFn, ← Multiset.coe_eq_coe]
  change Multiset.map K (List.ofFn (pad (cap := cap) (terminal ∘ records) none)) =
    Multiset.map K (List.ofFn (pad (cap := cap) (some ∘ q) none)) ↔ _
  rw [(Multiset.map_injective hK).eq_iff, ofFn_pad _ _ hcap, ofFn_pad _ _ (by omega : m ≤ cap)]
  simp only [← Multiset.coe_add, Multiset.coe_replicate]
  change _ ↔ (List.map terminal (List.ofFn records) : Multiset (Option (Fin m × Bool))) =
    Multiset.replicate d.val none + Multiset.map some (List.ofFn q)
  rw [hrep, ← add_assoc, add_left_inj]
  simp [List.map_ofFn, Function.comp_def, add_comm]

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchRawWord
section
/-! # Converting raw parse-record fields to arithmetic words

The physical encoding puts the least significant bit first. The comparison and
arithmetic expressions read the most significant bit first, with zero extension
when a larger working width is needed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VerifierNetwork ParseBatchSort

/-- Reading the low `w` bits from most to least significant reconstructs the residue. -/
theorem bigValue_testBit (w a : ℕ) :
    value (fun i : Fin w => a.testBit (w-1-i.val)) = a % 2^w := by
  induction w with
  | zero => simp [value, Nat.mod_one]
  | succ w ih =>
    have ht (i : Fin w) : w-i.succ.val = w-1-i.val := by
      simp only [Fin.val_succ]
      omega
    have hb : (a.testBit w).toNat = a / 2^w % 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases h : a / 2^w % 2 = 1 <;> simp [h]
      omega
    simp only [value, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, ht, ih, hb,
      pow_succ, Nat.mod_mul (a := 2^w) (b := 2)]
    ring

/-- A constant width-`w` word in most-significant-bit-first order. -/
def constWord {ι : Type*} (w a : ℕ) : Fin w → Expr ι :=
  fun i => .const (a.testBit (w-1-i.val))

/-- A constant word has its prescribed value when the width is sufficient. -/
theorem constWord_value {ι : Type*} (z : ι → Bool) (w a : ℕ) (ha : a < 2^w) :
    wordValue z (constWord w a) = a :=
  (bigValue_testBit w a).trans (Nat.mod_eq_of_lt ha)

/-- Each constant output bit uses a single constant formula node. -/
theorem constWord_size {ι : Type*} (w a : ℕ) (i : Fin w) :
    ((constWord w a i : Expr ι)).size = 1 := rfl

/-- Reverse the bit order of one raw word and zero-pad it to the working width. -/
def rawWord {v : ℕ} (w : ℕ) (f : Fin 6) (i : Fin w) : Expr (BitSlot v) :=
  if h : w-1-i.val < v then .input (.inr (f, ⟨w-1-i.val,h⟩)) else .const false

/-- Extending a raw physical word preserves its unsigned value exactly. -/
theorem rawWord_value {v w : ℕ} (hw : v ≤ w) (f : Fin 6) (z : BitSlot v → Bool) :
    wordValue z (rawWord w f) = (fieldsOfBits z).word f := by
  let a := (RAMSerialization.wordBits v).symm (fun j => z (.inr (f,j)))
  have he (i : Fin w) : (rawWord w f i).eval z = a.val.testBit (w-1-i.val) := by
    by_cases hi : w-1-i.val < v
    · simp only [rawWord, hi, dite_eq_left, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
      exact (congrFun ((RAMSerialization.wordBits v).apply_symm_apply (fun j => z (.inr (f,j))))
        ⟨w-1-i.val, hi⟩).symm.trans (LiveHeader.testBit_wordBits a _).symm
    · have hlt := a.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi))
      simp [rawWord, hi, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
        Nat.testBit_eq_false_of_lt hlt]
  simp only [wordValue, he, bigValue_testBit, word_fieldsOfBits]
  exact Nat.mod_eq_of_lt (a.isLt.trans_le (Nat.pow_le_pow_right (by decide) hw))

/-- Every bit of an extended field costs exactly one node. -/
theorem rawWord_size {v w : ℕ} (f : Fin 6) (i : Fin w) :
    ((rawWord w f i : Expr (BitSlot v))).size = 1 := by
  unfold rawWord
  split <;> rfl

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchExprSubstitution
section
/-! # Connecting fixed-width Boolean expressions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

variable {ι κ : Type*} {w : ℕ}

/-- Replace each input pin by a supplied Boolean expression. -/
def plugExpr (f : ι → Expr κ) : Expr ι → Expr κ
  | .input i => f i
  | .const b => .const b
  | .not e => .not (plugExpr f e)
  | .and e g => .and (plugExpr f e) (plugExpr f g)
  | .or e g => .or (plugExpr f e) (plugExpr f g)

/-- The interpreted plugged expression is the original expression on the computed inputs. -/
theorem plugExpr_eval (f : ι → Expr κ) (e : Expr ι) (x : κ → Bool) :
    (plugExpr f e).eval x = e.eval (fun i => (f i).eval x) := by
  induction e <;> simp_all [plugExpr, StatementCircuit.Expr.eval]

/-- Replacing input pins by expressions of size at most `D` multiplies total size by at
most `D`, even if every occurrence is copied. -/
theorem plugExpr_size (f : ι → Expr κ) (e : Expr ι) {D : ℕ} (hd : 1 ≤ D)
    (hf : ∀ i, (f i).size ≤ D) : (plugExpr f e).size ≤ e.size * D := by
  induction e <;> simp_all [plugExpr, StatementCircuit.Expr.size, Nat.add_mul] <;> omega

/-- Compare the values of two computed words. -/
def wordLE (a b : Fin w → Expr ι) : Expr ι :=
  plugExpr (Sum.elim a b) (leExpr (fun k => Sum.inl k) (fun k => Sum.inr k))

/-- Comparison tests the mathematical order on the unsigned values. -/
theorem wordLE_eval (a b : Fin w → Expr ι) (x : ι → Bool) :
    (wordLE a b).eval x = decide (wordValue x a ≤ wordValue x b) := by
  rw [wordLE, plugExpr_eval, leExpr_eval]
  rfl

/-- Explicit cost of comparing two computed words with a common per-bit expression bound. -/
theorem wordLE_size (a b : Fin w → Expr ι) {D : ℕ} (hd : 1 ≤ D)
    (ha : ∀ k, (a k).size ≤ D) (hb : ∀ k, (b k).size ≤ D) :
    (wordLE a b).size ≤ (15*w+1)*D := by
  simpa only [wordLE, leExpr_size] using
    plugExpr_size (Sum.elim a b) (leExpr (fun k => Sum.inl k) (fun k => Sum.inr k)) hd
      (fun i => Sum.recOn i ha hb)

end ParseBatchSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchFormatCircuit
section
/-!
# A fixed-width Boolean expression for the local field checks

The bounds on the variable set, the state set and the number of layers may be supplied
as fixed words shared by all records. The validity expression is linear in the word width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Word operands used by a local field check, including the fixed bounds. -/
inductive FormatWord
  | parent | layer | split | left | right | position | variables | states | layers | zero
  deriving DecidableEq

instance : Fintype FormatWord := Fintype.ofList
  [.parent, .layer, .split, .left, .right, .position, .variables, .states, .layers, .zero]
  (by intro a; cases a <;> simp)

/-- Two single bits (the production tag and terminal bit) and fixed-width word operands. -/
abbrev FormatPin (w : ℕ) := Bool ⊕ (FormatWord × Fin w)

/-- Read one high-bit-first word. -/
def formatWord {w : ℕ} (z : FormatPin w → Bool) (f : FormatWord) : ℕ :=
  value (fun k => z (.inr (f, k)))

/-- Interpret the eight guessed fields of a local record. -/
def fieldsFromPins {w : ℕ} (z : FormatPin w → Bool) : Fields :=
  ⟨z (.inl false), formatWord z .parent, formatWord z .layer, formatWord z .split,
    formatWord z .left, formatWord z .right, formatWord z .position, z (.inl true)⟩

def leWord (w : ℕ) (a b : FormatWord) : Expr (FormatPin w) :=
  leExpr (fun i => .inr (a, i)) (fun i => .inr (b, i))

def ltWord (w : ℕ) (a b : FormatWord) : Expr (FormatPin w) :=
  .not (leWord w b a)

/-- Boolean expression checking precisely the canonical range and unused-field constraints
of `unpack` for a single record. -/
def formatExpr (w : ℕ) : Expr (FormatPin w) :=
  let bin := (ltWord w .layer .layers).and ((ltWord w .split .layer).and
    ((ltWord w .left .states).and ((ltWord w .right .states).and
    ((leWord w .position .zero).and (.not (.input (.inl true)))))))
  let leaf := (ltWord w .position .variables).and ((leWord w .layer .zero).and
    ((leWord w .split .zero).and ((leWord w .left .zero).and (leWord w .right .zero))))
  (ltWord w .parent .states).and (mux (.input (.inl false)) bin leaf)

/-- Exact size of the per-row range and canonical-padding test. -/
theorem formatExpr_size (w : ℕ) : (formatExpr w).size ≤ 165*w + 40 := by
  simp [formatExpr, leWord, ltWord, mux, StatementCircuit.Expr.size, leExpr_size]
  omega

/-- The local bit test accepts precisely when the decoded row is a canonical in-range record. -/
theorem formatExpr_eval {w : ℕ} (z : FormatPin w → Bool) (hzero : formatWord z .zero = 0) :
    (formatExpr w).eval z = true ↔
      ∃ t, unpack (formatWord z .variables) (formatWord z .states) (formatWord z .layers)
        (fieldsFromPins z) = some t := by
  have cmp (a b : FormatWord) : (leWord w a b).eval z = decide (formatWord z a ≤ formatWord z b) :=
    leExpr_eval _ _ _
  rw [← Option.isSome_iff_exists]
  simp only [formatExpr, ltWord, mux_eval, StatementCircuit.Expr.eval, cmp, fieldsFromPins]
  cases z (.inl false) <;> cases z (.inl true) <;>
    simp [hzero, unpack, apply_dite]

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedScan
section
/-! # Boolean circuit for segmented prefix sums of sorted wire records

Each row appends just its new sum bits. The input pins and all old sum pins are
retained by wire selection, so their arithmetic gates are shared by later rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedScan

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {k w : ℕ}

/-- Read one unsigned, most-significant-bit-first field in the raw table. -/
def read {σ : Type*} {w : ℕ} (x : σ → Bool) (pins : ℕ → Fin w → σ) (i : ℕ) : ℕ :=
  value (x ∘ pins i)

def equalKey {ι : Type*} (a b : Fin k → ι) : Expr ι := .and (leExpr a b) (leExpr b a)

private theorem equalKey_eval {ι : Type*} (a b : Fin k → ι) (x : ι → Bool) :
    (equalKey a b).eval x = decide (value (x ∘ a) = value (x ∘ b)) := by
  simp only [equalKey, StatementCircuit.Expr.eval, leExpr_eval]
  by_cases h : value (x ∘ a) = value (x ∘ b)
  · simp [h]
  · simp [h]
    omega

abbrev Previous (σ : Type*) (rows w : ℕ) := σ ⊕ (Fin rows × Fin w)

def rowExpr (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) :
    (t : ℕ) → Fin w → Expr (Previous σ t w)
  | 0, b => .input (.inl (width 0 b))
  | t+1, b =>
    let flag := equalKey (Sum.inl ∘ key (t+1)) (Sum.inl ∘ key t)
    let cur := fun i => StatementCircuit.Expr.input (.inl (width (t+1) i))
    let prev := fun i => StatementCircuit.Expr.input (.inr (Fin.last t, i))
    mux flag (addWord cur prev b) (cur b)

private theorem row_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (t : ℕ) (b : Fin w) :
    (rowExpr key width t b).size ≤ 60*k+16*w+33 := by
  cases t with
  | zero => simp [rowExpr, StatementCircuit.Expr.size]
  | succ t =>
    have h := sumWord_size_le false
      (fun i : Fin w => (StatementCircuit.Expr.input (.inl (width (t+1) i)) : Expr (Previous σ (t+1) w)))
      (fun i : Fin w => StatementCircuit.Expr.input (.inr (Fin.last t,i))) 1
      (fun _ => le_rfl) (fun _ => le_rfl) b
    simp only [rowExpr, mux, equalKey, StatementCircuit.Expr.size, leExpr_size, addWord]
    omega

def retain (t w : ℕ) (row : Fin (t+1) × Fin w) : Previous σ t w ⊕ Fin w :=
  Fin.lastCases (.inr row.2) (fun i => .inl (.inr (i, row.2))) row.1

variable [Fintype σ]

noncomputable def advance (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (t : ℕ) :
    Frame (Previous σ t w) (Fin (t+1) × Fin w) :=
  (((Frame.initial id).step (rowExpr key width t)).withInput).select (retain t w)

/-- Compile all inclusive per-key prefix totals. Each earlier row remains a live block of wires. -/
noncomputable def scan (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) :
    (rows : ℕ) → Frame σ (Fin rows × Fin w)
  | 0 => Frame.initial (fun p => p.1.elim0)
  | t+1 => (advance key width t).subst (scan key width t).withInput

private theorem scan_old (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ)
    (t : ℕ) (x : σ → Bool) (i : Fin t) (b : Fin w) :
    (scan key width (t+1)).eval x (i.castSucc,b) = (scan key width t).eval x (i,b) := by
  simp only [scan, Frame.subst_eval, advance, Frame.select_eval, retain, Fin.lastCases_castSucc,
    Frame.withInput_eval_inl, Frame.withInput_eval_inr]

private theorem scan_new (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ)
    (t : ℕ) (x : σ → Bool) (b : Fin w) :
    (scan key width (t+1)).eval x (Fin.last t,b) =
      (rowExpr key width t b).eval ((scan key width t).withInput.eval x) := by
  simp only [scan, Frame.subst_eval, advance, Frame.select_eval, retain, Fin.lastCases_last,
    Frame.withInput_eval_inr, Frame.step_eval]
  congr 1
  funext p
  exact Frame.initial_eval id _ p

/-- A table of `rows` wire records needs only `rows*w*(60*k+16*w+33)` Boolean gates. -/
theorem scan_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ) :
    (scan key width rows).size ≤ rows * (w*(60*k+16*w+33)) := by
  induction rows with
  | zero => simp [scan]
  | succ t ih =>
    have h := Frame.step_size_le (Frame.initial (id : Previous σ t w → _))
      (rowExpr key width t) _ (row_size key width t)
    simp only [Frame.initial_size, zero_add, Fintype.card_fin] at h
    simpa only [scan, Frame.subst_size, Frame.withInput_size, advance, Frame.select_size,
      Nat.succ_mul] using Nat.add_le_add ih h

/-- When run totals fit in the output word, every row gives its exact inclusive run total.
No assumption on sorting is needed for this contiguous-run version. -/
theorem scan_value (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ)
    (x : σ → Bool) (fits : ∀ j < rows, segmentTotal (read x key) (read x width) j < 2^w)
    (i : Fin rows) : value (fun b => (scan key width rows).eval x (i,b)) =
      segmentTotal (read x key) (read x width) i.val := by
  induction rows with
  | zero => exact i.elim0
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.val_last, scan_new]
      cases t with
      | zero => simp [rowExpr, segmentTotal, StatementCircuit.Expr.eval, read, Function.comp_def]
      | succ t =>
        let f := scan key width (t+1)
        let z := f.withInput.eval x
        let flag : Expr (Previous σ (t+1) w) := equalKey (Sum.inl ∘ key (t+1)) (Sum.inl ∘ key t)
        let cur := fun i : Fin w => (StatementCircuit.Expr.input (.inl (width (t+1) i)) : Expr (Previous σ (t+1) w))
        let prev := fun i : Fin w => (StatementCircuit.Expr.input (.inr (Fin.last t, i)) : Expr (Previous σ (t+1) w))
        have hf : flag.eval z = decide (read x key (t+1) = read x key t) := by
          simp [flag, z, equalKey_eval, read, Function.comp_def]
          rfl
        have hc : wordValue z cur = read x width (t+1) := by
          simp [wordValue, z, cur, StatementCircuit.Expr.eval, read, Function.comp_def]
        have hp : wordValue z prev = segmentTotal (read x key) (read x width) t := by
          simpa [wordValue, z, prev, StatementCircuit.Expr.eval, f] using
            ih (fun j hj => fits j (by omega)) (Fin.last t)
        change value (fun b => (mux flag (addWord cur prev b) (cur b)).eval z) = _
        by_cases he : read x key (t+1) = read x key t
        · simp only [mux_eval, hf, he, decide_true, ite_true, segmentTotal]
          have hfit := fits (t+1) (by omega)
          rw [segmentTotal, ite_eq_left he, ← hc, ← hp] at hfit
          exact (addWord_value z cur prev hfit).trans (congrArg₂ Nat.add hc hp)
        · simp only [mux_eval, hf, he, decide_false, Bool.false_eq_true, ite_false,
            segmentTotal, Nat.add_zero]
          exact hc
    · simpa only [scan_old, Fin.val_castSucc] using ih (fun j hj => fits j (by omega)) j

def offsetBits (width : ℕ → Fin w → σ) (rows : ℕ) (i : Fin rows × Fin w) :
    Expr (Previous σ rows w) :=
  subWord (fun b => .input (.inr (i.1,b))) (fun b => .input (.inl (width i.1 b))) i.2

/-- Compile the first wire offset of each bundle within its key bucket. -/
noncomputable def offsetScan (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ) :
    Frame σ (Fin rows × Fin w) :=
  (scan key width rows).withInput.step (offsetBits width rows)

/-- Reading exclusive offsets adds only one subtraction per row. -/
theorem offsetScan_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ) :
    (offsetScan key width rows).size ≤ rows * (w*(60*k+40*w+63)) := by
  have h := Frame.step_size_le (scan key width rows).withInput (offsetBits width rows)
    (24*w+30) (fun i => subWord_size_le _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) i.2)
  simp only [Frame.withInput_size, Fintype.card_prod, Fintype.card_fin] at h
  have hs := scan_size key width rows
  change (offsetScan key width rows).size ≤ _ at h
  calc
    _ ≤ (scan key width rows).size + rows*w*(24*w+30) := h
    _ ≤ rows*(w*(60*k+16*w+33)) + rows*w*(24*w+30) := Nat.add_le_add_right hs _
    _ = _ := by ring

/-- For a sorted table the exclusive offset sums precisely the widths of earlier rows
in the same bucket. -/
theorem offsetScan_value (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ)
    (x : σ → Bool) (fits : ∀ j < rows, segmentTotal (read x key) (read x width) j < 2^w)
    (sorted : ∀ i j, i ≤ j → j < rows → read x key i ≤ read x key j) (i : Fin rows) :
    value (fun b => (offsetScan key width rows).eval x (i,b)) =
      ∑ j ∈ Finset.range i.val, if read x key j = read x key i then read x width j else 0 := by
  let z := (scan key width rows).withInput.eval x
  let total := fun b : Fin w => (StatementCircuit.Expr.input (.inr (i,b)) : Expr (Previous σ rows w))
  let cur := fun b : Fin w => (StatementCircuit.Expr.input (.inl (width i b)) : Expr (Previous σ rows w))
  have ht : wordValue z total = segmentTotal (read x key) (read x width) i := by
    simpa [wordValue, z, total, StatementCircuit.Expr.eval] using scan_value key width rows x fits i
  have hc : wordValue z cur = read x width i := by
    simp [wordValue, z, cur, StatementCircuit.Expr.eval, read, Function.comp_def]
  have hle : wordValue z cur ≤ wordValue z total := by
    rw [hc, ht]
    exact width_le_total _ _ _
  simp only [offsetScan, Frame.step_eval, offsetBits]
  change wordValue z (subWord total cur) = _
  rw [subWord_value _ _ _ hle, hc, ht]
  exact total_sub_eq_sum _ _ _ (fun a b hab hbi => sorted a b hab (lt_of_le_of_lt hbi i.isLt))

end PackedScan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchSortBounds
section
/-!
# Correctness, multiplicity and size of the bit-record sort

The sorting phases retain all records, even duplicates. Padding any positive batch to
the next power of two costs less than a factor of two, so logarithmic-width records have
a Boolean gate bound linear in the batch size times a cubic logarithm.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP VPVNP.VerifierNetwork VPVNP.RAMSort

variable {σ : Type*} [Fintype σ] {b w : ℕ}

/-- The complete bit records are in ascending numeric order after all phases. -/
theorem phases_monotone (f : Frame σ (Pins b w)) (x : σ → Bool) :
    Monotone (fun i : Fin (2 ^ b) => value (fun k => (phases b le_rfl f).eval x (i,k))) := by
  rw [phases_correct]
  exact sort_monotone ..

/-- All sorted bit records form a permutation of the original records, including
the full payload fields, padding rows, and all multiplicities. -/
theorem phases_perm (f : Frame σ (Pins b w)) (x : σ → Bool) :
    (List.ofFn (fun i : Fin (2 ^ b) => fun k => (phases b le_rfl f).eval x (i,k))).Perm
      (List.ofFn (fun i : Fin (2 ^ b) => fun k => f.eval x (i,k))) := by
  let raw := fun i : Fin (2 ^ b) => fun k => f.eval x (i,k)
  have h := sort_perm b true (fun i => value (raw i))
  change (List.ofFn (sort b true (fun i => value (fun k => f.eval x (i,k))))).Perm _ at h
  rw [← phases_correct] at h
  have hbits := h.map (Function.invFun (@value w))
  have hinv (v : Fin w → Bool) : Function.invFun value (value v) = v :=
    Function.leftInverse_invFun (value_injective w) v
  simpa only [List.map_ofFn, Function.comp_def, hinv, raw] using hbits

/-- Explicit gate overhead for an arbitrary positive number of rows, including
power-of-two padding. -/
theorem padded_size (k : ℕ) (hk : 0 < k) (f : Frame σ (Pins (Nat.clog 2 k) w)) :
    (phases (Nat.clog 2 k) le_rfl f).size ≤
      f.size + 50 * k * (Nat.clog 2 k) ^ 2 * (w + 1) := by
  apply (phases_size _ le_rfl f).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ (Nat.clog 2 k) ^ 2 * (2 * k * (25 * (w + 1))) := by
      gcongr
      · exact (TeamSorting.padding_lt_twice hk).le
      · omega
    _ = _ := by ring

/-- For a sort of at most `A*n*r` rows with `B(1+⌈log₂(2nr)⌉)` bits per row, the
absolute overhead is bounded by `C*n*r*(1+⌈log₂(2nr)⌉)^3` with the displayed constant. -/
theorem batch_size (n r A B k w : ℕ) (hk : 0 < k) (hm : k ≤ A * (n*r))
    (hw : w ≤ B * (Nat.clog 2 (2*n*r) + 1)) (f : Frame σ (Pins (Nat.clog 2 k) w)) :
    (phases (Nat.clog 2 k) le_rfl f).size ≤ f.size +
      (50*A*(Nat.clog 2 A+1)^2*(B+1)) * (n*r) * (Nat.clog 2 (2*n*r)+1)^3 := by
  apply (padded_size k hk f).trans
  apply Nat.add_le_add_left
  let L := Nat.clog 2 (2*n*r)
  have hn : n*r ≤ 2*n*r := by nlinarith
  have hlog : Nat.clog 2 k ≤ Nat.clog 2 A + L := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    exact hm.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) A)
      (hn.trans (Nat.le_pow_clog (by decide) _)))
  have hlog' : Nat.clog 2 k ≤ (Nat.clog 2 A + 1) * (L + 1) := hlog.trans (by nlinarith)
  have hw' : w + 1 ≤ (B + 1) * (L + 1) := by change w ≤ B * (L + 1) at hw; nlinarith
  calc
    _ ≤ 50 * (A * (n*r)) * ((Nat.clog 2 A + 1) * (L+1)) ^ 2 * ((B+1) * (L+1)) := by gcongr
    _ = _ := by dsimp [L]; ring

end ParseBatchSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchLookup
section
/-!
# Simultaneous addressed reads in Lemma 2.3

Each read proposes its answer before sorting. The table row comes first on
ties of the address. Comparing adjacent records therefore forces every proposed
answer, even if many requests read the same address. A request for an absent
address fails. The answers are already attached to the original request ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

open BorderVNP.ParseBatchSort

/-- A table row or a request, carrying an address and its value. -/
structure Row (α : Type*) where
  /-- The table address used by the row. -/
  address : ℕ
  /-- Table rows have the zero tag and requests have the one tag. -/
  request : Bool
  /-- Supplied table data or a proposed read result. -/
  payload : α

/-- Address-major sorting puts a table row before all reads of its address. -/
def Row.key {α : Type*} (r : Row α) : ℕ := 2 * r.address + r.request.toNat

/-- All table entries are present, and the provided table rows have their true values. -/
def TableSpec {k : ℕ} {α : Type*} (table : ℕ → Option α) (rows : Fin k → Row α) : Prop :=
  (∀ i, (rows i).request = false → table (rows i).address = some (rows i).payload) ∧
  (∀ a v, table a = some v → ∃ i, (rows i).request = false ∧ (rows i).address = a)

/-- A read must immediately follow a row of the same address and value. This local check
also excludes a first-position request, since that position has no predecessor. -/
def Adjacent {k : ℕ} {α : Type*} (rows : Fin k → Row α) : Prop :=
  ∀ i, (rows i).request = true → ∃ j : Fin k, j.val + 1 = i.val ∧
    (rows j).address = (rows i).address ∧ (rows j).payload = (rows i).payload

private theorem address_mono {k : ℕ} {α : Type*} {rows : Fin k → Row α}
    (hs : Monotone (fun i => (rows i).key)) : Monotone (fun i => (rows i).address) := by
  intro i j hij
  change (rows i).address ≤ (rows j).address
  have h := hs hij
  cases ha : (rows i).request <;> cases hb : (rows j).request <;>
    simp only [Row.key, ha, hb, Bool.toNat_true, Bool.toNat_false] at h <;> omega

/-- The adjacent checks accept exactly the true values of all simultaneous reads.
No injectivity of the requested addresses is required. -/
theorem adjacent_iff {k : ℕ} {α : Type*} (table : ℕ → Option α) (rows : Fin k → Row α)
    (ht : TableSpec table rows) (hs : Monotone (fun i => (rows i).key)) :
    Adjacent rows ↔ ∀ i, table (rows i).address = some (rows i).payload := by
  constructor
  · intro h i
    generalize he : i.val = n
    induction n using Nat.strong_induction_on generalizing i with
    | ind n ih =>
      cases hr : (rows i).request with
      | false => exact ht.1 i hr
      | true =>
        obtain ⟨j, hj, ha, hv⟩ := h i hr
        rw [← ha, ← hv]
        exact ih j.val (by omega) j rfl
  · intro h i hi
    obtain ⟨j, hj, ha⟩ := ht.2 _ _ (h i)
    have hji : j < i := by
      by_contra! hn
      have hh := hs hn
      simp only [Row.key, hi, hj, ha, Bool.toNat_true, Bool.toNat_false] at hh
      omega
    let prev : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hjprev : j ≤ prev := by change j.val ≤ i.val - 1; change j.val < i.val at hji; omega
    have hprevi : prev ≤ i := by change i.val - 1 ≤ i.val; omega
    have hp : (rows prev).address = (rows i).address := le_antisymm (address_mono hs hprevi)
      (ha ▸ address_mono hs hjprev)
    refine ⟨prev, ?_, hp, Option.some.inj ?_⟩
    · change i.val - 1 + 1 = i.val
      change j.val < i.val at hji
      omega
    · rw [← h prev, ← h i, hp]

/-- Concatenate high bits with a lower field. The width is written with the lower field
first in the addition so that recursion exposes the high bits in order. -/
def prepend {α : Type*} {w : ℕ} : {a : ℕ} → (Fin a → α) → (Fin w → α) → Fin (w + a) → α
  | 0, _, tail => tail
  | _ + 1, head, tail => Fin.cons (head 0) (prepend (fun i => head i.succ) tail)

/-- The numeric sort key of concatenated fields has the high field in the high bits. -/
theorem value_prepend {a w : ℕ} (head : Fin a → Bool) (tail : Fin w → Bool) :
    value (prepend head tail) = value head * 2 ^ w + value tail := by
  induction a with
  | zero => simp [prepend, value]
  | succ a ih =>
    simp only [prepend, value, Fin.cons_zero, Fin.cons_succ]
    change (head 0).toNat * 2 ^ (w + a) + value (prepend (fun i => head i.succ) tail) = _
    rw [ih, pow_add]
    ring

/-- An address, followed by its table/read tag and then an arbitrary payload, forms a
binary sort key. Low fields can also include a request number or fixed padding. -/
def bits {α : Type*} {a w : ℕ} (address : Fin a → α) (request : α) (tail : Fin w → α) :
    Fin ((w + 1) + a) → α := prepend address (Fin.cons request tail)

/-- The numeric address/tag key is recovered by discarding exactly the low field. -/
theorem bits_key {a w : ℕ} (address : Fin a → Bool) (request : Bool) (tail : Fin w → Bool) :
    value (bits address request tail) / 2 ^ w = 2 * value address + request.toNat := by
  have hval : value (bits address request tail) =
      value tail + (2 * value address + request.toNat) * 2 ^ w := by
    rw [bits, value_prepend]
    simp only [value, Fin.cons_zero, Fin.cons_succ, pow_succ]
    ring
  rw [hval, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_lt _), zero_add]

/-- Sorting the complete binary keys orders the address and tag even when lower
fields break ties. -/
theorem keys_mono_of_bits {k a w : ℕ} (address : Fin k → Fin a → Bool)
    (request : Fin k → Bool) (tail : Fin k → Fin w → Bool)
    (h : Monotone (fun i => value (bits (address i) (request i) (tail i)))) :
    Monotone (fun i => 2 * value (address i) + (request i).toNat) := by
  intro i j hij
  dsimp only
  rw [← bits_key (address i) (request i) (tail i), ← bits_key (address j) (request j) (tail j)]
  exact Nat.div_le_div_right (h hij)

end ParseBatchLookup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchLookupSort
section
/-!
# Joining the Boolean sort to the simultaneous table-read checks

The tag and address are obtained from the sorted binary word itself. The
arbitrary low-order suffix can store a request identifier and proposed data.
All table rows and all requests, with their multiplicities, are carried by the sort.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort

/-- Decode the sort key of an actual row. The payload is any selected group of
bits, so a caller may also reserve an identifier in the low field. -/
def fromWord {α : Type*} {w : ℕ} (low : ℕ) (get : (Fin w → Bool) → α)
    (x : Fin w → Bool) : Row α where
  address := value x / 2^low / 2
  request := decide (value x / 2^low % 2 = 1)
  payload := get x

/-- Extracting the combined address/tag key drops the low bits. -/
theorem key_fromWord {α : Type*} {w : ℕ} (low : ℕ) (get : (Fin w → Bool) → α)
    (x : Fin w → Bool) : (fromWord low get x).key = value x / 2 ^ low := by
  unfold fromWord Row.key
  let k := value x / 2 ^ low
  change 2*(k/2) + (decide (k % 2 = 1)).toNat = k
  by_cases hk : k%2 = 1 <;> simp [hk] <;> omega

/-- The address and request flag of a packed record decode without consulting its suffix. -/
theorem fromWord_bits {α : Type*} {a w : ℕ} (get : (Fin ((w + 1) + a) → Bool) → α)
    (address : Fin a → Bool) (request : Bool) (tail : Fin w → Bool) :
    fromWord w get (bits address request tail) =
      ⟨value address, request, get (bits address request tail)⟩ := by
  unfold fromWord
  rw [bits_key]
  cases request <;> simp
  omega

/-- Local comparisons on the outputs of the actual Boolean DAG accept precisely
the true answers on its original table and request ports. A failed read is rejected
on every internal assignment. -/
theorem checks_after_sort_iff {α σ : Type*} [Fintype σ] {b w : ℕ} (f : Frame σ (Pins b w))
    (x : σ → Bool) (low : ℕ) (get : (Fin w → Bool) → α) (table : ℕ → Option α)
    (ht : TableSpec table (fun i => fromWord low get (fun k => f.eval x (i,k)))) :
    Adjacent (fun i => fromWord low get (fun k => (phases b le_rfl f).eval x (i,k))) ↔
      ∀ i, table (fromWord low get (fun k => f.eval x (i,k))).address =
        some (get (fun k => f.eval x (i,k))) := by
  let before := fun i : Fin (2^b) => fun k => f.eval x (i,k)
  let after := fun i : Fin (2^b) => fun k => (phases b le_rfl f).eval x (i,k)
  have perm : (List.ofFn after).Perm (List.ofFn before) := phases_perm f x
  have forward (i) : ∃ j, after i = before j := by
    have hi : after i ∈ List.ofFn after := List.mem_ofFn.mpr ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (perm.mem_iff.mp hi)
    exact ⟨j,hj.symm⟩
  have backward (i) : ∃ j, before i = after j := by
    have hi : before i ∈ List.ofFn before := List.mem_ofFn.mpr ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (perm.mem_iff.mpr hi)
    exact ⟨j,hj.symm⟩
  have htable : TableSpec table (fun i => fromWord low get (after i)) := by
    constructor
    · intro i
      obtain ⟨j,hj⟩ := forward i
      dsimp only
      rw [hj]
      exact ht.1 j
    · intro a v hv
      obtain ⟨i,hi,ha⟩ := ht.2 a v hv
      obtain ⟨j,hj⟩ := backward i
      refine ⟨j, ?_⟩
      dsimp only
      rw [← hj]
      exact ⟨hi,ha⟩
  have hs : Monotone (fun i => (fromWord low get (after i)).key) := by
    intro i j hij
    change (fromWord low get (after i)).key ≤ (fromWord low get (after j)).key
    rw [key_fromWord, key_fromWord]
    exact Nat.div_le_div_right (phases_monotone f x hij)
  rw [adjacent_iff table _ htable hs]
  constructor
  · intro h i
    obtain ⟨j,hj⟩ := backward i
    change table (fromWord low get (before i)).address = some (get (before i))
    rw [hj]
    exact h j
  · intro h i
    obtain ⟨j,hj⟩ := forward i
    change table (fromWord low get (after i)).address = some (get (after i))
    rw [hj]
    exact h j

end ParseBatchLookup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierCountWords
section
/-! # Binary sort keys for use rows and end markers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open ParseBatchSort VPVNP.VerifierNetwork

/-- The standard numerical enumeration of fixed-width, most-significant-first words. -/
noncomputable def numberWords (w : ℕ) : (Fin w → Bool) ≃ Fin (2^w) :=
  Equiv.ofBijective (fun v => ⟨value v, value_lt v⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => value_injective w (congrArg Fin.val e), by simp⟩

@[simp] theorem value_encode {w : ℕ} (i : Fin (2^w)) :
    value ((numberWords w).symm i) = i.val :=
  congrArg Fin.val ((numberWords w).apply_symm_apply i)

def cat {T : Type*} {w : ℕ} : {a : ℕ} → (Fin a → T) → (Fin w → T) → Fin (w+a) → T
  | 0, _, tail => tail
  | _+1, head, tail => Fin.cons (head 0) (cat (fun i => head i.succ) tail)

private theorem value_cat {a w : ℕ} (v : Fin a → Bool) (t : Fin w → Bool) :
    value (cat v t) = value v * 2^w + value t := by
  induction a with
  | zero => simp [value, cat]
  | succ a ih =>
    simp only [value, cat, Fin.cons_zero, Fin.cons_succ]
    change (v 0).toNat * 2^(w+a) + value (cat (fun i => v i.succ) t) = _
    rw [ih, pow_add]; ring

def suffix {w : ℕ} : (a : ℕ) → Fin w → Fin (w+a)
  | 0, i => i
  | a+1, i => (suffix a i).succ

theorem cat_suffix {T : Type*} {a w : ℕ} (v : Fin a → T) (t : Fin w → T) (j : Fin w) :
    cat v t (suffix a j) = t j := by
  induction a with
  | zero => rfl
  | succ a ih => simpa [cat, suffix] using ih (fun i => v i.succ)

private theorem cat_map {T E : Type*} (f : T → E) {a w : ℕ} (v : Fin a → T) (t : Fin w → T) :
    f ∘ cat v t = cat (f ∘ v) (f ∘ t) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simpa [cat, Function.comp_def] using congrFun (ih (fun i => v i.succ)) j

/-- Padding tag, parameter label, end-marker tag, and claimed sorted position. -/
def word {T : Type*} {a b : ℕ} (pad : T) (label : Fin a → T) (endTag : T) (pos : Fin b → T) :
    Fin ((b+1+a)+1) → T := Fin.cons pad (cat label (Fin.cons endTag pos))

/-- The end marker bit sits just after the label. -/
def tagPin (a b : ℕ) : Fin ((b+1+a)+1) := (suffix a (0 : Fin (b+1))).succ

/-- Payload bits carry the candidate position within the complete sorted array. -/
def positionPin (a b : ℕ) (j : Fin b) : Fin ((b+1+a)+1) := (suffix a j.succ).succ

@[simp] theorem word_tag {T : Type*} {a b : ℕ} (p : T) (l : Fin a → T) (m : T) (v : Fin b → T) :
    word p l m v (tagPin a b) = m := by simp [word, tagPin, cat_suffix]

@[simp] theorem word_position {T : Type*} {a b : ℕ} (p : T) (l : Fin a → T) (m : T)
    (v : Fin b → T) (j : Fin b) : word p l m v (positionPin a b j) = v j := by
  simp [word, positionPin, cat_suffix]

/-- Reading a symbolic record through a pin assignment reads each of its fields. -/
theorem word_map {T E : Type*} (f : T → E) {a b : ℕ} (p : T) (l : Fin a → T)
    (m : T) (v : Fin b → T) : f ∘ word p l m v = word (f p) (f ∘ l) (f m) (f ∘ v) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  have e := cat_map f l (Fin.cons m v)
  rw [Fin.comp_cons] at e
  exact congrFun e j

/-- Discarding the position field leaves the lexicographic label and row kind. -/
theorem word_key {a b : ℕ} (p : Bool) (l : Fin a → Bool) (m : Bool) (v : Fin b → Bool) :
    value (word p l m v) / 2^b = 2*(p.toNat * 2^a + value l) + m.toNat := by
  have h : value (word p l m v) =
      value v + (2*(p.toNat * 2^a + value l) + m.toNat) * 2^b := by
    simp only [word, value, Fin.cons_zero, Fin.cons_succ, value_cat, pow_add, pow_one]
    ring
  rw [h, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_lt _), zero_add]

/-- Sorting the physical rows reindexes the complete binary words by a permutation. -/
theorem phases_order {σ : Type*} [Fintype σ] {b w : ℕ} (f : Frame σ (Pins b w))
    (x : σ → Bool) : ∃ π : Equiv.Perm (Fin (2^b)), ∀ i j,
      (phases b le_rfl f).eval x (i,j) = f.eval x (π i,j) := by
  let raw (i : Fin (2^b)) := value (fun j => f.eval x (i,j))
  let sorted (i : Fin (2^b)) := value (fun j => (phases b le_rfl f).eval x (i,j))
  let π := Tuple.sort raw
  have hp : (List.ofFn sorted).Perm (List.ofFn raw) := by
    simpa only [List.map_ofFn, Function.comp_def, sorted, raw] using (phases_perm f x).map value
  have hmono : Monotone (raw ∘ π) := Tuple.monotone_sort _
  have eq : sorted = raw ∘ π := List.ofFn_injective <|
    (hp.trans (π.ofFn_comp_perm raw).symm).eq_of_pairwise'
      (phases_monotone f x).sortedLE_ofFn.pairwise hmono.sortedLE_ofFn.pairwise
  exact ⟨π, fun i j => congrFun (value_injective w (congrFun eq i)) j⟩

end ParseBatchCounts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierAdjacent
section
/-! # Boolean gates for adjacent read verification

After the address-major sort in Lemma 2.3, every request must agree with its
predecessor in both the address and the proposed value. The first slot accepts
only table rows. A final conjunction checks every slot, sharing the already
computed sort wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup
open BorderVNP.ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {τ : Type*} {k a w : ℕ}

def mismatch (u v : τ) : Expr τ :=
  StatementCircuit.Expr.mux (.input u) (.not (.input v)) (.input v)

private theorem mismatch_eval (z : τ → Bool) (u v : τ) :
    (mismatch u v).eval z = true ↔ z u ≠ z v := by
  cases h : z u <;> cases h' : z v <;> simp [mismatch, StatementCircuit.Expr.eval, h, h']

def sameWord (u v : Fin w → τ) : Expr τ :=
  .not (StatementCircuit.Expr.disjoin (List.ofFn fun i => mismatch (u i) (v i)))

private theorem sameWord_eval (z : τ → Bool) (u v : Fin w → τ) :
    (sameWord u v).eval z = true ↔ z ∘ u = z ∘ v := by
  rw [sameWord, StatementCircuit.Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬ (_ = true) ↔ _
  rw [StatementCircuit.Expr.eval_disjoin_true]
  simp [List.mem_ofFn, mismatch_eval, funext_iff, Function.comp_def]

private theorem sameWord_size (u v : Fin w → τ) : (sameWord u v).size ≤ 10 * w + 2 := by
  have h := StatementCircuit.Expr.size_disjoin_le (List.ofFn fun i => mismatch (u i) (v i)) 9 (by
    rintro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    rfl)
  simp only [List.length_ofFn] at h
  change _ + 1 ≤ _
  omega

def predecessor (i : Fin k) : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩

/-- Interpret the indicated live pins as an addressed batch of words. -/
def pinRows (address : Fin k → Fin a → τ) (request : Fin k → τ)
    (payload : Fin k → Fin w → τ) (z : τ → Bool) : Fin k → Row (Fin w → Bool) :=
  fun i => ⟨value (z ∘ address i), z (request i), z ∘ payload i⟩

/-- The local test at one sorted position, including the special first position. -/
def adjacentExpr (address : Fin k → Fin a → τ) (request : Fin k → τ)
    (payload : Fin k → Fin w → τ) (i : Fin k) : Expr τ :=
  let noRead : Expr τ := .not (.input (request i))
  if i.val = 0 then noRead
  else .or noRead (.and (sameWord (address (predecessor i)) (address i))
    (sameWord (payload (predecessor i)) (payload i)))

/-- Each row check implements exactly its local implication in `Adjacent`. -/
theorem adjacentExpr_eval (address : Fin k → Fin a → τ) (request : Fin k → τ)
    (payload : Fin k → Fin w → τ) (i : Fin k) (z : τ → Bool) :
    (adjacentExpr address request payload i).eval z = true ↔
      (pinRows address request payload z i).request = true →
        ∃ j : Fin k, j.val + 1 = i.val ∧
          (pinRows address request payload z j).address = (pinRows address request payload z i).address ∧
          (pinRows address request payload z j).payload = (pinRows address request payload z i).payload := by
  by_cases hi : i.val = 0
  · cases htag : z (request i) <;> simp [adjacentExpr, hi, pinRows, StatementCircuit.Expr.eval, htag]
  · have hpred : (predecessor i).val + 1 = i.val := by dsimp [predecessor]; omega
    cases htag : z (request i) with
    | false => simp [adjacentExpr, hi, pinRows, StatementCircuit.Expr.eval, htag]
    | true =>
      simp only [adjacentExpr, ite_eq_right hi, pinRows, StatementCircuit.Expr.eval, htag,
        Bool.not_true, Bool.false_or, Bool.and_eq_true, sameWord_eval, true_implies]
      constructor
      · rintro ⟨ha, hp⟩
        exact ⟨predecessor i, hpred, congrArg value ha, hp⟩
      · rintro ⟨j, hj, ha, hp⟩
        have hji : j = predecessor i := Fin.ext (by omega)
        subst j
        exact ⟨value_injective a ha, hp⟩

/-- Linear cost of one local adjacency test in the widths of the two compared fields. -/
theorem adjacentExpr_size (address : Fin k → Fin a → τ) (request : Fin k → τ)
    (payload : Fin k → Fin w → τ) (i : Fin k) :
    (adjacentExpr address request payload i).size ≤ 10 * (a + w) + 8 := by
  have ha := sameWord_size (address (predecessor i)) (address i)
  have hp := sameWord_size (payload (predecessor i)) (payload i)
  unfold adjacentExpr
  split <;> simp only [StatementCircuit.Expr.size] <;> omega

def allRows (k : ℕ) : Expr (Fin k) :=
  .not (StatementCircuit.Expr.disjoin (List.ofFn fun i : Fin k => .not (.input i)))

private theorem allRows_eval (z : Fin k → Bool) :
    (allRows k).eval z = true ↔ ∀ i, z i = true := by
  rw [allRows, StatementCircuit.Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬ (_ = true) ↔ _
  rw [StatementCircuit.Expr.eval_disjoin_true]
  simp [List.mem_ofFn, StatementCircuit.Expr.eval]

private theorem allRows_size (k : ℕ) : (allRows k).size ≤ 3 * k + 2 := by
  have h := StatementCircuit.Expr.size_disjoin_le (List.ofFn fun i : Fin k =>
    StatementCircuit.Expr.not (.input i)) 2 (by
      rintro e he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
      rfl)
  simp only [List.length_ofFn] at h
  change _ + 1 ≤ _
  omega

variable {σ : Type*} [Fintype σ] [Fintype τ]

/-- Append the per-row comparisons and the accepting conjunction to the incoming frame. -/
noncomputable def adjacentFrame (f : Frame σ τ) (address : Fin k → Fin a → τ)
    (request : Fin k → τ) (payload : Fin k → Fin w → τ) : Frame σ Unit :=
  (f.step (adjacentExpr address request payload)).step (fun _ => allRows k)

/-- The physical Boolean frame accepts exactly the sorted batch's adjacent-read predicate. -/
theorem adjacentFrame_eval (f : Frame σ τ) (address : Fin k → Fin a → τ)
    (request : Fin k → τ) (payload : Fin k → Fin w → τ) (x : σ → Bool) :
    (adjacentFrame f address request payload).eval x () = true ↔
      Adjacent (pinRows address request payload (f.eval x)) := by
  simp only [adjacentFrame, Frame.step_eval, allRows_eval, adjacentExpr_eval, Adjacent]

/-- The added gates are linear in the number of rows times their bit width, including
a constant final gate budget for an empty batch. -/
theorem adjacentFrame_size (f : Frame σ τ) (address : Fin k → Fin a → τ)
    (request : Fin k → τ) (payload : Fin k → Fin w → τ) :
    (adjacentFrame f address request payload).size ≤ f.size + k * (10 * (a + w) + 11) + 2 := by
  have h₁ := Frame.step_size_le f (adjacentExpr address request payload) _ (adjacentExpr_size address request payload)
  have h₂ := Frame.step_size_le (f.step (adjacentExpr address request payload))
    (fun _ : Unit => allRows k) _ (fun _ => allRows_size k)
  simp only [Fintype.card_fin, Fintype.card_unit, one_mul] at h₁ h₂
  apply h₂.trans
  nlinarith

end ParseBatchLookup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierCountArithmetic
section
/-!
# Binary arithmetic for counts between sorted markers

Each key supplies a guessed zero-based marker rank and a count. The first rank must equal
its count. For subsequent keys the rank increases by one marker plus the new count.
Both operands are zero-extended before addition. Even their maximum sum with carry one
fits in the extended width, so the checks use natural-number equality.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open BorderVNP.ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {k b : ℕ}

/-- Key, count-selector (false for rank), and MSB-first bit position. -/
abbrev ArithmeticPin (k b : ℕ) := Fin k × Bool × Fin b

/-- Read a rank or a count from the physical input pins. -/
def pinValue (z : ArithmeticPin k b → Bool) (i : Fin k) (count : Bool) : ℕ :=
  value fun j => z (i, count, j)

/-- Previous key, with zero used at the left boundary. -/
def previousKey (i : Fin k) : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩

/-- Natural-number consistency of all guessed ranks and counts. -/
def RankEquations (rank count : Fin k → ℕ) : Prop :=
  ∀ i, rank i = if i.val = 0 then count i else rank (previousKey i) + 1 + count i

/-- On a nonempty key range the equations split into the first rank and the successive ranks. -/
theorem rankEquations_succ_iff (rank count : Fin (k + 1) → ℕ) :
    RankEquations rank count ↔
      rank 0 = count 0 ∧ ∀ j : Fin k, rank j.succ = rank j.castSucc + 1 + count j.succ := by
  have hp (j : Fin k) : previousKey j.succ = j.castSucc := Fin.ext (by simp [previousKey])
  constructor
  · intro h
    exact ⟨by simpa using h 0, fun j => by simpa [hp] using h j.succ⟩
  · rintro ⟨h₀, hs⟩ i
    exact Fin.cases (by simpa using h₀) (fun j => by simpa [hp] using hs j) i

def extendedWord (i : Fin k) (count : Bool) : Fin (b + 1) → Expr (ArithmeticPin k b) :=
  Fin.cons (.const false) (fun j => .input (i, count, j))

private theorem extendedWord_value (z : ArithmeticPin k b → Bool) (i : Fin k) (count : Bool) :
    wordValue z (extendedWord i count) = pinValue z i count := by
  simp only [wordValue, extendedWord, value, Fin.cons_zero, Fin.cons_succ, StatementCircuit.Expr.eval,
    Bool.toNat_false, zero_mul, zero_add, pinValue]

private theorem extendedWord_size (i : Fin k) (count : Bool) (j : Fin (b + 1)) :
    (extendedWord i count j).size ≤ 1 :=
  Fin.cases (by rfl) (fun _ => by rfl) j

def expected (i : Fin k) : Fin (b + 1) → Expr (ArithmeticPin k b) :=
  if i.val = 0 then extendedWord i true
  else sumWord true (extendedWord (previousKey i) false) (extendedWord i true)

private theorem expected_value (z : ArithmeticPin k b → Bool) (i : Fin k) :
    wordValue z (expected i) =
      if i.val = 0 then pinValue z i true else pinValue z (previousKey i) false + 1 + pinValue z i true := by
  unfold expected
  split
  · exact extendedWord_value z i true
  · have ha := value_lt fun j : Fin b => z (previousKey i, false, j)
    have hb := value_lt fun j : Fin b => z (i, true, j)
    change pinValue z (previousKey i) false < 2 ^ b at ha
    change pinValue z i true < 2 ^ b at hb
    have hs := sumWord_value_carry z true (extendedWord (previousKey i) false) (extendedWord i true)
    rw [extendedWord_value, extendedWord_value, Bool.toNat_true, pow_succ] at hs
    cases hc : (carryWord true (extendedWord (previousKey i) false) (extendedWord i true)).eval z <;>
      simp only [hc, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, zero_add] at hs <;> omega

private theorem expected_size (i : Fin k) (j : Fin (b + 1)) :
    (expected i j).size ≤ 16 * (b + 1) + 22 := by
  unfold expected
  split
  · exact (extendedWord_size i true j).trans (by omega)
  · exact sumWord_size_le true _ _ 1 (extendedWord_size (previousKey i) false)
      (extendedWord_size i true) j

def checkKey (i : Fin k) : Expr (ArithmeticPin k b) :=
  .and (wordLE (extendedWord i false) (expected i)) (wordLE (expected i) (extendedWord i false))

private theorem checkKey_eval (z : ArithmeticPin k b → Bool) (i : Fin k) :
    (checkKey i).eval z = true ↔ pinValue z i false =
      if i.val = 0 then pinValue z i true else pinValue z (previousKey i) false + 1 + pinValue z i true := by
  simp only [checkKey, StatementCircuit.Expr.eval, Bool.and_eq_true, wordLE_eval, decide_eq_true_eq,
    extendedWord_value, expected_value]
  exact le_antisymm_iff.symm

private theorem checkKey_size (i : Fin k) :
    (checkKey (b := b) i).size ≤ 1280 * (b + 1) ^ 2 := by
  let D := 16 * (b + 1) + 22
  have hd : 1 ≤ D := by dsimp [D]; omega
  have hr (j : Fin (b + 1)) : (extendedWord i false j).size ≤ D :=
    (extendedWord_size i false j).trans hd
  have h₁ := wordLE_size (extendedWord i false) (expected i) hd hr (expected_size i)
  have h₂ := wordLE_size (expected i) (extendedWord i false) hd (expected_size i) hr
  change _ + _ + 1 ≤ _
  apply (Nat.add_le_add_right (Nat.add_le_add h₁ h₂) 1).trans
  dsimp only [D]
  ring_nf
  omega

def allKeys (k b : ℕ) : Expr (ArithmeticPin k b) :=
  .not (StatementCircuit.Expr.disjoin (List.ofFn fun i : Fin k => .not (checkKey i)))

private theorem allKeys_eval (z : ArithmeticPin k b → Bool) :
    (allKeys k b).eval z = true ↔ RankEquations (fun i => pinValue z i false) (fun i => pinValue z i true) := by
  rw [allKeys, StatementCircuit.Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬ (_ = true) ↔ _
  rw [StatementCircuit.Expr.eval_disjoin_true]
  simp [List.mem_ofFn, StatementCircuit.Expr.eval, RankEquations, ← checkKey_eval]

private theorem allKeys_size (k b : ℕ) : (allKeys k b).size ≤ 1300 * (k + 1) * (b + 1) ^ 2 := by
  have h := StatementCircuit.Expr.size_disjoin_le (List.ofFn fun i : Fin k =>
    StatementCircuit.Expr.not (checkKey (b := b) i)) (1280 * (b + 1) ^ 2 + 1) (by
      rintro e he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
      exact Nat.add_le_add_right (checkKey_size i) 1)
  simp only [List.length_ofFn] at h
  change _ + 1 ≤ _
  apply (Nat.add_le_add_right h 1).trans
  ring_nf
  omega

/-- Physical verification of the entire binary histogram, with one designated output. -/
noncomputable def countArithmeticFrame (k b : ℕ) : Frame (ArithmeticPin k b) Unit :=
  (Frame.initial id).step fun _ => allKeys k b

/-- The physical output accepts exactly the nonwrapping rank equations. -/
theorem countArithmeticFrame_eval (z : ArithmeticPin k b → Bool) :
    (countArithmeticFrame k b).eval z () = true ↔
      RankEquations (fun i => pinValue z i false) (fun i => pinValue z i true) := by
  have h : (Frame.initial (id : ArithmeticPin k b → ArithmeticPin k b)).eval z = z :=
    funext fun j => Frame.initial_eval id z j
  simpa only [countArithmeticFrame, Frame.step_eval, h] using allKeys_eval z

/-- The gate count is linear in the number of keys and quadratic in the guessed bit width. -/
theorem countArithmeticFrame_size (k b : ℕ) :
    (countArithmeticFrame k b).size ≤ 1300 * (k + 1) * (b + 1) ^ 2 := by
  simpa only [countArithmeticFrame, Frame.initial_size, Fintype.card_unit, one_mul, zero_add] using
    Frame.step_size_le (Frame.initial id) (fun _ : Unit => allKeys k b) _ (fun _ => allKeys_size k b)

end ParseBatchCounts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierCountEquations
section
/-! # Recovering occurrence counts from all sorted marker ranks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

/-- When the ranks are the true positions of the sorted end markers, their arithmetic
equations determine the histogram uniquely, including keys with no occurrences. -/
theorem rankEquations_markerRank_iff {U : Type*} [Fintype U] {k : ℕ}
    (label : U → Fin k) (count : Fin k → ℕ) :
    RankEquations (markerRank label) count ↔ count = useCount label := by
  cases k with
  | zero =>
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => i.elim0⟩
  | succ k =>
    rw [rankEquations_succ_iff]
    simp only [markerRank_zero, markerRank_succ, Nat.add_left_cancel_iff]
    constructor
    · rintro ⟨h₀, hs⟩
      funext i
      exact Fin.cases h₀.symm (fun j => (hs j).symm) i
    · rintro rfl
      exact ⟨rfl, fun _ => rfl⟩

end ParseBatchCounts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchRawFormat
section
/-! # Field checks on the physical parse-record input pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

def operand (m g n w v : ℕ) : FormatWord → Fin w → Expr (BitSlot v)
  | .parent => rawWord w 0
  | .layer => rawWord w 1
  | .split => rawWord w 2
  | .left => rawWord w 3
  | .right => rawWord w 4
  | .position => rawWord w 5
  | .variables => constWord w m
  | .states => constWord w g
  | .layers => constWord w n
  | .zero => constWord w 0

def pins (m g n : ℕ) :
    FormatPin (recordWidth m g n + 3) → Expr (BitSlot (recordWidth m g n))
  | .inl t => .input (.inl t)
  | .inr (f,i) => operand m g n _ _ f i

/-- Evaluate the range and padding tests on the actual guessed record, supplying the
bounds as constants and converting its six numerical fields to the working bit order. -/
def rawFormat (m g n : ℕ) : Expr (BitSlot (recordWidth m g n)) :=
  plugExpr (pins m g n) (formatExpr (recordWidth m g n+3))

/-- Acceptance of the physical expression is precisely successful canonical decoding. -/
theorem rawFormat_eval (m g n : ℕ) (z : BitSlot (recordWidth m g n) → Bool) :
    (rawFormat m g n).eval z = true ↔ ∃ t, unpack m g n (fieldsOfBits z) = some t := by
  let w := recordWidth m g n + 3
  let y (i : FormatPin w) := (pins m g n i).eval z
  have hmax : max m (max g n) < 2^w := by
    have h : max m (max g n) + 1 ≤ 2^recordWidth m g n := Nat.le_pow_clog (by decide) _
    exact (Nat.lt_of_succ_le h).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega))
  have hf (f : FormatWord) : formatWord y f = wordValue z (operand m g n w _ f) := rfl
  have hz : formatWord y .zero = 0 := (hf _).trans (constWord_value z w 0 (by positivity))
  have hm : formatWord y .variables = m := (hf _).trans (constWord_value z w m (by omega))
  have hg : formatWord y .states = g := (hf _).trans (constWord_value z w g (by omega))
  have hn : formatWord y .layers = n := (hf _).trans (constWord_value z w n (by omega))
  have hw : recordWidth m g n ≤ w := by dsimp [w]; omega
  have hfields : fieldsFromPins y = fieldsOfBits z := by
    simp only [fieldsFromPins, hf, operand, rawWord_value hw, Fields.word]
    rfl
  rw [rawFormat, plugExpr_eval]
  exact (formatExpr_eval y hz).trans (by rw [hm, hg, hn, hfields])

/-- Physical bit selection and fixed bounds retain the original linear size estimate. -/
theorem rawFormat_size (m g n : ℕ) : (rawFormat m g n).size ≤ 165*(recordWidth m g n+3)+40 := by
  have hs (i : FormatPin (recordWidth m g n+3)) : (pins m g n i).size ≤ 1 := by
    rcases i with t | ⟨f,i⟩
    · exact le_rfl
    · cases f <;> simp [pins, operand, rawWord_size, constWord_size]
  exact (plugExpr_size _ _ le_rfl hs).trans (by simpa only [Nat.mul_one] using formatExpr_size _)

end ParseRecords

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0275
section


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierConjunction
section
/-! # Conjunctions of independently addressed Boolean checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

variable {σ : Type*}

/-- Test every member of a fixed finite list of predicates. -/
def every : {k : ℕ} → (Fin k → Expr σ) → Expr σ
  | 0, _ => .const true
  | _+1, f => .and (f 0) (every (fun i => f i.succ))

/-- The list test is true precisely when all its constituents are true. -/
theorem every_eval {k : ℕ} (f : Fin k → Expr σ) (z : σ → Bool) :
    (every f).eval z = true ↔ ∀ i, (f i).eval z = true := by
  induction k with
  | zero => simp [every, StatementCircuit.Expr.eval]
  | succ k ih =>
    rw [every, StatementCircuit.Expr.eval, Bool.and_eq_true, ih, Fin.forall_fin_succ]

/-- Each check contributes its own expression size and at most one conjunction. -/
theorem every_size {k : ℕ} (f : Fin k → Expr σ) (D : ℕ) (h : ∀ i, (f i).size ≤ D) :
    (every f).size ≤ (D+1)*k + 1 := by
  induction k with
  | zero => simp [every, StatementCircuit.Expr.size]
  | succ k ih =>
    have h' := ih (fun i => f i.succ) (fun i => h i.succ)
    have h₀ := h 0
    simp only [every, StatementCircuit.Expr.size, Nat.mul_succ]
    omega

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.StackBooleanFrame
section
/-!
# Shared Boolean frames for deterministic binary stack computations

A finite stack program is restricted to its actual finite control support.
Each clock tick appends one layer of the checked Cook–Levin Boolean
expressions. A completed execution sticks at its output, so the same frame
works for every word of bounded length and every running time below the
chosen horizon.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open RationalHitting.StackLanguage Turing
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity
open CookLevin CookLevin.StatementCircuit

/-- Three wires per slot distinguish an absent bit, false, and true. -/
abbrev Slots (W : ℕ) := Fin W × Option Bool

/-- The one-hot, zero-extended encoding of a variable-length stack word. -/
def padded (W : ℕ) (w : List Bool) (i : Slots W) : Bool := decide (w[i.1.val]? = i.2)

variable {K : Type} [DecidableEq K] [Fintype K]

abbrev Bits (p : Program K) (S : ℕ) :=
  ConfigBit (fun _ : K => Bool) ↥(support p) (Option Bool) S

def initialExpr (p : Program K) (ki ko : K) (W S : ℕ) : Bits p S → StatementCircuit.Expr (Slots W)
  | .inl l => .const (decide (some (finiteMachine p ki ko).main = l))
  | .inr (.inl v) => .const (decide ((none : Option Bool) = v))
  | .inr (.inr ⟨k,j,b⟩) =>
    if k = ki then
      if h : j.val < W then .input (⟨j.val,h⟩,b) else .const (decide ((none : Option Bool) = b))
    else .const (decide ((none : Option Bool) = b))

private theorem initialExpr_eval (p : Program K) (ki ko : K) {W S : ℕ} (w : List Bool)
    (hw : w.length ≤ W) (i : Bits p S) :
    (initialExpr p ki ko W S i).eval (padded W w) =
      configEncoding S (initList (finiteMachine p ki ko) w) i := by
  rcases i with l | v | ⟨k,j,b⟩
  · rfl
  · rfl
  · by_cases hk : k = ki
    · subst k
      by_cases hj : j.val < W
      · simp [initialExpr, configEncoding, inputEncoding, initList, finiteMachine,
          StatementCircuit.Expr.eval, hj, padded]
      · have he : w[j.val]? = none := List.getElem?_eq_none (by omega)
        simp [initialExpr, configEncoding, inputEncoding, initList, finiteMachine, StatementCircuit.Expr.eval,
          hj, he]
    · simp [initialExpr, configEncoding, inputEncoding, initList, finiteMachine, hk, StatementCircuit.Expr.eval]

private theorem initialExpr_size (p : Program K) (ki ko : K) (W S : ℕ) (i : Bits p S) :
    (initialExpr p ki ko W S i).size ≤ 1 := by
  rcases i with l | v | ⟨k,j,b⟩
  · rfl
  · rfl
  · simp only [initialExpr]
    split_ifs <;> rfl

noncomputable def capacity (p : Program K) (ki ko : K) (W T : ℕ) : ℕ :=
  W+(T+2)*Runtime.programPushBound (finiteMachine p ki ko)

noncomputable def layers (p : Program K) (ki ko : K) (W S t : ℕ) :
    Frame (Slots W) (Bits p S) :=
  ((Frame.initial id).step (initialExpr p ki ko W S)).steps
    (fun _ => MachineCircuit.stickyExpr S (finiteMachine p ki ko).m) t

private theorem layers_correct (p : Program K) (ki ko : K) {W T : ℕ}
    (w : List Bool) (hw : w.length ≤ W) (t : ℕ) (ht : t ≤ T+2) :
    (layers p ki ko W (capacity p ki ko W T) t).eval (padded W w) =
      configEncoding (capacity p ki ko W T) (BoundedExecution.run (finiteMachine p ki ko) w t) := by
  let tm := finiteMachine p ki ko
  let S := capacity p ki ko W T
  induction t with
  | zero =>
    funext i
    change ((Frame.initial id).step _).eval _ _ = _
    rw [Frame.step_eval]
    have h0 : (Frame.initial id).eval (padded W w) = padded W w := funext (fun j => by simp)
    rw [h0]
    exact initialExpr_eval p ki ko w hw i
  | succ t ih =>
    funext i
    change ((layers p ki ko W S t).step (MachineCircuit.stickyExpr S tm.m)).eval _ i = _
    rw [Frame.step_eval,ih (by omega)]
    rw [BoundedExecution.run_succ]
    refine MachineCircuit.stickyExpr_eval S tm.m (BoundedExecution.run tm w t) ?_ i
    intro label _
    apply (BoundedExecution.run_statement_safe tm w (T+2) t (by omega) label).mono
    exact Nat.add_le_add_right hw _

/-- The Boolean frame for a fixed stack program. It simulates two extra steps
for entry and halt, and outputs `W` positions of the designated stack. -/
noncomputable def programFrame (p : Program K) (ki ko : K) (W T : ℕ) : Frame (Slots W) (Slots W) :=
  let S := capacity p ki ko W T
  (layers p ki ko W S (T+2)).select fun ⟨j,b⟩ =>
    .inr (.inr ⟨ko, j.castLE (Nat.le_add_right _ _), b⟩)

/-- On every stack word of length at most `W`, every genuine evaluation
completed within `T` ticks yields the correct output in each of the `W` slots. -/
theorem programFrame_correct (p : Program K) (ki ko : K) {W T : ℕ} {w y : List Bool} {t : ℕ}
    (h : Eval p (single ki w) (single ko y) t) (hw : w.length ≤ W) (ht : t ≤ T) :
    (programFrame p ki ko W T).eval (padded W w) = padded W y := by
  funext ⟨j,b⟩
  rw [programFrame,Frame.select_eval,layers_correct p ki ko w hw (T+2) le_rfl,run_of_eval p ki ko h ht]
  simp [configEncoding,inputEncoding,haltList,finiteMachine,padded,Fin.castLE]

/-- The gate count is quadratic in the combined time and word-width budget.
The constant depends only on the finite control and register set of the program. -/
theorem programFrame_size (p : Program K) (ki ko : K) :
    ∃ C : ℕ, ∀ W T, (programFrame p ki ko W T).size ≤ C*(W+T+3)^2 := by
  let tm := finiteMachine p ki ko
  let k := Fintype.card K
  let l := Fintype.card ↥(support p)
  let b := Runtime.programPushBound tm
  let e := MachineCircuit.expressionCost tm.m
  refine ⟨(l+4+3*k)*(b+1)*(e+1),?_⟩
  intro W T
  let S := capacity p ki ko W T
  let n := W+T+3
  let first := (Frame.initial id).step (initialExpr p ki ko W S)
  have hinit : first.size ≤ Fintype.card (Bits p S) := by
    simpa [first] using Frame.step_size_le (Frame.initial id) (initialExpr p ki ko W S) 1
      (initialExpr_size p ki ko W S)
  have hsim := Frame.steps_size_le first (fun _ => MachineCircuit.stickyExpr S tm.m) (T+2) e
    (fun _ _ i => MachineCircuit.stickyExpr_size_le S tm.m i)
  have hwidth : Fintype.card (Bits p S) = l+4 + k*(S*3) := by
    simp [Bits,ConfigBit,InputBit,l,k,add_assoc,add_comm,add_left_comm]
    omega
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hs : S ≤ n*(b+1) := by
    change W+(T+2)*b ≤ _
    have ht' : T+2 ≤ n := by dsimp [n]; omega
    calc
      _ ≤ n+n*b := Nat.add_le_add (by dsimp [n]; omega) (Nat.mul_le_mul_right _ ht')
      _ = _ := by ring
  have hw : Fintype.card (Bits p S) ≤ (l+4+3*k)*(b+1)*n := by
    rw [hwidth]
    have hn' : 1 ≤ n*(b+1) := Nat.mul_pos hn (by omega)
    calc
      _ ≤ (l+4)*(n*(b+1)) + k*((n*(b+1))*3) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hn') (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 3 hs))
      _ = _ := by ring
  have ht' : T+2 ≤ n := by dsimp [n]; omega
  rw [programFrame,Frame.select_size]
  calc
    _ ≤ Fintype.card (Bits p S) + (T+2)*(Fintype.card (Bits p S)*e) :=
      hsim.trans (Nat.add_le_add_right hinit _)
    _ ≤ ((l+4+3*k)*(b+1)*n)*n + n*(((l+4+3*k)*(b+1)*n)*e) :=
      Nat.add_le_add (hw.trans (Nat.le_mul_of_pos_right _ hn)) (Nat.mul_le_mul ht' (Nat.mul_le_mul_right _ hw))
    _ = _ := by dsimp [n]; ring

end StackFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.StackFramePairCode
section
/-!
# Framing two bounded serialized words

The first absent slot selects the length of the first field. With that length fixed,
each output wire reads one input bit or a literal. The first field uses a false marker
before each bit and a true terminator, exactly as in the stack language's pair encoding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open RationalHitting.StackLanguage
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

def slotExpr {σ : Type*} {W : ℕ} (wire : Slots W → σ) (i : ℕ) (b : Option Bool) :
    Expr σ :=
  if h : i < W then .input (wire (⟨i, h⟩, b)) else .const (decide (none = b))

private theorem slotExpr_eval {σ : Type*} {W : ℕ} (wire : Slots W → σ) (u : σ → Bool)
    (w : List Bool) (hw : w.length ≤ W) (hu : ∀ j, u (wire j) = padded W w j)
    (i : ℕ) (b : Option Bool) :
    (slotExpr wire i b).eval u = decide (w[i]? = b) := by
  by_cases h : i < W
  · simp [slotExpr, h, Expr.eval, hu, padded]
  · simp [slotExpr, h, Expr.eval, List.getElem?_eq_none (show w.length ≤ i by omega)]

private theorem slotExpr_size {σ : Type*} {W : ℕ} (wire : Slots W → σ) (i : ℕ)
    (b : Option Bool) : (slotExpr wire i b).size = 1 := by
  unfold slotExpr
  split <;> rfl

abbrev PairInput (W₁ W₂ : ℕ) := Slots W₁ ⊕ Slots W₂

def atLength {W₁ W₂ : ℕ} (k : ℕ) : Expr (PairInput W₁ W₂) :=
  .and (slotExpr Sum.inl k none)
    (if k = 0 then .const true else .not (slotExpr Sum.inl (k-1) none))

private theorem atLength_eval {W₁ W₂ : ℕ} (x y : List Bool) (hx : x.length ≤ W₁) (k : ℕ) :
    (atLength k).eval (Sum.elim (padded W₁ x) (padded W₂ y)) = decide (k = x.length) := by
  have hs (i : ℕ) := slotExpr_eval (W := W₁) Sum.inl
    (Sum.elim (padded W₁ x) (padded W₂ y)) x hx (fun _ => rfl) i none
  have hs' (i : ℕ) : (slotExpr Sum.inl i none).eval
      (Sum.elim (padded W₁ x) (padded W₂ y)) = decide (x.length ≤ i) := by
    rw [hs]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.getElem?_eq_none_iff]
  by_cases h : k = 0
  · subst k
    simp only [atLength, ite_true, Expr.eval, hs', Bool.and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · rw [atLength, ite_eq_right h]
    apply Bool.eq_iff_iff.mpr
    simp only [Expr.eval, hs', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega

private theorem atLength_size {W₁ W₂ : ℕ} (k : ℕ) : (atLength (W₁ := W₁) (W₂ := W₂) k).size ≤ 4 := by
  unfold atLength
  split_ifs <;> simp [Expr.size, slotExpr_size]

private theorem codeWord_lookup (x : List Bool) (j : ℕ) (hj : j < 2*x.length) :
    (codeWord x)[j]? = if j % 2 = 0 then some false else x[j / 2]? := by
  induction x generalizing j with
  | nil => simp at hj
  | cons b x ih =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        have hj' : j < 2*x.length := by simp only [List.length_cons] at hj; omega
        have hd : (j+1+1)/2 = j/2+1 := by omega
        have hm : (j+1+1)%2 = j%2 := by omega
        simpa [codeWord, hd, hm] using ih j hj'

private theorem codeWord_end (x : List Bool) : (codeWord x)[2*x.length]? = some true := by
  induction x with
  | nil => rfl
  | cons b x ih => simpa [codeWord, Nat.mul_add] using ih

def pairSlot {W₁ W₂ : ℕ} (k j : ℕ) (b : Option Bool) : Expr (PairInput W₁ W₂) :=
  if j < 2*k then
    if j % 2 = 0 then .const (decide (some false = b)) else slotExpr Sum.inl (j/2) b
  else if j = 2*k then .const (decide (some true = b))
  else slotExpr Sum.inr (j-(2*k+1)) b

private theorem pairSlot_eval {W₁ W₂ : ℕ} (x y : List Bool) (hx : x.length ≤ W₁)
    (hy : y.length ≤ W₂) (j : ℕ) (b : Option Bool) :
    (pairSlot x.length j b).eval (Sum.elim (padded W₁ x) (padded W₂ y)) =
      decide ((codeWord x ++ y)[j]? = b) := by
  have hl := codeWord_length x
  by_cases h : j < 2*x.length
  · rw [List.getElem?_append_left (by omega), codeWord_lookup x j h]
    by_cases hm : j%2 = 0
    · simp [pairSlot, h, hm, Expr.eval]
    · simpa only [pairSlot, ite_eq_left h, ite_eq_right hm] using
        slotExpr_eval Sum.inl _ x hx (fun _ => rfl) (j/2) b
  · by_cases he : j = 2*x.length
    · rw [List.getElem?_append_left (by omega), he, codeWord_end]
      simp [pairSlot, Expr.eval]
    · rw [List.getElem?_append_right (by omega), hl]
      simpa only [pairSlot, ite_eq_right h, ite_eq_right he] using
        slotExpr_eval Sum.inr _ y hy (fun _ => rfl) _ b

private theorem pairSlot_size {W₁ W₂ : ℕ} (k j : ℕ) (b : Option Bool) :
    (pairSlot (W₁ := W₁) (W₂ := W₂) k j b).size = 1 := by
  unfold pairSlot
  split_ifs <;> simp [Expr.size, slotExpr_size]

def pairOutput {W₁ W₂ Wout : ℕ} (o : Slots Wout) : Expr (PairInput W₁ W₂) :=
  Expr.disjoin (List.ofFn fun k : Fin (W₁+1) =>
    Expr.and (atLength k.val) (pairSlot k.val o.1.val o.2))

/-- Boolean frame for two separately padded fields in the stack language's pair format.
The output may be truncated to any desired width. -/
noncomputable def pairCodeFrame (W₁ W₂ Wout : ℕ) : Frame (Slots W₁ ⊕ Slots W₂) (Slots Wout) :=
  (Frame.initial id).step pairOutput

/-- Framing agrees bit for bit with the actual variable-length serialization. -/
theorem pairCodeFrame_correct {W₁ W₂ Wout : ℕ} (x y : List Bool)
    (hx : x.length ≤ W₁) (hy : y.length ≤ W₂) :
    (pairCodeFrame W₁ W₂ Wout).eval (Sum.elim (padded W₁ x) (padded W₂ y)) =
      padded Wout (pairCode id id (x,y)) := by
  let u := Sum.elim (padded W₁ x) (padded W₂ y)
  have hi : (Frame.initial id).eval u = u := funext fun _ => by simp
  funext o
  change ((Frame.initial id).step pairOutput).eval u o = _
  rw [Frame.step_eval, hi]
  apply Bool.eq_iff_iff.mpr
  simp only [pairOutput, Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and,
    Expr.eval, Bool.and_eq_true, u, atLength_eval x y hx, decide_eq_true_eq,
    padded, pairCode, id_eq]
  constructor
  · rintro ⟨k,hk,hv⟩
    rw [hk,pairSlot_eval x y hx hy] at hv
    exact hv
  · intro h
    refine ⟨⟨x.length, by omega⟩,rfl,?_⟩
    rw [pairSlot_eval x y hx hy]
    exact h

/-- Each one-hot output slot uses a linear scan of the first-field width. -/
theorem pairCodeFrame_size (W₁ W₂ Wout : ℕ) :
    (pairCodeFrame W₁ W₂ Wout).size ≤ 30 * Wout * (W₁+1) := by
  have h (o : Slots Wout) : (pairOutput (W₁ := W₁) (W₂ := W₂) o).size ≤ 10*(W₁+1) := by
    unfold pairOutput
    apply (Expr.size_disjoin_le _ 6 ?_).trans
    · simp; omega
    · intro e he
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
      simp only [Expr.size, pairSlot_size]
      have h := atLength_size (W₁ := W₁) (W₂ := W₂) k.val
      omega
  apply (Frame.step_size_le (Frame.initial id) _ _ h).trans
  simp [Slots]
  nlinarith

end StackFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverAddressCoding
section
/-! # Canonical bit wires for cover addresses

A deck element is represented by four binary residues in the self-delimiting
record format used by the stack programs. The linear slot budget includes the
entire record, so equality of the padded wires detects equality of tiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting.StackLanguage BorderVNP.StackFrame

/-- Number of padded bit positions reserved for a four-residue address. -/
abbrev width (l : ℕ) := 30 * (l+1)

/-- Serialized canonical quaternion coordinates. -/
def word (l : ℕ) (x : Address l) : List Bool := code (binaryCoords l x)

/-- One-hot address wires, with an explicit absent-bit symbol in padding. -/
def wires (l : ℕ) (x : Address l) : Slots (width l) → Bool := padded (width l) (word l x)

/-- The wire assignment of an element of the actual deck quotient. -/
def deckWires (l : ℕ) (x : Deck l) : Slots (width l) → Bool := wires l (deckAddress l x).val

/-- The binary modulus takes at most three bits per level and one additional bit. -/
theorem modulus_length (l : ℕ) : (7^l).bits.length ≤ 3*l+1 := by
  rw [Nat.size_eq_bits_len,Nat.size_le,pow_succ]
  have h := Nat.pow_le_pow_left (show 7 ≤ 2^3 by decide) l
  rw [← pow_mul] at h
  have hp : 0 < 2^(3*l) := by positivity
  omega

/-- All four coordinate records and their delimiters fit in the reserved space. -/
theorem word_length (l : ℕ) (x : Address l) : (word l x).length ≤ width l := by
  have bits (z : ZMod (7^l)) : z.val.bits.length ≤ 3*l := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact residue_lt_bit_bound _ _
  simp only [word,binaryCoords,prod_code_length,nat_code_length,width]
  have h1 := bits x.re
  have h2 := bits x.imI
  have h3 := bits x.imJ
  have h4 := bits x.imK
  omega

theorem record_unique (x x' y y' : List Bool)
    (h : codeWord x ++ y = codeWord x' ++ y') : x = x' ∧ y = y' := by
  induction x generalizing x' with
  | nil => cases x' <;> simp_all [codeWord]
  | cons b x ih =>
    cases x' with
    | nil => simp [codeWord] at h
    | cons b' x' =>
      simp only [codeWord,List.cons_append,List.cons.injEq, true_and] at h
      obtain ⟨e,r⟩ := ih x' h.2
      simp [h.1,e,r]

private theorem pair_injective {A B : Type} [Coding A] [Coding B]
    (hA : Function.Injective (code : A → _)) (hB : Function.Injective (code : B → _)) :
    Function.Injective (code : A × B → _) := by
  intro x y h
  obtain ⟨u,v⟩ := record_unique _ _ _ _ h
  exact Prod.ext (hA u) (hB v)

/-- Serialized quaternion addresses are faithful. -/
theorem word_injective (l : ℕ) : Function.Injective (word l) := by
  have hn : Function.Injective (code : ℕ → _) := fun a b h => by
    simpa only [wordValue_bits] using congrArg wordValue (show a.bits = b.bits from h)
  intro x y h
  have he := (pair_injective hn (pair_injective hn (pair_injective hn hn))) h
  exact QuaternionAlgebra.ext
    (ZMod.val_injective _ (congrArg Prod.fst he))
    (ZMod.val_injective _ (congrArg (fun z => z.2.1) he))
    (ZMod.val_injective _ (congrArg (fun z => z.2.2.1) he))
    (ZMod.val_injective _ (congrArg (fun z => z.2.2.2) he))

/-- Equality on all three one-hot wires recovers every bit of each address. -/
theorem wires_injective (l : ℕ) : Function.Injective (wires l) := by
  intro x y h
  apply word_injective l
  apply List.ext_getElem?'
  intro i hi
  have hlt : i < width l := hi.trans_le (max_le (word_length l x) (word_length l y))
  have he := congrFun h (⟨i,hlt⟩, (word l x)[i]?)
  change decide ((word l x)[i]? = (word l x)[i]?) = decide ((word l y)[i]? = (word l x)[i]?) at he
  simpa [eq_comm] using he

/-- The bit wires distinguish all tiles of the deck quotient. -/
theorem deckWires_injective (l : ℕ) : Function.Injective (deckWires l) :=
  (wires_injective l).comp (Units.val_injective.comp (deckAddress_injective l))

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverMotionFrames
section
/-! # Shared Boolean frames for quaternion arithmetic

The stack procedures for modular products and cleared motions each give one
Boolean frame for every cover depth. The frame works simultaneously on all
addresses of that depth. Prefixing a fixed binary modulus or unary depth
costs at most one gate per output wire.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting RationalHitting.StackLanguage BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame Expr)

def prependExpr (I O : ℕ) (pre : List Bool) (j : Slots O) : Expr (Slots I) :=
  if j.1.val < pre.length then .const (decide (pre[j.1.val]? = j.2))
  else if h : j.1.val - pre.length < I then .input (⟨j.1.val-pre.length,h⟩, j.2)
  else .const (decide ((none : Option Bool) = j.2))

/-- Prefix literal bits to an incoming serialized word, padding or truncating
at the prescribed output width. -/
noncomputable def prependFrame (I O : ℕ) (pre : List Bool) : Frame (Slots I) (Slots O) :=
  (Frame.initial id).step (prependExpr I O pre)

/-- All slots of a bounded input are read from their correct shifted positions. -/
theorem prependFrame_correct (I O : ℕ) (pre x : List Bool) (hx : x.length ≤ I) :
    (prependFrame I O pre).eval (padded I x) = padded O (pre ++ x) := by
  funext ⟨j,b⟩
  rw [prependFrame,Frame.step_eval]
  by_cases h : j.val < pre.length
  · simp [prependExpr,h,padded,List.getElem?_append_left h,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
  · have he := List.getElem?_append_right (l₂ := x) (le_of_not_gt h)
    by_cases hj : j.val-pre.length < I
    · simp [prependExpr,h,hj,padded,he,
        BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
    · have hz : x[j.val-pre.length]? = none := List.getElem?_eq_none (by omega)
      simp [prependExpr,h,hj,padded,he,hz,
        BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

/-- The fixed prefix adds at most one gate per Boolean output wire. -/
theorem prependFrame_size (I O : ℕ) (pre : List Bool) :
    (prependFrame I O pre).size ≤ 3*O := by
  have h := Frame.step_size_le (Frame.initial id) (prependExpr I O pre) 1
    (by intro i; unfold prependExpr; split_ifs <;> rfl)
  simpa [prependFrame,Slots,mul_comm] using h

/-- Simulating any fixed polynomial-time procedure on a polynomial width
uses a polynomial number of shared gates, uniformly in the depth. -/
theorem procedureFrames {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A → B}
    (p : Procedure ca cb f) (widthBound : TimeBound) :
    ∃ C e : ℕ, ∀ d : ℕ,
      let W := widthBound.eval (d+1)
      (programFrame p.program p.input p.output W (p.bound.eval W)).size ≤ C*(d+1)^e := by
  obtain ⟨c,hc⟩ := programFrame_size p.program p.input p.output
  let bound : TimeBound := .const c * (widthBound + p.bound.comp widthBound + 3)^2
  obtain ⟨C,e,_,_,hb⟩ := bound.growth
  refine ⟨C,e,fun d => (hc _ _).trans ?_⟩
  simpa only [bound,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_add,
    TimeBound.eval_comp,TimeBound.eval_const,TimeBound.eval_numeral] using hb (d+1) (by omega)

/-- Every depth has a single polynomial-size frame for modular multiplication
of the two serialized input addresses. Its output captures the complete product. -/
theorem binaryProduct_frames :
    ∃ C e : ℕ, ∀ l : ℕ, ∃ f : Frame (Slots (80*(l+1))) (Slots (width l)),
      f.size ≤ C*(l+1)^e ∧ ∀ x y : Address l,
      f.eval (padded _ (code ((⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y)
        : ProductInput))) = wires l (x*y) := by
  obtain ⟨p,hp⟩ := binaryProduct_bit_steps
  obtain ⟨C,e,hce⟩ := procedureFrames p (80*TimeBound.variable)
  refine ⟨C,e,?_⟩
  intro l
  let W := 80*(l+1)
  let f := programFrame p.program p.input p.output W (p.bound.eval W)
  have hwidth : width l ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width l)) : Slots W := (j.1.castLE hwidth,j.2)
  refine ⟨f.select pick, ?_, ?_⟩
  · exact hce l
  · intro x y
    obtain ⟨t,ht,he⟩ := hp l x y
    have hw := binaryProduct_input_length l x y
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by omega) ht
    funext i
    exact (Frame.select_eval ..).trans (congrFun hv (pick i))

/-- A fixed cleared motion acts on canonical deck-address wires at polynomial
cost in the running depth. Its finite low table is built into the program. -/
theorem motionDeck_frames {g : Cover.Frame.SL} {a : ℕ} (hg : Cover.Frame.Clears g a) :
    ∃ C e : ℕ, ∀ d : ℕ, ∃ f : Frame (Slots (width (d+2*a))) (Slots (width d)),
      f.size ≤ C*(d+1)^e ∧ ∀ (hd : 1 ≤ d) (x : Deck (d+2*a)),
      f.eval (deckWires _ x) = deckWires _ (Cover.Frame.motionDeck hg hd x) := by
  obtain ⟨u,v,p,hp⟩ := Cover.Frame.motionDeck_bit_steps hg
  let wt : TimeBound := 30 * (TimeBound.variable + .const (2*a))
  obtain ⟨C,e,hce⟩ := procedureFrames p wt
  let budget : TimeBound := 3*wt + .const C * TimeBound.variable^e
  obtain ⟨D,k,_,_,hbudget⟩ := budget.growth
  refine ⟨D,k,?_⟩
  intro d
  let W := width (d+2*a)
  have hw : wt.eval (d+1) = W := by simp [wt,W,width]; omega
  let pre := codeWord (code (⟨d⟩ : Unary))
  let f := programFrame p.program p.input p.output W (p.bound.eval W)
  let combined := f.subst (prependFrame W W pre)
  have hwidth : width d ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width d)) : Slots W := (j.1.castLE hwidth,j.2)
  refine ⟨combined.select pick, ?_, ?_⟩
  · have hs := hce d
    dsimp only at hs
    rw [hw] at hs
    have hh := hbudget (d+1) (by omega)
    simp only [budget,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,hw,
      TimeBound.eval_const,TimeBound.eval_pow,TimeBound.eval_variable] at hh
    simpa only [Frame.select_size,combined,Frame.subst_size] using
      (Nat.add_le_add (prependFrame_size W W pre) hs).trans hh
  · intro hd x
    obtain ⟨t,ht,he⟩ := hp d hd x
    have hx := Cover.Frame.motionDeck_input_length d a (deckAddress _ x).val
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by dsimp [W,width]; omega) ht
    have hpref := prependFrame_correct W W pre (word _ (deckAddress _ x).val) (word_length ..)
    funext i
    change ((f.subst (prependFrame W W pre)).select pick).eval (padded W _) i = _
    rw [Frame.select_eval,Frame.subst_eval,hpref]
    exact congrFun hv (pick i)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckLookupFrame
section
/-!
# Literal low-residue tables

The low residue is drawn from a fixed finite set. A shared first layer tests equality
with each possible key. Each output bit then reads its row from the fixed displacement
table. The cost counts every comparison and each output selector.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

private noncomputable def keyTest {σ : Type*} [Fintype σ] (key : σ → Bool) : Expr σ :=
  .not (Expr.disjoin (Finset.univ.toList.map fun i =>
    if key i then .not (.input i) else .input i))

private theorem keyTest_eval {σ : Type*} [Fintype σ] (key x : σ → Bool) :
    (keyTest key).eval x = true ↔ x = key := by
  have mismatch (i : σ) :
      ((if key i then .not (.input i) else .input i : Expr σ).eval x = true) ↔ x i ≠ key i := by
    cases key i <;> cases hx : x i <;> simp [hx,Expr.eval]
  simp only [keyTest,Expr.eval,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Expr.eval_disjoin_true,
    List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,exists_exists_eq_and,mismatch,
    not_exists,not_not]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

private theorem keyTest_size {σ : Type*} [Fintype σ] (key : σ → Bool) :
    (keyTest key).size ≤ 3*Fintype.card σ+2 := by
  unfold keyTest
  simp only [Expr.size]
  apply (Nat.add_le_add_right (Expr.size_disjoin_le _ 2 ?_) 1).trans
  · simp [mul_comm]
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    cases key i <;> simp [Expr.size]

private noncomputable def tableBit {α ρ : Type*} [Fintype α] (table : α → ρ → Bool) (j : ρ) :
    Expr α := Expr.disjoin (Finset.univ.toList.map fun a => if table a j then .input a else .const false)

private theorem tableBit_eval {α ρ : Type*} [Fintype α] (table : α → ρ → Bool) (j : ρ)
    (hit : α → Bool) (a : α) (h : ∀ b, hit b = true ↔ b = a) :
    (tableBit table j).eval hit = table a j := by
  have term (b : α) :
      ((if table b j then .input b else .const false : Expr α).eval hit = true) ↔
        table b j = true ∧ b = a := by
    cases table b j <;> simp [Expr.eval,h]
  apply Bool.eq_iff_iff.mpr
  simp [tableBit,Expr.eval_disjoin_true,term]

private theorem tableBit_size {α ρ : Type*} [Fintype α] (table : α → ρ → Bool) (j : ρ) :
    (tableBit table j).size ≤ 2*Fintype.card α+1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [mul_comm]
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    cases table i j <;> rfl

/-- One shared equality test for each encoded key, followed by a table-bit
selection for each output. The gate bound is independent of the table contents. -/
theorem lookupFrame {α σ ρ : Type*} [Fintype α] [Fintype σ] [Fintype ρ]
    (encode : α → σ → Bool) (injective : Function.Injective encode) (table : α → ρ → Bool) :
    ∃ f : Frame σ ρ,
      f.size ≤ Fintype.card α * (3*Fintype.card σ+2) + Fintype.card ρ * (2*Fintype.card α+1) ∧
      ∀ a, f.eval (encode a) = table a := by
  let selectors := (Frame.initial (id : σ → σ)).step (fun a => keyTest (encode a))
  refine ⟨selectors.step (tableBit table), ?_, ?_⟩
  · have hs := Frame.step_size_le (Frame.initial id) (fun a => keyTest (encode a)) _
      (fun a => keyTest_size (encode a))
    exact (Frame.step_size_le selectors (tableBit table) _ (tableBit_size table)).trans
      (Nat.add_le_add_right (by simpa [selectors] using hs) _)
  · intro a
    have hi : (Frame.initial id).eval (encode a) = encode a := funext fun _ => by simp
    have he (b : α) : selectors.eval (encode a) b = true ↔ b = a := by
      dsimp only [selectors]
      rw [Frame.step_eval,hi,keyTest_eval,injective.eq_iff,eq_comm]
    funext j
    rw [Frame.step_eval,tableBit_eval table j _ a he]

/-- Boolean lookup of an arbitrary displacement at a fixed low level. All high-level
output bits share the same low-level key comparisons. -/
theorem offsetFrame (k l : ℕ) (offset : Deck k → Deck l) :
    ∃ f : Frame (Slots (width k)) (Slots (width l)),
      f.size ≤ Fintype.card (Deck k) * (9*width k + 2) +
        3*width l * (2*Fintype.card (Deck k) + 1) ∧
      ∀ x, f.eval (deckWires k x) = deckWires l (offset x) := by

  obtain ⟨f,hf,he⟩ := lookupFrame (deckWires k) (deckWires_injective k) (fun x => deckWires l (offset x))
  refine ⟨f,?_,he⟩
  simpa [Slots,mul_assoc,mul_comm,mul_left_comm] using hf

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckFrameOperations
section
/-! # Multiplication and projection on deck wires

Both operands to the multiplier are variable inputs. The lower-depth
projection shares one modular-remainder procedure across all depth pairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting RationalHitting.StackLanguage BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- One polynomial-size circuit multiplies any two independently supplied
deck elements at the specified depth. -/
theorem deckMul_frames :
    ∃ C e : ℕ, ∀ l : ℕ, ∃ f : Frame (Slots (width l) ⊕ Slots (width l)) (Slots (width l)),
      f.size ≤ C*(l+1)^e ∧ ∀ x y : Deck l,
      f.eval (Sum.elim (deckWires l x) (deckWires l y)) = deckWires l (x*y) := by
  obtain ⟨C,e,hce⟩ := binaryProduct_frames
  let w : TimeBound := 30*TimeBound.variable
  let v : TimeBound := 80*TimeBound.variable
  let budget : TimeBound := 30*v*(w+1) + 3*v + .const C * TimeBound.variable^e
  obtain ⟨D,k,_,_,hbudget⟩ := budget.growth
  refine ⟨D,k,?_⟩
  intro l
  let W := 80*(l+1)
  let header := codeWord (7^l).bits
  obtain ⟨mul,hs,hm⟩ := hce l
  let pair := pairCodeFrame (width l) (width l) W
  let pre := prependFrame W W header
  refine ⟨mul.subst (pre.subst pair), ?_, ?_⟩
  · have h := hbudget (l+1) (by omega)
    simp only [budget,w,v,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,TimeBound.eval_pow] at h
    exact (show (mul.subst (pre.subst pair)).size ≤ 30*W*(width l+1) + 3*W + C*(l+1)^e by
      simp only [Frame.subst_size]
      exact Nat.add_le_add (Nat.add_le_add (pairCodeFrame_size ..) (prependFrame_size ..)) hs).trans h
  · intro x y
    let X := (deckAddress l x).val
    let Y := (deckAddress l y).val
    let fields := pairCode id id (word l X,word l Y)
    have hf : fields.length ≤ W := by
      have hx := binaryProduct_input_length l X Y
      change (header ++ fields).length+1 ≤ W at hx
      rw [List.length_append] at hx
      omega
    have hp := pairCodeFrame_correct (Wout := W) (word l X) (word l Y) (word_length ..) (word_length ..)
    have hpre := prependFrame_correct W W header fields hf
    funext i
    change (mul.subst (pre.subst pair)).eval (Sum.elim (padded _ (word l X)) (padded _ (word l Y))) i = _
    rw [Frame.subst_eval]
    have both := funext (Frame.subst_eval pre pair (Sum.elim (padded _ (word l X)) (padded _ (word l Y))))
    rw [both,hp,hpre]
    have hout := congrFun (hm X Y) i
    change mul.eval (padded W (header ++ fields)) i = wires l (X*Y) i at hout
    change _ = wires l (deckAddress l (x*y)).val i
    rw [map_mul]
    exact hout

private abbrev ModCoords := {m : ℕ // 0 < m} × BinaryCoords

private theorem reduce_poly : Poly (fun z : ModCoords => Cover.Frame.lowCoords z.1.val z.2) := by
  have rem {f : ModCoords → ℕ} (hf : Poly f) : Poly (fun p => f p % p.1.val) :=
    modularRemainder_poly.comp (hf.pair Poly.fst)
  exact (rem (by fun_prop)).pair ((rem (by fun_prop)).pair ((rem (by fun_prop)).pair (rem (by fun_prop))))

private theorem reduction_correct {k l : ℕ} (h : k ≤ l) (x : Deck l) :
    Cover.Frame.lowCoords (7^k) (binaryCoords l (deckAddress l x).val) =
      binaryCoords k (deckAddress k (deckReduction h x)).val := by
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) x
  exact Cover.Frame.lowCoords_correct h v.val.val

/-- A polynomial number of shared gates, uniform over every shallower level,
projects a depth-`l` tile to its actual lower quotient. -/
theorem deckReduction_frames :
    ∃ C e : ℕ, ∀ (l k : ℕ) (h : k ≤ l), ∃ f : Frame (Slots (width l)) (Slots (width k)),
      f.size ≤ C*(l+1)^e ∧ ∀ x : Deck l, f.eval (deckWires _ x) = deckWires _ (deckReduction h x) := by
  obtain ⟨p⟩ := reduce_poly
  let wt : TimeBound := 40*TimeBound.variable
  obtain ⟨C,e,hce⟩ := procedureFrames p wt
  let budget : TimeBound := 3*wt + .const C * TimeBound.variable^e
  obtain ⟨D,z,_,_,hb⟩ := budget.growth
  refine ⟨D,z,?_⟩
  intro l k h
  let W := 40*(l+1)
  let pre := codeWord (7^k).bits
  let prep := prependFrame (width l) W pre
  let run := programFrame p.program p.input p.output W (p.bound.eval W)
  have hw : width k ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width k)) : Slots W := (j.1.castLE hw,j.2)
  refine ⟨(run.subst prep).select pick, ?_, ?_⟩
  · have hs : run.size ≤ C*(l+1)^e := hce l
    have hh := hb (l+1) (by omega)
    simp only [budget,wt,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,TimeBound.eval_pow] at hh
    simpa only [Frame.select_size,Frame.subst_size] using
      (Nat.add_le_add (prependFrame_size (width l) W pre) hs).trans hh
  · intro x
    let X := (deckAddress l x).val
    let src : ModCoords := (⟨7^k,by positivity⟩,binaryCoords l X)
    obtain ⟨t,ht,he⟩ := p.correct src
    have hs : (code src).length+1 ≤ W := by
      change (pre ++ word l X).length+1 ≤ W
      have hx := word_length l X
      have hm := modulus_length k
      simp only [pre,List.length_append,codeWord_length,W,width] at hx ⊢
      omega
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by omega) (ht.trans (p.bound.monotone hs))
    have hpre := prependFrame_correct (width l) W pre (word l X) (word_length ..)
    funext i
    change ((run.subst prep).select pick).eval (padded (width l) (word l X)) i = _
    rw [Frame.select_eval,Frame.subst_eval,hpre]
    have heval := congrFun hv (pick i)
    change _ = padded W (code (Cover.Frame.lowCoords (7^k) (binaryCoords l X))) (pick i) at heval
    rw [reduction_correct h x] at heval
    exact heval

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryFrame
section
/-! # Compiling a shared verifier frame into a Boolean network

The residue index frame computes one validity flag and all binary exponent differences.
Translate its gate list once and expose the same live outputs to the field evaluator.
An OR gate costs four AND/NOT gates by De Morgan's law. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryFrame

open ExactQuantumFactoring (BooleanNetwork)
open ExactQuantumFactoring.BooleanNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open VPVNP.VerifierNetwork (Frame)

def gate {n : ℕ} : (g : Gate) → g.Bounded n → BooleanNetwork n 1
  | .const b, _ => constant b
  | .not j, h => (bit ⟨j,h⟩).bnot
  | .and j k, h => (bit ⟨j,h.1⟩).band (bit ⟨k,h.2⟩)
  | .or j k, h => (bit ⟨j,h.1⟩).bor (bit ⟨k,h.2⟩)

private theorem gate_eval {n : ℕ} (g : Gate) (h : g.Bounded n) (a : ℕ → Bool) :
    (gate g h).eval (fun i => a i) 0 = g.eval a := by
  cases g <;> simp [gate, Gate.eval]

private theorem gate_count {n : ℕ} (g : Gate) (h : g.Bounded n) :
    (gate g h).net.count ≤ 4 := by
  cases g <;> simp [gate]

def push {n : ℕ} (g : Gate) (h : g.Bounded n) : BooleanNetwork n (n+1) :=
  (select id).pair (gate g h)

private theorem push_eval {n : ℕ} (g : Gate) (h : g.Bounded n) (a : ℕ → Bool) :
    (push g h).eval (fun i => a i) = fun j : Fin (n+1) => Function.update a n (g.eval a) j := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · simp only [push, eval_pair, Fin.append_left, eval_select, Function.comp_apply, id_eq,
      Fin.val_castAdd]
    exact (Function.update_of_ne (Nat.ne_of_lt i.isLt) _ _).symm
  · have hk : k = 0 := Subsingleton.elim ..
    subst k
    simp only [push, eval_pair, Fin.append_right, gate_eval, Fin.val_natAdd, Fin.val_zero,
      Nat.add_zero, Function.update_self]

def gates (n : ℕ) : (gs : List Gate) → Ordered n gs →
    BooleanNetwork n (n + gs.length)
  | [], _ => select id
  | g :: gs, h =>
    let hs := (ordered_cons n g gs).mp h
    ((push g hs.1).comp (gates (n+1) gs hs.2)).rewire (Fin.cast (by simp; omega))

private theorem gates_eval (gs : List Gate) (n : ℕ) (h : Ordered n gs) (a : ℕ → Bool)
    (i : Fin (n+gs.length)) : (gates n gs h).eval (fun j => a j) i = run n gs a i := by
  induction gs generalizing n a with
  | nil => rfl
  | cons g gs ih =>
    simp only [gates, eval_rewire, Function.comp_apply, eval_comp, push_eval, run]
    exact ih _ _ _ _

private theorem gates_count (gs : List Gate) (n : ℕ) (h : Ordered n gs) :
    (gates n gs h).net.count ≤ 4*gs.length := by
  induction gs generalizing n with
  | nil => simp [gates]
  | cons g gs ih =>
    obtain ⟨hg,hs⟩ := (ordered_cons n g gs).mp h
    have := gate_count g hg
    have := ih (n+1) hs
    simp only [gates, count_rewire, count_comp, push, count_pair, count_select, zero_add,
      List.length_cons, Nat.mul_succ]
    omega

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- Compile a frame with named wires to one shared ordinal-indexed network. -/
def network (f : Frame σ τ) : BooleanNetwork (Fintype.card σ) (Fintype.card τ) :=
  (gates _ f.core.fragment.gates f.core.fragment.ordered).rewire f.core.wires

/-- The compiled network retains all named output values under the canonical wire numbering. -/
theorem network_eval (f : Frame σ τ) (x : σ → Bool) (i : τ) :
    (network f).eval (x ∘ (Fintype.equivFin σ).symm) (Fintype.equivFin τ i) = f.eval x i := by
  let a := inputEnv (x ∘ (Fintype.equivFin σ).symm)
  have hx : x ∘ (Fintype.equivFin σ).symm = fun i : Fin (Fintype.card σ) => a i := by
    funext j
    simp [a,inputEnv,j.isLt]
  unfold network
  rw [eval_rewire, Function.comp_apply, hx, gates_eval]
  rfl

/-- No gate is duplicated across frame outputs; at most four Boolean nodes suffice per gate. -/
theorem network_count (f : Frame σ τ) : (network f).net.count ≤ 4*f.size :=
  gates_count _ _ _

end ResidueEntryFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedChoiceMux
section
/-! # Reading dynamically selected words from finite candidate banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedChoiceMux

open VPVNP.VerifierNetwork (Expr)
open BinPackingGames.Foundations.Complexity.CookLevin

/-- A value selected by one common one-hot flag per candidate. -/
def read {σ : Type*} {m : ℕ} (flag value : Fin m → σ) : Expr σ :=
  StatementCircuit.Expr.disjoin ((List.finRange m).map fun j => .and (.input (flag j)) (.input (value j)))

theorem read_size {σ : Type*} {m : ℕ} (flag value : Fin m → σ) : (read flag value).size ≤ 4*m+1 := by
  apply (StatementCircuit.Expr.size_disjoin_le _ 3 ?_).trans_eq (by simp [Nat.mul_comm])
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  rfl

theorem read_eval {σ : Type*} {m : ℕ} (flag value : Fin m → σ) (x : σ → Bool)
    (j : Fin m) (h : ∀ i, x (flag i) = true ↔ i = j) : (read flag value).eval x = x (value j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [read,StatementCircuit.Expr.eval_disjoin_true,List.mem_map,List.mem_finRange,true_and,
    exists_exists_eq_and,StatementCircuit.Expr.eval,Bool.and_eq_true,h,exists_eq_left]

end PackedChoiceMux

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryFrameEncoding
section
/-! # A single shared Boolean gate table for a geometry frame

The named outputs of a frame consist of words and a validity flag. The Cook–Levin
compiler emits its AND/NOT table from the frame's gate list. Selecting another
output changes only a reference. Primary inputs may be identified or pinned to
either Boolean constant.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryFrameEncoding

open VPVNP VerifierNetwork

variable {σ τ : Type*} {o w : ℕ}

/-- Output words, indexed by word and bit, together with the validity flag. -/
abbrev Outputs (o w : ℕ) := (Fin o × Fin w) ⊕ Unit

/-- One AND/NOT program and references to all outputs of its geometry frame. -/
structure Table (σ : Type*) (o w : ℕ) where
  /-- Number of shared AND/NOT gates. -/
  size : ℕ
  /-- Ordered program containing the gates. -/
  program : BooleanTranscript.Program σ size
  /-- Reference to the validity flag. -/
  valid : Ref Bool σ size
  /-- References to the bits of all output words, in frame order. -/
  bit : Fin o → Fin w → Ref Bool σ size

/-- The scalar circuit used by the RAM's gate-table reader. -/
def Table.circuit (t : Table σ o w) : BooleanTranscript.Circuit σ t.size :=
  ⟨t.program, t.valid⟩

variable [Fintype σ]

noncomputable def selected (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool)
    (i : Outputs o w) : BooleanTranscript.Circuit τ (f.circuitSize i) :=
  CookCircuit.toTranscriptWith (f.core.toCircuit (Fintype.equivFin _ i))
    (pins ∘ (Fintype.equivFin σ).symm)

private theorem selected_eval (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool)
    (i : Outputs o w) (x : τ → Bool) :
    (selected f pins i).eval x = f.eval (fun j => (pins j).elim x id) i :=
  CookCircuit.toTranscriptWith_eval _ _ _

private theorem cast_program {k l : ℕ} (h : k = l)
    (p : BooleanTranscript.Program τ k) (r s : Ref Bool τ k) :
    ((h ▸ (⟨p, r⟩ : BooleanTranscript.Circuit τ k) : BooleanTranscript.Circuit τ l).program) =
    ((h ▸ (⟨p, s⟩ : BooleanTranscript.Circuit τ k) : BooleanTranscript.Circuit τ l).program) := by
  cases h
  rfl

private theorem selected_program (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool)
    (i j : Outputs o w) : (selected f pins i).program = (selected f pins j).program := by
  unfold selected CookCircuit.toTranscriptWith
  apply cast_program

/-- Compile the gate list once and select all live outputs. The same primary input
can occur at several pins, and a pin can instead be a fixed constant. -/
noncomputable def compile (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) : Table τ o w where
  size := f.circuitSize (.inr ())
  program := (selected f pins (.inr ())).program
  valid := (selected f pins (.inr ())).output
  bit i j := (selected f pins (.inl (i, j))).output

/-- Translating all outputs together costs at most four gates per source gate. -/
theorem size_le (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) :
    (compile f pins).size ≤ 4 * f.size := f.circuitSize_le _

/-- The selected validity reference evaluates to the flag of the original frame. -/
theorem valid_eval (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) (x : τ → Bool) :
    (compile f pins).valid.read id x ((compile f pins).program.run x) =
      f.eval (fun j => (pins j).elim x id) (.inr ()) := selected_eval f pins _ x

/-- Every bit reference reads its corresponding frame output from the same run. -/
theorem bit_eval (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) (i : Fin o) (j : Fin w)
    (x : τ → Bool) :
    ((compile f pins).bit i j).read id x ((compile f pins).program.run x) =
      f.eval (fun a => (pins a).elim x id) (.inl (i, j)) := by
  change (selected f pins (.inl (i, j))).output.read id x
      ((selected f pins (.inr ())).program.run x) = _
  rw [selected_program f pins (.inr ()) (.inl (i, j))]
  exact selected_eval f pins _ x

end GeometryFrameEncoding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingRankAdder
section
/-!
# Adding a fixed table entry to a binary rank

The include-or-exclude ranking table has fixed integer entries. Each output bit of
addition by such a constant has a formula of linear size in its position. The ripple
carry through a constant bit uses either a single AND or a single OR.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.StateIndex

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {σ : Type*}

/-- Carry from all lower-order positions in a binary addition by the constant `a`. -/
def carryExpr (wire : ℕ → Expr σ) (a : ℕ) : ℕ → Expr σ
  | 0 => .const false
  | j+1 => if a.testBit j then .or (wire j) (carryExpr wire a j)
           else .and (wire j) (carryExpr wire a j)

/-- Output bit `j` after adding the fixed natural number `a`. -/
def addConstBit (wire : ℕ → Expr σ) (a j : ℕ) : Expr σ :=
  let c := carryExpr wire a j
  let v := Expr.mux (wire j) (.not c) c
  if a.testBit j then .not v else v

private theorem carryExpr_eval (wire : ℕ → Expr σ) (input : σ → Bool) (a x w j : ℕ) (hj : j ≤ w)
    (h : ∀ i < j, (wire i).eval input = x.testBit i) :
    (carryExpr wire a j).eval input = BitVec.carry j (BitVec.ofNat w x) (BitVec.ofNat w a) false := by
  induction j with
  | zero => simp [carryExpr, Expr.eval]
  | succ j ih =>
    have hjw : j < w := by omega
    have prev := ih (by omega) (fun i hi => h i (by omega))
    rw [BitVec.carry_succ]
    simp only [BitVec.getLsbD_ofNat, hjw, decide_true, Bool.true_and]
    cases ha : a.testBit j <;> cases hx : x.testBit j <;>
      simp [carryExpr, ha, Expr.eval, h j (by omega), hx, prev, Bool.atLeastTwo]

/-- The formula computes the requested bit of the ordinary natural-number sum. -/
theorem addConstBit_eval (wire : ℕ → Expr σ) (input : σ → Bool) (a x j : ℕ)
    (h : ∀ i ≤ j, (wire i).eval input = x.testBit i) :
    (addConstBit wire a j).eval input = (a+x).testBit j := by
  let w := j+1
  have hj : j < w := by dsimp [w]; omega
  have hc := carryExpr_eval wire input a x w j hj.le (fun i hi => h i hi.le)
  have hsum := BitVec.getLsbD_add hj (BitVec.ofNat w x) (BitVec.ofNat w a)
  rw [BitVec.ofNat_add_ofNat, Nat.add_comm x a] at hsum
  simp only [BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and] at hsum
  rw [hsum, ← hc]
  cases ha : a.testBit j <;> cases hx : x.testBit j <;>
    simp [addConstBit, ha, hx, Expr.eval, h j le_rfl]

private theorem carryExpr_size (wire : ℕ → Expr σ) (a j : ℕ) (h : ∀ i, (wire i).size ≤ 1) :
    (carryExpr wire a j).size ≤ 2*j+1 := by
  induction j with
  | zero => simp [carryExpr, Expr.size]
  | succ j ih =>
    have := h j
    cases ha : a.testBit j <;> simp only [carryExpr, ha, Bool.false_eq_true, ↓reduceIte, Expr.size] <;> omega

/-- At most four formula nodes per lower bit and ten further nodes for the selected bit. -/
theorem addConstBit_size (wire : ℕ → Expr σ) (a j : ℕ) (h : ∀ i, (wire i).size ≤ 1) :
    (addConstBit wire a j).size ≤ 4*j+10 := by
  have hc := carryExpr_size wire a j h
  have hw := h j
  cases ha : a.testBit j <;>
    simp only [addConstBit, ha, Bool.false_eq_true, ↓reduceIte, Expr.mux, Expr.size] <;> omega

end Crossing.StateIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingSignedLookup
section
/-!
# Boolean circuits for integer multiplicities on fermion paths

A local choice of a derivative and a mode specifies a binomial coefficient with a sign.
Its magnitude can be large even when the set of coefficient addresses is polynomial.
We compare a guessed binary integer against the selected magnitude, using a formula of
linear size in its bit width for each address. Summing the two signed outputs over the
guesses recovers the integer exactly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.Lookup

open VPVNP.VerifierNetwork (Frame)
open VPVNP.Compression (bitWordFinEquiv)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped BigOperators

/-- Most-significant-bit-first numbering of a Boolean guess. -/
def number (b : ℕ) : (Fin b → Bool) ≃ Fin (2^b) :=
  ((Equiv.refl (Fin b)).arrowCongr finTwoEquiv.symm).trans (bitWordFinEquiv b)

private theorem number_succ (b : ℕ) (x : Fin (b+1) → Bool) :
    (number (b+1) x).val = (number b (Fin.tail x)).val + 2^b * (x 0).toNat := by
  have h (y : Bool) : (finTwoEquiv.symm y).val = y.toNat := by cases y <;> rfl
  exact (VPVNP.Compression.bitWordFinEquiv_val b (fun i => finTwoEquiv.symm (x i))).trans
    (congrArg (fun d => (number b (Fin.tail x)).val + 2^b*d) (h (x 0)))

/-- Compare the given guess wires with a fixed natural-number threshold. -/
def less {σ : Type*} : (b : ℕ) → (Fin b → σ) → ℕ → Expr σ
  | 0, _, n => .const (decide (0 < n))
  | b+1, g, n =>
    if n ≤ 2^b then .and (.not (.input (g 0))) (less b (Fin.tail g) n)
    else .or (.not (.input (g 0))) (less b (Fin.tail g) (n - 2^b))

/-- Semantic correctness of the binary comparison, including the top cutoff `2^b`. -/
theorem less_eval {σ : Type*} (b : ℕ) (g : Fin b → σ) (n : ℕ) (x : σ → Bool) :
    (less b g n).eval x = decide ((number b (x ∘ g)).val < n) := by
  induction b generalizing n with
  | zero => rfl
  | succ b ih =>
    rw [less, number_succ]
    have ht : (number b (x ∘ Fin.tail g)).val < 2^b := (number b _).isLt
    change _ = decide ((number b (x ∘ Fin.tail g)).val + 2^b * (x (g 0)).toNat < n)
    split_ifs with hn <;> cases hx : x (g 0) <;>
      simp only [Expr.eval, hx, ih, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.true_or, Bool.false_or, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one,
        Nat.add_zero] <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

/-- The comparator uses at most three expression nodes per guessed bit. -/
theorem less_size {σ : Type*} (b : ℕ) (g : Fin b → σ) (n : ℕ) : (less b g n).size ≤ 3*b + 1 := by
  induction b generalizing n with
  | zero => simp [less, Expr.size]
  | succ b ih =>
    rw [less]
    have hn := ih (Fin.tail g) n
    have hs := ih (Fin.tail g) (n-2^b)
    split_ifs <;> simp only [Expr.size] <;> omega

variable {I σ : Type*} [Fintype I]

def hasSign (v : ℤ) (neg : Bool) : Prop := if neg then v < 0 else 0 < v

instance (v : ℤ) (neg : Bool) : Decidable (hasSign v neg) := by unfold hasSign; infer_instance

/-- Positive or negative accepting output of an integer table with one selected address. -/
noncomputable def entry (z : I → ℤ) (sel : I → Expr σ) (b : ℕ) (g : Fin b → σ) (neg : Bool) : Expr σ :=
  Expr.disjoin (Finset.univ.toList.map fun i =>
    if hasSign (z i) neg then .and (sel i) (less b g (z i).natAbs) else .const false)

/-- The chosen integer contributes its requested sign exactly below its magnitude. -/
theorem entry_eval [DecidableEq I] (z : I → ℤ) (sel : I → Expr σ) (b : ℕ) (g : Fin b → σ)
    (x : σ → Bool) (i : I) (hx : ∀ j, (sel j).eval x = decide (i = j)) (neg : Bool) :
    (entry z sel b g neg).eval x = decide ((if neg then z i < 0 else 0 < z i) ∧
      (number b (x ∘ g)).val < (z i).natAbs) := by
  change _ = decide (hasSign (z i) neg ∧ (number b (x ∘ g)).val < (z i).natAbs)
  apply Bool.eq_iff_iff.mpr
  simp only [entry, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hj⟩
    split_ifs at hj with h
    · rw [Expr.eval, hx, less_eval, Bool.and_eq_true] at hj
      obtain ⟨hj, hm⟩ := hj
      obtain rfl := of_decide_eq_true hj
      exact ⟨h, of_decide_eq_true hm⟩
    · contradiction
  · rintro ⟨hz, hn⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    rw [ite_eq_left hz, Expr.eval, hx, less_eval]
    simp [hn]

/-- The table circuit has polynomial size in its address count, selector size and bit width. -/
theorem entry_size (z : I → ℤ) (sel : I → Expr σ) (b : ℕ) (g : Fin b → σ) (neg : Bool) (a : ℕ)
    (hs : ∀ i, (sel i).size ≤ a) :
    (entry z sel b g neg).size ≤ Fintype.card I * (a + 3*b + 3) + 1 := by
  unfold entry
  apply (Expr.size_disjoin_le _ (a+3*b+2) ?_).trans
  · simp [Nat.add_assoc]
  · intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    split_ifs <;> simp only [Expr.size] <;> have := hs i <;> have := less_size b g (z i).natAbs <;> omega

/-- The standalone lookup gate block with Boolean outputs for each sign. -/
noncomputable def frame (z : I → ℤ) (b : ℕ) : Frame (I ⊕ Fin b) Bool :=
  (Frame.initial id).step (entry z (fun i => .input (.inl i)) b Sum.inr)

/-- Number of gates of the signed lookup block. -/
theorem frame_size (z : I → ℤ) (b : ℕ) : (frame z b).size ≤ 2 * (Fintype.card I * (1+3*b+3) + 1) := by
  simpa only [frame, Frame.initial_size, Nat.zero_add, Fintype.card_bool] using
    Frame.step_size_le (Frame.initial id) (entry z (fun i => Expr.input (Sum.inl i)) b Sum.inr) _
      (fun neg => entry_size z _ b _ neg 1 (fun _ => le_rfl))

private theorem sign_difference (v : ℤ) (r : ℕ) :
    ((decide (0 < v ∧ r < v.natAbs)).toNat : ℤ) - (decide (v < 0 ∧ r < v.natAbs)).toNat =
      signedGuess v r := by
  by_cases hr : r < v.natAbs
  · rcases lt_trichotomy v 0 with hv | rfl | hv
    · simp [hr, hv, hv.not_gt, signedGuess, Int.sign_eq_neg_one_of_neg]
    · simp [signedGuess]
    · simp [hr, hv, hv.not_gt, signedGuess, Int.sign_eq_one_of_pos]
  · simp [hr, signedGuess]

/-- Recover the exact integer entry by summing signed acceptances over all bit assignments. -/
theorem frame_sum [DecidableEq I] (z : I → ℤ) (b : ℕ) (i : I) (hb : (z i).natAbs ≤ 2^b) :
    ∑ x : Fin b → Bool,
      ((((frame z b).eval (Sum.elim (fun j => decide (i = j)) x) false).toNat : ℤ) -
        ((frame z b).eval (Sum.elim (fun j => decide (i = j)) x) true).toNat) = z i := by
  have he (x : Fin b → Bool) (neg : Bool) := entry_eval z (fun j => Expr.input (Sum.inl j)) b
    Sum.inr (Sum.elim (fun j => decide (i = j)) x) i (fun _ => rfl) neg
  change _ = z i
  calc
    _ = ∑ x : Fin b → Bool, signedGuess (z i) (number b x).val := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [frame, Frame.step_eval]
      have hi : (Frame.initial (id : I ⊕ Fin b → I ⊕ Fin b)).eval (Sum.elim (fun j => decide (i = j)) x) =
          Sum.elim (fun j => decide (i = j)) x := funext (fun j => Frame.initial_eval _ _ j)
      rw [hi, he x false, he x true]
      exact sign_difference (z i) (number b x).val
    _ = ∑ k : Fin (2^b), signedGuess (z i) k.val := (number b).sum_comp (fun k => signedGuess (z i) k.val)
    _ = z i := by rw [Fin.sum_univ_eq_sum_range, sum_signedGuess hb]

end Crossing.Signed.Lookup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingMaskCounter
section
/-!
# Counting the occupied fermion modes in Boolean circuits

Each layer reads one occupancy bit. A one-hot counter either stays in place or shifts by a
fixed nonnegative weight. This computes the doubled energy used in the shift test and the
occupation parities used in the signs, with one circuit for all possible occupation masks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.MaskCounter

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped BigOperators

/-- The occupancy bits for a Fock space matrix index. -/
def mask {L : ℕ} (A : Index L) (i : Fin L) : Bool := decide (i.val ∈ A.val)

/-- The natural-number total of the weights at the set occupancy bits. -/
def total {L : ℕ} (w : Fin L → ℕ) (x : Fin L → Bool) : ℕ := ∑ i, if x i then w i else 0

abbrev Ports (L B : ℕ) := Fin L ⊕ Fin (B+1)

private def partialTotal {L : ℕ} (w : Fin L → ℕ) (x : Fin L → Bool) (t : ℕ) :=
  ∑ i ∈ Finset.range t, if h : i < L then if x ⟨i,h⟩ then w ⟨i,h⟩ else 0 else 0

def initial {L B : ℕ} : Ports L B → Expr (Fin L)
  | .inl i => .input i
  | .inr j => .const (decide (0 = j.val))

def layer {L B : ℕ} (w : Fin L → ℕ) (t : ℕ) : Ports L B → Expr (Ports L B)
  | .inl i => .input (.inl i)
  | .inr j =>
    if h : t < L then
      let a := w ⟨t,h⟩
      let prev := if a ≤ j.val then .input (.inr ⟨j.val-a, by omega⟩) else .const false
      Expr.mux (.input (.inl ⟨t,h⟩)) prev (.input (.inr j))
    else .input (.inr j)

noncomputable def scan {L : ℕ} (B : ℕ) (w : Fin L → ℕ) (t : ℕ) : Frame (Fin L) (Ports L B) :=
  ((Frame.initial id).step initial).steps (layer w) t

private theorem scan_eval {L : ℕ} (B : ℕ) (w : Fin L → ℕ) (t : ℕ) (x : Fin L → Bool) :
    (∀ i, (scan B w t).eval x (.inl i) = x i) ∧
    ∀ j, (scan B w t).eval x (.inr j) = decide (partialTotal w x t = j.val) := by
  induction t with
  | zero =>
    constructor
    · intro i; simp [scan, initial, Expr.eval]
    · intro j; simp [scan, partialTotal, initial, Expr.eval]; rfl
  | succ t ih =>
    have hs : scan B w (t+1) = (scan B w t).step (layer w t) := rfl
    constructor
    · intro i
      simpa [hs, layer, Expr.eval] using ih.1 i
    · intro j
      rw [hs, Frame.step_eval]
      have hp : partialTotal w x (t+1) = partialTotal w x t +
        (if h : t < L then if x ⟨t,h⟩ then w ⟨t,h⟩ else 0 else 0) := Finset.sum_range_succ _ _
      rw [hp]
      by_cases ht : t < L
      · cases hx : x ⟨t,ht⟩ <;> simp [layer, ht, hx, Expr.eval, ih.1, ih.2]
        split_ifs with h <;> simp only [Expr.eval, ih.2] <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
      · simp [layer, ht, Expr.eval, ih.2]

/-- One-hot weighted sum up to a specified output bound. -/
noncomputable def counters {L : ℕ} (B : ℕ) (w : Fin L → ℕ) : Frame (Fin L) (Fin (B+1)) :=
  (scan B w L).select Sum.inr

/-- Every output tests the claimed value of the weighted sum. -/
theorem counters_eval {L : ℕ} (B : ℕ) (w : Fin L → ℕ) (x : Fin L → Bool) (j : Fin (B+1)) :
    (counters B w).eval x j = decide (total w x = j.val) := by
  rw [counters, Frame.select_eval, (scan_eval B w L x).2]
  exact congrArg (fun v => decide (v = j.val)) (Finset.sum_fin_eq_sum_range (fun i => if x i then w i else 0)).symm

/-- Polynomial gate bound for a scan. -/
theorem counters_size {L : ℕ} (B : ℕ) (w : Fin L → ℕ) :
    (counters B w).size ≤ (L+B+1) + L*((L+B+1)*8) := by
  let first : Frame (Fin L) (Ports L B) := (Frame.initial id).step initial
  have hi : first.size ≤ L+B+1 := by
    have h := Frame.step_size_le (Frame.initial id) (initial (L := L) (B := B)) 1
      (by rintro (i|i) <;> rfl)
    simpa [first, Ports, Nat.add_assoc] using h
  have hs := Frame.steps_size_le first (layer w) L 8 (by
    intro t ht p
    cases p with
    | inl i => change 1 ≤ 8; decide
    | inr j =>
      by_cases hj : w ⟨t,ht⟩ ≤ j.val <;> simp [layer, ht, hj, Expr.mux, Expr.size])
  simp only [Ports, Fintype.card_sum, Fintype.card_fin, ← Nat.add_assoc] at hs
  exact hs.trans (Nat.add_le_add_right hi _)

/-- The weighted counter computes a sum over the actual occupied modes. -/
theorem total_index {L : ℕ} (w : ℕ → ℕ) (A : Index L) :
    total (fun i : Fin L => w i) (mask A) = ∑ i ∈ A.val, w i := by
  rw [total, Finset.sum_fin_eq_sum_range]
  have he : A.val = (Finset.range L).filter (· ∈ A.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) h), h⟩, And.right⟩
  conv_rhs => rw [he, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi, mask]

/-- The one-hot doubled-energy circuit for a mask of `L` modes. -/
noncomputable def energy (L : ℕ) : Frame (Fin L) (Fin (L*(2*L+1)+1)) :=
  counters _ fun i => 2*i.val+1

/-- The natural-valued energy used by the integral field modes. -/
theorem energy_eval {L : ℕ} (A : Index L) (j : Fin (L*(2*L+1)+1)) :
    (energy L).eval (mask A) j = decide (doubledEnergy A.val = j.val) := by
  rw [energy, counters_eval, total_index (fun i => 2*i+1)]
  rfl

/-- Parity of the selected occupied modes, used for insertion and deletion signs. -/
noncomputable def parity {L : ℕ} (pick : Fin L → Bool) : Frame (Fin L) Unit :=
  (counters L (fun i => (pick i).toNat)).step (fun _ =>
    Expr.disjoin (Finset.univ.toList.map fun j : Fin (L+1) => if j.val % 2 = 1 then .input j else .const false))

/-- The selected population fits in the `L + 1` counter cells. -/
private theorem population_bound {L : ℕ} (pick x : Fin L → Bool) :
    total (fun i => (pick i).toNat) x ≤ L := by
  have h : ∀ i : Fin L, (if x i then (pick i).toNat else 0) ≤ 1 := fun i => by cases x i <;> cases pick i <;> decide
  calc
    _ ≤ ∑ _ : Fin L, 1 := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- The parity circuit outputs the oddness of the selected population. -/
theorem parity_eval {L : ℕ} (pick x : Fin L → Bool) :
    (parity pick).eval x () = decide (total (fun i => (pick i).toNat) x % 2 = 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [parity, Frame.step_eval, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨j,rfl⟩, hj⟩
    split_ifs at hj with h
    · rw [Expr.eval, counters_eval, decide_eq_true_eq] at hj
      rw [hj, h]
    · contradiction
  · intro h
    let j : Fin (L+1) := ⟨_, Nat.lt_succ_of_le (population_bound pick x)⟩
    refine ⟨_, ⟨j,rfl⟩, ?_⟩
    rw [ite_eq_left (show j.val % 2 = 1 from h), Expr.eval, counters_eval]
    simp [j]

/-- Oddness of an arbitrary predicate restricted to the actual source state. -/
theorem parity_eval_index {L : ℕ} (pick : ℕ → Bool) (A : Index L) :
    (parity (fun i : Fin L => pick i)).eval (mask A) () =
      decide ((A.val.filter (fun i => pick i)).card % 2 = 1) := by
  rw [parity_eval, total_index (fun i => (pick i).toNat), Finset.card_filter]
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  cases pick i <;> rfl

/-- Polynomial gate bound for all parity tests. -/
theorem parity_size {L : ℕ} (pick : Fin L → Bool) :
    (parity pick).size ≤ (L+L+1) + L*((L+L+1)*8) + (L+1)*2+1 := by
  have hs := Frame.step_size_le (counters L (fun i => (pick i).toNat)) (ρ := Unit)
    (fun _ => Expr.disjoin (Finset.univ.toList.map fun j : Fin (L+1) => if j.val % 2 = 1 then .input j else .const false))
    ((L+1)*2+1) (by
      intro _
      apply (Expr.size_disjoin_le _ 1 ?_).trans
      · simp
      · intro e he
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
        split_ifs <;> rfl)
  simp only [Fintype.card_unit, one_mul] at hs
  exact hs.trans (by have := counters_size L (fun i => (pick i).toNat); omega)

end Crossing.Signed.MaskCounter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionVerifierAPI
section
/-!
# Local input format for the signed crossing verifier

The two signed output flags contribute their difference. The query ports
consist of a one-hot terminal index, a one-hot padded mode, and occupation
masks of the old and new states. Only the private block is summed locally.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP.VerifierNetwork

/-- The physical query bits of one crossing table. -/
abbrev Query (q H E : ℕ) := Fin q ⊕ Fin (2*H) ⊕ Fin E ⊕ Fin (E+H)

/-- One-hot terminal/mode indicators and the masks on the adjacent state cuts. -/
def queryBits {q H E : ℕ} (x : Fin q) (j : Fin (2*H)) (old : EnergyState E)
    (next : EnergyState (E+H)) : Query q H E → Bool :=
  Sum.elim (fun t => decide (t=x)) (Sum.elim (fun r => decide (r=j))
    (Sum.elim (fun i => decide (i.val ∈ old.val)) (fun i => decide (i.val ∈ next.val))))

/-- Positive paths count once and negative paths count with the opposite sign. -/
def signValue (o : Bool → Bool) : ℤ := (o false).toNat - ((o true).toNat : ℤ)

/-- A verified local signed crossing circuit, including zeroes on all unused mode codes. -/
structure Checker {q H : ℕ} (w : WireStates H q) (E : ℕ) (reverse left : Bool) where
  /-- Number of private witness bits for the local path. -/
  guesses : ℕ
  /-- Two signed output flags on query and private witness bits. -/
  frame : Frame (Query q H E ⊕ Fin guesses) Bool
  /-- The path sum computes the padded integer coefficient of the specified orientation. -/
  correct : ∀ (x : Fin q) (j : Fin (2*H)) (old : EnergyState E) (next : EnergyState (E+H)),
    (∑ a : Fin guesses → Bool, signValue (frame.eval (Sum.elim (queryBits x j old next) a))) =
    if h : j.val < w.weight then w.factors E reverse left (⟨j.val,h⟩,next) x old else 0

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFrameCNF
section
/-! # Weighted CNF transcripts for multi-output crossing verifiers

A single gate table computes both the acceptance test and the output flags. For each
weighted occurrence a fresh copy bit is linked to its output reference. This permits
distinct projection weights even for repeated references. The unique transcript of
an accepted input contributes exactly its product of flagged variables and scalars.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FrameCNF

open VPVNP HardnessCNF TranscriptCNF MvPolynomial VerifierNetwork
open scoped Classical

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {g : ℕ}

abbrev Slots (σ τ : Type*) (g : ℕ) := Bool ⊕ σ ⊕ Fin g ⊕ τ
abbrev width (σ τ : Type*) [Fintype σ] [Fintype τ] (g : ℕ) := Fintype.card (Slots σ τ g)
noncomputable abbrev slots := Fintype.equivFin (Slots σ τ g)
noncomputable abbrev cSlot (b : Bool) : Fin (width σ τ g) := slots (.inl b)
noncomputable abbrev iSlot (j : σ) : Fin (width σ τ g) := slots (.inr (.inl j))
noncomputable abbrev gSlot (j : Fin g) : Fin (width σ τ g) := slots (.inr (.inr (.inl j)))
noncomputable abbrev oSlot (j : τ) : Fin (width σ τ g) := slots (.inr (.inr (.inr j)))
noncomputable abbrev addr (r : Ref Bool σ g) : Fin (width σ τ g) :=
  address cSlot iSlot gSlot r

noncomputable def formula (p : BooleanTranscript.Program σ g) (ok : Ref Bool σ g)
    (out : τ → Ref Bool σ g) : CNF (width σ τ g) :=
  [[(cSlot false, false)], [(cSlot true, true)], [(addr ok, true)]] ++
    programClauses cSlot iSlot p gSlot ++
    meetCNF (fun j => matchClauses (oSlot j) (fun _ : Unit => addr (out j)) (fun _ => true))

noncomputable def copyWeights {R V : Type*} [One R] (w : Projection R τ V) :
    Projection R (Fin (width σ τ g)) V := fun i => match slots.symm i with
  | .inr (.inr (.inr j)) => w j
  | _ => .inr 1

private noncomputable def fill (p : BooleanTranscript.Program σ g) (out : τ → Ref Bool σ g)
    (x : σ → Bool) : Fin (width σ τ g) → Bool := fun i => match slots.symm i with
  | .inl b => b
  | .inr (.inl j) => x j
  | .inr (.inr (.inl j)) => p.run x j
  | .inr (.inr (.inr j)) => (out j).read id x (p.run x)

private theorem satisfied (p : BooleanTranscript.Program σ g) (ok : Ref Bool σ g)
    (out : τ → Ref Bool σ g) (z : Fin (width σ τ g) → Bool) :
    Satisfies (formula p ok out) z ↔
      z = fill p out (z ∘ iSlot) ∧ ok.read id (z ∘ iSlot) (p.run (z ∘ iSlot)) = true := by
  have core : Satisfies (formula p ok out) z ↔
      ((z (cSlot false) = false ∧ z (cSlot true) = true ∧ z (addr ok) = true) ∧
        Satisfies (programClauses cSlot iSlot p gSlot) z) ∧
        ∀ j, z (oSlot j) = z (addr (out j)) := by
    have pins : Satisfies [[(cSlot false, false)], [(cSlot true, true)], [(addr ok, true)]] z ↔
        z (cSlot false) = false ∧ z (cSlot true) = true ∧ z (addr ok) = true := by
      simp [Satisfies]
    have link (j : τ) : Satisfies (matchClauses (oSlot j)
        (fun _ : Unit => addr (out j)) (fun _ => true)) z ↔ z (oSlot j) = z (addr (out j)) := by
      rw [satisfies_matchClauses]
      simp only [forall_const]
      exact Bool.eq_iff_iff.symm
    simp only [formula, satisfies_append, pins, satisfies_meetCNF, link]
  rw [core]
  constructor
  · rintro ⟨⟨⟨hc0, hc1, hok⟩, hgate⟩, hout⟩
    have hc : ∀ b, z (cSlot b) = b := by intro b; cases b <;> assumption
    have hg := (satisfies_programClauses cSlot iSlot p gSlot z hc).mp hgate
    have readAddr (r : Ref Bool σ g) : z (addr r) = r.read id (z ∘ iSlot) (p.run (z ∘ iSlot)) := by
      rw [addr, address_read _ _ _ _ hc, hg]
    refine ⟨?_, (readAddr ok).symm.trans hok⟩
    funext i
    obtain ⟨j, rfl⟩ := slots.surjective i
    rcases j with b | x | v | o
    · simpa only [fill, Equiv.symm_apply_apply] using hc b
    · simp [fill]
    · simpa only [fill, Equiv.symm_apply_apply, Function.comp_apply] using congrFun hg v
    · simpa only [fill, Equiv.symm_apply_apply] using (hout o).trans (readAddr _)
  · rintro ⟨hz, hok⟩
    have val (j : Slots σ τ g) := congrFun hz (slots j)
    have hc (b : Bool) : z (cSlot b) = b := by simpa [fill] using val (.inl b)
    have hg : z ∘ gSlot = p.run (z ∘ iSlot) := by
      funext i
      simpa [fill, Function.comp_def] using val (.inr (.inr (.inl i)))
    have readAddr (r : Ref Bool σ g) : z (addr r) = r.read id (z ∘ iSlot) (p.run (z ∘ iSlot)) := by
      rw [addr, address_read _ _ _ _ hc, hg]
    refine ⟨⟨⟨hc false, hc true, (readAddr ok).trans hok⟩,
      (satisfies_programClauses cSlot iSlot p gSlot z hc).mpr hg⟩, fun j => ?_⟩
    rw [readAddr]
    simpa [fill] using val (.inr (.inr (.inr j)))

private theorem product_fill {R V : Type*} [CommRing R] (p : BooleanTranscript.Program σ g)
    (out : τ → Ref Bool σ g) (w : Projection R τ V) (x : σ → Bool) :
    (∏ i, if fill p out x i then (copyWeights w i).elim X C else 1) =
      ∏ j, if (out j).read id x (p.run x) then (w j).elim X C else 1 := by
  rw [← slots.prod_comp]
  simp [fill, copyWeights, Slots, Fintype.prod_sum_type]

theorem weighted (p : BooleanTranscript.Program σ g) (ok : Ref Bool σ g)
    (out : τ → Ref Bool σ g) {R V : Type*} [CommRing R] (w : Projection R τ V) :
    weightedCNF (formula p ok out) (fun i => (copyWeights w i).elim X C) =
      ∑ x : σ → Bool, if ok.read id x (p.run x) then
        ∏ j, if (out j).read id x (p.run x) then (w j).elim X C else 1 else 0 := by
  classical
  have inputs (x : σ → Bool) : fill p out x ∘ iSlot = x := by funext j; simp [fill]
  have hinj : Function.Injective (fill p out) := by
    intro x y he
    simpa only [inputs] using congrArg (fun z => z ∘ iSlot) he
  rw [weightedCNF, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fill p out))),
    Finset.sum_image hinj.injOn]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [satisfied, inputs]
    simp [product_fill]
  · intro z _ hmiss
    have h : ¬ Satisfies (formula p ok out) z := by
      intro hz
      exact hmiss (Finset.mem_image.mpr ⟨z ∘ iSlot, Finset.mem_univ _, ((satisfied ..).mp hz).1.symm⟩)
    simp [h]

private theorem same_cast_program {σ : Type*} {n m : ℕ} (h : n=m)
    (p : BooleanTranscript.Program σ n) (r s : Ref Bool σ n) :
    ((h ▸ (⟨p,r⟩ : BooleanTranscript.Circuit σ n) : BooleanTranscript.Circuit σ m).program) =
    ((h ▸ (⟨p,s⟩ : BooleanTranscript.Circuit σ n) : BooleanTranscript.Circuit σ m).program) := by
  cases h
  rfl

private theorem common_program {O : Type*} [Fintype O] (f : Frame σ O) (i j : O) :
    (f.circuit i).program = (f.circuit j).program := by
  unfold Frame.circuit CookCircuit.toTranscriptWith
  apply same_cast_program

/-- Weighted flags on one shared Boolean frame have a parsimonious weighted CNF
with linear width and literal count. Input references and output references can repeat. -/
theorem exists_weightedCNF {O R V : Type*} [Fintype O] [CommRing R] (f : Frame σ O)
    (accept : O) (outputs : τ → O) (w : Projection R τ V) :
    ∃ k ≤ 2 + Fintype.card σ + 4 * f.size + Fintype.card τ,
      ∃ c : CNF k, literalCount c ≤ 3 + 28 * f.size + 4 * Fintype.card τ ∧
      ∃ a : Projection R (Fin k) V,
        weightedCNF c (fun i => (a i).elim X C) =
          ∑ x : σ → Bool, if f.eval x accept then
            ∏ j, if f.eval x (outputs j) then (w j).elim X C else 1 else 0 := by
  let p := (f.circuit accept).program
  let ok := (f.circuit accept).output
  let out (j : τ) : Ref Bool σ (f.circuitSize accept) := (f.circuit (outputs j)).output
  have hsize := f.circuitSize_le accept
  refine ⟨width σ τ (f.circuitSize accept), ?_, formula p ok out, ?_, copyWeights w, ?_⟩
  · simp only [width, Slots, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
    omega
  · have hg := literalCount_programClauses_le cSlot iSlot p (gSlot (τ := τ))
    have hl := literalCount_meetCNF_const
      (fun j => matchClauses (oSlot j) (fun _ : Unit => addr (out j)) (fun _ => true)) 4
      (fun _ => by simp [literalCount_matchClauses])
    unfold formula
    rw [literalCount_append, literalCount_append, hl]
    have hpin : literalCount [[(cSlot false, false)], [(cSlot true, true)],
        [(addr (τ := τ) ok, true)]] = 3 := rfl
    rw [hpin]
    omega
  · rw [weighted]
    have hok (x : σ → Bool) : ok.read id x (p.run x) = f.eval x accept :=
      f.circuit_eval accept x
    have hout (j : τ) (x : σ → Bool) : (out j).read id x (p.run x) = f.eval x (outputs j) := by
      rw [show p = (f.circuit (outputs j)).program from common_program f _ _]
      exact f.circuit_eval (outputs j) x
    simp only [hok, hout]

end Crossing.FrameCNF

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFrameProjection
section
/-! # Specializing the universal signed family to a weighted Boolean frame

The frame arities and number of gates bound its literal CNF linearly. The literal
query compiler then gives one fixed polynomial length bound, and padding supplies
the projection at every greater length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP HardnessCNF MvPolynomial VerifierNetwork
open scoped Classical

private theorem weightedLength_le (B k L : ℕ) (hk : k ≤ 2 + 6*B) (hL : L ≤ 3 + 32*B) :
    1000 * ((L+1)*(2+L)*(k+1)+1)^2+k ≤ 100000000000 * (B+1)^6 := by
  let b := B + 1
  have h1 : L+1 ≤ 33*b := by dsimp [b]; omega
  have h2 : 2+L ≤ 34*b := by dsimp [b]; omega
  have h3 : k+1 ≤ 7*b := by dsimp [b]; omega
  have hp : 1 ≤ b^3 := Nat.pow_pos (by dsimp [b]; omega)
  have hk6 : k ≤ 6 * b^6 := by
    have h := Nat.pow_le_pow_right (show 0 < b by dsimp [b]; omega) (show 1 ≤ 6 by decide)
    simp only [pow_one] at h
    dsimp [b] at *
    omega
  calc
    _ ≤ 1000 * ((33*b)*(34*b)*(7*b) + b^3)^2 + 6*b^6 := by gcongr
    _ ≤ 100000000000 * b^6 := by ring_nf; omega

/-- All sufficiently long signed polynomials project to the weighted Boolean-sum
of the frame, with a degree-six uniform length bound in its dimensions and gate count. -/
theorem frame_projection_at_length {R V σ O τ : Type*} [CommRing R] [Fintype σ]
    [Fintype O] [Fintype τ] (f : Frame σ O) (accept : O) (outputs : τ → O)
    (w : Projection R τ V) (B n : ℕ) (hσ : Fintype.card σ ≤ B) (hτ : Fintype.card τ ≤ B)
    (hf : f.size ≤ B) (hn : 100000000000 * (B+1)^6 ≤ n) :
    ∃ φ : Projection R (Fin n × Bool) V,
      φ.hom (MvPolynomial.map (Int.castRingHom R) (Pstar n)) =
        ∑ x : σ → Bool, if f.eval x accept then
          ∏ j, if f.eval x (outputs j) then (w j).elim X C else 1 else 0 := by
  obtain ⟨k, hk, c, hc, a, ha⟩ := FrameCNF.exists_weightedCNF f accept outputs w
  have h := weightedLength_le B k (literalCount c) (by omega) (by omega)
  obtain ⟨φ, hφ⟩ := weightedCNF_projection_at_length c a n (h.trans hn)
  exact ⟨φ, hφ.trans ha⟩

end Crossing

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P034
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.CoverSiteRoundingLoads
section


/-!
# Concentration and retained records after rounding

Each input record has a center and a nonnegative mass. Its copies (the two
endpoints for a charged wire, or a single retained record) lie at bounded
distance from that center. Actual geometric tile neighborhoods bound both
the maximum final tile load and the normalized squared-load concentration.
Dropping the wires that round locally only decreases the endpoint counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset BorderVNP.Cover.Frame

/-- Sum of the masses of records with a given address. -/
noncomputable def tileMass {E T : Type*} [Fintype E] [DecidableEq T]
    (loc : E → T) (mass : E → ℝ) (t : T) : ℝ :=
  ∑ e, if loc e = t then mass e else 0

/-- Concentration norm in the paper, scaled by the square root of the number of tiles. -/
noncomputable def tileConcentration {T : Type*} [Fintype T] (mass : T → ℝ) : ℝ :=
  Real.sqrt (Fintype.card T) * Real.sqrt (Epoch.binEnergy mass)

private theorem tileMass_nonneg {E T : Type*} [Fintype E] [DecidableEq T]
    (loc : E → T) {m : E → ℝ} (hm : ∀ e, 0 ≤ m e) (t : T) : 0 ≤ tileMass loc m t := by
  apply sum_nonneg
  intro e _
  split_ifs <;> simp [hm]

private theorem tileMass_local {E S T : Type*} [Fintype E] [DecidableEq S] [DecidableEq T]
    (src : E → S) (dest : E → T) (m n : E → ℝ) (hm : ∀ e, 0 ≤ m e)
    (hn : ∀ e, n e ≤ m e) (near : T → Finset S) (h : ∀ e, src e ∈ near (dest e)) (t : T) :
    tileMass dest n t ≤ ∑ s ∈ near t, tileMass src m s := by
  simp only [tileMass]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  by_cases he : dest e = t
  · have hs := he ▸ h e
    simpa [he,hs] using hn e
  · simp [he]
    split_ifs <;> simp [hm]

private theorem duplicateMass {W J T : Type*} [Fintype W] [Fintype J] [DecidableEq T]
    (src : W → T) (width : W → ℝ) (s : T) :
    tileMass (fun p : W × J => src p.1) (fun p => width p.1) s =
      (Fintype.card J : ℝ) * tileMass src width s := by
  simp [tileMass, Fintype.sum_prod_type, mul_sum]

/-- Uniform estimates for moving a bounded number of copies of each record. The choice
`J = Bool` gives both ends of every wire. The choice `J = Unit` gives the per-tile
descriptor and expanded-weight bounds for all retained data. -/
theorem rounding_load_bounds (ρ : ℝ) (a q : ℕ) : ∃ N : ℕ,
    ∀ d (g : Fin q → SL) (hg : ∀ k, Clears (g k) a)
      {W J : Type*} [Fintype W] [Fintype J] (width : W → ℝ) (charge : W × J → ℝ),
      (∀ w, 0 ≤ width w) → (∀ p, 0 ≤ charge p ∧ charge p ≤ width p.1) →
      ∀ (center : W → Fin q → Surface (d+2+2*a))
        (point : W × J → Fin q → Surface (d+2+2*a)),
        (∀ p k, dist (center p.1 k) (point p k) ≤ ρ) →
        let src (w : W) (k : Fin q) := addressAt (d+2+2*a) (by omega) (center w k)
        let dest (p : W × J) (k : Fin q) := surfaceAddress (d+1) (surfaceMotion (hg k) (d+2) (point p k))
        (∀ M ≥ (0:ℝ), (∀ s, tileMass src width s ≤ M) →
          ∀ t, tileMass dest charge t ≤ (N:ℝ)*Fintype.card J*M) ∧
        tileConcentration (tileMass dest charge) ≤
          (N:ℝ)*Fintype.card J * tileConcentration (tileMass src width) := by
  classical
  obtain ⟨N,hN⟩ := product_motion_neighbors ρ a q
  refine ⟨N,?_⟩
  intro d g hg W J _ _ width charge hw hp center point hdist src dest
  obtain ⟨near,hin,hout,hrel⟩ := hN d g hg
  let old := tileMass src width
  let new := tileMass dest charge
  let c : ℝ := Fintype.card J
  have hl (t) : new t ≤ ∑ s ∈ near t, c * old s := by
    have h := tileMass_local (fun p : W × J => src p.1) dest (fun p => width p.1) charge
      (fun p => hw p.1) (fun p => (hp p).2) near
      (fun p => hrel (center p.1) (point p) (hdist p)) t
    simpa only [duplicateMass,old,c] using h
  have hc : 0 ≤ c := by positivity
  constructor
  · intro M hM hcap t
    calc
      _ ≤ ∑ s ∈ near t, c*old s := hl t
      _ ≤ ∑ _s ∈ near t, c*M := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hcap s) hc
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hin t) (mul_nonneg hc hM)
  · have e := Epoch.sum_sq_locality near (fun s => c*old s) new N N
      (tileMass_nonneg dest (fun p => (hp p).1)) hl hin hout
    have he : Epoch.binEnergy new ≤ ((N:ℝ)*c)^2 * Epoch.binEnergy old := by
      simp only [mul_pow, ← mul_sum] at e
      simpa [Epoch.binEnergy, pow_two, mul_assoc, mul_left_comm, mul_comm] using e
    have hs := Real.sqrt_le_sqrt he
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hc)] at hs
    have hcard : Fintype.card (Fin q → Deck (d+2)) ≤ Fintype.card (Fin q → Deck (d+2+2*a)) :=
      Fintype.card_le_of_surjective _ (productReduction_surjective q (by omega))
    have hroot := Real.sqrt_le_sqrt (show (Fintype.card (Fin q → Deck (d+2)) : ℝ) ≤
      Fintype.card (Fin q → Deck (d+2+2*a)) by exact_mod_cast hcard)
    change Real.sqrt _ * Real.sqrt (Epoch.binEnergy new) ≤ (N:ℝ)*c * (Real.sqrt _ * Real.sqrt (Epoch.binEnergy old))
    calc
      _ ≤ Real.sqrt (Fintype.card (Fin q → Deck (d+2+2*a))) * ((N:ℝ)*c * Real.sqrt (Epoch.binEnergy old)) :=
        mul_le_mul hroot hs (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by ring

end Cover

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ShortenEpochPhysicalMidpoints
section


/-!
# Actual midpoint support of the three classes of output cables

The input direction bins may use any geodesic midpoints of the moved cables.
The output tile names use the chosen quotient midpoints of the physical
output endpoints. The proof therefore also covers nonunique geodesics in a
quotient. Each hook is compared to its own original lifted endpoint.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch Cover SeedIntervals Finset
open scoped Classical

variable {D m d : ℕ} [NeZero D] {K : Type*} [Field K]
    {P : Type*} {bits : P → ℕ} {I B : Type} [Fintype I] [Fintype B]

variable (p : Pack D P bits K) (bin : p.layout.Edge → Option (((I → Deck (d+1)) × B)))
    (perm : Fin D → Equiv.Perm (((I → Deck (d+1)) × B))) (e : PaidIdentity K D m)
    (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1)))
    (q : Counts e p bin perm)

/-- Genuine quotient midpoint of a physical sewn output cable. -/
noncomputable def Placement.outputMidpoint (x : (physical p bin perm e positive q).Edge) :=
  let N := physical p bin perm e positive q
  let s := g.postSites p bin perm e positive q
  surfaceMidpoint (s (N.src x)) (s (N.dst x))

/-- The actual midpoints of new hooks and internal profile cables are at
bounded distance from the common seed center. -/
theorem Placement.new_midpoints_near_center {h ν : ℝ} (hν : 0 ≤ ν) (fits : g.fits p bin perm positive h ν) :
    let t := partition p.layout bin perm m
    let G := seedNetwork e _ (p := pieces (m := m) p bin perm) t (bundle p.layout bin perm m positive) q
    (∀ a (k : (layout p.layout bin perm m).CutPorts (t.part a)),
      dist (g.outputMidpoint p bin perm e positive q (.inl (t.includePort a k)))
        (g.project a (g.chart a).center) ≤ 2*h + ν/8*h) ∧
    ∀ a (x : (G a).Edge), dist (g.outputMidpoint p bin perm e positive q (.inr (.inr ⟨a,x⟩)))
      (g.project a (g.chart a).center) ≤ 2*h := by
  let t := partition p.layout bin perm m
  let G := seedNetwork e _ (p := pieces (m := m) p bin perm) t (bundle p.layout bin perm m positive) q
  let N := physical p bin perm e positive q
  let pos := g.postSites p bin perm e positive q
  let mid := g.outputMidpoint p bin perm e positive q
  let site (a : ((I → Deck (d+1)) × B)) (v : (G a).Site) := g.project a ((g.chart a).atSite ((G a).position v))
  have halves (x : N.Edge) : dist (mid x) (pos (N.src x)) = dist (pos (N.src x)) (pos (N.dst x)) / 2 ∧
      dist (mid x) (pos (N.dst x)) = dist (pos (N.src x)) (pos (N.dst x)) / 2 := surfaceMidpoint_dist _ _
  constructor
  · intro a k
    let x : N.Edge := .inl (t.includePort a k)
    have hs : pos (N.src x) = g.project a (g.lift a k) := by rw [g.projects]; cases k <;> rfl
    have hd : pos (N.dst x) = site a ((G a).attach k) := by
      change t.parallelSites G site ((t.parallel G).attach (t.includePort a k)) = _
      exact congrArg (t.parallelSites G site) (t.attach_include G a k)
    have hm := (halves x).2
    rw [hs,hd,dist_comm (g.project a (g.lift a k))] at hm
    have hd0 := (g.chart a).hook_midpoint_distance (fits.1 a).1 (g.project a) (g.nonexpanding a) _
      ((G a).in_ball ((G a).attach k)) _ _ (fits.2 a k) hm.le
    have hν8 : 0 ≤ ν/8 := by positivity
    have hh := mul_le_mul_of_nonneg_left (fits.1 a).2 hν8
    linarith only [hd0,(fits.1 a).2,hh]
  · intro a x
    let y : N.Edge := .inr (.inr ⟨a,x⟩)
    have hd0 := (g.chart a).internal_midpoint_distance (fits.1 a).1 (g.project a) (g.nonexpanding a)
      _ _ ((G a).in_ball ((G a).src x)) ((G a).in_ball ((G a).dst x)) (halves y).1.le
    linarith only [hd0,(fits.1 a).2]

/-- All three midpoint support implications required by the second row of
(6.3) follow from the chart fit and the actual tile addresses of input
midpoints and seed centers. The neighborhood sizes are uniform in the depth. -/
theorem physical_midpoint_support (h ν : ℝ) (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ M : ℕ, ∀ d, ∃ near : (I → Deck (d+1)) → Finset (((I → Deck (d+1)) × B)),
      (∀ o, (near o).card ≤ M * Fintype.card B) ∧
      (∀ a, (univ.filter fun o => a ∈ near o).card ≤ M) ∧
      ∀ {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
        (bin : p.layout.Edge → Option (((I → Deck (d+1)) × B))) (perm : Fin D → Equiv.Perm (((I → Deck (d+1)) × B)))
        (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))),
      g.fits p bin perm positive h ν →
      ∀ (oldMid : p.layout.Edge → SurfaceHost I (d+1)) (addr : p.layout.Edge → ((I → Deck (d+1)) × B)),
      (∀ c a, bin c = some a → addr c = a ∧ a.1 = productTileName d (oldMid c) ∧
        dist (oldMid c) (g.old (p.layout.src c)) ≤ dist (g.old (p.layout.src c)) (g.old (p.layout.dst c))/2) →
      (∀ a, (perm 0 a).1 = productTileName d (g.project a (g.chart a).center)) →
      ∀ q : Counts e p bin perm,
      let t := partition p.layout bin perm m
      let tile := fun x => productTileName d (g.outputMidpoint p bin perm e positive q x)
      (∀ o (c : {c : (layout p.layout bin perm m).Edge // c ∉ t.selected}),
        g.inTile p bin perm e positive q tile o (.inr (.inl c)) → addr c.val.1 ∈ near o) ∧
      (∀ o a k, g.inTile p bin perm e positive q tile o (.inl (t.includePort a k)) → perm 0 a ∈ near o) ∧
      ∀ o a x, g.inTile p bin perm e positive q tile o (.inr (.inr ⟨a,x⟩)) → perm 0 a ∈ near o := by
  obtain ⟨M,hM⟩ := quotient_seed_neighbors (I := I) (B := B) (2*h + ν/8*h)
  refine ⟨M,?_⟩
  intro d
  obtain ⟨near,hin,hout,hmem⟩ := hM d
  refine ⟨near,hin,hout,?_⟩
  intro P bits p bin perm positive g fits oldMid addr hbin hctr q t tile
  have hr : 0 ≤ ν/8*h := by positivity
  let mid := g.outputMidpoint p bin perm e positive q
  have seed (a : ((I → Deck (d+1)) × B)) (x : (physical p bin perm e positive q).Edge)
      (hd : dist (mid x) (g.project a (g.chart a).center) ≤ 2*h + ν/8*h) :
      perm 0 a ∈ near (tile x) := by
    have H := hmem _ _ ((dist_comm _ _).le.trans hd) (perm 0 a).2
    rw [←hctr a] at H
    exact H
  have hdist := g.new_midpoints_near_center p bin perm e positive q hν fits
  constructor
  · intro o c hc
    obtain ⟨hc,_,rfl⟩ := hc
    have hact : (bin c.val.1).isSome = true := hc
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hact
    obtain ⟨he,ht,hd⟩ := hbin _ _ ha
    let x : (physical p bin perm e positive q).Edge := .inr (.inl c)
    have hm : dist (mid x) (g.old (p.layout.src c.val.1)) =
        dist (g.old (p.layout.src c.val.1)) (g.old (p.layout.dst c.val.1))/2 := (surfaceMidpoint_dist _ _).1
    have htri := dist_triangle (oldMid c.val.1) (g.old (p.layout.src c.val.1)) (mid x)
    rw [dist_comm (g.old (p.layout.src c.val.1)) (mid x),hm] at htri
    have hclose : dist (oldMid c.val.1) (mid x) ≤ 2*h + ν/8*h := by
      linarith only [htri,hd,g.bin_length _ _ ha,(fits.1 a).2,hr]
    have H := hmem _ _ hclose a.2
    rw [← ht] at H
    simpa only [he] using H
  · constructor
    · intro o a k hc
      rw [←hc.2.2]; exact seed _ _ (hdist.1 a k)
    · intro o a x hc
      rw [←hc.2.2]; exact seed _ _ ((hdist.2 a x).trans (by linarith only [hr]))

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0228
section


-- SOURCE OAI.Computability.BorderVNP.CoverConfigurationLaw
section
/-!
# Actual product-frame law for one ordered speed tuple

Each component contributes its base-tile position and physical angle; the
spin parameter is squared on passage to tangent directions. The independent
product of these coordinates splits into independent positions and angles.
The uniform permutation of the component speeds then gives the invariant
configuration law of the canonical bins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Set Filter Hecke Epoch
open scoped Topology ENNReal Classical

variable {I : Type*} [Fintype I]

/-- Normalized law of centers in the product of the tie-resolved position tiles. -/
noncomputable def productPositions (I : Type*) [Fintype I] : Measure (HyperbolicHost I) :=
  (Measure.pi (fun _ : I => positionLaw 0)).map (WithLp.toLp 2)

instance (I : Type*) [Fintype I] : IsProbabilityMeasure (productPositions I) :=
  (Measure.isProbabilityMeasure_map_iff ((WithLp.measurable_toLp 2 _).aemeasurable)).mpr inferInstance

/-- The single factor contributes a base-tile position and the physical unit tangent angle. -/
noncomputable def positionAngle (q : Cosets (lattice 1)) : UpperHalfPlane × Circle :=
  let z := frameCoordinates (quotientRepresentative q)
  (z.1,z.2^2)

/-- The spin-to-angle map retains the product Haar law. -/
theorem positionAngle_preserving :
    MeasurePreserving positionAngle baseHaar ((positionLaw 0).prod angularHaar) :=
  (physicalAngle_preserving 0).comp quotient_coordinates_preserving

/-- Chart for a fixed ordered speed tuple in the full product host. -/
noncomputable def segmentChart (speed : I → ℝ) (p : Equiv.Perm I) (q : I → Cosets (lattice 1)) :
    HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) :=
  (WithLp.toLp 2 (fun i => (positionAngle (q i)).1), fromAngles speed p (fun i => (positionAngle (q i)).2))

omit [Fintype I] in
private theorem fromAngles_continuous (speed : I → ℝ) (p : Equiv.Perm I) :
    Continuous (fromAngles speed p) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  exact (continuous_const_smul (speed (p i))).comp (continuous_subtype_val.comp (continuous_apply i))

/-- Ideal law for a specified permutation before averaging over permutations. -/
noncomputable def classLaw (speed : I → ℝ) (p : Equiv.Perm I) :=
  (productPositions I).prod ((Measure.pi (fun _ : I => angularHaar)).map (fromAngles speed p))

/-- Recovery of the whole configuration from independent quotient Haar frames. -/
theorem segmentChart_preserving (speed : I → ℝ) (p : Equiv.Perm I) :
    MeasurePreserving (segmentChart speed p) (Measure.pi (fun _ : I => baseHaar)) (classLaw speed p) := by
  have each := measurePreserving_pi (fun _ : I => baseHaar)
    (fun _ => (positionLaw 0).prod angularHaar) (fun _ => positionAngle_preserving)
  have split := measurePreserving_arrowProdEquivProdArrow UpperHalfPlane Circle I
    (fun _ => positionLaw 0) (fun _ => angularHaar)
  have base : MeasurePreserving (WithLp.toLp 2 : (I → UpperHalfPlane) → HyperbolicHost I)
      (Measure.pi (fun _ : I => positionLaw 0)) (productPositions I) :=
    ⟨WithLp.measurable_toLp _ _,rfl⟩
  have dir : MeasurePreserving (fromAngles speed p) (Measure.pi (fun _ : I => angularHaar))
      ((Measure.pi (fun _ : I => angularHaar)).map (fromAngles speed p)) :=
    ⟨(fromAngles_continuous speed p).measurable,rfl⟩
  exact (base.prod dir).comp (split.comp each)

/-- The segment chart is continuous away from the finite union of factor seams. -/
theorem segmentChart_ae_continuous (speed : I → ℝ) (p : Equiv.Perm I) :
    ∀ᵐ q ∂Measure.pi (fun _ : I => baseHaar), ContinuousAt (segmentChart speed p) q := by
  have h (i : I) : ∀ᵐ q ∂Measure.pi (fun _ : I => baseHaar), ContinuousAt quotientRepresentative (q i) :=
    (Measure.quasiMeasurePreserving_eval _ i).ae quotientRepresentative_ae_continuous
  filter_upwards [Filter.eventually_all.mpr h] with q hq
  have each (i : I) : ContinuousAt (fun r : I → Cosets (lattice 1) => positionAngle (r i)) q := by
    have hc : ContinuousAt (fun r : I → Cosets (lattice 1) => frameCoordinates (quotientRepresentative (r i))) q :=
      frameCoordinates.continuous.continuousAt.comp
        ((hq i).comp (f := fun r : I → Cosets (lattice 1) => r i) (continuous_apply i).continuousAt)
    exact hc.fst.prodMk (hc.snd.pow 2)
  exact ((PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun i => (each i).fst)).prodMk
    ((fromAngles_continuous speed p).continuousAt.comp (continuousAt_pi.mpr fun i => (each i).snd))

private theorem mixed_product {X Y J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype J] (loc : Measure X) (m : J → Measure Y) [∀ j, SFinite (m j)] (c : ℝ≥0∞) :
    loc.prod (c • ∑ j, m j) = c • ∑ j, loc.prod (m j) := by
  rw [← Measure.sum_fintype m, ← Measure.sum_fintype (fun j => loc.prod (m j))]
  rw [Measure.prod_smul_right, Measure.prod_sum_right]

/-- Averaging the ordered speed tuple produces exactly the ideal joint law. -/
theorem jointLaw_eq_mixture (speed : I → ℝ) :
    (productPositions I).prod (idealDirectionLaw speed) =
      (Fintype.card (Equiv.Perm I) : ℝ≥0∞)⁻¹ • ∑ p, classLaw speed p := by
  let m (p : Equiv.Perm I) := (Measure.pi (fun _ : I => angularHaar)).map (fromAngles speed p)
  have (p : Equiv.Perm I) : IsFiniteMeasure (m p) := by unfold m; infer_instance
  exact mixed_product (productPositions I) m _

/-- Null boundaries of canonical bins are null in every permutation component. -/
theorem class_frontier_null (speed : I → ℝ) (p : Equiv.Perm I)
    {B : Set (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ))}
    (hn : ((productPositions I).prod (idealDirectionLaw speed)) (frontier B) = 0) :
    classLaw speed p (frontier B) = 0 := by
  rw [jointLaw_eq_mixture, _root_.smul_apply, smul_eq_mul, mul_eq_zero] at hn
  have hsum := hn.resolve_left (ENNReal.inv_ne_zero.mpr (by simp))
  rw [_root_.sum_apply, Finset.sum_eq_zero_iff] at hsum
  exact hsum p (Finset.mem_univ _)

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverPackBins
section
/-!
# Actual pack-motion means in the product host

The averaging length can be selected once for a finite catalog of ordered
segment speeds and relative bin tests, before the cover level or any pack
widths are given. Independent uniform deck post-translations divide each
relative bin probability by the exact number of product tiles. Thus the
total error over tile addresses does not grow with the depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Hecke Epoch Set Finset Filter
open scoped Classical Topology ENNReal BoundedContinuousFunction

/-- The finite Hecke alphabet used in an actual motion word. -/
abbrev Letters := Cosets (intersection (lattice 1) elliptic)

/-- Enumerate the finite branch alphabet of the actual quaternion correspondence. -/
noncomputable instance letterFintype : Fintype Letters := @Fintype.ofFinite _ finite_elliptic_indices.1

private theorem baseHaar_stationary (f : Cosets (lattice 1) →ᵇ ℝ) :
    ∫ x, operator (lattice 1) elliptic f x ∂baseHaar = ∫ x, f x ∂baseHaar := by
  let : Fintype (Cosets (intersection (lattice 1) elliptic⁻¹)) := @Fintype.ofFinite _ finite_elliptic_indices.2
  have hi : Integrable f baseHaar := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact Hecke.integral_average (lattice 1) _ elliptic (exact_position_frame_tile 0).1
    (exact_position_frame_tile 0).2 (positionFrameTile_mass 0) _ f.continuous.measurable hi

variable {I : Type*} [Fintype I]

/-- The probability of one relative bin and one tile under the actual finite motion choices. -/
noncomputable def actualBinMass {d n : ℕ} (speed : I → ℝ) (B : Set (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ)))
    (x : Equiv.Perm I → I → SL) (carry : Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck d)
    (h : I → Deck d) : ℝ :=
  ∑ s : PackSample (lattice 1) elliptic I d n, (packWeight (lattice 1) elliptic s : ℝ) *
    if shiftedAddress s.2.2 (carry s.1 s.2.1) = h then
      ((segmentChart speed s.1) ⁻¹' B).indicator 1 (productPoint (lattice 1) elliptic n (x s.1) s.2.1)
    else 0

private theorem real_jointLaw (speed : I → ℝ) (B : Set (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ))) :
    ((productPositions I).prod (idealDirectionLaw speed)).real B =
      (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ * ∑ p, (classLaw speed p).real B := by
  have hfin (p : Equiv.Perm I) : IsFiniteMeasure (classLaw speed p) := by
    dsimp [classLaw]; infer_instance
  simp only [Measure.real_def,jointLaw_eq_mixture,_root_.smul_apply,smul_eq_mul,
    _root_.sum_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun p _ => measure_ne_top (classLaw speed p) B)]

/-- Uniform per-address estimate for all source segment types and all levels. An arbitrary
dependence of the carry on the source address, relative frame, and motion words is allowed. -/
theorem pack_address_error {T J : Type*} [Finite T] [Finite J] (speed : T → I → ℝ)
    (B : T → J → Set (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ))) (hB : ∀ t j, MeasurableSet (B t j))
    (hn : ∀ t j, ((productPositions I).prod (idealDirectionLaw (speed t))) (frontier (B t j)) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t j d (x : Equiv.Perm I → I → SL)
      (carry : Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck d) (h : I → Deck d),
      |actualBinMass (speed t) (B t j) x carry h -
        ((productPositions I).prod (idealDirectionLaw (speed t))).real (B t j) / Fintype.card (I → Deck d)| <
        ε / Fintype.card (I → Deck d) := by
  have hd : Dense (Subgroup.closure ((lattice 1 : Set SL) ∪ {elliptic}) : Set SL) := by
    simpa only [Set.union_singleton] using dense_generated
  have he := product_chart_bin_estimate (lattice 1) elliptic baseHaar baseHaar_stationary hd
    (T := T × Equiv.Perm I) (fun a => segmentChart (speed a.1) a.2) (fun a => classLaw (speed a.1) a.2)
    (fun a => segmentChart_preserving _ _) (fun a => segmentChart_ae_continuous _ _)
    (fun a j => B a.1 j) (fun a j => hB a.1 j) (fun a j => class_frontier_null _ _ (hn a.1 j)) hε
  filter_upwards [he] with n hnear t j d x carry h
  let P (p : Equiv.Perm I) := (productLaw (lattice 1) elliptic n (x p)).toMeasure.real
    (segmentChart (speed t) p ⁻¹' B t j)
  let Q (p : Equiv.Perm I) := (classLaw (speed t) p).real (B t j)
  let k : ℝ := Fintype.card (Equiv.Perm I)
  let v : ℝ := Fintype.card (I → Deck d)
  have hk : 0 < k := by dsimp [k]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hsum : |∑ p, (P p-Q p)| < k*ε := by
    apply (abs_sum_le_sum_abs _ _).trans_lt
    have hall : ∀ p : Equiv.Perm I, |P p-Q p| < ε := fun p => hnear (t,p) j (x p)
    simpa [k, nsmul_eq_mul] using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun p _ => hall p)
  have hmass : actualBinMass (speed t) (B t j) x carry h = (k*v)⁻¹ * ∑ p, P p :=
    pack_single_address_mean (lattice 1) elliptic x carry h _ (fun p => (hB t j).preimage
      (segmentChart_preserving (speed t) p).measurable)
  rw [hmass,real_jointLaw]
  change |(k*v)⁻¹ * ∑ p, P p - k⁻¹ * (∑ p, Q p) / v| < ε/v
  rw [show (k*v)⁻¹ * ∑ p, P p - k⁻¹ * (∑ p, Q p) / v =
    (∑ p, (P p-Q p))/(k*v) from by rw [Finset.sum_sub_distrib]; field_simp,
    abs_div, abs_of_pos (mul_pos hk hv), div_lt_div_iff₀ (mul_pos hk hv) hv]
  nlinarith only [mul_lt_mul_of_pos_right hsum hv]

/-- Summing the per-address errors over the entire growing cover gives a variation
bound that depends only on the fixed number of crossing directions. -/
theorem pack_bin_variation {T B : Type*} [Finite T] [Fintype B] (D : ℕ) (hD : 0 < D)
    (speed : T → I → ℝ) (code : T → (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ)) → B)
    (hB : ∀ t b, MeasurableSet (code t ⁻¹' {b}))
    (hn : ∀ t b, ((productPositions I).prod (idealDirectionLaw (speed t)))
      (frontier (code t ⁻¹' {b})) = 0) :
    ∀ᶠ n in atTop, ∀ t d (x : Equiv.Perm I → I → SL)
      (carry : Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck d),
      (∑ a : (I → Deck d) × B, |actualBinMass (speed t) (code t ⁻¹' {a.2}) x carry a.1 -
        ((productPositions I).prod (idealDirectionLaw (speed t))).real (code t ⁻¹' {a.2}) /
          Fintype.card (I → Deck d)|) ≤ 1 / (2*(D:ℝ)) := by
  let b : ℝ := Fintype.card B
  let δ := 1 / ((2*(D:ℝ))*(b+1))
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hp : 0 < (D:ℝ) := by exact_mod_cast hD
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have err := pack_address_error speed (fun t b => code t ⁻¹' {b}) hB hn hδ
  filter_upwards [err] with n he t d x carry
  let v : ℝ := Fintype.card (I → Deck d)
  have hv : 0 < v := by dsimp [v]; positivity
  calc
    _ ≤ ∑ _a : (I → Deck d) × B, δ/v := Finset.sum_le_sum fun a _ => (he t a.2 d x carry a.1).le
    _ = b * δ := by simp [v,b,Fintype.card_prod, nsmul_eq_mul]; field_simp
    _ ≤ _ := by dsimp [δ]; field_simp; linarith

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPackHeckeLaw
section
/-!
# Marginal counts of the actual quaternion and deck motions

One sample chooses a speed permutation, a Hecke word in each factor, and a
uniform deck post-translation. The same sample moves every cable in its pack.
The bin tag of a particular charged cable uses its own source frame and carry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Cover Cover.Frame Hecke Epoch Crossing MeasureTheory Set
open scoped Classical BigOperators

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {B I : Type} [Fintype I]
variable (input : Fin copies → Pack D P bits K) (charged : ∀ i, (input i).layout.Edge → Bool)
variable {depth n : ℕ}

/-- Real probability used for each whole-pack sample, identical for all input copies. -/
noncomputable def sampleProb (depth n : ℕ) (_i : Fin copies) (s : PackSample (lattice 1) elliptic I depth n) : ℝ :=
  (packWeight (lattice 1) elliptic s : ℝ)

/-- The finite weights used on each pack are positive and normalized. -/
theorem sampleProb_probability (depth n : ℕ) (i : Fin copies) :
    (∀ s, 0 < sampleProb (I := I) depth n i s) ∧ ∑ s, sampleProb (I := I) depth n i s = 1 := by
  unfold sampleProb
  constructor
  · intro s
    exact_mod_cast packWeight_pos (lattice 1) elliptic s
  · exact_mod_cast sum_packWeight (lattice 1) elliptic (I := I) depth n

variable (speed : Active input charged → I → ℝ)
variable (code : Active input charged → HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) → B)
variable (frame : Active input charged → Equiv.Perm I → I → SL)
variable (carry : Active input charged → Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck depth)

/-- The moved cable's actual destination deck address and relative configuration bin. -/
noncomputable def sampleAddress (w : Active input charged) (s : PackSample (lattice 1) elliptic I depth n) :
    (I → Deck depth) × B :=
  (shiftedAddress s.2.2 (carry w s.1 s.2.1),
    code w (segmentChart (speed w) s.1 (productPoint (lattice 1) elliptic n (frame w s.1) s.2.1)))

/-- The sample tags precisely the active old cables. -/
noncomputable def sampledBin (i : Fin copies) (s : PackSample (lattice 1) elliptic I depth n)
    (e : (input i).layout.Edge) : Option ((I → Deck depth) × B) :=
  if h : charged i e then some (sampleAddress input charged speed code frame carry ⟨i,e,h⟩ s) else none

omit [Fintype I] in
/-- Sampling preserves the old charge mask, including frozen cables. -/
theorem sampledBin_mask (i : Fin copies) (s : PackSample (lattice 1) elliptic I depth n)
    (e : (input i).layout.Edge) : (sampledBin input charged speed code frame carry i s e).isSome = charged i e := by
  cases hc : charged i e <;> simp [sampledBin, hc]

/-- A charged cable's exact sample law is the geometric address mass from the Hecke estimate. -/
theorem finiteWireLaw_eq_actualBinMass (w : Active input charged) (a : (I → Deck depth) × B) :
    finiteWireLaw input charged (sampledBin input charged speed code frame carry) (sampleProb depth n) w a =
      actualBinMass (speed w) ((code w) ⁻¹' {a.2}) (frame w) (carry w) a.1 := by
  unfold finiteWireLaw actualBinMass
  apply Finset.sum_congr rfl
  intro s _
  let tag := shiftedAddress s.2.2 (carry w s.1 s.2.1)
  let x := segmentChart (speed w) s.1 (productPoint (lattice 1) elliptic n (frame w s.1) s.2.1)
  have htag : sampledBin input charged speed code frame carry w.1 s w.2.val =
      some (tag,code w x) := by simp [sampledBin,w.2.property]; rfl
  rw [htag]
  simp only [Option.some.injEq, Set.indicator_apply, Set.mem_preimage,
    Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero]
  change (if (tag, code w x) = a then _ else 0) =
    if tag = a.1 then if code w x = a.2 then _ else 0 else 0
  rcases a with ⟨t,b⟩
  by_cases ht : tag = t <;> by_cases hx : code w x = b <;> simp [ht,hx,sampleProb]

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckMeanSamples
section
/-! # Clearing the actual finite Hecke candidate law

The motion-word tuple and permutation have a rational distribution fixed
before the deck depth. A full pack sample adds an independently uniform
deck translation. Integerizing the nondeck distribution therefore introduces
only one depth-independent denominator in addition to the product deck order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

open BorderVNP.Cover BorderVNP.Hecke
open scoped Classical

variable {G I : Type*} [Group G] (Γ : Subgroup G) (z : G)
variable [Fintype (Cosets (intersection Γ z))] [Fintype I]

/-- The finite pack candidate before any deck translation is chosen. -/
abbrev MotionCandidate (I : Type*) (n : ℕ) := Equiv.Perm I × ProductSample Γ z I n

/-- Exact probability of the candidate's uniform permutation and independently
sampled Hecke words. -/
noncomputable def motionProbability {n : ℕ} (c : MotionCandidate Γ z I n) : ℚ :=
  productWeight Γ z n c.2 / Fintype.card (Equiv.Perm I)

/-- Every actual permutation and word tuple has positive rational probability. -/
theorem motionProbability_pos {n : ℕ} (c : MotionCandidate Γ z I n) : 0 < motionProbability Γ z c :=
  div_pos (productWeight_pos Γ z n _) (by positivity)

/-- The nondeck candidate weights alone sum to one. -/
theorem sum_motionProbability (n : ℕ) :
    ∑ c : MotionCandidate Γ z I n, motionProbability Γ z c = 1 := by
  simp only [motionProbability,Fintype.sum_prod_type,← Finset.sum_div,sum_productWeight,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hp : (Fintype.card (Equiv.Perm I) : ℚ) ≠ 0 := by positivity
  field_simp

/-- The pack law is the product of the finite nondeck probability and the
uniform probability of the specified product deck translation. -/
theorem packWeight_factor {d n : ℕ} (s : PackSample Γ z I d n) :
    packWeight Γ z s = motionProbability Γ z (s.1,s.2.1) / Fintype.card (I → Deck d) := by
  simp only [packWeight,motionProbability,div_eq_mul_inv,mul_inv_rev]
  ring

/-- The actual uniform posttranslation moves old tile `h⁻¹*x` into tile `x`.
Averaging all pack samples gives the exact rational mean used by the scan. -/
theorem pack_mean_eq {B : Type*} {d n : ℕ}
    (counts : MotionCandidate Γ z I n → B → (I → Deck d) → ℕ) (b : B) (x : I → Deck d) :
    (∑ s : PackSample Γ z I d n, packWeight Γ z s *
      (counts (s.1,s.2.1) b (s.2.2⁻¹*x) : ℚ)) =
      mean (motionProbability Γ z) counts b x := by
  simp only [packWeight_factor,mean,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.sum_congr rfl
  intro w _
  let c : MotionCandidate Γ z I n := (π,w)
  have hi : (∑ h : I → Deck d, (counts c b (h⁻¹*x) : ℚ)) =
      ∑ h : I → Deck d, (counts c b (h*x) : ℚ) :=
    Equiv.sum_comp (Equiv.inv _) (fun h => (counts c b (h*x) : ℚ))
  change (∑ h : I → Deck d, (motionProbability Γ z c / _) * (counts c b (h⁻¹*x) : ℚ)) = _
  rw [← Finset.mul_sum,hi]
  ring

/-- The actual pack expectation after enumerating the finite nondeck catalog
by physical row indices. -/
theorem indexed_pack_mean_eq {B : Type*} {d n m : ℕ}
    (index : Fin m ≃ MotionCandidate Γ z I n)
    (counts : Fin m → B → (I → Deck d) → ℕ) (b : B) (x : I → Deck d) :
    (∑ s : PackSample Γ z I d n, packWeight Γ z s *
      (counts (index.symm (s.1,s.2.1)) b (s.2.2⁻¹*x) : ℚ)) =
      mean (fun j => motionProbability Γ z (index j)) counts b x := by
  rw [pack_mean_eq Γ z (fun c => counts (index.symm c))]
  unfold mean
  simpa only [index.symm_apply_apply] using (Equiv.sum_comp index (fun c =>
    motionProbability Γ z c * ((∑ h, (counts (index.symm c) b (h*x) : ℚ)) / Fintype.card (I → Deck d)))).symm

/-- Reindex the quaternion pack candidates by the finite array used by the
Boolean circuit. The same natural numerators and denominator work at every
depth, including in the full pack probability. -/
theorem quaternion_candidate_numerators {n m : ℕ}
    (index : Fin m ≃ MotionCandidate (Cover.Frame.lattice 1) Cover.Frame.elliptic I n) :
    ∃ (P : ℕ) (pnum : Fin m → ℕ), 0 < P ∧ ∑ j, pnum j = P ∧
      (∀ j, pnum j ≤ P) ∧
      (∀ j, motionProbability (Cover.Frame.lattice 1) Cover.Frame.elliptic (index j) = (pnum j : ℚ)/P) ∧
      ∀ (d : ℕ) (j : Fin m) (h : I → Deck d),
        packWeight (Cover.Frame.lattice 1) Cover.Frame.elliptic ((index j).1,(index j).2,h) =
          (pnum j : ℚ) / (P * Fintype.card (I → Deck d) : ℕ) := by
  let prob (j : Fin m) := motionProbability (Cover.Frame.lattice 1) Cover.Frame.elliptic (index j)
  have hs : ∑ j, prob j = 1 :=
    (Equiv.sum_comp index _).trans (sum_motionProbability (Cover.Frame.lattice 1) Cover.Frame.elliptic n)
  obtain ⟨P,pnum,hP,hS,he,hbound⟩ := common_probability_denominator prob
    (fun j => (motionProbability_pos _ _ (index j)).le) hs
  refine ⟨P,pnum,hP,hS,hbound,he,?_⟩
  intro d j h
  rw [packWeight_factor]
  change prob j / _ = _
  rw [he,Nat.cast_mul,div_div]

end PackedDeckMean

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPackCatalogMean
section
/-!
# Half-mean coverage from a finite catalog of segment types

The type tag records the length and ordered speed tuple; direction bins may
have different cardinalities for different types. The averaging length is
chosen for the whole finite catalog before the cover level, the input
networks, their widths and all carried deck addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch Cover Cover.Frame Hecke MeasureTheory Set Filter Packing
open scoped Classical BigOperators Topology

universe u v

variable {D : ℕ} [NeZero D] {I T : Type} [Fintype I] [Fintype T]
variable {B : T → Type} [∀ t, Fintype (B t)]
variable (speed : T → I → ℝ) (radiusLength : T → ℝ)
variable (code : ∀ t, HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) → B t)
variable (perm : ∀ t, Fin D → Equiv.Perm (B t))

/-- Public relative address includes the old segment's geometric type. -/
def catalogCode (t : T) (x : HyperbolicHost I × PiLp 2 (fun _ : I => ℂ)) : Σ t, B t :=
  ⟨t, code t x⟩

/-- The crossing-direction permutation retains both the destination tile and the length tag. -/
def catalogPerm (depth : ℕ) (j : Fin D) : Equiv.Perm ((I → Deck depth) × (Σ t, B t)) :=
  (Equiv.refl _).prodCongr (Equiv.sigmaCongrRight fun t => perm t j)

/-- Length field in the tagged public address. -/
def catalogLength (depth : ℕ) (a : (I → Deck depth) × (Σ t, B t)) : ℝ := radiusLength a.2.1

omit [Fintype I] [Fintype T] [∀ t, Fintype (B t)] in
private theorem tagged_preimage (t : T) (b : B t) :
    catalogCode code t ⁻¹' {⟨t,b⟩} = code t ⁻¹' {b} := by
  ext x
  simp [catalogCode]

omit [Fintype I] [Fintype T] [∀ t, Fintype (B t)] in
private theorem tagged_empty {t t' : T} (h : t ≠ t') (b : B t') :
    catalogCode code t ⁻¹' {⟨t',b⟩} = ∅ := by
  ext x
  simp [catalogCode, Sigma.ext_iff, h]

/-- For every sufficiently long common Hecke averaging table, at every output depth and for
every finite collection of physically placed packs, the actual bin mean matches at least half
the normalized charged length. This uses the geometric finite-motion estimate itself, with
no aggregate mean or single-wire variation assumption on the input packs. -/
theorem eventually_catalog_half
    (hB : ∀ t b, MeasurableSet (code t ⁻¹' {b}))
    (hn : ∀ t b, ((productPositions I).prod (idealDirectionLaw (speed t)))
      (frontier (code t ⁻¹' {b})) = 0)
    (hperm : ∀ t j b, ((productPositions I).prod (idealDirectionLaw (speed t)))
      (code t ⁻¹' {perm t j b}) = ((productPositions I).prod (idealDirectionLaw (speed t))) (code t ⁻¹' {b}))
    (hpos : ∀ t, 0 ≤ radiusLength t) :
    ∀ᶠ n in atTop, ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type u}
      (input : Fin copies → Pack D P bits K) (charged : ∀ i, (input i).layout.Edge → Bool)
      (kind : Active input charged → T) (depth : ℕ)
      (frame : Active input charged → Equiv.Perm I → I → SL)
      (carry : Active input charged → Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck depth)
      {Q : Type v} [PseudoMetricSpace Q]
      (place : ∀ i, PackSample (lattice 1) elliptic I depth n → (input i).layout.Site → Q)
      (ω : Fin copies → PackSample (lattice 1) elliptic I depth n),
      (∀ (w : Active input charged) s,
        dist (place w.1 s ((input w.1).layout.src w.2.val)) (place w.1 s ((input w.1).layout.dst w.2.val)) =
          radiusLength (kind w)) →
      let mb := sampledBin input charged (speed ∘ kind) (catalogCode code ∘ kind) frame carry
      (chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun c => (jointBin input mb ω c).isSome) / copies) / 2 ≤
        matchedLength (catalogPerm (I := I) perm depth) (catalogLength radiusLength depth)
          (binMean input mb (sampleProb depth n)) := by
  let μ (t : T) := (productPositions I).prod (idealDirectionLaw (speed t))
  have hmeas (t : T) (b : Σ t, B t) : MeasurableSet (catalogCode code t ⁻¹' {b}) := by
    rcases b with ⟨u,b⟩
    by_cases h : t = u
    · subst u; rw [tagged_preimage]; exact hB t b
    · rw [tagged_empty code h b]; exact MeasurableSet.empty
  have hnull (t : T) (b : Σ t, B t) : μ t (frontier (catalogCode code t ⁻¹' {b})) = 0 := by
    rcases b with ⟨u,b⟩
    by_cases h : t = u
    · subst u; rw [tagged_preimage]; exact hn t b
    · rw [tagged_empty code h b, frontier_empty, measure_empty]
  have h := pack_bin_variation D (NeZero.pos D) speed (catalogCode code) hmeas hnull
  filter_upwards [h] with n hmix copies P bits K input charged kind depth frame carry Q inst place ω hmove
  let mb := sampledBin input charged (speed ∘ kind) (catalogCode code ∘ kind) frame carry
  let : ∀ w : Active input charged, IsProbabilityMeasure ((μ ∘ kind) w) := fun _ => by
    dsimp [μ]; infer_instance
  apply half_binMean_of_measure input charged mb (sampleProb depth n) place ω (catalogPerm perm depth)
    (catalogLength radiusLength depth) (radiusLength ∘ kind) (μ ∘ kind) (catalogCode code ∘ kind)
    (sampledBin_mask _ _ _ _ _ _) hmove (fun a => hpos a.2.1) (fun _ _ => rfl) _
    (fun w b => hmeas (kind w) b) (fun _ _ _ => rfl) _ _
  · intro w s a ha
    have he : sampleAddress input charged (speed ∘ kind) (catalogCode code ∘ kind) frame carry w s = a := by
      simpa [mb,sampledBin,w.2.property] using ha
    subst a
    rfl
  · rintro w j ⟨tile, u, b⟩
    change μ (kind w) (catalogCode code (kind w) ⁻¹' {⟨u,perm u j b⟩}) =
      μ (kind w) (catalogCode code (kind w) ⁻¹' {⟨u,b⟩})
    by_cases he : kind w = u
    · subst u; rw [tagged_preimage, tagged_preimage]; exact hperm _ j b
    · rw [tagged_empty code he, tagged_empty code he]
  · intro w
    dsimp only [mb]
    simp_rw [finiteWireLaw_eq_actualBinMass]
    exact hmix (kind w) depth (frame w) (carry w)

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochSampleMean
section
/-!
# Spatial norm of the mean of whole-pack samples

On p. 20 the post-translation makes the tile marginal exactly uniform. Summing over
the relative bins therefore gives the same mean width in every tile, independently
of the pre-translation addresses or coincidences between the moving segments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Set Finset BorderVNP.Cover
open scoped Classical

variable {G I W B : Type*} [Group G] (Γ : Subgroup G) (z : G)
    [Fintype (Cosets (intersection Γ z))] [MeasurableSpace (Cosets Γ)]
    [Fintype I] [Fintype B] {d n : ℕ}

/-- Sum the exact finite-motion bin means over the fibers of a measurable relative
bin classifier. Every wire record contributes one bit divided by the number of tiles. -/
theorem sum_packBinCount_mean_bins (wire : Finset W) (x : W → Equiv.Perm I → I → G)
    (a : W → Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (tile : I → Deck d)
    (code : W → Equiv.Perm I → (I → Cosets Γ) → B)
    (hc : ∀ e π b, MeasurableSet (code e π ⁻¹' {b})) :
    (∑ b, ∑ s : PackSample Γ z I d n, (packWeight Γ z s : ℝ) *
      (packBinCount Γ z wire x a tile (fun e π => code e π ⁻¹' {b}) s : ℝ)) =
      wire.card / Fintype.card (I → Deck d) := by
  have hb (b : B) := packBinCount_mean Γ z wire x a tile
    (fun e π => code e π ⁻¹' {b}) (fun e π => hc e π b)
  push_cast at hb
  simp_rw [hb, ← mul_sum]
  rw [sum_comm]
  have hwire (e : W) :
      (∑ b, ∑ π, (productLaw Γ z n (x e π)).toMeasure.real (code e π ⁻¹' {b})) =
        Fintype.card (Equiv.Perm I) := by
    rw [sum_comm]
    have hπ (π : Equiv.Perm I) :
        (∑ b, (productLaw Γ z n (x e π)).toMeasure.real (code e π ⁻¹' {b})) = 1 := by
      simpa using sum_measureReal_preimage_singleton (μ := (productLaw Γ z n (x e π)).toMeasure)
        univ (f := code e π) (fun b _ => hc e π b)
    simp_rw [hπ]
    simp
  simp_rw [hwire]
  simp only [sum_const, nsmul_eq_mul]
  have hp : (Fintype.card (Equiv.Perm I) : ℝ) ≠ 0 := by positivity
  have ht : (Fintype.card (I → Deck d) : ℝ) ≠ 0 := by positivity
  field_simp

/-- For any finite candidate distribution, a uniform independent post-translation
gives exactly `1 / card T` mass in each tile. The carry and the relative bin may
both depend on the candidate. -/
theorem candidate_tile_marginal {M T : Type*} [Fintype M] [Group T] [Fintype T]
    (prob : M → ℝ) (hp : ∑ c, prob c = 1) (carry : M → T) (relative : M → B) (tile : T) :
    (∑ b : B, ∑ c, ∑ h : T, if (h * carry c, relative c) = (tile,b)
      then prob c / Fintype.card T else 0) = 1 / Fintype.card T := by
  rw [sum_comm]
  have hc (c : M) :
      (∑ b : B, ∑ h : T, if (h * carry c, relative c) = (tile,b)
        then prob c / Fintype.card T else 0) = prob c / Fintype.card T := by
    rw [sum_comm]
    have hh (h : T) :
        (∑ b : B, if (h * carry c, relative c) = (tile,b) then prob c / Fintype.card T else 0) =
          if h * carry c = tile then prob c / Fintype.card T else 0 := by
      by_cases he : h * carry c = tile <;> simp [Prod.mk.injEq, he]
    simp_rw [hh]
    calc
      _ = ∑ h : T, if h = tile then prob c / Fintype.card T else 0 :=
        Equiv.sum_comp (Equiv.mulRight (carry c)) _
      _ = _ := by simp
  simp_rw [hc]
  rw [← sum_div, hp]

end Hecke

namespace Shortening.PackMotions

open Cover Cover.Frame Hecke Epoch Crossing Packing MeasureTheory Set Finset
open scoped Classical BigOperators

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {B I : Type} [Fintype I] [Fintype B]
variable (input : Fin copies → Pack D P bits K) (charged : ∀ i, (input i).layout.Edge → Bool)
section Candidates

variable {M T : Type} [Fintype M] [Group T] [Fintype T]
variable (tag : ∀ i, M × T → (input i).layout.Edge → Option (T × B))
variable (prob : Fin copies → M → ℝ) (carry : Active input charged → M → T)
variable (relative : Active input charged → M → B)

/-- Arbitrary pack-specific candidate distributions with uniform post-translation
give the same exact spatial mean of the actual charged-width tables. -/
theorem candidateBinMean_tile_mass (t : T) (hp : ∀ i, ∑ c, prob i c = 1)
    (hmask : ∀ i s e, (tag i s e).isSome = charged i e)
    (htag : ∀ (w : Active input charged) c h,
      tag w.1 (c,h) w.2.val = some (h * carry w c, relative w c)) :
    (∑ b, binMean input tag (fun i s => prob i s.1 / Fintype.card T) (t,b)) =
      (∑ w : Active input charged, normalizedWidth input charged w) / Fintype.card T := by
  rw [binMean_eq_binCounts input charged _ _ hmask]
  simp only [binCounts]
  rw [sum_comm]
  have hm (w : Active input charged) :
      (∑ b, finiteWireLaw input charged tag (fun i s => prob i s.1 / Fintype.card T) w (t,b)) =
        1 / Fintype.card T := by
    simp only [finiteWireLaw, Fintype.sum_prod_type, htag, Option.some.injEq]
    exact candidate_tile_marginal (prob w.1) (hp w.1) (carry w) (relative w) t
  simp_rw [← mul_sum, hm]
  rw [← sum_mul]
  ring

/-- Uniform post-translation bounds the normalized spatial norm for any finite
candidate distribution, allowing distinct distributions for different packs. -/
theorem candidateBinMean_norm_le_width (hpos : ∀ i c, 0 ≤ prob i c) (hp : ∀ i, ∑ c, prob i c = 1)
    (hmask : ∀ i s e, (tag i s e).isSome = charged i e)
    (htag : ∀ (w : Active input charged) c h,
      tag w.1 (c,h) w.2.val = some (h * carry w c, relative w c)) :
    Real.sqrt (Fintype.card T) *
      Real.sqrt (binEnergy (binMean input tag (fun i s => prob i s.1 / Fintype.card T))) ≤
      ∑ w : Active input charged, normalizedWidth input charged w := by
  apply uniform_tile_mean_norm
  · intro t b
    unfold binMean motionMean
    exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun s _ => mul_nonneg
      (div_nonneg (hpos i s.1) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · exact sum_nonneg fun w _ => by unfold normalizedWidth; positivity
  · intro t
    exact (candidateBinMean_tile_mass input charged tag prob carry relative t hp hmask htag).le

end Candidates

variable {depth n : ℕ} (speed : Active input charged → I → ℝ)
variable (code : Active input charged → HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) → B)
variable (frame : Active input charged → Equiv.Perm I → I → SL)
variable (carry : Active input charged → Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck depth)
variable (hc : ∀ w b, MeasurableSet (code w ⁻¹' {b}))
include hc

/-- The actual finite sample's relative-bin masses sum to one tile's share of the
single-wire distribution. This applies `packBinCount_mean` to the one-wire record. -/
theorem sampledWire_tile_mass (w : Active input charged) (t : I → Deck depth) :
    (∑ b : B, finiteWireLaw input charged (sampledBin input charged speed code frame carry)
      (sampleProb depth n) w (t,b)) = 1 / Fintype.card (I → Deck depth) := by
  let f := fun (_ : Unit) π y => code w (segmentChart (speed w) π y)
  have hm (e : Unit) π b : MeasurableSet (f e π ⁻¹' {b}) :=
    (hc w b).preimage (segmentChart_preserving (speed w) π).measurable
  have h := sum_packBinCount_mean_bins (lattice 1) elliptic ({()} : Finset Unit)
    (fun _ => frame w) (fun _ => carry w) t f hm
  simp only [Finset.card_singleton, Nat.cast_one] at h
  rw [← h]
  apply sum_congr rfl
  intro b _
  rw [finiteWireLaw_eq_actualBinMass, actualBinMass]
  apply sum_congr rfl
  intro s _
  congr 1
  simp only [packBinCount, natCast_card_filter, sum_singleton, Set.indicator_apply,
    Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply, f]
  split_ifs <;> simp_all

/-- The exact tile marginal of the mean in (6.2), including the widths of every
active cable in each input and the normalization by the number of inputs. -/
theorem sampledBinMean_tile_mass (t : I → Deck depth) :
    (∑ b, binMean input (sampledBin input charged speed code frame carry) (sampleProb depth n) (t,b)) =
      (∑ w : Active input charged, normalizedWidth input charged w) / Fintype.card (I → Deck depth) := by
  rw [binMean_eq_binCounts input charged _ _ (sampledBin_mask input charged speed code frame carry)]
  simp only [binCounts]
  rw [sum_comm]
  simp_rw [← mul_sum, sampledWire_tile_mass input charged speed code frame carry hc]
  rw [← sum_mul]
  ring

/-- The true `binMean` satisfies the tile-normalized Euclidean bound used in (6.3). -/
theorem sampledBinMean_norm_le_width :
    Real.sqrt (Fintype.card (I → Deck depth)) * Real.sqrt
      (binEnergy (binMean input (sampledBin input charged speed code frame carry) (sampleProb depth n))) ≤
      ∑ w : Active input charged, normalizedWidth input charged w := by
  apply uniform_tile_mean_norm
  · intro t b
    unfold binMean motionMean
    exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun s _ => mul_nonneg
      ((sampleProb_probability (I := I) depth n i).1 s).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · exact sum_nonneg fun w _ => by unfold normalizedWidth; positivity
  · intro t
    exact (sampledBinMean_tile_mass input charged speed code frame carry hc t).le

/-- A positive minimum segment length turns the total width bound into the
normalized charged-length estimate on p. 20. -/
theorem sampledBinMean_norm_le_length (wireLength : Active input charged → ℝ)
    {ellMin : ℝ} (hmin : 0 < ellMin) (hl : ∀ w, ellMin ≤ wireLength w) :
    Real.sqrt (Fintype.card (I → Deck depth)) * Real.sqrt
      (binEnergy (binMean input (sampledBin input charged speed code frame carry) (sampleProb depth n))) ≤
      (∑ w : Active input charged, normalizedWidth input charged w * wireLength w) / ellMin := by
  apply (sampledBinMean_norm_le_width input charged speed code frame carry hc).trans
  rw [le_div_iff₀ hmin, sum_mul]
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hl w) (by unfold normalizedWidth; positivity)

/-- The actual mean estimate with the charged length of the moved disjoint union
itself on the right, for every simultaneous choice of the pack motions. -/
theorem sampledBinMean_norm_le_chargedLength {Q : Type*} [PseudoMetricSpace Q]
    (place : ∀ i, PackSample (lattice 1) elliptic I depth n → (input i).layout.Site → Q)
    (ω : Fin copies → PackSample (lattice 1) elliptic I depth n)
    (wireLength : Active input charged → ℝ) {ellMin : ℝ} (hmin : 0 < ellMin)
    (hl : ∀ w, ellMin ≤ wireLength w)
    (hmove : ∀ (w : Active input charged) m, dist (place w.1 m ((input w.1).layout.src w.2.val))
      (place w.1 m ((input w.1).layout.dst w.2.val)) = wireLength w) :
    Real.sqrt (Fintype.card (I → Deck depth)) * Real.sqrt
      (binEnergy (binMean input (sampledBin input charged speed code frame carry) (sampleProb depth n))) ≤
      chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun e => (jointBin input (sampledBin input charged speed code frame carry) ω e).isSome) /
          copies / ellMin := by
  rw [normalized_joint_length input charged _ place ω wireLength
    (sampledBin_mask input charged speed code frame carry) hmove]
  exact sampledBinMean_norm_le_length input charged speed code frame carry hc wireLength hmin hl

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverSiteFiniteMotions
section
/-!
# Finite rational motions for the last rounding of an epoch

For each finite collection of positive lengths, use one rational table of
quaternion motions. Uniform frame mixing controls the open boundary test at
each length. Testing the **actual moved endpoints** against that event bounds
the chance that their rounded sites differ. The coefficient of the length
bound depends only on the base tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open BorderVNP.Cover.Frame Hecke MeasureTheory Finset Filter Set UpperHalfPlane
open scoped Topology ENNReal BoundedContinuousFunction

/-- Indicator for a wire remaining nonlocal after rounding. -/
noncomputable def roundingFailure (d : ℕ) (x y : Surface (d+1)) : ℝ := by
  classical
  exact if roundedSite d x = roundedSite d y then 0 else 1

private noncomputable def chartPosition (q : Cosets (lattice 1)) : ℍ :=
  (frameCoordinates (quotientRepresentative q)).1

private theorem chartPosition_preserving :
    MeasurePreserving chartPosition baseHaar (positionLaw 0) :=
  (measurePreserving_fst (μ := positionLaw 0) (ν := Epoch.angularHaar)).comp quotient_coordinates_preserving

private theorem chartPosition_continuous : ∀ᵐ q ∂baseHaar, ContinuousAt chartPosition q := by
  filter_upwards [quotientRepresentative_ae_continuous] with q hq
  exact (frameCoordinates.continuous.continuousAt.comp hq).fst

private theorem chartPosition_site (d : ℕ) (g : SL) (x : ℍ) :
    chartPosition (coset (lattice 1) (g*x.toSL2R)) =
      relativePosition d (projectPoint (d+1) (g • x)) := by
  change (gammaSL 1 (toBaseTile ((g*x.toSL2R) • I)) * (g*x.toSL2R)) • I =
    gammaSL 1 (toBaseTile (g • x)) • (g • x)
  simp [mul_smul]

private theorem positive_tolerance {J : Type*} [Fintype J] (r : J → ℝ) (h : ∀ j, 0 < r j) :
    ∃ δ > (0:ℝ), ∀ j, δ ≤ r j := by
  classical
  let s : Finset ℝ := insert (1 : ℝ) (Finset.univ.image r)
  have hn : s.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  refine ⟨s.min' hn,?_,fun j => min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r (Finset.mem_univ j)))⟩
  obtain h₁ | h₂ := Finset.mem_insert.mp (s.min'_mem hn)
  · rw [h₁]; norm_num
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h₂
    exact hj ▸ h j

/-- One finite rational motion table for a list of segment lengths. In every deeper
cover and for every pair of endpoints at the listed distance or less, the weight of
motions yielding distinct sites is at most the same host constant times the length. -/
theorem finite_rounding_motions : ∃ C ≥ (0:ℝ), ∀ {J : Type} [Fintype J] (r : J → ℝ),
    (∀ j, 0 < r j) → (∀ j, 4*r j ≤ 1) →
    ∃ (a m : ℕ) (w : Fin m → ℚ) (u : Fin m → SL) (hclear : ∀ i, Clears (u i) a),
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      ∀ j d (x y : Surface (d+1+2*a)), dist x y ≤ r j →
        ∑ i, (w i : ℝ) * roundingFailure d (surfaceMotion (hclear i) (d+1) x)
          (surfaceMotion (hclear i) (d+1) y) ≤ C*r j := by
  classical
  obtain ⟨K,hK,hT⟩ := surface_rounding_test
  let A := ((volume : Measure ℍ) (planeTile 0))⁻¹
  have hA : A ≠ ∞ := ENNReal.inv_ne_top.mpr (planeTile_volume_ne_zero 0)
  let C := A.toReal*K
  have hC : 0 ≤ C := mul_nonneg ENNReal.toReal_nonneg hK
  refine ⟨C+1,by positivity,?_⟩
  intro J _ r hr hsmall
  choose S hopen hnull hmass hcover using fun j => hT (r j) (hr j) (hsmall j)
  let B (j : J) := chartPosition ⁻¹' S j
  have hb (j : J) : MeasurableSet (B j) := chartPosition_preserving.measurable (hopen j).measurableSet
  have hfront (j : J) : baseHaar (frontier (B j)) = 0 := by
    apply CoverFrameMixing.chart_frontier_null chartPosition_preserving chartPosition_continuous
    apply le_zero_iff.mp
    exact (positionLaw_le 0 _).trans (by simp [hnull])
  have hm (j : J) : baseHaar.real (B j) ≤ C*r j := by
    have hx := chartPosition_preserving.measure_preimage (hopen j).measurableSet.nullMeasurableSet
    have hm' : baseHaar (B j) ≤ ENNReal.ofReal (C*r j) := by
      calc
        _ = positionLaw 0 (S j) := hx
        _ ≤ A * volume (S j) := positionLaw_le 0 _
        _ ≤ A * ENNReal.ofReal (K*r j) := by gcongr; exact hmass j
        _ = _ := by rw [show C*r j = A.toReal*(K*r j) by dsimp [C]; ring,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hA]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm').trans (by rw [ENNReal.toReal_ofReal (mul_nonneg hC (hr j).le)])
  obtain ⟨δ,hδ,hle⟩ := positive_tolerance r hr
  let I := Cosets (intersection (lattice 1) elliptic)
  have : Nonempty I := ⟨coset _ 1⟩
  have : Finite I := finite_elliptic_indices.1
  have : Finite (Cosets (intersection (lattice 1) elliptic⁻¹)) := finite_elliptic_indices.2
  let : Fintype I := Fintype.ofFinite _
  let : Fintype (Cosets (intersection (lattice 1) elliptic⁻¹)) := Fintype.ofFinite _
  have hstat (f : Cosets (lattice 1) →ᵇ ℝ) :
      ∫ x, operator (lattice 1) elliptic f x ∂baseHaar = ∫ x, f x ∂baseHaar := by
    have hi : Integrable f baseHaar := f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    exact Hecke.integral_average (lattice 1) _ elliptic (exact_position_frame_tile 0).1 (exact_position_frame_tile 0).2
      (positionFrameTile_mass 0) _ f.continuous.measurable hi
  have hden : Dense (Subgroup.closure ((lattice 1 : Set SL) ∪ {elliptic}) : Set SL) := by
    simpa [Set.union_comm, Set.singleton_union] using dense_generated
  obtain ⟨n,hn⟩ := (finite_frame_bins (lattice 1) elliptic baseHaar hstat hden B hb hfront hδ).exists
  let e := Fintype.equivFin (Samples I n)
  let v (s : Samples I n) := motion (step (lattice 1) elliptic) s.1.val s.2
  have hv (s : Samples I n) : Clears (v s) n := (clears_motion _ _).mono (Nat.le_of_lt_succ s.1.isLt)
  refine ⟨n,_,weight I n ∘ e.symm,v ∘ e.symm,fun i => hv _,fun i => weight_pos _ _,?_,?_⟩
  · exact (e.symm.sum_comp (weight I n)).trans (sum_weight _)
  · intro j d x y hxy
    rcases x with ⟨x⟩
    have hs (s : Samples I n) : roundingFailure d (surfaceMotion (hv s) (d+1) (projectPoint _ x))
        (surfaceMotion (hv s) (d+1) y) ≤ (B j).indicator (fun _ => (1:ℝ)) (coset _ (v s*x.toSL2R)) := by
      by_cases he : roundedSite d (surfaceMotion (hv s) (d+1) (projectPoint _ x)) =
          roundedSite d (surfaceMotion (hv s) (d+1) y)
      · simp [roundingFailure,he,Set.indicator]; split <;> norm_num
      · have hb' : coset (lattice 1) (v s*x.toSL2R) ∈ B j := by
          change chartPosition (coset (lattice 1) (v s*x.toSL2R)) ∈ S j
          rw [chartPosition_site d]
          apply hcover j d _ (surfaceMotion (hv s) (d+1) y)
          · exact (surfaceMotion_dist_le (hv s) (d+1) (projectPoint _ x) y).trans hxy
          · exact he
        simp [roundingFailure,he,Set.indicator_of_mem hb']
    have hmean := (abs_lt.mp (hn j x.toSL2R)).2
    have hsum : (∑ s : Samples I n, (weight I n s : ℝ) *
        roundingFailure d (surfaceMotion (hv s) (d+1) (projectPoint _ x)) (surfaceMotion (hv s) (d+1) y))
        ≤ wordMean (lattice 1) elliptic n x.toSL2R ((B j).indicator (fun _ => (1:ℝ))) :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hs s) (by exact_mod_cast (weight_pos n s).le)
    have reindex := e.symm.sum_comp (fun s => (weight I n s : ℝ) *
      roundingFailure d (surfaceMotion (hv s) (d+1) (projectPoint _ x)) (surfaceMotion (hv s) (d+1) y))
    apply reindex.trans_le
    linarith [hle j,hm j]

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverSiteRoundingSelection
section
/-!
# Choosing the final rounding motion of an epoch

The motion list is chosen using only the fixed finite set of lengths. For
any later pack, a joint choice of one listed motion per factor has rounded
nonlocal bit count bounded by a host constant times total charged length.
Zero-length segments contribute no failures, and all wires use the same
joint motion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset BorderVNP.Cover.Frame

/-- The failure of simultaneous site rounding on the product surface. -/
noncomputable def productRoundingFailure {q : ℕ} (d : ℕ) (x y : Fin q → Surface (d+1)) : ℝ := by
  classical
  exact if (fun i => roundedSite d (x i)) = (fun i => roundedSite d (y i)) then 0 else 1

private theorem product_failure_le {q : ℕ} (d : ℕ) (x y : Fin q → Surface (d+1)) :
    productRoundingFailure d x y ≤ ∑ i, roundingFailure d (x i) (y i) := by
  classical
  have hnon (i : Fin q) : 0 ≤ roundingFailure d (x i) (y i) := by
    unfold roundingFailure; split <;> norm_num
  unfold productRoundingFailure
  split_ifs with h
  · exact sum_nonneg fun i _ => hnon i
  · obtain ⟨i,hi⟩ : ∃ i, roundedSite d (x i) ≠ roundedSite d (y i) := by
      by_contra! hall
      exact h (funext hall)
    have hb := single_le_sum (fun k _ => hnon k) (mem_univ i)
    simpa [roundingFailure,hi] using hb

/-- A table chosen before the input network bounds the nonlocal charged width after
rounding. One selected product motion is applied to every endpoint of every wire. -/
theorem exists_rounding_choice : ∃ C ≥ (0:ℝ), ∀ {L : Type} [Fintype L] (r : L → ℝ),
    (∀ l, 0 ≤ r l) → (∀ l, 4*r l ≤ 1) →
    ∃ (a m : ℕ) (u : Fin m → SL) (hclear : ∀ i, Clears (u i) a),
      ∀ {W : Type*} [Fintype W] (q d : ℕ) (lengthClass : W → L) (width : W → ℝ),
        (∀ j, 0 ≤ width j) →
        ∀ x y : W → Fin q → Surface (d+1+2*a),
        (∀ j k, dist (x j k) (y j k) ≤ r (lengthClass j)) →
        ∃ σ : Fin q → Fin m,
          (∑ j, width j * productRoundingFailure d
            (fun k => surfaceMotion (hclear (σ k)) (d+1) (x j k))
            (fun k => surfaceMotion (hclear (σ k)) (d+1) (y j k))) ≤
          q*C * ∑ j, width j * r (lengthClass j) := by
  classical
  obtain ⟨C,hC,table⟩ := finite_rounding_motions
  refine ⟨C,hC,?_⟩
  intro L _ r hr hsmall
  let Pos := {l : L // 0 < r l}
  obtain ⟨a,m,w,u,hclear,hw,hw1,law⟩ := table (fun l : Pos => r l.val)
    (fun l => l.property) (fun l => hsmall l.val)
  refine ⟨a,m,u,hclear,?_⟩
  intro W _ q d lengthClass width hwid x y hdist
  let p (i : Fin m) : ℝ := w i
  have hp (i : Fin m) : 0 ≤ p i := by unfold p; exact_mod_cast (hw i).le
  have hp1 : ∑ i, p i = 1 := by unfold p; exact_mod_cast hw1
  let prob (σ : Fin q → Fin m) : ℝ := ∏ k, p (σ k)
  have hpσ (σ : Fin q → Fin m) : 0 ≤ prob σ := prod_nonneg fun k _ => hp _
  have htotal : ∑ σ, prob σ = 1 := by
    simp [prob, ← Fintype.prod_sum, hp1]
  let X (j : W) (k : Fin q) (i : Fin m) := surfaceMotion (hclear i) (d+1) (x j k)
  let Y (j : W) (k : Fin q) (i : Fin m) := surfaceMotion (hclear i) (d+1) (y j k)
  let F (j : W) (k : Fin q) (i : Fin m) := roundingFailure d (X j k i) (Y j k i)
  let U (j : W) (σ : Fin q → Fin m) :=
    productRoundingFailure d (fun k => X j k (σ k)) (fun k => Y j k (σ k))
  have hfactor (j : W) (k : Fin q) : ∑ i, p i * F j k i ≤ C*r (lengthClass j) := by
    by_cases h : r (lengthClass j) = 0
    · have he : x j k = y j k := dist_le_zero.mp (h ▸ hdist j k)
      simp [F,X,Y,roundingFailure,he,h]
    · exact law ⟨_,(hr _).lt_of_ne' h⟩ d (x j k) (y j k) (hdist j k)
  have hwire (j : W) : ∑ σ, prob σ * U j σ ≤ (q:ℝ)*C*r (lengthClass j) := by
    calc
      _ ≤ ∑ σ, prob σ * ∑ k, F j k (σ k) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (product_failure_le _ _ _) (hpσ σ)
      _ = ∑ k, ∑ i, p i * F j k i := by
        simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl
        intro k _
        exact Epoch.single_moment (fun (_ : Fin q) => p) (fun _ => hp1) k (F j k)
      _ ≤ ∑ _ : Fin q, C*r (lengthClass j) := sum_le_sum fun k _ => hfactor j k
      _ = _ := by simp [mul_assoc]
  let cost (σ : Fin q → Fin m) := ∑ j, width j * U j σ
  obtain ⟨σ,_,hσ⟩ := Epoch.exists_le_weighted prob cost hpσ htotal
  refine ⟨σ,hσ.trans ?_⟩
  calc
    _ = ∑ j, width j * ∑ τ, prob τ * U j τ := by
      simp_rw [cost,mul_sum]; rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro τ _
      ring
    _ ≤ ∑ j, width j * ((q:ℝ)*C*r (lengthClass j)) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hwire j) (hwid j)
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro j _; ring

end Cover

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0242
section


-- SOURCE OAI.Computability.BorderVNP.CoverSiteRoundingResult
section
/-!
# The final site-rounding estimates of Lemma 6.1

The last motion is fixed globally for the pack. Its positive nonlocal width
is the width of segments whose endpoints go to distinct sites. Each such
width contributes at both sites to the incidence histogram. The two bounds
below use exactly the same motion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset UpperHalfPlane BorderVNP.Cover.Frame

private theorem center_return : toBaseTile I = 1 := by
  let u := toBaseTile I
  have h := (toBaseTile_mem I).1 u
  have he : gammaSL 1 u • I = I := dist_le_zero.mp (by change dist (gammaSL 1 u • I) I ≤ dist (gammaSL 1 u • I) (gammaSL 1 u • I) at h; rwa [dist_self] at h)
  exact eq_one_of_fix u I he

/-- The site's own deck address is precisely the label used to define it. -/
theorem surfaceAddress_site (d : ℕ) (t : Deck (d+1)) : surfaceAddress d (deckSite d t) = t := by
  induction t using QuotientGroup.induction_on with
  | _ b =>
    change (((toBaseTile (gammaSL 1 b • I))⁻¹ : gamma 1) : Deck (d+1)) = _
    rw [toBaseTile_smul,center_return,one_mul,inv_inv]

/-- Rounding does not change the tile address. -/
theorem surfaceAddress_roundedSite (d : ℕ) (x : Surface (d+1)) :
    surfaceAddress d (roundedSite d x) = surfaceAddress d x := surfaceAddress_site d _

private theorem productRoundingFailure_mem {q : ℕ} (d : ℕ) (x y : Fin q → Surface (d+1)) :
    0 ≤ productRoundingFailure d x y ∧ productRoundingFailure d x y ≤ 1 := by
  classical
  unfold productRoundingFailure
  split_ifs <;> norm_num

/-- Joint site rounding bounds the nonlocal bits and the concentration of their two
endpoint incidences simultaneously. The first constant is independent of the length
list, the cover level, the motion denominator, and the network. -/
theorem site_rounding_bounds : ∃ C ≥ (0:ℝ), ∀ {L : Type} [Fintype L] (r : L → ℝ),
    (∀ l, 0 ≤ r l) → (∀ l, 4*r l ≤ 1) →
    ∃ (a m : ℕ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a),
    ∀ (q : ℕ) (ρ : ℝ), ∃ N : ℕ, ∀ d {W : Type*} [Fintype W] (ℓ : W → L) (w : W → ℝ),
      (∀ j, 0 ≤ w j) →
      ∀ (c : W → Fin q → Surface (d+2+2*a)) (p : W × Bool → Fin q → Surface (d+2+2*a)),
      (∀ j k, dist (p (j,false) k) (p (j,true) k) ≤ r (ℓ j)) →
      (∀ b k, dist (c b.1 k) (p b k) ≤ ρ) →
      ∃ σ : Fin q → Fin m,
      let out (b : W × Bool) (k : Fin q) := surfaceMotion (hu (σ k)) (d+2) (p b k)
      let keep (j : W) := w j * productRoundingFailure (d+1) (out (j,false)) (out (j,true))
      let centers (j : W) (k : Fin q) := addressAt (d+2+2*a) (by omega) (c j k)
      let ends (b : W × Bool) (k : Fin q) := surfaceAddress (d+1) (roundedSite (d+1) (out b k))
      (∑ j, keep j) ≤ q*C * ∑ j, w j * r (ℓ j) ∧
        tileConcentration (tileMass ends (fun b => keep b.1)) ≤
          2*N * tileConcentration (tileMass centers w) := by
  classical
  obtain ⟨C,hC,choice⟩ := exists_rounding_choice
  refine ⟨C,hC,?_⟩
  intro L _ r hnon hsmall
  obtain ⟨a,m,u,hu,hs⟩ := choice r hnon hsmall
  refine ⟨a,m,u,hu,?_⟩
  intro q ρ
  obtain ⟨N,hload⟩ := rounding_load_bounds ρ a q
  refine ⟨N,?_⟩
  intro d W _ ℓ w hw c p hd hr
  obtain ⟨σ,hσ⟩ := hs q (d+1) ℓ w hw (fun j => p (j,false)) (fun j => p (j,true)) hd
  refine ⟨σ,?_⟩
  intro out keep centers ends
  have hkeep (b : W × Bool) : 0 ≤ keep b.1 ∧ keep b.1 ≤ w b.1 := by
    have h := productRoundingFailure_mem (d+1) (out (b.1,false)) (out (b.1,true))
    exact ⟨mul_nonneg (hw _) h.1, (mul_le_mul_of_nonneg_left h.2 (hw _)).trans_eq (mul_one _)⟩
  have hl := (hload d (fun k => u (σ k)) (fun k => hu (σ k)) w (fun b => keep b.1) hw hkeep c p hr).2
  have he : ends = fun b k => surfaceAddress (d+1) (out b k) :=
    funext fun b => funext fun k => surfaceAddress_roundedSite (d+1) (out b k)
  rw [he]
  exact ⟨hσ,by simpa [centers,out,mul_comm (2:ℝ)] using hl⟩

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverSiteRoundingFinite
section
/-!
# Final rounding on any finite product of congruence surfaces

The frame motion table and tile loads are invariant under renaming the
coordinate set. This allows the same table to be used directly on a host
whose factors are indexed by the sign vectors of the crossing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset BorderVNP.Cover.Frame
open scoped Classical

/-- The bit recorded if the two endpoints round to distinct product sites. -/
noncomputable def coordinateRoundingFailure {I : Type*} (d : ℕ) (x y : I → Surface (d+1)) : ℝ :=
  if (fun i => roundedSite d (x i)) = (fun i => roundedSite d (y i)) then 0 else 1

private theorem rounding_reindex {I : Type*} {q : ℕ} (e : I ≃ Fin q) (d : ℕ) (x y : I → Surface (d+1)) :
    productRoundingFailure d (x ∘ e.symm) (y ∘ e.symm) = coordinateRoundingFailure d x y := by
  have he : (fun i => roundedSite d (x (e.symm i))) = (fun i => roundedSite d (y (e.symm i))) ↔
      (fun i => roundedSite d (x i)) = (fun i => roundedSite d (y i)) := by
    constructor
    · intro h; exact funext fun i => by simpa using congrFun h (e i)
    · intro h; exact funext fun i => congrFun h (e.symm i)
  simp only [productRoundingFailure,coordinateRoundingFailure,Function.comp_apply,he]

private theorem tileConcentration_reindex {E T U : Type*} [Fintype E] [Fintype T] [Fintype U]
    [DecidableEq T] [DecidableEq U] (e : T ≃ U) (loc : E → T) (w : E → ℝ) :
    tileConcentration (tileMass (e ∘ loc) w) = tileConcentration (tileMass loc w) := by
  have h (t) : tileMass (e ∘ loc) w (e t) = tileMass loc w t := by simp [tileMass]
  unfold tileConcentration Epoch.binEnergy
  rw [Fintype.card_congr e,← e.sum_comp (fun u => (tileMass (e ∘ loc) w u)^2)]
  simp only [h]

/-- A single finite Hecke table controls total rounded width and both endpoint
loads on every finite product, with the same constants on every level. -/
theorem finite_site_rounding_bounds : ∃ C ≥ (0:ℝ), ∀ {L : Type} [Fintype L] (r : L → ℝ),
    (∀ l, 0 ≤ r l) → (∀ l, 4*r l ≤ 1) →
    ∃ (a m : ℕ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a),
    ∀ (I : Type*) [Fintype I] (ρ : ℝ), ∃ N : ℕ, ∀ d {W : Type*} [Fintype W] (ℓ : W → L) (w : W → ℝ),
      (∀ j, 0 ≤ w j) →
      ∀ (c : W → I → Surface (d+2+2*a)) (p : W × Bool → I → Surface (d+2+2*a)),
      (∀ j k, dist (p (j,false) k) (p (j,true) k) ≤ r (ℓ j)) →
      (∀ b k, dist (c b.1 k) (p b k) ≤ ρ) →
      ∃ σ : I → Fin m,
      let out (b : W × Bool) (k : I) := surfaceMotion (hu (σ k)) (d+2) (p b k)
      let keep (j : W) := w j * coordinateRoundingFailure (d+1) (out (j,false)) (out (j,true))
      let centers (j : W) (k : I) := addressAt (d+2+2*a) (by omega) (c j k)
      let ends (b : W × Bool) (k : I) := surfaceAddress (d+1) (roundedSite (d+1) (out b k))
      (∑ j, keep j) ≤ Fintype.card I*C * ∑ j, w j * r (ℓ j) ∧
        tileConcentration (tileMass ends (fun b => keep b.1)) ≤
          2*N * tileConcentration (tileMass centers w) := by
  obtain ⟨C,hC,choose⟩ := site_rounding_bounds
  refine ⟨C,hC,?_⟩
  intro L _ r hr hsmall
  obtain ⟨a,m,u,hu,h⟩ := choose r hr hsmall
  refine ⟨a,m,u,hu,?_⟩
  intro I _ ρ
  let e := Fintype.equivFin I
  obtain ⟨N,hN⟩ := h (Fintype.card I) ρ
  refine ⟨N,?_⟩
  intro d W _ ℓ w hw c p hd hc
  obtain ⟨σ,hσ⟩ := hN d ℓ w hw (fun j => c j ∘ e.symm) (fun b => p b ∘ e.symm)
    (fun j k => hd j (e.symm k)) (fun b k => hc b (e.symm k))
  refine ⟨σ ∘ e,?_⟩
  intro out keep centers ends
  let key (l : ℕ) := e.arrowCongr (Equiv.refl (Deck l))
  have moved (b : W × Bool) (k : Fin (Fintype.card I)) :
      surfaceMotion (hu (σ k)) (d+2) (p b (e.symm k)) = out b (e.symm k) := by
    simp [out]
  have hk (j : W) : w j * productRoundingFailure (d+1)
      (fun k => surfaceMotion (hu (σ k)) (d+2) (p (j,false) (e.symm k)))
      (fun k => surfaceMotion (hu (σ k)) (d+2) (p (j,true) (e.symm k))) = keep j := by
    simp_rw [moved]; exact congrArg (w j * ·) (rounding_reindex e (d+1) (out (j,false)) (out (j,true)))
  dsimp only [Function.comp_apply] at hσ
  simp_rw [hk] at hσ
  refine ⟨hσ.1,?_⟩
  have hl := hσ.2
  simp_rw [moved] at hl
  change tileConcentration (tileMass (key (d+2) ∘ ends) (fun b => keep b.1)) ≤
    2*N * tileConcentration (tileMass (key (d+2+2*a) ∘ centers) w) at hl
  simpa only [tileConcentration_reindex] using hl

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundRecords
section
/-!
# Retained public and expanded records at the final site motion

Every old descriptor is tested at the moved location of its own incident site.
This treats both ends of a long uncharged cable separately. The motion has
boundedly many input tiles per output tile, and rounding preserves that tile
name.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open BorderVNP.Crossing BorderVNP.Shortening BorderVNP.Cover BorderVNP.Cover.Frame Finset
open scoped Classical

private theorem width_test_mono {E : Type*} [Fintype E] (f : E → ℕ) {s t : E → Prop}
    (h : ∀ x, s x → t x) : testedWidth f s ≤ testedWidth f t := by
  unfold testedWidth
  apply sum_le_sum
  intro x _
  by_cases hs : s x
  · simp [hs,h x hs]
  · simp [hs]

theorem localRecords_mono {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (ex : Bool) (prior payload : N.Site → ℕ) {s t : N.Site → Prop}
    (h : ∀ v, s v → t v) : localRecords N ex prior payload s ≤ localRecords N ex prior payload t := by
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (width_test_mono _ h)
    (width_test_mono _ (fun e => h (N.src e)))) (width_test_mono _ (fun e => h (N.dst e))))
      (width_test_mono _ (fun p => h (N.attach p)))

/-- One uniform per-tile record factor works for every candidate final motion, for both
public and expanded data, and includes all original boxes, ports, ends and histories. -/
theorem final_round_record_bounds (a : ℕ) (I : Type) [Fintype I] : ∃ C : ℕ, ∀ d (g : I → SL) (hg : ∀ i, Clears (g i) a)
    {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (x : N.Site → SurfaceHost I (d+2+2*a)) (prior payload : N.Site → ℕ) (ex : Bool)
    (M : ℕ), (∀ s, localRecords N ex prior payload (fun v =>
        (fun k => addressAt (d+2+2*a) (by omega) (x v k)) = s) ≤ M) →
    ∀ t, localRecords N ex prior payload (fun v =>
        (fun k => surfaceAddress (d+1) (roundedSite (d+1) (surfaceMotion (hg k) (d+2) (x v k)))) = t) ≤ C*M := by
  classical
  obtain ⟨C,hC⟩ := finite_product_motion_neighbors 0 a I
  refine ⟨C,?_⟩
  intro d g hg D P _ bits N x prior payload ex M hm t
  obtain ⟨sources,hin,_,hmem⟩ := hC d g hg
  let src (v : N.Site) (k : I) := addressAt (d+2+2*a) (by omega) (x v k)
  let dest (v : N.Site) (k : I) := surfaceAddress (d+1) (surfaceMotion (hg k) (d+2) (x v k))
  have he (v : N.Site) : src v ∈ sources (dest v) := hmem (fun k => x v k) (fun k => x v k) (by simp)
  simp only [surfaceAddress_roundedSite]
  change localRecords N ex prior payload (fun v => dest v = t) ≤ C*M
  calc
    _ ≤ localRecords N ex prior payload (fun v => src v ∈ sources t) :=
      localRecords_mono (s := fun v => dest v = t) (t := fun v => src v ∈ sources t)
        _ _ _ _ (fun v hv => hv ▸ he v)
    _ = _ := localRecords_near _ _ _ _ src (sources t)
    _ ≤ ∑ _s ∈ sources t, M := sum_le_sum (fun s _ => hm s)
    _ ≤ C*M := by simpa using Nat.mul_le_mul_right M (hin t)

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundInitial
section
/-!
# The site potential and its initial segment realization

The nonlocal site width `B` counts each active wire once. The incidence
histogram counts both ends. The subdivision of the actual input pack turns the
site potential into the two initial bounds used in the shortening recurrence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Epoch Finset
open scoped Classical

variable {D : ℕ} {P R I : Type*} [Fintype I] {bits : P → ℕ} {d : ℕ} {L h : ℝ}
  {p : Pack D P bits R} (s : SiteRoutes p I d L)

/-- Total nonlocal charged width of the site pack. -/
noncomputable def nonlocalWidth : ℝ := ∑ e, if s.active e then (p.layout.width e : ℝ) else 0

/-- Incidence concentration at the start and end sites of every active wire. -/
noncomputable def incidenceConcentration : ℝ := tileConcentration s.incidence

/-- The quantity `I = B + λ Xsite` of Lemma 6.1, evaluated on an actual pack. -/
noncomputable def potential (weight : ℝ) : ℝ := s.nonlocalWidth + weight * s.incidenceConcentration

/-- Nonlocal width and incidence concentration are both nonnegative. -/
theorem nonneg_width_concentration : 0 ≤ s.nonlocalWidth ∧ 0 ≤ s.incidenceConcentration := by
  refine ⟨sum_nonneg (fun _ _ => ?_),mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩
  split_ifs <;> positivity

/-- Initial length and concentration in the precise normalization expected by
`Shortening.exists_shortening_epoch`. Both estimates use the actual geodesic subdivision. -/
theorem initial_for_recurrence (hh : 0 < h) (hL : 0 ≤ L) {weight M : ℝ} (hweight : 0 < weight)
    (hM : s.potential weight ≤ M) :
    chargedLength (p.layout.subdivide (s.routes h)) (s.physical h) (fun j => s.active j.1) ≤ M*L ∧
    tileConcentration (s.midpointBits hh) ≤ M * (Fintype.card (Hop I L h) / weight) := by
  obtain ⟨hw,hx⟩ := s.nonneg_width_concentration
  change s.nonlocalWidth + weight * s.incidenceConcentration ≤ M at hM
  have h1 : s.nonlocalWidth ≤ M := by linarith [mul_nonneg hweight.le hx]
  have h2 : s.incidenceConcentration ≤ M / weight := (le_div_iff₀ hweight).mpr (by linarith)
  constructor
  · apply (s.chargedLength_subdivided hh).trans
    simpa only [nonlocalWidth,mul_comm L] using (mul_le_mul_of_nonneg_right h1 hL)
  have he : tileConcentration (s.midpointBits hh) ≤
      (Fintype.card (Hop I L h) : ℝ)*s.incidenceConcentration := s.initial_midpoint_concentration hh
  exact he.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans_eq (by ring))

/-- Subdivision preserves the exact tensor and bounds both modes of the physical record count
with one catalog-dependent constant. -/
theorem initial_tensor_records [Fintype P] [CommSemiring R] (prior payload : p.layout.Site → ℕ) :
    (s.subdivided h).tensor = p.tensor ∧
    ∀ (expanded : Bool) (M : ℕ), (∀ a : I → Deck (d+1), localRecords p.layout expanded prior payload
      (fun v => reduceMove d (s.origin v) = a) ≤ M) →
      ∀ b, 1 + localRecords (s.subdivided h).layout expanded
        (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0))
        (fun v => productAddress d (s.physical h v) = b) ≤
        (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L h)))*(1+M) := by
  refine ⟨s.tensor_subdivided h,?_⟩
  intro ex M hold b
  have hr := s.localRecords_subdivided_le (h := h) ex prior payload M hold b
  apply (Nat.add_le_add_left hr 1).trans
  rw [Nat.mul_add,Nat.mul_one]
  omega

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundWires
section
/-!
# The rounded active wire set and its endpoint histogram

Filtering the physical cable list by the old charge and then by the final
rounding event gives exactly the active edges of the new site realization.
The two Boolean labels in the rounding estimate are the actual two ends.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Cover BorderVNP.Shortening BorderVNP.Crossing Finset
open scoped Classical

variable {I : Type} [Fintype I] {d D : ℕ} {P R : Type*} {bits : P → ℕ} {p : Pack D P bits R}

/-- The physical site at the indicated end of a cable. -/
def endAt (N : Network D P bits) (e : N.Edge) (b : Bool) : N.Site :=
  if b then N.dst e else N.src e

/-- Active physical cables in the last segment pack. -/
abbrev Wires (p : Pack D P bits R) (ch : p.layout.Edge → Bool) := {e // ch e = true}

private theorem sum_wires {E A : Type*} [Fintype E] [AddCommMonoid A] (ch : E → Bool) (f : E → A) :
    (∑ e : {e // ch e = true}, f e.val) = ∑ e, if ch e then f e else 0 := by
  classical
  let F (e : E) := if ch e then f e else 0
  have hy : (∑ e : {e // ch e = true}, F e.val) = ∑ e : {e // ch e = true}, f e.val :=
    sum_congr rfl (fun e _ => by simp [F,e.property])
  have hn : (∑ e : {e // ¬ch e = true}, F e.val) = 0 := sum_eq_zero (fun e _ => by simp [F,e.property])
  change _ = ∑ e, F e
  rw [← Fintype.sum_subtype_add_sum_subtype (p := fun e => ch e = true) F,hy,hn,add_zero]

/-- Actual weighted length is a sum over the physically charged cable subtype. -/
theorem length_as_sum {l : ℕ} (pos : p.layout.Site → SurfaceHost I l)
    (ch : p.layout.Edge → Bool) :
    (∑ e : Wires p ch, (p.layout.width e.val : ℝ)*dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))) =
      chargedLength p.layout pos ch := sum_wires ch (fun e => (p.layout.width e : ℝ)*dist (pos (p.layout.src e)) (pos (p.layout.dst e)))

/-- Changing a rounded endpoint is exactly changing its tile address. -/
theorem failure_address (x y : SurfaceHost I (d+1)) :
    coordinateRoundingFailure d (fun k => x k) (fun k => y k) =
    if productAddress d x = productAddress d y then 0 else 1 := by
  classical
  unfold coordinateRoundingFailure
  congr 1
  apply propext
  constructor
  · intro h
    funext k
    have hk := congrArg (surfaceAddress d) (congrFun h k)
    simpa only [productAddress,surfaceAddress_roundedSite] using hk
  · intro h
    funext k
    exact congrArg (deckSite d) (congrFun h k)

variable {L : ℝ}

/-- The returned width and histogram are exactly those of the rounded site realization.
This also counts the source and destination separately for a directed cable. -/
theorem final_wire_identities (pos : p.layout.Site → SurfaceHost I (d+1)) (ch : p.layout.Edge → Bool)
    (s : SiteRoutes p I d L)
    (hs : ∀ v, reduceMove d (s.origin v) = productAddress d (pos v))
    (hc : ∀ e, s.active e ↔ ch e ∧ productAddress d (pos (p.layout.src e)) ≠ productAddress d (pos (p.layout.dst e))) :
    let keep (e : Wires p ch) := (p.layout.width e.val : ℝ)*coordinateRoundingFailure d
      (fun k => pos (p.layout.src e.val) k) (fun k => pos (p.layout.dst e.val) k)
    let ends (b : Wires p ch × Bool) (k : I) := surfaceAddress d
      (roundedSite d (pos (endAt p.layout b.1.val b.2) k))
    s.nonlocalWidth = ∑ e, keep e ∧ s.incidence = tileMass ends (fun b => keep b.1) := by
  classical
  let a (v : p.layout.Site) := productAddress d (pos v)
  let f (e : p.layout.Edge) := (p.layout.width e : ℝ) * coordinateRoundingFailure d
    (fun k => pos (p.layout.src e) k) (fun k => pos (p.layout.dst e) k)
  have hf (e : p.layout.Edge) : (if s.active e then (p.layout.width e : ℝ) else 0) =
      if ch e then f e else 0 := by
    dsimp [f]; rw [failure_address]
    split_ifs <;> simp_all
  constructor
  · change (∑ e, if s.active e then (p.layout.width e : ℝ) else 0) = ∑ e : Wires p ch, f e.val
    rw [sum_wires]; exact sum_congr rfl (fun e _ => hf e)
  · funext t
    simp only [SiteRoutes.incidence, SiteRoutes.sourceAddress, hs, tileMass, surfaceAddress_roundedSite,
      Fintype.sum_prod_type, Fintype.sum_bool, endAt, Bool.false_eq_true, ↓reduceIte, sum_add_distrib]
    have H (site : p.layout.Edge → p.layout.Site) :
        (∑ e : s.Active, if a (site e.val) = t then (p.layout.width e.val : ℝ) else 0) =
          ∑ e : Wires p ch, if a (site e.val) = t then f e.val else 0 := by
      rw [sum_wires s.active (fun e => if a (site e) = t then (p.layout.width e : ℝ) else 0),
        sum_wires ch (fun e => if a (site e) = t then f e else 0)]
      apply sum_congr rfl
      intro e _
      by_cases h : a (site e) = t
      · simpa only [h,ite_true] using hf e
      · simp [h]
    rw [add_comm]
    exact congrArg₂ (· + ·) (H p.layout.dst) (H p.layout.src)

/-- Physical midpoint population on the last segment pack, including its actual depth. -/
noncomputable def midpointMass {l : ℕ} (hl : 0 < l) (pos : p.layout.Site → SurfaceHost I l)
    (ch : p.layout.Edge → Bool) :=
  tileMass (fun e : Wires p ch => fun k => addressAt l hl
    (surfaceMidpoint (pos (p.layout.src e.val)) (pos (p.layout.dst e.val)) k)) (fun e => (p.layout.width e.val : ℝ))

end Epoch.Round

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundFinish
section
/-!
# Final motion and site realization of an actual pack

The length-to-site coefficient is fixed before the finite length alphabet.
The site budget is chosen before that alphabet as well. All bounds on width,
incidence, and retained public or expanded records refer to the same motion
and to the same algebraic pack, including its unchanged coefficient tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Cover BorderVNP.Cover.Frame BorderVNP.Shortening BorderVNP.Crossing Finset
open scoped Classical

/-- The final physical site realization. Its type pins the underlying tensor to the given
input segment pack. The level loss and all concentration and record factors are uniform
over cover depth and network size. -/
theorem final_site_rounding :
    ∃ C ≥ (0:ℝ), ∀ (I : Type) [Fintype I] (h : ℝ), ∃ L > (0:ℝ),
    (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) → s ∈ allowedMoves I L) ∧
    ∀ {T : Type} [Fintype T] (r : T → ℝ), (∀ j, 0 ≤ r j) → (∀ j, 4*r j ≤ 1) → (∀ j, r j ≤ h) →
    ∃ (a m N H : ℕ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a),
    ∀ d {D : ℕ} {P R : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits R)
      (pos : p.layout.Site → SurfaceHost I (d+2+2*a)) (ch : p.layout.Edge → Bool)
      (tag : Wires p ch → T),
      (∀ e : Wires p ch, dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val)) = r (tag e)) →
    ∃ (σ : I → Fin m) (s : SiteRoutes p I (d+1) L),
      let moved (v : p.layout.Site) := productMotion (d+2) (Equiv.refl _) (fun k => hu (σ k)) (pos v)
      (∀ v k, s.site v k = roundedSite (d+1) (moved v k)) ∧
      (∀ e, s.active e ↔ ch e ∧ productAddress (d+1) (moved (p.layout.src e)) ≠
        productAddress (d+1) (moved (p.layout.dst e))) ∧
      s.nonlocalWidth ≤ Fintype.card I*C*chargedLength p.layout pos ch ∧
      s.incidenceConcentration ≤ 2*N*tileConcentration (midpointMass (by omega) pos ch) ∧
      ∀ (ex : Bool) (prior payload : p.layout.Site → ℕ) (M : ℕ),
        (∀ t, localRecords p.layout ex prior payload (fun v => (fun k =>
          addressAt (d+2+2*a) (by omega) (pos v k)) = t) ≤ M) →
        ∀ t, localRecords p.layout ex prior payload (fun v => reduceMove (d+1) (s.origin v) = t) ≤ H*M := by
  classical
  obtain ⟨C,hC,hchoose⟩ := finite_site_rounding_bounds
  refine ⟨C,hC,?_⟩
  intro I _ h
  obtain ⟨L,hL,hgen,hroutes⟩ := rounded_site_routes (I := I) h
  refine ⟨L,hL,hgen,?_⟩
  intro T _ r hr h4 hlen
  obtain ⟨a,m,u,hu,hn⟩ := hchoose r hr h4
  obtain ⟨N,select⟩ := hn (I := I) (max h 0)
  obtain ⟨H,hload⟩ := final_round_record_bounds a I
  refine ⟨a,m,N,H,u,hu,?_⟩
  intro d D P R _ bits p pos ch tag he
  let w (e : Wires p ch) := (p.layout.width e.val : ℝ)
  let center (e : Wires p ch) := surfaceMidpoint (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))
  let ends (b : Wires p ch × Bool) := pos (endAt p.layout b.1.val b.2)
  have hab (e : Wires p ch) (k : I) : dist (ends (e,false) k) (ends (e,true) k) ≤ r (tag e) :=
    (PiLp.dist_apply_le _ _ k).trans_eq (he e)
  have hne (b : Wires p ch × Bool) (k : I) : dist (center b.1 k) (ends b k) ≤ max h 0 := by
    apply (PiLp.dist_apply_le (center b.1) (ends b) k).trans
    obtain ⟨e,t⟩ := b
    have hh := hlen (tag e)
    have hm := surfaceMidpoint_dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))
    rw [he e] at hm
    cases t
    · change dist _ (pos (p.layout.src e.val)) ≤ _
      rw [hm.1]; linarith [hr (tag e),le_max_left h 0]
    · change dist _ (pos (p.layout.dst e.val)) ≤ _
      rw [hm.2]; linarith [hr (tag e),le_max_left h 0]
  obtain ⟨σ,hwidth,hinc⟩ := select d tag w (fun _ => Nat.cast_nonneg _) (fun e k => center e k)
    (fun b k => ends b k) hab hne
  let moved (v : p.layout.Site) := productMotion (d+2) (Equiv.refl _) (fun k => hu (σ k)) (pos v)
  have hshort (e : p.layout.Edge) (hc : ch e) : dist (moved (p.layout.src e)) (moved (p.layout.dst e)) ≤ h :=
    (productMotion_dist_le _ _ _ _ _).trans ((he ⟨e,hc⟩).le.trans (hlen (tag ⟨e,hc⟩)))
  obtain ⟨s,hs,hc,hsites⟩ := hroutes p moved ch hshort
  obtain ⟨hb,hx⟩ := final_wire_identities moved ch s hs hc
  refine ⟨σ,s,hsites,hc,?_,?_,?_⟩
  · rw [hb,← length_as_sum pos ch]
    simpa [← he,w,ends,endAt,moved,productMotion] using hwidth
  · unfold SiteRoutes.incidenceConcentration
    rw [hx]
    convert! hinc using 1
  · intro ex prior payload M hM t
    simp only [hs]
    have hz := hload d (fun k => u (σ k)) (fun k => hu (σ k)) p.layout pos prior payload ex M hM t
    simp only [surfaceAddress_roundedSite] at hz
    convert! hz using 2

end Epoch.Round

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochQuotientRecords
section
/-! # Uniform tile caps for the quotient-sewn physical layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Cover Epoch Finset SeedIntervals
open scoped Classical

variable {D m d : ℕ} [NeZero D] {I B : Type} [Fintype I] [Fintype B]
    {K : Type*} [Field K] {P : Type*} {bits : P → ℕ}

variable (p : Pack D P bits K) (bin : p.layout.Edge → Option ((I → Deck (d+1)) × B))
    (perm : Fin D → Equiv.Perm ((I → Deck (d+1)) × B)) (e : PaidIdentity K D m) (positive : p.layout.Edge → Bool)
    (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))) (q : Counts e p bin perm)

/-- Each old-side hook end and its new-side attachment lie within a uniform
distance. This estimate applies also to hooks of zero width. -/
theorem Placement.hook_attachment_distance {h ν : ℝ} (hν : 0 ≤ ν)
    (fits : g.fits p bin perm positive h ν) :
    let t := partition p.layout bin perm m
    let G := seedNetwork e _ (p := pieces (m := m) p bin perm) t (bundle p.layout bin perm m positive) q
    ∀ k, dist (g.old (oldHookSite (layout p.layout bin perm m) t.selected k))
      (g.postSites p bin perm e positive q (.inr ((t.parallel G).attach k))) ≤ 2*h + ν/4*h := by
  intro t G k
  obtain ⟨⟨a,u⟩,rfl⟩ := t.portIndex.surjective k
  let C := g.chart a
  let π := g.project a
  let v := (G a).attach u
  let x := (G a).position v
  let z := (bundle p.layout bin perm m positive a).terminal u
  have ho : g.old (oldHookSite (layout p.layout bin perm m) t.selected (t.includePort a u)) =
      π (g.lift a u) := by
    refine Eq.trans ?_ (g.projects a u).symm
    cases u <;> rfl
  have hn : g.postSites p bin perm e positive q (.inr ((t.parallel G).attach (t.includePort a u))) =
      π (C.atSite x) :=
    congrArg (fun s => g.postSites p bin perm e positive q (.inr s)) (t.attach_include G a u)
  rw [show t.portIndex ⟨a,u⟩ = t.includePort a u from rfl,ho,hn]
  apply (g.nonexpanding a _ _).trans
  have ht := dist_triangle (g.lift a u) (C.atTerminal z) C.center
  rw [Epoch.SeedChart.dist_atTerminal_center C (fits.1 a).1] at ht
  have hx := Epoch.SeedChart.dist_atSite_center C (fits.1 a).1 x ((G a).in_ball v)
  have hd := dist_triangle (g.lift a u) C.center (C.atSite x)
  rw [dist_comm C.center (C.atSite x)] at hd
  have hz := mul_le_mul_of_nonneg_left (fits.1 a).2 (show 0 ≤ ν/4 by positivity)
  linarith only [hd,ht,hx,fits.2 a u,(fits.1 a).2,hz]

theorem nearby_tiles {ρ : ℝ} :
    ∃ V : ℕ, ∀ d, ∃ near : (I → Deck (d+1)) → Finset ((I → Deck (d+1))),
      (∀ t, (near t).card ≤ V) ∧ ∀ x y : SurfaceHost I (d+1), dist x y ≤ ρ →
      productTileName d x ∈ near (productTileName d y) := by
  obtain ⟨V,hV⟩ := quotient_seed_neighbors (I := I) (B := Unit) ρ
  refine ⟨V,?_⟩
  intro d
  obtain ⟨near,hin,_,hm⟩ := hV d
  refine ⟨fun t => (near t).image Prod.fst,fun t => card_image_le.trans (by simpa using hin t),?_⟩
  exact fun x y hd => mem_image_of_mem _ (hm x y hd ())

/-- One constant controls the physical descriptor and expanded-record counts
after the simultaneous replacements at every depth. Only the chart fit, the
actual input-midpoint addresses, and the donor seed center's tile are supplied.
All incidence and finite-neighborhood bounds are discharged geometrically. -/
theorem physical_quotient_record_cap (hm : 0 < m) (h ν : ℝ) (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ C : ℕ, ∀ d, ∀ {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
        (bin : p.layout.Edge → Option ((I → Deck (d+1)) × B)) (perm : Fin D → Equiv.Perm ((I → Deck (d+1)) × B))
        (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))),
      g.fits p bin perm positive h ν →
      ∀ (oldMid : p.layout.Edge → SurfaceHost I (d+1)),
      (∀ c a, bin c = some a → a.1 = productTileName d (oldMid c) ∧
        dist (oldMid c) (g.old (p.layout.src c)) ≤ dist (g.old (p.layout.src c)) (g.old (p.layout.dst c))/2) →
      (∀ a, (perm 0 a).1 = productTileName d (g.project a (g.chart a).center)) →
      ∀ (q : Counts e p bin perm) (expanded : Bool) (prior payload : p.layout.Site → ℕ) (M : ℕ),
      (∀ o, localRecords p.layout expanded prior payload (fun v => productTileName d (g.old v) = o) ≤ M) →
      let t := partition p.layout bin perm m
      let b := bundle p.layout bin perm m positive
      let j := blocks p.layout bin perm m
      ∀ o, 1 + localRecords (physical p bin perm e positive q) expanded
        (sewnPrior e j (p := pieces (m := m) p bin perm) t b q prior)
        (sewnPayload e j (p := pieces (m := m) p bin perm) t b q payload)
        (fun v => productTileName d (g.postSites p bin perm e positive q v) = o) ≤ C * (1+M) := by
  classical
  let ρ := 2*h + ν/4*h
  have hr : h ≤ ρ := by dsimp [ρ]; nlinarith only [hh,mul_nonneg hν hh]
  obtain ⟨V,hV⟩ := nearby_tiles (I := I) (ρ := ρ)
  obtain ⟨L,hL⟩ := quotient_seed_neighbors (I := I) (B := B) ρ
  let S := L * Fintype.card B
  let U := 1 + V + S*V
  refine ⟨1+(3*Fintype.card (Band D)+profilePayloadBound e)*U+S*profileDescriptorBound e,?_⟩
  intro d P _ bits p bin perm positive g fits oldMid hmid hctr q expanded prior payload M hcap t b j o
  obtain ⟨neighbor,hcard,hmem⟩ := hV d
  obtain ⟨seeds,hseeds,_,hseedmem⟩ := hL d
  let near := (seeds o).map (perm 0).symm.toEmbedding
  let tiles := insert o (neighbor o ∪ (seeds o).biUnion (fun a => neighbor a.1))
  have hnear (a : (I → Deck (d+1)) × B) : a ∈ near ↔ perm 0 a ∈ seeds o := by simp [near]
  have htiles : tiles.card ≤ U := by
    have hbi := card_biUnion_le (s := seeds o) (t := fun a => neighbor a.1)
    have hs : (∑ a ∈ seeds o, (neighbor a.1).card) ≤ S*V :=
      (sum_le_sum (s := seeds o) fun a _ => hcard a.1).trans (by simpa using Nat.mul_le_mul_right V (hseeds o))
    have hi := card_insert_le o (neighbor o ∪ (seeds o).biUnion (fun a => neighbor a.1))
    have hu := card_union_le (neighbor o) ((seeds o).biUnion (fun a => neighbor a.1))
    have hn := hcard o
    dsimp only [tiles,U]
    omega
  have hncard : near.card ≤ S := (card_map _).le.trans (hseeds o)
  let tile := fun v => productTileName d (g.old v)
  let post := fun v => productTileName d (g.postSites p bin perm e positive q v) = o
  apply physical_records_le p bin perm e hm positive q expanded prior payload tile tiles near post
    M U S hcap htiles hncard
  · intro v hv
    exact (show tile v = o from hv) ▸ mem_insert_self _ _
  · intro k hk
    have he := hmem _ _ (g.hook_attachment_distance p bin perm e positive q hν fits k)
    change productTileName d _ = o at hk
    rw [hk] at he
    exact mem_insert_of_mem (mem_union_left _ he)
  · intro a v hv
    let G := seedNetwork e j (p := pieces (m := m) p bin perm) t b q
    let x := g.project a ((g.chart a).atSite ((G a).position v))
    have hd : dist x (g.project a (g.chart a).center) ≤ ρ :=
      (g.nonexpanding a _ _).trans ((Epoch.SeedChart.dist_atSite_center _ (fits.1 a).1 _ ((G a).in_ball v)).trans
        ((fits.1 a).2.trans hr))
    have he := hseedmem _ x ((dist_comm _ _).le.trans hd) (perm 0 a).2
    rw [←hctr,show productTileName d x = o from hv] at he
    exact (hnear a).mpr he
  · intro c a ha hc
    obtain ⟨ht,hd⟩ := hmid c (perm 0 a) hc
    have hlen := g.bin_length c (perm 0 a) hc
    have hb : dist (g.old (p.layout.src c)) (oldMid c) ≤ ρ := by
      rw [dist_comm]; linarith only [hd,hlen,(fits.1 (perm 0 a)).2,hr]
    have he := hmem _ _ hb
    rw [←ht] at he
    exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨_,(hnear a).mp ha,he⟩))

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPhysicalRows
section
/-!
# Both shortening estimates on the actual output at a quotient level

The paid identity fixes a length-saving factor and a scale before any
round is prepared. After choosing the round's relative bins, minimum length
and motion list, its coefficient is independent of the absolute tile count,
input fan-in, and profile counts. The only additive term is proportional to
the number of tiles, from discarding the incomplete pools.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch Cover SeedIntervals Finset
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type} [Fintype I]

/-- Tile-normalized Euclidean norm of a finite population. -/
noncomputable def tileNorm {T : Type*} [Fintype T] (f : T → ℝ) :=
  Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy f)

/-- Dividing each population by the positive input multiplicity divides
the actual concentration by the same multiplicity. -/
theorem tileNorm_div {T : Type*} [Fintype T] (f : T → ℝ) {k : ℝ} (hk : 0 < k) :
    tileNorm (fun t => f t / k) = tileNorm f / k := by
  have hE : binEnergy (fun t => f t / k) = binEnergy f / k^2 := by
    simp only [binEnergy, div_pow, sum_div]
  rw [tileNorm, tileNorm, hE, Real.sqrt_div (show 0 ≤ binEnergy f from sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hk.le,
    mul_div_assoc]

variable {B : Type} [Fintype B] {d : ℕ} {P : Type*} {bits : P → ℕ}

/-- The output coordinate X, using only positive-length charged cables,
counted in tiles of their physical quotient midpoints. -/
noncomputable def Placement.outputConcentration
    (p : Pack D P bits K) (bin : p.layout.Edge → Option ((I → Deck (d+1)) × B))
    (perm : Fin D → Equiv.Perm ((I → Deck (d+1)) × B)) (e : PaidIdentity K D m)
    (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1)))
    (q : Counts e p bin perm) : ℝ :=
  let tile := fun x => productTileName d (g.outputMidpoint p bin perm e positive q x)
  tileNorm fun o => testedWidth (physical p bin perm e positive q).width (g.inTile p bin perm e positive q tile o)

set_option maxHeartbeats 1500000 in
/-- A uniform coefficient for both lines of (6.3) at one prepared round.
The mean factor may be the inverse of its minimum positive segment
length, and the motion factor comes from its bounded tile predecessors.
The same estimates hold on every realized branch in every sufficiently
deep quotient satisfying the displayed input midpoint and bin identities. -/
theorem physical_rows (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ {B : Type} [Fintype B]
      (meanFactor motionFactor : ℝ), 0 ≤ meanFactor → 0 ≤ motionFactor →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (d k : ℕ), 0 < k → ∀ {P : Type*} {bits : P → ℕ}
      (p : Pack D P bits K) (bin : p.layout.Edge → Option ((I → Deck (d+1)) × B))
      (perm : Fin D → Equiv.Perm ((I → Deck (d+1)) × B)) (positive : p.layout.Edge → Bool)
      (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))), g.fits p bin perm positive h ν →
      ∀ (oldMid : p.layout.Edge → SurfaceHost I (d+1)) (addr : p.layout.Edge → ((I → Deck (d+1)) × B)),
      (∀ c a, bin c = some a → addr c = a ∧ a.1 = productTileName d (oldMid c) ∧
        dist (oldMid c) (g.old (p.layout.src c)) ≤ dist (g.old (p.layout.src c)) (g.old (p.layout.dst c))/2) →
      (∀ a, (perm 0 a).1 = productTileName d (g.project a (g.chart a).center)) →
      ∀ (mean : ((I → Deck (d+1)) × B) → ℝ) (Xmax V : ℝ), 0 ≤ Xmax →
        (Fintype.card (I → Deck (d+1)) : ℝ) ≤ V →
        let W := g.input p bin perm / k
        W / 2 ≤ matchedLength perm (fun a => 2*(g.chart a).radius) mean →
        Real.sqrt (Fintype.card (I → Deck (d+1))) * Real.sqrt (binEnergy mean) ≤ meanFactor * W →
        Real.sqrt (Fintype.card (I → Deck (d+1))) *
          Real.sqrt (binEnergy fun a => count p.layout bin a / k - mean a) ≤ motionFactor * Xmax / Real.sqrt k →
        ∀ q : Counts e p bin perm,
        g.result e p bin perm positive q / k ≤ max 0 (1-(ν/2)/2) * W +
          C * (Real.sqrt k)⁻¹ * Xmax + C * V ∧
        g.outputConcentration p bin perm e positive q / k ≤ C * (W + (Real.sqrt k)⁻¹ * Xmax) := by
  obtain ⟨ν,hν,h,hh,length⟩ := normalized_length (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro B _ u v hu hv
  obtain ⟨M,locality⟩ := physical_midpoint_support (I := I) (B := B) e h ν hh.le hν.le
  let G : ℝ := ((1 + profileWidthBound e : ℕ) : ℝ) *
    Real.sqrt (((M * Fintype.card B : ℕ) : ℝ) * M)
  let E := (ν/2) * ((D : ℝ) * (2*h * Real.sqrt (Fintype.card B)))
  let R := (ν/2) * ((Fintype.card B : ℝ) * (2*h * (D*m : ℕ)))
  let C := max (max (E*v) R) (max (G*u) (G*v))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hC : 0 ≤ C := (mul_nonneg hE hv).trans ((le_max_left ..).trans (le_max_left ..))
  have hEv : E*v ≤ C := (le_max_left ..).trans (le_max_left ..)
  have hR : R ≤ C := (le_max_right ..).trans (le_max_left ..)
  have hGu : G*u ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hGv : G*v ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,hC,?_⟩
  intro d k hk P bits p bin perm positive g fits oldMid addr hbin hctr mean X V hX hV W half hmean dev q
  let T := I → Deck (d+1)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  let t := (Real.sqrt k)⁻¹
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hw : 0 ≤ W := by
    apply div_nonneg _ hk'.le
    unfold Placement.input chargedLength
    apply sum_nonneg
    intro x _; split_ifs <;> positivity
  obtain ⟨near,hin,hout,hs⟩ := locality d
  obtain ⟨hret,hhook,hnew⟩ := hs p bin perm positive g fits oldMid addr hbin hctr q
  let tile := fun x => productTileName d (g.outputMidpoint p bin perm e positive q x)
  have hlen := length p bin perm positive g fits k hk' mean _ half dev q
  have hconc := normalized_concentration p bin perm e hm positive g q tile addr
    (fun c a hc => (hbin c a hc).1) near hret hhook hnew (M*Fintype.card B) M hin (fun a => by
      apply le_trans _ (hout a)
      apply Nat.le_of_eq
      apply congrArg Finset.card
      ext o
      simp) mean hk' hmean dev
  let n := fun o => (testedWidth (physical p bin perm e positive q).width (g.inTile p bin perm e positive q tile o) : ℝ)
  change tileNorm (fun o => n o / k) ≤ G * (u*W + v*X/Real.sqrt k) at hconc
  rw [tileNorm_div n hk'] at hconc
  have hsum : (∑ a, (2*(g.chart a).radius) * (D*m : ℕ)) ≤
      (Fintype.card T : ℝ) * ((Fintype.card B : ℝ) * (2*h * (D*m : ℕ))) := by
    calc
      _ ≤ ∑ _ : T × B, 2*h * (D*m : ℕ) := sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num)) (Nat.cast_nonneg _)
      _ = _ := by simp [Fintype.card_prod]; ring
  have hsum0 : 0 ≤ ∑ a, (2*(g.chart a).radius) * (D*m : ℕ) :=
    sum_nonneg fun a _ => mul_nonneg (mul_nonneg (by norm_num) (fits.1 a).1) (Nat.cast_nonneg _)
  have hround : (ν/2) * ((∑ a, (2*(g.chart a).radius) * (D*m : ℕ)) / k) ≤ C*V := by
    have hr0 : 0 ≤ R := by dsimp [R]; positivity
    calc
      _ ≤ (ν/2) * ((Fintype.card T : ℝ) * ((Fintype.card B : ℝ) * (2*h * (D*m : ℕ)))) :=
        mul_le_mul_of_nonneg_left ((div_le_self hsum0 hk1).trans hsum) (by positivity)
      _ = R * Fintype.card T := by dsimp [R]; ring
      _ ≤ R * V := mul_le_mul_of_nonneg_left hV hr0
      _ ≤ C * V := mul_le_mul_of_nonneg_right hR ((Nat.cast_nonneg _).trans hV)
  constructor
  · refine hlen.trans (add_le_add (add_le_add ?_ ?_) hround)
    · exact mul_le_mul_of_nonneg_right (le_max_right ..) hw
    · calc
        _ = E*v * t * X := by dsimp [E,t]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEv ht) hX
  · change tileNorm n / k ≤ _
    refine hconc.trans ?_
    calc
      _ = G*u * W + (G*v)*(t*X) := by dsimp [t]; ring
      _ ≤ C * W + C*(t*X) :=
        add_le_add (mul_le_mul_of_nonneg_right hGu hw) (mul_le_mul_of_nonneg_right hGv (mul_nonneg ht hX))
      _ = _ := by ring

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPlacedStep
section
/-!
# Placed packs and one physical node of an epoch

A node combines the concrete valued networks of its children. Its selector
histogram indexes the output and its measured coordinates are evaluated
from the same quotient placements and edge widths used to prove the two
shortening estimates. Input midpoints may be specified by the geodesic
subdivision, and new midpoints are chosen on the sewn quotient segments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Crossing Epoch Packing CombiningStep Finset
open scoped Classical

/-- A pack at a specified cover level with its actual quotient sites, public
charge mask, and midpoints for the tile population. -/
structure PlacedPack (D : ℕ) (P : Type) (bits : P → ℕ) (K : Type*) (I : Type) [Fintype I] (d : ℕ) where
  /-- The physical layout and its local coefficient tables. -/
  pack : Pack D P bits K
  /-- Quotient sites occupied by its vertices. -/
  site : pack.layout.Site → SurfaceHost I (d+1)
  /-- All designated charged edges, including coincident ones. -/
  charged : pack.layout.Edge → Bool
  /-- The chosen midpoint of each cable. -/
  midpoint : pack.layout.Edge → SurfaceHost I (d+1)

variable {D m d d' k : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {I : Type} [Fintype I]

namespace PlacedPack

variable (p : PlacedPack D P bits K I d)

/-- Unnormalized total charged length W. -/
noncomputable def length : ℝ := chargedLength p.pack.layout p.site p.charged

/-- Only positive-length charged edges contribute to the population of
the tile of their chosen midpoint. -/
def occupies (t : I → Deck (d+1)) (c : p.pack.layout.Edge) : Prop :=
  p.charged c = true ∧ p.site (p.pack.layout.src c) ≠ p.site (p.pack.layout.dst c) ∧
    productTileName d (p.midpoint c) = t

/-- The unnormalized intermediate concentration X of this pack. -/
noncomputable def concentration : ℝ := tileNorm fun t => testedWidth p.pack.layout.width (p.occupies t)

/-- Both measured quantities are nonnegative on every actual branch. -/
theorem nonneg : 0 ≤ p.length ∧ 0 ≤ p.concentration := by
  refine ⟨sum_nonneg fun c _ => ?_,mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩
  split_ifs <;> positivity

end PlacedPack

variable [NeZero D] [Field K] {B : Type} [Fintype B]

/-- An actual combining operation on the disjoint union of the child packs.
Its data may depend on all the previously selected public histories. -/
structure PlacedStep (m : ℕ) (B : Type) [Fintype B] (d' : ℕ) (child : Fin k → PlacedPack D P bits K I d) where
  /-- Measured bin tag of each cable after moving the disjoint children. -/
  bin : (parallelPacks (fun i => (child i).pack)).layout.Edge → Option ((I → Deck (d'+1)) × B)
  /-- Signed direction permutations used by the pool allocation. -/
  perm : Fin D → Equiv.Perm ((I → Deck (d'+1)) × B)
  /-- The carried orientation of each cable in this union. -/
  positive : (parallelPacks (fun i => (child i).pack)).layout.Edge → Bool
  /-- Input placements after the chosen motions and the new seed charts. -/
  placed : Placement (m := m) (parallelPacks fun i => (child i).pack) bin perm I (SurfaceHost I (d'+1))

namespace PlacedStep

variable {child : Fin k → PlacedPack D P bits K I d} (s : PlacedStep m B d' child)
variable (e : PaidIdentity K D m)

/-- This operation's attained joint histogram indices. -/
abbrev Index := Counts e (parallelPacks fun i => (child i).pack) s.bin s.perm

/-- The measured pack of a public output histogram. -/
noncomputable def result (q : s.Index e) : PlacedPack D (Fin k × P) (fun z => bits z.2) K I d' where
  pack := output e _ s.bin s.perm s.positive (0,false) q
  site := s.placed.postSites _ s.bin s.perm e s.positive q
  charged := postMask _ s.bin s.perm e s.positive q
  midpoint := s.placed.outputMidpoint _ s.bin s.perm e s.positive q

/-- The measured length agrees with the first physical row's coordinate. -/
theorem length_result (q : s.Index e) : (s.result e q).length =
    s.placed.result e _ s.bin s.perm s.positive q := rfl

set_option maxHeartbeats 1200000 in
/-- The midpoint concentration agrees with the second physical row's coordinate. -/
theorem concentration_result (q : s.Index e) : (s.result e q).concentration =
    s.placed.outputConcentration _ s.bin s.perm e s.positive q := rfl

set_option maxHeartbeats 1200000 in
/-- Summing these very same measured output packs preserves the arbitrary
tensor of the disjoint input children, with arbitrary outside connections. -/
theorem tensor_sum (x : Ports fun z : Fin k × P => bits z.2) :
    (parallelPacks (fun i => (child i).pack)).tensor x =
      ∑ q : s.Index e, (s.result e q).pack.tensor x :=
  by
    refine (exact_sum e _ s.bin s.perm s.positive (0,false) x).trans ?_
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext q
    simp

/-- Geometric conservation for each oriented child cable. Motion may discard
a charge tag on a coincident cable, whose contribution to length is zero. -/
def KeepsLength : Prop :=
  ∀ i (c : (child i).pack.layout.Edge),
    (if (s.bin ⟨i,c⟩).isSome then
      dist (s.placed.old ⟨i,(child i).pack.layout.src c⟩) (s.placed.old ⟨i,(child i).pack.layout.dst c⟩)
    else 0) = (if (child i).charged c then dist ((child i).site ((child i).pack.layout.src c))
      ((child i).site ((child i).pack.layout.dst c)) else 0)

omit [Field K] in
/-- Cablewise preservation identifies the moved union's total W with
the sum of the lengths of the actual children. -/
theorem input_length (keeps : s.KeepsLength) :
    s.placed.input _ s.bin s.perm = ∑ i, (child i).length := by
  unfold Placement.input PlacedPack.length chargedLength
  let cost (c : Σ i, (child i).pack.layout.Edge) : ℝ :=
    if (s.bin c).isSome then ((child c.1).pack.layout.width c.2 : ℝ) *
      dist (s.placed.old ⟨c.1,(child c.1).pack.layout.src c.2⟩)
        (s.placed.old ⟨c.1,(child c.1).pack.layout.dst c.2⟩) else 0
  refine (Fintype.sum_sigma cost).trans ?_
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro c _
  dsimp only [cost]
  simpa only [mul_ite, mul_zero] using congrArg (((child i).pack.layout.width c : ℝ) * ·) (keeps i c)

end PlacedStep
end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundPlacedInitial
section
/-!
# Starting a physical epoch at the actual subdivided site pack

The initial midpoint of each charged subsegment is the projection of its
catalog frame center. Only positive-length segments enter the population
used by the combining step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Shortening.CombiningStep BorderVNP.Epoch BorderVNP.Crossing Finset
open scoped Classical

variable {D d : ℕ} {I P : Type} [Fintype I] {R : Type*} [CommSemiring R]
  {bits : P → ℕ} {L h : ℝ} {p : Pack D P bits R} (s : SiteRoutes p I d L)

/-- The physical input pack, with its true retained sites and translated catalog midpoints. -/
noncomputable def initialPlacedPack (hh : 0 < h) : PlacedPack D P bits R I d where
  pack := s.subdivided h
  site := s.physical h
  charged e := s.active e.1
  midpoint e := if he : s.active e.1 then productProjection (d+1)
    (translatePoint (s.origin (p.layout.src e.1)) (framedHop hh
      (s.step e.1 he,⟨e.2.val,s.hop_index he e.2⟩)).center)
    else surfaceMidpoint (s.physical h ((s.subdivided h).layout.src e)) (s.physical h ((s.subdivided h).layout.dst e))

private theorem pop_le (hh : 0 < h) (t : I → Deck (d+1)) :
    (testedWidth (s.initialPlacedPack hh).pack.layout.width ((s.initialPlacedPack hh).occupies t) : ℝ) ≤
      s.midpointBits hh t := by
  classical
  let F (e : p.layout.Edge) := if he : s.active e then
    ∑ j : Fin (hopCount L h), if s.segmentAddress hh ⟨e,he⟩ j = t then (p.layout.width e : ℝ) else 0 else 0
  have hF : (∑ e, F e) = s.midpointBits hh t := by
    rw [← Fintype.sum_subtype_add_sum_subtype (p := fun e => s.active e = true) F]
    have hn : (∑ e : {e // ¬ s.active e = true}, F e.val) = 0 :=
      sum_eq_zero (fun e _ => by simp [F,e.property])
    rw [hn,add_zero]
    apply sum_congr rfl
    intro e _
    simp [F,e.property]
  rw [← hF]
  unfold testedWidth
  push_cast
  change (∑ x : Σ e, Fin ((s.routes h).interior e + 1), if (s.initialPlacedPack hh).occupies t x then (p.layout.width x.1 : ℝ) else 0) ≤ _
  rw [Fintype.sum_sigma]
  apply sum_le_sum
  intro e _
  by_cases he : s.active e
  · have hn : (s.routes h).interior e + 1 = hopCount L h := by simp [routes,he,hopCount]
    simp only [F,he,reduceDIte]
    rw [← Equiv.sum_comp (finCongr hn) (fun j => if s.segmentAddress hh ⟨e,he⟩ j = t then (p.layout.width e : ℝ) else 0)]
    apply sum_le_sum
    intro j _
    by_cases ho : (s.initialPlacedPack hh).occupies t ⟨e,j⟩
    · have ht := ho.2.2
      change productTileName d (if hh' : s.active e then _ else _) = t at ht
      simp only [he,reduceDIte] at ht
      have haddr : s.segmentAddress hh ⟨e,he⟩ (finCongr hn j) = t := ht
      change (if (s.initialPlacedPack hh).occupies t ⟨e,j⟩ then (p.layout.width e : ℝ) else 0) ≤
        (if s.segmentAddress hh ⟨e,he⟩ (finCongr hn j) = t then (p.layout.width e : ℝ) else 0)
      simp only [ho,haddr,ite_true,le_refl]
    · simp [ho]
      split_ifs <;> positivity
  · simp only [F,he]
    have hn (j : Fin ((s.routes h).interior e + 1)) : ¬(s.initialPlacedPack hh).occupies t ⟨e,j⟩ :=
      fun hh' => he hh'.1
    simp [hn]

/-- Actual input coordinates for the recurrence. The input tensor is exactly the
site pack tensor. The initial concentration omits any geometrically coincident edge. -/
theorem initial_placed_bounds (hh : 0 < h) (hL : 0 ≤ L) {weight M : ℝ} (hw : 0 < weight)
    (hM : s.potential weight ≤ M) :
    (s.initialPlacedPack hh).pack.tensor = p.tensor ∧ (s.initialPlacedPack hh).length ≤ M*L ∧
    (s.initialPlacedPack hh).concentration ≤ M * (Fintype.card (Hop I L h) / weight) := by
  obtain ⟨hlen,hx⟩ := s.initial_for_recurrence hh hL hw hM
  refine ⟨s.tensor_subdivided h,hlen,le_trans ?_ hx⟩
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  exact sum_le_sum (fun t _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (s.pop_le hh t) 2)

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPlacedMeasurements
section
/-!
# Measured inputs to a physical shortening node

A verified motion contributes its bin mean, matching guarantee, midpoint
tile names, and measured deviation. These data give the two recurrence
rows with the actual arithmetic average and maximum over the node's own
children. All these hypotheses concern the motion and the original wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedStep

open Crossing Cover CombiningStep Epoch SeedIntervals Packing Finset
open scoped Classical

variable {D m d d' k : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type} [Fintype I]
    {P B : Type} {bits : P → ℕ} [Fintype B] {child : Fin k → PlacedPack D P bits K I d}

/-- The largest midpoint concentration among the actual children. -/
noncomputable def childMaximum (child : Fin k → PlacedPack D P bits K I d) (hk : 0 < k) : ℝ :=
  univ.sup' ⟨⟨0,hk⟩,mem_univ _⟩ fun i => (child i).concentration

/-- Measurements and exact geometric identifications for the publicly
chosen motions, before sorting or inserting any profile. -/
structure Measurements (s : PlacedStep m B d' child) (hk : 0 < k) (h ν u v : ℝ) where
  /-- Actual integer-count bin means, including the uniform deck shift. -/
  mean : ((I → Deck (d'+1)) × B) → ℝ
  /-- Chosen midpoints of the moved input cables, used for address lookup. -/
  oldMid : (parallelPacks fun i => (child i).pack).layout.Edge → SurfaceHost I (d'+1)
  /-- Public address of each moved cable when it participates in the matching. -/
  addr : (parallelPacks fun i => (child i).pack).layout.Edge → ((I → Deck (d'+1)) × B)
  /-- The selected motions preserve all width-weighted distances cable by cable. -/
  keeps : s.KeepsLength
  /-- Endpoint lifts in the selected bins fit the canonical chart. -/
  fits : s.placed.fits _ s.bin s.perm s.positive h ν
  /-- The midpoint tag agrees with the actual address and is within half the cable length. -/
  midpoint : ∀ c a, s.bin c = some a → addr c = a ∧ a.1 = productTileName d' (oldMid c) ∧
    dist (oldMid c) (s.placed.old ((parallelPacks fun i => (child i).pack).layout.src c)) ≤
    dist (s.placed.old ((parallelPacks fun i => (child i).pack).layout.src c))
      (s.placed.old ((parallelPacks fun i => (child i).pack).layout.dst c)) / 2
  /-- A seed and its signed direction permutations retain the same center tile. -/
  center : ∀ a, (s.perm 0 a).1 = productTileName d' (s.placed.project a (s.placed.chart a).center)
  /-- The true motion mean covers at least half of the input's average length. -/
  half : (s.placed.input _ s.bin s.perm / k) / 2 ≤ matchedLength s.perm
    (fun a => 2*(s.placed.chart a).radius) mean
  /-- The exact tile marginal and minimum segment length bound the mean norm. -/
  norm : Real.sqrt (Fintype.card (I → Deck (d'+1))) * Real.sqrt (binEnergy mean) ≤
    u * (s.placed.input _ s.bin s.perm / k)
  /-- Equation (6.2) for the publicly chosen motions of these children. -/
  deviation : Real.sqrt (Fintype.card (I → Deck (d'+1))) *
    Real.sqrt (binEnergy fun a => count (parallelPacks fun i => (child i).pack).layout s.bin a / k - mean a) ≤
      v * childMaximum child hk / Real.sqrt k

/-- A stage coefficient chosen before the quotient levels, the fan-in, the
child states and all their histograms. -/
def Calibration (e : PaidIdentity K D m) (I B : Type) [Fintype I] [Fintype B] (h ν u v C : ℝ) : Prop :=
      ∀ {P : Type} {bits : P → ℕ} {d d' k : ℕ} (hk : 0 < k)
      (child : Fin k → PlacedPack D P bits K I d) (s : PlacedStep m B d' child),
      Measurements s hk h ν u v → ∀ (V : ℝ), (Fintype.card (I → Deck (d'+1)) : ℝ) ≤ V →
      ∀ q : s.Index e,
      let W := (∑ i, (child i).length) / k
      let X := childMaximum child hk
      (s.result e q).length / k ≤ max 0 (1-(ν/2)/2) * W + C * (Real.sqrt k)⁻¹ * X + C * V ∧
      (s.result e q).concentration / k ≤ C * (W + (Real.sqrt k)⁻¹ * X)

/-- The two exact recurrence rows for measured physical nodes, with the
saving and scale chosen before the relative bins and before all levels. -/
theorem measured_rows (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ (B : Type) [Fintype B]
      (u v : ℝ), 0 ≤ u → 0 ≤ v → ∃ C : ℝ, 0 ≤ C ∧
      Calibration e I B h ν u v C := by
  obtain ⟨ν,hν,h,hh,uniform⟩ := physical_rows (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro B _ u v hu hv
  obtain ⟨C,hC,bound⟩ := uniform (B := B) u v hu hv
  refine ⟨C,hC,?_⟩
  intro P bits d d' k hk child s data V hV q W X
  let z : Fin k := ⟨0,hk⟩
  have hX : 0 ≤ childMaximum child hk := by
    unfold childMaximum
    exact (PlacedPack.nonneg (child z)).2.trans
      (Finset.le_sup' (s := (Finset.univ : Finset (Fin k))) (fun i => (child i).concentration) (mem_univ z))
  have h := bound d' k hk _ s.bin s.perm s.positive s.placed data.fits
    data.oldMid data.addr data.midpoint data.center data.mean _ V hX hV data.half data.norm data.deviation q
  rw [s.input_length data.keeps] at h
  exact h

end Shortening.PlacedStep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenRetable
section
/-! # Replaying a public geometric step after specialization

A placed pack has quotient coordinates, charged wires and midpoints that
are independent of its scalar tables. The fixed geometric program can
choose its moves on reference-field packs and the finite field can use
those very choices on the same public layouts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000

namespace Shortening

open Crossing Epoch CombiningStep
open scoped Classical

variable {D d next k m : ℕ} {P I B : Type} [Fintype I] [Fintype B] {bits : P → ℕ}
variable {K E : Type*}

/-- Give a publicly placed pack new scalar tables on its existing layout. -/
def PlacedPack.retable (p : PlacedPack D P bits K I d) (t : p.pack.layout.Tables E) :
    PlacedPack D P bits E I d where
  pack := ⟨p.pack.layout,t⟩
  site := p.site
  charged := p.charged
  midpoint := p.midpoint

variable [Field K] [Field E] [NeZero D] {child : Fin k → PlacedPack D P bits K I d}
variable (step : PlacedStep m B next child) (t : ∀ i, (child i).pack.layout.Tables E)

/-- Retain the chosen bin, permutation, orientation and quotient charts on
every old wire, including the selected lifts at both ends of each seed. -/
noncomputable def PlacedStep.retable : PlacedStep m B next (fun i => (child i).retable (t i)) where
  bin := step.bin
  perm := step.perm
  positive := step.positive
  placed := ⟨step.placed.old,step.placed.chart,step.placed.project,step.placed.lift,
    step.placed.nonexpanding,step.placed.projects,step.placed.bin_length,step.placed.invariant⟩

variable (e : PaidIdentity K D m) (y : e.Entry → E)
variable (hy : ∀ f : MvPolynomial e.Entry ℤ,
  MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)

/-- A reduction keeps the entire original geometric output on each attained
histogram. Only the scalar tables are replaced. -/
theorem PlacedStep.retable_result (q : step.Index e) :
    (step.retable t).result (e.specialize y hy) q =
      (step.result e q).retable ((step.retable t).result (e.specialize y hy) q).pack.table := rfl

/-- Hence the same charge and concentration estimates apply over the
selected finite field, using the original reference-field constants. -/
theorem PlacedStep.retable_measures (q : step.Index e) :
    ((step.retable t).result (e.specialize y hy) q).length = (step.result e q).length ∧
    ((step.retable t).result (e.specialize y hy) q).concentration = (step.result e q).concentration :=
  ⟨rfl,rfl⟩

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTaggedStep
section
/-! # Conditioned input entries on the very same step as the physical pack geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Packing PlacedStep
open scoped BigOperators Classical

variable {D b m : ℕ} {P : Type} {bits : P → ℕ} {Team Param Gadget E : Type*}
    [Fintype Team] [Fintype Param]

/-- The conditioned table and its original power words, on a prescribed
public network. The choice of the underlying network is external to the
private entries and is fixed by the adaptive geometry. -/
structure Tracked (Team Param Gadget : Type*) [Fintype Team] [Fintype Param] (b : ℕ)
    (N : Network D P bits) where
  /-- The passing or rejection record and scalar counts at every local input. -/
  tags : N.Tables (Entry Param Gadget)
  /-- Individual original power positions remain available at their owning boxes. -/
  words : PowerWords Team Param Gadget b N tags

namespace Tracked

variable {N : Network D P bits}

private theorem univ_eq {X : Type*} (f g : Fintype X) :
    @Finset.univ X f = @Finset.univ X g :=
  congrArg (@Fintype.elems X) (Subsingleton.elim f g)

/-- A conditioned public pack interpreted over its true parameter ring. -/
noncomputable def valued [CommSemiring E] (values : Gadget → E)
    (t : Tracked Team Param Gadget b N) : Pack D P bits (MvPolynomial Param E) :=
  ⟨N, fun v z x => interpret values (t.tags v z x)⟩

variable {k : ℕ} {I : Type} [Fintype I] {B : Type} [Fintype B] {l l' : ℕ}
    [Field E] [NeZero D] (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    {child : Fin k → PlacedPack D P bits E I l} (step : PlacedStep m B l' child)
    (input : ∀ i, Tracked Team Param Gadget b (child i).pack.layout)

/-- The same move, permuted bins, selected prefixes and profile choices as
the given physical step, now evaluating the conditioned private tables. -/
noncomputable def output (q : step.Index e) :
    Tracked (Fin k × Team) Param Gadget b (step.result e q).pack.layout := by
  let src := parallelPacks (fun i => (⟨(child i).pack.layout,(input i).tags⟩ :
    Pack D P bits (Entry Param Gadget)))
  let w := PowerWords.parallel (fun i => (input i).tags) (fun i => (input i).words)
  exact ⟨(roundTags src step.bin step.perm e position step.positive (0,false) q).table,
    roundWords src step.bin step.perm e position step.positive (0,false) w q⟩

set_option maxHeartbeats 1500000 in
/-- Each attained histogram gets exactly its mathematical weight after
conditioning. In particular the admissible histogram indices do not depend
on the private factors, the live pin, or the scalar values they read. -/
theorem sum_output (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i)
    (x : Ports fun z : Fin k × P => bits z.2) :
    (∏ i, ((input i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : step.Index e, ((output e position step input q).valued values).tensor x := by
  let src := parallelPacks (fun i => (⟨(child i).pack.layout,(input i).tags⟩ :
    Pack D P bits (Entry Param Gadget)))
  refine (Network.parallel_value (fun i => (child i).pack.layout)
    (fun i v z y => interpret values ((input i).tags v z y)) x).symm.trans ?_
  refine (roundTags_sum src step.bin step.perm e position step.positive (0,false) values lookup x).trans ?_
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact univ_eq _ _

end Tracked
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEpochTransport
section
/-! # Tagged initial wire subdivision and the flat batch numbering between epochs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Adaptive Packing
open scoped BigOperators Classical

variable {D k b : ℕ} {P Team Team' Param Gadget : Type} [Fintype Team] [Fintype Team']
    [Fintype Param] {bits : P → ℕ} {N : Network D P bits}
    {tags : N.Tables (Entry Param Gadget)}

namespace PowerWords

/-- Renumbering the batch labels does not change a single polynomial factor. -/
noncomputable def relabel (w : PowerWords Team Param Gadget b N tags) (batch : Team' ≃ Team) :
    PowerWords Team' Param Gadget b N tags where
  site s := w.site (batch s.1, s.2)
  selected v z x s := w.selected v z x (batch s.1,s.2)
  located v z x s h := w.located v z x (batch s.1,s.2) h
  exact v z x := by
    refine (w.exact v z x).trans ?_
    exact Fintype.sum_equiv (batch.symm.prodCongr (Equiv.refl (Param × Fin b))) _ _
      (fun s => by simp [slotPower])

/-- At a subdivision vertex, only the retained original sites read a
power word. Every new site is an equality check with zero exponents. -/
noncomputable def subdivide (w : PowerWords Team Param Gadget b N tags) (routes : Network.WireRoutes N) :
    PowerWords Team Param Gadget b (N.subdivide routes) (N.subdivideTables routes tags) where
  site s := Sum.inl (w.site s)
  selected := by
    rintro (old | new) z x s
    · exact decide (N.subdivideTables routes
        (fun v a y => if w.selected v a y s then (1 : ℕ) else 0) (.inl old) z x ≠ 0)
    · exact false
  located v z x s h := by
    rcases v with old | new
    · change decide ((if w.selected old _ _ s then (1:ℕ) else 0) ≠ 0) = true at h
      have pass (bit : Bool) : decide ((if bit then (1:ℕ) else 0) ≠ 0) = true → bit = true := by
        cases bit <;> simp
      exact congrArg Sum.inl (w.located old _ _ s (pass _ h))
    · contradiction
  exact v z x := by
    rcases v with old | new
    · refine (w.exact old _ _).trans ?_
      apply Finset.sum_congr rfl
      intro s _
      change slotPower s (w.selected old _ _ s) =
        slotPower s (decide ((if w.selected old _ _ s then (1:ℕ) else 0) ≠ 0))
      cases w.selected old _ _ s <;> rfl
    · change (counters (if _ then (1 : Entry Param Gadget) else 0)).1 = ∑ s, slotPower s false
      rw [guard_noPower]
      simp

end PowerWords

namespace Tracked

/-- Install the actual initial subdivision used by the physical epoch. -/
noncomputable def subdivide (t : Tracked Team Param Gadget b N) (routes : Network.WireRoutes N) :
    Tracked Team Param Gadget b (N.subdivide routes) :=
  ⟨N.subdivideTables routes t.tags, t.words.subdivide routes⟩

/-- Subdivision commutes with interpretation, including at all added Boolean guards. -/
theorem subdivide_tensor {E : Type*} [CommSemiring E]
    (t : Tracked Team Param Gadget b N) (routes : Network.WireRoutes N)
    (values : Gadget → E) (x : Ports bits) :
    ((t.subdivide routes).valued values).tensor x = (t.valued values).tensor x := by
  refine Eq.trans ?_ (N.value_subdivide routes (t.valued values).table x)
  apply congrArg (fun T : (N.subdivide routes).Tables (MvPolynomial Param E) => (N.subdivide routes).value T x)
  funext v z y
  rcases v with old | new
  · rfl
  · change interpret values (if _ then 1 else 0) = (if _ then 1 else 0)
    split <;> simp_all

variable {steps : ℕ} {M : Network D (Port k P steps) (width bits k steps)}

/-- The flat child numbering of the public input and output fields. Sites
and internal wires are identical, so only the external slot reads change. -/
noncomputable def flat (t : Tracked Team Param Gadget b M) :
    Tracked Team Param Gadget b (flattenPack steps (⟨M,t.tags⟩ : Pack D _ _ (Entry Param Gadget))).layout := by
  let selected := (flattenPack steps (⟨M,t.words.selected⟩ : Pack D _ _ (PowerSlot Team Param b → Bool))).table
  exact ⟨(flattenPack steps (⟨M,t.tags⟩ : Pack D _ _ (Entry Param Gadget))).table,
    ⟨t.words.site, selected, fun v _ _ w h => t.words.located v _ _ w h, fun v _ _ => t.words.exact v _ _⟩⟩

/-- Every free slot still names its own original copy after flattening the pack. -/
theorem flat_tensor {E : Type*} [CommSemiring E] (t : Tracked Team Param Gadget b M)
    (values : Gadget → E) (x : Ports (fun q : Fin (k^steps) × P => bits q.2)) :
    (t.flat.valued values).tensor x = (t.valued values).tensor (nestedPorts bits k steps x) := rfl

end Tracked
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSew
section
/-! # Closing paired external bits at the actual stored host sites

The two occurrences of an exterior bit share one position in a cable.
Consecutive bit positions may occupy a single cable when both attachment
sites agree throughout the interval. A cable may also be a loop. The old
vertex boxes remain in place and each occurrence of a free bit continues
to read the slot at its own vertex.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening CellEntries
open scoped Classical BigOperators

variable {D : ℕ} {P Free Cable : Type} [Fintype Cable]

/-- The public partition of stored input slots into free bits and the two
ordered ends of each interval of exterior wires. -/
structure Bundle (N : Network D P (fun _ => 1)) (Free Cable : Type) (width : Cable → ℕ) where
  /-- The physical port for each remaining input and each linked endpoint bit. -/
  ports : Free ⊕ (Bool × (Σ c, Fin (width c))) ≃ P
  /-- Actual stored host of the low-team or high-team end of a cable. -/
  endpoint : Cable → Bool → N.Site
  atEnd : ∀ c side j, N.attach (ports (.inr (side,⟨c,j⟩))) = endpoint c side

namespace Bundle

variable {width : Cable → ℕ} {N : Network D P (fun _ => 1)} (B : Bundle N Free Cable width)

/-- The exterior cable goes directly between its two stored attachments.
Coincident attachments retain the same cable assignment at both occurrences. -/
def layout : Network D Free (fun _ => 1) where
  Site := N.Site
  Edge := N.Edge ⊕ Cable
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim N.src (fun c => B.endpoint c false)
  dst := Sum.elim N.dst (fun c => B.endpoint c true)
  width := Sum.elim N.width width
  attach f := N.attach (B.ports (.inl f))
  position := N.position
  in_ball := N.in_ball

/-- Read a free input or the indexed bit of a shared exterior cable. -/
def slotValue (x : Ports (fun _ : Free => 1)) (y : Ports width) :
    Free ⊕ (Bool × (Σ c, Fin (width c))) → Fin 1 → Bool
  | .inl f => x f
  | .inr (_,⟨c,j⟩) => fun _ => y c j

/-- Assignment to the ports of the original compressed pack. -/
def joined (x : Ports (fun _ : Free => 1)) (y : Ports width) : Ports (fun _ : P => 1) :=
  fun p => slotValue x y (B.ports.symm p)

def localSlot (v : N.Site)
    (z : ∀ e : {e : B.layout.Edge // B.layout.src e = v ∨ B.layout.dst e = v},
      Fin (B.layout.width e.val) → Bool)
    (x : {f : Free // B.layout.attach f = v} → Fin 1 → Bool) :
    (s : Free ⊕ (Bool × (Σ c, Fin (width c)))) → N.attach (B.ports s) = v → Fin 1 → Bool
  | .inl f, h => x ⟨f,h⟩
  | .inr (false,⟨c,j⟩), h => fun _ => z ⟨.inr c,Or.inl ((B.atEnd c false j).symm.trans h)⟩ j
  | .inr (true,⟨c,j⟩), h => fun _ => z ⟨.inr c,Or.inr ((B.atEnd c true j).symm.trans h)⟩ j

/-- Each unchanged local table reads its original incident cables and the
appropriate stored positions in its external interval cables. -/
def tables {R : Type*} (T : N.Tables R) : B.layout.Tables R := fun v z x =>
  T v (fun e => z ⟨.inl e.val,e.property⟩) (fun p =>
    B.localSlot v z x (B.ports.symm p.val) ((congrArg N.attach (B.ports.apply_symm_apply _)).trans p.property))

private theorem localSlot_shared (a : B.layout.Assignment) (x : Ports (fun _ : Free => 1))
    (v : N.Site) (s : Free ⊕ (Bool × (Σ c, Fin (width c)))) (h : N.attach (B.ports s) = v) :
    B.localSlot v (fun e => a e.val) (fun p => x p.val) s h =
      slotValue x (fun c => a (.inr c)) s := by
  rcases s with f | ⟨side,c,j⟩
  · rfl
  · cases side <;> rfl

/-- For a complete cable assignment the local table reads both exterior
occurrences from exactly the bit shared by their two stored sites. -/
theorem read {R : Type*} (T : N.Tables R) (a : B.layout.Assignment) (x : Ports (fun _ : Free => 1))
    (v : N.Site) : B.layout.read (B.tables T) a x v =
      N.read T (fun e => a (.inl e)) (B.joined x (fun c => a (.inr c))) v := by
  apply congrArg (T v (fun e => a (.inl e.val)))
  funext p
  exact B.localSlot_shared a x v (B.ports.symm p.val) _

/-- Sewing the compressed pack sums once over each external bit, for
every fixed setting of the literal and index slots. -/
theorem value {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports (fun _ : Free => 1)) :
    B.layout.value (B.tables T) x = ∑ y : Ports width, N.value T (B.joined x y) := by
  let eqv : B.layout.Assignment ≃ Ports width × N.Assignment :=
    (Equiv.sumPiEquivProdPi (fun e : N.Edge ⊕ Cable => Fin (Sum.elim N.width width e) → Bool)).trans
      (Equiv.prodComm _ _)
  let term := fun y : Ports width × N.Assignment => ∏ v, N.read T y.2 (B.joined x y.1) v
  have hs : B.layout.value (B.tables T) x = ∑ y, term y := by
    unfold Network.value
    apply Fintype.sum_equiv eqv _ _
    intro a
    apply Finset.prod_congr rfl
    intro v _
    exact B.read T a x v
  exact hs.trans (Fintype.sum_prod_type term)

/-- The unary use bits continue to be owned by their original boxes. Each
owner's read uses the same free and paired cable positions as its tag. -/
def words {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}
    {tags : N.Tables (Entry Param Gadget)} (w : PowerWords Team Param Gadget b N tags) :
    PowerWords Team Param Gadget b B.layout (B.tables tags) where
  site := w.site
  selected := B.tables w.selected
  located v _ _ i h := w.located v _ _ i h
  exact v _ _ := w.exact v _ _

/-- The actual sewn layout with all conditioned factors and unary readers. -/
def tracked {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}
    (t : Tracked Team Param Gadget b N) : Tracked Team Param Gadget b B.layout :=
  ⟨B.tables t.tags,B.words t.words⟩

/-- Sewing preserves the full formal parameter-polynomial expansion under
every assignment to the gadget values. -/
theorem tracked_tensor {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [CommSemiring E]
    {b : ℕ} (t : Tracked Team Param Gadget b N) (values : Gadget → E) (x : Ports (fun _ : Free => 1)) :
    ((B.tracked t).valued values).tensor x =
      ∑ y : Ports width, (t.valued values).tensor (B.joined x y) :=
  B.value (t.valued values).table x

end Bundle
end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewVolume
section
/-! # Record and wire costs of exterior interval sewing

A shared cable contributes one descriptor at each of its two actual ends.
Expanded weights also charge the whole width at each end. Sewing leaves
the old local boxes, cables, histories, and their payloads in place.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P Free Cable : Type} [Fintype Cable] {width : Cable → ℕ}
variable {N : Network D P (fun _ => 1)} (B : Bundle N Free Cable width)

/-- The cost of the stored site histories and internal network before charging external ports. -/
noncomputable def boxCableRecords {P : Type} {bits : P → ℕ} (G : Network D P bits) (expanded : Bool)
    (prior payload : G.Site → ℕ) (test : G.Site → Prop) : ℕ :=
  testedWidth (fun v => boxCost expanded (prior v) (payload v)) test +
    testedWidth (fun e => recordCost expanded (G.width e)) (fun e => test (G.src e)) +
    testedWidth (fun e => recordCost expanded (G.width e)) (fun e => test (G.dst e))

/-- The cost at the two ends of all the new exterior intervals. -/
noncomputable def Bundle.endRecords (expanded : Bool) (test : N.Site → Prop) : ℕ :=
  testedWidth (fun x : Bool × Cable => recordCost expanded (width x.2))
    (fun x => test (B.endpoint x.2 x.1))

/-- Exact public or expanded cost at the selected sites after sewing. -/
theorem Bundle.localRecords_layout [Fintype Free] (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    localRecords B.layout expanded prior payload test =
      boxCableRecords N expanded prior payload test +
        testedWidth (fun _ : Free => recordCost expanded 1) (fun f => test (N.attach (B.ports (.inl f)))) +
        B.endRecords expanded test := by
  let w := fun c => recordCost expanded (width c)
  have endSum : ∀ s : Bool, testedWidth (fun e => recordCost expanded (B.layout.width e))
      (fun e => test ((if s then B.layout.dst else B.layout.src) e)) =
      testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test ((if s then N.dst else N.src) e)) +
      testedWidth w (fun c => test (B.endpoint c s)) := by
    intro s
    cases s <;> unfold testedWidth <;>
      change (∑ e : N.Edge ⊕ Cable, _) = _ <;>
      rw [Fintype.sum_sum_type] <;> rfl
  have hw : B.endRecords expanded test =
      testedWidth w (fun c => test (B.endpoint c true)) + testedWidth w (fun c => test (B.endpoint c false)) := by
    unfold Bundle.endRecords testedWidth
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
  unfold localRecords boxCableRecords
  have hs := endSum false
  have hd := endSum true
  simp only [Bool.false_eq_true,ite_false,ite_true] at hs hd
  rw [hs,hd,hw]
  change testedWidth _ test + (_ + _) + (_ + _) + testedWidth (fun _ : Free => recordCost expanded 1) _ =
    testedWidth _ test + _ + _ + testedWidth (fun _ : Free => recordCost expanded 1) _ + (_ + _)
  ac_rfl

/-- The fine one-bit port presentation charges each bit of a linked interval at both
ends. Free inputs keep their separate records in this presentation. -/
theorem Bundle.fine_records [Fintype Free] [Fintype P] (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    localRecords N expanded prior payload test =
      boxCableRecords N expanded prior payload test +
        testedWidth (fun _ : Free => recordCost expanded 1) (fun f => test (N.attach (B.ports (.inl f)))) +
        testedWidth (fun x : Bool × Cable => width x.2 * recordCost expanded 1)
          (fun x => test (B.endpoint x.2 x.1)) := by
  have hp : (∑ p : P, if test (N.attach p) then recordCost expanded 1 else 0) =
      ∑ z, if test (N.attach (B.ports z)) then recordCost expanded 1 else 0 := by
    symm
    apply Fintype.sum_equiv B.ports
    intro _; rfl
  unfold localRecords boxCableRecords testedWidth
  rw [hp]
  have single (s : Bool) (c : Cable) :
      (∑ _ : Fin (width c), if test (B.endpoint c s) then recordCost expanded 1 else 0) =
        if test (B.endpoint c s) then width c * recordCost expanded 1 else 0 := by
    by_cases h : test (B.endpoint c s) <;> simp [h]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sigma,B.atEnd,single,Nat.add_assoc]

/-- Grouping nonempty exterior intervals can only lower public and expanded record costs. -/
theorem Bundle.localRecords_le_fine [Fintype Free] [Fintype P] (pos : ∀ c, 0 < width c)
    (expanded : Bool) (prior payload : N.Site → ℕ) (test : N.Site → Prop) :
    localRecords B.layout expanded prior payload test ≤ localRecords N expanded prior payload test := by
  rw [B.localRecords_layout,B.fine_records]
  apply Nat.add_le_add_left
  unfold Bundle.endRecords testedWidth
  apply sum_le_sum
  intro x _
  by_cases h : test (B.endpoint x.2 x.1)
  · simp only [h,ite_true]
    have := pos x.2
    cases expanded <;> simp [recordCost] <;> omega
  · simp [h]

/-- Total number of vertices and bit wires, including all open bit positions. -/
noncomputable def wireVolume {P : Type} [Fintype P] {bits : P → ℕ} (G : Network D P bits) : ℕ :=
  Fintype.card G.Site + (∑ e, G.width e) + ∑ p, bits p

/-- One closed bit wire replaces two open bit wires at unchanged vertices. -/
theorem Bundle.volume_layout [Fintype P] [Fintype Free] :
    wireVolume B.layout + ∑ c, width c = wireVolume N := by
  have h := Fintype.card_congr B.ports
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_sigma,Fintype.card_fin] at h
  change Fintype.card N.Site + (∑ e : N.Edge ⊕ Cable, Sum.elim N.width width e) +
    (∑ _ : Free, (1 : ℕ)) + (∑ c, width c) = Fintype.card N.Site + (∑ e, N.width e) + ∑ _ : P, (1 : ℕ)
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,nsmul_eq_mul,mul_one]
  simp only [Nat.cast_id] at *
  omega

/-- Width carried by cables whose endpoints have different cell addresses. -/
noncomputable def intercellWidth {P : Type} {bits : P → ℕ} {C : Type*} (G : Network D P bits)
    (cell : G.Site → C) : ℕ := testedWidth G.width (fun e => cell (G.src e) ≠ cell (G.dst e))

/-- Co-located exterior wires need no intercell communication. -/
theorem Bundle.intercell_layout {C : Type*} (cell : N.Site → C) :
    intercellWidth B.layout cell = intercellWidth N cell +
      testedWidth width (fun c => cell (B.endpoint c false) ≠ cell (B.endpoint c true)) := by
  unfold intercellWidth testedWidth
  change (∑ e : N.Edge ⊕ Cable, _) = _
  rw [Fintype.sum_sum_type]
  rfl

/-- Moving or merging cells can charge at most the sum of all exterior cable widths
in addition to the actual surviving internal intercell width. -/
theorem Bundle.intercell_le {C : Type*} (cell : N.Site → C) :
    intercellWidth B.layout cell ≤ intercellWidth N cell + ∑ c, width c := by
  rw [B.intercell_layout]
  apply Nat.add_le_add_left
  exact sum_le_sum fun c _ => by split <;> simp_all

/-- Every bit of every paired field contributes to the global exterior width exactly once. -/
theorem sum_pieceWidth {F : Type} [Fintype F] (start : F → Bool → ℕ) (g link : ℕ) :
    ∑ c : Pieces start g link, pieceWidth start g c = Fintype.card F * link := by
  simpa only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_prod] using
    Fintype.card_congr (pieceBits (link := link) start g)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end
end
end
