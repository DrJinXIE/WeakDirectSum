module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import OAI.Compact.P007
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.Ring
public import OAI.Compact.P009
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.List.Nodup
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

@[expose] public section

-- ORIGINAL MODULE OAI.Fused.B0047
section


-- SOURCE OAI.Computability.VPVNP.ExactOneFirst
section
/-!
# Selecting the first satisfied literal

Each literal occurrence is indexed by its position. In a satisfied clause, the
first match is unique even when the same literal occurs at several positions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

variable {m : ℕ}

/-- A true bit with no earlier true bit. -/
def firstMatch (f : Fin m → Bool) (i : Fin m) : Bool :=
  decide (f i = true ∧ ∀ j < i, f j = false)

theorem firstMatch_iff (f : Fin m → Bool) (i : Fin m) :
    firstMatch f i = true ↔ f i = true ∧ ∀ j < i, f j = false := by
  simp [firstMatch]

theorem firstMatch_unique (f : Fin m → Bool) {i j : Fin m}
    (hi : firstMatch f i = true) (hj : firstMatch f j = true) : i = j := by
  rw [firstMatch_iff] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (by simpa [hi.1] using hj.2 i h)
  · exact h
  · exact False.elim (by simpa [hj.1] using hi.2 j h)

theorem existsUnique_firstMatch (f : Fin m → Bool) (hf : ∃ i, f i = true) :
    ∃! i, firstMatch f i = true := by
  let s := Finset.univ.filter (fun i => f i = true)
  have hs : s.Nonempty := by simpa [s, Finset.Nonempty] using hf
  let i := s.min' hs
  have hi : firstMatch f i = true := by
    rw [firstMatch_iff]
    refine ⟨by simpa [s] using s.min'_mem hs, fun j hj => ?_⟩
    cases h : f j with
    | false => rfl
    | true => exact (not_le_of_gt hj (s.min'_le j (by simp [s, h]))).elim
  exact ⟨i, hi, fun j hj => firstMatch_unique f hj hi⟩

theorem countP_finRange_eq_one (f : Fin m → Bool) :
    (List.finRange m).countP f = 1 ↔ ∃! i, f i = true := by
  have h := (List.nodup_finRange m).card_eq_countP (P := fun i => f i = true)
  simp only [Bool.decide_eq_true] at h
  rw [← h, Finset.card_eq_one_iff_existsUnique]
  simp

end ExactOne

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentRegroup
section
/-!
# Products indexed by the selected ports

Each marked ring row can use one input port. A clause row chooses one occurrence in that
clause. Reindexing these products counts the occupied ports once per gadget.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

variable {U G A : Type*} [Fintype U] [Fintype G] [CommMonoid A]

/-- Reindex a product of optional factors by the occupied ports. -/
theorem prod_optional_ports (pick : U → Option G) (pos : G → U) (active : G → Bool)
    (hf : ∀ u g, pick u = some g ↔ u = pos g ∧ active g = true) (w : G → A) :
    (∏ u, (pick u).elim 1 w) = ∏ g, if active g then w g else 1 := by
  classical
  calc
    _ = ∏ u, ∏ g, if pick u = some g then w g else 1 := by
      apply Finset.prod_congr rfl
      intro u _
      cases h : pick u <;> simp
    _ = ∏ g, ∏ u, if u = pos g ∧ active g = true then w g else 1 := by
      simp_rw [hf]
      exact Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro g _
      cases active g <;> simp

/-- Reindex one selected occurrence per clause by the occurrence set. -/
theorem prod_clause_ports [DecidableEq G] (pick : U → G) (owner : G → U)
    (howner : ∀ u, owner (pick u) = u) (w : G → A) :
    (∏ u, w (pick u)) = ∏ g, if pick (owner g) = g then w g else 1 := by
  classical
  have hport (u : U) (g : G) : some (pick u) = some g ↔ u = owner g ∧ decide (pick (owner g) = g) = true := by
    simp only [Option.some.injEq, decide_eq_true_eq]
    constructor
    · rintro rfl
      simp [howner]
    · rintro ⟨rfl, h⟩
      exact h
  simpa using prod_optional_ports (fun u => some (pick u)) owner
    (fun g => decide (pick (owner g) = g)) hport w

end PermanentReduction

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMChain
section


/-!
# Successive calls with reset private memory and persistent external memory

A path is specified by its list of actual binary choices in each call. The
native run computes reads and addresses itself. A local replay uses the
reported values. Read consistency over the concatenated event log identifies
the two descriptions of a path, including when branches yield identical states.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*}

theorem correct_append (m : Memory w) (es fs : List (Event w)) :
    Correct m (es ++ fs) ↔ Correct m es ∧ Correct (after m es) fs := by
  induction es generalizing m with
  | nil => simp [Correct, after]
  | cons e es ih => cases e <;> simp [Correct, after, update, ih, and_assoc]

/-- Native execution of consecutive calls. Each entry supplies just the branch
choices of that call. After a halt a further call rejects. -/
def runSegment (P : Program w C) (fuel : ℕ) :
    Option (Word w) → Memory w → List (List Bool) → Option (List (Report w))
  | _, _, [] => some []
  | none, _, _ :: _ => none
  | some state, m, bs :: more =>
    match execute P fuel (P.start state) m bs with
    | none => none
    | some r => (runSegment P fuel r.result (after m r.events) more).map (r :: ·)

/-- The local processor validates the sequence of calls using their reported
read answers, propagating the returned persistent word. -/
def LocalSegment (P : Program w C) (fuel : ℕ) : Option (Word w) → List (Report w) → Prop
  | _, [] => True
  | none, _ :: _ => False
  | some state, r :: rest =>
    Guessed P fuel (P.start state) r.events r.result ∧ LocalSegment P fuel r.result rest

/-- The persistent state after a sequence of reports, given by the last report's result or the
incoming state for an empty sequence. -/
def endState : Option (Word w) → List (Report w) → Option (Word w)
  | s, [] => s
  | _, r :: rest => endState r.result rest

/-- Extract one list of actual binary branch choices from each call report, in call order. -/
def branchPaths (rs : List (Report w)) : List (List Bool) := rs.map (fun r => choiceBits r.events)

/-- Concatenate all calls' events in execution order for replay against external memory. -/
def eventLog (rs : List (Report w)) : List (Event w) := rs.flatMap Report.events

theorem endState_append (s : Option (Word w)) (rs ts : List (Report w)) :
    endState s (rs ++ ts) = endState (endState s rs) ts := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => simpa [endState] using ih r.result

theorem localSegment_append (P : Program w C) (fuel : ℕ) (s : Option (Word w))
    (rs ts : List (Report w)) :
    LocalSegment P fuel s (rs ++ ts) ↔
      LocalSegment P fuel s rs ∧ LocalSegment P fuel (endState s rs) ts := by
  induction rs generalizing s with
  | nil => simp [LocalSegment, endState]
  | cons r rs ih => cases s <;> simp [LocalSegment, endState, ih, and_assoc]

theorem runSegment_iff (P : Program w C) (fuel : ℕ) (s : Option (Word w)) (m : Memory w)
    (bits : List (List Bool)) (rs : List (Report w)) :
    runSegment P fuel s m bits = some rs ↔
      LocalSegment P fuel s rs ∧ Correct m (eventLog rs) ∧ branchPaths rs = bits := by
  induction bits generalizing rs s m with
  | nil => cases rs <;> simp [runSegment, LocalSegment, eventLog, Correct, branchPaths]
  | cons bs bits ih =>
    cases s with
    | none =>
      cases rs <;> simp [runSegment, LocalSegment, branchPaths]
    | some s =>
      cases h : execute P fuel (P.start s) m bs with
      | none =>
        cases rs with
        | nil => simp [runSegment, h, branchPaths]
        | cons r rs =>
          simp only [runSegment, h, reduceCtorEq, LocalSegment,
            eventLog, List.flatMap_cons, correct_append, branchPaths, List.map_cons,
            List.cons.injEq, false_iff]
          rintro ⟨⟨hg, _⟩, ⟨hm, _⟩, hb, _⟩
          have hr := (execute_iff (r := r) (P := P) (c := P.start s)).mpr ⟨hg, hm, hb⟩
          rw [h] at hr
          contradiction
      | some t =>
        have ht := execute_spec h
        cases rs with
        | nil =>
          simp [runSegment, h, branchPaths, Option.map_eq_some_iff]
        | cons r rs =>
          simp only [runSegment, h, Option.map_eq_some_iff,
            List.cons.injEq, LocalSegment, eventLog,
            List.flatMap_cons, correct_append, branchPaths, List.map_cons]
          constructor
          · rintro ⟨l, hl, rfl, rfl⟩
            obtain ⟨hL, hM, hB⟩ := (ih _ _ _).mp hl
            exact ⟨⟨ht.1, hL⟩, ⟨ht.2.1, hM⟩, ht.2.2, hB⟩
          · rintro ⟨⟨hg, hL⟩, ⟨hm, hM⟩, hb, hB⟩
            have hr := (execute_iff (r := r) (P := P) (c := P.start s)).mpr ⟨hg, hm, hb⟩
            have he : t = r := Option.some.inj (h.symm.trans hr)
            subst r
            exact ⟨rs, (ih _ _ _).mpr ⟨hL, hM, hB⟩, rfl, rfl⟩

/-- Accepted native paths subject to a predicate on their computed reports.
This predicate will impose the exact global and per-call cost caps. -/
abbrev ActualPaths (P : Program w C) (fuel : ℕ) (initial : Word w) (m : Memory w)
    (withinCaps : List (Report w) → Prop) :=
  {bits : List (List Bool) // ∃ rs, runSegment P fuel (some initial) m bits = some rs ∧
    endState (some initial) rs = none ∧ withinCaps rs}

/-- Accepted local call reports, with correct reads over the whole memory
history. The sorted-record check is a local implementation of this last test. -/
abbrev VerifiedReports (P : Program w C) (fuel : ℕ) (initial : Word w) (m : Memory w)
    (withinCaps : List (Report w) → Prop) :=
  {rs : List (Report w) // LocalSegment P fuel (some initial) rs ∧
    Correct m (eventLog rs) ∧ endState (some initial) rs = none ∧ withinCaps rs}

noncomputable def getReports {P : Program w C} {fuel initial m cap}
    (b : ActualPaths P fuel initial m cap) : VerifiedReports P fuel initial m cap :=
  ⟨b.property.choose, by
    obtain ⟨h, ha, hc⟩ := b.property.choose_spec
    obtain ⟨hl, hm, _⟩ := (runSegment_iff ..).mp h
    exact ⟨hl, hm, ha, hc⟩⟩

def getChoices {P : Program w C} {fuel initial m cap}
    (r : VerifiedReports P fuel initial m cap) : ActualPaths P fuel initial m cap :=
  ⟨branchPaths r.val, r.val, (runSegment_iff ..).mpr ⟨r.property.1, r.property.2.1, rfl⟩,
    r.property.2.2⟩

/-- Parsimony before partitioning calls into sites. -/
noncomputable def reportEquiv (P : Program w C) (fuel : ℕ) (initial : Word w) (m : Memory w)
    (withinCaps : List (Report w) → Prop) :
    ActualPaths P fuel initial m withinCaps ≃ VerifiedReports P fuel initial m withinCaps where
  toFun := getReports
  invFun := getChoices
  left_inv b := Subtype.ext ((runSegment_iff ..).mp b.property.choose_spec.1).2.2
  right_inv r := by
    apply Subtype.ext
    have h := (runSegment_iff P fuel (some initial) m (branchPaths r.val) r.val).mpr
      ⟨r.property.1, r.property.2.1, rfl⟩
    exact Option.some.inj ((getChoices r).property.choose_spec.1.symm.trans h)

end BurstRAM

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0007x2
section


-- SOURCE OAI.Computability.VPVNP.ChoiceWitness
section
/-!
# Canonical accepting-path witnesses

For the counting polynomial in §1.1 of *VP and VNP differ over every field*, we use
one Boolean choice for every machine step. This is the combinatorial counting identity
that lets the VNP summand verify one candidate path deterministically.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

/-- One choice bit per step. A single transition consumes zero, and an early halt
accepts only the all-zero unused suffix. The two instructions in a branch have
separate bits even when they induce the same successor configuration. -/
def acceptsChoices (p : Program) : (t : ℕ) → Config p.extra → (Fin t → Bool) → Bool
  | 0, c, _ => decide (c.state.val = 1)
  | t + 1, c, w =>
    if c.state.val = 1 then decide (w = fun _ => false) else if c.state.val = 0 then false else
      match branches p c with
      | .stop => false
      | .one a => !w 0 && acceptsChoices p t (advance c a) (Fin.tail w)
      | .two a b => acceptsChoices p t (advance c (if w 0 then b else a)) (Fin.tail w)

/-- Enter rejection without further tape operations. -/
def reject {extra : ℕ} (c : Config extra) : Config extra := { c with state := 0 }

/-- Consume a single witness bit. Invalid choices enter the rejecting state, which is
absorbing. An accepting halt survives precisely the zero padding of a canonical witness. -/
def choiceStep (p : Program) (c : Config p.extra) (bit : Bool) : Config p.extra :=
  if c.state.val = 1 then if bit then reject c else c
  else if c.state.val = 0 then c
  else match branches p c with
    | .stop => reject c
    | .one a => if bit then reject c else advance c a
    | .two a b => advance c (if bit then b else a)

private theorem acceptsChoices_of_accept (p : Program) (t : ℕ) (c : Config p.extra)
    (ha : c.state.val = 1) (w : Fin t → Bool) :
    acceptsChoices p t c w = decide (w = fun _ => false) := by
  cases t with
  | zero => simp [acceptsChoices, ha, Subsingleton.elim w (fun _ => false)]
  | succ t => simp [acceptsChoices, ha]

private theorem acceptsChoices_of_reject (p : Program) (t : ℕ) (c : Config p.extra)
    (hr : c.state.val = 0) (w : Fin t → Bool) : acceptsChoices p t c w = false := by
  cases t <;> simp [acceptsChoices, hr]

private theorem all_zero_succ {t : ℕ} (w : Fin (t + 1) → Bool) :
    (w = fun _ => false) ↔ w 0 = false ∧ Fin.tail w = fun _ => false := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₀, ht⟩
    funext i
    refine Fin.cases h₀ (fun j => ?_) i
    exact congrFun ht j

/-- Consuming the leading bit agrees with one deterministic machine transition. -/
theorem acceptsChoices_succ (p : Program) (t : ℕ) (c : Config p.extra) (w : Fin (t + 1) → Bool) :
    acceptsChoices p (t + 1) c w = acceptsChoices p t (choiceStep p c (w 0)) (Fin.tail w) := by
  have reject_bit := acceptsChoices_of_reject p t (reject c) rfl (Fin.tail w)
  by_cases ha : c.state.val = 1
  · cases hb : w 0 <;>
      simp [acceptsChoices, choiceStep, ha, hb, all_zero_succ, acceptsChoices_of_accept p t c ha,
        reject_bit]
  by_cases hr : c.state.val = 0
  · simp [acceptsChoices, choiceStep, hr, acceptsChoices_of_reject p t c hr]
  cases h : branches p c with
  | stop => simp [acceptsChoices, choiceStep, ha, hr, h, reject_bit]
  | one a => cases hb : w 0 <;> simp [acceptsChoices, choiceStep, ha, hr, h, hb, reject_bit]
  | two a b => simp [acceptsChoices, choiceStep, ha, hr, h]

/-- The final state of the fixed-length simulation determines the verifier's answer. -/
theorem acceptsChoices_eq_foldl (p : Program) (t : ℕ) (c : Config p.extra) (w : Fin t → Bool) :
    acceptsChoices p t c w = decide (((List.ofFn w).foldl (choiceStep p) c).state.val = 1) := by
  induction t generalizing c with
  | zero => simp [acceptsChoices]
  | succ t ih =>
    rw [acceptsChoices_succ, List.ofFn_succ, List.foldl_cons]
    exact ih _ _

private theorem sum_choice_succ {t : ℕ} (f : (Fin (t + 1) → Bool) → ℕ) :
    ∑ w, f w = (∑ v, f (Fin.cons false v)) + ∑ v, f (Fin.cons true v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Bool)).sum_comp f,
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

/-- Counting accepting strings of fixed length recovers the number of accepting paths
of the encoded machine within the step bound, with each halted path counted once. -/
theorem paths_eq_sum_choices (p : Program) (t : ℕ) (c : Config p.extra) :
    paths p t c = ∑ w, if acceptsChoices p t c w then 1 else 0 := by
  induction t generalizing c with
  | zero => simp [paths, acceptsChoices]
  | succ t ih =>
    rw [paths]
    by_cases ha : c.state.val = 1
    · simp [ha, acceptsChoices]
    by_cases hr : c.state.val = 0
    · simp [hr, acceptsChoices]
    simp only [ha, hr, ite_false]
    cases h : branches p c with
    | stop => simp [ha, hr, h, acceptsChoices]
    | one a => rw [sum_choice_succ]; simp [acceptsChoices, ha, hr, h, ih]
    | two a b => rw [sum_choice_succ]; simp [acceptsChoices, ha, hr, h, ih]

/-- The cardinality form of the fixed-length witness identity. -/
theorem paths_eq_card_choices (p : Program) (t : ℕ) (c : Config p.extra) :
    paths p t c = (Finset.univ.filter (fun w => acceptsChoices p t c w)).card := by
  rw [paths_eq_sum_choices]
  simpa only [Nat.cast_id] using
    (Finset.sum_boole (R := ℕ) (fun w => acceptsChoices p t c w = true) Finset.univ)

end UniversalMachine

section

open UniversalMachine

/-- A candidate for the coefficient indexed by `x` consists of one bit per clock tick. -/
def verifiesInput {n : ℕ} (x : Fin n → Bool) (w : Fin (n ^ clockExponent) → Bool) : Bool :=
  let input := List.ofFn x
  match decode input with
  | none => false
  | some p => acceptsChoices p (n ^ clockExponent) (initial p input) w

/-- The number of canonical witnesses is the coefficient `U_n(x)` from equation (1.1). -/
theorem acceptingCount_eq_card_witnesses {n : ℕ} (x : Fin n → Bool) :
    acceptingCount x = (Finset.univ.filter (fun w => verifiesInput x w)).card := by
  cases h : decode (List.ofFn x) with
  | none => simp [acceptingCount, verifiesInput, h]
  | some p => simp [acceptingCount, verifiesInput, h, paths_eq_card_choices]

/-- The Boolean witness sum gives the same coefficient in every target semiring. -/
theorem acceptingCount_eq_sum_witnesses {R : Type*} [Semiring R] {n : ℕ}
    (x : Fin n → Bool) :
    (acceptingCount x : R) = ∑ w, if verifiesInput x w then 1 else 0 := by
  rw [acceptingCount_eq_card_witnesses]
  exact Finset.natCast_card_filter _ _

end

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineDecodeWire
section
/-!
# The output wires of the coefficient machine's table decoder

A wire can test validity, recognize the empty program, or request a specific instruction at a
specific row and branch. A request records both tape updates and the target state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine

/-- The target state and the two symbol-and-motion pairs tested by an instruction query at
input length `n`. -/
abbrev InstructionKey (n : ℕ) := Fin (n + 2) × Fin 3 × Fin 3 × Fin 3 × Fin 3

/-- A decoder output testing validity, the empty program, or the instruction in a specific
transition slot. -/
inductive DecoderWire (n : ℕ)
  | valid
  | empty
  | slot (row : Fin (9 * n)) (branch : Bool) (key : InstructionKey n)
  deriving DecidableEq, Fintype

theorem decoderWire_card (n : ℕ) :
    Fintype.card (DecoderWire n) = 2 + 9 * n * 2 * (n + 2) * 81 := by
  let e : DecoderWire n ≃ Unit ⊕ Unit ⊕ (Fin (9 * n) × Bool × InstructionKey n) :=
    { toFun := fun | .valid => .inl () | .empty => .inr (.inl ())
                   | .slot i c k => .inr (.inr (i, c, k))
      invFun := fun | .inl _ => .valid | .inr (.inl _) => .empty
                    | .inr (.inr (i, c, k)) => .slot i c k
      left_inv := by intro q; cases q <;> rfl
      right_inv := by rintro (_ | (_ | ⟨i,c,k⟩)) <;> rfl }
  rw [Fintype.card_congr e]
  simp [InstructionKey]
  ring

/-- Read one branch slot of a row. A one-branch row uses the false slot. -/
def rowInstruction {extra : ℕ} : Branches extra → Bool → Option (Instruction extra)
  | .stop, _ => none
  | .one a, false => some a
  | .one _, true => none
  | .two a _, false => some a
  | .two _ b, true => some b

/-- The queried target, writes, and movements all agree with the literal instruction, comparing
target indices by value. -/
def KeyMatches {n extra : ℕ} (k : InstructionKey n) (a : Instruction extra) : Prop :=
  a.target.val = k.1.val ∧ a.firstSymbol = k.2.1 ∧ a.firstMove = k.2.2.1 ∧
    a.secondSymbol = k.2.2.2.1 ∧ a.secondMove = k.2.2.2.2

instance {n extra : ℕ} (k : InstructionKey n) (a : Instruction extra) :
    Decidable (KeyMatches k a) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The predicate on a decoded program expressed by a particular decoder output wire. -/
def wireHolds {n : ℕ} (p : UniversalMachine.Program) : DecoderWire n → Prop
  | .valid => True
  | .empty => p.extra = 0
  | .slot i c k =>
    ∃ row a, p.rows[i.val]? = some row ∧ rowInstruction row c = some a ∧ KeyMatches k a

/-- The global check on the running state count for the requested output. -/
def queryAllowed {n : ℕ} : DecoderWire n → ℕ → Prop
  | .valid, _ => True
  | .empty, extra => extra = 0
  | .slot i _ _, extra => i.val < 9 * extra

instance {n : ℕ} (q : DecoderWire n) (extra : ℕ) : Decidable (queryAllowed q extra) := by
  cases q <;> unfold queryAllowed <;> infer_instance

/-- Local constraint at the indexed row. -/
def keepRow {n extra : ℕ} : DecoderWire n → ℕ → Branches extra → Bool
  | .valid, _, _ | .empty, _, _ => true
  | .slot i c k, j, b => if j = i.val then
      (rowInstruction b c).any fun a => decide (KeyMatches k a)
    else true

/-- Every indexed row passes the requested decoder test, including the queried branch when its
row is reached. -/
def RowsKeep {n extra : ℕ} (q : DecoderWire n) (rows : List (Branches extra)) : Prop :=
  ∀ (i : ℕ) (b : Branches extra), rows[i]? = some b → keepRow q i b = true

theorem query_iff {n : ℕ} (q : DecoderWire n) (p : UniversalMachine.Program) :
    wireHolds p q ↔ queryAllowed q p.extra ∧ RowsKeep q p.rows := by
  cases q with
  | valid | empty => simp [wireHolds, queryAllowed, RowsKeep, keepRow]
  | slot i c k =>
    constructor
    · rintro ⟨b, a, hrow, ha, hk⟩
      have hi : i.val < p.rows.length := (List.getElem?_eq_some_iff.mp hrow).1
      refine ⟨by simpa [queryAllowed, p.rows_length, Nat.mul_comm] using hi, ?_⟩
      intro j b' hb'
      by_cases hj : j = i.val
      · subst j
        rw [hrow] at hb'
        cases hb'
        simp [keepRow, ha, hk]
      · simp [keepRow, hj]
    · rintro ⟨hi, h⟩
      have hlen : i.val < p.rows.length := by simpa [queryAllowed, p.rows_length, Nat.mul_comm] using hi
      let b := p.rows[i.val]
      have hb : p.rows[i.val]? = some b := List.getElem?_eq_getElem hlen
      have ha := h i.val b hb
      cases hx : rowInstruction b c with
      | none => simp [keepRow, hx] at ha
      | some a =>
        exact ⟨b, a, hb, hx, by simpa [keepRow, hx] using ha⟩

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMSuccessor
section


/-!
# Successor messages and local RAM call validation

In Lemma 10.1, a successor message carries the cumulative cost and either
the running state or a halt. The last processor checks acceptance locally.
The site predicate reads its own reports and its two incident cuts. Its
unique consistent assignments recover precisely the bounded accepting call
chains, with read values still to be checked by the sorting network.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*}

/-- The status and persistent state form a tagged option. A halted state has
one representation, independently of the last persistent word. -/
@[ext] structure Cut (w : ℕ) where
  /-- Cumulative cost of the computation up to this boundary between site segments. -/
  cost : ℕ
  /-- Persistent state at the cut while the computation is running, or the empty option after
  an accepting halt. -/
  state : Option (Word w)
  deriving DecidableEq

/-- Advance the cut through the given call reports by adding their call-and-probe costs and
taking the resulting persistent state. -/
def Cut.advance (c : Cut w) (xs : List (Report w)) : Cut w :=
  ⟨c.cost + RAMBuckets.cost Report.probes xs, endState c.state xs⟩

@[simp] theorem Cut.advance_nil (c : Cut w) : c.advance [] = c := by
  cases c
  simp [Cut.advance, RAMBuckets.cost, endState]

theorem Cut.advance_append (c : Cut w) (xs ys : List (Report w)) :
    c.advance (xs ++ ys) = (c.advance xs).advance ys := by
  simp [Cut.advance, endState_append, Nat.add_assoc]

/-- Local processing at site `v`. A running continuation must have reached
the next bucket. All reports are validated using the incident running state. -/
structure SiteRun (P : Program w C) (fuel S H v : ℕ) (c : Cut w)
    (xs : List (Report w)) : Prop where
  incoming : c.state.isSome → v * H ≤ c.cost ∧ c.cost < (v + 1) * H
  before : RAMBuckets.StartsBefore Report.probes ((v + 1) * H) c.cost xs
  calls : LocalSegment P fuel c.state xs
  call_cap : ∀ r ∈ xs, 1 + r.probes ≤ H
  total_cap : (c.advance xs).cost ≤ S * H
  crossing : (c.advance xs).state.isSome → (v + 1) * H ≤ (c.advance xs).cost

/-- At an internal cut the outgoing message must be exactly the local result.
At the last site the send is clamped and the actual local result must be halted. -/
def SiteCheck (P : Program w C) (fuel S H v : ℕ) (input : Cut w)
    (output : Option (Cut w)) (block : List (Report w)) : Prop :=
  SiteRun P fuel S H v input block ∧
    match output with
    | some d => d = input.advance block
    | none => (input.advance block).state = none

/-- Internal wires are indexed by the site that sends them. -/
def inputCut {S : ℕ} (first : Cut w) (wire : Fin (S - 1) → Cut w) (i : Fin S) : Cut w :=
  if h : i.val = 0 then first else wire ⟨i.val - 1, by have := i.isLt; omega⟩

/-- Look up the successor message sent by this site if it has a successor, returning the empty
option at the final site. -/
def outputCut {S : ℕ} (wire : Fin (S - 1) → Cut w) (i : Fin S) : Option (Cut w) :=
  if h : i.val + 1 < S then some (wire ⟨i.val, by omega⟩) else none

/-- Only the initial site substitutes a fixed incoming status. -/
def SitesPass (P : Program w C) (fuel S H : ℕ) (initial : Word w)
    (blocks : Fin S → List (Report w)) (wire : Fin (S - 1) → Cut w) : Prop :=
  ∀ i, SiteCheck P fuel S H i.val (inputCut ⟨0, some initial⟩ wire i) (outputCut wire i) (blocks i)

/-- Accumulated cost and state determine all internal cuts, independently of
the accept/reject decision. -/
def canonicalCuts : (n : ℕ) → Cut w → (Fin n → List (Report w)) → Fin (n - 1) → Cut w
  | 0, _, _ => Fin.elim0
  | 1, _, _ => Fin.elim0
  | n + 2, c, blocks =>
    let d := c.advance (blocks 0)
    Fin.cons d (canonicalCuts (n + 1) d (Fin.tail blocks))

/-- Recursive semantics for proving the equivalence with the independent
site tests. The cost and state are recomputed at each boundary. -/
private def ChainChecks (P : Program w C) (fuel S H : ℕ) :
    ℕ → Cut w → List (List (Report w)) → Prop
  | _, c, [] => c.state = none ∧ c.cost ≤ S * H
  | v, c, block :: rest =>
    SiteRun P fuel S H v c block ∧ ChainChecks P fuel S H (v + 1) (c.advance block) rest

private theorem cut_succ {n : ℕ} (c : Cut w) (wire : Fin (n + 1) → Cut w) (i : Fin (n + 1)) :
    inputCut c wire i.succ = inputCut (S := n + 1) (wire 0) (Fin.tail wire) i ∧
    outputCut wire i.succ = outputCut (S := n + 1) (Fin.tail wire) i := by
  rcases i with ⟨i, hi⟩
  cases i <;> simp [inputCut, outputCut, Fin.tail]

private theorem indexed_checks (P : Program w C) (fuel S H v n : ℕ) (c : Cut w)
    (blocks : Fin (n + 1) → List (Report w)) (wire : Fin n → Cut w) :
    (∀ i : Fin (n + 1), SiteCheck P fuel S H (v + i.val) (inputCut (S := n + 1) c wire i)
      (outputCut (S := n + 1) wire i) (blocks i)) ↔
      ChainChecks P fuel S H v c (List.ofFn blocks) ∧ wire = canonicalCuts (n + 1) c blocks := by
  induction n generalizing v c with
  | zero =>
    rw [Fin.forall_fin_succ]
    have he : wire = canonicalCuts 1 c blocks := Subsingleton.elim ..
    simp [inputCut, outputCut, SiteCheck, ChainChecks, he]
    exact fun hr _ => hr.total_cap
  | succ n ih =>
    rw [Fin.forall_fin_succ, List.ofFn_succ]
    have hrest : (∀ i : Fin (n + 1), SiteCheck P fuel S H (v + i.succ.val)
        (inputCut c wire i.succ) (outputCut wire i.succ) (blocks i.succ)) ↔
        ChainChecks P fuel S H (v + 1) (wire 0) (List.ofFn (Fin.tail blocks)) ∧
        Fin.tail wire = canonicalCuts (n + 1) (wire 0) (Fin.tail blocks) := by
      refine Iff.trans ?_ (ih (v + 1) (wire 0) (Fin.tail blocks) (Fin.tail wire))
      apply forall_congr'
      intro i
      obtain ⟨h1, h2⟩ := cut_succ c wire i
      rw [h1, h2]
      simp [Nat.add_comm, Nat.add_left_comm, Fin.tail]
    rw [hrest]
    simp only [Fin.val_zero, Nat.add_zero, inputCut, ↓reduceDIte, outputCut, Nat.zero_add,
      Nat.succ_lt_succ_iff, Nat.zero_lt_succ, SiteCheck, ChainChecks]
    constructor
    · rintro ⟨⟨hsite, he⟩, hchecks, htail⟩
      change wire 0 = c.advance (blocks 0) at he
      rw [he] at hchecks htail
      refine ⟨⟨hsite, hchecks⟩, ?_⟩
      rw [← Fin.cons_self_tail wire, canonicalCuts, he, htail]
    · rintro ⟨⟨hsite, ht⟩, rfl⟩
      simp only [canonicalCuts, Fin.cons_zero, Fin.tail_cons]
      exact ⟨⟨hsite, rfl⟩, ht, trivial⟩

private theorem local_some_of_ne_nil {P : Program w C} {fuel : ℕ} {s : Option (Word w)}
    {xs : List (Report w)} (hc : LocalSegment P fuel s xs) (hx : xs ≠ []) : s.isSome := by
  cases xs with
  | nil => contradiction
  | cons r rs => cases s with
    | none => contradiction
    | some _ => rfl

theorem SiteRun.input_cap {P : Program w C} {fuel S H v : ℕ} {c : Cut w}
    {block : List (Report w)} (h : SiteRun P fuel S H v c block) : c.cost ≤ S * H :=
  Nat.le_trans (Nat.le_add_right ..) h.total_cap

theorem SiteRun.cost_lt {P : Program w C} {fuel S H v : ℕ} {c : Cut w}
    {block : List (Report w)} (h : SiteRun P fuel S H v c block) (hH : 0 < H) :
    RAMBuckets.cost Report.probes block < 2 * H :=
  RAMBuckets.site_cost_lt hH (fun hn => (h.incoming (local_some_of_ne_nil h.calls hn)).1)
    h.before h.call_cap

/-- The cumulative cost sent on each internal edge is representable whenever
the global cap fits in a word. -/
theorem sitesPass_wire_cost {P : Program w C} {fuel S H : ℕ} {initial : Word w}
    {blocks : Fin S → List (Report w)} {wire : Fin (S - 1) → Cut w}
    (h : SitesPass P fuel S H initial blocks wire) (j : Fin (S - 1)) :
    (wire j).cost ≤ S * H := by
  have hj := j.isLt
  let i : Fin S := ⟨j.val, by omega⟩
  obtain ⟨hr, hs⟩ := h i
  have he : outputCut wire i = some (wire j) := by
    simp [outputCut, i, show j.val + 1 < S by omega]
  rw [he] at hs
  rw [hs]
  exact hr.total_cap

private theorem checks_sound {P : Program w C} {fuel S H v : ℕ} {c : Cut w}
    {blocks : List (List (Report w))} (hv : ChainChecks P fuel S H v c blocks) :
    RAMBuckets.Valid Report.probes H v c.cost blocks ∧ LocalSegment P fuel c.state blocks.flatten ∧
    (c.advance blocks.flatten).state = none ∧ (c.advance blocks.flatten).cost ≤ S * H ∧
    ∀ r ∈ blocks.flatten, 1 + r.probes ≤ H := by
  induction blocks generalizing v c with
  | nil => simpa [List.flatten_nil, Cut.advance_nil, LocalSegment, RAMBuckets.Valid, ChainChecks] using hv
  | cons block blocks ih =>
    obtain ⟨hr, ht⟩ := hv
    obtain ⟨hvalid, hseg, hend, hcap, hcalls⟩ := ih ht
    simp only [List.flatten_cons, Cut.advance_append, localSegment_append]
    refine ⟨⟨fun hn => (hr.incoming (local_some_of_ne_nil hr.calls hn)).1,
      hr.before, fun hn => hr.crossing (local_some_of_ne_nil hseg hn), hvalid⟩,
      ⟨hr.calls, hseg⟩, hend, hcap, ?_⟩
    exact fun r h => (List.mem_append.mp h).elim (hr.call_cap r) (hcalls r)

private theorem checks_complete {P : Program w C} {fuel S H v : ℕ} {c : Cut w}
    {blocks : List (List (Report w))} (hi : c.state.isSome → v * H ≤ c.cost ∧ c.cost < (v + 1) * H)
    (hv : RAMBuckets.Valid Report.probes H v c.cost blocks)
    (hseg : LocalSegment P fuel c.state blocks.flatten)
    (hend : (c.advance blocks.flatten).state = none)
    (hcap : (c.advance blocks.flatten).cost ≤ S * H)
    (hcalls : ∀ r ∈ blocks.flatten, 1 + r.probes ≤ H) : ChainChecks P fuel S H v c blocks := by
  induction blocks generalizing v c with
  | nil => simpa [ChainChecks] using And.intro hend hcap
  | cons block rest ih =>
    obtain ⟨_, hbefore, hstop, hvalid⟩ := hv
    simp only [List.flatten_cons, Cut.advance_append, localSegment_append] at hseg hend hcap
    have hbcap : ∀ r ∈ block, 1 + r.probes ≤ H := fun r hr => hcalls r (by simp [hr])
    have hc : (c.advance block).cost ≤ S * H := Nat.le_trans (Nat.le_add_right ..) hcap
    have hcross (h : (c.advance block).state.isSome) : (v + 1) * H ≤ (c.advance block).cost := by
      apply hstop
      intro he
      rw [he, Cut.advance_nil] at hend
      simp [hend] at h
    refine ⟨⟨hi, hbefore, hseg.1, hbcap, hc, hcross⟩,
      ih ?_ hvalid hseg.2 hend hcap (fun r hr => hcalls r (by simp [hr]))⟩
    intro h
    refine ⟨hcross h, ?_⟩
    by_cases hn : block = []
    · subst block
      rw [Cut.advance_nil] at h ⊢
      have hu := (hi h).2
      rw [Nat.succ_mul]
      omega
    · have hu := hbefore.finish_lt hn hbcap
      rw [Nat.succ_mul (v + 1)]
      exact hu

/-- The bounds used for accepted paths in Lemma 10.1. -/
def withinCaps (S H : ℕ) (rs : List (Report w)) : Prop :=
  RAMBuckets.cost Report.probes rs ≤ S * H ∧ ∀ r ∈ rs, 1 + r.probes ≤ H

private theorem sitesPass_iff {P : Program w C} {fuel S H : ℕ} {initial : Word w}
    {blocks : Fin S → List (Report w)} {wire : Fin (S - 1) → Cut w} (hS : 0 < S) :
    SitesPass P fuel S H initial blocks wire ↔
      ChainChecks P fuel S H 0 ⟨0, some initial⟩ (List.ofFn blocks) ∧
      wire = canonicalCuts S ⟨0, some initial⟩ blocks := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hS)
  simpa [SitesPass] using indexed_checks P fuel (n + 1) H 0 n ⟨0, some initial⟩ blocks wire

theorem successor_sound {P : Program w C} {fuel S H : ℕ} {initial : Word w}
    {blocks : Fin S → List (Report w)} {wire : Fin (S - 1) → Cut w} (hS : 0 < S)
    (h : SitesPass P fuel S H initial blocks wire) :
    LocalSegment P fuel (some initial) (List.ofFn blocks).flatten ∧
      endState (some initial) (List.ofFn blocks).flatten = none ∧
      withinCaps S H (List.ofFn blocks).flatten := by
  obtain ⟨_, hs, he, hc, ha⟩ := checks_sound ((sitesPass_iff hS).mp h).1
  exact ⟨hs, he, by simpa [Cut.advance] using hc, ha⟩

theorem sitesPass_eq_partition {P : Program w C} {fuel S H : ℕ} {initial : Word w}
    {blocks : Fin S → List (Report w)} {wire : Fin (S - 1) → Cut w} (hS : 0 < S)
    (h : SitesPass P fuel S H initial blocks wire) :
    List.ofFn blocks = RAMBuckets.partition Report.probes H 0 S 0 (List.ofFn blocks).flatten := by
  obtain ⟨hv, _⟩ := checks_sound ((sitesPass_iff hS).mp h).1
  simpa using hv.eq_partition.symm

private theorem canonical_input (S : ℕ) (c : Cut w) (blocks : Fin S → List (Report w)) (i : Fin S) :
    inputCut c (canonicalCuts S c blocks) i =
      c.advance ((List.ofFn blocks).take i.val).flatten := by
  cases S with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction n generalizing c with
    | zero =>
      have hi : i = 0 := Fin.ext (by simp)
      subst i
      simp [inputCut]
    | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [inputCut]
      · rw [(cut_succ c (canonicalCuts (n + 2) c blocks) j).1]
        simp only [canonicalCuts, Fin.cons_zero, Fin.tail_cons]
        rw [ih, List.ofFn_succ (f := blocks), Fin.val_succ, List.take_succ_cons, List.flatten_cons,
          Cut.advance_append]
        rfl

theorem sitesPass_input_cost {P : Program w C} {fuel S H : ℕ} {initial : Word w}
    {blocks : Fin S → List (Report w)} {wire : Fin (S - 1) → Cut w} (hS : 0 < S)
    (h : SitesPass P fuel S H initial blocks wire) (i : Fin S) :
    (inputCut ⟨0, some initial⟩ wire i).cost =
      RAMBuckets.cost Report.probes ((List.ofFn blocks).take i.val).flatten := by
  rw [((sitesPass_iff hS).mp h).2, canonical_input]
  simp [Cut.advance]

/-- Every bounded accepting call chain has a unique grouping and assignment
of the internal successor wires. Read consistency can be imposed independently. -/
theorem successor_unique (P : Program w C) (fuel S H : ℕ) (initial : Word w) (rs : List (Report w))
    (hS : 0 < S) (hH : 0 < H) (hseg : LocalSegment P fuel (some initial) rs)
    (hend : endState (some initial) rs = none) (hc : withinCaps S H rs) :
    ∃! p : (Fin S → List (Report w)) × (Fin (S - 1) → Cut w),
      (List.ofFn p.1).flatten = rs ∧ SitesPass P fuel S H initial p.1 p.2 := by
  obtain ⟨bs, ⟨hlen, hflat, hv⟩, huniq⟩ := RAMBuckets.existsUnique_partition Report.probes S H rs hc.1
  let blocks : Fin S → List (Report w) := fun i => bs.get (Fin.cast hlen.symm i)
  have heq : List.ofFn blocks = bs := by
    subst S
    simp [blocks]
  let c : Cut w := ⟨0, some initial⟩
  refine ⟨(blocks, canonicalCuts S c blocks), ⟨by simpa [heq] using hflat, (sitesPass_iff hS).mpr ?_⟩, ?_⟩
  · refine ⟨?_, rfl⟩
    rw [heq]
    exact checks_complete (by simp [hH]) hv (hflat ▸ hseg) (by simpa [Cut.advance, hflat] using hend)
      (by simpa [Cut.advance, hflat] using hc.1) (hflat ▸ hc.2)
  · rintro ⟨other, wire⟩ ⟨hf, hp⟩
    obtain ⟨hchecks, hwire⟩ := (sitesPass_iff hS).mp hp
    have hlo := huniq (List.ofFn other) ⟨List.length_ofFn, hf, (checks_sound hchecks).1⟩
    have hb : other = blocks := List.ofFn_injective (hlo.trans heq.symm)
    subst other
    exact Prod.ext rfl hwire

end BurstRAM

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0073
section


-- SOURCE OAI.Computability.VPVNP.PermanentGraph
section
/-!
# The cycle-cover graph for exact-one clauses

For each occurrence `g` there are three internal vertices. Its first port meets the
arc of the variable ring corresponding to the satisfying literal. Its second port
meets the loop of its clause. Separate occurrence gadgets distinguish all parallel
clause loops. One unmarked row on each ring carries the weight of a true assignment.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

/-- Vertices outside the equality gadgets, consisting of variable-ring rows and clause
vertices. -/
abbrev Exterior (k m c : ℕ) := RingRow k m ⊕ Fin c
/-- The three internal vertices of each literal occurrence's equality gadget. -/
abbrev Interior (m : ℕ) := Fin m × Fin 3
/-- The full index set of the permanent matrix, including the equality gadgets, rings, and
clauses. -/
abbrev Vertex (k m c : ℕ) := Interior m ⊕ Exterior k m c

variable {k m c : ℕ} (occ : Fin m → Fin k × Fin c × Bool)

/-- The ring row assigned to an occurrence, on the ring of that occurrence's variable. -/
def markedPosition (g : Fin m) : RingRow k m := ((occ g).1, ⟨g.val, by omega⟩)

/-- The marked arc exists only on the ring of the occurrence's variable and only in
its satisfying direction. -/
def markedPort (u : RingRow k m) (choice : Bool) : Option (Fin m) :=
  if h : u.2.val < m then
    let g : Fin m := ⟨u.2.val, h⟩
    if (occ g).1 = u.1 ∧ choice = (occ g).2.2 then some g else none
  else none

theorem markedPort_eq_some (u : RingRow k m) (a : Bool) (g : Fin m) :
    markedPort occ u a = some g ↔ u = markedPosition occ g ∧ a = (occ g).2.2 := by
  rcases u with ⟨v, j⟩
  by_cases h : j.val < m
  · let z : Fin m := ⟨j.val, h⟩
    simp only [markedPort, h, dite_true]
    change (if (occ z).1 = v ∧ a = (occ z).2.2 then some z else none) = some g ↔ _
    split_ifs with hz
    · constructor
      · rintro hg
        obtain rfl := Option.some.inj hg
        exact ⟨Prod.ext hz.1.symm (Fin.ext rfl), hz.2⟩
      · rintro ⟨hpos, _⟩
        congr 1
        exact Fin.ext (congrArg (fun u : RingRow k m => u.2.val) hpos)
    · simp
      intro hpos hbit
      have he : z = g := Fin.ext (congrArg (fun u : RingRow k m => u.2.val) hpos)
      exact hz ⟨he ▸ (congrArg Prod.fst hpos).symm, he ▸ hbit⟩
  · simp [markedPort, h]
    intro hpos _
    have := congrArg (fun u : RingRow k m => u.2.val) hpos
    change j.val = g.val at this
    omega

/-- Destination of a ring arc, before the gadget's internal rows are expanded. -/
def ringEntry (u : RingRow k m) (a : Bool) : Vertex k m c :=
  (markedPort occ u a).elim (.inr (.inl (ringTarget u a))) (fun g => .inl (g, 0))

/-- The exterior ring vertex reached when an occurrence gadget takes the satisfying ring
direction. -/
def ringExit (g : Fin m) : Exterior k m c := .inl (ringTarget (markedPosition occ g) (occ g).2.2)

/-- The clause vertex connected to the outgoing clause port of this occurrence. -/
def clauseExit (g : Fin m) : Exterior k m c := .inr (occ g).2.1

/-- A true ring direction uses a variable label only on the dedicated row `m`. -/
def ringLabel {F : Type*} [One F] (u : RingRow k m) (a : Bool) : Fin k ⊕ F :=
  if a = true ∧ u.2.val = m then .inl u.1 else .inr 1

/-- Evaluate a ring arc at the supplied weights. Only the true direction on the dedicated row
`m` contributes the variable weight. -/
def ringWeight {R : Type*} [One R] (w : Fin k → R) (u : RingRow k m) (a : Bool) : R :=
  (ringLabel u a).elim w id

/-- The two ring arcs have distinct endpoints, including at a marked occurrence. -/
theorem ringEntry_ne (u : RingRow k m) : ringEntry occ u false ≠ ringEntry occ u true := by
  intro he
  cases h₀ : markedPort occ u false with
  | none =>
    cases h₁ : markedPort occ u true with
    | none =>
      simp [ringEntry, h₀, h₁, ringTarget] at he
      have hz : (0 : Fin (m + 2)) = 1 := add_left_cancel (a := u.2)
        (by simpa using congrArg Prod.snd he)
      exact zero_ne_one hz
    | some g => simp [ringEntry, h₀, h₁] at he
  | some g =>
    cases h₁ : markedPort occ u true with
    | none => simp [ringEntry, h₀, h₁] at he
    | some z =>
      have eq : g = z := by simpa [ringEntry, h₀, h₁] using he
      subst z
      have ha := (markedPort_eq_some occ _ _ _).mp h₀
      have hb := (markedPort_eq_some occ _ _ _).mp h₁
      exact Bool.false_ne_true (ha.2.trans hb.2.symm)

/-- Every adjacency entry is a single variable or a single scalar. -/
def graphLabels {F : Type*} [CommRing F] (b : F) : Vertex k m c → Vertex k m c → Fin k ⊕ F
  | .inl (g, i), .inl (h, j) => .inr (if g = h then equalityMatrix b i j else 0)
  | .inl (g, i), .inr v => .inr (if (i = 0 ∧ v = ringExit occ g) ∨
      (i = 1 ∧ v = clauseExit occ g) then 1 else 0)
  | .inr (.inl u), v => if v = ringEntry occ u false then ringLabel u false else
      if v = ringEntry occ u true then ringLabel u true else .inr 0
  | .inr (.inr a), .inl (g, j) => .inr (if (occ g).2.1 = a ∧ j = 1 then 1 else 0)
  | .inr (.inr _), .inr _ => .inr 0

/-- The matrix obtained by evaluating all arc labels of the permanent gadget at the specified
weights and equality-gadget parameter. -/
def graphMatrix {R : Type*} [CommRing R] (w : Fin k → R) (b : R) : Matrix (Vertex k m c) (Vertex k m c) R :=
  fun u v => (graphLabels occ b u v).elim w id

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentGraphRows
section
/-!
# Row factors of the exact-one cycle-cover graph

Regard the exterior columns as variables of the coefficient ring. Each occurrence
then supplies its three internal row factors, with the two exits contributing
exterior column variables. Each variable-ring row chooses one of two directions,
and each clause row chooses an occurrence in that clause.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {k m c : ℕ} {R : Type*} [CommRing R]
variable (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R) (b : R)

private theorem equalityMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (i j : Fin 3) :
    f (equalityMatrix b i j) = equalityMatrix (f b) i j := by
  fin_cases i <;> fin_cases j <;> simp [equalityMatrix]

private theorem interiorRow (g : Fin m) (i : Fin 3) :
    sumAlgEquiv R (Interior m) (Exterior k m c)
      (∑ v, C (graphMatrix occ w b (.inl (g, i)) v) * X v) =
      rename (Prod.mk g)
        ((∑ j : Fin 3, C (equalityMatrix (C b) i j) * X j) +
          C (![X (ringExit occ g), X (clauseExit occ g), 0] i)) := by
  rw [Fintype.sum_sum_type]
  simp only [map_add, map_sum, map_mul, rename_C, rename_X,
    sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, sumAlgEquiv_C_inl]
  congr 1
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [graphMatrix, graphLabels, apply_ite, ite_mul, equalityMatrix_map]
  · fin_cases i <;> simp [graphMatrix, graphLabels, apply_ite, ite_mul]

private theorem ringRow (u : RingRow k m) :
    sumAlgEquiv R (Interior m) (Exterior k m c)
      (∑ v, C (graphMatrix occ w b (.inr (.inl u)) v) * X v) =
      ∑ a : Bool, C (C (ringWeight w u a)) *
        sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u a)) := by
  have e (v : Vertex k m c) :
      graphMatrix occ w b (.inr (.inl u)) v =
        (if v = ringEntry occ u true then ringWeight w u true else 0) +
        (if v = ringEntry occ u false then ringWeight w u false else 0) := by
    by_cases h : v = ringEntry occ u false
    · subst v
      simp [graphMatrix, graphLabels, ringWeight, ringEntry_ne]
    · by_cases ht : v = ringEntry occ u true <;>
        simp [graphMatrix, graphLabels, h, ht, ringWeight, (ringEntry_ne occ u).symm]
  simp only [e, Fintype.sum_bool, map_add, add_mul, Finset.sum_add_distrib, apply_ite C,
    map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_mul,
    sumAlgEquiv_C_inl]

private theorem clauseRow (a : Fin c) :
    sumAlgEquiv R (Interior m) (Exterior k m c)
      (∑ v, C (graphMatrix occ w b (.inr (.inr a)) v) * X v) =
      ∑ g : Fin m, if (occ g).2.1 = a then X (g, 1) else 0 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, map_add, map_sum, map_mul,
    sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, sumAlgEquiv_C_inl]
  simp only [graphMatrix, graphLabels, Sum.elim_inr, id_eq, map_zero, zero_mul, Finset.sum_const_zero,
    add_zero]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : (occ g).2.1 = a <;> simp [hg, apply_ite, ite_mul]

/-- Decomposition into one equality factor per occurrence and one choice factor per
exterior row. The coefficients of the internal polynomials are exterior polynomials. -/
theorem rowProduct_split :
    sumAlgEquiv R (Interior m) (Exterior k m c) (rowProduct (graphMatrix occ w b)) =
      (∏ g, rename (Prod.mk g)
        (equalityRows (C b) (X (ringExit occ g)) (X (clauseExit occ g)))) *
      (∏ u : RingRow k m, ∑ a : Bool, C (C (ringWeight w u a)) *
        sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u a))) *
      (∏ a : Fin c, ∑ g, if (occ g).2.1 = a then X (g, 1) else 0) := by
  rw [rowProduct, map_prod]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, interiorRow, ringRow,
    clauseRow, equalityRows_eq_prod, map_prod, mul_assoc]

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentDirect
section
/-!
# Direct ring edges

An unmarked edge contributes its destination column immediately. A marked edge
acquires its exterior column when the occurrence gadget uses its ring exit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

/-- Product of the exterior column variables contributed by direct ring edges. -/
noncomputable def directProduct {k m c : ℕ} {R : Type*} [CommSemiring R]
    (occ : Fin m → Fin k × Fin c × Bool) (a : RingRow k m → Bool) :
    MvPolynomial (Exterior k m c) R :=
  ∏ u, if (markedPort occ u (a u)).isSome then 1 else X (.inl (ringTarget u (a u)))

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentExpandedTerm
section
/-!
# Expanding the rows outside the equality gadgets

A term chooses a direction in each variable-ring row and an occurrence in
each clause row. The internal gadget rows are kept together until their
three squarefree column coefficients are extracted.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {k m c : ℕ} {R : Type*} [CommRing R]

/-- The summand associated to the choices in all exterior rows. -/
noncomputable def expandedTerm (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R)
    (b : R) (a : RingRow k m → Bool) (y : Fin c → Fin m) :
    MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R) :=
  (∏ g, rename (Prod.mk g) (equalityRows (C b) (X (ringExit occ g)) (X (clauseExit occ g)))) *
    (∏ u, C (C (ringWeight w u (a u))) *
      sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u (a u)))) *
    (∏ i, if (occ (y i)).2.1 = i then X (y i, 1) else 0)

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentExteriorDegree
section
/-!
# The exterior column coefficient of the exact-one graph

After the internal gadgets have supplied their exits, each clause contributes its
own column and each ring row contributes the column of its chosen direction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped BigOperators Classical

/-- The squarefree exterior monomial occurs exactly when every variable ring has
a single common orientation. -/
theorem coeff_ring_clause_columns {k m c : ℕ} {R : Type*} [CommSemiring R]
    (a : RingRow k m → Bool) :
    ((∏ u : RingRow k m, (X (.inl (ringTarget u (a u))) : MvPolynomial (Exterior k m c) R)) *
      ∏ z : Fin c, (X (Sum.inr z) : MvPolynomial (Exterior k m c) R)).coeff
        (fullDegree (Exterior k m c)) =
      if ∀ v j, a (v, j) = a (v, 0) then 1 else 0 := by
  let f : Exterior k m c → Exterior k m c := Sum.map (fun u => ringTarget u (a u)) id
  erw [← Fintype.prod_sum_type (fun u => (X (f u) : MvPolynomial (Exterior k m c) R))]
  simp only [X, prod_monomials, Finset.prod_const_one, coeff_monomial,
    degrees_eq_full_iff, f, Sum.map_bijective, Function.bijective_id, and_true,
    ringTarget_bijective_iff]

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentRingWeight
section
/-!
# Weight of a consistent variable ring

Only position `m` of each ring carries the variable weight. Multiplying the
row weights for a consistent choice therefore contributes one factor for
each variable assigned true.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

/-- For consistent ring orientations the product of all row weights is the
weight of the corresponding Boolean assignment. -/
theorem prod_ringWeight {k m : ℕ} {R : Type*} [CommMonoid R] (w : Fin k → R)
    (a : RingRow k m → Bool) (x : Fin k → Bool) (hx : ∀ v j, a (v, j) = x v) :
    (∏ u, ringWeight w u (a u)) = ∏ v, if x v then w v else 1 := by
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro v _
  let j₀ : Fin (m + 2) := ⟨m, by omega⟩
  rw [Finset.prod_eq_single_of_mem j₀ (Finset.mem_univ _)]
  · cases hv : x v <;> simp [ringWeight, ringLabel, hx, hv, j₀]
  · intro j _ hj
    have hval : j.val ≠ m := fun he => hj (Fin.ext he)
    simp [ringWeight, ringLabel, hval]

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentLabels
section
/-!
# Literal projections of the generic permanent

A weighted directed graph whose edges carry constants or variables gives a
projection of the permanent. A simultaneous reindexing of both matrix axes
lets us use any finite vertex type.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

/-- Relabeling the vertices bijectively preserves all cycle-cover weights. -/
theorem permanent_submatrix_equiv_self {I J R : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommSemiring R] (e : I ≃ J) (M : Matrix J J R) :
    (M.submatrix e e).permanent = M.permanent := by
  unfold Matrix.permanent
  apply Fintype.sum_equiv (Equiv.permCongr e)
  intro π
  apply Fintype.prod_equiv e
  intro i
  simp

/-- A finite matrix with literal labels is obtained by a projection of the
generic square matrix of the same order. -/
theorem exists_permanent_label_projection {V σ F : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring F] {n : ℕ} (hn : Fintype.card V = n) (label : V → V → σ ⊕ F) :
    ∃ φ : Projection F (Fin n × Fin n) σ, φ.hom (permanentPolynomial F n) =
      (Matrix.of fun i j => (label i j).elim X C).permanent := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  let φ : Projection F (Fin n × Fin n) σ := fun ij => label (e ij.1) (e ij.2)
  refine ⟨φ, ?_⟩
  let M : Matrix V V (MvPolynomial σ F) := Matrix.of fun i j => (label i j).elim X C
  calc
    φ.hom (permanentPolynomial F n) = (M.submatrix e e).permanent := by
      simp [permanentPolynomial, Matrix.permanent, Projection.hom, φ, M]
    _ = M.permanent := permanent_submatrix_equiv_self e M

variable {k m c : ℕ}

private theorem map_equalityMatrix {F R : Type*} [CommRing F] [CommRing R] (h : F →+* R)
    (b : F) (i j : Fin 3) : h (equalityMatrix b i j) = equalityMatrix (h b) i j := by
  fin_cases i <;> fin_cases j <;> simp [equalityMatrix]

private theorem map_ringLabel {F R : Type*} [CommRing F] [CommRing R] (h : F →+* R)
    (u : RingRow k m) (a : Bool) :
    (ringLabel (F := F) u a).map id h = ringLabel u a := by
  unfold ringLabel
  split <;> simp

/-- Scalar specialization of the graph acts entrywise on its scalar labels. -/
theorem map_graphLabels {F R : Type*} [CommRing F] [CommRing R] (h : F →+* R)
    (occ : Fin m → Fin k × Fin c × Bool) (b : F) (u v : Vertex k m c) :
    (graphLabels occ b u v).map id h = graphLabels occ (h b) u v := by
  rcases u with ⟨g, i⟩ | (x | a)
  · rcases v with ⟨g', j⟩ | y
    · simp [graphLabels, apply_ite h, map_equalityMatrix]
    · simp [graphLabels, apply_ite h]
  · simp only [graphLabels]
    split
    · exact map_ringLabel h x false
    · split
      · exact map_ringLabel h x true
      · simp
  · rcases v with ⟨g, j⟩ | y <;> simp [graphLabels, apply_ite h]

theorem card_graphVertex (k m c : ℕ) :
    Fintype.card (Vertex k m c) = 3 * m + k * (m + 2) + c := by
  simp only [Vertex, Interior, Exterior, RingRow, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  omega

/-- Reindex the gadget graph and use each entry as a literal variable or constant
of the generic permanent. This uses exactly three internal vertices per occurrence,
one ring of length `m + 2` per variable, and one vertex per clause. -/
theorem weightedLabelsProjection {F σ : Type*} [CommRing F]
    (occ : Fin m → Fin k × Fin c × Bool) (w : Projection F (Fin k) σ) (b : F) :
    ∃ φ : Projection F
        (Fin (3 * m + k * (m + 2) + c) × Fin (3 * m + k * (m + 2) + c)) σ,
      φ.hom (permanentPolynomial F (3 * m + k * (m + 2) + c)) =
        (graphMatrix occ (fun i => (w i).elim X C) (C b)).permanent := by
  let label (u v : Vertex k m c) : σ ⊕ F := (graphLabels occ b u v).elim w Sum.inr
  obtain ⟨φ, hp⟩ := exists_permanent_label_projection (card_graphVertex k m c) label
  refine ⟨φ, hp.trans ?_⟩
  congr 1
  ext u v
  simp only [Matrix.of_apply, graphMatrix, ← map_graphLabels (C : F →+* MvPolynomial σ F),
    label]
  cases graphLabels occ b u v <;> rfl

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentEntryProduct
section
/-!
# Separating exterior ring edges from occurrence ports

A ring row chooses either a direct edge to the next exterior column or an
edge to the first interior column of its occurrence gadget. Multiplying the
row choices uses each active occurrence port exactly once.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {R : Type*} [CommSemiring R] {k m c : ℕ}

/-- Under the variable-splitting equivalence, ring inputs factor into the
direct exterior product and one interior variable for each active occurrence. -/
theorem ringEntry_product (occ : Fin m → Fin k × Fin c × Bool) (a : RingRow k m → Bool) :
    (∏ u, sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u (a u)))) =
      C (directProduct (R := R) occ a) *
        ∏ g, if a (markedPosition occ g) = (occ g).2.2 then X (g, (0 : Fin 3)) else 1 := by
  let pick (u : RingRow k m) := markedPort occ u (a u)
  let direct (u : RingRow k m) : MvPolynomial (Exterior k m c) R :=
    if (pick u).isSome then 1 else X (.inl (ringTarget u (a u)))
  let port (g : Fin m) : MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R) := X (g, 0)
  have entry (u : RingRow k m) :
      sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u (a u))) =
        C (direct u) * (pick u).elim 1 port := by
    cases hp : markedPort occ u (a u) <;> simp [pick, direct, port, ringEntry, hp]
  have hpick (u : RingRow k m) (g : Fin m) :
      pick u = some g ↔ u = markedPosition occ g ∧ decide (a (markedPosition occ g) = (occ g).2.2) = true := by
    simp only [pick, decide_eq_true_eq, markedPort_eq_some]
    exact and_congr_right fun he => he ▸ Iff.rfl
  rw [Finset.prod_congr rfl (fun u _ => entry u), Finset.prod_mul_distrib, ← map_prod]
  congr 1
  simpa [port] using prod_optional_ports pick (markedPosition occ)
    (fun g => decide (a (markedPosition occ g) = (occ g).2.2)) hpick port

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentExterior
section
/-!
# Exterior columns after matching the two gadget ports

In a compatible choice, each occurrence used by its variable ring is also chosen
by its clause. Its two exits supply the missing ring and clause columns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped Classical

variable {k m c : ℕ} {R : Type*} [CommSemiring R]
variable (occ : Fin m → Fin k × Fin c × Bool) (a : RingRow k m → Bool)

/-- The exits of the active gadgets replace exactly the ring columns omitted
by the direct edges. -/
private theorem restore_ring_columns :
    directProduct (R := R) occ a *
        (∏ g, if a (markedPosition occ g) = (occ g).2.2 then X (ringExit occ g) else 1) =
      ∏ u, X (.inl (ringTarget u (a u))) := by
  let active (g : Fin m) := decide (a (markedPosition occ g) = (occ g).2.2)
  have hp (u : RingRow k m) (g : Fin m) :
      markedPort occ u (a u) = some g ↔ u = markedPosition occ g ∧ active g = true := by
    rw [markedPort_eq_some]
    simp only [active, decide_eq_true_eq]
    exact and_congr_right (fun h => h ▸ Iff.rfl)
  have hr := prod_optional_ports (fun u => markedPort occ u (a u)) (markedPosition occ)
    active hp (fun g => (X (ringExit occ g) : MvPolynomial (Exterior k m c) R))
  simp only [active, decide_eq_true_eq] at hr
  rw [← hr, directProduct, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro u _
  cases h : markedPort occ u (a u) with
  | none => simp
  | some g =>
    obtain ⟨hpos, hbit⟩ := (markedPort_eq_some occ u (a u) g).mp h
    simp [ringExit, ← hpos, ← hbit]

/-- A matched term uses every clause column once and the same ring columns as
the original ring assignment. -/
theorem matched_exterior_columns (y : Fin c → Fin m)
    (hy : ∀ z, (occ (y z)).2.1 = z)
    (hmatch : ∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g) :
    directProduct (R := R) occ a *
      (∏ g, if a (markedPosition occ g) = (occ g).2.2
        then X (ringExit occ g) * X (clauseExit occ g) else 1) =
      (∏ u, X (.inl (ringTarget u (a u)))) * ∏ z : Fin c, X (.inr z) := by
  have hsplit :
      (∏ g, if a (markedPosition occ g) = (occ g).2.2
        then X (ringExit occ g) * X (clauseExit occ g) else 1) =
      (∏ g, if a (markedPosition occ g) = (occ g).2.2 then X (ringExit occ g) else 1) *
        (∏ g, if y (occ g).2.1 = g then (X (clauseExit occ g) : MvPolynomial (Exterior k m c) R)
          else 1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    by_cases h : a (markedPosition occ g) = (occ g).2.2
    · simp [h, (hmatch g).mp h]
    · simp [h, mt (hmatch g).mpr h]
  have hc := prod_clause_ports y (fun g => (occ g).2.1) hy
    (fun g => (X (clauseExit occ g) : MvPolynomial (Exterior k m c) R))
  rw [hsplit, ← mul_assoc, restore_ring_columns, ← hc]
  simp [clauseExit, hy]

/-- A matched term supplies the full exterior degree exactly for consistent rings. -/
theorem coeff_exterior_matched (y : Fin c → Fin m)
    (hy : ∀ z, (occ (y z)).2.1 = z)
    (hmatch : ∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g) :
    (directProduct (R := R) occ a *
      (∏ g, if a (markedPosition occ g) = (occ g).2.2
        then X (ringExit occ g) * X (clauseExit occ g) else 1)).coeff
      (fullDegree (Exterior k m c)) = if ∀ v j, a (v, j) = a (v, 0) then 1 else 0 := by
  rw [matched_exterior_columns occ a y hy hmatch, coeff_ring_clause_columns]

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentFactors
section
/-!
# Coefficient extraction on disjoint variable blocks

When a product has one factor for each block of variables, each choice of monomials
in the factors contributes to a different monomial of the product.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped BigOperators

variable {G J V R : Type*} [CommSemiring R]

private theorem blockDegrees_apply [Fintype G] (d : G → J →₀ ℕ) (g : G) (j : J) :
    (∑ i, (d i).mapDomain (Prod.mk i)) (g, j) = d g j := by
  classical
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single g]
  · exact Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective g) _ _
  · intro i _ hi
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨_, he⟩
    exact hi (congrArg Prod.fst he)
  · simp

private theorem blockDegrees_eq_full_iff [Fintype G] [DecidableEq G]
    [Fintype J] [DecidableEq J] (d : G → J →₀ ℕ) :
    (∑ i, (d i).mapDomain (Prod.mk i)) = fullDegree (G × J) ↔ d = fun _ => fullDegree J := by
  constructor
  · intro h
    funext g
    ext j
    simpa only [blockDegrees_apply, fullDegree_apply] using DFunLike.congr_fun h (g, j)
  · rintro rfl
    ext ⟨g, j⟩
    simp only [blockDegrees_apply, fullDegree_apply]

/-- Each block must supply exactly its own squarefree monomial. -/
theorem coeff_fullDegree_prod_rename [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J]
    (f : G → MvPolynomial J R) :
    (∏ g, rename (Prod.mk g) (f g)).coeff (fullDegree (G × J)) =
      ∏ g, (f g).coeff (fullDegree J) := by
  classical
  have hexp (g : G) : rename (Prod.mk g) (f g) =
      ∑ d ∈ (f g).support, monomial (d.mapDomain (Prod.mk g)) ((f g).coeff d) := by
    conv_lhs => rw [(f g).as_sum, map_sum]
    simp only [rename_monomial]
  simp only [hexp, Finset.prod_univ_sum, prod_monomials, coeff_sum, coeff_monomial,
    blockDegrees_eq_full_iff, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Fintype.mem_piFinset, mem_support_iff, not_forall, not_not] at h
    obtain ⟨g, hg⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ g) hg).symm

/-- Squarefree coefficient extraction across a sum of variable types can be performed
in two steps, first in the left block and then in the right block. -/
theorem coeff_fullDegree_sum [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
    (p : MvPolynomial (J ⊕ V) R) :
    p.coeff (fullDegree (J ⊕ V)) =
      ((sumAlgEquiv R J V p).coeff (fullDegree J)).coeff (fullDegree V) := by
  change p.coeff (fullDegree (J ⊕ V)) =
    (AddMonoidAlgebra.domCongr R R Finsupp.sumFinsuppAddEquivProdFinsupp p).coeff
      (fullDegree J, fullDegree V)
  rw [AddMonoidAlgebra.coeff_domCongr]
  congr 1
  ext (j | v) <;> simp only [fullDegree_apply, Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl,
    Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr]

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentPortProduct
section
/-!
# Coefficient of a product of equality gadgets

Each copy has three private columns. Once the incoming port choices have been
fixed, the squarefree coefficient factors across copies. A disagreement in a
single copy makes the entire coefficient vanish.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- All incoming port pairs must agree, and each used pair contributes both
of its exit weights. -/
theorem coeff_portProduct {m : ℕ} (b : R) (hb : -2 * b = 1) (A B : Fin m → R)
    (active picked : Fin m → Bool) :
    ((∏ g, rename (Prod.mk g) (equalityRows b (A g) (B g))) *
      (∏ g, if active g then X (g, (0 : Fin 3)) else 1) *
      (∏ g, if picked g then X (g, (1 : Fin 3)) else 1)).coeff
        (fullDegree (Fin m × Fin 3)) =
      if ∀ g, active g = picked g then ∏ g, if active g then A g * B g else 1 else 0 := by
  let localRows (g : Fin m) : MvPolynomial (Fin 3) R :=
    (if active g then X 0 else 1) * (if picked g then X 1 else 1) * equalityRows b (A g) (B g)
  have hprod :
      (∏ g, rename (Prod.mk g) (equalityRows b (A g) (B g))) *
        (∏ g, if active g then X (g, (0 : Fin 3)) else 1) *
        (∏ g, if picked g then X (g, (1 : Fin 3)) else 1) =
      ∏ g, rename (Prod.mk g) (localRows g) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    cases ha : active g <;> cases hp : picked g <;> simp [localRows, ha, hp, mul_comm, mul_left_comm, mul_assoc]
  rw [hprod, coeff_fullDegree_prod_rename]
  simp only [localRows, coeff_equalityRows b _ _ hb]
  by_cases h : ∀ g, active g = picked g
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro g _
    rw [h g]
    cases picked g <;> rfl
  · rw [ite_eq_right h]
    obtain ⟨g, hg⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ g)
    cases ha : active g <;> cases hp : picked g <;> simp_all

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineSimulation
section
/-!
# Finite tape windows for the coefficient verifier

For a run of at most `r` steps, keep `2*r+1` cells of each tape centered at its
current head. A move shifts this array by one, reading a blank at the outside
edge. The cells with distance at most the remaining running time continue to
agree with the unbounded two-way tapes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

/-- A cell of the finite tape window of radius `r`, numbered from the left edge. -/
abbrev WindowCell (r : ℕ) := Fin (2 * r + 1)
/-- The symbol stored at each cell of a finite head-centered tape window. -/
abbrev WindowTape (r : ℕ) := WindowCell r → Symbol

/-- The cell scanned by the head in a radius-`r` window. -/
def windowCenter (r : ℕ) : WindowCell r := ⟨r, by omega⟩

/-- The old cell which moves into a given position after a head motion. -/
def shiftSource {r : ℕ} (move : Fin 3) (i : WindowCell r) : Option (WindowCell r) :=
  match move.val with
  | 0 => some i
  | 1 => if i.val = 0 then none else some ⟨i.val - 1, by have := i.isLt; omega⟩
  | _ => if h : i.val + 1 < 2 * r + 1 then some ⟨i.val + 1, h⟩ else none

/-- Write the head cell, then move the head and shift the whole window. -/
def windowUpdate {r : ℕ} (old : WindowTape r) (write move : Fin 3) (i : WindowCell r) : Symbol :=
  match shiftSource move i with
  | none => 0
  | some j => if j = windowCenter r then write else old j

/-- A machine configuration restricted to the two tape windows used by the bounded verifier. -/
structure WindowConfig (extra r : ℕ) where
  /-- Current running or halting state in the window simulation. -/
  state : Fin (extra + 2)
  /-- The head-centered window of the input tape. -/
  firstTape : WindowTape r
  /-- The head-centered window of the work tape. -/
  secondTape : WindowTape r

/-- State bits, followed by the symbol bits of the two finite tape windows. -/
abbrev WindowRegister (n r : ℕ) := Fin (n + 2) ⊕ (Bool × WindowCell r × Symbol)

/-- Boolean tests for the current state at each candidate state index and for each candidate
symbol at every represented cell of either tape. -/
def registerEncoding {n e r : ℕ} (c : WindowConfig e r) : WindowRegister n r → Bool
  | .inl q => decide (c.state.val = q.val)
  | .inr (false, i, s) => decide (c.firstTape i = s)
  | .inr (true, i, s) => decide (c.secondTape i = s)

/-- Look up the literal transition row using the current state and the symbols at both window
centers. -/
def windowBranches {r : ℕ} (p : Program) (c : WindowConfig p.extra r) : Branches p.extra :=
  p.rows[(c.state.val - 2) * 9 + (c.firstTape (windowCenter r)).val * 3 +
    (c.secondTape (windowCenter r)).val]?.getD .stop

/-- Select a branch using the path bit. A deterministic row accepts only the false choice bit. -/
def chosenInstruction {extra : ℕ} (row : Branches extra) (bit : Bool) :
    Option (Instruction extra) :=
  match row with
  | .stop => none
  | .one a => if bit then none else some a
  | .two a b => some (if bit then b else a)

/-- Select the next instruction of a running configuration from the literal table and path bit. -/
def windowInstruction {r : ℕ} (p : Program) (c : WindowConfig p.extra r) (bit : Bool) :
    Option (Instruction p.extra) :=
  if 2 ≤ c.state.val then chosenInstruction (windowBranches p c) bit else none

/-- Apply one instruction, updating the state and recentering both finite tape windows after
their head moves. -/
def windowAdvance {extra r : ℕ} (c : WindowConfig extra r) (a : Instruction extra) :
    WindowConfig extra r where
  state := a.target
  firstTape := windowUpdate c.firstTape a.firstSymbol a.firstMove
  secondTape := windowUpdate c.secondTape a.secondSymbol a.secondMove

/-- One deterministic step, including rejection of invalid choices and nonzero padding. -/
def windowStep {r : ℕ} (p : Program) (c : WindowConfig p.extra r) (bit : Bool) :
    WindowConfig p.extra r :=
  match windowInstruction p c bit with
  | some a => windowAdvance c a
  | none => { c with state := if c.state.val = 1 ∧ bit = false then 1 else 0 }

/-- Signed displacement of a window cell from the head. -/
def windowOffset {r : ℕ} (i : WindowCell r) : ℤ := (i.val : ℤ) - r

/-- Agreement on all cells reachable in the remaining `t` transitions. -/
def TapeAgrees {r : ℕ} (t : ℕ) (w : WindowTape r) (c : Turing.Tape Symbol) : Prop :=
  ∀ i, -(t : ℤ) ≤ windowOffset i → windowOffset i ≤ t → w i = c.nth (windowOffset i)

/-- The finite and unbounded configurations have the same state, and their two tapes agree at
every represented offset between minus t and t, inclusive. -/
structure WindowAgrees {extra r : ℕ} (t : ℕ) (w : WindowConfig extra r) (c : Config extra) :
    Prop where
  state : w.state = c.state
  first : TapeAgrees t w.firstTape c.firstTape
  second : TapeAgrees t w.secondTape c.secondTape

theorem TapeAgrees.head {r t : ℕ} {w : WindowTape r} {c : Turing.Tape Symbol}
    (h : TapeAgrees t w c) : w (windowCenter r) = c.head := by
  simpa [windowOffset, windowCenter] using h (windowCenter r) (by simp [windowOffset, windowCenter])
    (by simp [windowOffset, windowCenter])

private theorem TapeAgrees.mono {r t : ℕ} {w : WindowTape r} {c : Turing.Tape Symbol}
    (h : TapeAgrees (t + 1) w c) : TapeAgrees t w c :=
  fun i hlo hhi => h i (by omega) (by omega)

private theorem shiftSource_inside {r t : ℕ} (hr : t + 1 ≤ r) (m : Fin 3) (i : WindowCell r)
    (hlo : -(t : ℤ) ≤ windowOffset i) (hhi : windowOffset i ≤ t) :
    ∃ j, shiftSource m i = some j ∧
      windowOffset j = windowOffset i + (if m.val = 0 then 0 else if m.val = 1 then -1 else 1) := by
  unfold windowOffset at *
  have hi := i.isLt
  rcases m with ⟨m, hm⟩
  match m with
  | 0 => exact ⟨i, rfl, by simp⟩
  | 1 =>
    have hpos : i.val ≠ 0 := by omega
    exact ⟨⟨i.val - 1, by omega⟩, by simp [shiftSource, hpos], by simp; omega⟩
  | m + 2 =>
    have hlt : i.val + 1 < 2 * r + 1 := by omega
    exact ⟨⟨i.val + 1, hlt⟩, by simp [shiftSource, hlt], by simp; omega⟩

private theorem windowBranches_eq {r t : ℕ} (p : Program) {w : WindowConfig p.extra r}
    {c : Config p.extra} (h : WindowAgrees t w c) : windowBranches p w = branches p c := by
  simp [windowBranches, branches, h.state, h.first.head, h.second.head]


private theorem updateTape_nth (c : Turing.Tape Symbol) (b m : Fin 3) (i : ℤ) :
    (updateTape c b m).nth i =
      (c.write b).nth (i + (if m.val = 0 then 0 else if m.val = 1 then -1 else 1)) := by
  rcases m with ⟨m, hm⟩
  match m with
  | 0 => simp [updateTape]
  | 1 => simp [updateTape, sub_eq_add_neg]
  | m + 2 => simp [updateTape]

private theorem TapeAgrees.update {r t : ℕ} {w : WindowTape r} {c : Turing.Tape Symbol}
    (h : TapeAgrees (t + 1) w c) (hr : t + 1 ≤ r) (b m : Fin 3) :
    TapeAgrees t (windowUpdate w b m) (updateTape c b m) := by
  intro i hlo hhi
  obtain ⟨j, hj, hoff⟩ := shiftSource_inside hr m i hlo hhi
  have hlo' : -(↑(t + 1 : ℕ) : ℤ) ≤ windowOffset j := by
    rw [hoff]
    split_ifs <;> omega
  have hhi' : windowOffset j ≤ (t + 1 : ℕ) := by
    rw [hoff]
    split_ifs <;> omega
  have hc : j = windowCenter r ↔ windowOffset j = 0 := by
    rw [Fin.ext_iff]
    simp only [windowCenter, windowOffset]
    omega
  rw [updateTape_nth, ← hoff, Turing.Tape.write_nth]
  simp only [windowUpdate, hj, hc, h j hlo' hhi']

private theorem WindowAgrees.advance {r t extra : ℕ}
    {w : WindowConfig extra r} {c : Config extra}
    (h : WindowAgrees (t + 1) w c) (hr : t + 1 ≤ r) (a : Instruction extra) :
    WindowAgrees t (windowAdvance w a) (advance c a) :=
  ⟨rfl, h.first.update hr _ _, h.second.update hr _ _⟩

/-- One tick preserves agreement on the portion of the tape reachable by future ticks. -/
theorem windowStep_agrees {r t : ℕ} (p : Program) {w : WindowConfig p.extra r}
    {c : Config p.extra} (h : WindowAgrees (t + 1) w c) (hr : t + 1 ≤ r) (bit : Bool) :
    WindowAgrees t (windowStep p w bit) (choiceStep p c bit) := by
  have hw := windowBranches_eq p h
  by_cases ha : c.state.val = 1
  · cases bit <;> simp [windowStep, windowInstruction, choiceStep, h.state, ha] <;>
      exact ⟨by apply Fin.ext; simp [reject, ha], h.first.mono, h.second.mono⟩
  by_cases hz : c.state.val = 0
  · simp [windowStep, windowInstruction, choiceStep, h.state, hz]
    exact ⟨by apply Fin.ext; simp [hz], h.first.mono, h.second.mono⟩
  have hrun : 2 ≤ c.state.val := by omega
  simp only [windowStep, windowInstruction, choiceStep, h.state, hw, hrun, ha, hz, ite_true,
    ite_false, false_and]
  cases hb : branches p c with
  | stop => exact ⟨rfl, h.first.mono, h.second.mono⟩
  | one a =>
    cases bit
    · exact h.advance hr a
    · exact ⟨rfl, h.first.mono, h.second.mono⟩
  | two a b => exact h.advance hr _

/-- Run the machine on a finite window, consuming one bit per step. -/
def windowRun {r : ℕ} (p : Program) (c : WindowConfig p.extra r) (bits : List Bool) :
    WindowConfig p.extra r :=
  bits.foldl (windowStep p) c

theorem windowRun_agrees {r : ℕ} (p : Program) (bits : List Bool) (hr : bits.length ≤ r)
    (w : WindowConfig p.extra r) (c : Config p.extra) (h : WindowAgrees bits.length w c) :
    WindowAgrees 0 (windowRun p w bits) (bits.foldl (choiceStep p) c) := by
  induction bits generalizing w c with
  | nil => exact h
  | cons b bs ih =>
    exact ih (by simp at hr; omega) _ _ (windowStep_agrees p h hr b)

/-- Load input bits on and to the right of the first tape head. -/
def windowInitial {n : ℕ} (p : Program) (r : ℕ) (x : Fin n → Bool) :
    WindowConfig p.extra r where
  state := if h : p.extra = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩
  firstTape := fun i =>
    if h : r ≤ i.val ∧ i.val - r < n then if x ⟨i.val - r, h.2⟩ then 2 else 1 else 0
  secondTape := fun _ => 0

private theorem tape_nth_mk₁ (xs : List Symbol) (i : ℤ) :
    (Turing.Tape.mk₁ xs).nth i = if 0 ≤ i then xs[i.toNat]?.getD 0 else 0 := by
  cases i with
  | ofNat k =>
    change (Turing.Tape.mk' (Turing.ListBlank.mk []) (Turing.ListBlank.mk xs)).nth (k : ℤ) = _
    simp [Turing.ListBlank.nth_mk]
    rw [← List.getD_default_eq_getI, List.getD_eq_getElem?_getD]
    rfl
  | negSucc k =>
    change (Turing.ListBlank.mk ([] : List Symbol)).nth k = _
    simp [Turing.ListBlank.nth_mk]

theorem windowInitial_agrees {n : ℕ} (p : Program) (r t : ℕ) (x : Fin n → Bool) :
    WindowAgrees t (windowInitial p r x) (initial p (List.ofFn x)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i _ _
    change (if h : r ≤ i.val ∧ i.val - r < n then if x ⟨i.val - r, h.2⟩ then 2 else 1 else 0)
      = (Turing.Tape.mk₁ ((List.ofFn x).map fun b => if b then (2 : Symbol) else 1)).nth (windowOffset i)
    rw [tape_nth_mk₁]
    have hto : (windowOffset i).toNat = i.val - r := by unfold windowOffset; omega
    have hnonneg : 0 ≤ windowOffset i ↔ r ≤ i.val := by unfold windowOffset; omega
    simp only [hto, hnonneg]
    by_cases hlo : r ≤ i.val
    · by_cases hhi : i.val - r < n
      · simp [hlo, hhi]
      · simp [hlo, hhi]
    · simp [hlo]
  · intro i _ _
    change 0 = (Turing.Tape.mk₁ []).nth (windowOffset i)
    simp [tape_nth_mk₁]

/-- The bounded register machine computes the canonical witness predicate for the actual
two-way-tape program, including both halting states and all branch counts. -/
theorem windowRun_acceptsChoices {n : ℕ} (p : Program) (t r : ℕ) (ht : t ≤ r)
    (x : Fin n → Bool) (w : Fin t → Bool) :
    decide ((windowRun p (windowInitial p r x) (List.ofFn w)).state.val = 1) =
      acceptsChoices p t (initial p (List.ofFn x)) w := by
  rw [acceptsChoices_eq_foldl]
  have h := windowRun_agrees p (List.ofFn w) (by simpa using ht) _ _
    (windowInitial_agrees p r (List.ofFn w).length x)
  rw [h.state]

end UniversalMachine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PairedFamily
section
/-!
# Paired variables for the universal counting polynomial

In equation (1.1) of *VP and VNP differ over every field*, the monomial for a word
`x` takes precisely one variable from each pair, with the second index recording its bit.
The coefficient and degree calculations hold for every coefficient function over a
commutative semiring.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- The exponent vector for the word `x` in the paired variables. -/
noncomputable def pairedExponent (x : Fin n → Bool) : (Fin n × Bool) →₀ ℕ :=
  ∑ j, Finsupp.single (j, x j) 1

@[simp] theorem pairedExponent_apply (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    pairedExponent x (i, b) = if x i = b then 1 else 0 := by
  classical
  rw [pairedExponent, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp [Finsupp.single_apply]
  · intro j _ hji
    simp [hji]
  · simp

theorem pairedExponent_injective : Function.Injective (@pairedExponent n) := by
  intro x y h
  funext i
  have e := DFunLike.congr_fun h (i, y i)
  simpa [pairedExponent_apply] using e

/-- The polynomial in (1.1), with `u` providing its coefficients. -/
noncomputable def pairedPolynomial (u : (Fin n → Bool) → R) : MvPolynomial (Fin n × Bool) R :=
  ∑ x, C (u x) * ∏ j, X (j, x j)

theorem pairedPolynomial_eq_sum_monomial (u : (Fin n → Bool) → R) :
    pairedPolynomial u = ∑ x, monomial (pairedExponent x) (u x) := by
  simp only [pairedPolynomial, pairedExponent, monomial_sum_index, X]

/-- The coefficient of the monomial indexed by `x` recovers the value at `x`. -/
@[simp] theorem coeff_pairedPolynomial (u : (Fin n → Bool) → R) (x : Fin n → Bool) :
    (pairedPolynomial u).coeff (pairedExponent x) = u x := by
  classical
  simp [pairedPolynomial_eq_sum_monomial, coeff_monomial,
    pairedExponent_injective.eq_iff]

theorem pairedPolynomial_isHomogeneous (u : (Fin n → Bool) → R) :
    (pairedPolynomial u).IsHomogeneous n := by
  rw [pairedPolynomial_eq_sum_monomial]
  apply IsHomogeneous.sum
  intro x _
  apply isHomogeneous_monomial
  simp [pairedExponent, Finsupp.degree_single]

/-- Each individual variable has degree at most one, including in positive characteristic. -/
theorem pairedPolynomial_multilinear (u : (Fin n → Bool) → R) (z : Fin n × Bool) :
    (pairedPolynomial u).degreeOf z ≤ 1 := by
  classical
  rw [pairedPolynomial_eq_sum_monomial]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun x _ ↦ ?_)
  by_cases h : u x = 0
  · simp [h]
  · rcases z with ⟨i, b⟩
    rw [degreeOf_monomial_eq _ _ h, pairedExponent_apply]
    split <;> decide

theorem map_pairedPolynomial {S : Type*} [CommSemiring S] (f : R →+* S)
    (u : (Fin n → Bool) → R) :
    MvPolynomial.map f (pairedPolynomial u) = pairedPolynomial (f ∘ u) := by
  simp [pairedPolynomial]

theorem pairedPolynomial_totalDegree (u : (Fin n → Bool) → R) (x : Fin n → Bool)
    (hx : u x ≠ 0) : (pairedPolynomial u).totalDegree = n := by
  apply (pairedPolynomial_isHomogeneous u).totalDegree
  intro h
  apply hx
  rw [← coeff_pairedPolynomial u x, h]
  rfl

/-- Equation (1.1) over the integers, using the clocked table encoding from §1.1. -/
noncomputable def P (n : ℕ) : MvPolynomial (Fin n × Bool) ℤ :=
  pairedPolynomial (fun x ↦ (acceptingCount x : ℤ))

/-- Interpretation of the integer polynomial in a commutative ring. -/
theorem map_P {S : Type*} [CommRing S] (n : ℕ) :
    MvPolynomial.map (Int.castRingHom S) (P n) =
      pairedPolynomial (fun x ↦ (acceptingCount x : S)) := by
  rw [P, map_pairedPolynomial]
  simp [Function.comp_def]

/-- Expansion over input words and their canonical machine-choice strings. The verifier
in this identity is the deterministic Boolean function `verifiesInput`. -/
theorem map_P_eq_sum_witnesses {S : Type*} [CommRing S] (n : ℕ) :
    MvPolynomial.map (Int.castRingHom S) (P n) =
      ∑ x : Fin n → Bool, ∑ w : Fin (n ^ clockExponent) → Bool,
        (if verifiesInput x w then 1 else 0) *
          ∏ j, (X (j, x j) : MvPolynomial (Fin n × Bool) S) := by
  rw [map_P, pairedPolynomial]
  apply Finset.sum_congr rfl
  intro x _
  rw [acceptingCount_eq_sum_witnesses, map_sum, Finset.sum_mul]
  simp [apply_ite C]

@[simp] theorem coeff_P (x : Fin n → Bool) :
    (P n).coeff (pairedExponent x) = (acceptingCount x : ℤ) :=
  coeff_pairedPolynomial _ _

theorem P_isHomogeneous (n : ℕ) : (P n).IsHomogeneous n :=
  pairedPolynomial_isHomogeneous _

theorem P_multilinear (n : ℕ) (z : Fin n × Bool) : (P n).degreeOf z ≤ 1 :=
  pairedPolynomial_multilinear _ _

/-- The formal total degree remains exactly `n` after base change, including in positive
characteristic. For positive lengths, the all-zero input has exactly one accepting path. -/
theorem totalDegree_map_P {S : Type*} [CommRing S] [Nontrivial S] (n : ℕ) :
    (MvPolynomial.map (Int.castRingHom S) (P n)).totalDegree = n := by
  rw [map_P]
  by_cases hn : n = 0
  · subst n
    exact Nat.le_zero.mp (pairedPolynomial_isHomogeneous _).totalDegree_le
  · apply pairedPolynomial_totalDegree _ (fun _ ↦ false)
    simp [acceptingCount_allFalse (Nat.pos_of_ne_zero hn)]

theorem P_totalDegree (n : ℕ) : (P n).totalDegree = n := by
  by_cases hn : n = 0
  · subst n
    exact Nat.le_zero.mp (P_isHomogeneous 0).totalDegree_le
  · apply pairedPolynomial_totalDegree _ (fun _ ↦ false)
    simp [acceptingCount_allFalse (Nat.pos_of_ne_zero hn)]

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.Pinning
section
/-!
# Pinning the program bits

In §1.1 of *VP and VNP differ over every field*, a fixed prefix selects a
program, and the remaining bits encode a directed graph. Pinning a prefix
removes every monomial belonging to a different program. The Hamiltonian
cycle projection follows whenever the selected program counts each spanning
cycle once and rejects all other adjacency matrices within the clock.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped BigOperators
open MvPolynomial

section

variable {E R : Type*} [CommSemiring R] {p k : ℕ}

/-- The projection pins the prefix. Each suffix bit selects either one or its edge variable. -/
def pinVariables (bits : Fin p → Bool) (edge : Fin k ≃ E) : Projection R (Fin (p + k) × Bool) E :=
  fun v => Fin.append (fun i ↦ Sum.inr (if v.2 = bits i then 1 else 0))
    (fun j ↦ if v.2 then Sum.inl (edge j) else Sum.inr 1) v.1

private def appendEdgeBits (edge : Fin k ≃ E) :
    ((Fin p → Bool) × (E → Bool)) ≃ (Fin (p + k) → Bool) where
  toFun w := Fin.append w.1 (w.2 ∘ edge)
  invFun w := (w ∘ Fin.castAdd k, fun e ↦ w (Fin.natAdd p (edge.symm e)))
  left_inv := by
    intro w
    ext i <;> simp [Function.comp_def]
  right_inv := by
    intro w
    simpa [Function.comp_def] using (Fin.append_castAdd_natAdd (f := w))

private theorem pinVariables_product [Fintype E] (bits actual : Fin p → Bool)
    (edge : Fin k ≃ E) (x : E → Bool) :
    (∏ j, (pinVariables (R := R) bits edge (j, Fin.append actual (x ∘ edge) j)).elim X C) =
      if actual = bits then ∏ e, if x e then X e else 1 else 0 := by
  rw [Fin.prod_univ_add]
  simp only [pinVariables, Fin.append_left, Fin.append_right, Function.comp_apply,
    Sum.elim_inr, apply_ite C, map_one, map_zero,
    apply_ite (fun z : E ⊕ R => z.elim X C), Sum.elim_inl]
  simp only [Fintype.prod_boole, ← funext_iff]
  split_ifs
  · simpa using edge.prod_comp (fun e ↦ (if x e then X e else 1 : MvPolynomial E R))
  · exact zero_mul _

/-- The coefficient hypothesis concerns only words beginning with the chosen prefix. -/
theorem pairedPolynomial_pin [Fintype E] [DecidableEq E] (bits : Fin p → Bool)
    (edge : Fin k ≃ E) (u : (Fin (p + k) → Bool) → R) (w : (E → Bool) → R)
    (agree : ∀ x, u (Fin.append bits (x ∘ edge)) = w x) :
    (pinVariables bits edge).hom (pairedPolynomial u) = booleanPolynomial w := by
  classical
  simp only [Projection.hom, pairedPolynomial, map_sum, map_mul, eval₂Hom_C, map_prod, eval₂Hom_X']
  rw [← (appendEdgeBits (p := p) edge).sum_comp, Fintype.sum_prod_type]
  change (∑ a : Fin p → Bool, ∑ x : E → Bool, C (u (Fin.append a (x ∘ edge))) *
    ∏ j, (pinVariables bits edge (j, Fin.append a (x ∘ edge) j)).elim X C) = _
  simp only [pinVariables_product]
  rw [Finset.sum_eq_single bits]
  · simp [booleanPolynomial, agree]
  · intro a _ ha
    simp [ha]
  · simp

/-- Pinning a prefix whose coefficients recognize Hamiltonian adjacency matrices
projects the family member at length `p + m * m` to the directed cycle polynomial. -/
theorem pairedPolynomial_pin_hamiltonian (bits : Fin p → Bool) (m : ℕ)
    (u : (Fin (p + m * m) → Bool) → R)
    (agree : ∀ x : Fin m × Fin m → Bool,
      u (Fin.append bits (x ∘ finProdFinEquiv.symm)) = cycleIndicator R m x) :
    (pinVariables bits finProdFinEquiv.symm).hom (pairedPolynomial u) =
      hamiltonianCyclePolynomial R m :=
  (pairedPolynomial_pin bits finProdFinEquiv.symm u (cycleIndicator R m) agree).trans
    (booleanPolynomial_cycleIndicator R m)

/-- The selected integer counts may be recognized before base change to the field. -/
theorem P_pin_hamiltonian {p : ℕ} (bits : Fin p → Bool) (m : ℕ)
    (agree : ∀ x : Fin m × Fin m → Bool,
      acceptingCount (Fin.append bits (x ∘ finProdFinEquiv.symm)) = cycleIndicator ℕ m x)
    (S : Type*) [CommRing S] :
    (pinVariables bits finProdFinEquiv.symm).hom
      (MvPolynomial.map (Int.castRingHom S) (P (p + m * m))) =
      hamiltonianCyclePolynomial S m := by
  rw [map_P]
  apply pairedPolynomial_pin_hamiltonian
  intro x
  rw [agree]
  classical
  simp [cycleIndicator, Nat.cast_ite]

end

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseQuery
section
/-!
# Querying a grammar coefficient by leaf assignments

In equation (8.1) of *VP and VNP differ over every field*, the queried monomial
contains one distinct variable for each bit position. Its coefficient is the sum of
the parse weights, counting each bijective assignment of terminal occurrences to
matching query positions once.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open MvPolynomial
variable {V R H : Type*} {n m : ℕ} [CommSemiring R]

/-- A list of terminals contributes one copy of each listed variable. -/
theorem list_prod_X_eq_monomial (l : List V) :
    (l.map (X (R := R))).prod =
      monomial ((l.map (fun v ↦ Finsupp.single v 1)).sum) 1 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, X, monomial_mul_monomial, one_mul]

private theorem terminalExponents_eq_multiset [DecidableEq V] (l : List V) :
    (l.map (fun v ↦ Finsupp.single v (1 : ℕ))).sum = (l : Multiset V).toFinsupp := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← Multiset.toFinsupp_singleton, ← map_add]
    rfl

/-- The terminal exponent vector matches the queried monomial exactly when the two
words have the same multiset of variables. -/
theorem terminalExponents_eq_query_iff (l : List V) (q : Fin m → V) :
    (l.map (fun v ↦ Finsupp.single v (1 : ℕ))).sum = ∑ i, Finsupp.single (q i) 1 ↔
      (l : Multiset V) = (List.ofFn q : Multiset V) := by
  classical
  have he : ∑ i, Finsupp.single (q i) 1 =
      ((List.ofFn q).map (fun v ↦ Finsupp.single v (1 : ℕ))).sum := by
    simp [List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [he]
  rw [terminalExponents_eq_multiset, terminalExponents_eq_multiset]
  exact Multiset.toFinsupp.injective.eq_iff

variable [Fintype V] [Fintype H]
open scoped Classical

/-- Extract the coefficient by comparing multisets of terminal variables. -/
theorem coeff_eval_query_multiset (G : ParseGrammar R V H n) (d : Fin n) (h : H)
    (q : Fin m → V) :
    (G.eval d h).coeff (∑ i, Finsupp.single (q i) 1) =
      ∑ p : OrderedParse V H d.val,
        if (p.leaves : Multiset V) = (List.ofFn q : Multiset V) then G.weight d h p else 0 := by
  rw [G.eval_eq_sum, coeff_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [list_prod_X_eq_monomial, C_mul_monomial, coeff_monomial]
  simp [terminalExponents_eq_query_iff]

/-- For an injective query this coefficient counts one weight for each parse and each
bijective, label-preserving assignment of its leaves to the queried positions. -/
theorem coeff_eval_query_bijections (G : ParseGrammar R V H n) (d : Fin n) (h : H)
    (q : Fin m → V) (hq : Function.Injective q) :
    (G.eval d h).coeff (∑ i, Finsupp.single (q i) 1) =
      ∑ p : OrderedParse V H d.val, ∑ _ : LeafBijection p.leaves q, G.weight d h p := by
  rw [G.coeff_eval_query_multiset]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let := LeafBijection.subsingleton_of_injective p.leaves hq
  by_cases hmatch : (p.leaves : Multiset V) = (List.ofFn q : Multiset V)
  · obtain ⟨e⟩ := (LeafBijection.nonempty_iff _ _).mpr hmatch
    let : Unique (LeafBijection p.leaves q) := ⟨⟨e⟩, fun _ ↦ Subsingleton.elim _ _⟩
    simp [hmatch]
  · have : IsEmpty (LeafBijection p.leaves q) :=
      not_nonempty_iff.mp (fun he ↦ hmatch ((LeafBijection.nonempty_iff _ _).mp he))
    simp [hmatch]

/-- The query of (8.1) pairs the position index with the requested bit.
Distinct first coordinates make the query injective over every coefficient semiring. -/
theorem coeff_eval_paired_bijections (G : ParseGrammar R (Fin m × Bool) H n)
    (d : Fin n) (h : H) (x : Fin m → Bool) :
    (G.eval d h).coeff (pairedExponent x) =
      ∑ p : OrderedParse (Fin m × Bool) H d.val,
        ∑ _ : LeafBijection p.leaves (fun i ↦ (i, x i)), G.weight d h p := by
  refine (G.coeff_eval_query_bijections d h (fun i ↦ (i, x i)) fun _ _ e ↦
    congrArg Prod.fst e).trans ?_
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext
  simp

end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.GrammarLabels
section
/-!
# Integer polynomials in the grammar labels

In §8.1 of *VP and VNP differ over every field*, the label equations (8.1) use
one indeterminate per terminal or ordered binary production. Here `labelQuery`
is the polynomial `Bₓ` read at a specified state. Every parse with `a` leaves
contributes exactly `2a - 1` label factors.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial ParseGrammar

/-- A terminal production is indexed by its state and variable. A binary production
records the parent layer and state, the split, and the two ordered child states. -/
abbrev GrammarLabel (V H : Type*) (n : ℕ) := (H × V) ⊕ (Σ d : Fin n, H × Fin d.val × H × H)

/-- The state table over the integer polynomial ring with distinct indeterminate labels. -/
noncomputable def universalGrammar (V H : Type*) (n : ℕ) :
    ParseGrammar (MvPolynomial (GrammarLabel V H n) ℤ) V H n where
  terminal h v := X (.inl (h, v))
  binary d h b i j := X (.inr ⟨d, h, b, i, j⟩)

variable {V H R : Type*} {n m : ℕ}

/-- The scalar assigned to each production label by a given grammar. -/
def ParseGrammar.labelValue (G : ParseGrammar R V H n) : GrammarLabel V H n → R
  | .inl (h, v) => G.terminal h v
  | .inr ⟨d, h, b, i, j⟩ => G.binary d h b i j

/-- Specialize the universal integer labels to the entries of `G`. -/
noncomputable def ParseGrammar.specializeLabels [CommRing R] (G : ParseGrammar R V H n) :
    MvPolynomial (GrammarLabel V H n) ℤ →+* R := eval₂Hom (Int.castRingHom R) G.labelValue

variable [Fintype V] [Fintype H]

/-- Count all scalar labels, keeping the split index of each layer explicit. -/
theorem card_grammarLabel (n : ℕ) : Fintype.card (GrammarLabel V H n) =
    Fintype.card H * Fintype.card V + (∑ d : Fin n, d.val) * Fintype.card H ^ 3 := by
  simp only [GrammarLabel, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_fin, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- Substituting the scalar labels commutes with evaluation at each state. -/
theorem ParseGrammar.specialize_universalGrammar [CommRing R] (G : ParseGrammar R V H n)
    (d : Fin n) (h : H) :
    MvPolynomial.map G.specializeLabels ((universalGrammar V H n).eval d h) = G.eval d h := by
  symm
  apply G.eval_eq_of_recurrence
    (fun d h ↦ MvPolynomial.map G.specializeLabels ((universalGrammar V H n).eval d h))
  · intro d h hd
    rw [eval_terminal _ hd]
    simp [universalGrammar, specializeLabels, labelValue]
  · intro d h hd
    rw [eval_binary _ hd]
    simp [universalGrammar, specializeLabels, labelValue]

/-- Specialization of every formal coefficient of the universal grammar. -/
theorem ParseGrammar.specialize_coefficient [CommRing R] (G : ParseGrammar R V H n)
    (d : Fin n) (h : H) (e : V →₀ ℕ) :
    G.specializeLabels (((universalGrammar V H n).eval d h).coeff e) = (G.eval d h).coeff e := by
  rw [← coeff_map, G.specialize_universalGrammar]

/-- The integer coefficient query `Bₓ` of (8.1). At the start state the layer has
value `m - 1`, and the queried polynomial has degree `m` in the paired variables. -/
noncomputable def labelQuery (d : Fin n) (h : H) (x : Fin m → Bool) :
    MvPolynomial (GrammarLabel (Fin m × Bool) H n) ℤ :=
  ((universalGrammar (Fin m × Bool) H n).eval d h).coeff (pairedExponent x)

theorem ParseGrammar.specialize_labelQuery [CommRing R] (G : ParseGrammar R (Fin m × Bool) H n)
    (d : Fin n) (h : H) (x : Fin m → Bool) :
    G.specializeLabels (labelQuery d h x) = (G.eval d h).coeff (pairedExponent x) :=
  G.specialize_coefficient d h (pairedExponent x)

omit [Fintype V] [Fintype H] in
/-- Each tree uses one label per terminal leaf and one per binary internal vertex. -/
theorem universalGrammar_weight_isHomogeneous (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    ((universalGrammar V H n).weight d h p).IsHomogeneous (2 * d.val + 1) := by
  induction d using (measure (fun d : Fin n ↦ d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      cases p with
      | leaf v =>
        rw [weight_leaf]
        exact isHomogeneous_X ℤ (.inl (h, v) : GrammarLabel V H n)
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k + 1, hk⟩
        rw [weight_node]
        have hl := ih (leftDegree d b) (leftDegree_lt d b) i l
        have hr := ih (rightDegree d b) (rightDegree_lt d b) j r
        have hb := isHomogeneous_X ℤ (.inr ⟨d, h, b, i, j⟩ : GrammarLabel V H n)
        convert (hb.mul hl).mul hr using 1
        · rfl
        · have := split_degrees d b
          change 2 * d.val + 1 = _
          omega

/-- Reading any coefficient in the input variables leaves a homogeneous polynomial
in the production labels. -/
theorem universalGrammar_coeff_isHomogeneous (d : Fin n) (h : H) (e : V →₀ ℕ) :
    (((universalGrammar V H n).eval d h).coeff e).IsHomogeneous (2 * d.val + 1) := by
  rw [eval_eq_sum, coeff_sum]
  refine IsHomogeneous.sum _ _ _ fun p _ ↦ ?_
  rw [coeff_C_mul]
  let P : MvPolynomial V ℤ := (p.leaves.map X).prod
  have hcoeff : ((p.leaves.map (X (R := MvPolynomial (GrammarLabel V H n) ℤ))).prod).coeff e =
      C (P.coeff e) := by
    rw [← coeff_map]
    simp only [P, map_list_prod, List.map_map, Function.comp_def, MvPolynomial.map_X]
  rw [hcoeff]
  simpa using (universalGrammar_weight_isHomogeneous d h p).mul
    (isHomogeneous_C (GrammarLabel V H n) (P.coeff e))

theorem labelQuery_isHomogeneous (d : Fin n) (h : H) (x : Fin m → Bool) :
    (labelQuery d h x).IsHomogeneous (2 * d.val + 1) :=
  universalGrammar_coeff_isHomogeneous d h (pairedExponent x)

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0080x4
section


-- SOURCE OAI.Computability.VPVNP.RAMWordBounds
section
/-!
# Word bounds for burst RAM records

The address of a probe is already a word. Its starting cost and ordinal are
bounded by the total cost of the calls, including the one unit charged per
call. Initialization at site `a` uses `a` for both address and timestamp.
These bounds hold throughout every permutation of the padded input blocks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory

variable {w : ℕ}

/-- All three natural-valued fields of an occupied record fit in words. -/
def RecordFitsWord (r : Record (Word w)) : Prop :=
  r.address < 2 ^ w ∧ r.startCost < 2 ^ w ∧ r.ordinal < 2 ^ w

theorem eventRecords_bounds {start j : ℕ} {es : List (Event w)} {r : Record (Word w)}
    (hr : r ∈ eventRecords start j es) :
    r.address < 2 ^ w ∧ r.ordinal < j + countProbes es := by
  induction es generalizing j with
  | nil => simp [eventRecords] at hr
  | cons e es ih =>
    cases e with
    | tick | choice => exact ih hr
    | read a v | write a v =>
      rcases List.mem_cons.mp hr with rfl | ht
      · exact ⟨a.isLt, by change j < j + (1 + countProbes es); omega⟩
      · simpa only [countProbes, Nat.add_assoc] using ih ht

/-- The start and ordinal of a chronological probe are jointly bounded by the
ending cost. This estimate holds even for the final call at the budget cap. -/
theorem probeRecords_bounds {start : ℕ} {rs : List (Report w)} {r : Record (Word w)}
    (hr : r ∈ probeRecords start rs) :
    r.address < 2 ^ w ∧ r.startCost + r.ordinal < start + RAMBuckets.cost Report.probes rs := by
  induction rs generalizing start with
  | nil => simp [probeRecords] at hr
  | cons s rs ih =>
    rcases List.mem_append.mp hr with hs | ht
    · obtain ⟨ha, hj⟩ := eventRecords_bounds hs
      have he := (mem_eventRecords hs).2.1
      refine ⟨ha, ?_⟩
      simp only [RAMBuckets.cost, Report.probes, he]
      omega
    · simpa only [RAMBuckets.cost, Nat.add_assoc] using ih ht

theorem probeRecords_fitsWord {start : ℕ} {rs : List (Report w)} {r : Record (Word w)}
    (hcost : start + RAMBuckets.cost Report.probes rs ≤ 2 ^ w)
    (hr : r ∈ probeRecords start rs) : RecordFitsWord r := by
  obtain ⟨ha, ht⟩ := probeRecords_bounds hr
  exact ⟨ha, by omega, by omega⟩

theorem initialRecords_fitsWord (header : ℕ → Word w) {S : ℕ} {r : Record (Word w)}
    (hS : S ≤ 2 ^ w) (hr : r ∈ initialRecords S header) : RecordFitsWord r := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  have h := (List.mem_range.mp ha).trans_le hS
  exact ⟨h, h, Nat.two_pow_pos w⟩

theorem canonicalRecordBlocks_fitsWord (header : ℕ → Word w) {S H : ℕ} {rs : List (Report w)}
    {r : Record (Word w)} (hH : 0 < H) (hcap : RAMBuckets.cost Report.probes rs ≤ S * H)
    (hword : S * H < 2 ^ w) (hr : some r ∈ (canonicalRecordBlocks header S H rs).flatten) :
    RecordFitsWord r := by
  have hp := canonicalRecordBlocks_perm header hcap
  have hm := hp.mem_iff.mpr (List.mem_filterMap.mpr ⟨_, hr, rfl⟩)
  rcases List.mem_append.mp hm with hi | ht
  · exact initialRecords_fitsWord header ((Nat.le_mul_of_pos_right S hH).trans hword.le) hi
  · exact probeRecords_fitsWord (by simpa only [Nat.zero_add] using hcap.trans hword.le) ht

/-- Every occupied slot still fits in words after any sorting-network permutation. -/
theorem perm_canonicalRecordBlocks_fitsWord (header : ℕ → Word w) {S H : ℕ}
    {rs : List (Report w)} {out : List (Option (Record (Word w)))} {r : Record (Word w)}
    (hH : 0 < H) (hcap : RAMBuckets.cost Report.probes rs ≤ S * H) (hword : S * H < 2 ^ w)
    (hp : (canonicalRecordBlocks header S H rs).flatten.Perm out) (hr : some r ∈ out) :
    RecordFitsWord r :=
  canonicalRecordBlocks_fitsWord header hH hcap hword (hp.mem_iff.mpr hr)

end BurstRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSerialization
section
/-!
# Binary messages of the RAM transcript

Lemma 10.1 sends an eight-word successor message and a block of `4H`
five-word records at each cross-site sorting layer. Each word occupies exactly
`w` bits in little-endian order. The parsers below decode fixed-size fields and
check the input against the canonical encoding. This rejects unknown tags,
nonzero padding, and nonzero state fields for halted calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

open BurstRAM RAMMemory

/-- Least significant bit first. -/
def wordBits (w : ℕ) : Word w ≃ (Fin w → Bool) :=
  finFunctionFinEquiv.symm.trans ((Equiv.refl _).arrowCongr finTwoEquiv)

/-- Concatenate `k` fixed-width words in their given order. -/
def arrayBits (k w : ℕ) : (Fin k → Word w) ≃ (Fin (k * w) → Bool) :=
  (((Equiv.refl _).arrowCongr (wordBits w)).trans (Equiv.curry _ _ _).symm).trans
    (finProdFinEquiv.arrowCongr (Equiv.refl _))

variable {w k : ℕ}

theorem arrayBits_at (a : Fin k → Word w) (i : Fin k) (j : Fin w) :
    arrayBits k w a (finProdFinEquiv (i, j)) = wordBits w (a i) j := by
  simp [arrayBits, Equiv.curry]

theorem wordBits_zero (j : Fin w) : wordBits w 0 j = false := by
  change (finFunctionFinEquiv.symm (0 : Word w) j == 1) = false
  have hz : finFunctionFinEquiv.symm (0 : Word w) j = 0 := by
    apply Fin.ext
    simp [finFunctionFinEquiv_symm_apply_val]
  simp [hz]

/-- Natural-valued records from the trace, with their word range enforced
for all three counter/address fields. -/
structure WordRecord (w : ℕ) where
  /-- Whether this serialized record describes initialization, an external read, or an external
  write. -/
  kind : Kind
  /-- External word address of the recorded initialization or probe. -/
  address : Word w
  /-- Word initialized, returned by a read, or supplied to a write. -/
  value : Word w
  /-- Word-sized start-cost field used with the ordinal to order probes from the same address. -/
  startCost : Word w
  /-- Word-sized ordinal giving a probe’s position among the external accesses in its call. -/
  ordinal : Word w
  deriving DecidableEq

/-- Widen the address, start cost, and ordinal to natural numbers to obtain the memory record
used by the ordering and read checks. -/
def WordRecord.record (r : WordRecord w) : Record (Word w) :=
  ⟨r.kind, r.address.val, r.value, r.startCost.val, r.ordinal.val⟩

/-- Convert a memory record to word fields using bounds on its address, start cost, and
ordinal. -/
def WordRecord.ofRecord (r : Record (Word w))
    (h : RecordFitsWord r) : WordRecord w :=
  ⟨r.kind, ⟨r.address, h.1⟩, r.value, ⟨r.startCost, h.2.1⟩, ⟨r.ordinal, h.2.2⟩⟩

@[simp] theorem WordRecord.ofRecord_record (r : Record (Word w)) (h) :
    (WordRecord.ofRecord r h).record = r := rfl

theorem WordRecord.record_injective : Function.Injective (WordRecord.record (w := w)) := by
  rintro ⟨_, ⟨_, _⟩, _, ⟨_, _⟩, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩, _, ⟨_, _⟩, ⟨_, _⟩⟩ h
  cases h
  rfl

/-- A fixed-length word format with a left inverse. On arbitrary bit strings the
public decoder checks that re-encoding reproduces every bit. -/
structure Format (w k : ℕ) (α : Type*) where
  /-- The fixed array of width-w words that canonically represents a message. -/
  words : α → Fin k → Word w
  /-- Recover a candidate message from a fixed word array, with exact recovery on arrays
  produced by the encoder. -/
  parse : (Fin k → Word w) → α
  parse_words : ∀ a, parse (words a) = a

variable {α : Type*}

/-- Concatenate the message’s word fields in order, with each field written least significant
bit first. -/
def Format.encode (f : Format w k α) (a : α) : Fin (k * w) → Bool := arrayBits k w (f.words a)

/-- Parse the input bits as a word array and accept the resulting message exactly when
re-encoding it reproduces the input. -/
def Format.decode (f : Format w k α) (b : Fin (k * w) → Bool) : Option α :=
  let x := f.parse ((arrayBits k w).symm b)
  if f.encode x = b then some x else none

theorem Format.decode_iff (f : Format w k α) (b : Fin (k * w) → Bool) (x : α) :
    f.decode b = some x ↔ b = f.encode x := by
  constructor
  · simp only [Format.decode]
    split
    · rename_i h
      intro he
      cases he
      exact h.symm
    · simp
  · rintro rfl
    simp [Format.decode, Format.encode, f.parse_words]

theorem Format.encode_injective (f : Format w k α) : Function.Injective f.encode := by
  intro x y h
  exact Option.some.inj (((f.decode_iff _ x).2 rfl).symm.trans ((f.decode_iff _ y).2 h))

/-- The valid binary patterns are in bijection with the typed messages. -/
def Format.canonicalEquiv (f : Format w k α) : α ≃ {b // (f.decode b).isSome} where
  toFun a := ⟨f.encode a, by rw [(f.decode_iff _ a).2 rfl]; rfl⟩
  invFun b := (f.decode b.val).get b.property
  left_inv a := by
    apply Option.some.inj
    exact (Option.some_get _).trans ((f.decode_iff _ a).2 rfl)
  right_inv b := Subtype.ext ((f.decode_iff _ _).mp (Option.some_get _).symm).symm

def kindTag : Kind → Fin 4
  | .init => 1
  | .read => 2
  | .write => 3

def tagWord (hw : 2 ≤ w) (tag : Fin 4) : Word w :=
  ⟨tag.val, tag.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hw)⟩

/-- `(kind, address, value, start cost, ordinal)`. The all-zero tuple alone
encodes the empty record. The other tags are 1 for init, 2 for read, 3 for write. -/
def recordFormat (hw : 2 ≤ w) : Format w 5 (Option (WordRecord w)) where
  words
    | none => fun _ ↦ 0
    | some r => ![tagWord hw (kindTag r.kind), r.address, r.value, r.startCost, r.ordinal]
  parse a :=
    let mk := fun k ↦ some (WordRecord.mk k (a 1) (a 2) (a 3) (a 4))
    match (a 0).val with
    | 1 => mk .init
    | 2 => mk .read
    | 3 => mk .write
    | _ => none
  parse_words := by
    rintro (_ | ⟨k, a, v, c, j⟩)
    · rfl
    · cases k <;> rfl

theorem recordFormat_empty (hw : 2 ≤ w) : (recordFormat hw).encode none = fun _ ↦ false := by
  funext i
  obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact (arrayBits_at _ j t).trans (wordBits_zero t)

/-- Consecutive copies of the same format. Each record occupies its own
complete five-word interval in a sorting block. -/
def Format.replicate (f : Format w k α) (m : ℕ) : Format w (m * k) (Fin m → α) where
  words a i :=
    let p := finProdFinEquiv.symm i
    f.words (a p.1) p.2
  parse a i := f.parse (fun j ↦ a (finProdFinEquiv (i, j)))
  parse_words a := by
    funext i
    simp [f.parse_words]

/-- Format for a sorting block of 4H slots, each occupying five words and holding either a word
record or canonical padding. -/
def blockFormat (H : ℕ) (hw : 2 ≤ w) : Format w (4 * H * 5) (Fin (4 * H) → Option (WordRecord w)) :=
  (recordFormat hw).replicate (4 * H)

theorem block_decode_iff (H : ℕ) (hw : 2 ≤ w) (b : Fin (RAMLayout.blockBits H w) → Bool)
    (r : Fin (4 * H) → Option (WordRecord w)) :
    (blockFormat H hw).decode b = some r ↔ b = (blockFormat H hw).encode r :=
  Format.decode_iff ..

/-- Narrow a padded slot once its three natural-valued fields have been
checked against the word width. -/
def narrowSlot (r : Option (Record (Word w))) (h : ∀ t ∈ r, RecordFitsWord t) :
    Option (WordRecord w) :=
  match r with
  | none => none
  | some t => some (WordRecord.ofRecord t (h t rfl))

@[simp] theorem widen_narrowSlot (r : Option (Record (Word w))) (h) :
    (narrowSlot r h).map WordRecord.record = r := by cases r <;> rfl

private theorem widenSlot_injective :
    Function.Injective (Option.map (WordRecord.record (w := w))) := by
  intro x y h
  cases x <;> cases y <;> simp_all [WordRecord.record_injective.eq_iff]

/-- Decoding a block produces the same padded-record type that the network sorts. -/
def decodeBlock (H : ℕ) (hw : 2 ≤ w) (b : Fin (RAMLayout.blockBits H w) → Bool) :
    Option (Fin (4 * H) → Option (Record (Word w))) :=
  ((blockFormat H hw).decode b).map fun a i ↦ (a i).map WordRecord.record

/-- Every representable sorting block has just one accepted bit pattern. -/
theorem decodeBlock_iff (H : ℕ) (hw : 2 ≤ w) (r : Fin (4 * H) → Option (Record (Word w)))
    (hr : ∀ i t, t ∈ r i → RecordFitsWord t) (b : Fin (RAMLayout.blockBits H w) → Bool) :
    decodeBlock H hw b = some r ↔
      b = (blockFormat H hw).encode (fun i ↦ narrowSlot (r i) (hr i)) := by
  rw [decodeBlock, Option.map_eq_some_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    have he : a = fun i ↦ narrowSlot (r i) (hr i) := by
      funext i
      apply widenSlot_injective
      exact (congrFun h i).trans (widen_narrowSlot _ _).symm
    rw [← he]
    exact (block_decode_iff H hw _ _).mp ha
  · intro h
    exact ⟨_, (block_decode_iff H hw _ _).mpr h, funext fun i ↦ widen_narrowSlot _ _⟩

/-- In a capped run the representability condition follows from membership
in the padded input array. It therefore holds in every permuted intermediate
sorting array. -/
theorem permuted_block_encoding {S H : ℕ} (hw : 2 ≤ w) (header : ℕ → Word w)
    {rs : List (Report w)} {out : List (Option (Record (Word w)))}
    (hH : 0 < H) (hc : RAMBuckets.cost Report.probes rs ≤ S * H) (hword : S * H < 2 ^ w)
    (hp : (canonicalRecordBlocks header S H rs).flatten.Perm out)
    (r : Fin (4 * H) → Option (Record (Word w))) (hm : ∀ i, r i ∈ out) :
    ∃! b, decodeBlock H hw b = some r := by
  have hr (i : Fin (4 * H)) (t : Record (Word w)) (ht : t ∈ r i) : RecordFitsWord t :=
    perm_canonicalRecordBlocks_fitsWord header hH hc hword hp (ht ▸ hm i)
  exact ⟨_, (decodeBlock_iff H hw r hr _).2 rfl, fun _ h ↦ (decodeBlock_iff H hw r hr _).1 h⟩

/-- The paper sets `w = (r+10)^4`, where `r = B ⌈log₂ n⌉`. A polynomial
site/call budget gives `d+e = log₂ (SH) ≤ K(r+1)` for some fixed `K`.
Already at `r+1 ≥ K`, all four tags and the final cost `SH` fit. -/
theorem word_capacity (r d e K : ℕ) (hsize : d + e ≤ K * (r + 1)) (hr : K ≤ r + 1) :
    2 ≤ (r + 10) ^ 4 ∧ 2 ^ d * 2 ^ e < 2 ^ ((r + 10) ^ 4) := by
  have hpow : 2 ≤ (r + 10) ^ 4 := by
    calc
      2 ≤ 10 ^ 4 := by decide
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  refine ⟨hpow, ?_⟩
  rw [← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have hquad := hsize.trans (Nat.mul_le_mul_right (r + 1) hr)
  calc
    d + e ≤ (r + 1) ^ 2 := by simpa [pow_two] using hquad
    _ < (r + 10) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
    _ ≤ (r + 10) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)

/-- The status distinguishes a running state word from an accepted halt.
The actual cumulative cost may equal the global cap. -/
structure Successor (w cap : ℕ) where
  /-- Persistent word passed to a running successor, or the empty option for an accepted halt. -/
  state : Option (Word w)
  /-- Cumulative cost transmitted across the site boundary, bounded inclusively by the global
  cap. -/
  cost : Fin (cap + 1)
  /-- Last padded slot of the sender’s sorted block, transmitted for the predecessor check
  across the site boundary. -/
  lastRecord : Option (WordRecord w)

variable {cap : ℕ}

def controlWords (hw : 2 ≤ w) (hc : cap < 2 ^ w) (s : Successor w cap) : Fin 3 → Word w :=
  ![tagWord hw (if s.state.isSome then 1 else 2),
    ⟨s.cost.val, lt_of_le_of_lt (Nat.le_of_lt_succ s.cost.isLt) hc⟩, s.state.getD 0]

/-- `(status, cost, state)` followed by the last sorted record. Status 1 means
running and 2 means accepted. On a halt the state word is zero. The whole cost,
including a final cost exactly `SH`, fits when `SH < 2^w`. -/
def successorFormat (hw : 2 ≤ w) (hc : cap < 2 ^ w) : Format w 8 (Successor w cap) where
  words s := Fin.append (controlWords hw hc s) ((recordFormat hw).words s.lastRecord)
  parse a :=
    let status := a (Fin.castAdd 5 (0 : Fin 3))
    let cost := a (Fin.castAdd 5 (1 : Fin 3))
    let state := a (Fin.castAdd 5 (2 : Fin 3))
    ⟨if status.val = 1 then some state else none,
      if h : cost.val ≤ cap then ⟨cost.val, Nat.lt_succ_of_le h⟩ else 0,
      (recordFormat hw).parse (fun i ↦ a (Fin.natAdd 3 i))⟩
  parse_words := by
    rintro ⟨state, cost, last⟩
    have h := Nat.le_of_lt_succ cost.isLt
    simp only [Fin.append_left, Fin.append_right, Format.parse_words]
    cases state <;> simp [controlWords, tagWord, h]

theorem successor_decode_iff (hw : 2 ≤ w) (hc : cap < 2 ^ w) (b : Fin (8 * w) → Bool)
    (s : Successor w cap) :
    (successorFormat hw hc).decode b = some s ↔ b = (successorFormat hw hc).encode s :=
  Format.decode_iff ..

/-- The prescribed all-zero end field cannot be misread as a successor
message. A validator handles the boundary locally using its site identifier. -/
theorem clamped_successor (hw : 2 ≤ w) (hc : cap < 2 ^ w) :
    (successorFormat hw hc).decode (fun _ ↦ false) = none := by
  cases h : (successorFormat hw hc).decode (fun _ ↦ false) with
  | none => rfl
  | some s =>
    have he := (successor_decode_iff hw hc _ s).mp h
    have hz : arrayBits 8 w (fun _ ↦ 0) = fun _ ↦ false := by
      funext i
      obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective i
      exact (arrayBits_at _ j t).trans (wordBits_zero t)
    have heq := (arrayBits 8 w).injective (hz.trans he)
    have htag := congrArg (fun f : Fin 8 → Word w ↦ (f (Fin.castAdd 5 (0 : Fin 3))).val) heq
    change 0 = (tagWord hw (if s.state.isSome then 1 else 2)).val at htag
    cases hs : s.state <;> simp [hs, tagWord] at htag

end RAMSerialization

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortBlockSlices
section
/-!
# Consecutive record intervals in a sorting exchange

Each site sends a block of `4H` five-word records. A validator can parse and
check its incident sorting field one record at a time, by reading the bit
interval beginning at offset `i * 5 * w`. This gives the same records and
canonicality check as the serialized block format.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

/-- The physical interval occupied by the five words of the `i`th record. -/
def recordSlice (H w : ℕ) (bits : Fin (RAMLayout.blockBits H w) → Bool) (i : Fin (4 * H))
    (j : Fin (5 * w)) : Bool :=
  bits ⟨i.val * 5 * w + j.val, by
    calc
      i.val * 5 * w + j.val < (i.val + 1) * (5 * w) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        exact Nat.add_lt_add_left j.isLt _
      _ ≤ (4 * H) * (5 * w) := Nat.mul_le_mul_right _ i.isLt
      _ = RAMLayout.blockBits H w := (Nat.mul_assoc ..).symm⟩

theorem recordSlice_at (H w : ℕ) (bits : Fin (RAMLayout.blockBits H w) → Bool) (i : Fin (4 * H))
    (j : Fin 5) (t : Fin w) :
    recordSlice H w bits i (finProdFinEquiv (j, t)) =
      bits (finProdFinEquiv (finProdFinEquiv (i, j), t)) := by
  apply congrArg bits
  apply Fin.ext
  change i.val * 5 * w + (t.val + w * j.val) = t.val + w * (j.val + 5 * i.val)
  ring

/-- Parsing the physical slice reads the corresponding entry of the full
block parser on every input, including malformed encodings. -/
theorem blockParse_slice (H : ℕ) {w : ℕ} (hw : 2 ≤ w)
    (bits : Fin (RAMLayout.blockBits H w) → Bool) (i : Fin (4 * H)) :
    (recordFormat hw).parse ((arrayBits 5 w).symm (recordSlice H w bits i)) =
      (blockFormat H hw).parse ((arrayBits (4 * H * 5) w).symm bits) i := by
  unfold RAMLayout.blockBits at bits
  simp only [blockFormat, Format.replicate]
  apply congrArg (recordFormat hw).parse
  funext j
  apply (wordBits w).injective
  funext t
  rw [← arrayBits_at, Equiv.apply_symm_apply, recordSlice_at H w bits i j t, ← arrayBits_at,
    Equiv.apply_symm_apply]

/-- Slicing an encoded block gives the encoding of its corresponding slot. -/
theorem blockEncode_slice (H : ℕ) {w : ℕ} (hw : 2 ≤ w)
    (records : Fin (4 * H) → Option (WordRecord w)) (i : Fin (4 * H)) :
    recordSlice H w ((blockFormat H hw).encode records) i = (recordFormat hw).encode (records i) := by
  funext u
  obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective u
  refine (recordSlice_at H w ((blockFormat H hw).encode records) i j t).trans ?_
  simp only [Format.encode, arrayBits_at, blockFormat, Format.replicate, Equiv.symm_apply_apply]

/-- A block passes its re-encoding test precisely when every physical slice
is the canonical encoding of a record or an empty slot. -/
theorem blockCanonical_iff (H : ℕ) {w : ℕ} (hw : 2 ≤ w)
    (bits : Fin (RAMLayout.blockBits H w) → Bool) :
    bits = (blockFormat H hw).encode ((blockFormat H hw).parse ((arrayBits _ w).symm bits)) ↔
      ∀ i, ∃ r, recordSlice H w bits i = (recordFormat hw).encode r := by
  let records := (blockFormat H hw).parse ((arrayBits (4 * H * 5) w).symm bits)
  constructor
  · intro he i
    refine ⟨records i, ?_⟩
    exact (congrArg (fun b ↦ recordSlice H w b i) he).trans (blockEncode_slice H hw records i)
  · intro hs
    have sameSlice (i : Fin (4 * H)) :
        recordSlice H w bits i = recordSlice H w ((blockFormat H hw).encode records) i := by
      rw [blockEncode_slice, show records i = _ from (blockParse_slice H hw bits i).symm]
      obtain ⟨r, hr⟩ := hs i
      rw [hr]
      simp [Format.encode, Format.parse_words]
    funext u
    obtain ⟨⟨p, t⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
    exact (recordSlice_at H w bits i j t).symm.trans <|
      (congrFun (sameSlice i) (finProdFinEquiv (j, t))).trans (recordSlice_at H w _ i j t)

end RAMSerialization

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortDecodeCost
section
/-!
# Word work to decode a sorting record

The validator of Lemma 10.1 receives five little-endian words per record. The scan below
visits the most significant remaining bit, doubles the accumulator, and adds the bit.
The decoder retains the five results, parses their tag and checks the resulting canonical
words. Its bound applies to every bit field, including unknown tags and malformed padding.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

open BurstRAM RAMSerialization

variable {w : ℕ}

/-- The first component is the decoded value. The second counts word operations. At each
bit charge the loop test, decrement, offset arithmetic, bit load, doubling, addition and
loop branch. Offset arithmetic has two operations, giving eight in total. The final zero
counter test costs one. -/
def scanFrom (b : Fin w → Bool) : (k : ℕ) → k ≤ w → ℕ → ℕ × ℕ
  | 0, _, acc => (acc, 1)
  | k + 1, hk, acc =>
    let bit := b ⟨k, hk⟩
    let r := scanFrom b k (by omega) (acc + acc + bit.toNat)
    (r.1, 8 + r.2)

private theorem scanFrom_steps (b : Fin w → Bool) (k : ℕ) (hk : k ≤ w) (acc : ℕ) :
    (scanFrom b k hk acc).2 = 8 * k + 1 := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih => simp only [scanFrom, ih]; omega

/-- After `w-k-1` bits, doubling the accumulator and adding a bit fits in `w-k` bits.
Thus all intermediate results of the scan from zero fit in a single `w`-bit word. -/
theorem scan_digit_fits {k acc : ℕ} (hk : k + 1 ≤ w) (ha : acc < 2 ^ (w - (k + 1))) (bit : Bool) :
    acc + acc + bit.toNat < 2 ^ (w - k) := by
  rw [show w - k = (w - (k + 1)) + 1 by omega, Nat.pow_succ]
  cases bit <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem scanFrom_value (b : Fin w → Bool) (k : ℕ) (hk : k ≤ w) (acc : ℕ) :
    (scanFrom b k hk acc).1 = acc * 2 ^ k + ∑ i : Fin k, (b ⟨i, i.isLt.trans_le hk⟩).toNat * 2 ^ (i : ℕ) := by
  induction k generalizing acc with
  | zero => simp [scanFrom]
  | succ k ih =>
    rw [scanFrom, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.pow_succ, Nat.add_mul, ← Nat.mul_assoc]
    omega

theorem inverse_word_value (b : Fin w → Bool) :
    ((wordBits w).symm b).val = ∑ i, (b i).toNat * 2 ^ (i : ℕ) := by
  change (finFunctionFinEquiv (fun i ↦ finTwoEquiv.symm (b i)) : ℕ) = _
  rw [finFunctionFinEquiv_apply]
  apply Finset.sum_congr rfl
  intro i _
  cases h : b i <;> rfl

/-- Decode a word once. Charge the initialization of the cursor and accumulator. -/
def scanWord (b : Fin w → Bool) : Word w × ℕ :=
  let result := scanFrom b w le_rfl 0
  (⟨result.1, by
      rw [scanFrom_value, Nat.zero_mul, Nat.zero_add, ← inverse_word_value b]
      exact ((wordBits w).symm b).isLt⟩, result.2 + 2)

theorem scanWord_eq (b : Fin w → Bool) : (scanWord b).1 = (wordBits w).symm b := by
  apply Fin.ext
  simp [scanWord, scanFrom_value, inverse_word_value]

@[simp] theorem scanWord_steps (b : Fin w → Bool) : (scanWord b).2 = 8 * w + 3 := by
  simp [scanWord, scanFrom_steps, Nat.add_assoc]

/-- Read the tag register, compare against up to three known tags, and copy four
payload registers into the parsed record. Each failed comparison costs a compare and a
branch. Unknown tags reach the empty-record candidate and are checked below. -/
def parseSaved (a : Fin 5 → Word w) : Option (WordRecord w) × ℕ :=
  let tag := (a 0).val
  let mk := fun k ↦ some (WordRecord.mk k (a 1) (a 2) (a 3) (a 4))
  if tag = 1 then (mk .init, 8)
  else if tag = 2 then (mk .read, 10)
  else if tag = 3 then (mk .write, 12)
  else (none, 8)

private theorem parseSaved_eq (hw : 2 ≤ w) (a : Fin 5 → Word w) :
    (parseSaved a).1 = (recordFormat hw).parse a := by
  simp only [parseSaved, recordFormat]
  generalize (a 0).val = tag
  match tag with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

private theorem parseSaved_steps (a : Fin 5 → Word w) : (parseSaved a).2 ≤ 12 := by
  dsimp only [parseSaved]
  split_ifs <;> dsimp <;> decide

/-- Check canonical fields from the highest remaining register downwards. A failed word
comparison exits immediately. Charge the loop test, decrement, two loads, equality and
branch on each iteration, and one test for an empty prefix. -/
def checkPrefix (a b : Fin 5 → Word w) : (k : ℕ) → k ≤ 5 → Bool × ℕ
  | 0, _ => (true, 1)
  | k + 1, hk =>
    if a ⟨k, hk⟩ = b ⟨k, hk⟩ then
      let r := checkPrefix a b k (by omega)
      (r.1, 6 + r.2)
    else (false, 6)

private theorem checkPrefix_spec (a b : Fin 5 → Word w) (k : ℕ) (hk : k ≤ 5) :
    (checkPrefix a b k hk).1 = true ↔ ∀ i : Fin 5, i.val < k → a i = b i := by
  induction k with
  | zero => simp [checkPrefix]
  | succ k ih =>
    rw [checkPrefix]
    split
    · rename_i he
      rw [ih]
      constructor
      · intro hall i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
        · exact hall i h
        · exact (Fin.ext h : i = ⟨k, hk⟩) ▸ he
      · exact fun hall i hi ↦ hall i (Nat.lt_succ_of_lt hi)
    · rename_i hne
      simp only [Bool.false_eq_true, false_iff]
      exact fun hall ↦ hne (hall ⟨k, hk⟩ (Nat.lt_succ_self k))

private theorem checkPrefix_steps (a b : Fin 5 → Word w) (k : ℕ) (hk : k ≤ 5) :
    (checkPrefix a b k hk).2 ≤ 6 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [checkPrefix]
    split <;> dsimp
    · have := ih (by omega)
      omega
    · omega

/-- The `5*w` physical bits split into five successive word streams. -/
def readField (b : Fin (5 * w) → Bool) (i : Fin 5) : Word w × ℕ :=
  scanWord (fun j ↦ b (finProdFinEquiv (i, j)))

private theorem readField_eq (b : Fin (5 * w) → Bool) (i : Fin 5) :
    (readField b i).1 = (arrayBits 5 w).symm b i := by
  rw [readField, scanWord_eq]
  apply (wordBits w).injective
  funext j
  rw [Equiv.apply_symm_apply]
  rw [← arrayBits_at, Equiv.apply_symm_apply]

/-- Scan the five words into registers and run the tag and canonical-field checks.
In addition to their measured costs, charge five register writes, ten operations for
dispatch and writing the five canonical words, and two for the final branch and return.
`some none` is the canonical empty record, and `none` rejects. -/
def decodeSlot (hw : 2 ≤ w) (b : Fin (5 * w) → Bool) : Option (Option (WordRecord w)) × ℕ :=
  let f₀ := readField b 0
  let f₁ := readField b 1
  let f₂ := readField b 2
  let f₃ := readField b 3
  let f₄ := readField b 4
  let a := ![f₀.1, f₁.1, f₂.1, f₃.1, f₄.1]
  let parsed := parseSaved a
  let check := checkPrefix ((recordFormat hw).words parsed.1) a 5 le_rfl
  (if check.1 then some parsed.1 else none,
    f₀.2 + f₁.2 + f₂.2 + f₃.2 + f₄.2 + 5 + parsed.2 + 10 + check.2 + 2)

/-- The bounded decoder and the message format agree for every input bit string. -/
theorem decodeSlot_eq (hw : 2 ≤ w) (b : Fin (5 * w) → Bool) :
    (decodeSlot hw b).1 = (recordFormat hw).decode b := by
  let a := (arrayBits 5 w).symm b
  have hv : ![(readField b 0).1, (readField b 1).1, (readField b 2).1, (readField b 3).1,
      (readField b 4).1] = a := by
    funext i
    fin_cases i <;> apply readField_eq
  have hcheck (u v : Fin 5 → Word w) : (checkPrefix u v 5 le_rfl).1 = true ↔ u = v := by
    rw [checkPrefix_spec]
    exact ⟨fun h ↦ funext (fun i ↦ h i i.isLt), fun h _ _ ↦ congrFun h _⟩
  simp only [decodeSlot, hv, Format.decode, hcheck, parseSaved_eq hw, Format.encode]
  have hc (x : Fin 5 → Word w) : arrayBits 5 w x = b ↔ x = a :=
    (arrayBits 5 w).eq_symm_apply.symm
  simp only [hc]
  rfl

theorem decodeSlot_cost (hw : 2 ≤ w) (b : Fin (5 * w) → Bool) :
    (decodeSlot hw b).2 ≤ 64 * (w + 1) := by
  simp only [decodeSlot, readField, scanWord_steps]
  have hp := parseSaved_steps (w := w)
  have hc (a b : Fin 5 → Word w) := checkPrefix_steps a b 5 le_rfl
  grw [hp, hc]
  omega

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortCompareCost
section
/-!
# Word program for one sorting comparison

The fixed five-word format is ordered first by address, then by the
initialization flag, start cost and probe ordinal. Ties are broken by kind
and value. Empty records follow every occupied record. The comparator below
uses only fixed-offset reads, word constants, comparisons and conditional
selection. Each expression node costs one elementary operation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

open BurstRAM RAMMemory RAMSerialization

namespace WordCompare

/-- Word expressions. A conditional selection is evaluated after its three
operands, so the operation count is independent of the input. -/
inductive Expr where
  | field (right : Bool) (index : Fin 5)
  | const (n : Fin 4)
  | eq (a b : Expr)
  | lt (a b : Expr)
  | le (a b : Expr)
  | select (test yes no : Expr)

/-- Two five-word comparison operands indexed by side and by field within each record. -/
abbrev Input := Bool → Fin 5 → ℕ

/-- Evaluate a comparison expression on the two input records, encoding truth by one and
selecting the false arm on a zero test. -/
def Expr.eval (x : Input) : Expr → ℕ
  | .field right index => x right index
  | .const n => n.val
  | .eq a b => if a.eval x = b.eval x then 1 else 0
  | .lt a b => if a.eval x < b.eval x then 1 else 0
  | .le a b => if a.eval x ≤ b.eval x then 1 else 0
  | .select test yes no => if test.eval x = 0 then no.eval x else yes.eval x

/-- Word-operation count for a comparison expression, charging field accesses, constants,
comparisons, and both arms of a select. -/
def Expr.steps : Expr → ℕ
  | .field .. | .const _ => 1
  | .eq a b | .lt a b | .le a b => a.steps + b.steps + 1
  | .select test yes no => test.steps + yes.steps + no.steps + 1

/-- Each intermediate result fits one word when both operands fit.
The immediate constants use at most two bits. -/
theorem Expr.eval_lt {w : ℕ} (hw : 2 ≤ w) {x : Input} (hx : ∀ b i, x b i < 2 ^ w) (e : Expr) :
    e.eval x < 2 ^ w := by
  have hsize : 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  induction e with
  | field b i => exact hx b i
  | const n => exact n.isLt.trans_le hsize
  | eq | lt | le => simp only [Expr.eval]; split <;> omega
  | select => simp only [Expr.eval]; split <;> assumption

def occupied (right : Bool) : Expr :=
  .select (.lt (.const 3) (.field right 0)) (.const 0) (.lt (.const 0) (.field right 0))

def lexStep (a b tail : Expr) : Expr := .select (.eq a b) tail (.lt a b)

def compareField (i : Fin 5) (tail : Expr) : Expr :=
  lexStep (.field false i) (.field true i) tail

def probeFlag (right : Bool) : Expr := .lt (.const 1) (.field right 0)

/-- The straight-line word comparison for two encoded slots. Tags outside
the occupied range 1--3 compare as empty, as in the parser. -/
def program : Expr :=
  .select (occupied true)
    (.select (occupied false)
      (compareField 1 (lexStep (probeFlag false) (probeFlag true)
        (compareField 3 (compareField 4 (compareField 0 (.le (.field false 2) (.field true 2)))))))
      (.const 0))
    (.const 1)

def tag : Kind → ℕ
  | .init => 1
  | .read => 2
  | .write => 3

/-- Word values of the paper's physical record, viewed as naturals. -/
def slotWords {w : ℕ} (s : OrderedSlot (Word w)) : Fin 5 → ℕ :=
  match s.record with
  | none => fun _ ↦ 0
  | some r => ![tag r.kind, r.address, r.value.val, r.startCost, r.ordinal]

/-- Assemble the comparator input from two five-word arrays, choosing the right array on true
and the left array on false. -/
def inputs (l r : Fin 5 → ℕ) : Input := fun side ↦ if side then r else l

private def kindIndex : Kind → ℕ
  | .init => 0
  | .read => 1
  | .write => 2

private abbrev Code (V : Type*) :=
  WithTop (Lex (Lex (ℕ × Lex (ℕ × Lex (ℕ × ℕ))) × Lex (ℕ × V)))

private def key {V : Type*} (s : OrderedSlot V) : Code V :=
  match s.record with
  | none => ⊤
  | some r => ↑(toLex (toLex (r.address, r.timestamp), toLex (kindIndex r.kind, r.value)))

private theorem le_iff_key {V : Type*} [LinearOrder V] (s t : OrderedSlot V) :
    s ≤ t ↔ key s ≤ key t := Iff.rfl

private theorem program_slots {w : ℕ} (s t : OrderedSlot (Word w)) :
    program.eval (inputs (slotWords s) (slotWords t)) ≠ 0 ↔ s ≤ t := by
  rcases s with ⟨_ | ⟨k, a, v, c, j⟩⟩ <;> rcases t with ⟨_ | ⟨k', a', v', c', j'⟩⟩
  all_goals rw [le_iff_key]
  all_goals try cases k
  all_goals try cases k'
  all_goals simp [program, occupied, compareField, lexStep, probeFlag, Expr.eval, inputs,
    slotWords, tag, key, kindIndex, Record.timestamp, Prod.Lex.toLex_le_toLex,
    Prod.Lex.toLex_lt_toLex]
  all_goals try split_ifs
  all_goals try simp_all
  all_goals omega

end WordCompare

/-- Result and elementary word count of the fixed comparator. Natural field
values represent one word for every slot supplied by the word-format parser. -/
def compareSlots {w : ℕ} (s t : OrderedSlot (Word w)) : Bool × ℕ :=
  (decide (WordCompare.program.eval (WordCompare.inputs (WordCompare.slotWords s)
    (WordCompare.slotWords t)) ≠ 0), WordCompare.program.steps)

theorem compareSlots_result {w : ℕ} (s t : OrderedSlot (Word w)) :
    (compareSlots s t).1 = decide (s ≤ t) :=
  decide_eq_decide.mpr (WordCompare.program_slots s t)

@[simp] theorem compareSlots_steps {w : ℕ} (s t : OrderedSlot (Word w)) :
    (compareSlots s t).2 = 66 := rfl

/-- The word-level representation supplied by the five-word parser, including
its convention for unknown tags and noncanonical padding. Canonicality is
checked separately by `Format.decode`. -/
def parsedSlot {w : ℕ} (hw : 2 ≤ w) (x : Fin 5 → Word w) : OrderedSlot (Word w) :=
  ⟨((recordFormat hw).parse x).map WordRecord.record⟩

namespace WordCompare

private def Occupied (x : Fin 5 → ℕ) : Prop := 0 < x 0 ∧ x 0 ≤ 3

private instance (x : Fin 5 → ℕ) : Decidable (Occupied x) :=
  inferInstanceAs (Decidable (0 < x 0 ∧ x 0 ≤ 3))

private def normalize (x : Fin 5 → ℕ) : Fin 5 → ℕ := if Occupied x then x else fun _ ↦ 0

private theorem occupied_eval (x : Input) (side : Bool) :
    (occupied side).eval x = if Occupied (x side) then 1 else 0 := by
  by_cases hi : 3 < x side 0
  · simp [occupied, Expr.eval, Occupied, hi, Nat.not_le_of_lt hi]
  · have hle := Nat.le_of_not_gt hi
    by_cases hpos : 0 < x side 0 <;> simp [occupied, Expr.eval, Occupied, hi, hle, hpos]

private theorem program_normalize (x y : Fin 5 → ℕ) :
    program.eval (inputs x y) = program.eval (inputs (normalize x) (normalize y)) := by
  by_cases hy : Occupied y
  · by_cases hx : Occupied x
    · simp [normalize, hx, hy]
    · have hz : ¬Occupied (fun _ ↦ 0) := by simp [Occupied]
      simp [program, Expr.eval, occupied_eval, inputs, normalize, hx, hy, hz]
  · have hz : ¬Occupied (fun _ ↦ 0) := by simp [Occupied]
    simp [program, Expr.eval, occupied_eval, inputs, normalize, hy, hz]

private theorem slotWords_parse {w : ℕ} (hw : 2 ≤ w) (a : Fin 5 → Word w) :
    slotWords (parsedSlot hw a) = normalize (fun i ↦ (a i).val) := by
  by_cases hv : Occupied (fun i ↦ (a i).val)
  · rw [normalize, ite_eq_left hv]
    change 0 < (a 0).val ∧ (a 0).val ≤ 3 at hv
    have ht : (a 0).val = 1 ∨ (a 0).val = 2 ∨ (a 0).val = 3 := by omega
    rcases ht with h | h | h <;> funext i <;> fin_cases i <;>
      simp [slotWords, parsedSlot, recordFormat, WordRecord.record, tag, h]
  · rw [normalize, ite_eq_right hv]
    change ¬(0 < (a 0).val ∧ (a 0).val ≤ 3) at hv
    have h₁ : (a 0).val ≠ 1 := by omega
    have h₂ : (a 0).val ≠ 2 := by omega
    have h₃ : (a 0).val ≠ 3 := by omega
    simp [slotWords, parsedSlot, recordFormat]

end WordCompare

namespace WordCompare

def flag {w : ℕ} (hw : 2 ≤ w) (p : Prop) [Decidable p] : Word w :=
  if p then ⟨1, by have := Nat.pow_le_pow_right (by decide : 0 < 2) hw; omega⟩ else 0

private theorem flag_val {w : ℕ} (hw : 2 ≤ w) (p : Prop) [Decidable p] :
    (flag hw p).val = if p then 1 else 0 := by
  by_cases h : p <;> simp [flag, h]

/-- Execute the syntax using genuine `w`-bit words. Each operand is evaluated
before its instruction, including all three inputs of conditional selection. -/
def Expr.runWord {w : ℕ} (hw : 2 ≤ w) (x : Bool → Fin 5 → Word w) : Expr → Word w × ℕ
  | .field b i => (x b i, 1)
  | .const n => (⟨n.val, n.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hw)⟩, 1)
  | .eq a b =>
    let l := a.runWord hw x
    let r := b.runWord hw x
    (flag hw (l.1 = r.1), l.2 + r.2 + 1)
  | .lt a b =>
    let l := a.runWord hw x
    let r := b.runWord hw x
    (flag hw (l.1 < r.1), l.2 + r.2 + 1)
  | .le a b =>
    let l := a.runWord hw x
    let r := b.runWord hw x
    (flag hw (l.1 ≤ r.1), l.2 + r.2 + 1)
  | .select t a b =>
    let test := t.runWord hw x
    let l := a.runWord hw x
    let r := b.runWord hw x
    (if test.1.val = 0 then r.1 else l.1, test.2 + l.2 + r.2 + 1)

theorem Expr.runWord_spec {w : ℕ} (hw : 2 ≤ w) (x : Bool → Fin 5 → Word w) (e : Expr) :
    (e.runWord hw x).1.val = e.eval (fun b i ↦ (x b i).val) ∧ (e.runWord hw x).2 = e.steps := by
  induction e with
  | field | const => exact ⟨rfl, rfl⟩
  | eq a b ha hb =>
    simp only [runWord, eval, steps, flag_val, Fin.ext_iff, ha.1, hb.1, ha.2, hb.2, and_self]
  | lt a b ha hb =>
    simp only [runWord, eval, steps, flag_val, Fin.lt_def, ha.1, hb.1, ha.2, hb.2, and_self]
  | le a b ha hb =>
    simp only [runWord, eval, steps, flag_val, Fin.le_def, ha.1, hb.1, ha.2, hb.2, and_self]
  | select t a b ht ha hb =>
    simp only [runWord, eval, steps, ht.1, ht.2, ha.2, hb.2, and_true]
    split
    · exact hb.1
    · exact ha.1

end WordCompare

/-- Evaluation directly on the two received five-word tuples. -/
def compareWords {w : ℕ} (hw : 2 ≤ w) (l r : Fin 5 → Word w) : Bool × ℕ :=
  let output := WordCompare.program.runWord hw (fun side ↦ if side then r else l)
  (decide (output.1.val ≠ 0), output.2)

/-- The direct word computation gives exactly the abstract slot order and
cost, even on arbitrary tag values that the raw parser interprets as empty. -/
theorem compareWords_eq {w : ℕ} (hw : 2 ≤ w) (l r : Fin 5 → Word w) :
    compareWords hw l r = compareSlots (parsedSlot hw l) (parsedSlot hw r) := by
  have spec := WordCompare.program.runWord_spec hw (fun side ↦ if side then r else l)
  simp only [compareWords, spec.1, spec.2, compareSlots, WordCompare.slotWords_parse]
  change (decide (WordCompare.program.eval (WordCompare.inputs (fun i ↦ (l i).val)
    (fun i ↦ (r i).val)) ≠ 0), _) = _
  rw [WordCompare.program_normalize]

/-- Every valid record, including an initialization or empty record, can be
compared in the physical representation with the same result and step count. -/
theorem compareWords_encoded {w : ℕ} (hw : 2 ≤ w) (l r : Option (WordRecord w)) :
    compareWords hw ((recordFormat hw).words l) ((recordFormat hw).words r) =
      compareSlots ⟨l.map WordRecord.record⟩ ⟨r.map WordRecord.record⟩ := by
  simp [compareWords_eq, parsedSlot, Format.parse_words]

namespace WordCompare

/-- Lexicographic step on ordinary unsigned word values. -/
def lexBit (a b : ℕ) (tail : Bool) : Bool := if a = b then tail else decide (a < b)

private theorem lex_eval (x : Input) (a b tail : Expr) :
    decide ((lexStep a b tail).eval x ≠ 0) =
      lexBit (a.eval x) (b.eval x) (decide (tail.eval x ≠ 0)) := by
  by_cases he : a.eval x = b.eval x <;> by_cases hl : a.eval x < b.eval x <;>
    simp [lexStep, lexBit, Expr.eval, he, hl]

/-- The bit-level sorting comparator can compute each lexicographic step
as soon as it has classified the two unsigned word values. -/
theorem compareWords_lex {w : ℕ} (hw : 2 ≤ w) (a b : Fin 5 → Word w) :
    (compareWords hw a b).1 =
      if 0 < (b 0).val ∧ (b 0).val ≤ 3 then
        if 0 < (a 0).val ∧ (a 0).val ≤ 3 then
          lexBit (a 1).val (b 1).val (lexBit (if 1 < (a 0).val then 1 else 0)
            (if 1 < (b 0).val then 1 else 0) (lexBit (a 3).val (b 3).val
            (lexBit (a 4).val (b 4).val (lexBit (a 0).val (b 0).val (decide (a 2 ≤ b 2)))))) else false
      else true := by
  have spec := program.runWord_spec hw (fun side ↦ if side then b else a)
  simp only [compareWords, spec.1]
  let x : Input := inputs (fun i ↦ (a i).val) (fun i ↦ (b i).val)
  change decide (program.eval x ≠ 0) = _
  have ha : (occupied false).eval x = if 0 < (a 0).val ∧ (a 0).val ≤ 3 then 1 else 0 :=
    occupied_eval x false
  have hb : (occupied true).eval x = if 0 < (b 0).val ∧ (b 0).val ≤ 3 then 1 else 0 :=
    occupied_eval x true
  let body := compareField 1 (lexStep (probeFlag false) (probeFlag true)
    (compareField 3 (compareField 4 (compareField 0 (.le (.field false 2) (.field true 2))))))
  change decide ((if (occupied true).eval x = 0 then 1 else if (occupied false).eval x = 0 then 0
    else body.eval x) ≠ 0) = _
  rw [ha,hb]
  by_cases vb : 0 < (b 0).val ∧ (b 0).val ≤ 3
  · rw [ite_eq_left vb, ite_eq_right (by decide : (1:ℕ) ≠ 0), ite_eq_left vb]
    by_cases va : 0 < (a 0).val ∧ (a 0).val ≤ 3
    · rw [ite_eq_left va, ite_eq_right (by decide : (1:ℕ) ≠ 0), ite_eq_left va]
      dsimp only [body, compareField]
      erw [lex_eval, lex_eval, lex_eval, lex_eval, lex_eval]
      apply congrArg (fun bit ↦ lexBit (a 1).val (b 1).val (lexBit (if 1 < (a 0).val then 1 else 0)
        (if 1 < (b 0).val then 1 else 0) (lexBit (a 3).val (b 3).val (lexBit (a 4).val (b 4).val
        (lexBit (a 0).val (b 0).val bit)))))
      apply decide_eq_decide.mpr
      change (if (a 2).val ≤ (b 2).val then 1 else 0) ≠ 0 ↔ _
      by_cases hv : (a 2).val ≤ (b 2).val <;> simp [hv, show (a 2 ≤ b 2) ↔ _ from Fin.le_def]
    · rw [ite_eq_right va, ite_eq_left rfl, ite_eq_right va]
      rfl
  · rw [ite_eq_right vb, ite_eq_left rfl, ite_eq_right vb]
    rfl

end WordCompare
end RAMSort

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0074x0
section


-- SOURCE OAI.Computability.VPVNP.StructuredStacks
section
/-!
# Structured finite-control programs for bit stacks

The local validator in §10 performs nested scans, branches and calls. Each routine
has one normal return and may also halt with acceptance or rejection. Linking a
return to the next instruction introduces no extra machine step. All constructions
on finite controls use only finite sums and individual new labels.

The continuation semantics counts accepting paths with a fixed remaining step budget.
It permits exact accounting through a call even when the callee makes binary choices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- A control label is local to this routine. `none` in an instruction's continuation
returns to the caller, while a halt ends the entire execution. -/
structure Routine (K Q : Type*) where
  /-- The local control label at which an invocation of the routine begins. -/
  entry : Q
  /-- The stack instruction at each local control label, using an absent successor to return to
  the caller. -/
  code : Q → StackOp K (Option Q)

namespace Routine

variable {K Q R M : Type*}

/-- Closed executable with an arbitrary halt outcome at the normal-return boundary. -/
def close (r : Routine K Q) (outcome : Bool) : StackCode K (Option Q)
  | none => .halt outcome
  | some q => r.code q

/-- Closes a routine as a stack program by installing a rejecting halt at its normal-return
boundary. -/
abbrev standalone (r : Routine K Q) := r.close false

/-- A deterministic execution from the routine entry to normal return in exactly the indicated
number of instructions, with the specified initial and final stack banks. -/
abbrev Runs [DecidableEq K] (r : Routine K Q) (t : ℕ) (s out : Stacks K) :=
  StackRuns r.standalone t (some r.entry) s none out

/-- Install a routine's control into its caller, redirecting normal returns. -/
def install (r : Routine K Q) (label : Q → R) (resume : Option R) (q : Q) :
    StackOp K (Option R) :=
  (r.code q).rename id (Option.elim · resume (some ∘ label))

/-- Returns normally in one instruction, preserving the stack bank. -/
def ret : Routine K Unit := ⟨(), fun _ => .goto none⟩

/-- Pushes one bit onto the specified stack and returns normally. -/
def push (k : K) (b : Bool) : Routine K Unit := ⟨(), fun _ => .push k b none⟩

/-- Halts the whole execution with the specified acceptance bit. -/
def halt (accept : Bool) : Routine K Unit := ⟨(), fun _ => .halt accept⟩

/-- Run both routines, returning normally only when the second does. -/
def followedBy (a : Routine K Q) (b : Routine K R) : Routine K (Q ⊕ R) :=
  ⟨.inl a.entry, Sum.elim (a.install Sum.inl (some (.inr b.entry))) (b.install Sum.inr none)⟩

/-- Two branch slots count separately, even for routines with identical effects. -/
def choose (a : Routine K Q) (b : Routine K R) : Routine K (Unit ⊕ (Q ⊕ R)) where
  entry := .inl ()
  code
    | .inl _ => .choose (some (.inr (.inl a.entry))) (some (.inr (.inr b.entry)))
    | .inr (.inl q) => a.install (Sum.inr ∘ Sum.inl) none q
    | .inr (.inr q) => b.install (Sum.inr ∘ Sum.inr) none q

/-- Pop one bit, dispatching separately on an empty stack, zero, and one. -/
def popCase (k : K) (missing : Routine K M) (low : Routine K Q) (high : Routine K R) :
    Routine K (Unit ⊕ (M ⊕ (Q ⊕ R))) where
  entry := .inl ()
  code
    | .inl _ => .pop k fun
        | none => some (.inr (.inl missing.entry))
        | some false => some (.inr (.inr (.inl low.entry)))
        | some true => some (.inr (.inr (.inr high.entry)))
    | .inr (.inl q) => missing.install (Sum.inr ∘ Sum.inl) none q
    | .inr (.inr (.inl q)) => low.install (Sum.inr ∘ Sum.inr ∘ Sum.inl) none q
    | .inr (.inr (.inr q)) => high.install (Sum.inr ∘ Sum.inr ∘ Sum.inr) none q

/-- An empty stack ends the loop. On a present bit, first run the selected body.
When it returns, `repeatOn` decides whether to continue or to finish the scan. -/
def popLoop (k : K) (repeatOn : Bool → Bool) (low : Routine K Q) (high : Routine K R) :
    Routine K (Unit ⊕ (Q ⊕ R)) where
  entry := .inl ()
  code
    | .inl _ => .pop k fun
        | none => none
        | some false => some (.inr (.inl low.entry))
        | some true => some (.inr (.inr high.entry))
    | .inr (.inl q) => low.install (Sum.inr ∘ Sum.inl) (if repeatOn false then some (.inl ()) else none) q
    | .inr (.inr q) => high.install (Sum.inr ∘ Sum.inr) (if repeatOn true then some (.inl ()) else none) q

variable [DecidableEq K]

/-- At a normal return the continuation receives the exact remaining fuel and stacks. -/
def countFrom (r : Routine K Q) (continuation : ℕ → Stacks K → ℕ) :
    ℕ → Option Q → Stacks K → ℕ
  | t, none, s => continuation t s
  | 0, some _, _ => 0
  | t + 1, some q, s =>
    match r.code q with
    | .push k b next => r.countFrom continuation t next (Function.update s k (b :: s k))
    | .pop k next => r.countFrom continuation t (next (s k).head?) (Function.update s k (s k).tail)
    | .goto next => r.countFrom continuation t next s
    | .choose a b => r.countFrom continuation t a s + r.countFrom continuation t b s
    | .halt accept => accept.toNat

/-- Counts accepting branches from the routine entry within the fuel budget, using the
continuation’s count at each normal return. -/
abbrev count (r : Routine K Q) (continuation : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :=
  r.countFrom continuation t (some r.entry) s

/-- A fixed closed machine realizes the continuation semantics for either return outcome. -/
theorem stackPaths_close (r : Routine K Q) (b : Bool) (t : ℕ) (q : Option Q) (s : Stacks K) :
    stackPaths (r.close b) t q s = r.countFrom (fun n _ => if n = 0 then 0 else b.toNat) t q s := by
  induction t generalizing q s with
  | zero => cases q <;> rfl
  | succ t ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [stackPaths, close, countFrom]
      cases r.code q <;> simp only [ih]

/-- An installed control counts precisely the same paths as its original routine,
then resumes with the residual budget. -/
theorem countFrom_install (outer : Routine K R) (inner : Routine K Q)
    (label : Q → R) (resume : Option R)
    (h : ∀ q, outer.code (label q) = inner.install label resume q)
    (continuation : ℕ → Stacks K → ℕ) (t : ℕ) (q : Option Q) (s : Stacks K) :
    outer.countFrom continuation t (q.elim resume (some ∘ label)) s =
      inner.countFrom (fun n st => outer.countFrom continuation n resume st) t q s := by
  induction t generalizing q s with
  | zero => cases q <;> rfl
  | succ t ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [Option.elim_some, Function.comp_apply, countFrom, h, install]
      cases inner.code q <;> simp only [StackOp.rename, Function.comp_apply, id_eq, ih]

@[simp] theorem countFrom_none (r : Routine K Q) (c : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :
    r.countFrom c t none s = c t s := by cases t <;> rfl

/-- Sequencing spends no instruction on transferring control from one routine to the next. -/
theorem count_followedBy (a : Routine K Q) (b : Routine K R)
    (c : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :
    (a.followedBy b).count c t s = a.count (b.count c) t s := by
  have second (n : ℕ) (st : Stacks K) :
      (a.followedBy b).countFrom c n (some (.inr b.entry)) st = b.count c n st := by
    simpa only [Option.elim_some, Function.comp_apply, countFrom_none] using
      countFrom_install (a.followedBy b) b Sum.inr none (fun _ => rfl) c n (some b.entry) st
  change (a.followedBy b).countFrom c t (some (.inl a.entry)) s =
    a.countFrom (fun n st => b.count c n st) t (some a.entry) s
  simpa only [Option.elim_some, Function.comp_apply, second] using
    countFrom_install (a.followedBy b) a Sum.inl (some (.inr b.entry)) (fun _ => rfl)
      c t (some a.entry) s

private theorem installed_normal (outer : Routine K R) (inner : Routine K Q)
    (label : Q → R) (h : ∀ q, outer.code (label q) = inner.install label none q)
    (c : ℕ → Stacks K → ℕ) (n : ℕ) (s : Stacks K) :
    outer.countFrom c n (some (label inner.entry)) s = inner.count c n s := by
  simpa only [Option.elim_some, Function.comp_apply, countFrom_none] using
    countFrom_install outer inner label none h c n (some inner.entry) s

/-- A binary nondeterministic instruction contributes both of its branch counts. -/
theorem count_choose (a : Routine K Q) (b : Routine K R)
    (c : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :
    (choose a b).count c (t + 1) s = a.count c t s + b.count c t s := by
  change (choose a b).countFrom c t (some (.inr (.inl a.entry))) s +
    (choose a b).countFrom c t (some (.inr (.inr b.entry))) s = _
  exact congrArg₂ (· + ·)
    (installed_normal (choose a b) a (Sum.inr ∘ Sum.inl) (fun _ => rfl) c t s)
    (installed_normal (choose a b) b (Sum.inr ∘ Sum.inr) (fun _ => rfl) c t s)

/-- A case instruction consumes exactly one machine step and removes the head when present. -/
theorem count_popCase (k : K) (missing : Routine K M) (low : Routine K Q) (high : Routine K R)
    (c : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :
    (popCase k missing low high).count c (t + 1) s =
      let st := Function.update s k (s k).tail
      match (s k).head? with
      | none => missing.count c t st
      | some false => low.count c t st
      | some true => high.count c t st := by
  let outer := popCase k missing low high
  unfold count
  rw [countFrom]
  cases hb : (s k).head? with
  | none =>
    simpa only [outer, popCase, hb, Function.comp_apply, count] using installed_normal outer missing (Sum.inr ∘ Sum.inl)
      (fun _ => rfl) c t (Function.update s k (s k).tail)
  | some b =>
    cases b
    · simpa only [outer, popCase, hb, Function.comp_apply, count] using installed_normal outer low (Sum.inr ∘ Sum.inr ∘ Sum.inl)
        (fun _ => rfl) c t (Function.update s k (s k).tail)
    · simpa only [outer, popCase, hb, Function.comp_apply, count] using installed_normal outer high (Sum.inr ∘ Sum.inr ∘ Sum.inr)
        (fun _ => rfl) c t (Function.update s k (s k).tail)

/-- One test of the loop selects the body and links its normal return either to the next test
or to the caller. The body may make any number of binary choices before returning. -/
theorem count_popLoop (k : K) (repeatOn : Bool → Bool) (low : Routine K Q) (high : Routine K R)
    (c : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :
    (popLoop k repeatOn low high).count c (t + 1) s =
      let st := Function.update s k (s k).tail
      let resume (b : Bool) := if repeatOn b then (popLoop k repeatOn low high).count c else c
      match (s k).head? with
      | none => c t st
      | some false => low.count (resume false) t st
      | some true => high.count (resume true) t st := by
  let outer := popLoop k repeatOn low high
  have branch (b : Bool) :
      (fun n st => outer.countFrom c n (if repeatOn b then some (.inl ()) else none) st) =
        (if repeatOn b then outer.count c else c) := by
    cases repeatOn b <;> simp only [Bool.false_eq_true, ite_false, ite_true, countFrom_none]
    rfl
  unfold count
  rw [countFrom]
  cases hb : (s k).head? with
  | none => simp only [popLoop, hb, countFrom_none]
  | some b =>
    cases b
    · have h := countFrom_install outer low (Sum.inr ∘ Sum.inl)
        (if repeatOn false then some (.inl ()) else none) (fun _ => rfl)
        c t (some low.entry) (Function.update s k (s k).tail)
      rw [branch] at h
      simpa only [outer, popLoop, hb, Option.elim_some, Function.comp_apply, count] using h
    · have h := countFrom_install outer high (Sum.inr ∘ Sum.inr)
        (if repeatOn true then some (.inl ()) else none) (fun _ => rfl)
        c t (some high.entry) (Function.update s k (s k).tail)
      rw [branch] at h
      simpa only [outer, popLoop, hb, Option.elim_some, Function.comp_apply, count] using h

end Routine
end RAMTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StructuredStackLink
section
/-! # Executing a structured routine inside its caller

Installed instructions keep the same stack labels. The last ordinary
instruction returns directly to the caller's continuation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q R : Type*} [DecidableEq K]

/-- A deterministic run transfers to its caller without changing its cost. -/
theorem Runs.link {inner : Routine K Q} {t : ℕ} {s out : Stacks K}
    (run : inner.Runs t s out) (outer : Routine K R) (label : Q → R) (resume : Option R)
    (h : ∀ q, outer.code (label q) = inner.install label resume q) :
    StackRuns outer.standalone t (some (label inner.entry)) s resume out := by
  let labels (q : Option Q) := q.elim resume (some ∘ label)
  have hc (q : Option Q) (hq : (inner.standalone q).returns = false) :
      outer.standalone (labels q) = (inner.standalone q).rename id labels := by
    cases q with
    | none => contradiction
    | some q => exact h q
  have hi (st : Stacks K) : installStacks id s st = st := by
    funext k
    exact installStacks_at Function.injective_id s st k
  simpa only [labels, Option.elim_none, Option.elim_some, Function.comp_apply, hi] using
    run.lift id Function.injective_id labels s hc

end RAMTape.Routine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StructuredStackCall
section
/-! # Using an existing finite stack program as a returning routine

The distinguished halt of a legacy program becomes a normal return to the caller.
A deterministic execution ending at that halt has exactly the same length after
installation, provided it starts outside the return state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q : Type*} [DecidableEq Q]

/-- Redirect transitions entering the normal completion state to the caller. -/
def ofCode (code : StackCode K Q) (entry done : Q) : Routine K Q where
  entry := entry
  code q := if q = done then .goto none else
    (code q).rename id (fun q' => if q' = done then none else some q')

theorem runs_ofCode [DecidableEq K] {code : StackCode K Q} {entry done : Q}
    {t : ℕ} {s out : Stacks K} (hentry : entry ≠ done) (hdone : (code done).returns = true)
    (run : StackRuns code t entry s done out) : (ofCode code entry done).Runs t s out := by
  let labels (q : Q) : Option Q := if q = done then none else some q
  let target := (ofCode code entry done).standalone
  have hc (q : Q) (hq : (code q).returns = false) : target (labels q) = (code q).rename id labels := by
    have hne : q ≠ done := fun h => by subst q; exact Bool.noConfusion (hdone.symm.trans hq)
    simp [target, standalone, close, ofCode, labels, hne]
  have hi (st : Stacks K) : installStacks id s st = st := by
    funext k
    exact installStacks_at Function.injective_id s st k
  change StackRuns target t (some entry) s none out
  simpa only [labels, ite_eq_right hentry, ite_eq_left rfl, hi] using
    run.lift id Function.injective_id labels s hc

end RAMTape.Routine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StructuredStackClock
section
/-! # Stop bounds through deterministic prefixes of the transcript validator

A deterministic parser consumes a known number of steps before entering the
nondeterministic part of the validator. At that point every accepting or rejecting
branch has its own path length. A common bound on all leaves permits any larger
clock to be used without changing the path count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K Q : Type*} [DecidableEq K] {code : StackCode K Q}

/-- The normal stop budget of a deterministic prefix is added to the budget at its exit. -/
theorem StackRuns.stopsWithin_iff {n q s u v} (h : StackRuns code n q s u v) (fuel : ℕ) :
    StopsWithin code (fuel+n) q s ↔ StopsWithin code fuel u v := by
  induction h with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [StopsWithin]

theorem StopsWithin.mono {n m : ℕ} (hnm : n ≤ m) {q : Q} {s : Stacks K}
    (h : StopsWithin code n q s) : StopsWithin code m q s := by
  induction n generalizing m q s with
  | zero => exact h.elim
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    cases he : code q <;> simp only [StopsWithin, he] at h ⊢
    · exact ih (by omega) h
    · exact ih (by omega) h
    · exact ih (by omega) h
    · exact ⟨ih (by omega) h.1, ih (by omega) h.2⟩

/-- Once every leaf has halted, enlarging the budget preserves the entire multiplicity. -/
theorem StopsWithin.stackPaths_eq {n m : ℕ} (hnm : n ≤ m) {q : Q} {s : Stacks K}
    (h : StopsWithin code n q s) : stackPaths code m q s = stackPaths code n q s := by
  induction n generalizing m q s with
  | zero => exact h.elim
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    cases he : code q <;> simp only [StopsWithin, he] at h <;> simp only [stackPaths, he]
    · exact ih (by omega) h
    · exact ih (by omega) h
    · exact ih (by omega) h
    · exact congrArg₂ (· + ·) (ih (by omega) h.1) (ih (by omega) h.2)

end RAMTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StructuredStackCount
section
/-! # Continuation counts after deterministic stack runs -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q : Type*} [DecidableEq K]

private theorem countFrom_runs (r : Routine K Q) {q q' : Option Q} {s out : Stacks K} {n : ℕ}
    (h : StackRuns r.standalone n q s q' out) (c : ℕ → Stacks K → ℕ) (fuel : ℕ) :
    r.countFrom c (fuel+n) q s = r.countFrom c fuel q' out := by
  induction h with
  | nil => rfl
  | @cons q₀ _ _ _ _ _ _ hs _ ih =>
    cases q₀ with
    | none => cases hs <;> simp [standalone, close] at *
    | some q =>
      cases hs with
      | push h =>
        simp only [standalone, close] at h
        simp only [countFrom, h]
        exact ih
      | pop h =>
        simp only [standalone, close] at h
        simp only [countFrom, h]
        exact ih
      | goto h =>
        simp only [standalone, close] at h
        simp only [countFrom, h]
        exact ih

/-- A deterministic run to a normal return invokes the continuation once,
with exactly the run length deducted from the available budget. -/
theorem Runs.count_eq {r : Routine K Q} {n : ℕ} {s out : Stacks K} (h : r.Runs n s out)
    (c : ℕ → Stacks K → ℕ) (fuel : ℕ) : r.count c (fuel + n) s = c fuel out :=
  (countFrom_runs r h c fuel).trans (countFrom_none ..)

end RAMTape.Routine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StructuredStackRuns
section
/-!
# Exact deterministic runs of stack routines

Sequencing adds the costs of its components. A dispatch on the top symbol
consumes one instruction in addition to the run of the selected branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q R M : Type*} [DecidableEq K]

theorem Runs.followedBy {a : Routine K Q} {b : Routine K R} {n m : ℕ} {s u out : Stacks K}
    (ha : a.Runs n s u) (hb : b.Runs m u out) : (a.followedBy b).Runs (n + m) s out :=
  (ha.link (a.followedBy b) Sum.inl (some (.inr b.entry)) (fun _ => rfl)).trans
    (hb.link (a.followedBy b) Sum.inr none (fun _ => rfl))

theorem runs_ret (s : Stacks K) : (ret : Routine K Unit).Runs 1 s s :=
  .cons (.goto rfl) (.nil ..)

theorem runs_push (k : K) (b : Bool) (s : Stacks K) :
    (push k b).Runs 1 s (Function.update s k (b :: s k)) :=
  .cons (.push rfl) (.nil ..)

variable (k : K) (missing : Routine K M) (low : Routine K Q) (high : Routine K R)
    {s out : Stacks K} {t : ℕ}

theorem runs_popCase_empty (hs : s k = []) (hm : missing.Runs t s out) :
    (popCase k missing low high).Runs (t + 1) s out := by
  let r := popCase k missing low high
  have h := hm.link r (Sum.inr ∘ Sum.inl) none (fun _ => rfl)
  have hup : Function.update s k [] = s := by rw [← hs, Function.update_eq_self]
  have he : StackStep r.standalone (some r.entry) s (some (.inr (.inl missing.entry))) s := by
    simpa only [hs, List.head?_nil, List.tail_nil, hup] using
      (StackStep.pop (code := r.standalone) (s := s) (q := some r.entry)
        (show r.standalone (some r.entry) = .pop k _ from rfl))
  exact .cons he h

theorem runs_popCase_false {tail : List Bool} (hs : s k = false :: tail)
    (hl : low.Runs t (Function.update s k tail) out) :
    (popCase k missing low high).Runs (t + 1) s out := by
  let r := popCase k missing low high
  have h := hl.link r (Sum.inr ∘ Sum.inr ∘ Sum.inl) none (fun _ => rfl)
  have he : StackStep r.standalone (some r.entry) s (some (.inr (.inr (.inl low.entry))))
      (Function.update s k tail) := by
    simpa only [hs, List.head?_cons, List.tail_cons] using
      (StackStep.pop (code := r.standalone) (s := s) (q := some r.entry)
        (show r.standalone (some r.entry) = .pop k _ from rfl))
  exact .cons he h

theorem runs_popCase_true {tail : List Bool} (hs : s k = true :: tail)
    (hh : high.Runs t (Function.update s k tail) out) :
    (popCase k missing low high).Runs (t + 1) s out := by
  let r := popCase k missing low high
  have h := hh.link r (Sum.inr ∘ Sum.inr ∘ Sum.inr) none (fun _ => rfl)
  have he : StackStep r.standalone (some r.entry) s (some (.inr (.inr (.inr high.entry))))
      (Function.update s k tail) := by
    simpa only [hs, List.head?_cons, List.tail_cons] using
      (StackStep.pop (code := r.standalone) (s := s) (q := some r.entry)
        (show r.standalone (some r.entry) = .pop k _ from rfl))
  exact .cons he h

end RAMTape.Routine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StructuredStackLoop
section
/-!
# Exact instruction costs of a structured stack loop

An empty pop returns immediately. A nonempty pop spends one instruction before
entering its body, whose normal return either finishes the loop or resumes at
the next pop. The bodies may use any of the stacks, including the stack scanned.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine.Runs

variable {K Q R : Type*} [DecidableEq K]
variable (k : K) (repeatOn : Bool → Bool) (low : Routine K Q) (high : Routine K R)
variable {s mid out : Stacks K} {tail : List Bool} {n m : ℕ}

private def nextState (bit : Option Bool) : Option (Unit ⊕ (Q ⊕ R)) :=
  match bit with
  | none => none
  | some false => some (.inr (.inl low.entry))
  | some true => some (.inr (.inr high.entry))

private theorem enter :
    StackStep (popLoop k repeatOn low high).standalone
      (some (popLoop k repeatOn low high).entry) s (nextState low high (s k).head?)
      (Function.update s k (s k).tail) :=
  StackStep.pop rfl

/-- The terminating empty pop preserves the stacks. -/
theorem popLoop_empty (hstack : s k = []) :
    (popLoop k repeatOn low high).Runs 1 s s := by
  have hs := enter k repeatOn low high (s := s)
  rw [hstack] at hs
  have hup : Function.update s k ([] : List Bool) = s := by
    rw [← hstack]
    exact Function.update_eq_self k s
  change StackStep _ _ s none (Function.update s k []) at hs
  rw [hup] at hs
  exact .cons hs (.nil ..)

private theorem popLoop_body {b : Bool} (hstack : s k = b :: tail)
    (hbody : if b then high.Runs n (Function.update s k tail) mid
      else low.Runs n (Function.update s k tail) mid) :
    StackRuns (popLoop k repeatOn low high).standalone (n + 1)
      (some (popLoop k repeatOn low high).entry) s
      (if repeatOn b then some (popLoop k repeatOn low high).entry else none) mid := by
  have hs := enter k repeatOn low high (s := s)
  rw [hstack] at hs
  cases b with
  | false =>
    have hb : low.Runs n (Function.update s k tail) mid := hbody
    exact .cons hs (hb.link _ (Sum.inr ∘ Sum.inl) _ (fun _ => rfl))
  | true =>
    have hb : high.Runs n (Function.update s k tail) mid := hbody
    exact .cons hs (hb.link _ (Sum.inr ∘ Sum.inr) _ (fun _ => rfl))

/-- A continuing iteration costs one pop plus the body and the remaining loop. -/
theorem popLoop_continue {b : Bool} (hstack : s k = b :: tail) (hrep : repeatOn b = true)
    (hbody : if b then high.Runs n (Function.update s k tail) mid
      else low.Runs n (Function.update s k tail) mid)
    (hrest : (popLoop k repeatOn low high).Runs m mid out) :
    (popLoop k repeatOn low high).Runs (1 + n + m) s out := by
  have h := popLoop_body k repeatOn low high hstack hbody
  rw [ite_eq_left hrep] at h
  simpa only [Nat.add_comm n 1] using h.trans hrest

/-- The final nonempty iteration costs one pop plus the body. -/
theorem popLoop_stop {b : Bool} (hstack : s k = b :: tail) (hrep : repeatOn b = false)
    (hbody : if b then high.Runs n (Function.update s k tail) out
      else low.Runs n (Function.update s k tail) out) :
    (popLoop k repeatOn low high).Runs (1 + n) s out := by
  simpa only [hrep, Bool.false_eq_true, ite_false, Nat.add_comm n 1] using
    popLoop_body k repeatOn low high hstack hbody

theorem popLoop_false_continue (hstack : s k = false :: tail) (hrep : repeatOn false = true)
    (hbody : low.Runs n (Function.update s k tail) mid)
    (hrest : (popLoop k repeatOn low high).Runs m mid out) :
    (popLoop k repeatOn low high).Runs (1 + n + m) s out :=
  popLoop_continue k repeatOn low high hstack hrep hbody hrest

theorem popLoop_true_continue (hstack : s k = true :: tail) (hrep : repeatOn true = true)
    (hbody : high.Runs n (Function.update s k tail) mid)
    (hrest : (popLoop k repeatOn low high).Runs m mid out) :
    (popLoop k repeatOn low high).Runs (1 + n + m) s out :=
  popLoop_continue k repeatOn low high hstack hrep hbody hrest

theorem popLoop_false_stop (hstack : s k = false :: tail) (hrep : repeatOn false = false)
    (hbody : low.Runs n (Function.update s k tail) out) :
    (popLoop k repeatOn low high).Runs (1 + n) s out :=
  popLoop_stop k repeatOn low high hstack hrep hbody

theorem popLoop_true_stop (hstack : s k = true :: tail) (hrep : repeatOn true = false)
    (hbody : high.Runs n (Function.update s k tail) out) :
    (popLoop k repeatOn low high).Runs (1 + n) s out :=
  popLoop_stop k repeatOn low high hstack hrep hbody

end RAMTape.Routine.Runs

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StructuredStackTotal
section
/-!
# Bounding all branches of a structured stack program

The continuation receives the remaining fuel on each normal return. A direct
halt always finishes, including a rejecting halt. A binary choice satisfies
the bound exactly when both alternatives satisfy it.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q R : Type*} [DecidableEq K]

/-- Every branch from the given local control halts or returns within the available fuel, with
each normal return satisfying the continuation at its remaining fuel and final stack bank. -/
def AllStopsFrom (r : Routine K Q) (cont : ℕ → Stacks K → Prop) :
    ℕ → Option Q → Stacks K → Prop
  | t, none, s => cont t s
  | 0, some _, _ => False
  | t+1, some q, s =>
    match r.code q with
    | .push k b next => r.AllStopsFrom cont t next (Function.update s k (b :: s k))
    | .pop k next => r.AllStopsFrom cont t (next (s k).head?) (Function.update s k (s k).tail)
    | .goto next => r.AllStopsFrom cont t next s
    | .choose a b => r.AllStopsFrom cont t a s ∧ r.AllStopsFrom cont t b s
    | .halt _ => True

/-- The all-branches termination condition for a routine started at its entry label, with the
continuation checked on each normal return. -/
abbrev AllStops (r : Routine K Q) (cont : ℕ → Stacks K → Prop) (n : ℕ) (s : Stacks K) :=
  r.AllStopsFrom cont n (some r.entry) s

@[simp] theorem allStopsFrom_none (r : Routine K Q) (c : ℕ → Stacks K → Prop)
    (t : ℕ) (s : Stacks K) : r.AllStopsFrom c t none s ↔ c t s := by cases t <;> rfl

theorem stopsWithin_close_iff (r : Routine K Q) (outcome : Bool) (t : ℕ) (q : Option Q)
    (s : Stacks K) :
    StopsWithin (r.close outcome) t q s ↔ r.AllStopsFrom (fun n _ => 0 < n) t q s := by
  induction t generalizing q s with
  | zero => cases q <;> simp [StopsWithin, AllStopsFrom]
  | succ t ih =>
    cases q with
    | none => simp [StopsWithin, AllStopsFrom, close]
    | some q =>
      simp only [StopsWithin, close, AllStopsFrom]
      cases r.code q <;> simp only [ih]

theorem allStopsFrom_install (outer : Routine K R) (inner : Routine K Q)
    (label : Q → R) (resume : Option R) (h : ∀ q, outer.code (label q) = inner.install label resume q)
    (c : ℕ → Stacks K → Prop) (t : ℕ) (q : Option Q) (s : Stacks K) :
    outer.AllStopsFrom c t (q.elim resume (some ∘ label)) s ↔
      inner.AllStopsFrom (fun n st => outer.AllStopsFrom c n resume st) t q s := by
  induction t generalizing q s with
  | zero => cases q <;> rfl
  | succ t ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [Option.elim_some, Function.comp_apply, AllStopsFrom, h, install]
      cases inner.code q <;> simp only [StackOp.rename, id_eq, Function.comp_apply, ih]

theorem allStops_followedBy (a : Routine K Q) (b : Routine K R) (c : ℕ → Stacks K → Prop)
    (t : ℕ) (s : Stacks K) :
    (a.followedBy b).AllStops c t s ↔ a.AllStops (b.AllStops c) t s := by
  have second (n : ℕ) (st : Stacks K) :
      (a.followedBy b).AllStopsFrom c n (some (.inr b.entry)) st ↔ b.AllStops c n st := by
    simpa only [Option.elim_some, Function.comp_apply, allStopsFrom_none] using
      allStopsFrom_install (a.followedBy b) b Sum.inr none (fun _ => rfl) c n (some b.entry) st
  change (a.followedBy b).AllStopsFrom c t (some (.inl a.entry)) s ↔
    a.AllStopsFrom (fun n st => b.AllStops c n st) t (some a.entry) s
  simpa only [Option.elim_some, Function.comp_apply, second] using
    allStopsFrom_install (a.followedBy b) a Sum.inl (some (.inr b.entry)) (fun _ => rfl)
      c t (some a.entry) s

/-- A deterministic successful run spends exactly its stated cost and hands every
remaining clock tick to the continuation. -/
theorem Runs.allStops_iff {r : Routine K Q} {n : ℕ} {s out : Stacks K} (h : r.Runs n s out)
    (cont : ℕ → Stacks K → Prop) (fuel : ℕ) :
    r.AllStops cont (fuel+n) s ↔ cont fuel out := by
  have aux {a : ℕ} {q q' : Option Q} {u v : Stacks K}
      (run : StackRuns r.standalone a q u q' v) :
      r.AllStopsFrom cont (fuel+a) q u ↔ r.AllStopsFrom cont fuel q' v := by
    induction run with
    | nil => rfl
    | @cons q u _ _ _ _ a hs _ ih =>
      cases q with
      | none => cases hs <;> contradiction
      | some q =>
        cases hs with
        | push he | pop he | goto he =>
          change r.code q = _ at he
          rw [show fuel + (a+1) = (fuel+a)+1 by omega, AllStopsFrom, he]
          exact ih
  simpa only [allStopsFrom_none] using aux h

end RAMTape.Routine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TallyStacks
section
/-! # Unary registers in a fixed bit-stack program

The validator's input offsets are natural numbers. A stack of true marks stores
such a number without placing it in the control. The routines below transfer
or add registers with an exact stack-instruction cost.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally

/-- A natural-number value for each tally register. -/
abbrev State (K : Type*) := K → ℕ

variable {K Q : Type*} [DecidableEq K]

/-- Represents each unary register by a stack containing one true bit per unit of its value. -/
def encode (s : State K) : Stacks K := fun k => List.replicate (s k) true

theorem encode_update (s : State K) (k : K) (v : ℕ) :
    Function.update (encode s) k (List.replicate v true) = encode (Function.update s k v) := by
  funext j
  by_cases hj : j = k <;> simp [encode, hj]

theorem increment (s : State K) (k : K) :
    (Routine.push k true).Runs 1 (encode s) (encode (Function.update s k (s k + 1))) := by
  rw [← encode_update, List.replicate_succ]
  exact Routine.runs_push k true _

/-- Loop from a unary count `n` to zero. A body runs once per mark, with its
actual cost and state allowed to vary between iterations. -/
theorem drainRuns (src : K) (body : Routine K Q) (states : ℕ → State K) (cost : ℕ → ℕ)
    (n : ℕ) (hs : ∀ i ≤ n, states i src = i)
    (hb : ∀ i < n, body.Runs (cost i) (encode (Function.update (states (i + 1)) src i))
      (encode (states i))) :
    (Routine.popLoop src (fun _ => true) body body).Runs
      (1 + ∑ i ∈ Finset.range n, (1 + cost i)) (encode (states n)) (encode (states 0)) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero]
    exact Routine.Runs.popLoop_empty src (fun _ => true) body body (by simp [encode, hs])
  | succ n ih =>
    have rest := ih (fun i hi => hs i (by omega)) (fun i hi => hb i (by omega))
    have head : encode (states (n+1)) src = true :: List.replicate n true := by
      simp [encode, hs (n+1) le_rfl, List.replicate_succ]
    have one := hb n (Nat.lt_succ_self n)
    rw [← encode_update] at one
    simpa only [Finset.sum_range_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      Routine.Runs.popLoop_true_continue src (fun _ => true) body body head rfl one rest

/-- Transfers marks from a source stack to a distinct destination until the source is empty,
adding its tally to the destination. -/
abbrev move (src dst : K) :=
  Routine.popLoop src (fun _ => true) (Routine.push dst true) (Routine.push dst true)

theorem move_runs (src dst : K) (hne : src ≠ dst) (s : State K) :
    (move src dst).Runs (2 * s src + 1) (encode s)
      (encode (Function.update (Function.update s src 0) dst (s dst + s src))) := by
  let f (j : ℕ) := Function.update (Function.update s src j) dst (s dst + (s src - j))
  have h := drainRuns src (Routine.push dst true) f (fun _ => 1) (s src)
    (fun i _ => by simp [f, Function.update_of_ne hne]) (by
      intro i hi
      have hi' : s src - (i+1) + 1 = s src-i := by omega
      have hstate : Function.update (Function.update (f (i+1)) src i) dst
          (Function.update (f (i+1)) src i dst + 1) = f i := by
        ext a
        by_cases he : a = dst
        · subst a
          simp [f, Function.update_of_ne hne.symm, ← hi', Nat.add_assoc]
        · by_cases ha : a = src <;> simp [f, ha, he, hne]
      rw [← hstate]
      exact increment _ _)
  have hf : f (s src) = s := by simp [f, Function.update_eq_self]
  simpa [move, hf, f, Nat.mul_comm, Nat.add_comm] using h

abbrev scatter (src a b : K) :=
  let body := (Routine.push a true).followedBy (Routine.push b true)
  Routine.popLoop src (fun _ => true) body body

private theorem scatter_runs (src a b : K) (hsa : src ≠ a) (hsb : src ≠ b) (hab : a ≠ b)
    (s : State K) : (scatter src a b).Runs (3*s src+1) (encode s)
    (encode (Function.update (Function.update (Function.update s src 0) a (s a+s src)) b (s b+s src))) := by
  let f (j : ℕ) := Function.update (Function.update (Function.update s src j)
    a (s a + (s src - j))) b (s b + (s src - j))
  let body := (Routine.push a true).followedBy (Routine.push b true)
  have h := drainRuns src body f (fun _ => 2) (s src)
    (fun i _ => by simp [f, hsa, hsb]) (by
      intro i hi
      let pre := Function.update (f (i+1)) src i
      let mid := Function.update pre a (pre a + 1)
      have step := (increment pre a).followedBy (increment mid b)
      have hstate : Function.update mid b (mid b + 1) = f i := by
        have hi' : s src - (i+1) + 1 = s src - i := by omega
        ext z
        by_cases hz : z = b
        · subst z
          simp [f, mid, pre, hab.symm, hsb.symm, ← hi', Nat.add_assoc]
        · by_cases ha : z = a
          · subst z
            simp [f, mid, pre, hz, hsa.symm, ← hi', Nat.add_assoc]
          · by_cases hs : z = src <;> simp [f, mid, pre, hz, ha, hs, hsa, hsb]
      rw [← hstate]
      exact step)
  have hf : f (s src) = s := by simp [f, Function.update_eq_self]
  simpa [scatter, body, hf, f, Nat.mul_comm, Nat.add_comm] using h

/-- Preserve the source while adding its contents to the destination. -/
abbrev copyAdd (src dst tmp : K) := (move src tmp).followedBy (scatter tmp src dst)

theorem copyAdd_runs (src dst tmp : K) (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (s : State K) (ht : s tmp = 0) : (copyAdd src dst tmp).Runs (5*s src+2)
      (encode s) (encode (Function.update s dst (s dst+s src))) := by
  let m := Function.update (Function.update s src 0) tmp (s tmp + s src)
  have first := move_runs src tmp hst s
  have second := scatter_runs tmp src dst hst.symm hdt.symm hsd m
  have hfinal : Function.update (Function.update (Function.update m tmp 0) src (m src+m tmp)) dst
      (m dst+m tmp) = Function.update s dst (s dst+s src) := by
    ext a
    by_cases ha : a = dst
    · subst a
      simp [m, ht, hdt, hsd.symm]
    · by_cases h₁ : a = src
      · subst a
        simp [m, ht, ha, hst]
      · by_cases h₂ : a = tmp <;> simp [m, ht, ha, h₁, h₂, hst.symm, hdt.symm]
  rw [hfinal] at second
  have hcost : 2*s src+1 + (3*m tmp+1) = 5*s src+2 := by simp [m, ht]; omega
  rw [← hcost]
  exact first.followedBy second

end RAMTape.Tally

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TallyConstantRoutines
section
/-! # Fixed literal and clear instructions for unary parameters -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally

variable {K : Type*} [DecidableEq K]

/-- The finite control itself specifies the literal number of marks to append. -/
def addConstant (k : K) (a : ℕ) : Routine K (Fin (a+1)) where
  entry := Fin.last a
  code i := if h : i.val = 0 then .goto none else
    .push k true (some ⟨i.val - 1, by have := i.isLt; omega⟩)

theorem addConstant_runs (k : K) (a : ℕ) (s : State K) :
    (addConstant k a).Runs (a+1) (encode s) (encode (Function.update s k (s k+a))) := by
  have aux (j : ℕ) (hj : j ≤ a) (u : State K) :
      StackRuns (addConstant k a).standalone (j+1) (some ⟨j, by omega⟩) (encode u)
        none (encode (Function.update u k (u k+j))) := by
    induction j generalizing u with
    | zero =>
      simp only [Nat.add_zero, Function.update_eq_self]
      exact .cons (.goto rfl) (.nil ..)
    | succ j ih =>
      let v := Function.update u k (u k+1)
      have later := ih (by omega) v
      have hstate : Function.update v k (v k+j) = Function.update u k (u k+(j+1)) := by
        simp only [v, Function.update_self, Function.update_idem]
        congr 1
        omega
      rw [hstate] at later
      have step : StackStep (addConstant k a).standalone (some ⟨j+1, by omega⟩)
          (encode u) (some ⟨j, by omega⟩) (encode v) := by
        rw [show encode v = Function.update (encode u) k (true :: encode u k) from by
          rw [← encode_update, List.replicate_succ]; rfl]
        exact .push (by simp [Routine.standalone, Routine.close, addConstant])
      exact .cons step later
  exact aux a le_rfl s

/-- Pop all marks, returning on the first empty pop. -/
abbrev clear (k : K) := Routine.popLoop k (fun _ => true) (Routine.ret : Routine K Unit) Routine.ret

theorem clear_runs (k : K) (s : State K) :
    (clear k).Runs (2*s k+1) (encode s) (encode (Function.update s k 0)) := by
  have h := drainRuns k Routine.ret (fun j => Function.update s k j) (fun _ => 1) (s k)
    (fun _ _ => by simp) (fun i _ => by
      simp only [Function.update_idem]
      exact Routine.runs_ret _)
  simpa [clear, Function.update_eq_self, Nat.mul_comm, Nat.add_comm] using h

end RAMTape.Tally

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputParametersTriangle
section
/-!
# Computing the triangular sorting-layer count on unary stacks

The outer counter starts at the source value. After each pop, its remaining
value is copied to the destination and one additional mark is pushed. This
adds the successive integers from the source value down to one.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally

open Function Routine

variable {K : Type*} [DecidableEq K]

def triangleBody (counter dst tmp : K) :=
  (copyAdd counter dst tmp).followedBy (push dst true)

def triangleLoop (counter dst tmp : K) :=
  popLoop counter (fun _ => true) (halt false) (triangleBody counter dst tmp)

/-- Add the number of unordered pairs from `d+1` elements to the destination,
where `d` is the number of unary marks on the source stack. -/
def triangleAdd (src dst counter tmp : K) :=
  (copyAdd src counter tmp).followedBy (triangleLoop counter dst tmp)

private theorem triangleBody_runs (counter dst tmp : K) (hcd : counter ≠ dst)
    (hct : counter ≠ tmp) (hdt : dst ≠ tmp) (s : State K) (ht : s tmp = 0) :
    (triangleBody counter dst tmp).Runs (5 * s counter + 3) (encode s)
      (encode (update s dst (s dst + s counter + 1))) := by
  have hc := copyAdd_runs counter dst tmp hcd hct hdt s ht
  have hp := increment (update s dst (s dst + s counter)) dst
  simpa [triangleBody] using hc.followedBy hp

private theorem choose_succ_two (d : ℕ) : (d + 1).choose 2 = d + d.choose 2 := by
  rw [Nat.choose_succ_succ d 1, Nat.choose_one_right]

private theorem triangleLoop_runs (counter dst tmp : K) (hcd : counter ≠ dst)
    (hct : counter ≠ tmp) (hdt : dst ≠ tmp) (d : ℕ) (s : State K)
    (hd : s counter = d) (ht : s tmp = 0) :
    (triangleLoop counter dst tmp).Runs (1 + 4 * d + 5 * d.choose 2) (encode s)
      (encode (update (update s counter 0) dst (s dst + (d+1).choose 2))) := by
  induction d generalizing s with
  | zero =>
    have he := Runs.popLoop_empty counter (fun _ => true) (halt false) (triangleBody counter dst tmp)
      (s := encode s) (by simp [encode, hd])
    have hreset : update s counter 0 = s := hd ▸ update_eq_self counter s
    simpa [triangleLoop, hreset, update_eq_self] using he
  | succ d ih =>
    let popped := update s counter d
    let mid := update popped dst (s dst + d + 1)
    have hp : popped counter = d := update_self ..
    have hp' : popped dst = s dst := update_of_ne hcd.symm _ _
    have htmp : popped tmp = 0 := (update_of_ne hct.symm _ _).trans ht
    have hmid : mid counter = d := (update_of_ne hcd _ _).trans hp
    have hmidt : mid tmp = 0 := (update_of_ne hdt.symm _ _).trans htmp
    have hpop : update (encode s) counter (List.replicate d true) = encode popped :=
      encode_update s counter d
    have hb : (triangleBody counter dst tmp).Runs (5 * d + 3)
        (update (encode s) counter (List.replicate d true)) (encode mid) := by
      rw [hpop]
      simpa only [hp, hp', mid] using triangleBody_runs counter dst tmp hcd hct hdt popped htmp
    have hr := Runs.popLoop_true_continue counter (fun _ => true) (halt false)
      (triangleBody counter dst tmp) (by simp [encode, hd, List.replicate_succ]) rfl hb
      (ih mid hmid hmidt)
    have hstate : update (update mid counter 0) dst (mid dst + (d + 1).choose 2) =
        update (update s counter 0) dst (s dst + (d + 1 + 1).choose 2) := by
      funext i
      by_cases he : i = dst
      · subst i
        simp only [update_self, mid, choose_succ_two]
        omega
      · by_cases hc : i = counter
        · subst i; simp [update_of_ne hcd]
        · simp [mid, popped, update_of_ne hc, update_of_ne he]
    rw [hstate] at hr
    have hcost : 1 + (5 * d + 3) + (1 + 4 * d + 5 * d.choose 2) =
        1 + 4 * (d + 1) + 5 * (d + 1).choose 2 := by rw [choose_succ_two d]; omega
    simpa only [triangleLoop, hcost] using hr

/-- Exact deterministic tick count. The output updates only the destination. -/
theorem triangleAdd_runs (src dst counter tmp : K)
    (hsc : src ≠ counter) (hst : src ≠ tmp) (hdc : dst ≠ counter) (hdt : dst ≠ tmp)
    (hct : counter ≠ tmp) (s : State K) (hc : s counter = 0) (ht : s tmp = 0) :
    (triangleAdd src dst counter tmp).Runs (3 + 9 * s src + 5 * (s src).choose 2) (encode s)
      (encode (update s dst (s dst + (s src + 1).choose 2))) := by
  let copied := update s counter (s counter + s src)
  have ha := copyAdd_runs src counter tmp hsc hst hct s ht
  have hc' : copied counter = s src := by simp [copied, hc]
  have ht' : copied tmp = 0 := (update_of_ne hct.symm _ _).trans ht
  have hreset : update copied counter 0 = s := by
    rw [show copied = _ from rfl, update_idem, ← hc, update_eq_self]
  have hd' : copied dst = s dst := update_of_ne hdc _ _
  have hb := triangleLoop_runs counter dst tmp hdc.symm hct hdt (s src) copied hc' ht'
  rw [hreset, hd'] at hb
  have hcost : 5 * s src + 2 + (1 + 4 * s src + 5 * (s src).choose 2) =
      3 + 9 * s src + 5 * (s src).choose 2 := by omega
  simpa only [triangleAdd, hcost] using ha.followedBy hb

/-- A quadratic bound for the fixed routine, valid also on a zero source. -/
theorem triangleAdd_cost_le (d : ℕ) : 3 + 9 * d + 5 * d.choose 2 ≤ 20 * (d + 1) ^ 2 := by
  have h : d.choose 2 ≤ d * d := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  nlinarith

end RAMTape.Tally

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputParametersMultiply
section
/-!
# Fixed unary multiplication for the live input parameters

Transfer the left factor to the outer scratch stack. For each of its tally marks,
restore one mark to the left input and add a copy of the right input to the accumulator.
The two inputs and both scratch stacks are restored at the normal return.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally

open Routine

variable {K : Type*}

/-- Add the product of the two input tallies to `dst`. -/
def mulAdd (lhs rhs dst outer tmp : K) :=
  let body := (Routine.push lhs true).followedBy (copyAdd rhs dst tmp)
  (move lhs outer).followedBy (Routine.popLoop outer (fun _ => true) body body)

variable [DecidableEq K]

/-- Frame for the three stacks that change during the outer loop. -/
private def mulFrame (s : State K) (lhs dst outer : K) (a d n : ℕ) : State K :=
  fun i => if i = lhs then a else if i = dst then d else if i = outer then n else s i

theorem mulAdd_runs (lhs rhs dst outer tmp : K) (hd : [lhs, rhs, dst, outer, tmp].Nodup)
    (s : State K) (ho : s outer = 0) (ht : s tmp = 0) :
    (mulAdd lhs rhs dst outer tmp).Runs (s lhs * (5 * s rhs + 6) + 2)
      (encode s) (encode (Function.update s dst (s dst + s lhs * s rhs))) := by
  simp [List.nodup_cons] at hd
  obtain ⟨⟨hlr, hld, hlo, hlt⟩, ⟨hrd, hro, hrt⟩, ⟨hdo, hdt⟩, hot⟩ := hd
  let frame := mulFrame s lhs dst outer
  have setL (a d n v : ℕ) : Function.update (frame a d n) lhs v = frame v d n := by
    funext i
    by_cases h : i = lhs <;> simp [frame, mulFrame, h]
  have setD (a d n v : ℕ) : Function.update (frame a d n) dst v = frame a v n := by
    funext i
    by_cases h : i = dst <;> simp [frame, mulFrame, h, Ne.symm hld]
  have setO (a d n v : ℕ) : Function.update (frame a d n) outer v = frame a d v := by
    funext i
    by_cases h : i = outer <;> simp [frame, mulFrame, h, Ne.symm hlo, Ne.symm hdo]
  let states (i : ℕ) := frame (s lhs - i) (s dst + (s lhs - i) * s rhs) i
  let body := (Routine.push lhs true).followedBy (copyAdd rhs dst tmp)
  have hstates (i : ℕ) (_ : i ≤ s lhs) : states i outer = i := by
    simp [states, frame, mulFrame, Ne.symm hlo, Ne.symm hdo]
  have hbody (i : ℕ) (hi : i < s lhs) :
      body.Runs (1 + (5 * s rhs + 2)) (encode (Function.update (states (i+1)) outer i))
        (encode (states i)) := by
    let a := s lhs - (i + 1)
    let d := s dst + a * s rhs
    have hpop : Function.update (states (i+1)) outer i = frame a d i := setO _ _ _ _
    have hsucc : a + 1 = s lhs - i := by dsimp [a]; omega
    have hpush := increment (frame a d i) lhs
    have hval : (frame a d i) lhs = a := by simp [frame, mulFrame]
    rw [hval, setL] at hpush
    have htmp : (frame (a+1) d i) tmp = 0 := by
      simp [frame, mulFrame, Ne.symm hlt, Ne.symm hdt, Ne.symm hot, ht]
    have hcopy := copyAdd_runs rhs dst tmp hrd hrt hdt (frame (a+1) d i) htmp
    have hright : (frame (a+1) d i) rhs = s rhs := by
      simp [frame, mulFrame, Ne.symm hlr, hrd, hro]
    have hdst : (frame (a+1) d i) dst = d := by simp [frame, mulFrame, Ne.symm hld]
    rw [hright, hdst, setD] at hcopy
    have hout : frame (a+1) (d + s rhs) i = states i := by
      unfold states
      rw [← hsucc, Nat.succ_mul]
      simp [d, Nat.add_assoc]
    rw [hpop, ← hout]
    exact hpush.followedBy hcopy
  have hloop := drainRuns outer body states (fun _ => 1 + (5 * s rhs + 2)) (s lhs) hstates hbody
  have hmove := move_runs lhs outer hlo s
  have hstart : Function.update (Function.update s lhs 0) outer (s outer + s lhs) = states (s lhs) := by
    funext i
    by_cases he : i = lhs <;> by_cases he' : i = outer <;>
      simp_all [states, frame, mulFrame, Ne.symm hdo, Ne.symm hlo]
  have hend : states 0 = Function.update s dst (s dst + s lhs * s rhs) := by
    funext i
    by_cases he : i = dst <;> by_cases he' : i = lhs <;> by_cases he'' : i = outer <;>
      simp_all [states, frame, mulFrame, Ne.symm hdo, Ne.symm hlo, Ne.symm hld]
  rw [hstart] at hmove
  rw [hend] at hloop
  have h := hmove.followedBy hloop
  convert! h using 1
  simp
  ring

end RAMTape.Tally

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMTranscript
section


/-!
# Parsimonious distributed RAM transcripts

For a power-of-two number of sites and bucket capacity, the accepting binary
paths of the native RAM are in bijection with joint choices of successor and
sorting messages and one successful local path at each site. The local tests
read the site's header, its adjacent chain fields, and its sorting fields.
They enforce the private instruction clock, per-call cost cap, global cost cap,
and memory read consistency, without a global oracle at any processor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory RAMSort

/-- Shared successor cuts and sorting-network messages of one transcript. -/
@[ext] structure Messages (d e w : ℕ) where
  /-- Successor cut at each boundary between consecutive sites. -/
  chain : Fin (2^d - 1) → Cut w
  /-- Shared sorting-network data for verifying memory consistency. -/
  memory : MemoryMessages (2+e) d w

variable {d e w : ℕ} {C : Type*}

/-- Padded initialization and probe records contributed by one processor. -/
def localRecords (header : ℕ → Word w) (e v start : ℕ) (rs : List (Report w)) :
    Wires (2+e) (OrderedSlot (Word w)) :=
  fun j => ⟨(siteRecordBlock header (2^e) v start rs)[j.val]?.getD none⟩

/-- One site's accepting reports. The header array is consulted only at
`v`, in the initialization record of `localRecords`. -/
def Validator (P : Program w C) (fuel : ℕ) (initial : Word w) (header : ℕ → Word w)
    (msg : Messages d e w) (v : Fin (2^d)) (rs : List (Report w)) : Prop :=
  let c := inputCut ⟨0, some initial⟩ msg.chain v
  SiteCheck P fuel (2^d) (2^e) v.val c (outputCut msg.chain v) rs ∧
    MemoryAt msg.memory v (localRecords header e v.val c.cost rs)

private theorem localRecords_eq_block {P : Program w C} {fuel : ℕ} {initial : Word w}
    {reports : Fin (2^d) → List (Report w)} {chain : Fin (2^d-1) → Cut w}
    (hp : SitesPass P fuel (2^d) (2^e) initial reports chain) (header : ℕ → Word w)
    (v : Fin (2^d)) :
    localRecords header e v.val (inputCut ⟨0, some initial⟩ chain v).cost (reports v) =
      block (2+e) v.val (recordWires header d e (List.ofFn reports).flatten) := by
  have caps := (successor_sound (Nat.two_pow_pos d) hp).2.2
  have hr := block_recordWires header caps.1 caps.2 v
  rw [getElem_canonicalRecordBlocks] at hr
  have he := sitesPass_eq_partition (Nat.two_pow_pos d) hp
  simp only [← he, List.getElem_ofFn] at hr
  rw [sitesPass_input_cost (Nat.two_pow_pos d) hp]
  funext j
  have hj := congrArg (fun l : List (OrderedSlot (Word w)) => l[j.val]?) hr
  have hlen := congrArg List.length hr
  simp only [List.length_ofFn, List.length_map] at hlen
  have hlt := lt_of_lt_of_eq j.isLt hlen
  have hof : j.val < (List.ofFn (block (2+e) v.val (recordWires header d e
      (List.ofFn reports).flatten))).length := by simpa only [List.length_ofFn] using j.isLt
  rw [List.getElem?_eq_getElem hof, List.getElem?_map, List.getElem?_eq_getElem hlt] at hj
  simpa [localRecords, List.getElem?_eq_getElem hlt] using hj.symm

/-- The independent tests at all sites, expressed using their unique global
execution and its correctly sorted memory history. -/
theorem validators_iff (P : Program w C) (fuel : ℕ) (initial : Word w) (header : ℕ → Word w)
    (msg : Messages d e w) (reports : Fin (2^d) → List (Report w)) :
    (∀ v, Validator P fuel initial header msg v (reports v)) ↔
      SitesPass P fuel (2^d) (2^e) initial reports msg.chain ∧
      msg.memory = actualMemoryMessages (2+e) d (recordWires header d e (List.ofFn reports).flatten) ∧
      Correct (initialMemory (2^d) header) (eventLog (List.ofFn reports).flatten) := by
  constructor
  · intro h
    have hs : SitesPass P fuel (2^d) (2^e) initial reports msg.chain := fun v => (h v).1
    have caps := (successor_sound (Nat.two_pow_pos d) hs).2.2
    refine ⟨hs, (report_memoryAt_iff header caps.1 caps.2 msg.memory).mp ?_⟩
    intro v
    rw [← localRecords_eq_block hs header v]
    exact (h v).2
  · rintro ⟨hs, hm, hread⟩
    have caps := (successor_sound (Nat.two_pow_pos d) hs).2.2
    have hm' := (report_memoryAt_iff header caps.1 caps.2 msg.memory).mpr ⟨hm, hread⟩
    intro v
    refine ⟨hs v, ?_⟩
    rw [localRecords_eq_block hs header v]
    exact hm' v

/-- Accepted shared messages together with one verified report list at every site. -/
abbrev TypedJointPaths (P : Program w C) (fuel : ℕ) (initial : Word w) (header : ℕ → Word w)
    (d e : ℕ) := {t : Messages d e w × (Fin (2^d) → List (Report w)) //
      ∀ v, Validator P fuel initial header t.1 v (t.2 v)}

def jointReports (P : Program w C) (fuel : ℕ) (initial : Word w) (header : ℕ → Word w)
    (t : TypedJointPaths P fuel initial header d e) :
    VerifiedReports P fuel initial (initialMemory (2^d) header) (withinCaps (2^d) (2^e)) := by
  refine ⟨(List.ofFn t.val.2).flatten, ?_⟩
  obtain ⟨hs, _, hm⟩ := (validators_iff ..).mp t.property
  obtain ⟨hg, ha, hc⟩ := successor_sound (Nat.two_pow_pos d) hs
  exact ⟨hg, hm, ha, hc⟩

/-- Flattening the local reports is a bijection. The successor messages,
the bucket partition, all pre-comparison blocks, and every last-record field
are determined by the native path, even after an early halt. -/
theorem jointReports_bijective (P : Program w C) (fuel : ℕ) (initial : Word w)
    (header : ℕ → Word w) :
    Function.Bijective (jointReports (d := d) (e := e) P fuel initial header) := by
  constructor
  · intro a b hab
    have hf : (List.ofFn a.val.2).flatten = (List.ofFn b.val.2).flatten := congrArg Subtype.val hab
    obtain ⟨ha, hma, _⟩ := (validators_iff ..).mp a.property
    obtain ⟨hb, hmb, _⟩ := (validators_iff ..).mp b.property
    obtain ⟨hseg, hend, hcap⟩ := successor_sound (Nat.two_pow_pos d) hb
    have hu := successor_unique _ _ _ _ _ _ (Nat.two_pow_pos d) (Nat.two_pow_pos e) hseg hend hcap
    have hpair : (a.val.2, a.val.1.chain) = (b.val.2, b.val.1.chain) :=
      hu.unique (show _ ∧ _ from ⟨hf, ha⟩) (show _ ∧ _ from ⟨rfl, hb⟩)
    apply Subtype.ext
    apply Prod.ext
    · exact Messages.ext (congrArg Prod.snd hpair) (hma.trans (hf ▸ hmb.symm))
    · exact congrArg Prod.fst hpair
  · intro r
    obtain ⟨p, ⟨hflat, hs⟩, _⟩ := successor_unique _ _ _ _ _ r.val (Nat.two_pow_pos d)
      (Nat.two_pow_pos e) r.property.1 r.property.2.2.1 r.property.2.2.2
    let msg : Messages d e w := ⟨p.2, actualMemoryMessages (2+e) d (recordWires header d e r.val)⟩
    refine ⟨⟨⟨msg, p.1⟩, (validators_iff ..).mpr ⟨hs, ?_, ?_⟩⟩, Subtype.ext hflat⟩
    · rw [hflat]
    · rw [hflat]
      exact r.property.2.1

/-- Lemma 10.1 at the level of typed transcript fields. Genuine paths are
indexed by their binary program choices. A validated read has exactly one
allowed word, and therefore adds no multiplicity. -/
noncomputable def transcriptEquiv (P : Program w C) (fuel : ℕ) (initial : Word w)
    (header : ℕ → Word w) (d e : ℕ) :
    ActualPaths P fuel initial (initialMemory (2^d) header) (withinCaps (2^d) (2^e)) ≃
      TypedJointPaths P fuel initial header d e :=
  (reportEquiv ..).trans (Equiv.ofBijective _ (jointReports_bijective ..)).symm

end BurstRAM

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.TallyPrograms
section


/-!
# Composing the fixed tally programs for the input widths

A program packages its finite control, tally update, exact instruction count and scratch
precondition. Sequential composition checks the second precondition on the first output and
counts both runs. The transition code consists of the previously verified stack routines.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally

/-- A finite-control routine on unary registers together with its register update, exact
instruction count, and a proof that it realizes both on ready inputs. -/
structure Program (K : Type) [DecidableEq K] where
  /-- The finite type of local control labels of the tally routine. -/
  Q : Type
  [finite : Fintype Q]
  /-- The executable stack routine implementing the tally register update. -/
  code : Routine K Q
  /-- The final natural-number register state specified for each initial tally state. -/
  eval : State K → State K
  /-- The exact number of stack instructions used by the tally routine on a ready input. -/
  work : State K → ℕ
  /-- The precondition on the initial tally registers under which the specified update and
  instruction count hold. -/
  ready : State K → Prop
  spec : ∀ s, ready s → code.Runs (work s) (encode s) (encode (eval s))

attribute [instance] Program.finite

namespace Program

variable {K : Type} [DecidableEq K]

/-- Link the two finite controls at the normal-return boundary. -/
@[simps eval work ready]
def seq (a b : Program K) : Program K where
  Q := a.Q ⊕ b.Q
  code := a.code.followedBy b.code
  eval s := b.eval (a.eval s)
  work s := a.work s + b.work (a.eval s)
  ready s := a.ready s ∧ b.ready (a.eval s)
  spec s h := (a.spec s h.1).followedBy (b.spec _ h.2)

/-- Add a preserved source to the destination. -/
@[simps eval work ready]
def copy (src dst tmp : K) (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) : Program K where
  Q := _
  code := copyAdd src dst tmp
  eval s := Function.update s dst (s dst + s src)
  work s := 5 * s src + 2
  ready s := s tmp = 0
  spec s := copyAdd_runs src dst tmp hsd hst hdt s

/-- Add the product of the two preserved sources to the destination. -/
@[simps eval work ready]
def mul (lhs rhs dst outer tmp : K) (hd : [lhs, rhs, dst, outer, tmp].Nodup) : Program K where
  Q := _
  code := mulAdd lhs rhs dst outer tmp
  eval s := Function.update s dst (s dst + s lhs * s rhs)
  work s := s lhs * (5 * s rhs + 6) + 2
  ready s := s outer = 0 ∧ s tmp = 0
  spec s h := mulAdd_runs lhs rhs dst outer tmp hd s h.1 h.2

/-- Add the triangular number `1 + … + s src` to the destination. -/
@[simps eval work ready]
def triangle (src dst outer tmp : K) (hsc : src ≠ outer) (hst : src ≠ tmp)
    (hdc : dst ≠ outer) (hdt : dst ≠ tmp) (hct : outer ≠ tmp) : Program K where
  Q := _
  code := triangleAdd src dst outer tmp
  eval s := Function.update s dst (s dst + (s src + 1).choose 2)
  work s := 3 + 9 * s src + 5 * (s src).choose 2
  ready s := s outer = 0 ∧ s tmp = 0
  spec s h := triangleAdd_runs src dst outer tmp hsc hst hdc hdt hct s h.1 h.2

end Program
end RAMTape.Tally

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0098x2
section


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputPrefix
section
/-!
# Extracting the literal self-delimiting table prefix

A fixed stack control reads one unary length digit at a time. Each digit
supplies one counter marker, authorizing one payload bit after the zero
delimiter. It copies the entire field, including those length digits and
the delimiter, into the prefix stack in its original order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- Control for reading the unary prefix length, zero delimiter, and the indicated payload
bits, then restoring the whole prefix in order. -/
inductive PrefixPhase
  | entry | saveDigit | countDigit | delimiter | nextBit | readBit | saveBit (bit : Bool)
  | restore | put (bit : Bool) | done | reject
  deriving DecidableEq, Fintype

/-- Length-independent stack instructions for the first field. A missing
delimiter or a truncated table sends control to rejection. -/
def prefixCode : StackCode InputPort PrefixPhase
  | .entry => .pop .input fun b => b.elim .reject fun digit => if digit then .saveDigit else .delimiter
  | .saveDigit => .push .tmp true .countDigit
  | .countDigit => .push .count true .entry
  | .delimiter => .push .tmp false .nextBit
  | .nextBit => .pop .count fun marker => marker.elim .restore fun _ => .readBit
  | .readBit => .pop .input fun b => b.elim .reject .saveBit
  | .saveBit bit => .push .tmp bit .nextBit
  | .restore => .pop .tmp fun b => b.elim .done .put
  | .put bit => .push .prefix bit .restore
  | .done => .halt true
  | .reject => .halt false

private def workStacks (base : Stacks InputPort) (bits tmp count result : List Bool) : Stacks InputPort
  | .input => bits
  | .tmp => tmp
  | .count => count
  | .prefix => result
  | k => base k

private theorem update_input (base : Stacks InputPort) (bits tmp count result new : List Bool) :
    Function.update (workStacks base bits tmp count result) .input new =
      workStacks base new tmp count result := by
  funext i
  cases i <;> simp [workStacks]

private theorem update_tmp (base : Stacks InputPort) (bits tmp count result new : List Bool) :
    Function.update (workStacks base bits tmp count result) .tmp new =
      workStacks base bits new count result := by
  funext i
  cases i <;> simp [workStacks]

private theorem update_count (base : Stacks InputPort) (bits tmp count result new : List Bool) :
    Function.update (workStacks base bits tmp count result) .count new =
      workStacks base bits tmp new result := by
  funext i
  cases i <;> simp [workStacks]

private theorem update_result (base : Stacks InputPort) (bits tmp count result new : List Bool) :
    Function.update (workStacks base bits tmp count result) .prefix new =
      workStacks base bits tmp count new := by
  funext i
  cases i <;> simp [workStacks]

local macro "prefix_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [workStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none, ↓reduceIte, Bool.false_eq_true,
    update_input, update_tmp, update_count, update_result])

private theorem digits_runs (base : Stacks InputPort) (n : ℕ) (rest tmp count result : List Bool) :
    StackRuns prefixCode (3*n+2) .entry
      (workStacks base (List.replicate n true ++ false :: rest) tmp count result)
      .nextBit (workStacks base rest (false :: (List.replicate n true ++ tmp))
        (List.replicate n true ++ count) result) := by
  induction n generalizing tmp count with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.mul_zero, Nat.zero_add]
    prefix_step
    prefix_step
    exact .nil ..
  | succ n ih =>
    rw [show 3*(n+1)+2 = (3*n+2)+1+1+1 by omega]
    rw [List.replicate_succ, List.cons_append]
    prefix_step
    prefix_step
    prefix_step
    have hrep : true :: List.replicate n true = List.replicate n true ++ [true] := by
      rw [← List.replicate_succ, List.replicate_succ']
    simpa only [hrep, List.append_assoc, List.singleton_append] using ih (true :: tmp) (true :: count)

private theorem payload_runs (base : Stacks InputPort) (t rest tmp result : List Bool) :
    StackRuns prefixCode (3*t.length+1) .nextBit
      (workStacks base (t ++ rest) tmp (List.replicate t.length true) result)
      .restore (workStacks base rest (t.reverse ++ tmp) [] result) := by
  induction t generalizing tmp with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append, List.replicate_zero, Nat.mul_zero,
      Nat.zero_add]
    prefix_step
    exact .nil ..
  | cons b t ih =>
    simp only [List.length_cons, List.cons_append, List.replicate_succ, List.reverse_cons,
      List.append_assoc]
    rw [show 3*(t.length+1)+1 = (3*t.length+1)+1+1+1 by omega]
    prefix_step
    prefix_step
    prefix_step
    exact ih (b :: tmp)

private theorem restore_runs (base : Stacks InputPort) (rest tmp result : List Bool) :
    StackRuns prefixCode (2*tmp.length+1) .restore (workStacks base rest tmp [] result)
      .done (workStacks base rest [] [] (tmp.reverse ++ result)) := by
  induction tmp generalizing result with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.mul_zero, Nat.zero_add]
    prefix_step
    exact .nil ..
  | cons b tmp ih =>
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [show 2*(tmp.length+1)+1 = (2*tmp.length+1)+1+1 by omega]
    prefix_step
    prefix_step
    exact ih (b :: result)

/-- The machine consumes precisely the self-delimiting table prefix. It leaves
the suffix at the input head, restores both scratch stacks and preserves the
values of every other port. The run length depends only on the table length. -/
theorem prefix_runs (s : Stacks InputPort) (t suffix : List Bool)
    (hin : s .input = (UniversalMachine.unary t.length ++ t) ++ suffix)
    (ht : s .tmp = []) (hc : s .count = []) (hp : s .prefix = []) :
    StackRuns prefixCode (10*t.length+6) .entry s .done
      (Function.update (Function.update s .input suffix) .prefix (UniversalMachine.unary t.length ++ t)) := by
  let digits := List.replicate t.length true
  have h₁ := digits_runs s t.length (t ++ suffix) [] [] []
  have h₂ := payload_runs s t suffix (false :: digits) []
  have h₃ := restore_runs s suffix (t.reverse ++ false :: digits) []
  simp only [List.append_nil] at h₁ h₃
  have h := (h₁.trans h₂).trans h₃
  have hs : workStacks s (digits ++ false :: (t ++ suffix)) [] [] [] = s := by
    funext i
    cases i <;> simp [workStacks, hin, ht, hc, hp, UniversalMachine.unary, digits, List.append_assoc]
  have he : workStacks s suffix [] [] (t.reverse ++ false :: digits).reverse =
      Function.update (Function.update s .input suffix) .prefix (UniversalMachine.unary t.length ++ t) := by
    funext i
    cases i <;> simp [workStacks, ht, hc, UniversalMachine.unary, digits]
  rw [hs, he] at h
  convert h using 1
  simp [digits]
  omega

end RAMTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputLength
section
/-!
# Reading the complete input length before parsing the site fields

The size stack acquires one unary mark per input bit, including program-prefix
bits and padding. The control saves each popped bit on a temporary stack and
then transfers the bits back, restoring the original input in head-first order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- States of the length pass that saves every input bit, counts it with a unary mark, and
restores the input. -/
inductive LengthPhase where
  | scan
  | save (bit : Bool)
  | mark
  | restore
  | put (bit : Bool)
  | done
  deriving DecidableEq, Fintype

/-- A fixed control, independent of the length and contents of the physical input. -/
def lengthCode : StackCode InputPort LengthPhase
  | .scan => .pop .input (fun b ↦ b.elim .restore .save)
  | .save b => .push .tmp b .mark
  | .mark => .push .size true .scan
  | .restore => .pop .tmp (fun b ↦ b.elim .done .put)
  | .put b => .push .input b .restore
  | .done => .halt true

private def lengthStore (base : Stacks InputPort) (input tmp size : List Bool) : Stacks InputPort
  | .input => input
  | .tmp => tmp
  | .size => size
  | k => base k

private theorem write_input (s : Stacks InputPort) (x t n v : List Bool) :
    Function.update (lengthStore s x t n) .input v = lengthStore s v t n := by
  funext k
  cases k <;> simp [lengthStore, Function.update]

private theorem write_tmp (s : Stacks InputPort) (x t n v : List Bool) :
    Function.update (lengthStore s x t n) .tmp v = lengthStore s x v n := by
  funext k
  cases k <;> simp [lengthStore, Function.update]

private theorem write_size (s : Stacks InputPort) (x t n v : List Bool) :
    Function.update (lengthStore s x t n) .size v = lengthStore s x t v := by
  funext k
  cases k <;> simp [lengthStore, Function.update]

local macro "length_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [write_input, write_tmp, write_size, lengthStore, List.head?_cons, List.tail_cons,
    List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])

private theorem scan_length (s : Stacks InputPort) (x t n : List Bool) :
    StackRuns lengthCode (3 * x.length + 1) .scan (lengthStore s x t n) .restore
      (lengthStore s [] (x.reverse ++ t) (List.replicate x.length true ++ n)) := by
  induction x generalizing t n with
  | nil => length_step; exact .nil ..
  | cons b x ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.replicate_succ']
    length_step
    length_step
    length_step
    exact ih (b :: t) (true :: n)

private theorem restore_input (s : Stacks InputPort) (x t n : List Bool) :
    StackRuns lengthCode (2 * t.length + 1) .restore (lengthStore s x t n) .done
      (lengthStore s (t.reverse ++ x) [] n) := by
  induction t generalizing x with
  | nil => length_step; exact .nil ..
  | cons b t ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    length_step
    length_step
    exact ih (b :: x)

/-- Exactly five stack instructions per input bit and two end tests. With an
empty size stack the output is the unary input length. Every other stack,
including the complete input, agrees with its value on entry. -/
theorem length_runs (s : Stacks InputPort) (ht : s .tmp = []) :
    StackRuns lengthCode (5 * (s .input).length + 2) .scan s .done
      (Function.update s .size (List.replicate (s .input).length true ++ s .size)) := by
  let x := s .input
  let n := List.replicate x.length true ++ s .size
  have hscan := scan_length s x [] (s .size)
  have hrestore := restore_input s [] x.reverse n
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at hscan hrestore
  have hstart : lengthStore s x [] (s .size) = s := by
    funext k
    cases k <;> simp [lengthStore, x, ht]
  have hdone : lengthStore s x [] n = Function.update s .size n := by
    funext k
    cases k <;> simp [lengthStore, Function.update, x, ht]
  have h := hscan.trans hrestore
  rw [hstart, hdone, show 3 * x.length + 1 + (2 * x.length + 1) = 5 * x.length + 2 by omega] at h
  exact h

end RAMTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputRoutines
section
/-! # Callable length and prefix passes of the physical input reader -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

/-- Callable length-measuring pass from scan entry to its successful return. -/
def lengthRoutine := Routine.ofCode lengthCode .scan .done
/-- Callable self-delimiting prefix reader from entry to its successful return. -/
def prefixRoutine := Routine.ofCode prefixCode .entry .done

theorem lengthRoutine_runs (s : Stacks InputPort) (ht : s .tmp = []) :
    lengthRoutine.Runs (5*(s .input).length+2) s
      (Function.update s .size (List.replicate (s .input).length true ++ s .size)) :=
  Routine.runs_ofCode (by decide) rfl (length_runs s ht)

theorem prefixRoutine_runs (s : Stacks InputPort) (t suffix : List Bool)
    (hin : s .input = (UniversalMachine.unary t.length ++ t) ++ suffix)
    (ht : s .tmp = []) (hc : s .count = []) (hp : s .prefix = []) :
    prefixRoutine.Runs (10*t.length+6) s
      (Function.update (Function.update s .input suffix) .prefix (UniversalMachine.unary t.length ++ t)) :=
  Routine.runs_ofCode (by decide) rfl (prefix_runs s t suffix hin ht hc hp)

end RAMTape.InputReader

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMMessageBounds
section
/-!
# Word bounds throughout the distributed RAM sort

Every comparator copies one of its two input records. Thus a pointwise
predicate of the input is preserved both by the pre-comparison blocks sent
between sites and by the last records sent on successor links. Applying this
to the canonical record wires proves representability of all these messages.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*} [LinearOrder α] {h d : ℕ} {P : α → Prop}

private theorem comparatorLayer_preserves (j : ℕ) (direction : ℕ → Bool)
    {x : ℕ → α} (hx : ∀ i, P (x i)) (i : ℕ) : P (comparatorLayer j direction x i) := by
  simp only [comparatorLayer, lower, upper, min_def, max_def]
  split <;> split <;> split <;> exact hx _

private theorem runStrides_preserves (k : ℕ) (direction : ℕ → Bool)
    {x : ℕ → α} (hx : ∀ i, P (x i)) : ∀ i, P (runStrides k direction x i) := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (comparatorLayer_preserves _ _ hx)

theorem runPhases_preserves (a : ℕ) {x : ℕ → α} (hx : ∀ i, P (x i)) :
    ∀ i, P (runPhases a x i) := by
  induction a with
  | zero => exact hx
  | succ a ih => exact runStrides_preserves _ _ ih

private theorem actual_stage_preserves (ss : List (Stage (h + d))) (hn : ss.Nodup)
    {x : ℕ → α} (hx : ∀ i, P (x i)) (f : ∀ s ∈ ss, Sends h d s α)
    (hf : fieldsOfStages ss hn f = actual ss x) :
    ∀ s hs hc v i, P (f s hs hc v i) := by
  induction ss generalizing x with
  | nil => intro s hs; exact False.elim (List.not_mem_nil hs)
  | cons s ss ih =>
    have hhead : f s (List.mem_cons_self ..) = fun _ v ↦ block h v.val x :=
      congrArg Prod.fst hf
    let tail := fun (t : Stage (h + d)) (ht : t ∈ ss) ↦ f t (List.mem_cons_of_mem s ht)
    have htail : fieldsOfStages ss (List.nodup_cons.mp hn).2 tail =
        actual ss (comparatorLayer s.stride (phaseDirection s.phase) x) := congrArg Prod.snd hf
    intro t ht hc v i
    rcases List.mem_cons.mp ht with rfl | hm
    · rw [hhead]
      exact hx _
    · exact ih _ (comparatorLayer_preserves _ _ hx) tail htail t hm hc v i

/-- Every physical sort send is a pre-comparison block whose records retain
any pointwise property shared by all input records. -/
theorem actual_sortSends_preserves (h d : ℕ) {x : ℕ → α} (hx : ∀ i, P (x i))
    (l : RAMLayout.Layer d) (v : Fin (2 ^ d)) (i : Fin (2 ^ h)) :
    P ((physicalFieldsEquiv h d α).symm (actual (phases (h+d) (h+d) le_rfl) x) l v i) := by
  let ss := phases (h+d) (h+d) le_rfl
  let sent := (physicalFieldsEquiv h d α).symm (actual ss x)
  let f := fun (s : Stage (h+d)) (_ : s ∈ ss) (hc : h ≤ s.stride) ↦
    sent ((crossStageEquiv h d).symm ⟨s, hc⟩)
  have hf : fieldsOfStages ss (phases_nodup le_rfl) f = actual ss x :=
    (physicalFieldsEquiv h d α).apply_symm_apply _
  let t := crossStageEquiv h d l
  have ht := actual_stage_preserves ss _ hx f hf t.val (mem_fullPhases _) t.property v i
  change P (sent ((crossStageEquiv h d).symm t) v i) at ht
  simpa only [t, Equiv.symm_apply_apply] using ht

end RAMSort

namespace BurstRAM

open RAMMemory RAMSort

variable {w h d e : ℕ}

/-- Every present record in a sorting message or last-record message has address and timestamp
fields representable at the word width. -/
def MemoryMessages.FitsWord (m : MemoryMessages h d w) : Prop :=
  (∀ l v i t, t ∈ (m.sortSends l v i).record → RecordFitsWord t) ∧
    (∀ j t, t ∈ m.lastRecords j → RecordFitsWord t)

theorem recordWires_fitsWord (header : ℕ → Word w) {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e) (hword : 2^d * 2^e < 2^w) :
    ∀ i t, t ∈ (recordWires header d e rs i).record → RecordFitsWord t := by
  let slots := (canonicalRecordBlocks header (2^d) (2^e) rs).flatten
  intro i t ht
  change (slots[i]?).getD none = some t at ht
  by_cases hi : i < slots.length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some] at ht
    exact canonicalRecordBlocks_fitsWord header (Nat.two_pow_pos e) hcap hword
      (ht ▸ List.getElem_mem hi)
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt hi)] at ht

/-- For an execution within the cost cap, every occupied record sent by a
sort stage or a predecessor fits in the three address and timestamp words. -/
theorem actualMemoryMessages_fitsWord (header : ℕ → Word w) {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e) (hword : 2^d * 2^e < 2^w) :
    (actualMemoryMessages (2+e) d (recordWires header d e rs)).FitsWord := by
  let x := recordWires header d e rs
  let P := fun a : OrderedSlot (Word w) ↦ ∀ t ∈ a.record, RecordFitsWord t
  have hx : ∀ i, P (x i) := recordWires_fitsWord header hcap hword
  constructor
  · intro l v i
    exact actual_sortSends_preserves _ _ hx l v i
  · intro j
    exact runPhases_preserves _ hx _

end BurstRAM

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.TallyConstants
section


/-! # Constant writes and clearing for packaged tally programs -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally.Program

variable {K : Type} [DecidableEq K]

/-- Adds the fixed constant to one unary register in one push per mark followed by a return. -/
@[simps eval work ready]
def addConst (k : K) (a : ℕ) : Program K where
  Q := Fin (a+1)
  code := addConstant k a
  eval s := Function.update s k (s k+a)
  work _ := a+1
  ready _ := True
  spec s _ := addConstant_runs k a s

/-- Empties one unary register in twice its initial value plus one stack instructions. -/
@[simps eval work ready]
def clear (k : K) : Program K where
  Q := _
  code := Tally.clear k
  eval s := Function.update s k 0
  work s := 2*s k+1
  ready _ := True
  spec s _ := clear_runs k s

end RAMTape.Tally.Program

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMBitTranscript
section


/-!
# Parsimonious transcripts over individual shared bits

Lemma 10.1 sums over bits on existing links. Each site parses its received
fields, checks its outgoing fields for canonical encoding, and validates its
local call reports. All accepted typed messages are representable, so replacing
whole messages by their individual shared bits preserves the path count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory RAMLayout RAMSerialization

variable {d e w : ℕ} {C : Type*}

/-- An assignment of one Boolean to every sending endpoint of an existing transcript link. -/
abbrev RawAssignment (d e w : ℕ) := SharedBit d (2 ^ e) w → Bool

/-- The sorting proof numbers each site block by its logarithmic length. -/
def recordPosition (e : ℕ) : Fin (2 ^ (2 + e)) ≃ Fin (4 * 2 ^ e) :=
  finCongr (by rw [pow_add]; rfl)

/-- Word-bounded messages with exactly the fields present in the bit layout. -/
abbrev PackedMessages (d e w : ℕ) :=
  (Fin (2 ^ d - 1) → Successor w (2 ^ d * 2 ^ e)) ×
    (Layer d → Fin (2 ^ d) → Fin (4 * 2 ^ e) → Option (WordRecord w))

/-- Convert packed successor words and sorting blocks to chain and memory messages, widening
each present record and retaining its position. -/
def unpackMessages (p : PackedMessages d e w) : Messages d e w where
  chain i := ⟨(p.1 i).cost.val, (p.1 i).state⟩
  memory := ⟨fun l v j ↦ ⟨(p.2 l v (recordPosition e j)).map WordRecord.record⟩,
    fun i ↦ (p.1 i).lastRecord.map WordRecord.record⟩

/-- Each successor cost fits the total site budget, and every record carried by the sorting and
successor links fits the chosen word width. -/
def Messages.FitsWord (m : Messages d e w) : Prop :=
  (∀ j, (m.chain j).cost ≤ 2 ^ d * 2 ^ e) ∧ m.memory.FitsWord

/-- Pack bounded chain costs, states, last records and sorting blocks into the fixed successor
and sorting message formats. -/
def packMessages (m : Messages d e w) (h : m.FitsWord) : PackedMessages d e w :=
  (fun i ↦ ⟨(m.chain i).state, ⟨(m.chain i).cost, Nat.lt_succ_of_le (h.1 i)⟩,
    narrowSlot (m.memory.lastRecords i) (h.2.2 i)⟩,
    fun l v j ↦ narrowSlot (m.memory.sortSends l v ((recordPosition e).symm j)).record (h.2.1 l v _))

theorem unpack_pack (m : Messages d e w) (h : m.FitsWord) :
    unpackMessages (packMessages m h) = m := by
  apply Messages.ext
  · rfl
  · apply MemoryMessages.ext
    · funext l v j
      apply congrArg OrderedSlot.mk
      simp [packMessages]
    · funext j
      exact widen_narrowSlot _ _

private theorem narrow_widen (r : Option (WordRecord w)) (h) :
    narrowSlot (r.map WordRecord.record) h = r := by
  cases r with
  | none => rfl
  | some r => cases r; rfl

theorem pack_unpack (p : PackedMessages d e w) (h) :
    packMessages (unpackMessages p) h = p := by
  apply Prod.ext
  · funext i
    change Successor.mk (p.1 i).state (p.1 i).cost _ = p.1 i
    rw [show narrowSlot ((unpackMessages p).memory.lastRecords i) (h.2.2 i) =
      (p.1 i).lastRecord from narrow_widen _ _]
  · funext l v j
    simp [packMessages, unpackMessages, narrow_widen]

theorem validators_fitWord (P : Program w C) (fuel : ℕ) (initial : Word w) (header : ℕ → Word w)
    {m : Messages d e w} {reports : Fin (2 ^ d) → List (Report w)} (hword : 2 ^ d * 2 ^ e < 2 ^ w)
    (h : ∀ v, Validator P fuel initial header m v (reports v)) : m.FitsWord := by
  obtain ⟨hs, hm, _⟩ := (validators_iff ..).mp h
  exact ⟨sitesPass_wire_cost hs, hm ▸ actualMemoryMessages_fitsWord header
    (successor_sound (Nat.two_pow_pos d) hs).2.2.1 hword⟩

/-- Encode each outgoing message independently. -/
def messageBits (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) (p : PackedMessages d e w) :
    SendArrays d (2 ^ e) w :=
  (fun i ↦ (successorFormat hw hc).encode (p.1 i),
    fun l v ↦ (blockFormat (2 ^ e) hw).encode (p.2 l v))

/-- Parsing uses the fixed length of each field. Malformed patterns have a
candidate parse but fail the sender's canonicality check below. -/
def parseMessages (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) (b : SendArrays d (2 ^ e) w) :
    PackedMessages d e w :=
  (fun i ↦ (successorFormat hw hc).parse ((arrayBits 8 w).symm (b.1 i)),
    fun l v ↦ (blockFormat (2 ^ e) hw).parse ((arrayBits _ w).symm (b.2 l v)))

@[simp] theorem parse_messageBits (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w)
    (p : PackedMessages d e w) : parseMessages hw hc (messageBits hw hc p) = p := by
  simp [parseMessages, messageBits, Format.encode, Format.parse_words]

/-- One successor-send check when that edge exists, and one send check for
each cross-site layer. Both sides inspect only the fields at the specified site. -/
def OutgoingOK (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) (b : SendArrays d (2 ^ e) w)
    (v : Fin (2 ^ d)) : Prop :=
  let a := messageBits hw hc (parseMessages hw hc b)
  (if h : v.val + 1 < 2 ^ d then
    b.1 ⟨v.val, by omega⟩ = a.1 ⟨v.val, by omega⟩ else True) ∧ ∀ l, b.2 l v = a.2 l v

theorem outgoingOK_iff (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) (b : SendArrays d (2 ^ e) w) :
    (∀ v, OutgoingOK hw hc b v) ↔ b = messageBits hw hc (parseMessages hw hc b) := by
  constructor
  · intro h
    apply Prod.ext
    · funext j
      have hj := j.isLt
      let v : Fin (2 ^ d) := ⟨j.val, by omega⟩
      have he := (h v).1
      simpa [v, show j.val + 1 < 2 ^ d by omega] using he
    · funext l v
      exact (h v).2 l
  · intro h v
    unfold OutgoingOK
    constructor
    · split
      · exact congrFun (congrArg Prod.fst h) _
      · trivial
    · intro l
      exact congrFun (congrFun (congrArg Prod.snd h) l) v

/-- Check the incoming predecessor field when present and the incoming
sorting blocks at their XOR partners. These checks reject malformed receives
even when evaluating a single site on an arbitrary incident bit pattern. -/
def IncomingOK (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) (b : SendArrays d (2 ^ e) w)
    (v : Fin (2 ^ d)) : Prop :=
  let a := messageBits hw hc (parseMessages hw hc b)
  (if h : 0 < v.val then
    b.1 ⟨v.val - 1, by have := v.isLt; omega⟩ = a.1 ⟨v.val - 1, by have := v.isLt; omega⟩
   else True) ∧ ∀ l, b.2 l (l.partner v) = a.2 l (l.partner v)

theorem incomingOK_messageBits (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w)
    (p : PackedMessages d e w) (v : Fin (2 ^ d)) : IncomingOK hw hc (messageBits hw hc p) v := by
  simp [IncomingOK]

/-- The site validator applied to raw link bits. Missing end fields carry
zero by construction of the layout, and genuine fields use their unique source. -/
def BitValidator (P : Program w C) (fuel : ℕ) (initial : Word w) (header : ℕ → Word w)
    (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) (bits : RawAssignment d e w)
    (v : Fin (2 ^ d)) (rs : List (Report w)) : Prop :=
  let arrays := sendArraysEquiv d (2 ^ e) w bits
  (OutgoingOK hw hc arrays v ∧ IncomingOK hw hc arrays v) ∧
    Validator P fuel initial header (unpackMessages (parseMessages hw hc arrays)) v rs

/-- Shared-bit assignments together with a list of local call reports at each site, subject to
every site's bit validator. -/
abbrev BitJointPaths (P : Program w C) (fuel : ℕ) (initial : Word w) (header : ℕ → Word w)
    (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) :=
  {t : RawAssignment d e w × (Fin (2 ^ d) → List (Report w)) //
    ∀ v, BitValidator P fuel initial header hw hc t.1 v (t.2 v)}

/-- The exact bijection between accepted joint transcripts in their typed and
bit-level forms. In particular padding and clamped fields add no choices. -/
def jointBitEquiv (P : Program w C) (fuel : ℕ) (initial : Word w) (header : ℕ → Word w)
    (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) :
    TypedJointPaths P fuel initial header d e ≃ BitJointPaths P fuel initial header hw hc where
  toFun t :=
    let h := validators_fitWord P fuel initial header hc t.property
    let a := messageBits hw hc (packMessages t.val.1 h)
    ⟨⟨(sendArraysEquiv d (2 ^ e) w).symm a, t.val.2⟩, by
      intro v
      simp only [BitValidator, Equiv.apply_symm_apply, a, parse_messageBits, unpack_pack]
      exact ⟨⟨(outgoingOK_iff ..).mpr (by simp) v, incomingOK_messageBits ..⟩, t.property v⟩⟩
  invFun t := ⟨⟨unpackMessages (parseMessages hw hc (sendArraysEquiv d (2 ^ e) w t.val.1)),
    t.val.2⟩, fun v ↦ (t.property v).2⟩
  left_inv t := by
    apply Subtype.ext
    apply Prod.ext
    · simp [unpack_pack]
    · rfl
  right_inv t := by
    apply Subtype.ext
    apply Prod.ext
    · apply (sendArraysEquiv d (2 ^ e) w).injective
      have hout := (outgoingOK_iff hw hc _).mp (fun v ↦ (t.property v).1.1)
      simpa [pack_unpack] using hout.symm
    · rfl

/-- Lemma 10.1's parsimonious correspondence for the exact shared-bit layout. -/
noncomputable def bitTranscriptEquiv (P : Program w C) (fuel : ℕ) (initial : Word w)
    (header : ℕ → Word w) (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) :
    ActualPaths P fuel initial (initialMemory (2^d) header) (withinCaps (2^d) (2^e)) ≃
      BitJointPaths P fuel initial header hw hc :=
  (transcriptEquiv ..).trans (jointBitEquiv ..)

end BurstRAM

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMTapeInputParametersWidth
section


/-! # Computing the incident-vector width on the validator's actual stacks

The address and bucket registers contain `d` and `H` in unary. The fixed program
forms `w = (d+10)^4`, counts the sorting layers, and writes the entire incident
width of equation (10.1). It returns both input registers and clears its scratch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputWidth

open Tally

/-- Unary counters for the address, bucket, incident width, and intermediate arithmetic in the
layout-width calculation. -/
inductive Port where
  | address | bucket | incident | base | duplicate | square | word | layers
  | blocks | payload | factor | outer | tmp
  deriving DecidableEq

noncomputable instance : Fintype Port := derive_fintype% Port

/-- Start width computation with address width and bucket size on their counters and zero
elsewhere. -/
def initial (d H : ℕ) : State Port
  | .address => d
  | .bucket => H
  | _ => 0

/-- Final width state containing the original address and bucket tallies and the complete
incident-vector width. -/
def result (d H : ℕ) : State Port :=
  Function.update (initial d H) .incident (RAMLayout.width d H ((d+10)^4))

/-- Two squarings of `d+10`. Each multiply reads disjoint input stacks. -/
def wordProgram : Tally.Program Port :=
  (Program.copy .address .base .tmp (by decide) (by decide) (by decide)).seq <|
  (Program.addConst .base 10).seq <|
  (Program.copy .base .duplicate .tmp (by decide) (by decide) (by decide)).seq <|
  (Program.mul .base .duplicate .square .outer .tmp (by decide)).seq <|
  (Program.clear .duplicate).seq <|
  (Program.copy .square .duplicate .tmp (by decide) (by decide) (by decide)).seq <|
  (Program.mul .square .duplicate .word .outer .tmp (by decide)).seq <|
  Program.clear .duplicate

/-- Intermediate tallies for the address width plus ten, its square, and its fourth power,
which gives the word width. -/
def words (d H : ℕ) : State Port
  | .base => d+10
  | .square => (d+10)^2
  | .word => (d+10)^4
  | p => initial d H p

/-- Count `(d+1).choose 2` sorting layers and multiply by bucket and word widths. -/
def payloadProgram : Tally.Program Port :=
  (Program.triangle .address .layers .outer .tmp (by decide) (by decide) (by decide)
    (by decide) (by decide)).seq <|
  (Program.mul .bucket .layers .blocks .outer .tmp (by decide)).seq <|
  Program.mul .word .blocks .payload .outer .tmp (by decide)

/-- Intermediate counts for sorting layers, bucket slots across those layers, and their
word-width product. -/
def payloads (d H : ℕ) : State Port
  | .layers => (d+1).choose 2
  | .blocks => H*(d+1).choose 2
  | .payload => (d+10)^4*(H*(d+1).choose 2)
  | p => words d H p

/-- Add the successor-field width and the sorting-field width into the output register. -/
def countProgram : Tally.Program Port :=
  (Program.addConst .factor 16).seq <|
  (Program.mul .factor .word .incident .outer .tmp (by decide)).seq <|
  (Program.clear .factor).seq <|
  (Program.addConst .factor 40).seq <|
  (Program.mul .factor .payload .incident .outer .tmp (by decide)).seq <|
  Program.clear .factor

/-- State after writing the full incident width while the intermediate geometry tallies are
still present. -/
def counted (d H : ℕ) : State Port :=
  Function.update (payloads d H) .incident (RAMLayout.width d H ((d+10)^4))

/-- Erase the base, square, word, layers, blocks, and payload counters after storing the
incident width. -/
def cleanup : Tally.Program Port :=
  (Program.clear .base).seq <| (Program.clear .square).seq <| (Program.clear .word).seq <|
    (Program.clear .layers).seq <| (Program.clear .blocks).seq <| Program.clear .payload

/-- A single fixed finite control, independent of `d` and `H`. -/
def program : Tally.Program Port := wordProgram.seq (payloadProgram.seq (countProgram.seq cleanup))

private theorem eval_wordProgram (d H : ℕ) : wordProgram.eval (initial d H) = words d H := by
  funext p
  cases p <;> simp (config := { decide := true }) [wordProgram, initial, words] <;> ring

private theorem eval_payloadProgram (d H : ℕ) : payloadProgram.eval (words d H) = payloads d H := by
  funext p
  cases p <;> simp (config := { decide := true }) [payloadProgram, words, initial, payloads]

private theorem eval_countProgram (d H : ℕ) : countProgram.eval (payloads d H) = counted d H := by
  funext p
  cases p <;> simp (config := { decide := true }) [countProgram, counted, payloads, words, initial,
    RAMLayout.width_eq]
  ring

private theorem eval_cleanup (d H : ℕ) : cleanup.eval (counted d H) = result d H := by
  funext p
  cases p <;> simp (config := { decide := true }) [cleanup, result, counted, payloads, words, initial]

theorem eval_program (d H : ℕ) : program.eval (initial d H) = result d H := by
  change cleanup.eval (countProgram.eval (payloadProgram.eval (wordProgram.eval (initial d H)))) = _
  rw [eval_wordProgram, eval_payloadProgram, eval_countProgram, eval_cleanup]

theorem ready_program (d H : ℕ) : program.ready (initial d H) := by
  simp only [program, Program.seq_ready, eval_wordProgram, eval_payloadProgram, eval_countProgram]
  simp (config := { decide := true }) [wordProgram, payloadProgram, countProgram, cleanup,
    initial, words, payloads]

/-- The subroutines' exact instruction counts add across the four stages. -/
theorem work_program (d H : ℕ) : program.work (initial d H) =
    wordProgram.work (initial d H) + (payloadProgram.work (words d H) +
      (countProgram.work (payloads d H) + cleanup.work (counted d H))) := by
  simp only [program, Program.seq_work, eval_wordProgram, eval_payloadProgram, eval_countProgram]

theorem runs (d H : ℕ) : program.code.Runs (program.work (initial d H))
    (encode (initial d H)) (encode (result d H)) :=
  eval_program d H ▸ program.spec (initial d H) (ready_program d H)

end RAMTape.InputWidth

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0098x0
section


-- SOURCE OAI.Computability.VPVNP.ParseHistogram
section
/-!
# Production histograms for ordered grammar parses

In §§8.1 and 9.3 of *VP and VNP differ over every field*, each occurrence of a production
adds one to its label's exponent. The paired-word coefficient counts an ordered tree
together with a bijection from its leaves to the positions of the queried word.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open MvPolynomial

variable {V H : Type*} {n m : ℕ}

/-- The exponent of each terminal or binary production label in a given ordered parse. -/
noncomputable def histogram (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    GrammarLabel V H n →₀ ℕ :=
  match d, p with
  | ⟨0, _⟩, .leaf v => Finsupp.single (.inl (h, v)) 1
  | ⟨k + 1, hk⟩, .node b i j left right =>
    Finsupp.single (.inr ⟨⟨k + 1, hk⟩, h, b, i, j⟩) 1 +
      histogram (leftDegree ⟨k + 1, hk⟩ b) i left +
      histogram (rightDegree ⟨k + 1, hk⟩ b) j right
termination_by d.val
decreasing_by
  all_goals first | exact leftDegree_lt _ _ | exact rightDegree_lt _ _

/-- Every occurrence contributes its own label, and multiplication adds the occurrences. -/
theorem universalGrammar_weight_eq_histogram (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    (universalGrammar V H n).weight d h p = monomial (histogram d h p) (1 : ℤ) := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      cases p with
      | leaf v =>
        rw [histogram, weight_leaf]
        rfl
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k + 1, hk⟩
        rw [histogram, weight_node,
          ih (leftDegree d b) (leftDegree_lt d b) i l,
          ih (rightDegree d b) (rightDegree_lt d b) j r]
        simp [universalGrammar, X, d]

/-- A parse with `d.val + 1` leaves uses `d.val` internal labels and one terminal label per leaf. -/
theorem histogram_degree (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    (histogram d h p).degree = 2 * d.val + 1 := by
  classical
  have hom := universalGrammar_weight_isHomogeneous d h p
  rw [universalGrammar_weight_eq_histogram] at hom
  apply (hom.degree_eq_sum_deg_support (s := histogram d h p) ?_).symm
  simp

theorem histogram_sum [Fintype V] [Fintype H] (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    ∑ label, histogram d h p label = 2 * d.val + 1 := by
  rw [← Finsupp.degree_eq_sum, histogram_degree]

/-- One of the choices counted in the coefficient query, retaining the ordered tree
and its bijective assignment to the paired bit positions. -/
abbrev ParseChoice (H : Type*) (d : Fin n) (x : Fin m → Bool) :=
  Σ p : OrderedParse (Fin m × Bool) H d.val, LeafBijection p.leaves (fun i => (i, x i))

/-- The query polynomial `Bₓ` is the integer sum of the histogram monomials of its parses. -/
theorem labelQuery_eq_sum_histogram [Fintype H] (d : Fin n) (h : H) (x : Fin m → Bool) :
    labelQuery d h x = ∑ a : ParseChoice H d x, monomial (histogram d h a.1) 1 := by
  rw [labelQuery, coeff_eval_paired_bijections, Fintype.sum_sigma]
  simp_rw [universalGrammar_weight_eq_histogram]

end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedCounterPreorder
section
/-!
# Preorder choices for the coefficient counter

A terminal choice names its input position. The terminal bit comes from that
position in the assembled word. A binary choice gives the ordered child states
and their split. Its legal range depends on the pending subtree's degree.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedCounter

open ParseGrammar

variable {n m : ℕ} {H : Type*}

/-- Branch data at one pending node. The stack determines the required constructor. -/
inductive Token (m : ℕ) (H : Type*) where
  | terminal (position : Fin m)
  | binary (split : ℕ) (leftState rightState : H)
  deriving DecidableEq

/-- Serialize an ordered parse by visiting the parent before either child. -/
def preorder {d : ℕ} : OrderedParse (Fin m × Bool) H d → List (Token m H)
  | .leaf v => [.terminal v.1]
  | .node b i j left right => .binary b.val i j :: (preorder left ++ preorder right)

@[simp] theorem length_preorder {d : ℕ} (p : OrderedParse (Fin m × Bool) H d) :
    (preorder p).length = 2 * d + 1 := by
  induction p with
  | leaf => rfl
  | node b _ _ _ _ hl hr =>
    simp [preorder, hl, hr]
    have := b.isLt
    omega

/-- Every terminal of the parse reads the bit in its specified position. -/
def Agrees (x : Fin m → Bool) {d : ℕ} (p : OrderedParse (Fin m × Bool) H d) : Prop :=
  ∀ v ∈ p.leaves, v.2 = x v.1

@[simp] theorem agrees_leaf (x : Fin m → Bool) (v : Fin m × Bool) :
    Agrees x (OrderedParse.leaf (H := H) v) ↔ v.2 = x v.1 := by
  simp [Agrees, OrderedParse.leaves]

@[simp] theorem agrees_node (x : Fin m → Bool) {d : ℕ} (b : Fin (d + 1)) (i j : H)
    (left : OrderedParse (Fin m × Bool) H b.val) (right : OrderedParse (Fin m × Bool) H (d - b.val)) :
    Agrees x (.node b i j left right) ↔ Agrees x left ∧ Agrees x right := by
  simp [Agrees, OrderedParse.leaves, or_imp, forall_and]

/-- Decode one tree and return the unconsumed choices. -/
def readTree (x : Fin m → Bool) : (d : ℕ) → List (Token m H) →
    Option (OrderedParse (Fin m × Bool) H d × List (Token m H))
  | 0, .terminal j :: more => some (.leaf (j, x j), more)
  | k + 1, .binary b i j :: more => do
    if hb : b < k + 1 then
      let (left, rest) ← readTree x b more
      let (right, tail) ← readTree x (k - b) rest
      return (.node ⟨b, hb⟩ i j left right, tail)
    else none
  | _, _ => none
termination_by d _ => d
decreasing_by all_goals omega

theorem readTree_preorder (x : Fin m → Bool) {d : ℕ} (p : OrderedParse (Fin m × Bool) H d)
    (hp : Agrees x p) (tail : List (Token m H)) :
    readTree x d (preorder p ++ tail) = some (p, tail) := by
  induction p generalizing tail with
  | leaf v =>
    rw [agrees_leaf] at hp
    obtain ⟨j, v⟩ := v
    change v = x j at hp
    subst v
    simp [preorder, readTree]
  | node b i j left right hl hr =>
    obtain ⟨hl', hr'⟩ := (agrees_node ..).mp hp
    simp [preorder, List.append_assoc, readTree, b.isLt, hl hl', hr hr']

theorem readTree_sound (x : Fin m → Bool) (d : ℕ) (ts : List (Token m H))
    (p : OrderedParse (Fin m × Bool) H d) (tail : List (Token m H))
    (hr : readTree x d ts = some (p, tail)) :
    Agrees x p ∧ ts = preorder p ++ tail := by
  induction d using Nat.strong_induction_on generalizing ts tail with
  | ind d ih =>
    cases d with
    | zero =>
      cases ts with
      | nil => simp [readTree] at hr
      | cons t more =>
        cases t with
        | binary => simp [readTree] at hr
        | terminal j =>
          simp [readTree] at hr
          obtain ⟨rfl, rfl⟩ := hr
          simp [preorder]
    | succ k =>
      cases ts with
      | nil => simp [readTree] at hr
      | cons t more =>
        cases t with
        | terminal => simp [readTree] at hr
        | binary b i j =>
          by_cases hb : b < k + 1
          · cases hl : readTree x b more with
            | none => simp [readTree, hb, hl] at hr
            | some l =>
              obtain ⟨left, rest⟩ := l
              cases hright : readTree x (k - b) rest with
              | none => simp [readTree, hb, hl, hright] at hr
              | some r =>
                obtain ⟨right, endBits⟩ := r
                simp [readTree, hb, hl, hright] at hr
                obtain ⟨rfl, rfl⟩ := hr
                obtain ⟨h₁, e₁⟩ := ih b hb more left rest hl
                obtain ⟨h₂, e₂⟩ := ih (k - b) (by omega) rest right endBits hright
                simp [h₁, h₂, preorder, e₁, e₂, List.append_assoc]
          · simp [readTree, hb] at hr

/-- Leaf locations encountered by the mark array, in visitation order. -/
def positions (ts : List (Token m H)) : List (Fin m) :=
  ts.filterMap fun
    | .terminal j => some j
    | .binary .. => none

@[simp] theorem positions_preorder {d : ℕ} (p : OrderedParse (Fin m × Bool) H d) :
    positions (preorder p) = p.leaves.map Prod.fst := by
  induction p with
  | leaf => rfl
  | node b i j l r hl hr =>
    simpa [positions, preorder, OrderedParse.leaves, List.filterMap_append] using
      congrArg₂ List.append hl hr

theorem agrees_of_bijection (x : Fin m → Bool) {d : ℕ} (p : OrderedParse (Fin m × Bool) H d)
    (e : LeafBijection p.leaves (fun j => (j, x j))) : Agrees x p := by
  intro v hv
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
  rw [e.property i]

theorem marks_of_bijection {d : ℕ} (p : OrderedParse (Fin m × Bool) H d)
    (x : Fin m → Bool) (e : LeafBijection p.leaves (fun j => (j, x j))) :
    (positions (preorder p)).Nodup := by
  rw [positions_preorder, List.nodup_iff_injective_getElem]
  intro i j he
  let i' : Fin p.leaves.length := ⟨i.val, by simpa using i.isLt⟩
  let j' : Fin p.leaves.length := ⟨j.val, by simpa using j.isLt⟩
  have he' : e.val i' = e.val j' := by
    have hx := congrArg Prod.fst (e.property i')
    have hy := congrArg Prod.fst (e.property j')
    refine hx.symm.trans ((Eq.trans ?_ hy))
    simpa [i', j', List.get_eq_getElem] using he
  exact Fin.ext (congrArg (fun a : Fin p.leaves.length => a.val) (e.val.injective he'))

noncomputable def bijectionOfMarks {d : ℕ} (hsize : d + 1 = m)
    (p : OrderedParse (Fin m × Bool) H d) (x : Fin m → Bool) (ha : Agrees x p)
    (hn : (positions (preorder p)).Nodup) : LeafBijection p.leaves (fun j => (j, x j)) := by
  let loc (i : Fin p.leaves.length) := (p.leaves.get i).1
  have hb : Function.Bijective loc := by
    apply (Fintype.bijective_iff_injective_and_card loc).2
    refine ⟨?_, by simp [hsize]⟩
    rw [positions_preorder, List.nodup_iff_injective_getElem] at hn
    intro i j hij
    apply Fin.ext
    let i' : Fin (p.leaves.map Prod.fst).length := ⟨i.val, by simpa using i.isLt⟩
    let j' : Fin (p.leaves.map Prod.fst).length := ⟨j.val, by simpa using j.isLt⟩
    exact congrArg (fun a : Fin (p.leaves.map Prod.fst).length => a.val) (@hn i' j' (by simpa [loc, i', j', List.get_eq_getElem] using hij))
  refine ⟨Equiv.ofBijective loc hb, fun i => Prod.ext rfl ?_⟩
  exact ha _ (List.get_mem ..)

/-- Complete decoder with the distinct-position check used by the counter.
The computation returns the unique decoded parse and rejects trailing tokens. -/
def checkedTree (x : Fin m → Bool) (d : ℕ) (ts : List (Token m H)) :
    Option (OrderedParse (Fin m × Bool) H d) := do
  let (p, tail) ← readTree x d ts
  if tail.isEmpty && decide (positions ts).Nodup then return p else none

theorem checkedTree_eq_some_iff (x : Fin m → Bool) {d : ℕ} (ts : List (Token m H))
    (p : OrderedParse (Fin m × Bool) H d) :
    checkedTree x d ts = some p ↔
      Agrees x p ∧ ts = preorder p ∧ (positions ts).Nodup := by
  constructor
  · intro h
    cases hr : readTree x d ts with
    | none => simp [checkedTree, hr] at h
    | some v =>
      obtain ⟨q, tail⟩ := v
      simp [checkedTree, hr] at h
      obtain ⟨⟨rfl, hn⟩, rfl⟩ := h
      obtain ⟨ha, he⟩ := readTree_sound x d ts q [] hr
      exact ⟨ha, by simpa using he, hn⟩
  · rintro ⟨ha, rfl, hn⟩
    have hr := readTree_preorder x p ha []
    rw [List.append_nil] at hr
    simp [positions_preorder] at hn
    simp [checkedTree, hr, hn]

/-- Accepting token lists retain every ordered parse and its unique matching
leaf bijection. The two domain sizes agree since the parse has exactly one
leaf per bit of the input. -/
noncomputable def choiceEquiv (d : Fin n) (hsize : d.val + 1 = m) (x : Fin m → Bool) :
    {ts : List (Token m H) // (checkedTree x d.val ts).isSome} ≃ ParseChoice H d x where
  toFun t := by
    let p := (checkedTree x d.val t.val).get t.property
    have he : checkedTree x d.val t.val = some p := (Option.some_get _).symm
    have hs := (checkedTree_eq_some_iff ..).1 he
    exact ⟨p, bijectionOfMarks hsize p x hs.1 (hs.2.1 ▸ hs.2.2)⟩
  invFun a := ⟨preorder a.1, by
    rw [(checkedTree_eq_some_iff x _ a.1).2
      ⟨agrees_of_bijection x a.1 a.2, rfl, marks_of_bijection a.1 x a.2⟩]
    rfl⟩
  left_inv t := by
    apply Subtype.ext
    exact ((checkedTree_eq_some_iff ..).1 (Option.some_get t.property).symm).2.1.symm
  right_inv a := by
    have hs := (checkedTree_eq_some_iff x _ a.1).2
      ⟨agrees_of_bijection x a.1 a.2, rfl, marks_of_bijection a.1 x a.2⟩
    have he : (checkedTree x d.val (preorder a.1)).get (by simp [hs]) = a.1 :=
      Option.some.inj ((Option.some_get _).trans hs)
    apply Sigma.ext he
    have := LeafBijection.subsingleton_of_injective a.1.leaves
      (q := fun j : Fin m => (j, x j)) (fun _ _ h => congrArg Prod.fst h)
    exact heq_of_eqRec_eq (congrArg (fun t => LeafBijection t.leaves (fun j => (j, x j))) he)
      (Subsingleton.elim _ _)

end PrimedCounter

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedCounterStack
section
/-!
# Stack execution of the primed parser

At each visit the machine pops the pending frame, produces one histogram label,
and pushes zero or two frames. The left child is visited first. The executable
scan below agrees with recursive tree decoding for every continuation stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedCounter

open ParseGrammar

variable {n m : ℕ} {H : Type*}

/-- One pending grammar node represented by its bounded degree index and nonterminal state. -/
abbrev Frame (n : ℕ) (H : Type*) := Fin n × H
/-- A production histogram key for either a terminal position and bit or a binary split with
its parent and child states. -/
abbrev Label (n m : ℕ) (H : Type*) := GrammarLabel (Fin m × Bool) H n

/-- Pop one frame. The emitted label identifies the counter to increment, and
the replacement frames are prepended to the remaining stack. -/
def step (x : Fin m → Bool) : Frame n H → Token m H → Option (Label n m H × List (Frame n H))
  | (⟨0, _⟩, h), .terminal j => some (.inl (h, j, x j), [])
  | (⟨k + 1, hk⟩, h), .binary b i j =>
    if hb : b < k + 1 then
      let d : Fin n := ⟨k + 1, hk⟩
      let split : Fin d.val := ⟨b, hb⟩
      some (.inr ⟨d, h, split, i, j⟩, [(leftDegree d split, i), (rightDegree d split, j)])
    else none
  | _, _ => none

/-- Execute the flat stream of node choices. Completion requires exhausting
both the input stream and the pending stack at the same visit. -/
def scan (x : Fin m → Bool) : List (Frame n H) → List (Token m H) → Option (List (Label n m H))
  | [], [] => some []
  | [], _ :: _ | _ :: _, [] => none
  | f :: stack, t :: ts => do
    let (a, children) ← step x f t
    let rest ← scan x (children ++ stack) ts
    return a :: rest

/-- The production labels of a tree in visit order. -/
def labels (d : Fin n) (h : H) (p : OrderedParse (Fin m × Bool) H d.val) : List (Label n m H) :=
  match d, p with
  | ⟨0, _⟩, .leaf v => [.inl (h, v)]
  | ⟨k + 1, hk⟩, .node b i j l r =>
    let deg : Fin n := ⟨k + 1, hk⟩
    .inr ⟨deg, h, b, i, j⟩ :: (labels (leftDegree deg b) i l ++ labels (rightDegree deg b) j r)
termination_by d.val
decreasing_by all_goals first | exact leftDegree_lt _ _ | exact rightDegree_lt _ _

/-- The integer counter vector formed by adding one for each visit. -/
noncomputable def tally (as : List (Label n m H)) : Label n m H →₀ ℕ :=
  (as.map (fun a => Finsupp.single a 1)).sum

@[simp] theorem tally_append (as bs : List (Label n m H)) : tally (as ++ bs) = tally as + tally bs := by
  simp [tally]

theorem tally_labels (d : Fin n) (h : H) (p : OrderedParse (Fin m × Bool) H d.val) :
    tally (labels d h p) = histogram d h p := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      cases p
      simp [labels, histogram, tally]
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k + 1, hk⟩
        rw [labels, histogram]
        change Finsupp.single (.inr ⟨d, h, b, i, j⟩) 1 +
          tally (labels (leftDegree d b) i l ++ labels (rightDegree d b) j r) = _
        rw [tally_append, ih _ (leftDegree_lt d b) i l, ih _ (rightDegree_lt d b) j r]
        exact (add_assoc ..).symm

/-- Unrolling one root in a continuation stack consumes exactly one encoded
tree. This also handles malformed or truncated inputs and unused trailing choices. -/
theorem scan_cons (x : Fin m → Bool) (d : Fin n) (h : H) (stack : List (Frame n H))
    (ts : List (Token m H)) :
    scan x ((d, h) :: stack) ts =
      ((readTree x d.val ts).bind fun (p, tail) =>
        (scan x stack tail).map (fun rest => labels d h p ++ rest)) := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h stack ts with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases ts with
    | nil => cases k <;> simp [scan, readTree]
    | cons t more =>
      cases k with
      | zero =>
        cases t with
        | binary => simp [scan, step, readTree]
        | terminal j =>
          cases hh : scan x stack more <;> simp [scan, step, readTree, labels, hh]
      | succ k =>
        cases t with
        | terminal => simp [scan, step, readTree]
        | binary b i j =>
          by_cases hb : b < k + 1
          · let d : Fin n := ⟨k + 1, hk⟩
            let b' : Fin d.val := ⟨b, hb⟩
            have hl := ih (leftDegree d b') (leftDegree_lt d b') i
              ((rightDegree d b', j) :: stack) more
            have hr := ih (rightDegree d b') (rightDegree_lt d b') j stack
            cases hh₁ : readTree x b more with
            | none =>
              simp [leftDegree, hh₁, d, b'] at hl
              simp [scan, step, readTree, hb, hh₁, hl, leftDegree]
            | some v =>
              obtain ⟨l, rest⟩ := v
              cases hh₂ : readTree x (k - b) rest with
              | none =>
                specialize hr rest
                simp [rightDegree, d, b', hh₂] at hr
                simp [leftDegree, d, b', hh₁, hr, rightDegree] at hl
                simp [scan, step, readTree, hb, hh₁, hh₂, hl, leftDegree, rightDegree]
              | some v =>
                obtain ⟨r, tail⟩ := v
                specialize hr rest
                simp [rightDegree, d, b', hh₂] at hr
                simp [leftDegree, d, b', hh₁, hr, rightDegree] at hl
                cases ht : scan x stack tail <;>
                  simp_all [scan, step, readTree, labels, leftDegree, rightDegree, List.append_assoc]
          · simp [scan, step, readTree, hb]

/-- An empty continuation stack cannot accept trailing choices. -/
theorem scan_nil (x : Fin m → Bool) (ts : List (Token m H)) :
    scan (n := n) x [] ts = if ts = [] then some [] else none := by cases ts <;> rfl

/-- Complete traversal from the prescribed root emits exactly the labels of
the unique parse recovered from this list of choices. -/
theorem scan_root (x : Fin m → Bool) (d : Fin n) (h : H) (ts : List (Token m H)) :
    scan x [(d,h)] ts = ((readTree x d.val ts).bind fun (p, tail) =>
      if tail.isEmpty then some (labels d h p) else none) := by
  rw [scan_cons]
  cases hr : readTree x d.val ts with
  | none => rfl
  | some v =>
    obtain ⟨p, tail⟩ := v
    cases tail <;> simp [scan]

/-- Linear mark checks and the stack traversal have the same acceptance
predicate as the recursive reader; every accepted tree supplies its histogram. -/
theorem scan_marked (x : Fin m → Bool) (d : Fin n) (h : H) (ts : List (Token m H)) :
    (if (positions ts).Nodup then (scan x [(d,h)] ts).map tally else none) =
      (checkedTree x d.val ts).map (histogram d h) := by
  rw [scan_root]
  cases hr : readTree x d.val ts with
  | none => simp [checkedTree, hr]
  | some v =>
    obtain ⟨p, tail⟩ := v
    cases tail <;> by_cases hn : (positions ts).Nodup <;> simp [checkedTree, hr, hn, tally_labels]

end PrimedCounter

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.GrammarSize
section
/-! # Size bounds for the ordered circuit grammar

A tree at layer `d` has `d` binary productions and `d + 1` terminals. There
are Catalan many ordered shapes, two state choices at each binary production,
and one variable choice at each terminal. The labels are shared among all parses.
-/

namespace OAI
namespace Computability
namespace VPVNP

open ParseGrammar

variable (V H : Type*) [Fintype V] [Fintype H]

/-- Number of ordered parses with fixed root state. -/
theorem card_orderedParse (d : ℕ) : Fintype.card (OrderedParse V H d) =
    catalan d * Fintype.card H ^ (2 * d) * Fintype.card V ^ (d + 1) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero => simpa using Fintype.card_congr (OrderedParse.leafEquiv (V := V) (H := H))
    | succ d =>
      rw [Fintype.card_congr (OrderedParse.nodeEquiv (V := V) (H := H) d),
        Fintype.card_sigma, catalan_succ, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      have hsplit : b.val ≤ d := Nat.le_of_lt_succ b.isLt
      simp only [Fintype.card_prod, ih b.val b.isLt, ih (d - b.val) (by omega)]
      have hs : 2 * (d + 1) = 2 * b.val + 2 * (d - b.val) + 1 + 1 := by omega
      have hv : d + 1 + 1 = (b.val + 1) + (d - b.val + 1) := by omega
      simp only [hs, hv, pow_add, pow_one]
      ring

/-- The shape count at layer `d` is at most `4 ^ d`. -/
theorem catalan_le_four_pow (d : ℕ) : catalan d ≤ 4 ^ d := by
  rw [catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow d)

/-- A bound on the number of parses prior to imposing a coefficient query. -/
theorem card_orderedParse_le (d : ℕ) : Fintype.card (OrderedParse V H d) ≤
    4 ^ d * Fintype.card H ^ (2 * d) * Fintype.card V ^ (d + 1) := by
  rw [card_orderedParse]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (catalan_le_four_pow d))

/-- The grammar has polynomially many scalar labels in the variable count, the
state count and the degree cutoff. -/
theorem card_grammarLabel_le (n : ℕ) : Fintype.card (GrammarLabel V H n) ≤
    Fintype.card H * Fintype.card V + n ^ 2 * Fintype.card H ^ 3 := by
  rw [card_grammarLabel]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  calc
    (∑ d : Fin n, d.val) ≤ ∑ _ : Fin n, n := Finset.sum_le_sum fun d _ => d.isLt.le
    _ = n ^ 2 := by simp [pow_two]

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.GrammarCoefficientBounds
section
/-!
# Bounds for the coefficients of the label equations

The coefficient of a label monomial in the integer query `Bₓ` counts ordered
parses with that exact histogram whose terminals match the input word. The number
of such trees bounds every coefficient uniformly over subsequent choices of scalars.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial ParseGrammar
open scoped Classical

variable {H : Type*} [Fintype H] {n m : ℕ}

/-- The integer label coefficient counts matching trees, once per ordered parse. -/
theorem coeff_labelQuery_eq_card (d : Fin n) (h : H) (x : Fin m → Bool)
    (e : GrammarLabel (Fin m × Bool) H n →₀ ℕ) :
    (labelQuery d h x).coeff e =
      ((Finset.univ.filter fun p : OrderedParse (Fin m × Bool) H d.val ↦
        (p.leaves : Multiset (Fin m × Bool)) = (List.ofFn (fun i ↦ (i, x i)) : Multiset _) ∧
          histogram d h p = e).card : ℤ) := by
  classical
  rw [labelQuery, pairedExponent,
    coeff_eval_query_multiset (universalGrammar (Fin m × Bool) H n) d h (fun i ↦ (i, x i)),
    coeff_sum, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [universalGrammar_weight_eq_histogram]
  split_ifs <;> simp_all [coeff_monomial]

/-- Every queried coefficient is nonnegative and at most the total count of ordered
parses. In particular its bit length is bounded independently of field constants. -/
theorem coeff_labelQuery_bounds (d : Fin n) (h : H) (x : Fin m → Bool)
    (e : GrammarLabel (Fin m × Bool) H n →₀ ℕ) :
    0 ≤ (labelQuery d h x).coeff e ∧
      (labelQuery d h x).coeff e ≤
        (4 ^ d.val * Fintype.card H ^ (2 * d.val) * Fintype.card (Fin m × Bool) ^ (d.val + 1) : ℕ) := by
  rw [coeff_labelQuery_eq_card]
  constructor
  · positivity
  · exact_mod_cast (Finset.card_filter_le _ _).trans
      (Finset.card_univ.le.trans (card_orderedParse_le (Fin m × Bool) H d.val))

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputParametersWidthCost
section
/-!
# Cost of computing the incident width

The exact instruction count includes every copy, multiplication and scratch clear. The
largest term is proportional to the payload `(d+10)^4 * H * (d+1).choose 2`, which gives
a degree-seven bound in the combined address and bucket sizes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputWidth

open Tally

/-- Total instruction count of the four stages, grouped by the intermediate register values. -/
theorem work_eq (d H : ℕ) :
    program.work (initial d H) =
      548 + 14*d + 15*(d+10) + 20*(d+10)^2 + 93*(d+10)^4 + 5*d.choose 2 +
        7*(H*(d+1).choose 2) + 6*H + 207*((d+10)^4*(H*(d+1).choose 2)) + 2*(d+1).choose 2 := by
  rw [work_program]
  simp (config := { decide := true }) [wordProgram, payloadProgram, countProgram, cleanup,
    words, initial, payloads, counted]
  ring

private theorem choose_two_le_square (n : ℕ) : n.choose 2 ≤ n^2 := by
  rw [Nat.choose_two_right, pow_two]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))

theorem work_le_seventh (d H : ℕ) : program.work (initial d H) ≤ 917*(d+H+11)^7 := by
  let B := d + H + 11
  have hB : 0 < B := by dsimp [B]; omega
  have mono {i j : ℕ} (h : i ≤ j) : B^i ≤ B^j := Nat.pow_le_pow_right hB h
  have ht : d + 10 ≤ B := by dsimp [B]; omega
  have hh : H ≤ B := by dsimp [B]; omega
  have hs : (d+10)^2 ≤ B^2 := Nat.pow_le_pow_left ht _
  have hw : (d+10)^4 ≤ B^4 := Nat.pow_le_pow_left ht _
  have hL : (d+1).choose 2 ≤ B^2 :=
    (choose_two_le_square _).trans (Nat.pow_le_pow_left (by omega) _)
  have hJ : d.choose 2 ≤ B^2 :=
    (choose_two_le_square _).trans (Nat.pow_le_pow_left (by omega) _)
  have hblocks : H * (d+1).choose 2 ≤ B^3 := by
    calc
      _ ≤ B * B^2 := Nat.mul_le_mul hh hL
      _ = B^3 := by ring
  have hpayload : (d+10)^4 * (H*(d+1).choose 2) ≤ B^7 := by
    calc
      _ ≤ B^4 * B^3 := Nat.mul_le_mul hw hblocks
      _ = B^7 := by ring
  have h1 : 1 ≤ B^7 := (by simpa using mono (by decide : 0 ≤ 7))
  have h2 : B ≤ B^7 := by simpa using mono (by decide : 1 ≤ 7)
  have h3 := mono (by decide : 2 ≤ 7)
  have h4 := mono (by decide : 3 ≤ 7)
  have h5 := mono (by decide : 4 ≤ 7)
  rw [work_eq]
  change _ ≤ 917 * B^7
  omega

/-- Bound used by the fixed live-validator clock. -/
theorem work_le (d H : ℕ) : program.work (initial d H) ≤ 10^12 * (d+H+11)^12 :=
  (work_le_seventh d H).trans (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right (by omega) (by decide)))

end RAMTape.InputWidth

end VPVNP
end Computability
end OAI
end
end
