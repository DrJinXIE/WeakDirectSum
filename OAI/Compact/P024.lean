module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import OAI.Grouped.G004
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Field.Defs
public import OAI.Compact.P025
public import OAI.Compact.P013
public import Mathlib.Tactic.DeriveFintype
public import OAI.Compact.P017
public import Mathlib.Data.Nat.Log
public import OAI.Fused.B0022
public import OAI.Grouped.G002
public import OAI.Compact.P011
public import OAI.Compact.P007
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import OAI.Grouped.G003
public import OAI.Grouped.G005
public import OAI.Compact.P029
public import OAI.Compact.P009
public import Mathlib.Data.Nat.Size

@[expose] public section

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteOutput
section


/-!
# The finite-field universal path tensor of §2.2

Fix a numbering of a finite field. Its output code marks exactly one of the first
`card F` work-tape cells at and to the right of the halting head. A binary one marks
a cell. Blanks and binary zeros leave it unmarked. Invalid codes contribute zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FPath

open VPVNP.UniversalMachine

variable (F : Type*) [Field F] [Fintype F]

/-- The fixed field code places a one in the numbered position of the element. -/
noncomputable def code (a : F) (i : Fin (Fintype.card F)) : Bool :=
  decide (i = Fintype.equivFin F a)

omit [Field F] in
/-- Distinct field elements receive distinct output words. -/
theorem code_injective : Function.Injective (code F) := by
  intro a b h
  have he := congrFun h (Fintype.equivFin F a)
  simpa [code] using he

/-- Decode a valid field output, assigning zero to every malformed word. -/
noncomputable def decodeWord (bits : Fin (Fintype.card F) → Bool) : F := by
  classical
  exact if h : ∃ a, code F a = bits then h.choose else 0

/-- Every field element is available as a path output. -/
theorem decodeWord_code (a : F) : decodeWord F (code F a) = a := by
  classical
  unfold decodeWord
  split
  next h => exact code_injective F h.choose_spec
  next h => exact (h ⟨a, rfl⟩).elim

/-- Read the field output only on an accepting halt. -/
noncomputable def output {e : ℕ} (c : Config e) : F :=
  if c.state.val = 1 then
    decodeWord F fun i => decide ((c.secondTape.right₀.nth i.val).val = 2)
  else 0

/-- Run a decoded literal program with exactly one padding bit per clock tick. -/
noncomputable def witness {n : ℕ} (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) : F :=
  match decode (List.ofFn x) with
  | none => 0
  | some p => output F ((List.ofFn w).foldl (choiceStep p) (initial p (List.ofFn x)))

/-- The universal field-valued tensor, with addition in the output field. -/
noncomputable def U {n : ℕ} (x : Fin n → Bool) : F :=
  ∑ w, witness F x w

/-- The number of padded words of weight `v`, before reduction in the field. -/
noncomputable def count {n : ℕ} (x : Fin n → Bool) (v : F) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w => witness F x w = v)).card

/-- Grouping paths by their field output recovers the universal tensor value. -/
theorem U_eq_count_smul {n : ℕ} (x : Fin n → Bool) :
    U F x = ∑ v : F, count F x v • v := by
  classical
  unfold U count
  rw [← Finset.sum_fiberwise_of_maps_to
    (show ∀ w ∈ Finset.univ, witness F x w ∈ (Finset.univ : Finset F)
      from fun _ _ => Finset.mem_univ _) (fun w => witness F x w)]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_const]
  exact Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2

/-- Recursive field sum over the leaves of the actual bounded binary path tree. -/
noncomputable def paths (p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program) : ℕ → Config p.extra → F
  | 0, c => output F c
  | t + 1, c =>
    if c.state.val = 1 then output F c else if c.state.val = 0 then 0 else
      match branches p c with
      | .stop => 0
      | .one a => paths p t (advance c a)
      | .two a b => paths p t (advance c a) + paths p t (advance c b)

private theorem paths_halt (p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program) (t : ℕ) (c : Config p.extra) (h : c.state.val = 1) :
    paths F p t c = output F c := by cases t <;> simp [paths, h]

private theorem paths_reject (p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program) (t : ℕ) (c : Config p.extra) (h : c.state.val = 0) :
    paths F p t c = 0 := by cases t <;> simp [paths, output, h]

private theorem paths_step (p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program) (t : ℕ) (c : Config p.extra) :
    paths F p (t + 1) c = paths F p t (choiceStep p c false) + paths F p t (choiceStep p c true) := by
  have hbad := paths_reject F p t (reject c) rfl
  by_cases ha : c.state.val = 1
  · simp [paths, choiceStep, ha, hbad, paths_halt F p t c ha]
  by_cases hr : c.state.val = 0
  · simp [paths, choiceStep, hr, paths_reject F p t c hr]
  cases h : branches p c <;> simp [paths, choiceStep, ha, hr, h, hbad]

/-- Early halts contribute exactly once to the field sum, with unused choice bits zero. -/
theorem paths_eq_sum (p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program) (t : ℕ) (c : Config p.extra) :
    paths F p t c = ∑ w : Fin t → Bool, output F ((List.ofFn w).foldl (choiceStep p) c) := by
  induction t generalizing c with
  | zero => simp [paths]
  | succ t ih =>
    rw [paths_step, ih, ih, ← (Fin.consEquiv (fun _ : Fin (t + 1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp [Fin.consEquiv]

/-- The witness definition is the finite-field sum over the decoded machine's paths. -/
theorem U_eq_paths {n : ℕ} (x : Fin n → Bool) :
    U F x = (decode (List.ofFn x)).elim 0 (fun p => paths F p (n ^ 100) (initial p (List.ofFn x))) := by
  cases h : decode (List.ofFn x) <;> simp [U, witness, h, paths_eq_sum]

end FPath

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteOutputWriter
section


/-!
# Writing finite-field values in the literal universal machine

An accepting command enters a fixed output routine. It writes the numbered field code
backwards, moving the head to the left. At the final tick it writes the first cell and
halts with the head on that cell. The routine overwrites the entire output word even
when the work tape initially holds arbitrary data.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldTape

open VPVNP.RAMTape VPVNP.UniversalMachine Turing


variable {Q F : Type*} [Fintype Q] [Fintype F] [Field F]

/-- Logical states and the field output writer's descending cell counter. -/
abbrev State (Q F : Type*) [Fintype F] := Q ⊕ (F × Fin (Fintype.card F))

noncomputable def mark (a : F) (i : ℕ) : Bool :=
  decide (i = (Fintype.equivFin F a).val)

noncomputable def symbol (a : F) (i : ℕ) : Symbol :=
  if mark a i then 2 else 0

def lastCell (F : Type*) [Fintype F] [Nonempty F] : Fin (Fintype.card F) :=
  ⟨Fintype.card F - 1, by have := Fintype.card_pos (α := F); omega⟩

def liftCommand (v : F) (x y : Symbol) : Command Q → Command (State Q F)
  | .halt true => .next (.inr (v, lastCell F)) x 0 y 0
  | .halt false => .halt false
  | .next r a d b e => .next (.inl r) a d b e

def liftChoices (v : F) (x y : Symbol) : Choices Q → Choices (State Q F)
  | .stop => .stop
  | .one a => .one (liftCommand v x y a)
  | .two a b => .two (liftCommand v x y a) (liftCommand v x y b)

noncomputable def writerRows (code : Control Q) (weight : Q → F) : Control (State Q F)
  | .inl q, x, y => liftChoices (weight q) x y (code q x y)
  | .inr (v,i), x, _ =>
    if i.val = 0 then .one (.halt true) else
      .one (.next (.inr (v, ⟨i.val - 1, by omega⟩)) x 0 (symbol v i.val) 1)

noncomputable def finalMark : State Q F → Bool
  | .inl _ => false
  | .inr (v,_) => mark v 0

/-- A literal program for a finite branching control with an arbitrary field weight on each
accepting instruction. Two occupied branch slots always count separately. -/
noncomputable abbrev machine (start : Q) (code : Control Q) (weight : Q → F) : _root_.OAI.Computability.VPVNP.UniversalMachine.Program :=
  TeamTape.table (.inl start) (writerRows code weight) finalMark

noncomputable def physical (start : Q) (code : Control Q) (weight : Q → F)
    (ticks : ℕ) (q : State Q F) (t u : Tape Symbol) : F :=
  FPath.paths F (machine start code weight) ticks (running (.inl start) q t u)

private noncomputable def nextValue (start : Q) (code : Control Q) (weight : Q → F)
    (ticks : ℕ) (q : State Q F) (t u : Tape Symbol) : Command (State Q F) → F
  | .halt true => FPath.decodeWord F fun i =>
      decide (((u.write (if finalMark q then 2 else 0)).right₀.nth i.val).val = 2)
  | .halt false => 0
  | .next r a d b e => physical start code weight ticks r (updateTape t a d) (updateTape u b e)

private theorem next_eq (start : Q) (code : Control Q) (weight : Q → F)
    (ticks : ℕ) (q : State Q F) (t u : Tape Symbol) (cmd : Command (State Q F)) :
    FPath.paths F (machine start code weight) ticks
      (advance (running (.inl start) q t u) (TeamTape.signedInstruction (.inl start) (finalMark q) cmd)) =
        nextValue start code weight ticks q t u cmd := by
  cases cmd with
  | next => rfl
  | halt b =>
    cases b <;> cases ticks <;>
      simp [FPath.paths, FPath.output, TeamTape.signedInstruction, nextValue, instruction, advance, updateTape, running]

private theorem physical_step (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ)
    (q : State Q F) (t u : Tape Symbol) : physical start code weight (ticks + 1) q t u =
      match writerRows code weight q t.head u.head with
      | .stop => 0
      | .one a => nextValue start code weight ticks q t u a
      | .two a b => nextValue start code weight ticks q t u a + nextValue start code weight ticks q t u b := by
  have h := running_state_ge_two (.inl start) q t u
  have h₁ : (running (.inl start) q t u).state.val ≠ 1 := by omega
  have h₀ : (running (.inl start) q t u).state.val ≠ 0 := by omega
  unfold physical
  rw [FPath.paths.eq_def]
  simp only [h₀, h₁, ite_false, machine, TeamTape.lookup_signed]
  cases writerRows code weight q t.head u.head <;> simp only [TeamTape.encodeRow, next_eq]

omit [Field F] in
private theorem mark_eq_code (v : F) (i : Fin (Fintype.card F)) :
    mark v i.val = FPath.code F v i := by
  simp [mark, FPath.code, Fin.ext_iff]

omit [Field F] in
private theorem bit_symbol (v : F) (k : ℕ) : decide ((symbol v k).val = 2) = mark v k := by
  unfold symbol
  cases mark v k <;> rfl

private theorem written (start : Q) (code : Control Q) (weight : Q → F) (v : F) (i : ℕ)
    (hi : i < Fintype.card F) (t u : Tape Symbol) (ticks : ℕ) (hc : i + 1 ≤ ticks)
    (tail : ∀ k, i+1+k < Fintype.card F → u.right.nth k = symbol v (i+1+k)) :
    physical start code weight ticks (.inr (v, ⟨i, hi⟩)) t u = v := by
  induction i generalizing t u ticks with
  | zero =>
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
    rw [physical_step]
    simp only [writerRows, ite_true, nextValue, finalMark]
    refine Eq.trans ?_ (FPath.decodeWord_code F v)
    congr 1
    funext j
    rw [← mark_eq_code]
    change decide (((u.write (symbol v 0)).right₀.nth j.val).val = 2) = mark v j.val
    rcases j with ⟨k,hk⟩
    cases k with
    | zero => simpa [Tape.right₀, Tape.write] using bit_symbol v 0
    | succ k =>
      have ht : u.right.nth k = symbol v (k+1) := by
        simpa only [Nat.zero_add, Nat.add_comm 1 k] using tail k (by omega)
      simpa only [Tape.right₀, ListBlank.nth_succ, ListBlank.tail_cons, Tape.write, ht] using
        bit_symbol v (k+1)
  | succ i ih =>
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
    rw [physical_step]
    simp only [writerRows, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, nextValue, update_stay]
    apply ih _ _ _ _ (by omega)
    intro k hk
    change ((u.write (symbol v (i+1))).move .left).right.nth k = symbol v (i+1+k)
    cases k with
    | zero => simp [Tape.move, Tape.write]
    | succ k =>
      simpa only [Tape.move, Tape.write, ListBlank.nth_succ, ListBlank.tail_cons,
        Nat.add_succ, Nat.succ_add] using tail k (by omega)

/-- Field-valued path sum of the actual universal machine in a named original state. -/
noncomputable def value (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ)
    (q : Q) (t u : Tape Symbol) : F := physical start code weight ticks (.inl q) t u

/-- Continuation value of a logical command. A valid accepting halt returns its field weight. -/
noncomputable def after (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ)
    (q : Q) (t u : Tape Symbol) : Command Q → F
  | .halt b => if b then weight q else 0
  | .next r a d b e => value start code weight ticks r (updateTape t a d) (updateTape u b e)

private theorem lift_value (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ)
    (h : Fintype.card F ≤ ticks) (q : Q) (t u : Tape Symbol) (cmd : Command Q) :
    nextValue start code weight ticks (.inl q) t u (liftCommand (weight q) t.head u.head cmd) =
      after start code weight ticks q t u cmd := by
  cases cmd with
  | next => rfl
  | halt b =>
    cases b with
    | false => rfl
    | true =>
      simp only [liftCommand, nextValue, update_stay, after, ite_true]
      have pos := Fintype.card_pos (α := F)
      exact written start code weight (weight q) _ (lastCell F).isLt t u ticks
        (by dsimp [lastCell]; omega) (fun k hk => by dsimp [lastCell] at hk; omega)

/-- One logical tick has its prescribed weighted continuations as long as the fixed field
output trailer fits the remaining clock. -/
theorem value_step (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ) (q : Q)
    (t u : Tape Symbol) (h : Fintype.card F ≤ ticks) :
    value start code weight (ticks+1) q t u =
      match code q t.head u.head with
      | .stop => 0
      | .one a => after start code weight ticks q t u a
      | .two a b => after start code weight ticks q t u a + after start code weight ticks q t u b := by
  unfold value
  rw [physical_step]
  simp only [writerRows]
  cases code q t.head u.head <;> simp only [liftChoices, lift_value start code weight ticks h]

/-- An ordinary deterministic run retains its exact step count and every subsequent path
weight. This includes runs that leave no time to finish an output. -/
theorem runs_value {code : Control Q} {n q t u q' x y} (h : Runs code n q t u q' x y)
    (start : Q) (weight : Q → F) (fuel : ℕ) :
    value start code weight (fuel+n) q t u = value start code weight fuel q' x y := by
  induction h with
  | nil => rfl
  | cons hs _ ih =>
    rw [Nat.add_succ, value, physical_step]
    simp only [writerRows, hs, liftChoices, liftCommand, nextValue]
    exact ih

/-- Executing the prefixed program inside the finite-field processor reads the entire word,
including its own literal transition table. -/
theorem initial_value (start : Q) (code : Control Q) (weight : Q → F) (payload : Word) :
    let raw := programPrefix (machine start code weight) ++ payload
    FPath.U F raw.get = value start code weight (raw.length^100) start
      (Tape.mk₁ (raw.map fun b => if b then 2 else 1)) (Tape.mk₁ []) := by
  intro raw
  rw [FPath.U_eq_paths, List.ofFn_get]
  simp only [raw, decode_programPrefix, Option.elim_some]
  have he := initial_eq_running (Sum.inl start : State Q F) (writerRows code weight) raw
  change FPath.paths F (machine start code weight)
    (raw.length^100) (initial (compile (Sum.inl start) (writerRows code weight)) raw) = _
  rw [he]
  rfl

end FieldTape

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMTapeSiteFuel
section


/-! # Preparing the private fuel and choice bound on a finite stack machine

At input length `n` each call uses at most `n^u` private instructions. The
site uses a unary stack for this bound, one for its `2H-1` call credits and one
for the maximum `2H*(n^u+w)` bits in the canonical choice string. The fixed
parameter `u` affects only the finite control.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteFuel

open Tally

/-- Unary tallies for input length, bucket size, word width, instruction fuel, call credits,
choice bits, and arithmetic scratch. -/
inductive Port where
  | length | bucket | word | fuel | credit | choice | acc | sum | outer | tmp
  deriving DecidableEq

instance : Fintype Port := derive_fintype% Port

/-- Initial allowance-computation state containing only the input length, bucket capacity, and
word width. -/
def initial (n H w : ℕ) : State Port
  | .length => n
  | .bucket => H
  | .word => w
  | _ => 0

/-- Intermediate state with the input length raised to the fixed exponent on the fuel counter. -/
def powered (n H w u : ℕ) : State Port :=
  Function.update (initial n H w) .fuel (n^u)

/-- State with fuel `n^u`, call credits `2*H - 1`, and choice-string bound `2*H*(n^u + w)` in
unary. -/
def result (n H w u : ℕ) : State Port :=
  Function.update (Function.update (powered n H w u) .credit (2*H-1)) .choice (2*H*(n^u+w))

def round : Tally.Program Port :=
  (Program.mul .fuel .length .acc .outer .tmp (by decide)).seq <|
  (Program.clear .fuel).seq <|
  (Program.copy .acc .fuel .tmp (by decide) (by decide) (by decide)).seq <|
  Program.clear .acc

/-- Unary program computing the fixed power of the input length by starting with one and
multiplying in each round. -/
def power : ℕ → Tally.Program Port
  | 0 => Program.addConst .fuel 1
  | u+1 => (power u).seq round

private theorem round_eval (n H w u : ℕ) : round.eval (powered n H w u) = powered n H w (u+1) := by
  funext i
  cases i <;> simp (config := { decide := true }) [round, powered, initial, pow_succ]

theorem power_eval (n H w u : ℕ) : (power u).eval (initial n H w) = powered n H w u := by
  induction u with
  | zero => funext i; cases i <;> simp (config := { decide := true }) [power, powered, initial]
  | succ u ih => change round.eval ((power u).eval _) = _; rw [ih, round_eval]

private theorem power_ready (n H w u : ℕ) : (power u).ready (initial n H w) := by
  induction u with
  | zero => trivial
  | succ u ih =>
    simp only [power, Program.seq_ready, ih, true_and, power_eval]
    simp (config := { decide := true }) [round, powered, initial]

private theorem round_work (n H w u : ℕ) :
    round.work (powered n H w u) = 12*n^u*n + 8*n^u + 6 := by
  simp (config := { decide := true }) [round, powered, initial]
  ring

theorem power_work_le (n H w u : ℕ) :
    (power u).work (initial n H w) ≤ (26*u+2)*(n+1)^u := by
  induction u with
  | zero => simp [power]
  | succ u ih =>
    rw [power, Program.seq_work, power_eval, round_work]
    have hpow : n^u ≤ (n+1)^u := Nat.pow_le_pow_left (Nat.le_succ n) u
    have hstep : (n+1)^u ≤ (n+1)^(u+1) := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ u)
    have hmul : n^u*n ≤ (n+1)^(u+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul hpow (Nat.le_succ n)
    have h₁ : 1 ≤ (n+1)^(u+1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hprev := ih.trans (Nat.mul_le_mul_left _ hstep)
    have hfu := hpow.trans hstep
    rw [Nat.mul_succ, show 26*u+26+2 = (26*u+2)+26 by omega, Nat.add_mul]
    rw [Nat.mul_assoc 12]
    omega

def decrement (src : Port) : Tally.Program Port where
  Q := _
  code := Routine.popCase src Routine.ret Routine.ret Routine.ret
  eval s := Function.update s src (s src - 1)
  work _ := 2
  ready _ := True
  spec s _ := by
    cases h : s src with
    | zero =>
      have hs := Routine.runs_popCase_empty src Routine.ret Routine.ret Routine.ret
        (s := encode s) (by simp [encode, h]) (Routine.runs_ret _)
      have he : Function.update s src (s src-1) = s := by
        rw [show s src-1 = s src by omega, Function.update_eq_self]
      rw [h] at he
      rw [he]
      exact hs
    | succ k =>
      have hs := Routine.runs_popCase_true src Routine.ret Routine.ret Routine.ret
        (s := encode s) (tail := List.replicate k true) (by simp [encode, h, List.replicate_succ])
        (Routine.runs_ret _)
      simpa only [h, Nat.add_sub_cancel, encode_update] using hs

def bounds : Tally.Program Port :=
  let addBucket := Program.copy Port.bucket Port.credit Port.tmp (by decide) (by decide) (by decide)
  addBucket.seq <| addBucket.seq <|
  (Program.copy .fuel .sum .tmp (by decide) (by decide) (by decide)).seq <|
  (Program.copy .word .sum .tmp (by decide) (by decide) (by decide)).seq <|
  (Program.mul .credit .sum .choice .outer .tmp (by decide)).seq <|
  (decrement .credit).seq <| Program.clear .sum

/-- Compute private instruction fuel and use it to prepare the call-credit and choice-string
tallies. -/
def program (u : ℕ) : Tally.Program Port := (power u).seq bounds

theorem eval_program (n H w u : ℕ) : (program u).eval (initial n H w) = result n H w u := by
  change bounds.eval ((power u).eval (initial n H w)) = _
  rw [power_eval]
  funext i
  cases i <;> simp (config := { decide := true }) [result, bounds, powered, initial, decrement, two_mul]

theorem runs (n H w u : ℕ) : (program u).code.Runs ((program u).work (initial n H w))
    (encode (initial n H w)) (encode (result n H w u)) := by
  apply eval_program n H w u ▸ (program u).spec _
  simp only [program, Program.seq_ready, power_ready, true_and, power_eval]
  simp (config := { decide := true }) [bounds, powered, initial, decrement]

theorem bounds_work (n H w u : ℕ) :
    (program u).work (initial n H w) = (power u).work (initial n H w) +
      (22*H + 7*n^u + 7*w + 10*H*(n^u+w) + 13) := by
  simp only [program, Program.seq_work, power_eval, Nat.add_left_cancel_iff]
  simp (config := { decide := true }) [bounds, powered, initial, decrement]
  ring

/-- Under the live transcript bounds, constructing all three tallies takes
a fixed polynomial number of stack instructions. -/
theorem work_le (n H w u : ℕ) (hu : 1 ≤ u) (hH : H ≤ 2*n) (hw : w ≤ n) :
    (program u).work (initial n H w) ≤ (26*u+113)*(n+1)^(u+1) := by
  let B := (n+1)^(u+1)
  have one : 1 ≤ B := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hbase : n+1 ≤ (n+1)^u := Nat.le_self_pow (by omega) _
  have hp : (n+1)^u ≤ B := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ u)
  have hn : n ≤ (n+1)^u := (Nat.le_succ n).trans hbase
  have hf : n^u ≤ (n+1)^u := Nat.pow_le_pow_left (Nat.le_succ n) u
  have hmul : H*(n^u+w) ≤ 4*B := by
    calc
      _ ≤ (2*(n+1)) * (2*(n+1)^u) := Nat.mul_le_mul (hH.trans (by omega)) (by omega)
      _ = _ := by dsimp [B]; rw [pow_succ]; ring
  have hpower := (power_work_le n H w u).trans (Nat.mul_le_mul_left _ hp)
  rw [bounds_work, show 26*u+113 = (26*u+2)+111 by omega, Nat.add_mul]
  change _ ≤ (26*u+2)*B + 111*B
  rw [Nat.mul_assoc 10 H]
  omega

end RAMTape.SiteFuel

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0130x5
section


-- SOURCE OAI.Computability.BorderVNP.ParseTable
section
/-! # The integral coefficient map of Lemma 2.2

The same table describes every degree-`k + 1` coefficient, including monomials with
repeated variables. The number of states accommodates every shared circuit of size at
most the gate bound. Each coordinate is a sum of the parameter monomials of its parses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open MvPolynomial VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {V H : Type*} [Fintype V] [Fintype H]

/-- A full output coordinate of a universal integral grammar. -/
noncomputable def coordinate {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    MvPolynomial (GrammarLabel V H n) ℤ :=
  ((universalGrammar V H n).eval d h).coeff e

/-- Every coefficient polynomial has degree at most the number of nodes in its parses. -/
theorem coordinate_degree {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    (coordinate d h e).totalDegree ≤ 2 * d.val + 1 :=
  (universalGrammar_coeff_isHomogeneous d h e).totalDegree_le

/-- Every parse with the requested leaf exponents contributes exactly its label monomial. -/
theorem coordinate_eq_sum {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    coordinate d h e =
      ∑ p : OrderedParse V H d.val,
        if (p.leaves.map (fun i => Finsupp.single i 1)).sum = e then
          monomial (histogram d h p) (1 : ℤ) else 0 := by
  classical
  rw [coordinate, eval_eq_sum, coeff_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_C_mul, list_prod_X_eq_monomial, coeff_monomial, universalGrammar_weight_eq_histogram]
  split_ifs <;> simp_all

/-- The coefficients count parses, so their absolute values sum to at most the number of
labelled parse trees. This gives the logarithmic coefficient norm bound in Lemma 2.2. -/
theorem coordinate_norm_le {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    ∑ a ∈ (coordinate d h e).support, |(coordinate d h e).coeff a| ≤
      ((4 ^ d.val * Fintype.card H ^ (2 * d.val) * Fintype.card V ^ (d.val + 1) : ℕ) : ℤ) := by
  classical
  have hpos (a) : 0 ≤ (coordinate d h e).coeff a := by
    rw [coordinate_eq_sum, coeff_sum]
    apply Finset.sum_nonneg
    intro p _
    split_ifs <;> simp [coeff_monomial, apply_ite]
  have hval : (eval (fun _ => (1 : ℤ))) (coordinate d h e) =
      ∑ a ∈ (coordinate d h e).support, |(coordinate d h e).coeff a| := by
    simp [eval_eq, abs_of_nonneg (hpos _)]
  rw [← hval, coordinate_eq_sum, map_sum]
  calc
    _ ≤ ∑ _ : OrderedParse V H d.val, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro p _
      split_ifs <;> simp [eval_monomial]
    _ ≤ _ := by simpa using (Int.ofNat_le.mpr (card_orderedParse_le V H d.val))

/-- Number of states for a table accepting circuits with at most `s` gates. -/
abbrev State (V : Type*) [Fintype V] (s : ℕ) := Fin (Fintype.card V + s + 1)

/-- The simultaneous polynomial map to all degree-`k + 1` coefficients. -/
noncomputable def table (V : Type*) [Fintype V] (k s : ℕ) (e : DegreeMonomial V (k + 1)) :
    MvPolynomial (GrammarLabel V (State V s) (k + 1)) ℤ :=
  coordinate (Fin.last k) (0 : State V s) e.val

/-- The table uses polynomially many parameters in the arity, size and output degree. -/
theorem parameter_count_le (V : Type*) [Fintype V] (k s : ℕ) :
    Fintype.card (GrammarLabel V (State V s) (k + 1)) ≤
      (Fintype.card V + s + 1) * Fintype.card V +
        (k + 1) ^ 2 * (Fintype.card V + s + 1) ^ 3 := by
  simpa only [State, Fintype.card_fin] using card_grammarLabel_le V (State V s) (k + 1)

/-- Every degree-component vector attainable with at most `s` gates has one simultaneous
parameter assignment to the universal table. This includes circuits with arbitrary constants. -/
theorem circuitImage_subset {K : Type*} [Field K] (V : Type*) [Fintype V] (k s : ℕ) :
    circuitImage K V (k + 1) s ⊆
      Set.range (fun v : GrammarLabel V (State V s) (k + 1) → K =>
        fun e => eval₂ (Int.castRingHom K) v (table V k s e)) := by
  rintro y ⟨m, hm, c, rfl⟩
  obtain ⟨g, hg⟩ := c.exists_parseGrammar_fin (k + 1) (Fintype.card V + s + 1) (by omega)
  refine ⟨g.labelValue, funext fun e => ?_⟩
  change g.specializeLabels (((universalGrammar V (State V s) (k+1)).eval (Fin.last k) 0).coeff e.val)
    = c.polynomial.coeff e.val
  rw [g.specialize_coefficient]
  have h : g.eval (Fin.last k) 0 = homogeneousComponent (k + 1) c.polynomial :=
    hg (Fin.last k)
  exact (congrArg (fun p : MvPolynomial V K => p.coeff e.val) h).trans
    (congrFun (coeffVector_homogeneousComponent (k + 1) c.polynomial) e)

/-- A border-size bound places the whole coefficient vector in the table's image closure. -/
theorem geometricApprox_mem_tableClosure {K : Type*} [Field K] (V : Type*) [Fintype V]
    {k s : ℕ} {p : MvPolynomial V K} (hp : geometricApprox (k + 1) s p) :
    coeffVector (k + 1) p ∈ imageClosure (Set.range
      (fun v : GrammarLabel V (State V s) (k + 1) → K =>
        fun e => eval₂ (Int.castRingHom K) v (table V k s e))) :=
  imageClosure_mono (circuitImage_subset V k s) hp

end ParseTable

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchWeights
section
/-! # Binary parameter factors for a batch of coefficient queries

In Lemma 2.3 each parameter has one unary factor per count bit for the entire
batch. Sorting and checking the records must preserve the multiplicities in the
sum below. No parameter value is copied once per occurrence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open MvPolynomial VPVNP VPVNP.ParseGrammar
open scoped Classical

/-- The contribution of the low `w` bits of a natural number to its binary value. -/
private theorem low_sum (a w : ℕ) :
    (∑ j ∈ Finset.range w, if a.testBit j then 2 ^ j else 0) = a % 2^w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have expand := Nat.mod_add_div (a % (2^w * 2)) (2^w)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), Nat.mod_mul_right_div_self] at expand
    have bound := Nat.mod_lt (a / 2^w) (by decide : 0 < 2)
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases he : a / 2^w % 2 = 1
    · simpa [he] using expand
    · have hz : a / 2^w % 2 = 0 := by omega
      simpa [hz] using expand

/-- The product of unary weights for a fixed parameter reads exactly its count. -/
theorem prod_unary {R : Type*} [CommMonoid R] (z : R) {w a : ℕ} (ha : a < 2 ^ w) :
    (∏ j : Fin w, if a.testBit j.val then z ^ (2 ^ j.val) else 1) = z ^ a := by
  rw [Fin.prod_univ_eq_prod_range (fun j => if a.testBit j then z ^ (2^j) else 1)]
  convert (Finset.prod_pow_eq_pow_sum (Finset.range w)
    (fun j => if a.testBit j then 2^j else 0) z) using 1
  · apply Finset.prod_congr rfl
    intro j _
    split <;> simp
  · rw [low_sum, Nat.mod_eq_of_lt ha]

variable {H : Type*} [Fintype H] {m n r : ℕ}

/-- Histogram of the parameter uses in the whole ordered batch. -/
noncomputable def counts (d : Fin n) (h : H) (x : Fin r → Fin m → Bool)
    (p : ∀ i, ParseChoice H d (x i)) : GrammarLabel (Fin m × Bool) H n →₀ ℕ :=
  ∑ i, histogram d h (p i).1

/-- No count exceeds the total number of parse nodes in the batch. -/
theorem count_le (d : Fin n) (h : H) (x : Fin r → Fin m → Bool)
    (p : ∀ i, ParseChoice H d (x i)) (j : GrammarLabel (Fin m × Bool) H n) :
    counts d h x p j ≤ r * (2*d.val + 1) := by
  classical
  rw [counts, Finsupp.finsetSum_apply]
  calc
    _ ≤ ∑ _ : Fin r, (2*d.val + 1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← histogram_sum d h (p i).1]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ = _ := by simp

/-- Multiplying full-batch query polynomials and expanding gives one monomial for each
ordered tuple of valid parses, with its original multiplicity. -/
theorem product_eq_sum (d : Fin n) (h : H) (x : Fin r → Fin m → Bool) :
    (∏ i, labelQuery d h (x i)) =
      ∑ p : ∀ i, ParseChoice H d (x i), monomial (counts d h x p) (1 : ℤ) := by
  classical
  simp only [labelQuery_eq_sum_histogram, Fintype.prod_sum, counts, monomial_sum_one]

/-- Lemma 2.3's parameter weights: each pair of a parameter and count bit appears at a
single fixed position, irrespective of how many occurrences chose that parameter. -/
theorem product_eq_binary_weights (d : Fin n) (h : H) (x : Fin r → Fin m → Bool) :
    let w := Nat.clog 2 (r * (2*d.val + 1) + 1)
    (∏ i, labelQuery d h (x i)) =
      ∑ p : ∀ i, ParseChoice H d (x i), ∏ j : GrammarLabel (Fin m × Bool) H n, ∏ b : Fin w,
        if (counts d h x p j).testBit b.val then
          (X j : MvPolynomial _ ℤ) ^ (2 ^ b.val) else 1 := by
  classical
  dsimp only
  rw [product_eq_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [monic_monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine Finset.prod_congr rfl fun j _ => (prod_unary _ ?_).symm
  exact (Nat.lt_succ_of_le (count_le d h x p j)).trans_le (Nat.le_pow_clog (by decide) _)

end ParseBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSubstitution
section
/-!
# Substitution in the signed contraction

The two physical contractions in (11.1) have the same topology. A link has a
single summation index, a literal has its prescribed value, and a pin bit is
read at its prescribed processor position. The full degree-component table
is kept until the substitution into the query polynomial.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial
open scoped BigOperators Classical

/-- A physical bit position holds a literal, a bit from the extra pin field,
or a link shared with another processor. -/
inductive InputSlot (Pin Wire : Type*) where
  | literal (bit : Bool)
  | pin (index : Pin)
  | link (index : Wire)

/-- Read one physical input position for a fixed pin and link assignment. -/
def InputSlot.read {Pin Wire : Type*} (pins : Pin → Bool) (links : Wire → Bool) :
    InputSlot Pin Wire → Bool
  | .literal bit => bit
  | .pin i => pins i
  | .link i => links i

variable {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc] {n : ℕ}

/-- A link assignment and pin value address one coefficient of the full
degree-`n` table at each processor. -/
noncomputable def pairedQuery (layout : Proc → Fin n → InputSlot Pin Wire)
    (pins : Pin → Bool) (links : Wire → Bool) (proc : Proc) :
    DegreeMonomial (Fin n × Bool) n :=
  ⟨VPVNP.pairedExponent (fun j => (layout proc j).read pins links),
    by simp [VPVNP.pairedExponent, Finsupp.degree_single]⟩

/-- The integer live value `Z` includes the signs and the actual clock in
each processor's universal machine. -/
noncomputable def signedContraction (layout : Proc → Fin n → InputSlot Pin Wire)
    (pins : Pin → Bool) : ℤ :=
  ∑ links, ∏ proc, signedCount (fun j => (layout proc j).read pins links)

/-- Expanding each processor into its canonical choices recovers the signed
sum over the physical links and independent local machine paths. -/
theorem signedContraction_eq_paths (layout : Proc → Fin n → InputSlot Pin Wire)
    (pins : Pin → Bool) :
    signedContraction layout pins =
      ∑ links, ∑ w : Proc → Fin (n ^ 100) → Bool,
        ∏ proc, signedWitness (fun j => (layout proc j).read pins links) (w proc) := by
  simp only [signedContraction, signedCount_eq_sum_witnesses, Fintype.prod_sum]

/-- The live contraction is the evaluation of exactly the polynomial used
for substitution, at the coefficients of the signed universal family. -/
theorem live_eq_eval {K : Type*} [CommRing K]
    (layout : Proc → Fin n → InputSlot Pin Wire) (pins : Pin → Bool) :
    (signedContraction layout pins : K) =
      eval (coeffVector n (map (Int.castRingHom K) (Pstar n)))
        (queryPolynomial K (pairedQuery layout pins)) := by
  rw [eval_queryPolynomial]
  simp [signedContraction, coeffVector, pairedQuery, coeff_map]

/-- For each pin, compose its query polynomial with the universal integral
parse table and then take coefficients in the chosen characteristic. -/
noncomputable def substituted (K : Type*) [CommRing K] (k s : ℕ)
    (layout : Proc → Fin (k + 1) → InputSlot Pin Wire) (pins : Pin → Bool) :
    MvPolynomial
      (VPVNP.GrammarLabel (Fin (k + 1) × Bool) (ParseTable.State (Fin (k + 1) × Bool) s) (k + 1)) K :=
  ∑ links, ∏ proc,
    map (Int.castRingHom K) (ParseTable.table _ k s (pairedQuery layout pins links proc))

/-- Each processor contributes one coordinate of degree at most `2n−1`,
where `n=k+1`, before the links are summed. -/
theorem substituted_degree_le (K : Type*) [CommRing K] (k s : ℕ)
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) :
    (substituted K k s layout pins).totalDegree ≤ Fintype.card Proc * (2*k+1) := by
  apply totalDegree_finsetSum_le
  intro links _
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _proc : Proc, (2*k+1) := by
      apply Finset.sum_le_sum
      intro proc _
      let f := ParseTable.table _ k s (pairedQuery layout pins links proc)
      have hmap : (map (Int.castRingHom K) f).totalDegree ≤ f.totalDegree :=
        Finset.sup_mono (support_map_subset _ _)
      exact hmap.trans (ParseTable.coordinate_degree ..)
    _ = _ := by simp

/-- The bound `L = R h (2^b−1)` chosen in Section 11 covers each full row
polynomial using the prescribed exponent width. -/
theorem substituted_degree_budget (K : Type*) [CommRing K] (k s r R h : ℕ) (hh : 1 ≤ h)
    (layout : (Fin R × Fin r) → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) :
    (substituted K k s layout pins).totalDegree ≤
      R * h * (2 ^ Nat.clog 2 (r * (2*k+1) + 1) - 1) := by
  apply (substituted_degree_le ..).trans
  have hclog := Nat.le_pow_clog (by decide : 1 < 2) (r * (2*k+1) + 1)
  have hw : r * (2*k+1) ≤ 2 ^ Nat.clog 2 (r * (2*k+1) + 1) - 1 := by omega
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_assoc]
  exact (Nat.mul_le_mul_left _ hw).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hh))

/-- Evaluating a substituted contraction at one assignment of the table
parameters gives the evaluation of its query polynomial on the table output. -/
theorem eval_substituted {K : Type*} [CommRing K] (k s : ℕ)
    (layout : Proc → Fin (k + 1) → InputSlot Pin Wire) (pins : Pin → Bool)
    (v : VPVNP.GrammarLabel (Fin (k + 1) × Bool)
      (ParseTable.State (Fin (k + 1) × Bool) s) (k + 1) → K) :
    eval v (substituted K k s layout pins) =
      eval (fun e => eval₂ (Int.castRingHom K) v (ParseTable.table _ k s e))
        (queryPolynomial K (pairedQuery layout pins)) := by
  simp only [substituted, map_sum, map_prod, eval_map, eval_queryPolynomial]

/-- If the signed polynomial is in the border image, all live pin values
belong *jointly* to the closure of the substituted contractions. One common
parameter assignment supplies every coordinate of that image. -/
theorem live_mem_substitutedClosure {K : Type*} [Field K] {k s : ℕ}
    (layout : Proc → Fin (k + 1) → InputSlot Pin Wire)
    (h : geometricApprox (k + 1) s (map (Int.castRingHom K) (Pstar (k + 1)))) :
    (fun pins => (signedContraction layout pins : K)) ∈
      imageClosure (Set.range (fun v pins => eval v (substituted K k s layout pins))) := by
  have htable := ParseTable.geometricApprox_mem_tableClosure _ h
  have hjoint := imageClosure_polynomial htable
    (fun pins => queryPolynomial K (pairedQuery layout pins))
  simp_rw [← live_eq_eval] at hjoint
  apply imageClosure_mono _ hjoint
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact ⟨v, funext (eval_substituted k s layout · v)⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueDiagonalRow
section
/-!
# The row equation of the boundary diagonal

Each substituted signed contraction is a polynomial in the *regular outputs*
of the chart. Applying the branch pin to its monomials produces the row
equation with the actual signed live value. The residue is taken only after
the complete contraction has been formed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Residue ResiduePins Module Matrix MvPolynomial
open scoped BigOperators Matrix

variable {σ ι β E κ : Type*} [Field E] [Field κ] [Fintype σ] [Fintype β] [Fintype ι]
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) κ]

/-- A matrix equality from the residue construction gives the scalar equation
on any substituted row, in terms of the entry evaluator on that row. -/
theorem pinRow_of_action (B : Basis β (ZMod p) E) (H q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (Ω : Index β σ H → ZMod p)
    (A : MvPolynomial σ E) (z : ZMod p) (i : Index β σ H)
    (ha : (∑ μ ∈ A.support, weights B H q hq g (.id E)
      (Residue.mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω = z • Ω) :
    ∑ h, pinEntry (entryWeight p B H q hq g) i h A * Ω h = z * Ω i := by
  have he := congrFun ha i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Pi.smul_apply,
    smul_eq_mul] at he
  have hμ : parameterShift = (fun μ : σ →₀ ℕ => Residue.mixedIndex (polynomialIndex μ)) := by
    funext μ i
    cases i <;> rfl
  simpa only [pinEntry_eq_support_sum, entryWeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    hμ] using he

/-- Parameters of the full parse table for the paired signed family. -/
abbrev PairedParameters (k s : ℕ) :=
  VPVNP.GrammarLabel (Fin (k+1) × Bool) (ParseTable.State (Fin (k+1) × Bool) s) (k+1)

/-- Applying Lemma 10.1 to the actual polynomial of (11.1) gives the row tested
against the signed live contraction. The same chart and pin may be used for every
choice of layout and literal/pin bits. -/
theorem signed_pinRow {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc] (k s : ℕ)
    (φ : E →+* LaurentSeries κ) (v : PairedParameters k s → LaurentSeries κ)
    (B : Basis β (ZMod p) E) (H L q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option (PairedParameters k s)) E)
    (Ω : Index β (PairedParameters k s) H → ZMod p)
    (hpin : ∀ A : MvPolynomial (PairedParameters k s) E, A.totalDegree ≤ L →
      ∀ z : ZMod p, 0 ≤ (eval₂ φ v A).order →
      (eval₂ φ v A).coeff 0 = algebraMap (ZMod p) κ z →
      (∑ μ ∈ A.support, weights B H q hq g (.id E) (Residue.mixedIndex (polynomialIndex μ))
        (A.coeff μ)) *ᵥ Ω = z • Ω)
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool)
    (hL : (substituted E k s layout pins).totalDegree ≤ L)
    (hy : ∀ e, 0 ≤ (eval₂ (Int.castRingHom (LaurentSeries κ)) v (ParseTable.table _ k s e)).order)
    (hc : ∀ e, (eval₂ (Int.castRingHom (LaurentSeries κ)) v (ParseTable.table _ k s e)).coeff 0 =
      algebraMap (ZMod p) κ (coeffVector (k+1) (map (Int.castRingHom (ZMod p)) (Pstar (k+1))) e))
    (i : Index β (PairedParameters k s) H) :
    ∑ h, pinEntry (entryWeight p B H q hq g) i h (substituted E k s layout pins) * Ω h =
      (signedContraction layout pins : ZMod p) * Ω i := by
  let Y (e : DegreeMonomial (Fin (k+1) × Bool) (k+1)) :=
    map (Int.castRingHom E) (ParseTable.table _ k s e)
  let c := coeffVector (k+1) (map (Int.castRingHom (ZMod p)) (Pstar (k+1)))
  let Q := queryPolynomial (ZMod p) (pairedQuery layout pins)
  have hY (e) : eval₂Hom φ v (Y e) = eval₂ (Int.castRingHom (LaurentSeries κ)) v
      (ParseTable.table _ k s e) := by
    change eval₂ φ v (map _ _) = _
    rw [eval₂_map, Subsingleton.elim (φ.comp (Int.castRingHom E)) (Int.castRingHom (LaurentSeries κ))]
  have hA := substituted_output_specializes p (algebraMap (ZMod p) κ) φ (algebraMap (ZMod p) E)
    v Y c (fun e => (hY e).symm ▸ hy e) (fun e => (hY e).symm ▸ hc e) Q
  have hs : eval₂Hom (C.comp (algebraMap (ZMod p) E)) Y Q = substituted E k s layout pins :=
    substitute_queryPolynomial _ _ _
  dsimp only at hA
  rw [hs, show eval c Q = (signedContraction layout pins : ZMod p) from (live_eq_eval ..).symm] at hA
  exact pinRow_of_action p B H q hq g Ω _ _ i (hpin _ hL _ hA.1 hA.2)

end Diagonal

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMTapeUnaryWord
section


/-!
# Preparing the length and the unit as padded binary words

The input is a unary tally of the physical input length. A fixed control
allocates two words, adding a group of `p+1` zero bits to each word for every
mark and one further group. It sets the unit word's low bit and increments
the length word once for each saved mark. All data-dependent loops operate
on individual stack cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.UnaryWord

/-- Stacks for a unary source tally, pending increments, padded binary length and unit words,
and arithmetic scratch. -/
inductive Port where
  | src | pending | number | unit | tmp
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Control states for allocating both padded words, setting the unit bit, and counting the
saved unary marks into the length word. -/
inductive Phase (p : ℕ) where
  | alloc (remaining : Fin (p+2))
  | allocUnit (remaining : Fin (p+2))
  | next | save
  | unitHead | unitOne | count
  | add (carry : Bool) | emit (sum carry : Bool)
  | restore | put (b : Bool) | done
  deriving DecidableEq, Fintype

/-- Allocate padded zero words in groups of the parameter plus one bits, set the unit to one,
and increment the length word for each unary mark. -/
def code (p : ℕ) : StackCode Port (Phase p)
  | .alloc i => if h : i.val = 0 then .goto .next
    else .push .number false (.allocUnit ⟨i.val-1, by have := i.isLt; omega⟩)
  | .allocUnit i => .push .unit false (.alloc i)
  | .next => .pop .src fun b ↦ b.elim .unitHead (fun _ ↦ .save)
  | .save => .push .pending true (.alloc (Fin.last (p+1)))
  | .unitHead => .pop .unit (fun _ ↦ .unitOne)
  | .unitOne => .push .unit true .count
  | .count => .pop .pending fun b ↦ b.elim .done (fun _ ↦ .add true)
  | .add c => .pop .number fun b ↦ b.elim .restore (fun d ↦ .emit (d ^^ c) (d && c))
  | .emit b c => .push .tmp b (.add c)
  | .restore => .pop .tmp fun b ↦ b.elim .count .put
  | .put b => .push .number b .restore
  | .done => .halt true

/-- Assign the supplied bit lists to the source, pending, length, unit, and temporary stacks. -/
def store (src pending number unit tmp : List Bool) : Stacks Port
  | .src => src
  | .pending => pending
  | .number => number
  | .unit => unit
  | .tmp => tmp

private theorem update_store (s a x u t v : List Bool) (k : Port) :
    Function.update (store s a x u t) k v = match k with
      | .src => store v a x u t
      | .pending => store s v x u t
      | .number => store s a v u t
      | .unit => store s a x v t
      | .tmp => store s a x u v := by
  funext i
  cases k <;> cases i <;> simp [store]

local macro "unary_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [store, update_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none])

abbrev ones (n : ℕ) := List.replicate n true
private abbrev zeros (n : ℕ) := List.replicate n false

private theorem alloc_run (p k : ℕ) (hk : k ≤ p+1) (s a x u : List Bool) :
    StackRuns (code p) (2*k+1) (.alloc ⟨k, by omega⟩) (store s a x u []) .next
      (store s a (zeros k ++ x) (zeros k ++ u) []) := by
  induction k generalizing x u with
  | zero => exact .cons (.goto (by simp [code])) (.nil ..)
  | succ k ih =>
    have hc : code p (.alloc ⟨k+1, by omega⟩) = .push .number false (.allocUnit ⟨k, by omega⟩) := by
      simp [code]
    simp only [Nat.mul_succ]
    refine .cons (.push hc) ?_
    simp only [store, update_store]
    unary_step
    simpa only [zeros, List.replicate_succ', List.append_assoc, List.singleton_append] using
      ih (by omega) (false :: x) (false :: u)

/-- Stack steps from the initial allocation to the instruction that sets the unit bit. -/
def allocWork (p n : ℕ) := (n+1)*(2*(p+1)+1) + 2*n + 1

private theorem prepare_run (p n : ℕ) (a x u : List Bool) :
    StackRuns (code p) (allocWork p n) (.alloc (Fin.last (p+1))) (store (ones n) a x u [])
      .unitHead (store [] (ones n ++ a) (zeros ((p+1)*(n+1)) ++ x) (zeros ((p+1)*(n+1)) ++ u) []) := by
  induction n generalizing a x u with
  | zero =>
    have h := alloc_run p (p+1) le_rfl [] a x u
    have hnext : StackRuns (code p) 1 .next (store [] a (zeros (p+1) ++ x) (zeros (p+1) ++ u) [])
        .unitHead (store [] a (zeros (p+1) ++ x) (zeros (p+1) ++ u) []) := by
      unary_step
      exact .nil ..
    simpa [allocWork, ones, Fin.last] using h.trans hnext
  | succ n ih =>
    let x' := zeros (p+1) ++ x
    let u' := zeros (p+1) ++ u
    have h := alloc_run p (p+1) le_rfl (ones (n+1)) a x u
    have hsave : StackRuns (code p) 2 .next (store (true :: ones n) a x' u' [])
        (.alloc (Fin.last (p+1))) (store (ones n) (true :: a) x' u' []) := by
      unary_step
      unary_step
      exact .nil ..
    have htotal := (h.trans hsave).trans (ih (true :: a) x' u')
    have hc : (2*(p+1)+1 + 2) + allocWork p n = allocWork p (n+1) := by
      unfold allocWork
      ring
    rw [hc] at htotal
    simpa only [zeros, Nat.mul_succ (p+1) (n+1), List.replicate_add, List.append_assoc,
      ones, List.replicate_succ', List.singleton_append, x', u', Fin.last] using htotal

private theorem add_run (p : ℕ) (carry : Bool) (src pending x unit tmp : List Bool) :
    StackRuns (code p) (2*x.length+1) (.add carry) (store src pending x unit tmp) .restore
      (store src pending [] unit ((incScan carry x).1.reverse ++ tmp)) := by
  induction x generalizing carry tmp with
  | nil => unary_step; exact .nil ..
  | cons b x ih =>
    simp only [List.length_cons, Nat.mul_succ, incScan, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    unary_step
    unary_step
    exact ih (b && carry) ((b ^^ carry) :: tmp)

private theorem restore_run (p : ℕ) (src pending x unit tmp : List Bool) :
    StackRuns (code p) (2*tmp.length+1) .restore (store src pending x unit tmp)
      .count (store src pending (tmp.reverse ++ x) unit []) := by
  induction tmp generalizing x with
  | nil => unary_step; exact .nil ..
  | cons b tmp ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    unary_step
    unary_step
    exact ih (b :: x)

theorem count_run (p k : ℕ) (src x u : List Bool) (hfit : TapeWord.value x + k < 2^x.length) :
    ∃ result, result.length = x.length ∧ TapeWord.value result = TapeWord.value x + k ∧
      StackRuns (code p) (k*(4*x.length+3)+1) .count (store src (ones k) x u [])
        .done (store src [] result u []) := by
  induction k generalizing x with
  | zero =>
    refine ⟨x, rfl, (Nat.add_zero _).symm, ?_⟩
    simp only [Nat.zero_mul]
    unary_step
    exact .nil ..
  | succ k ih =>
    let y := (incScan true x).1
    have hlen : y.length = x.length := incScan_length ..
    have hval : TapeWord.value y = TapeWord.value x + 1 := incScan_value_of_lt _ _ (by
      simp only [Bool.toNat_true]
      omega)
    have hfit' : TapeWord.value y + k < 2^y.length := by rw [hlen, hval]; omega
    obtain ⟨r, hr, hv, htail⟩ := ih y hfit'
    refine ⟨r, hr.trans hlen, by omega, ?_⟩
    have ha := add_run p true src (ones k) x u []
    have hb := restore_run p src (ones k) [] u y.reverse
    simp only [List.append_nil] at ha
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil, hlen] at hb
    rw [hlen] at htail
    rw [show (k+1)*(4*x.length+3)+1 = ((2*x.length+1)+(2*x.length+1)+(k*(4*x.length+3)+1))+1 by
      ring]
    change StackRuns _ _ _ (store src (true :: ones k) x u []) _ _
    unary_step
    exact (ha.trans hb).trans htail

/-- Enter the counting loop with an already allocated zero word. Each saved
mark increments that word. The source and unit stacks pass through intact. -/
theorem count_fixed (p w k : ℕ) (src unit : List Bool) (hk : k < 2^w) :
    StackRuns (code p) (k*(4*w+3)+1) .count
      (store src (List.replicate k true) (List.replicate w false) unit []) .done
      (store src [] (BurstRAM.wordBits (Fin.ofNat (2^w) k)) unit []) := by
  obtain ⟨z,hl,hv,h⟩ := count_run p k src (zeros w) unit (by simpa [zeros] using hk)
  simp only [zeros, List.length_replicate, zeros_value, Nat.zero_add] at hl hv h
  have hz : z = BurstRAM.wordBits (Fin.ofNat (2^w) k) :=
    TapeWord.eq_of_length_value (by simpa using hl)
      (by simpa [TapeWord.value_wordBits, Fin.val_ofNat, Nat.mod_eq_of_lt hk] using hv)
  simpa only [hz] using h

/-- Allocate the two words, set the unit's low bit, and scan both directions
through the length word once per input mark. -/
def work (p n : ℕ) : ℕ := allocWork p n + 2 + (n*(4*width p n+3)+1)

/-- The degree of the instruction bound is independent of the fixed
program parameter `p`. -/
theorem work_le (p n : ℕ) : work p n ≤ 12*(p+1)*(n+1)^2 := by
  simp only [work, allocWork, width]
  nlinarith only [Nat.zero_le (p*n), Nat.zero_le (p*n*n), Nat.zero_le (n*n), Nat.zero_le p, Nat.zero_le n]

/-- Starting with only the unary tally, prepare the two fixed-width words.
Their width, including all padding cells, is `(p+1)*(n+1)`. -/
theorem runs (p n : ℕ) :
    StackRuns (code p) (work p n) (.alloc (Fin.last (p+1))) (store (List.replicate n true) [] [] [] [])
      .done (store [] [] (BurstRAM.wordBits (inputWord p n)) (BurstRAM.wordBits (unitWord p n)) []) := by
  let W := width p n
  let u := BurstRAM.wordBits (unitWord p n)
  have hw : 0 < W := width_pos p n
  have hz : zeros W = false :: zeros (W-1) := by
    calc
      zeros W = zeros ((W-1)+1) := congrArg zeros (by omega)
      _ = _ := List.replicate_succ
  have hset : StackRuns (code p) 2 .unitHead (store [] (ones n) (zeros W) (zeros W) [])
      .count (store [] (ones n) (zeros W) u []) := by
    rw [show u = true :: zeros (W-1) from (unit_wordBits p n).symm]
    have h : StackRuns (code p) 2 .unitHead (store [] (ones n) (zeros W) (false :: zeros (W-1)) [])
        .count (store [] (ones n) (zeros W) (true :: zeros (W-1)) []) := by
      unary_step
      unary_step
      exact .nil ..
    simpa only [← hz] using h
  have hprep := prepare_run p n [] [] []
  simp only [List.append_nil] at hprep
  have hfit : TapeWord.value (zeros W) + n < 2 ^ (zeros W).length := by
    simpa [zeros, W] using (inputWord p n).isLt
  obtain ⟨r, hr, hv, hcount⟩ := count_run p n [] (zeros W) u hfit
  simp only [zeros, List.length_replicate, zeros_value, Nat.zero_add] at hr hv hcount
  have he : r = BurstRAM.wordBits (inputWord p n) :=
    TapeWord.eq_of_length_value (by simpa using hr) (by simpa [TapeWord.value_wordBits] using hv)
  rw [he] at hcount
  exact (hprep.trans hset).trans hcount

end RAMTape.UnaryWord

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMValidatorPost
section


/-!
# Deterministic memory pass of the site validator

After a successful bucket simulation, the site fills its sorting buffer from
its header and the returned reports. It runs the bitonic layers on the incident
bit vector and checks every read and the outgoing last physical slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMLayout RAMSort RAMMemory

variable {d e w : ℕ}

/-- This computation accesses just the local header, reports, and incident
array. Its result includes the work on malformed sorting fields. -/
def checkSiteMemory (hw : 2 ≤ w) (v : Fin (2^d)) (header : Word w) (raw : ℕ → Bool)
    (edges : SiteSuccessors w) (rs : List (Report w)) : Bool × ℕ :=
  let records := recordBuffer e v.val header edges.input.cost rs
  let sorted := scanSort hw raw v records.1
  let boundary := RAMBoundary.scan edges.received
    (if v.val+1 < 2^d then some edges.sent else none) (fun i => (sorted.block i).record)
  (sorted.ok && boundary.1, records.2 + sorted.steps + boundary.2 + 8)

theorem checkSiteMemory_iff (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : SendArrays d (2^e) w)
    (v : Fin (2^d)) (header : ℕ → Word w) (initial : Word w) (edges : SiteSuccessors w)
    (he : edges.Spec hw hc initial v a) (rs : List (Report w)) :
    (checkSiteMemory (e := e) hw v (header v) (sortIncident a v) edges rs).1 = true ↔
      SortCanonical hw hc a v ∧ MemoryAt (unpackMessages (parseMessages hw hc a)).memory v
        (localRecords header e v.val edges.input.cost rs) := by
  let records := localRecords header e v.val edges.input.cost rs
  let m := (unpackMessages (parseMessages hw hc a)).memory
  let sorted := scanStages hw (sortIncident a v) v (phases ((2+e)+d) ((2+e)+d) le_rfl) records
  simp only [checkSiteMemory, recordBuffer_data, Bool.and_eq_true, scanSort_ok, scanSort_block, he.received_eq, he.sent_eq]
  change (sorted.ok = true ∧ _) ↔ SortCanonical hw hc a v ∧ MemoryAt m v records
  rw [sortScan_messages hw hc a v records, RAMBoundary.scan_spec (Nat.two_pow_pos _)]
  constructor
  · rintro ⟨⟨hcan, hsort⟩, hbound⟩
    rw [sortScan_output hw hc a v records hcan] at hbound
    exact ⟨hcan, hsort, hbound⟩
  · rintro ⟨hcan, hsort, hbound⟩
    rw [sortScan_output hw hc a v records hcan]
    exact ⟨⟨hcan, hsort⟩, hbound⟩

/-- The memory pass runs only after the bucket simulation succeeded. Its
bound needs no validity hypothesis on the sorting or successor bits. -/
theorem checkSiteMemory_work {C : Type*} {P : Program w C} {fuel : ℕ} (hw : 2 ≤ w)
    (v : Fin (2^d)) (header : Word w) (raw : ℕ → Bool) (edges : SiteSuccessors w)
    (rs : List (Report w)) (hs : SiteRun P fuel (2^d) (2^e) v.val edges.input rs) :
    (checkSiteMemory (e := e) hw v header raw edges rs).2 ≤
      90 + (2 * 2^e) * (12 * fuel + 9) + 64 * (4 * 2^e) +
        (((2+e)+d)+1).choose 2 * (4*2^e * (1024*(w+1)) + 9) := by
  let records := recordBuffer e v.val header edges.input.cost rs
  let sorted := scanSort hw raw v records.1
  have hr := recordBuffer_work header hs
  have hsort := scanSort_cost hw raw v records.1
  have hb := RAMBoundary.scan_cost edges.received
    (if v.val+1 < 2^d then some edges.sent else none) (fun i => (sorted.block i).record)
  change records.2 ≤ _ at hr
  change sorted.steps ≤ _ at hsort
  rw [record_width] at hsort
  conv_rhs at hb => rw [record_width]
  change records.2 + sorted.steps + (RAMBoundary.scan edges.received
    (if v.val+1 < 2^d then some edges.sent else none) (fun i => (sorted.block i).record)).2 + 8 ≤ _
  omega

end BurstRAM

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0182
section


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowAddress
section
/-! # The bitonic sorter’s finite row-address machine

The global wire has the row bits followed by the site bits in little-endian
order. The phase and stride are unary counters on the tape. Two indexed reads
supply the direction. A third pass toggles the stride bit within the row, if
present, and converts the resulting offset to a unary record count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRowAddress

open BurstRAM TapeWord

/-- The phase and stride bit positions queried in the global wire address to determine the
comparator orientation. -/
inductive Axis where | phase | stride
  deriving DecidableEq

instance : Fintype Axis := derive_fintype% _

/-- Ports for the row and site indices, stage parameters, orientation and partner decisions,
and scratch for bit scans and unary conversion. -/
inductive Port where
  | row | site | index (axis : Axis) | orientation | offset | localFlag
  | observed (axis : Axis) | bits | count | rev | tmp
  deriving DecidableEq, Fintype

/-- The unary index of the phase bit to read from the concatenated row and site address. -/
abbrev Port.phase : Port := .index .phase
/-- The unary index of the stride bit used for both orientation and partner selection. -/
abbrev Port.stride : Port := .index .stride

abbrev marks (n : ℕ) := List.replicate n true

structure Work where
  observed : Axis → List Bool := fun _ => []
  orientation : List Bool := []
  localFlag : List Bool := []
  offset : ℕ := 0
  bits : List Bool := []
  count : List Bool := []
  rev : List Bool := []

def number (a j : ℕ) : Axis → ℕ
  | .phase => a
  | .stride => j

def frame (row site : List Bool) (a j : ℕ) (s : Work) : Stacks Port
  | .row => row
  | .site => site
  | .index ax => marks (number a j ax)
  | .observed ax => s.observed ax
  | .orientation => s.orientation
  | .offset => marks s.offset
  | .localFlag => s.localFlag
  | .bits => s.bits
  | .count => s.count
  | .rev => s.rev
  | .tmp => []

def copy (src dst : Port) := SuccessorFields.prependCopy src dst .tmp

private theorem copy_run (src dst : Port) (hd : src ≠ dst) (hs : src ≠ .tmp) (ht : dst ≠ .tmp)
    (s : Stacks Port) (h : s .tmp = []) :
    (copy src dst).Runs (5*(s src).length+2) s (Function.update s dst (s src ++ s dst)) :=
  SuccessorFields.prependCopy_runs _ _ _ hd hs ht s h

def scanPorts (flag : Port) : IndexScan.Port → Port
  | .bits => .bits
  | .count => .count
  | .rev => .rev
  | .flag => flag

def readWire (axis : Axis) : FiniteRoutine Port :=
  (((copy .site .bits).followedBy (copy .row .bits)).followedBy
    (copy (.index axis) .count)).followedBy ((IndexScan.routine false).onPorts (scanPorts (.observed axis)))

private theorem readWire_run (axis : Axis) (row site : List Bool) (a j : ℕ) (obs : Axis → List Bool)
    (ho : obs axis = []) :
    let k := number a j axis
    let g := value (row ++ site)
    ∃ t ≤ 8*(row.length+site.length)+6*k+9, (readWire axis).Runs t
      (frame row site a j {observed := obs})
      (frame row site a j {observed := Function.update obs axis [g.testBit k]}) := by
  let k := number a j axis
  let F := frame row site a j
  let s₀ : Work := {observed := obs}
  let s₁ := {s₀ with bits := site}
  let s₂ := {s₁ with bits := row ++ site}
  let s₃ := {s₂ with count := marks k}
  let s₄ : Work := {observed := Function.update obs axis [(value (row ++ site)).testBit k]}
  have c₁ := copy_run .site .bits (by decide) (by decide) (by decide) (F s₀) rfl
  have c₂ := copy_run .row .bits (by decide) (by decide) (by decide) (F s₁) rfl
  have c₃ := copy_run (.index axis) .count (by intro h; cases h) (by intro h; cases h) (by decide) (F s₂) rfl
  have e₁ : Function.update (F s₀) Port.bits (site ++ []) = F s₁ := by
    funext p; cases p <;> simp [F, s₀, s₁, frame, Function.update]
  have e₂ : Function.update (F s₁) Port.bits (row ++ site) = F s₂ := by
    funext p; cases p <;> rfl
  have e₃ : Function.update (F s₂) Port.count (marks k ++ []) = F s₃ := by
    funext p; cases p <;> simp [F, s₂, s₃, frame, Function.update]
  change (copy ..).Runs (5*site.length+2) (F s₀) (Function.update (F s₀) .bits (site ++ [])) at c₁
  change (copy ..).Runs (5*row.length+2) (F s₁) (Function.update (F s₁) .bits (row ++ site)) at c₂
  change (copy ..).Runs (5*(marks k).length+2) (F s₂) (Function.update (F s₂) .count (marks k ++ [])) at c₃
  rw [e₁] at c₁
  rw [e₂] at c₂
  rw [e₃, List.length_replicate] at c₃
  obtain ⟨n, hn, hscan⟩ := IndexScan.runs false k (row ++ site)
  have scan : ((IndexScan.routine false).onPorts (scanPorts (.observed axis))).Runs n (F s₃) (F s₄) := by
    apply FiniteRoutine.runs_onPorts_framed _ (by intro x y h; cases x <;> cases y <;> simp_all [scanPorts]) hscan
    · intro p; cases p <;> first | rfl | exact ho
    · intro p; cases p <;> first | rfl | exact Function.update_self ..
    · intro p h
      cases p with
      | observed z =>
        exact Function.update_of_ne (by intro e; subst z; exact h .flag rfl) ..
      | bits => exact (h .bits rfl).elim
      | count => exact (h .count rfl).elim
      | row | site | index | orientation | offset | localFlag | rev | tmp => rfl
  refine ⟨_, ?_, ((c₁.followedBy c₂).followedBy c₃).followedBy scan⟩
  simp only [List.length_append] at hn
  dsimp only [k] at *
  omega

inductive EqState where | phase | stride (x : Bool) | emit (b : Bool) | done
  deriving DecidableEq, Fintype

def eqCode : StackCode Port EqState
  | .phase => .pop (.observed .phase) fun x => .stride (x.getD false)
  | .stride x => .pop (.observed .stride) fun y => .emit (x == y.getD false)
  | .emit b => .push .orientation b .done
  | .done => .halt true

def equalBits : FiniteRoutine Port := FiniteRoutine.ofStackCode eqCode id .phase (· == .done)

private theorem equalBits_run (row site : List Bool) (a j : ℕ) (x y : Bool) :
    equalBits.Runs 3 (frame row site a j {observed := fun | .phase => [x] | .stride => [y]})
      (frame row site a j {orientation := [x == y]}) := by
  let F := frame row site a j
  let s₀ : Work := {observed := fun | .phase => [x] | .stride => [y]}
  let s₁ : Work := {observed := fun | .phase => [] | .stride => [y]}
  let s₂ : Work := {}
  let s₃ : Work := {orientation := [x == y]}
  have e₁ : Function.update (F s₀) (.observed .phase) [] = F s₁ := by
    funext p; cases p <;> first | rfl | rename_i k; cases k <;> rfl
  have e₂ : Function.update (F s₁) (.observed .stride) [] = F s₂ := by
    funext p; cases p <;> first | rfl | rename_i k; cases k <;> rfl
  have e₃ : Function.update (F s₂) Port.orientation [x == y] = F s₃ := by
    funext p; cases p <;> rfl
  have run : StackRuns eqCode 3 .phase (F s₀) .done (F s₃) := by
    refine .cons (.pop rfl) ?_
    change StackRuns eqCode 2 (.stride x) (Function.update (F s₀) (.observed .phase) []) _ _
    rw [e₁]
    refine .cons (.pop rfl) ?_
    change StackRuns eqCode 1 (.emit (x == y)) (Function.update (F s₁) (.observed .stride) []) _ _
    rw [e₂]
    refine .cons (.push rfl) ?_
    change StackRuns eqCode 0 .done (Function.update (F s₂) .orientation [x == y]) _ _
    rw [e₃]
    exact .nil ..
  exact FiniteRoutine.runs_ofStackCode_framed Function.injective_id rfl rfl
    (fun q h => by simp only [beq_iff_eq] at h; subst q; rfl) run (fun _ => rfl) (fun _ => rfl)
    (fun p h => (h p rfl).elim)

def unaryPorts : Unary.Port → Port
  | .bits => .rev
  | .out => .offset
  | .tmp => .tmp

def offsetRoutine : FiniteRoutine Port :=
  (((copy .row .bits).followedBy (copy .stride .count)).followedBy
    ((IndexScan.routine true).onPorts (scanPorts .localFlag))).followedBy (Unary.routine.onPorts unaryPorts)

private theorem offset_run (row site : List Bool) (a j : ℕ) (direction : Bool) :
    let peer := IndexScan.flip j row
    ∃ t ≤ 12*row.length+6*j+7*value peer+8, offsetRoutine.Runs t
      (frame row site a j {orientation := [direction]})
      (frame row site a j {orientation := [direction], offset := value peer, localFlag := [decide (j<row.length)]}) := by
  let F := frame row site a j
  let s₀ : Work := {orientation := [direction]}
  let s₁ := {s₀ with bits := row}
  let s₂ := {s₁ with count := marks j}
  let peer := IndexScan.flip j row
  let s₃ := {s₀ with localFlag := [decide (j < row.length)], rev := peer.reverse}
  let s₄ := {s₃ with offset := value peer, rev := []}
  have c₁ := copy_run .row .bits (by decide) (by decide) (by decide) (F s₀) rfl
  have c₂ := copy_run .stride .count (by decide) (by decide) (by decide) (F s₁) rfl
  have e₁ : Function.update (F s₀) Port.bits (row ++ []) = F s₁ := by
    funext p; cases p <;> simp [F, s₀, s₁, frame, Function.update]
  have e₂ : Function.update (F s₁) Port.count (marks j ++ []) = F s₂ := by
    funext p; cases p <;> simp [F, s₁, s₂, frame, Function.update]
  change (copy ..).Runs (5*row.length+2) (F s₀) (Function.update (F s₀) .bits (row ++ [])) at c₁
  change (copy ..).Runs (5*(marks j).length+2) (F s₁) (Function.update (F s₁) .count (marks j ++ [])) at c₂
  rw [e₁] at c₁
  rw [e₂, List.length_replicate] at c₂
  obtain ⟨n, hn, hscan⟩ := IndexScan.runs true j row
  have scan : ((IndexScan.routine true).onPorts (scanPorts .localFlag)).Runs n (F s₂) (F s₃) := by
    apply FiniteRoutine.runs_onPorts_framed _ (by intro x y h; cases x <;> cases y <;> simp_all [scanPorts]) hscan
    · intro p; cases p <;> rfl
    · intro p; cases p <;> rfl
    · intro p h; cases p <;> first | rfl | exact (h .bits rfl).elim | exact (h .count rfl).elim
                                         | exact (h .rev rfl).elim | exact (h .flag rfl).elim
  obtain ⟨u, hu, hunary⟩ := Unary.runs peer
  have un : (Unary.routine.onPorts unaryPorts).Runs u (F s₃) (F s₄) := by
    apply FiniteRoutine.runs_onPorts_framed _ (by intro x y h; cases x <;> cases y <;> simp_all [unaryPorts]) hunary
    · intro p; cases p <;> rfl
    · intro p; cases p <;> rfl
    · intro p h; cases p <;> first | rfl | exact (h .bits rfl).elim | exact (h .out rfl).elim
  refine ⟨_, ?_, ((c₁.followedBy c₂).followedBy scan).followedBy un⟩
  simp only [peer, IndexScan.length_flip] at hu
  omega

/-- All input-dependent parameters are bit stacks. The instruction table is fixed. -/
def routine : FiniteRoutine Port :=
  (((readWire .phase).followedBy (readWire .stride)).followedBy equalBits).followedBy offsetRoutine

/-- Initialize the row-address machine with the given row and site bits, unary phase and
stride, and empty work stacks. -/
def initial (row site : List Bool) (a j : ℕ) : Stacks Port := frame row site a j {}

/-- The three outputs are a one-bit orientation, a one-bit local stride indicator,
and the unary record offset. The original row, site and both counters are retained. -/
def final (row site : List Bool) (a j : ℕ) (keepMin localStride : Bool) (offset : ℕ) : Stacks Port :=
  frame row site a j {orientation := [keepMin], localFlag := [localStride], offset := offset}

theorem initial_port (row site : List Bool) (a j : ℕ) (p : Port) :
    initial row site a j p = match p with
      | .row => row
      | .site => site
      | .index .phase => List.replicate a true
      | .index .stride => List.replicate j true
      | _ => [] := by
  cases p <;> first | rfl | rename_i ax; cases ax <;> rfl

theorem final_port (row site : List Bool) (a j : ℕ) (keepMin localStride : Bool)
    (offset : ℕ) (p : Port) :
    final row site a j keepMin localStride offset p = match p with
      | .orientation => [keepMin]
      | .localFlag => [localStride]
      | .offset => List.replicate offset true
      | _ => initial row site a j p := by
  cases p <;> rfl

/-- Tick allowance for the indexed phase and stride reads and conversion of the possibly
toggled h-bit row index to a unary offset. -/
def budget (h d a j : ℕ) : ℕ := 28*h+16*d+6*a+12*j+7*2^h+29

/-- The maximum phase, equal to the total width, reads a zero direction bit.
This also covers empty row and site words. -/
theorem runs_bits (row site : List Bool) (a j : ℕ) :
    let g := value site * 2^row.length + value row
    let off := if j < row.length then RAMSort.partner j (value row) else value row
    ∃ t ≤ budget row.length site.length a j, routine.Runs t (initial row site a j)
      (final row site a j (g.testBit j == g.testBit a) (decide (j < row.length)) off) := by
  let g := value (row ++ site)
  let obs : Axis → List Bool := Function.update (fun _ => []) .phase [g.testBit a]
  obtain ⟨t, ht, h₁⟩ := readWire_run .phase row site a j (fun _ => []) rfl
  obtain ⟨u, hu, h₂⟩ := readWire_run .stride row site a j obs rfl
  have he : Function.update obs Axis.stride [g.testBit j] =
      fun | .phase => [g.testBit a] | .stride => [g.testBit j] := by funext ax; cases ax <;> rfl
  change (readWire .stride).Runs u _ (frame row site a j {observed := Function.update obs .stride [g.testBit j]}) at h₂
  rw [he] at h₂
  have eq := equalBits_run row site a j (g.testBit a) (g.testBit j)
  obtain ⟨v, hv, h₃⟩ := offset_run row site a j (g.testBit a == g.testBit j)
  have chain := ((h₁.followedBy h₂).followedBy eq).followedBy h₃
  have hval := value_lt (IndexScan.flip j row)
  rw [IndexScan.length_flip] at hval
  have hg : g = value site * 2^row.length + value row := by simp [g, value_append, Nat.mul_comm, Nat.add_comm]
  change routine.Runs _ (initial row site a j)
    (final row site a j (g.testBit a == g.testBit j) (decide (j < row.length)) (value (IndexScan.flip j row))) at chain
  rw [hg, IndexScan.flip_value, BEq.comm] at chain
  refine ⟨_, ?_, chain⟩
  change t ≤ 8*(row.length+site.length)+6*a+9 at ht
  change u ≤ 8*(row.length+site.length)+6*j+9 at hu
  unfold budget
  omega

theorem runs {h d : ℕ} (i : Word h) (v : Word d) (a j : ℕ) :
    let g := v.val * 2^h + i.val
    let off := if j < h then RAMSort.partner j i.val else i.val
    ∃ t ≤ budget h d a j, routine.Runs t (initial (wordBits i) (wordBits v) a j)
      (final (wordBits i) (wordBits v) a j (g.testBit j == g.testBit a) (decide (j<h)) off) := by
  simpa only [length_wordBits, value_wordBits] using runs_bits (wordBits i) (wordBits v) a j

/-- Running the row-address program in a caller's register bank changes only
the three designated output stacks. -/
theorem runs_framed {K : Type} [DecidableEq K] (ports : Port → K) (hp : Function.Injective ports)
    {h d : ℕ} (i : Word h) (v : Word d) (a j : ℕ) (s : Stacks K)
    (hi : ∀ p, s (ports p) = initial (wordBits i) (wordBits v) a j p) :
    let g := v.val * 2^h + i.val
    let off := if j < h then RAMSort.partner j i.val else i.val
    ∃ t ≤ budget h d a j, (routine.onPorts ports).Runs t s
      (Function.update (Function.update (Function.update s (ports .orientation)
        [g.testBit j == g.testBit a]) (ports .localFlag) [decide (j < h)]) (ports .offset) (marks off)) := by
  obtain ⟨t, ht, run⟩ := runs i v a j
  refine ⟨t, ht, ?_⟩
  apply FiniteRoutine.runs_onPorts_framed _ hp run hi
  · intro p
    rw [final_port]
    cases p <;> simp [Function.update, hp.eq_iff, hi]
  · intro k hk
    simp [Function.update, Ne.symm (hk .orientation), Ne.symm (hk .localFlag), Ne.symm (hk .offset)]

/-- The lower-numbered wire in an XOR pair is the one with a zero stride bit. -/
theorem lt_partner_iff (g j : ℕ) : g < RAMSort.partner j g ↔ g.testBit j = false := by
  have same (k : ℕ) (hk : j < k) : (RAMSort.partner j g).testBit k = g.testBit k := by
    simp [RAMSort.partner, Nat.testBit_two_pow_of_ne hk.ne]
  have toggled : (RAMSort.partner j g).testBit j = !(g.testBit j) := by
    simp [RAMSort.partner, Nat.testBit_two_pow_self]
  cases h : g.testBit j with
  | false =>
    have lt := Nat.lt_of_testBit j h (by simpa [h] using toggled)
      (fun k hk => (same k hk).symm)
    simp [lt]
  | true =>
    have lt := Nat.lt_of_testBit j (by simpa [h] using toggled) h same
    simp [Nat.not_lt_of_ge lt.le]

private theorem direction_eq (g a : ℕ) : RAMSort.phaseDirection a g = !(g.testBit a) := by
  simp only [RAMSort.phaseDirection, Nat.testBit_eq_decide_div_mod_eq, ← decide_not, decide_eq_decide]
  have := Nat.mod_lt (g / 2^a) (by decide : 0 < 2)
  omega

/-- The machine's orientation chooses precisely the output assigned by the
bitonic comparator, with the row's own record as the first input. -/
theorem select_eq_comparator {α : Type*} [LinearOrder α] (g a j : ℕ) (own other : α) :
    (if g.testBit j == g.testBit a then min own other else max own other) =
      if g < RAMSort.partner j g then RAMSort.lower (RAMSort.phaseDirection a g) own other
      else RAMSort.upper (RAMSort.phaseDirection a g) other own := by
  simp only [lt_partner_iff, direction_eq]
  cases g.testBit j <;> cases g.testBit a <;> simp [RAMSort.lower, RAMSort.upper, min_comm, max_comm]

/-- A nonlocal stride changes precisely bit `j-h` of the site. The allocated
physical field specifies the same peer as the global wire calculation. -/
theorem cross_siteBit {h d : ℕ} (s : RAMSort.Stage (h+d)) (hc : h ≤ s.stride) :
    ((RAMSort.crossStageEquiv h d).symm ⟨s,hc⟩).siteBit = s.stride - h := by
  change s.phase - h - 1 - (s.phase - s.stride - 1) = s.stride - h
  have := s.stride_lt
  omega

end RAMTape.SortRowAddress

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortLayerRowsPorts
section
/-!
# Stack assignments inside a sorting layer

The address routine reads the binary index, and the record lookup reads
its unary copy. The partner count and two decision bits go directly from
the address routine to the record routine. Both routines preserve the
site identifier and the stage counters throughout the traversal.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary

/-- Site address, stage counters, observed wire bits and scratch stacks used when computing the
comparator's partner and orientation. -/
inductive Extra
  | site | phase | stride | observed (axis : SortRowAddress.Axis) | bits | count | rev | tmp
  deriving DecidableEq, Fintype

/-- Combine the record-operation ports with the additional ports for computing a row's address
and partner. -/
abbrev Data := SortRow.Port ⊕ Extra
/-- The layer's data stacks together with the row iterator's binary and unary counters. -/
abbrev Port := Data ⊕ SortOffsets.Port

/-- Connect the record routine's row offset to the iterator's unary counter and its other
operands to the layer data. -/
def rowPorts : SortRow.Port → Port
  | .row => .inr .unary
  | p => .inl (.inl p)

/-- Route the address computation to the iterator's binary row index, preserved site and stage
parameters, and its decision and scratch stacks. -/
def addressPorts : SortRowAddress.Port → Port
  | .row => .inr .index
  | .site => .inl (.inr .site)
  | .index .phase => .inl (.inr .phase)
  | .index .stride => .inl (.inr .stride)
  | .orientation => .inl (.inl .orientation)
  | .offset => .inl (.inl .partner)
  | .localFlag => .inl (.inl .localFlag)
  | .observed a => .inl (.inr (.observed a))
  | .bits => .inl (.inr .bits)
  | .count => .inl (.inr .count)
  | .rev => .inl (.inr .rev)
  | .tmp => .inl (.inr .tmp)

theorem rowPorts_injective : Function.Injective rowPorts := by decide
theorem addressPorts_injective : Function.Injective addressPorts := by decide

/-- The site and stage data shared by consecutive visits. Only the accumulated
output, the two exchange streams, and the list of flags change during a layer. -/
def bank {d : ℕ} (v : Word d) (a j w : ℕ)
    (current next send recv flags : List Bool) : Stacks Data
  | .inl .current => current
  | .inl .next => next
  | .inl .crossSend => send
  | .inl .crossReceive => recv
  | .inl .width => List.replicate w true
  | .inl .flags => flags
  | .inr .site => wordBits v
  | .inr .phase => List.replicate a true
  | .inr .stride => List.replicate j true
  | _ => []

/-- This wire keeps the smaller record precisely when the stride bit and phase bit of its
global wire index agree. -/
def keepMin {h d : ℕ} (s : Stage (h+d)) (v : Word d) (i : Word h) : Bool :=
  let g := v.val * 2^h + i.val
  g.testBit s.stride == g.testBit s.phase

/-- For an in-site stride, toggle its bit in the row index to find the partner. A cross-site
comparator uses the same row at the peer site. -/
def peerIndex {h d : ℕ} (s : Stage (h+d)) (i : Word h) : Word h :=
  if hj : s.stride < h then ⟨partner s.stride i, partner_lt i.isLt hj⟩ else i

/-- The prepared row has its three address outputs installed in the record
routine's input ports, with every other port equal to the callback's entry. -/
def prepared {h d : ℕ} (s : Stage (h+d)) (v : Word d) (i : Word h) (data : Stacks Data) : Stacks Port :=
  let orig := SortOffsets.visit data i
  fun p => match p with
    | .inl (.inl .orientation) => [keepMin s v i]
    | .inl (.inl .localFlag) => [decide (s.stride < h)]
    | .inl (.inl .partner) => List.replicate (peerIndex s i).val true
    | _ => orig p

/-- Running the installed address machine leaves all pending tape streams
available to the record operation on that row. -/
theorem address_run {h d w : ℕ} (s : Stage (h+d)) (v : Word d) (i : Word h)
    (cur next send recv flags : List Bool) :
    let b := bank v s.phase s.stride w cur next send recv flags
    ∃ t ≤ SortRowAddress.budget h d s.phase s.stride,
      (SortRowAddress.routine.onPorts addressPorts).Runs t (SortOffsets.visit b i) (prepared s v i b) := by
  obtain ⟨t,ht,hr⟩ := SortRowAddress.runs i v s.phase s.stride
  refine ⟨t, ht, ?_⟩
  apply FiniteRoutine.runs_onPorts_framed _ addressPorts_injective hr
  · intro p
    rw [SortRowAddress.initial_port]
    cases p <;> first | rfl | rename_i ax; cases ax <;> rfl
  · intro p
    rw [SortRowAddress.final_port, SortRowAddress.initial_port]
    cases p with
    | index ax => cases ax <;> rfl
    | offset =>
      by_cases hj : s.stride < h <;> simp [prepared, addressPorts, peerIndex, hj]
    | _ => rfl
  · intro p hp
    rcases p with (r | e) | f
    · cases r <;> first | rfl | exact (hp .orientation rfl).elim
                            | exact (hp .offset rfl).elim | exact (hp .localFlag rfl).elim
    · rfl
    · rfl

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortReplaySlot
section
/-! # The decoded value and validity of an addressed sorting record

The physical comparator works on five arbitrary words, while the word-work
replay uses the checked bit decoder. Re-encoding the parsed slot characterizes
precisely when that decoder returns a record, including the all-zero empty slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMMemory RAMSort RAMSerialization RAMBoundary

variable {h d w : ℕ}

/-- Parsing a raw five-word slot and re-encoding it reproduces every word, including the
all-zero encoding of an empty slot. -/
abbrev Canonical (hw : 2 ≤ w) (a : RawSlot w) := (recordFormat hw).words ((recordFormat hw).parse a) = a

theorem canonical_iff (hw : 2 ≤ w) (a : RawSlot w) :
    Canonical hw a ↔ ∃ r, (recordFormat hw).words r = a := by
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨r, rfl⟩
    simp [Canonical, Format.parse_words]

theorem canonical_observed (hw : 2 ≤ w) (a : RawSlot w) :
    Sorter.canonical (fun i ↦ SuccessorTags.Tag.ofNat (a i).val) = true ↔ Canonical hw a :=
  (Sorter.canonical_iff hw a).trans (canonical_iff hw a).symm

theorem parsed_eq_iff (hw : 2 ≤ w) {a b : RawSlot w} (ha : Canonical hw a) (hb : Canonical hw b) :
    parsedSlot hw a = parsedSlot hw b ↔ a = b := by
  refine ⟨?_, fun h => h ▸ rfl⟩
  intro he
  have hh := congrArg OrderedSlot.record he
  change ((recordFormat hw).parse a).map WordRecord.record =
    ((recordFormat hw).parse b).map WordRecord.record at hh
  have inj : Function.Injective (Option.map (WordRecord.record (w := w))) := by
    intro r t ht
    cases r <;> cases t <;> simp_all [WordRecord.record_injective.eq_iff]
  exact ha.symm.trans ((congrArg (recordFormat hw).words (inj hh)).trans hb)

/-- The raw five words at the exact bit address used by the checked RAM scan. -/
def fieldWords (w : ℕ) (incident : ℕ → Bool) (s : Stage (h+d)) (dir : Fin 2) (i : Fin (2^h)) :
    RawSlot w :=
  (arrayBits 5 w).symm (fun bit => incident ((fieldStart h w s.phase s.stride dir.val i.val).eval + bit.val))

theorem readSlot_eq (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (dir : Fin 2)
    (i : Fin (2^h)) :
    (readSlot hw incident s dir i).1 =
      if Canonical hw (fieldWords w incident s dir i) then some (parsedSlot hw (fieldWords w incident s dir i))
      else none := by
  let bits := fun bit : Fin (5*w) => incident ((fieldStart h w s.phase s.stride dir.val i.val).eval + bit.val)
  let a := (arrayBits 5 w).symm bits
  have he : (recordFormat hw).encode ((recordFormat hw).parse a) = bits ↔ Canonical hw a :=
    ((arrayBits 5 w).eq_symm_apply).symm
  simp only [readSlot, decodeSlot_eq, Format.decode]
  change (if (recordFormat hw).encode ((recordFormat hw).parse a) = bits then some ((recordFormat hw).parse a)
      else none).map _ = if Canonical hw a then some (parsedSlot hw a) else none
  simp only [he]
  split <;> rfl

/-- The integer address comparison and phase-direction test in the checked
replay give the same bit as the finite row-address routine. -/
theorem orientation (g a j : ℕ) :
    (decide (g < partner j g) == phaseDirection a g) = (g.testBit j == g.testBit a) := by
  have he : phaseDirection a g = !(g.testBit a) := by
    simp only [phaseDirection, Nat.testBit_eq_decide_div_mod_eq, ← decide_not, decide_eq_decide]
    have := Nat.mod_lt (g / 2^a) (by decide : 0 < 2)
    omega
  have hd : decide (g < partner j g) = decide (g.testBit j = false) := decide_eq_decide.mpr (SortRowAddress.lt_partner_iff g j)
  rw [he, hd]
  cases g.testBit j <;> cases g.testBit a <;> decide

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortReplayFields
section
/-! # Physical exchange fields as streams of five-word sorting records -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open RAMSort RAMLayout RAMBoundary Boundary

variable {h d H w : ℕ}

/-- Decoding one addressed record and writing its five words recovers its original bits,
including for malformed tags and noncanonical payloads. -/
theorem recordBytes_fieldWords (w : ℕ) (raw : ℕ → Bool) (s : Stage (h+d)) (dir : Fin 2)
    (i : Fin (2^h)) :
    recordBytes (fieldWords w raw s dir i) = List.ofFn fun bit : Fin (5*w) =>
      raw ((fieldStart h w s.phase s.stride dir.val i.val).eval+bit.val) :=
  (SuccessorFields.raw_eq_flatten_words _).symm

/-- Row-major concatenation of the addressed five-word records exactly recovers the
incident send or receive field selected by this cross-site stride. -/
theorem fieldWords_bits (hslots : 2^h = 4*H) (incident : Fin (width d H w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ k : Fin (width d H w), raw k.val = incident k)
    (s : Stage (h+d)) (hc : h ≤ s.stride) (dir : Fin 2) :
    (List.ofFn fun j : Fin (blockBits H w) =>
      incident (offset d H w (.inr ((crossStageEquiv h d).symm ⟨s,hc⟩,dir,j)))) =
      blockBytes (List.ofFn (fieldWords w raw s dir)) := by
  let l := (crossStageEquiv h d).symm ⟨s,hc⟩
  let f (k : Fin (blockBits H w)) := incident (offset d H w (.inr (l,dir,k)))
  have hwidth : 2^h*(5*w) = blockBits H w := by rw [hslots, blockBits]; ring
  let f' (k : Fin (2^h*(5*w))) := f (k.cast hwidth)
  have he : List.ofFn f = List.ofFn f' := by
    apply List.ext_getElem (by simp [hwidth])
    intro k h₁ h₂
    simp [f']
  change List.ofFn f = _
  rw [he, SuccessorFields.raw_eq_flatten, blockBytes, List.flatMap_def, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  change (List.ofFn fun bit => f' (finProdFinEquiv (i,bit))) = recordBytes (fieldWords w raw s dir i)
  rw [recordBytes_fieldWords]
  apply congrArg List.ofFn
  funext bit
  rw [fieldStart_physical hslots s hc dir i bit, hraw]
  apply congrArg (fun k : Fin (blockBits H w) => incident (offset d H w (.inr (l,dir,k))))
  apply Fin.ext
  change bit.val + 5*w*i.val = i.val*5*w+bit.val
  ring

/-- The two consecutive streams in the physical schedule carry exactly the rows
of the outgoing and incoming blocks for this stage. -/
theorem fieldPair_eq_blocks (hslots : 2^h = 4*H) (incident : Fin (width d H w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ k : Fin (width d H w), raw k.val = incident k)
    (s : Stage (h+d)) (hc : h ≤ s.stride) :
    SortSchedule.fieldPair incident ((crossStageEquiv h d).symm ⟨s,hc⟩).ordinal.val =
      blockBytes (List.ofFn (fieldWords w raw s 0)) ++ blockBytes (List.ofFn (fieldWords w raw s 1)) := by
  let l := (crossStageEquiv h d).symm ⟨s,hc⟩
  rw [SortSchedule.fieldPair, dite_eq_left l.ordinal.isLt]
  change (List.ofFn fun k : Fin (blockBits H w) =>
    incident (offset d H w (.inr ((layerEquiv d).symm ((layerEquiv d) l),0,k)))) ++
    (List.ofFn fun k : Fin (blockBits H w) =>
    incident (offset d H w (.inr ((layerEquiv d).symm ((layerEquiv d) l),1,k)))) = _
  rw [Equiv.symm_apply_apply]
  exact congrArg₂ List.append (fieldWords_bits hslots incident raw hraw s hc 0)
    (fieldWords_bits hslots incident raw hraw s hc 1)

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortOneStagePorts
section
/-! # Registers shared by the boundary moves and row traversal of a sorting stage

The row traversal and the exchange-stream split share their temporary ports.
The stage also has a preserved unary record count for splitting a whole block.
When installed in the schedule, its phase and stride refer directly to the
schedule's counters.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOneStage

open BurstRAM RAMBoundary Boundary

/-- The extra port holds the unary number of records in a site block. -/
abbrev Port := SortLayerRows.Port ⊕ Unit

def row (p : SortRow.Port) : Port := .inl (.inl (.inl p))

/-- Initialize one stage's row and boundary stacks, including the site identifier, stage
exponents, live record streams, flags and unary block size. -/
def bank {d : ℕ} (v : Word d) (a j w h : ℕ) (current next send recv flags : List Bool) :
    Stacks Port :=
  Sum.elim (SortOffsets.idle (SortLayerRows.bank v a j w current next send recv flags) h)
    (fun _ => List.replicate (2^h) true)

/-- Connect the local-versus-cross-site stride test to the row-width and stride counters and
temporary storage. -/
def dispatchPorts : SortLayerDispatch.Port → Port
  | .width => .inl (.inr .width)
  | .stride => .inl (.inl (.inr .stride))
  | .tmp => .inl (.inl (.inr .tmp))

/-- Route block splitting and advancement to the same current, next, incident and scratch
stacks used by the row traversal. -/
def boundaryPorts : SortBoundary.Port → Port
  | .current => row .current
  | .next => row .next
  | .crossSend => row .crossSend
  | .crossReceive => row .crossReceive
  | .width => row .width
  | .slots => .inr ()
  | .scratch1 => row .lookup
  | .scratch2 => row .saved

theorem dispatchPorts_injective : Function.Injective dispatchPorts := by decide
theorem boundaryPorts_injective : Function.Injective boundaryPorts := by decide

/-- The local branch leaves the incident stream in place. The cross-site
branch separates its first block onto the send stack. -/
def prepare : FiniteRoutine Port :=
  SortLayerDispatch.routine dispatchPorts (SortBoundary.splitCross.onPorts boundaryPorts) .ret

private theorem split_run {d : ℕ} (v : Word d) (a j w h : ℕ)
    (cur send recv flags : List Bool) (hlen : send.length = 2^h*(5*w)) :
    (SortBoundary.splitCross.onPorts boundaryPorts).Runs (SortBoundary.splitCost (2^h) w)
      (bank v a j w h cur [] [] (send++recv) flags)
      (bank v a j w h cur [] send recv flags) := by
  let initial := bank v a j w h cur [] [] (send++recv) flags
  let small := initial ∘ boundaryPorts
  have hr := SortBoundary.splitCross_runs (2^h) w small send recv hlen rfl rfl rfl rfl rfl rfl
  apply FiniteRoutine.runs_onPorts_framed _ boundaryPorts_injective hr
  · intro p; rfl
  · intro p; cases p <;> rfl
  · intro p hp
    rcases p with ((r|e)|o)|u
    · cases r <;> first | rfl | exact (hp .crossSend rfl).elim | exact (hp .crossReceive rfl).elim
    · cases e <;> rfl
    · rfl
    · rfl

theorem prepare_cross {d : ℕ} (v : Word d) (a j w h : ℕ)
    (cur send recv flags : List Bool) (hc : h ≤ j) (hlen : send.length = 2^h*(5*w)) :
    prepare.Runs (6*h+5+SortBoundary.splitCost (2^h) w)
      (bank v a j w h cur [] [] (send++recv) flags)
      (bank v a j w h cur [] send recv flags) :=
  SortLayerDispatch.cross_runs _ dispatchPorts_injective _ .ret rfl rfl hc (split_run v a j w h cur send recv flags hlen)

theorem prepare_local {d : ℕ} (v : Word d) (a j w h : ℕ)
    (cur recv flags : List Bool) (hl : j < h) :
    prepare.Runs (6*j+8) (bank v a j w h cur [] [] recv flags) (bank v a j w h cur [] [] recv flags) :=
  SortLayerDispatch.local_runs _ dispatchPorts_injective (SortBoundary.splitCross.onPorts boundaryPorts)
    .ret (s := bank v a j w h cur [] [] recv flags) rfl rfl hl (Routine.runs_ret _)

/-- Discard the old current block and reverse the completed next block into its place on the
stage's physical ports. -/
def advance : FiniteRoutine Port := SortBoundary.advance.onPorts boundaryPorts

theorem advance_runs {d : ℕ} (v : Word d) (a j w h : ℕ)
    (cur next recv flags : List Bool) :
    advance.Runs (cur.length + 2*next.length + 2)
      (bank v a j w h cur next.reverse [] recv flags)
      (bank v a j w h next [] [] recv flags) := by
  let initial := bank v a j w h cur next.reverse [] recv flags
  let small := initial ∘ boundaryPorts
  have hr := SortBoundary.advance_runs small
  change SortBoundary.advance.Runs (cur.length + 2*next.reverse.length + 2) small
    (Function.update (Function.update small .next []) .current next.reverse.reverse) at hr
  rw [List.reverse_reverse, List.length_reverse] at hr
  apply FiniteRoutine.runs_onPorts_framed _ boundaryPorts_injective hr
  · intro p; rfl
  · intro p; cases p <;> rfl
  · intro p hp
    rcases p with ((r|e)|o)|u
    · cases r <;> first | rfl | exact (hp .current rfl).elim | exact (hp .next rfl).elim
    · cases e <;> rfl
    · rfl
    · rfl

theorem rows_runs {d : ℕ} (v : Word d) (a j w h : ℕ)
    {cur next send recv flags cur' next' send' recv' flags' : List Bool}
    {rows : FiniteRoutine SortLayerRows.Port} {t : ℕ}
    (hr : rows.Runs t (SortOffsets.idle (SortLayerRows.bank v a j w cur next send recv flags) h)
      (SortOffsets.idle (SortLayerRows.bank v a j w cur' next' send' recv' flags') h)) :
    (rows.onPorts (Sum.inl : SortLayerRows.Port → Port)).Runs t
      (bank v a j w h cur next send recv flags) (bank v a j w h cur' next' send' recv' flags') := by
  apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective hr
  · intro p; rfl
  · intro p; rfl
  · rintro (p|u) hp
    · exact (hp p rfl).elim
    · rfl

/-- Share the stage's phase and stride directly with the schedule counters and route its
remaining stacks to the schedule's data bank. -/
def schedulePorts : Port → SortSchedule.Port Port
  | .inl (.inl (.inr .phase)) => .inl .phase
  | .inl (.inl (.inr .stride)) => .inl .stride
  | p => .inr p

theorem schedulePorts_injective : Function.Injective schedulePorts := by decide

/-- Between layers, the schedule itself supplies phase and stride. -/
def data {d : ℕ} (v : Word d) (w h : ℕ) (cur : Word h → RawSlot w)
    (recv flags : List Bool) : Stacks Port :=
  bank v 0 0 w h (blockBytes (List.ofFn cur)) [] [] recv flags

private theorem schedule_bank {d : ℕ} (v : Word d) (a j w h left : ℕ) (cur : Word h → RawSlot w)
    (recv flags : List Bool) (p : Port) :
    SortSchedule.bank (data v w h cur recv flags) left a j (schedulePorts p) =
      bank v a j w h (blockBytes (List.ofFn cur)) [] [] recv flags p := by
  rcases p with ((r|e)|o)|u
  · cases r <;> rfl
  · cases e <;> rfl
  · rfl
  · rfl

theorem schedule_run {d : ℕ} (v : Word d) (a j w h left : ℕ) (cur cur' : Word h → RawSlot w)
    (recv flags recv' flags' : List Bool) {native : FiniteRoutine Port} {t : ℕ}
    (hr : native.Runs t (bank v a j w h (blockBytes (List.ofFn cur)) [] [] recv flags)
      (bank v a j w h (blockBytes (List.ofFn cur')) [] [] recv' flags')) :
    (native.onPorts schedulePorts).Runs t
      (SortSchedule.bank (data v w h cur recv flags) left a j)
      (SortSchedule.bank (data v w h cur' recv' flags') left a j) := by
  apply FiniteRoutine.runs_onPorts_framed _ schedulePorts_injective hr
    (schedule_bank v a j w h left cur recv flags) (schedule_bank v a j w h left cur' recv' flags')
  intro p hp
  rcases p with c | (((r|e)|o)|u)
  · cases c <;> rfl
  · exact (hp (.inl (.inl (.inl r))) rfl).elim
  · cases e <;> rfl
  · exact (hp (.inl (.inr o)) rfl).elim
  · exact (hp (.inr u) rfl).elim

end RAMTape.SortOneStage

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortStream
section
/-! # The sorting suffix as a sequence of raw record blocks -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStream

open RAMSort RAMLayout Boundary SortReplay

variable {h d H w : ℕ}

/-- Every nonlocal layer consumes its two blocks, in send/receive order.
The addressed words are reconstructed directly from arbitrary incident bits. -/
def bytes (w : ℕ) (raw : ℕ → Bool) (s : Stage (h+d)) : List Bool :=
  if s.stride < h then [] else
    blockBytes (List.ofFn (fieldWords w raw s 0)) ++ blockBytes (List.ofFn (fieldWords w raw s 1))

private theorem chronological (hslots : 2^h = 4*H) (incident : Fin (width d H w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ k : Fin (width d H w), raw k.val = incident k)
    (ss : List (Stage (h+d))) :
    (ss.filterMap (SortSchedule.exchangeNumber h)).flatMap (SortSchedule.fieldPair incident) =
      ss.flatMap (bytes w raw) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.filterMap_cons, List.flatMap_cons]
    by_cases hj : s.stride < h
    · rw [show SortSchedule.exchangeNumber h s = none by simp [SortSchedule.exchangeNumber, Nat.not_le_of_lt hj]]
      simp only [bytes, hj, ite_true, List.nil_append, ih]
    · have hc := Nat.le_of_not_gt hj
      rw [SortSchedule.exchangeNumber_eq s hc]
      simp only [List.flatMap_cons, ih, bytes, hj, ite_false]
      rw [fieldPair_eq_blocks hslots incident raw hraw s hc]

/-- Removing the two successor fields leaves precisely the stream on which
the stage routine operates. This covers malformed tags and padding. -/
theorem suffix (hslots : 2^h = 4*H) (incident : Fin (width d H w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ k : Fin (width d H w), raw k.val = incident k) :
    (List.ofFn incident).drop (16*w) = (phases (h+d) (h+d) le_rfl).flatMap (bytes w raw) := by
  have h₁ := SuccessorFields.incident_prefix incident
  have h₂ := SortSchedule.incident_stream h incident
  rw [chronological hslots incident raw hraw] at h₂
  exact List.append_cancel_left (h₁.symm.trans h₂)

end RAMTape.SortStream

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0159x2
section


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputStartup
section
/-!
# Sequencing input measurement, public parameters and field parsing

The raw input starts on one stack and all remaining stacks start empty. The
fixed length pass restores the input, the parameter pass computes the two
field widths, and the fixed parsing pass extracts the four data stacks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

open BurstRAM ProcessorInput RAMLayout UniversalMachine StackCompiler

variable {K : Type} [DecidableEq K]

/-- The input registers together with the parameter routine's scratch bank. -/
def withScratch (s : Stacks InputPort) : Stacks (InputPort ⊕ K) := Sum.elim s (fun _ => [])

/-- The complete physical tape has been measured and restored. -/
def measured (raw : List Bool) (n : ℕ) : Stacks (InputPort ⊕ K) :=
  withScratch (prepared raw 0 0 (List.replicate n true))

/-- Measure and restore the raw input, prepare its field widths with the supplied routine, and
parse the site fields. -/
def startup (parameters : FiniteRoutine (InputPort ⊕ K)) :=
  (((FiniteRoutine.ofRoutine lengthRoutine).onPorts Sum.inl).followedBy parameters).followedBy
    ((FiniteRoutine.ofRoutine parse).onPorts Sum.inl)

omit [DecidableEq K] in
private theorem length_start (raw : List Bool) :
    lengthRoutine.Runs (5*raw.length+2) (prepared raw 0 0 [])
      (prepared raw 0 0 (List.replicate raw.length true)) := by
  have h := lengthRoutine_runs (prepared raw 0 0 []) rfl
  change lengthRoutine.Runs (5*raw.length+2) _ (Function.update _ .size (List.replicate raw.length true ++ [])) at h
  rw [List.append_nil] at h
  have he : Function.update (prepared raw 0 0 []) .size (List.replicate raw.length true) =
      prepared raw 0 0 (List.replicate raw.length true) := by funext j; cases j <;> rfl
  exact he ▸ h

/-- The raw site tape is the only populated stack at entry. Once the public
parameter pass has run on its measured size, parsing incurs at most another
`5n+17` stack instructions. -/
theorem startup_runs (params : FiniteRoutine (InputPort ⊕ K)) {d H w : ℕ}
    (p : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool)
    (hf : Fits p n d H w) (t : ℕ)
    (hp : params.Runs t (measured (ProcessorInput.tape p n v hdr inc) n)
      (withScratch (prepared (ProcessorInput.tape p n v hdr inc) d (width d H w) []))) :
    let raw := ProcessorInput.tape p n v hdr inc
    let small := prepared raw d (width d H w) []
    ∃ steps ≤ t + 10*n+19, (startup params).Runs steps (labeledInput (.inl InputPort.input) raw)
      (withScratch (result small (programPrefix p)
        (List.ofFn (RAMSerialization.wordBits d v)) (List.ofFn hdr) (List.ofFn inc))) := by
  let raw := ProcessorInput.tape p n v hdr inc
  let small := prepared raw d (width d H w) []
  have hlen : raw.length = n := ProcessorInput.length_tape p v hdr inc hf
  have hm := length_start raw
  rw [hlen] at hm
  have hmeasure : ((FiniteRoutine.ofRoutine lengthRoutine).onPorts Sum.inl).Runs (5*n+2)
      (labeledInput (.inl InputPort.input) raw) (measured (K := K) raw n) :=
    (FiniteRoutine.ofRoutine lengthRoutine).runs_onPorts_framed Sum.inl_injective hm
      (fun i => by cases i <;> rfl) (fun _ => rfl) (fun j hj => by
        cases j with
        | inl i => exact (hj i rfl).elim
        | inr _ => rfl)
  obtain ⟨z, hz, hparse⟩ := parse_processorTape p n v hdr inc [] hf
  let done := result small (programPrefix p) (List.ofFn (RAMSerialization.wordBits d v)) (List.ofFn hdr) (List.ofFn inc)
  have hread : ((FiniteRoutine.ofRoutine parse).onPorts Sum.inl).Runs z
      (withScratch (K := K) small) (withScratch done) :=
    (FiniteRoutine.ofRoutine parse).runs_onPorts_framed Sum.inl_injective hparse
      (fun _ => rfl) (fun _ => rfl) (fun j hj => by
        cases j with
        | inl i => exact (hj i rfl).elim
        | inr _ => rfl)
  exact ⟨_, by omega, (hmeasure.followedBy hp).followedBy hread⟩

end RAMTape.InputReader

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMParameters
section
/-!
# Integer computations of the transcript parameters

The prescribed rational multiples of the binary logarithm can be rounded
using only integer powers and integer logarithms. In particular a processor
need not compute any real-valued function to determine its field widths.
The virtual site count is the least power of two satisfying the budget
inequality of Section 11.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

/-- Ceiling of a nonnegative rational multiple of `log₂ n` computed over
integers. For fixed numerator and positive denominator the powers have
`O(log n)` bits. -/
def roundedUp (p q n : ℕ) : ℕ := Nat.clog (2^q) (n^p)

/-- Floor used for the number of compression blocks. -/
def roundedDown (p q n : ℕ) : ℕ := Nat.log (2^q) (n^p)

private theorem scaled_log (p q n : ℕ) :
    Real.logb ((2^q : ℕ) : ℝ) ((n^p : ℕ) : ℝ) = ((p:ℝ)/q) * Real.logb 2 n := by
  push_cast
  simp only [Real.logb, Real.log_pow, div_eq_mul_inv, mul_inv_rev]
  ring

theorem roundedUp_eq (p q n : ℕ) :
    roundedUp p q n = Compression.bucketExponent ((p:ℝ)/q) n := by
  rw [roundedUp, Compression.bucketExponent, ← Real.natCeil_logb_natCast, scaled_log]

theorem roundedDown_eq (p q n : ℕ) :
    roundedDown p q n = Compression.blockCount ((p:ℝ)/q) n := by
  rw [roundedDown, Compression.blockCount, ← Real.natFloor_logb_natCast, scaled_log]

/-- The rounding of the live address width from §9.1. -/
def addressWidth (B n : ℕ) : ℕ := B * Nat.clog 2 n

theorem clog_le_log2_succ (n : ℕ) : Nat.clog 2 n ≤ n.log2 + 1 := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  cases n with
  | zero => simp
  | succ n => exact ((Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)).le

theorem log2_le_addressWidth {B : ℕ} (hB : 1 ≤ B) (n : ℕ) : n.log2 ≤ addressWidth B n := by
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_le_clog 2 n).trans (Nat.le_mul_of_pos_left _ hB)

/-- Binary site count for the virtual group in §11. -/
def virtualSiteExponent (r n : ℕ) : ℕ :=
  Nat.clog 2 (2^r * n * Nat.clog 2 n) - roundedUp 1 4 n

/-- The chosen number of virtual sites is exactly the least permitted power of
two, including cases in which a single bucket covers the entire budget. -/
theorem virtualSiteExponent_le_iff (r n d : ℕ) :
    virtualSiteExponent r n ≤ d ↔ 2^r * n * Nat.clog 2 n ≤ 2^d * 2^(roundedUp 1 4 n) := by
  rw [virtualSiteExponent, Nat.sub_le_iff_le_add, Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_add]

/-- For the actual live choices of Section 9, the whole literal and shared
input is available to the coefficient program at every sufficiently large
length. -/
theorem eventually_liveInputFits (program : UniversalMachine.Program) (B : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ProcessorInput.Fits program n (addressWidth B n) (Compression.liveBucket δ n)
        ((addressWidth B n + 10)^4) := by
  filter_upwards [eventually_processorInputFits program B hδ, Filter.eventually_ge_atTop 1] with n h hn
  apply h (addressWidth B n) (Compression.bucketExponent (1-δ) n)
  · exact Nat.mul_le_mul_left _ (clog_le_log2_succ _)
  · simpa [Compression.liveBucket] using (Compression.liveBucket_bounds hδ' hn).2

end BurstRAM

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0175x1
section


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputParametersFromSize
section
/-!
# Computing the live bucket from the unary input length

The fixed rational exponent has numerator `p` and positive denominator `q`.
The potentially large integer `n^p` stays in a padded binary word. Only its
binary logarithm and the final bucket size are expanded as unary tallies.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputBucketFromSize

open BurstRAM

/-- Stack labels for converting unary size to a padded word, exponentiating, taking its
logarithm, and producing the unary bucket. -/
inductive Port
  | size | bucket | base | acc | log | tmp | pending | factor | product | shifted | sum
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Initialize the named size, base, power accumulator, logarithm, and bucket stacks with empty
arithmetic scratch. -/
def store (size base acc log bucket : List Bool) : Stacks Port
  | .size => size
  | .base => base
  | .acc => acc
  | .log => log
  | .bucket => bucket
  | _ => []

/-- Connect unary-to-word conversion to the size, pending marks, base, initial unit, and
temporary stack of bucket preparation. -/
def unaryPort : UnaryWord.Port → Port
  | .src => .size
  | .pending => .pending
  | .number => .base
  | .unit => .acc
  | .tmp => .tmp

/-- Connect repeated multiplication to the base, accumulator, factor, product, shifted factor,
sum, and temporary stack. -/
def powerPort : InputPower.Port → Port
  | .base => .base
  | .tmp => .tmp
  | .mul .multiplier => .acc
  | .mul .multiplicand => .factor
  | .mul .accumulator => .product
  | .mul .shifted => .shifted
  | .mul .sum => .sum

/-- Feed the power accumulator to the word ceiling-log scan and collect its marks on the
logarithm stack. -/
def logPort : WordCeilLog.Port → Port
  | .word => .acc
  | .tmp => .tmp
  | .out => .log

/-- Feed logarithm marks into the block-doubling routine and collect the resulting unary
bucket. -/
def bucketPort : InputBucket.Port → Port
  | .src => .log
  | .out => .bucket
  | .tmp => .tmp

def unary (p : ℕ) := FiniteRoutine.ofStackCode (UnaryWord.code p) unaryPort
  (.alloc (Fin.last (p+1))) (· == .done)
def power (p : ℕ) := FiniteRoutine.ofStackCode (InputPower.code p) powerPort
  (.round (Fin.last p) .test) (· == .done)
def logarithm := FiniteRoutine.ofStackCode WordCeilLog.code logPort .reverse (· == .done)
def bucket (q : ℕ) (hq : 0 < q) := FiniteRoutine.ofStackCode (InputBucket.code q hq)
  bucketPort .init (· == .done)

def clearCode : StackCode Unit Bool
  | false => .pop () Option.isNone
  | true => .halt true

def clearBase := FiniteRoutine.ofStackCode clearCode (fun _ => Port.base) false id

/-- One finite control per fixed rational parameter, independent of input length. -/
def routine (p q : ℕ) (hq : 0 < q) : FiniteRoutine Port :=
  ((((unary p).followedBy (power p)).followedBy clearBase).followedBy logarithm).followedBy (bucket q hq)

private theorem unary_run (p n : ℕ) :
    (unary p).Runs (UnaryWord.work p n) (store (List.replicate n true) [] [] [] [])
      (store [] (wordBits (UnaryWord.inputWord p n)) (wordBits (UnaryWord.unitWord p n)) [] []) := by
  apply FiniteRoutine.runs_ofStackCode_framed (by decide) rfl rfl (fun z h => by simp only [beq_iff_eq] at h; subst z; rfl)
    (UnaryWord.runs p n)
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro i hi
    cases i <;> first | rfl | exact (hi .src rfl).elim | exact (hi .number rfl).elim | exact (hi .unit rfl).elim

/-- The allocated width suffices even when the rational numerator is large. -/
theorem power_fits (p n : ℕ) : n^p < 2^(UnaryWord.width p n) := by
  have h : n ≤ 2^(n+1) := (Nat.lt_pow_self (by decide : 1 < 2)).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
  calc
    n^p ≤ (2^(n+1))^p := Nat.pow_le_pow_left h p
    _ = 2^(p*(n+1)) := by rw [← pow_mul, Nat.mul_comm]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by simp [UnaryWord.width, Nat.succ_mul])

private def powerWord (p n : ℕ) : Word (UnaryWord.width p n) := ⟨n^p, power_fits p n⟩

private theorem power_run (p n : ℕ) :
    let w := UnaryWord.width p n
    let x := wordBits (UnaryWord.inputWord p n)
    (power p).Runs (p*(8*w^2+18*w+10)+1) (store [] x (wordBits (UnaryWord.unitWord p n)) [] [])
      (store [] x (wordBits (powerWord p n)) [] []) := by
  have h := InputPower.power_run (Fin.last p) (UnaryWord.inputWord p n) (UnaryWord.unitWord p n)
  simp only [Fin.val_last, UnaryWord.inputWord_val, UnaryWord.unitWord_val, Nat.mul_one] at h
  have he : Fin.ofNat (2 ^ UnaryWord.width p n) (n^p) = powerWord p n :=
    Fin.ext (Nat.mod_eq_of_lt (power_fits p n))
  rw [he] at h
  apply FiniteRoutine.runs_ofStackCode_framed (by decide) rfl rfl (fun z hh => by simp only [beq_iff_eq] at hh; subst z; rfl) h
  · intro k; cases k with
    | base | tmp => rfl
    | mul r => cases r <;> rfl
  · intro k; cases k with
    | base | tmp => rfl
    | mul r => cases r <;> rfl
  · intro i hi; cases i <;> first | rfl | exact (hi (.mul .multiplier) rfl).elim

private theorem clear_run (x a : List Bool) :
    clearBase.Runs (x.length+1) (store [] x a [] []) (store [] [] a [] []) := by
  have loop (l : List Bool) : StackRuns clearCode (l.length+1) false (fun _ => l) true (fun _ => []) := by
    induction l with
    | nil => exact .cons (.pop rfl) (.nil ..)
    | cons b l ih =>
      refine .cons (.pop rfl) ?_
      convert ih using 1
      · rfl
      · funext u; cases u; simp
  apply FiniteRoutine.runs_ofStackCode_framed (by decide) rfl rfl (by intro b h; cases b <;> simp_all [clearCode]) (loop x)
  · intro u; cases u; rfl
  · intro u; cases u; rfl
  · intro i hi; cases i <;> first | rfl | exact (hi () rfl).elim

private theorem log_run (p n : ℕ) :
    ∃ t ≤ 4*(UnaryWord.width p n)+3, logarithm.Runs t (store [] [] (wordBits (powerWord p n)) [] [])
      (store [] [] [] (List.replicate (Nat.clog 2 (n^p)) true) []) := by
  obtain ⟨t, ht, h⟩ := WordCeilLog.runs (wordBits (powerWord p n)) []
  simp only [length_wordBits, TapeWord.value_wordBits, powerWord, List.append_nil] at ht h
  refine ⟨t, ht, ?_⟩
  apply FiniteRoutine.runs_ofStackCode_framed (by decide) rfl rfl (fun z hh => by simp only [beq_iff_eq] at hh; subst z; rfl) h
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro i hi; cases i <;> first | rfl | exact (hi .word rfl).elim | exact (hi .out rfl).elim

private theorem bucket_run (p q n : ℕ) (hq : 0 < q) :
    let k := Nat.clog 2 (n^p)
    let H := 2^(roundedUp p q n)
    ∃ t ≤ (k+1)*(q+10)*(H+1)+1, (bucket q hq).Runs t (store [] [] [] (List.replicate k true) [])
      (store [] [] [] [] (List.replicate H true)) := by
  obtain ⟨t, ht, h⟩ := InputBucket.bucket_run q (Nat.clog 2 (n^p)) hq
  dsimp only
  rw [roundedUp, Nat.clog_pow_left]
  refine ⟨t, ht, ?_⟩
  apply FiniteRoutine.runs_ofStackCode_framed (by decide) rfl rfl (fun z hh => by simp only [beq_iff_eq] at hh; subst z; rfl) h
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro i hi; cases i <;> first | rfl | exact (hi .src rfl).elim | exact (hi .out rfl).elim

/-- With exponent at most one, rounding to a binary power costs at most a
factor of two in the live bucket size. -/
theorem bucket_le {p q n : ℕ} (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n) :
    2^(roundedUp p q n) ≤ 2*n := by
  have e : roundedUp p q n ≤ Nat.clog 2 n := by
    rw [roundedUp, Nat.clog_le_iff_le_pow (Nat.one_lt_pow hq.ne' (by decide))]
    calc
      n^p ≤ n^q := Nat.pow_le_pow_right (by omega) hpq
      _ ≤ (2^(Nat.clog 2 n))^q := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) e).trans
  by_cases h : 1 < n
  · have he := Nat.clog_pos (by decide : 1 < 2) h
    have ht := Nat.pow_pred_clog_lt_self 2 h
    calc
      2^(Nat.clog 2 n) = 2^(Nat.clog 2 n).pred*2 := by
        rw [← pow_succ]
        exact congrArg (2^·) (Nat.succ_pred_eq_of_pos he).symm
      _ ≤ 2*n := by omega
  · have : n = 1 := by omega
    subst n
    decide

/-- The clock's coefficient depends on the fixed rational. Its degree in
the input length is two for all numerators and denominators. -/
def clockCoefficient (p q : ℕ) : ℕ :=
  12*(p+1) + (36*p+1)*(p+1)^2 + 9*(p+1) + (6*(p+1)*(q+10)+1)

theorem runs (p q n : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n) :
    ∃ t ≤ clockCoefficient p q * (n+1)^2,
      (routine p q hq).Runs t (store (List.replicate n true) [] [] [] [])
        (store [] [] [] [] (List.replicate (2^(roundedUp p q n)) true)) := by
  let w := UnaryWord.width p n
  let H := 2^(roundedUp p q n)
  let k := Nat.clog 2 (n^p)
  obtain ⟨t₁, ht₁, hlog⟩ := log_run p n
  obtain ⟨t₂, ht₂, hbucket⟩ := bucket_run p q n hq
  have hclear := clear_run (wordBits (UnaryWord.inputWord p n)) (wordBits (powerWord p n))
  rw [length_wordBits] at hclear
  have hrun := ((((unary_run p n).followedBy (power_run p n)).followedBy hclear).followedBy hlog).followedBy hbucket
  refine ⟨_, ?_, hrun⟩
  have hw : 1 ≤ w := UnaryWord.width_pos p n
  have hsq : w ≤ w^2 := by nlinarith
  have hnsq : n+1 ≤ (n+1)^2 := by nlinarith
  have ha := UnaryWord.work_le p n
  have hb : p*(8*w^2+18*w+10)+1 ≤ (36*p+1)*(p+1)^2*(n+1)^2 := calc
    _ ≤ p*(36*w^2)+w^2 := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ = _ := by simp only [w, UnaryWord.width]; ring
  have hc : (w+1)+t₁ ≤ 9*(p+1)*(n+1)^2 := calc
    _ ≤ 9*w := by change t₁ ≤ 4*w+3 at ht₁; omega
    _ ≤ 9*((p+1)*(n+1)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hnsq)
    _ = _ := by ring
  have hk : k ≤ w := Nat.clog_le_of_le_pow (power_fits p n).le
  have hH : H+1 ≤ 3*(n+1) := by have := bucket_le hq hpq hn; dsimp [H]; omega
  have hd : t₂ ≤ (6*(p+1)*(q+10)+1)*(n+1)^2 := calc
    _ ≤ (k+1)*(q+10)*(H+1)+1 := ht₂
    _ ≤ (2*w)*(q+10)*(3*(n+1))+(n+1)^2 :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hH) (by omega)
    _ = _ := by simp only [w, UnaryWord.width]; ring
  change UnaryWord.work p n + (p*(8*w^2+18*w+10)+1) + (w+1) + t₁ + t₂ ≤ _
  rw [clockCoefficient, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  omega

end RAMTape.InputBucketFromSize

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowModel
section
/-!
# Register layout and outcomes for a physical compare-exchange row

A local partner is fetched from the current block. At a cross-site layer
the outgoing block is compared with the site’s current records and the
incoming partner record supplies the other comparator operand. The flags
are retained in reverse chronological order, just as the output records are.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

/-- Source of the right comparison operand, either the fetched local partner, the outgoing
record, or the incoming record. -/
inductive RightSource | localRegister | outgoing | incoming
  deriving DecidableEq

/-- Select the row stack holding the right operand for this source. -/
def RightSource.port : RightSource → Port
  | .localRegister => .right
  | .outgoing => .crossSend
  | .incoming => .crossReceive

/-- Wire a record comparator into the row stacks, sending its output to the next block and its
validity bit to the flags stack. -/
def comparePorts (src : RightSource) : Sorter.Port → Port
  | .left => .left
  | .right => src.port
  | .width => .width
  | .widthBack => .widthBack
  | .savedLeft => .savedLeft
  | .savedRight => .savedRight
  | .tmp => .selectTmp
  | .next => .next
  | .valid => .flags

theorem comparePorts_injective (src : RightSource) : Function.Injective (comparePorts src) := by
  cases src <;> decide

variable {w B : ℕ}

/-- Choose the smaller or larger raw record according to the comparator orientation, choosing
the first on a minimum tie and the second on a maximum tie. -/
def chosen (keepMin : Bool) (a b : RawSlot w) : RawSlot w :=
  if Sorter.leDecision (Sorter.expected a b) == keepMin then a else b

/-- Test that both raw slots have canonical record tags. -/
def selectOK (a b : RawSlot w) : Bool :=
  Sorter.canonical (fun i => SuccessorTags.Tag.ofNat (a i).val) &&
    Sorter.canonical (fun i => SuccessorTags.Tag.ofNat (b i).val)

/-- Test canonicality of both slots and equality according to the record comparator. -/
def verifyOK (a b : RawSlot w) : Bool := selectOK a b && Sorter.equalDecision (Sorter.expected a b)

/-- All sources of a prepared row except the two cross-site streams. -/
structure Ready (s : Stacks Port) (block : Fin B → RawSlot w) (i j : Fin B)
    (localStride keepMin : Bool) : Prop extends FetchReady w s where
  block_eq : s .current = blockBytes (List.ofFn block)
  row_eq : s .row = List.replicate i.val true
  partner_eq : s .partner = List.replicate j.val true
  orientation : s .orientation = [keepMin]
  localFlag : s .localFlag = [localStride]
  left : s .left = []
  right : s .right = []
  savedLeft : s .savedLeft = []
  savedRight : s .savedRight = []
  selectTmp : s .selectTmp = []

/-- Terminal register values of one row. A cross-site row pushes its verify
flag first and its select flag second. -/
def result (s : Stacks Port) (keepMin : Bool) (a b : RawSlot w)
    (sent : Option (RawSlot w)) (sendTail receiveTail : List Bool) : Stacks Port
  | .partner | .orientation | .localFlag => []
  | .next => (recordBytes (chosen keepMin a b)).reverse ++ s .next
  | .flags => selectOK a b :: (sent.elim (s .flags) (fun x => verifyOK a x :: s .flags))
  | .crossSend => sendTail
  | .crossReceive => receiveTail
  | p => s p

end RAMTape.SortRow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRecordCode
section
/-! # Returning stack routines for sorting, selecting and validating two complete records -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

open BurstRAM RAMBoundary

/-- Select either a record-equality check or a sorting comparison that retains the designated
minimum or maximum. -/
inductive Mode where
  | verify | select (keepMin : Bool)
  deriving DecidableEq, Fintype

/-- Post-comparison transfer through the saved operands, temporary staging and next-block
output, including the discard and verification cases. -/
inductive Route where
  | verifyLeft | verifyRight | discardOther (takeLeft : Bool) | saved (takeLeft : Bool) | staged
  deriving DecidableEq, Fintype

/-- The stack to drain at this cleanup or transfer step. -/
def Route.src : Route → Port
  | .verifyLeft => .savedLeft
  | .verifyRight => .savedRight
  | .discardOther left => if left then .savedRight else .savedLeft
  | .saved left => if left then .savedLeft else .savedRight
  | .staged => .tmp

/-- Destination for a moved bit, using staging and then the next block for the selected
operand. Verification and discard routes drop the bit. -/
def Route.dst : Route → Option Port
  | .saved _ => some .tmp
  | .staged => some .next
  | _ => none

/-- Control of a five-field comparator, retaining the observed fields, cleanup route and
Boolean verdict through the final return. -/
inductive State where
  | field (i : Fin 5) (info : RecordInfo) (s : FieldState)
  | clean (route : Route) (ok : Bool)
  | put (route : Route) (ok bit : Bool)
  | emit (ok : Bool)
  | done
  deriving DecidableEq, Fintype

/-- Choose the next cleanup, staging or verdict state after exhausting the current route's
source stack. -/
def Route.after (ok : Bool) : Route → State
  | .verifyLeft => .clean .verifyRight ok
  | .verifyRight | .staged => .emit ok
  | .discardOther left => .clean (.saved left) ok
  | .saved _ => .clean .staged ok

/-- Check that each scanned five-word operand is a canonical encoded record. -/
def bothCanonical (info : RecordInfo) : Bool :=
  canonical (fun i ↦ (info i).left) && canonical (fun i ↦ (info i).right)

/-- After all fields are scanned, choose the operand-transfer route and verdict for equality
checking or minimum/maximum selection. -/
def cleanup (mode : Mode) (info : RecordInfo) : State :=
  match mode with
  | .verify => .clean .verifyLeft (bothCanonical info && equalDecision info)
  | .select keepMin => .clean (.discardOther (leDecision info == keepMin)) (bothCanonical info)

def emptyInfo : RecordInfo := fun _ ↦ ⟨.zero,.zero,.eq⟩

/-- Save the observation for the completed field, then start the next field or proceed to
cleanup after field five. -/
def fieldExit (mode : Mode) (j : Fin 5) (f : RecordInfo) (s : WordState) : State :=
  let newInfo := Function.update f j (observe s)
  if h : j.val + 1 < 5 then .field ⟨j.val+1,h⟩ newInfo (.tick WordState.start)
  else cleanup mode newInfo

/-- Execute the field comparisons, drain or transfer the saved records, and emit the validity
bit for the selected mode. -/
def recordCode (mode : Mode) : StackCode Port State
  | .field j info (.done s) => .goto (fieldExit mode j info s)
  | .field j info s => (fieldCode s).rename id (.field j info)
  | .clean route ok => .pop route.src fun x ↦ x.elim (route.after ok) fun bit ↦
      if route.dst.isSome then .put route ok bit else .clean route ok
  | .put route ok bit => .push (route.dst.getD .tmp) bit (.clean route ok)
  | .emit ok => .push .valid ok .done
  | .done => .halt true

/-- Start at field zero with empty field observations and an initial word comparison state. -/
def entry : State := .field 0 emptyInfo (.tick WordState.start)

/-- Package the five-field record comparator as a returning finite routine for the chosen mode. -/
def routine (mode : Mode) : FiniteRoutine Port :=
  FiniteRoutine.ofStackCode (recordCode mode) id entry (fun s ↦ decide (s = .done))

/-- Sort two raw records and stage the requested minimum or maximum with a canonical-format
verdict. -/
def select (keepMin : Bool) : FiniteRoutine Port := routine (.select keepMin)
/-- Consume both records and emit the verdict that they are canonical and equal in all fields. -/
def verify : FiniteRoutine Port := routine .verify

/-- Validity flag for a sorting selection, requiring both operands to be canonically encoded. -/
def selectOK {w : ℕ} (a b : RawSlot w) : Bool := bothCanonical (expected a b)
/-- Validity flag for checking a transmitted copy, requiring canonical encodings and equal
words in all five fields. -/
def verifyOK {w : ℕ} (a b : RawSlot w) : Bool := selectOK a b && equalDecision (expected a b)

/-- The raw operand selected by the record order and the wire's minimum-or-maximum direction. -/
def chosen {w : ℕ} (keepMin : Bool) (a b : RawSlot w) : RawSlot w :=
  if leDecision (expected a b) == keepMin then a else b

/-- The returned validity bit for a comparison checks both five-word encodings. -/
theorem selectOK_iff {w : ℕ} (hw : 2 ≤ w) (a b : RawSlot w) :
    selectOK a b = true ↔ (∃ r, (RAMSerialization.recordFormat hw).words r = a) ∧
      ∃ r, (RAMSerialization.recordFormat hw).words r = b := by
  simp only [selectOK, bothCanonical, expected, Bool.and_eq_true, canonical_iff hw]

/-- The outgoing field must be exactly the same canonical five words as
the staged local record. -/
theorem verifyOK_iff {w : ℕ} (hw : 2 ≤ w) (a b : RawSlot w) :
    verifyOK a b = true ↔ (∃ r, (RAMSerialization.recordFormat hw).words r = a) ∧ a = b := by
  rw [verifyOK, Bool.and_eq_true, selectOK_iff hw, equalDecision_eq, decide_eq_true_iff]
  constructor
  · exact fun h ↦ ⟨h.1.1, h.2⟩
  · rintro ⟨h,rfl⟩; exact ⟨⟨h,h⟩,rfl⟩

/-- The selected bit string represents the requested comparator output
even when a malformed slot was presented and its validity bit is false. -/
theorem chosen_parsed {w : ℕ} (hw : 2 ≤ w) (keepMin : Bool) (a b : RawSlot w) :
    RAMSort.parsedSlot hw (chosen keepMin a b) =
      if keepMin then min (RAMSort.parsedSlot hw a) (RAMSort.parsedSlot hw b)
      else max (RAMSort.parsedSlot hw a) (RAMSort.parsedSlot hw b) := by
  unfold chosen
  rw [leDecision_eq hw]
  by_cases he : RAMSort.parsedSlot hw a ≤ RAMSort.parsedSlot hw b
  · cases keepMin <;> simp [he]
  · have hr := le_of_not_ge he
    cases keepMin <;> simp [he,min_eq_right hr,max_eq_left hr]

private theorem install_id (base small : Stacks Port) : installStacks id base small = small := by
  funext p
  exact installStacks_at Function.injective_id base small p

private def prefixInfo (n : ℕ) (f : RecordInfo) : RecordInfo :=
  fun i ↦ if i.val < n then f i else emptyInfo i

private def position (mode : Mode) (f : RecordInfo) (n : ℕ) : State :=
  if h : n < 5 then .field ⟨n,h⟩ (prefixInfo n f) (.tick WordState.start) else cleanup mode f

private theorem fieldExit_eq {w : ℕ} (mode : Mode) (j : Fin 5) (a b : RawSlot w) (s : WordState)
    (hobs : observe s = expected a b j) :
    fieldExit mode j (prefixInfo j.val (expected a b)) s = position mode (expected a b) (j.val+1) := by
  let f := expected a b
  have hf : Function.update (prefixInfo j.val f) j (observe s) = prefixInfo (j.val+1) f := by
    funext k
    by_cases he : k = j
    · subst k; simp [prefixInfo, hobs, f]
    · have hn : k.val ≠ j.val := fun hv ↦ he (Fin.ext hv)
      have hlt : k.val < j.val + 1 ↔ k.val < j.val := by omega
      simp [Function.update_of_ne he, prefixInfo, hlt]
  change fieldExit mode j (prefixInfo j.val f) s = position mode f (j.val+1)
  unfold fieldExit
  rw [hf]
  unfold position
  split
  · rfl
  · have hall : prefixInfo (j.val+1) f = f := by
      funext k
      have hk := k.isLt
      simp [prefixInfo, show k.val < j.val+1 by omega]
    simp [hall]

private theorem field_run (mode : Mode) {w : ℕ} (a b : RawSlot w) (j : Fin 5) (base : Bank) :
    StackRuns (recordCode mode) (8*w+3) (position mode (expected a b) j.val)
      {base with left := wordBits (a j) ++ base.left, right := wordBits (b j) ++ base.right, width := List.replicate w true, widthBack := []}.stacks
      (position mode (expected a b) (j.val+1))
      {base with width := List.replicate w true, widthBack := [], savedLeft := (wordBits (a j)).reverse ++ base.savedLeft, savedRight := (wordBits (b j)).reverse ++ base.savedRight}.stacks := by
  let f := expected a b
  have hr := field_runs WordState.start base (wordBits (a j)) (wordBits (b j)) (by simp)
  have hl := hr.lift (target := recordCode mode) id Function.injective_id (.field j (prefixInfo j.val f))
    (fun _ ↦ []) (fun q hq ↦ by cases q <;> first | rfl | contradiction)
  simp only [install_id, length_wordBits] at hl
  rw [position, dite_eq_left j.isLt]
  have hx := fieldExit_eq mode j a b _ (observe_fold a b j)
  exact hl.trans (.cons (.goto (show recordCode mode _ = .goto _ from congrArg StackOp.goto hx)) (.nil ..))

private theorem bytes_fields {w : ℕ} (a : RawSlot w) :
    Boundary.recordBytes a = wordBits (a 0) ++ (wordBits (a 1) ++ (wordBits (a 2) ++
      (wordBits (a 3) ++ wordBits (a 4)))) := by
  rw [Boundary.recordBytes, Boundary.recordWords, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

/-- The five-word pass consumes exactly two records and preserves their
complete bit strings on the two save stacks. -/
theorem record_run (mode : Mode) {w : ℕ} (a b : RawSlot w) (base : Bank) :
    StackRuns (recordCode mode) (5*(8*w+3)) entry
      {base with left := Boundary.recordBytes a ++ base.left, right := Boundary.recordBytes b ++ base.right, width := List.replicate w true, widthBack := []}.stacks
      (cleanup mode (expected a b))
      {base with width := List.replicate w true, widthBack := [], savedLeft := (Boundary.recordBytes a).reverse ++ base.savedLeft, savedRight := (Boundary.recordBytes b).reverse ++ base.savedRight}.stacks := by
  let go (j : Fin 5) (lt rt ls rs : List Bool) :=
    field_run mode a b j {base with left := lt, right := rt, savedLeft := ls, savedRight := rs}
  let n := 8*w+3
  rw [show 5*(8*w+3) = n+(n+(n+(n+n))) by omega]
  simp only [bytes_fields, List.append_assoc, List.reverse_append]
  refine (go 0 _ _ base.savedLeft base.savedRight).trans ?_
  refine (go 1 _ _ _ _).trans ?_
  refine (go 2 _ _ _ _).trans ?_
  refine (go 3 _ _ _ _).trans ?_
  let saved (z : RawSlot w) (s : List Bool) := (wordBits (z 3)).reverse ++
    ((wordBits (z 2)).reverse ++ ((wordBits (z 1)).reverse ++ ((wordBits (z 0)).reverse ++ s)))
  exact go 4 base.left base.right (saved a base.savedLeft) (saved b base.savedRight)

end RAMTape.Sorter

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortCompare
section
/-! # Return values and exact costs of the physical sorting comparator -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

open RAMBoundary

private theorem discard_run (mode : Mode) (r : Route) (ok : Bool) (hd : r.dst = none)
    (s : Stacks Port) (xs : List Bool) :
    StackRuns (recordCode mode) (xs.length + 1) (.clean r ok) (Function.update s r.src xs)
      (r.after ok) (Function.update s r.src []) := by
  induction xs with
  | nil =>
    refine StackRuns.cons (.pop rfl) ?_
    simp only [Function.update_self, List.head?_nil, List.tail_nil, Option.elim_none, Function.update_idem]
    exact .nil ..
  | cons x xs ih =>
    refine StackRuns.cons (.pop rfl) ?_
    simp only [Function.update_self, List.head?_cons, List.tail_cons, Option.elim_some,
      Function.update_idem, hd, Option.isSome_none, Bool.false_eq_true, ite_false]
    exact ih

private def pair (s : Stacks Port) (src dst : Port) (x y : List Bool) : Stacks Port :=
  Function.update (Function.update s src x) dst y

private theorem move_run (mode : Mode) (r : Route) (ok : Bool) (dst : Port)
    (hd : r.dst = some dst) (hne : r.src ≠ dst) (s : Stacks Port) (xs ys : List Bool) :
    StackRuns (recordCode mode) (2*xs.length+1) (.clean r ok) (pair s r.src dst xs ys)
      (r.after ok) (pair s r.src dst [] (xs.reverse ++ ys)) := by
  have getSrc (a b : List Bool) : pair s r.src dst a b r.src = a := by simp [pair, hne]
  have getDst (a b : List Bool) : pair s r.src dst a b dst = b := by simp [pair]
  have setSrc (a b c : List Bool) : Function.update (pair s r.src dst a b) r.src c =
      pair s r.src dst c b := by simp only [pair]; rw [Function.update_comm hne.symm, Function.update_idem]
  have setDst (a b c : List Bool) : Function.update (pair s r.src dst a b) dst c =
      pair s r.src dst a c := by simp [pair]
  induction xs generalizing ys with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, List.reverse_nil, List.nil_append]
    refine StackRuns.cons (.pop rfl) ?_
    simp only [getSrc, List.head?_nil, List.tail_nil, Option.elim_none, setSrc]
    exact .nil ..
  | cons x xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    refine StackRuns.cons (.pop rfl) ?_
    simp only [getSrc, List.head?_cons, List.tail_cons, Option.elim_some, setSrc,
      hd, Option.isSome_some, ite_true]
    refine StackRuns.cons (.push rfl) ?_
    simp only [hd, Option.getD_some, getDst, setDst]
    exact ih (x :: ys)

private theorem discard_bank (mode : Mode) (r : Route) (ok : Bool) (hd : r.dst = none) (s : Bank) :
    StackRuns (recordCode mode) ((s.stacks r.src).length+1) (.clean r ok) s.stacks
      (r.after ok) (s.update r.src []).stacks := by
  simpa only [Function.update_eq_self, Bank.update_stacks] using discard_run mode r ok hd s.stacks (s.stacks r.src)

private theorem move_bank (mode : Mode) (r : Route) (ok : Bool) (dst : Port)
    (hd : r.dst = some dst) (hne : r.src ≠ dst) (s : Bank) :
    StackRuns (recordCode mode) (2*(s.stacks r.src).length+1) (.clean r ok) s.stacks
      (r.after ok) ((s.update r.src []).update dst ((s.stacks r.src).reverse ++ s.stacks dst)).stacks := by
  simpa only [pair, Function.update_eq_self, Bank.update_stacks] using
    move_run mode r ok dst hd hne s.stacks (s.stacks r.src) (s.stacks dst)

private theorem emit_run (mode : Mode) (ok : Bool) (b : Bank) :
    StackRuns (recordCode mode) 1 (.emit ok) b.stacks .done {b with valid := ok :: b.valid}.stacks := by
  refine StackRuns.cons (.push rfl) ?_
  rw [Bank.update_stacks]; exact .nil ..

/-- Isolate two records, leaving the supplied tails and destination history
untouched until they are needed. -/
def ready {w : ℕ} (a b : RawSlot w) (s : Bank) : Bank :=
  {s with left := Boundary.recordBytes a ++ s.left, right := Boundary.recordBytes b ++ s.right,
          width := List.replicate w true, widthBack := [], savedLeft := [], savedRight := [], tmp := []}

/-- A clean return bank with the new validity bit. The caller may latch
this bit or reject as soon as it is false. -/
def returned (w : ℕ) (s : Bank) (ok : Bool) (bytes : List Bool) : Bank :=
  {s with width := List.replicate w true, widthBack := [], savedLeft := [], savedRight := [], tmp := [],
          next := bytes ++ s.next, valid := ok :: s.valid}

def saved {w : ℕ} (a b : RawSlot w) (s : Bank) : Bank :=
  {s with width := List.replicate w true, widthBack := [], savedLeft := (Boundary.recordBytes a).reverse,
          savedRight := (Boundary.recordBytes b).reverse, tmp := []}

private theorem scan_saved (mode : Mode) {w : ℕ} (a b : RawSlot w) (s : Bank) :
    StackRuns (recordCode mode) (5*(8*w+3)) entry (ready a b s).stacks
      (cleanup mode (expected a b)) (saved a b s).stacks := by
  simpa only [ready,saved,List.append_nil] using
    record_run mode a b {s with savedLeft := [], savedRight := [], tmp := []}

theorem returning (mode : Mode) (k : ℕ) (s t : Bank)
    (h : StackRuns (recordCode mode) k entry s.stacks .done t.stacks) :
    (routine mode).Runs k s.stacks t.stacks := by
  apply FiniteRoutine.runs_ofStackCode_framed (ports := id) Function.injective_id
    (normal := fun q ↦ decide (q = State.done)) (entry := entry) (exit := .done)
    (by rfl) (by rfl) (fun q hq ↦ by obtain rfl := of_decide_eq_true hq; rfl) h
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact fun j hj ↦ (hj j rfl).elim

/-- Verifying an outgoing slot compares all five raw words and rejects
noncanonical records through the returned bit. No input values affect its clock. -/
theorem verify_runs {w : ℕ} (a b : RawSlot w) (s : Bank) :
    verify.Runs (50*w+18) (ready a b s).stacks (returned w s (verifyOK a b) []).stacks := by
  let ok := verifyOK a b
  let start := saved a b s
  let x := start.update .savedLeft []
  let y := x.update .savedRight []
  have h₀ := scan_saved .verify a b s
  have h₁ := discard_bank .verify .verifyLeft ok rfl start
  have h₂ := discard_bank .verify .verifyRight ok rfl x
  have h₃ := emit_run .verify ok y
  have hh := h₀.trans (h₁.trans (h₂.trans h₃))
  simp only [Route.src, start, x, saved, Bank.update, Bank.stacks, List.length_reverse,
    Boundary.length_recordBytes] at hh
  apply returning
  convert hh using 1 <;> first | rfl | omega

private theorem select_left {w : ℕ} (keepMin ok : Bool) (a b : RawSlot w) (s : Bank) :
    StackRuns (recordCode (.select keepMin)) (25*w+4) (.clean (.discardOther true) ok) (saved a b s).stacks
      .done (returned w s ok (Boundary.recordBytes a).reverse).stacks := by
  let mode := Mode.select keepMin
  let start := saved a b s
  let x := start.update .savedRight []
  let y := (x.update .savedLeft []).update .tmp ((x.stacks .savedLeft).reverse ++ x.stacks .tmp)
  let z := (y.update .tmp []).update .next ((y.stacks .tmp).reverse ++ y.stacks .next)
  have hd := discard_bank mode (.discardOther true) ok rfl start
  have hm := move_bank mode (.saved true) ok .tmp rfl (by decide) x
  have hn := move_bank mode .staged ok .next rfl (by decide) y
  have he := emit_run mode ok z
  have hh := hd.trans (hm.trans (hn.trans he))
  simp only [start,x,y,z,saved,Bank.update,Bank.stacks,Route.src,ite_true,List.length_reverse,
    List.reverse_reverse,List.append_nil,Boundary.length_recordBytes] at hh
  convert hh using 1 <;> first | rfl | omega

private theorem select_right {w : ℕ} (keepMin ok : Bool) (a b : RawSlot w) (s : Bank) :
    StackRuns (recordCode (.select keepMin)) (25*w+4) (.clean (.discardOther false) ok) (saved a b s).stacks
      .done (returned w s ok (Boundary.recordBytes b).reverse).stacks := by
  let mode := Mode.select keepMin
  let start := saved a b s
  let x := start.update .savedLeft []
  let y := (x.update .savedRight []).update .tmp ((x.stacks .savedRight).reverse ++ x.stacks .tmp)
  let z := (y.update .tmp []).update .next ((y.stacks .tmp).reverse ++ y.stacks .next)
  have hd := discard_bank mode (.discardOther false) ok rfl start
  have hm := move_bank mode (.saved false) ok .tmp rfl (by decide) x
  have hn := move_bank mode .staged ok .next rfl (by decide) y
  have he := emit_run mode ok z
  have hh := hd.trans (hm.trans (hn.trans he))
  simp only [start,x,y,z,saved,Bank.update,Bank.stacks,Route.src,Bool.false_eq_true,ite_false,
    List.length_reverse,List.reverse_reverse,List.append_nil,Boundary.length_recordBytes] at hh
  convert hh using 1 <;> first | rfl | omega

/-- Select the comparator output and append its reversed five-word encoding
to the backward destination block. All scratch stacks are empty on return. -/
theorem select_runs {w : ℕ} (keepMin : Bool) (a b : RawSlot w) (s : Bank) :
    (select keepMin).Runs (65*w+19) (ready a b s).stacks
      (returned w s (selectOK a b) (Boundary.recordBytes (chosen keepMin a b)).reverse).stacks := by
  apply returning
  rw [show 65*w+19 = 5*(8*w+3)+(25*w+4) by omega]
  apply (scan_saved (.select keepMin) a b s).trans
  by_cases h : (leDecision (expected a b) == keepMin) = true
  · simpa [cleanup,h,chosen,selectOK] using select_left keepMin (selectOK a b) a b s
  · have hf := Bool.eq_false_iff.mpr h
    simpa [cleanup,hf,chosen,selectOK] using select_right keepMin (selectOK a b) a b s

end RAMTape.Sorter

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowProgram
section
/-!
# The fixed finite stack control for one sorting row

The public address routine delivers the local-stride and orientation bits.
A local row fetches both operands from the current array. A cross-site row
verifies the sent copy and then combines a freshly fetched local record
with the receive. The two physical incident streams are consumed only by
the corresponding cross-site operations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

/-- Run the row comparator on the chosen right operand and retain the minimum or maximum as
directed. -/
def select (src : RightSource) (keepMin : Bool) : FiniteRoutine Port :=
  (Sorter.select keepMin).onPorts (comparePorts src)

/-- Compare the staged local record with the outgoing record and emit the verification flag. -/
def verify : FiniteRoutine Port := Sorter.verify.onPorts (comparePorts .outgoing)

/-- Pop the public comparator orientation and consume the two staged
records. A missing address decision rejects. -/
def oriented (src : RightSource) : FiniteRoutine Port :=
  .ofRoutine (Routine.popCase Port.orientation (Routine.halt false) (select src false).body
    (select src true).body)

/-- Fetch the current row and its local partner, then apply the comparison in the requested
orientation. -/
def localPass : FiniteRoutine Port :=
  (fetch .first).followedBy ((fetch .other).followedBy (oriented .localRegister))

/-- Verify the outgoing copy against the current row, fetch that row again, and compare it with
the incoming partner. -/
def crossPass : FiniteRoutine Port :=
  (fetch .first).followedBy (verify.followedBy ((fetch .first).followedBy (oriented .incoming)))

def branch : FiniteRoutine Port :=
  .ofRoutine (Routine.popCase Port.localFlag (Routine.halt false) crossPass.body localPass.body)

/-- Dispatch on the local-stride flag, execute the corresponding row pass, and clear the
partner offset. -/
def program : FiniteRoutine Port := branch.followedBy clearPartner

end RAMTape.SortRow

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamClockedProgram
section


/-! # The signed local processor clock on every physical input

The program measures the length of its own literal input, builds a unary clock, and then
executes the signed stack validator. It rejects if the clock expires. Even malformed inputs
cannot evade this clock. The input length and the fuel are computed inside the machine.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamClocked

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

/-- Separate original validator stacks, unary arithmetic stacks, and input-reader scratch. -/
inductive Port (K : Type) where
  | user (p : K)
  | tally (p : SiteFuel.Port)
  | reader (p : InputPort)
  deriving DecidableEq, Fintype

variable {K Q : Type} [DecidableEq K]

def readerPort (input : K) : InputPort → Port K
  | .input => .user input
  | .size => .tally .length
  | p => .reader p

omit [DecidableEq K] in
private theorem reader_inj (input : K) : Function.Injective (readerPort input) := by
  rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [readerPort]

def guardPort : (K ⊕ Unit) → Port K
  | .inl p => .user p
  | .inr _ => .tally .fuel

omit [DecidableEq K] in
private theorem guard_inj : Function.Injective (guardPort (K := K)) := by
  rintro (p | ⟨⟩) (r | ⟨⟩) <;> simp [guardPort]

/-- Fixed length measurement and unary power routine preceding the validator. -/
def startup (input : K) (u : ℕ) : FiniteRoutine (Port K) :=
  ((FiniteRoutine.ofRoutine InputReader.lengthRoutine).onPorts (readerPort input)).followedBy
    ((FiniteRoutine.ofRoutine (SiteFuel.program u).code).onPorts Port.tally)

/-- Exact number of stack instructions used to construct the clock from the input. -/
def prepSteps (u n : ℕ) : ℕ := 5*n + 2 + (SiteFuel.program u).work (SiteFuel.initial n 0 0)

def prepared (input : K) (u : ℕ) (raw : Word) : Stacks (Port K) :=
  Function.update (Function.update (labeledInput (Port.user input) raw) (.tally .length)
    (List.replicate raw.length true)) (.tally .fuel) (List.replicate (raw.length^u) true)

theorem startup_runs (input : K) (u : ℕ) (raw : Word) :
    (startup input u).Runs (prepSteps u raw.length) (labeledInput (Port.user input) raw) (prepared input u raw) := by
  let s := labeledInput (Port.user input) raw
  let mid := Function.update s (.tally .length) (List.replicate raw.length true)
  let small := labeledInput InputPort.input raw
  have pre := InputReader.lengthRoutine_runs small (by simp [small, labeledInput])
  have hpre : ((FiniteRoutine.ofRoutine InputReader.lengthRoutine).onPorts (readerPort input)).Runs
      (5*raw.length+2) s mid := by
    apply FiniteRoutine.runs_onPorts_framed _ (reader_inj input) (h := pre)
    · intro k; cases k <;> simp [readerPort, s, small, labeledInput]
    · intro k; cases k <;> simp [readerPort, mid, s, small, labeledInput]
    · intro p hp
      exact Function.update_of_ne (Ne.symm (hp .size)) ..
  have pow := SiteFuel.runs raw.length 0 0 u
  have hpow : ((FiniteRoutine.ofRoutine (SiteFuel.program u).code).onPorts Port.tally).Runs
      ((SiteFuel.program u).work (SiteFuel.initial raw.length 0 0)) mid (prepared input u raw) := by
    apply FiniteRoutine.runs_onPorts_framed _ (fun _ _ => Port.tally.inj) (h := pow)
    · intro k; cases k <;> simp [mid, s, labeledInput, Tally.encode, SiteFuel.initial]
    · intro k; cases k <;> simp [prepared, labeledInput, Tally.encode, SiteFuel.initial, SiteFuel.result, SiteFuel.powered]
    · intro p hp
      exact Function.update_of_ne (Ne.symm (hp .fuel)) ..
  exact hpre.followedBy hpow

/-- The measured-clock control starts in its deterministic prefix and then follows the
original branching validator, consuming one guard bit per original instruction. -/
def code (input : K) (u : ℕ) (src : StackCode K Q) (start : Q) :
    StackCode (Port K) ((startup input u).State ⊕ TeamGuard.Phase Q)
  | .inl q => ((startup input u).body.code q).rename id
      (Option.elim · (.inr (.check start)) Sum.inl)
  | .inr q => (TeamGuard.code src q).rename guardPort Sum.inr

/-- The sign is read only at the validator's own accepting instruction. -/
def negative (input : K) (u : ℕ) (neg : Q → Bool) : (startup input u).State ⊕ TeamGuard.Phase Q → Bool :=
  Sum.elim (fun _ => false) (TeamGuard.negative neg)

private theorem startup_linked (input : K) (u : ℕ) (src : StackCode K Q) (start : Q) (raw : Word) :
    StackRuns (code input u src start) (prepSteps u raw.length) (.inl (startup input u).body.entry)
      (labeledInput (Port.user input) raw) (.inr (.check start)) (prepared input u raw) := by
  let label (z : Option (startup input u).State) : (startup input u).State ⊕ TeamGuard.Phase Q := z.elim (.inr (.check start)) Sum.inl
  have row (q) (hc : ((startup input u).body.standalone q).returns = false) :
      code input u src start (label q) = ((startup input u).body.standalone q).rename id label := by
    cases q with
    | none => contradiction
    | some q => rfl
  let base := labeledInput (Port.user input) raw
  have eqs (s : Stacks (Port K)) : installStacks id base s = s := by
    funext i; exact installStacks_at Function.injective_id base s i
  simpa only [eqs, label, Option.elim_some, Option.elim_none] using (startup_runs input u raw).lift id Function.injective_id label base row

/-- The fixed input-measuring machine halts on every string. Its path value is the original
validator's signed count at exactly `raw.length^u` steps, even when the latter times out. -/
theorem stack_run (input : K) (u : ℕ) (src : StackCode K Q) (neg : Q → Bool) (start : Q) (raw : Word) :
    let T := 2 * raw.length^u + 2 + prepSteps u raw.length
    let P := code input u src start
    let q := Sum.inl (startup input u).body.entry
    let s := labeledInput (Port.user input) raw
    StopsWithin P T q s ∧ TeamStack.paths P (negative input u neg) T q s =
      TeamStack.paths src neg (raw.length^u) start (labeledInput input raw) := by
  intro T P q s
  let sz := raw.length^u
  let data := labeledInput input raw
  let base := prepared input u raw
  have hbase : installStacks guardPort base (TeamGuard.bank data sz) = base := by
    apply installStacks_eq guard_inj
    rintro (p | ⟨⟩) <;> simp [base, data, sz, prepared, guardPort, TeamGuard.bank, labeledInput]
  have ⟨hs, hv⟩ := TeamGuard.executes src neg start data sz
  have hst := (stopsWithin_lift (target := P) guardPort guard_inj Sum.inr base (fun _ => rfl)
    (2*sz+2) (.check start) (TeamGuard.bank data sz)).mpr hs
  have hval := TeamGuard.paths_lift (target := P) (neg := TeamGuard.negative neg) (neg' := negative input u neg)
    guardPort guard_inj Sum.inr base (fun _ => rfl) (fun _ => rfl) (2*sz+2) (.check start) (TeamGuard.bank data sz)
  rw [hbase] at hst hval
  have prep := startup_linked input u src start raw
  exact ⟨(prep.stopsWithin_iff (2*sz+2)).mpr hst,
    (TeamGuard.runs_paths prep (negative input u neg) (2*sz+2)).trans (hval.trans hv)⟩

/-- The complete startup, timeout checks, and quadratic two-tape compilation fit the
actual `n^100` coefficient clock. The length threshold may depend on the fixed stack bank. -/
theorem eventually_tape_clock (ports u : ℕ) (hu : 1 ≤ u) (hexp : 2*(u+2)+1 ≤ 100) :
    ∀ᶠ n : ℕ in atTop, let T := 2*n^u + 2 + prepSteps u n
      T * (6*(n+ports+T)+4) ≤ n^100 := by
  let c := (26*u+113)*2^(u+1)
  filter_upwards [eventually_ge_atTop (max 28 (max ports (c+11)))] with n hn
  have hn28 := (le_max_left ..).trans hn
  have hports := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have hc := (le_max_right ..).trans ((le_max_right ..).trans hn)
  have hn1 : 1 ≤ n := by omega
  let B := n^(u+1)
  have hBn : n ≤ B := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hBu : n^u ≤ B := Nat.pow_le_pow_right hn1 (Nat.le_succ u)
  have hp := SiteFuel.work_le n 0 0 u hu (Nat.zero_le _) (Nat.zero_le _)
  have hm : (n+1)^(u+1) ≤ (2*n)^(u+1) := Nat.pow_le_pow_left (by omega) _
  rw [mul_pow] at hm
  have hh := hp.trans (Nat.mul_le_mul_left (26*u+113) hm)
  rw [← Nat.mul_assoc] at hh
  change _ ≤ c*B at hh
  let T := 2*n^u+2+prepSteps u n
  have hT : T ≤ n^(u+2) := calc
    _ ≤ (c+11)*B := by dsimp only [T, prepSteps]; rw [Nat.add_mul]; omega
    _ ≤ n*B := Nat.mul_le_mul_right _ hc
    _ = _ := (Nat.pow_succ' ..).symm
  have hBig : n ≤ n^(u+2) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  change T * (6*(n+ports+T)+4) ≤ _
  calc
    _ ≤ n^(u+2)*(28*n^(u+2)) := Nat.mul_le_mul hT (by omega)
    _ = 28*n^(2*(u+2)) := by rw [Nat.mul_comm 2 (u+2), pow_mul]; ring
    _ ≤ n*n^(2*(u+2)) := Nat.mul_le_mul_right _ hn28
    _ = n^(2*(u+2)+1) := (Nat.pow_succ' ..).symm
    _ ≤ n^100 := Nat.pow_le_pow_right hn1 hexp

variable [Fintype K] [Fintype Q]

/-- Literal signed universal program that measures its own input and clocks the validator. -/
noncomputable def machine (input : K) (u : ℕ) (src : StackCode K Q) (neg : Q → Bool) (start : Q) : _root_.OAI.Computability.VPVNP.UniversalMachine.Program :=
  TeamStack.machine (labeledCode (Port.user input) (code input u src start)) (negative input u neg)
    (.inl (startup input u).body.entry)

/-- Every sufficiently long input carrying this single program, including malformed
validator payloads, returns exactly the `n^u`-step signed source computation. -/
theorem eventually_prefix_value (input : K) (u : ℕ) (hu : 1 ≤ u) (hexp : 2*(u+2)+1 ≤ 100)
    (src : StackCode K Q) (neg : Q → Bool) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ payload : Word,
      let raw := programPrefix (machine input u src neg start) ++ payload
      raw.length = n → signedCount raw.get = TeamStack.paths src neg (n^u) start (labeledInput input raw) := by
  filter_upwards [eventually_tape_clock (Fintype.card (Port K)+1) u hu hexp] with n clock
  intro payload raw hlen
  let T := 2*raw.length^u+2+prepSteps u raw.length
  have ⟨hs, hv⟩ := stack_run input u src neg start raw
  have h := TeamGuard.prefix_named (Port.user input) (code input u src start) (negative input u neg)
    (.inl (startup input u).body.entry) payload T hs
  change T * (6 * (raw.length + (Fintype.card (Port K)+1) + T) + 4) ≤ raw.length^100 → _ at h
  exact (h (by simpa only [T, hlen] using clock)).trans (by rw [← hlen]; exact hv)

end TeamClocked

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0194x0
section


-- SOURCE OAI.Computability.BorderVNP.CellCompactSize
section
/-! # Binary descriptor length for the private bounded-loop language

Each syntax node has a fixed tag and at most one binary numeric field. A loop
contributes one copy of its body, independent of the run-time iteration count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Number of nodes in an address expression, with binary fields counted as leaves. -/
def NatExpr.mass : NatExpr → ℕ
  | .lit _ | .index _ => 1
  | .add a b | .mul a b | .sub a b => 1+a.mass+b.mass

/-- Largest numeral or lexical depth in an address expression. -/
def NatExpr.field : NatExpr → ℕ
  | .lit n | .index n => n
  | .add a b | .mul a b | .sub a b => max a.field b.field

/-- Node count in the serialized command tree; address subtrees are included. -/
def Stmt.mass : Stmt → ℕ
  | .nil | .fixed _ => 1
  | .read a => 1+a.mass
  | .bit a i => 1+a.mass+i.mass
  | .seq a b => 1+a.mass+b.mass
  | .loop a s => 1+a.mass+s.mass
  | .ifEq a b s t => 1+a.mass+b.mass+s.mass+t.mass

/-- Largest binary literal in the finite descriptor. -/
def Stmt.field : Stmt → ℕ
  | .nil => 0
  | .fixed (.read j) => j
  | .fixed _ => 0
  | .read a => a.field
  | .bit a b => max a.field b.field
  | .seq a b => max a.field b.field
  | .loop a b => max a.field b.field
  | .ifEq a b s t => max (max a.field b.field) (max s.field t.field)

/-- The self-delimiting field uses two symbols per binary digit and an end marker. -/
theorem encodeNat_length (n : ℕ) : (encodeNat n).length = 2*n.size+1 := by
  have h (xs : List Bool) : (xs.flatMap (fun b => [true,b])).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons b xs ih => simp [ih,Nat.mul_succ]
  simp [encodeNat,h,Nat.size_eq_bits_len]

private theorem nat_code_le (a : NatExpr) (M : ℕ) (h : a.field ≤ M) :
    a.code.length ≤ a.mass * (2*M.size+10) := by
  induction a with
  | lit n | index n =>
    change n ≤ M at h
    have hs := Nat.size_le_size h
    simp [NatExpr.code, NatExpr.mass, encodeNat_length]; omega
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    have he := ha h₁
    have hf := hb h₂
    simp [NatExpr.code,NatExpr.mass,Nat.add_mul]; omega

private theorem stmt_code_le (s : Stmt) (M : ℕ) (h : s.field ≤ M) :
    s.code.length ≤ s.mass * (2*M.size+10) := by
  induction s with
  | nil => simp [Stmt.code,Stmt.mass]
  | fixed op =>
    cases op <;> simp [Stmt.code,Stmt.mass,Op.bits,NatExpr.code,encodeNat_length]
    case read k => exact (by have := Nat.size_le_size (show k ≤ M from h); omega)
  | read a =>
    have hh := nat_code_le a M h
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega
  | bit a b =>
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    have e := nat_code_le a M h₁
    have f := nat_code_le b M h₂
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega
  | seq a b ha hb =>
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    have e := ha h₁
    have f := hb h₂
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega
  | loop a b hb =>
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    have e := nat_code_le a M h₁
    have f := hb h₂
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega
  | ifEq a b s t hs ht =>
    obtain ⟨hab,hst⟩ := max_le_iff.mp h
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hab
    obtain ⟨h₃,h₄⟩ := max_le_iff.mp hst
    have e := nat_code_le a M h₁
    have f := nat_code_le b M h₂
    have g := hs h₃
    have j := ht h₄
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega

/-- Binary public descriptor size is linear in static syntax times the binary
length of the largest numeric field. -/
theorem Stmt.code_length_le (s : Stmt) : s.code.length ≤ s.mass*(2*s.field.size+10) :=
  stmt_code_le s _ le_rfl

/-- Static size of a list of compiled fragments counts only their single copies. -/
theorem mass_sequence (xs : List Stmt) : (sequence xs).mass = xs.length + (xs.map Stmt.mass).sum + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sequence,Stmt.mass] at ih ⊢; omega

/-- Boolean syntax including all named arithmetic address expressions. -/
def Term.mass : Term → ℕ
  | .lit _ => 1
  | .wire a => 1+a.mass
  | .paramBit a b => 1+a.mass+b.mass
  | .not a => 1+a.mass
  | .and a b | .or a b => 1+a.mass+b.mass

/-- The compiled syntax contains only a constant number of nodes per source node,
even inside an expression with dynamic addresses. -/
theorem Term.emit_mass_le (t : Term) (d : ℕ) : (t.emit d).mass ≤ 14*t.mass := by
  induction t generalizing d with
  | lit b => simp [emit,Stmt.mass,Term.mass]
  | wire a => simp [emit,Stmt.mass,Term.mass,NatExpr.mass]; omega
  | paramBit a b => simp [emit,Stmt.mass,Term.mass]
  | not a ha =>
    have h := ha d
    simp [emit,Term.mass,Stmt.mass,flip]; omega
  | and a b ha hb | or a b ha hb =>
    have he := ha d
    have hf := hb (d+1)
    simp [emit,Term.mass,Stmt.mass,mass_sequence,flip]; omega

/-- Compiling a guard adds its test and sequence nodes to the local expression. -/
theorem Term.guard_mass_le (t : Term) : t.guard.mass ≤ 14*t.mass+2 := by
  have h := t.emit_mass_le 0
  simp [guard,Stmt.mass]; omega

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteOutputStack
section
/-! # Field weights of elementary stack executions

A finite stack program may select its accepting weight from the final control
label. Counts of individual field values are recovered over the integers,
before reduction to the coefficient field. This transports the clock and
named-register proofs also in characteristic two.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape VPVNP.UniversalMachine
open scoped BigOperators

variable {K Q F : Type*} [DecidableEq K] [Field F]

/-- Field-valued accepting leaves of the bounded stack computation. -/
def paths (c : StackCode K Q) (weight : Q → F) : ℕ → Q → Stacks K → F
  | 0, _, _ => 0
  | t+1, q, s => match c q with
    | .push k b r => paths c weight t r (Function.update s k (b :: s k))
    | .pop k f => paths c weight t (f (s k).head?) (Function.update s k (s k).tail)
    | .goto r => paths c weight t r s
    | .choose l r => paths c weight t l s + paths c weight t r s
    | .halt b => if b then weight q else 0

def count (c : StackCode K Q) (test : Q → Bool) : ℕ → Q → Stacks K → ℕ
  | 0, _, _ => 0
  | t+1, q, s => match c q with
    | .push k b r => count c test t r (Function.update s k (b :: s k))
    | .pop k f => count c test t (f (s k).head?) (Function.update s k (s k).tail)
    | .goto r => count c test t r s
    | .choose l r => count c test t l s + count c test t r s
    | .halt b => (b && test q).toNat

private theorem sign_difference (c : StackCode K Q) (test : Q → Bool) (t : ℕ)
    (q : Q) (s : Stacks K) :
    TeamStack.paths c (fun _ => false) t q s - TeamStack.paths c test t q s =
      2 * (count c test t q s : ℤ) := by
  induction t generalizing q s with
  | zero => simp [TeamStack.paths, count]
  | succ t ih =>
    cases hc : c q with
    | push | pop | goto => simpa only [TeamStack.paths, count, hc] using ih _ _
    | choose l r =>
      simp only [TeamStack.paths, count, hc, Nat.cast_add]
      linarith only [ih l s, ih r s]
    | halt b => cases b <;> cases h : test q <;> simp [TeamStack.paths, count, hc, h, TeamTape.haltWeight]

private theorem paths_eq_count_sum [Fintype F] [DecidableEq F] (c : StackCode K Q) (w : Q → F)
    (t : ℕ) (q : Q) (s : Stacks K) :
    paths c w t q s = ∑ v : F, (count c (fun r => decide (w r = v)) t q s : F) * v := by
  induction t generalizing q s with
  | zero => simp [paths, count]
  | succ t ih =>
    cases hc : c q with
    | push | pop | goto => simpa only [paths, count, hc] using ih _ _
    | choose l r =>
      simp only [paths, count, hc, Nat.cast_add, add_mul, Finset.sum_add_distrib, ih]
    | halt b =>
      cases b <;> simp [paths, count, hc, Bool.toNat, ite_mul]

/-- Relabeling a stack bank and its finite control preserves the field value with
arbitrary accepting weights. -/
theorem paths_lift {L R : Type*} [DecidableEq L] {src : StackCode K Q} {target : StackCode L R}
    {w : Q → F} {w' : R → F} (ports : K → L) (hp : Function.Injective ports)
    (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels) (hv : ∀ q, w' (labels q) = w q)
    (t : ℕ) (q : Q) (s : Stacks K) :
    paths target w' t (labels q) (installStacks ports base s) = paths src w t q s := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih =>
    rw [paths, hc, paths]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih, hv]

variable {Port State : Type} [DecidableEq Port]

/-- Clock machinery returns zero at all its own states. The accepting source label
carries the original field weight. -/
def clockWeight (input : Port) (u : ℕ) (w : State → F) :
    (TeamClocked.startup input u).State ⊕ TeamGuard.Phase State → F
  | .inr (.execute q) => w q
  | _ => 0

/-- The named clock wrapper produces the genuine field-valued sum at the chosen
source fuel limit, even for malformed physical inputs. -/
theorem clock_value [Fintype F] (input : Port) (u : ℕ) (src : StackCode Port State)
    (w : State → F) (start : State) (raw : Word) :
    let T := 2 * raw.length^u + 2 + TeamClocked.prepSteps u raw.length
    let P := TeamClocked.code input u src start
    let q := Sum.inl (TeamClocked.startup input u).body.entry
    let s := StackCompiler.labeledInput (TeamClocked.Port.user input) raw
    paths P (clockWeight input u w) T q s =
      paths src w (raw.length^u) start (StackCompiler.labeledInput input raw) := by
  classical
  intro T P q s
  have test (neg : State → Bool) : TeamStack.paths P (TeamClocked.negative input u neg) T q s =
      TeamStack.paths src neg (raw.length^u) start (StackCompiler.labeledInput input raw) :=
    (TeamClocked.stack_run input u src neg start raw).2
  have hzero : TeamClocked.negative input u (fun _ : State => false) = fun _ => false := by
    funext z
    rcases z with _ | (_ | _ | _) <;> rfl
  rw [paths_eq_count_sum, paths_eq_count_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v = 0
  · simp [hv]
  have hv' : 0 ≠ v := Ne.symm hv
  let neg := fun z => decide (w z = v)
  have hneg : TeamClocked.negative input u neg = fun z => decide (clockWeight input u w z = v) := by
    funext z
    rcases z with _ | (_ | _ | _) <;> simp [TeamClocked.negative, TeamGuard.negative, clockWeight, neg, hv']
    exact decide_eq_decide.mpr Iff.rfl
  have htotal := test (fun _ => false)
  rw [hzero] at htotal
  have htest := test neg
  rw [hneg] at htest
  have h₁ := sign_difference P (fun z => decide (clockWeight input u w z = v)) T q s
  have h₂ := sign_difference src neg (raw.length^u) start (StackCompiler.labeledInput input raw)
  have hcount : count P (fun z => decide (clockWeight input u w z = v)) T q s =
      count src neg (raw.length^u) start (StackCompiler.labeledInput input raw) := by omega
  rw [hcount]

end FieldStack

end BorderVNP
end Computability
end OAI
end
end
