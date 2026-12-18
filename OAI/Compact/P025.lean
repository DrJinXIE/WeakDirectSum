module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import OAI.Grouped.G004
public import OAI.Compact.P007
public import OAI.Compact.P017
public import OAI.Grouped.G003
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.DeriveFintype
public import OAI.Fused.B0104
public import OAI.Compact.P013
public import Mathlib.Data.Nat.Bits
public import OAI.Fused.B0022
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin
public import OAI.Compact.P005
public import Mathlib.Order.Hom.Set
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
public import OAI.Grouped.G002

@[expose] public section

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSignedControl
section


/-! # Physical tape controls with signed halts

A finite control may mark any accepting instruction as negative. The literal table records
that sign in the second tape's head at the halt, using the same clock and continuing commands
as the original two-tape interpreter. Distinct branch slots retain their multiplicities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTape

open VPVNP.RAMTape VPVNP.UniversalMachine Turing

variable {Q : Type*} [Fintype Q]

noncomputable def number (start : Q) : Q ≃ Fin (Fintype.card Q) :=
  (Fintype.equivFin Q).trans (Equiv.swap (Fintype.equivFin Q start)
    ⟨0, Fintype.card_pos_iff.mpr ⟨start⟩⟩)

/-- Encode a signed halt by writing the sign symbol without moving the work head. -/
noncomputable def signedInstruction (start : Q) (negative : Bool) :
    Command Q → Instruction (Fintype.card Q)
  | .halt b => { instruction start (.halt b) with secondSymbol := if negative then 2 else 0 }
  | cmd => instruction start cmd

noncomputable def encodeRow (start : Q) (neg : Bool) : Choices Q → Branches (Fintype.card Q)
  | .stop => .stop
  | .one a => .one (signedInstruction start neg a)
  | .two a b => .two (signedInstruction start neg a) (signedInstruction start neg b)

/-- Compile the full signed finite control into a literal two-tape program. -/
noncomputable abbrev table (start : Q) (code : Control Q) (neg : Q → Bool) : Program :=
  ⟨Fintype.card Q, List.ofFn fun i : Fin (Fintype.card Q * 9) =>
    let q := (number start).symm ⟨i.val / 9, by omega⟩
    encodeRow start (neg q) (code q ⟨i.val % 9 / 3, by omega⟩ ⟨i.val % 3, by omega⟩),
    List.length_ofFn⟩

theorem lookup_signed (start : Q) (code : Control Q) (neg : Q → Bool) (q : Q)
    (t u : Tape Symbol) : branches (table start code neg) (running start q t u) =
      encodeRow start (neg q) (code q t.head u.head) := by
  let j := (number start q).val * 9 + t.head.val * 3 + u.head.val
  have hq := (number start q).isLt
  have hx := t.head.isLt
  have hy := u.head.isLt
  have hj : j < Fintype.card Q * 9 := by dsimp [j]; omega
  have hs : (running start q t u).state.val = (number start q).val + 2 := rfl
  unfold branches
  rw [hs, Nat.add_sub_cancel]
  change ((table start code neg).rows[j]?).getD (Branches.stop) = _
  unfold table
  rw [List.getElem?_eq_getElem (by simpa using hj)]
  simp only [Option.getD_some, List.getElem_ofFn]
  have h₁ : (⟨j / 9, by omega⟩ : Fin (Fintype.card Q)) = number start q :=
    Fin.ext (by dsimp [j]; omega)
  have h₂ : (⟨j % 9 / 3, by omega⟩ : Symbol) = t.head := Fin.ext (by dsimp [j]; omega)
  have h₃ : (⟨j % 3, by omega⟩ : Symbol) = u.head := Fin.ext (by dsimp [j]; omega)
  simp [h₁, h₂, h₃]

/-- Signed path count starting in a named state of the literal program. -/
noncomputable def value (start : Q) (code : Control Q) (neg : Q → Bool) (ticks : ℕ)
    (q : Q) (t u : Tape Symbol) : ℤ :=
  signedPaths (table start code neg) ticks (running start q t u)

/-- Contribution of a terminal instruction with its sign. -/
def haltWeight (accept negative : Bool) : ℤ := if accept then if negative then -1 else 1 else 0

/-- Value after carrying out one signed control command. -/
noncomputable def after (start : Q) (code : Control Q) (neg : Q → Bool) (ticks : ℕ)
    (q : Q) (t u : Tape Symbol) : Command Q → ℤ
  | .halt b => haltWeight b (neg q)
  | .next r x d y e => value start code neg ticks r (updateTape t x d) (updateTape u y e)

private theorem signed_advance (start : Q) (code : Control Q) (neg : Q → Bool) (ticks : ℕ)
    (q : Q) (t u : Tape Symbol) (cmd : Command Q) :
    signedPaths (table start code neg) ticks
      (advance (running start q t u) (signedInstruction start (neg q) cmd)) =
      after start code neg ticks q t u cmd := by
  cases cmd with
  | next => rfl
  | halt b =>
    cases b <;> cases hn : neg q <;> cases ticks <;>
      simp [signedPaths, signedInstruction, haltOutput, after, haltWeight, advance, instruction,
        updateTape, Tape.write, hn]

/-- A row in the signed physical table has exactly its prescribed signed sum of continuations. -/
theorem value_step (start : Q) (code : Control Q) (neg : Q → Bool) (ticks : ℕ) (q : Q)
    (t u : Tape Symbol) : value start code neg (ticks + 1) q t u =
      match code q t.head u.head with
      | .stop => 0
      | .one a => after start code neg ticks q t u a
      | .two a b => after start code neg ticks q t u a + after start code neg ticks q t u b := by
  have hs := running_state_ge_two start q t u
  have h1 : (running start q t u).state.val ≠ 1 := by omega
  have h0 : (running start q t u).state.val ≠ 0 := by omega
  unfold value
  rw [signedPaths.eq_def]
  simp only [h1, h0, ↓reduceIte, lookup_signed]
  cases code q t.head u.head <;> simp only [encodeRow, signed_advance]

/-- Deterministic tape runs preserve every subsequent signed contribution. -/
theorem runs_value {code : Control Q} {n q t u q' x y} (h : Runs code n q t u q' x y)
    (start : Q) (neg : Q → Bool) (fuel : ℕ) :
    value start code neg (fuel + n) q t u = value start code neg fuel q' x y := by
  induction h with
  | nil => rfl
  | cons hs _ ih => rw [Nat.add_succ, value_step, hs]; exact ih

end TeamTape

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamPrivateCleanup
section


/-! # Reclaiming the private stacks at a team validator return

The finite control visits the private ports once in a fixed order. Each nonempty pop
discards one bit, each empty pop advances to the next port, and the last instruction
returns to the caller. The caller may choose the return label using a sign held in control.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCleanup

open VPVNP.RAMTape VPVNP.SliceArithmetic.CallClear

variable {k : ℕ} {K L R : Type}

/-- The number of pops and the final return, including one empty pop at every private port. -/
def steps [Fintype K] (s : Stacks K) : ℕ := (∑ i, (s i).length) + Fintype.card K + 1

private theorem cleanup_exact [DecidableEq K] (ks : List K) (hd : ks.Nodup) (s : Stacks K) :
    (cleanup ks).Runs ((ks.map fun i => (s i).length).sum + ks.length + 1) s (erased ks s) := by
  induction ks generalizing s with
  | nil =>
    have h : erased [] s = s := by funext j; simp [erased]
    rw [h]
    exact Routine.runs_ret s
  | cons i ks ih =>
    obtain ⟨hi, hd⟩ := List.nodup_cons.mp hd
    have lengths : (ks.map fun j => ((Function.update s i []) j).length) =
        (ks.map fun j => (s j).length) := by
      apply List.map_congr_left
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [Function.update_of_ne hji]
    have bank : erased ks (Function.update s i []) = erased (i :: ks) s := by
      funext j
      by_cases hji : j = i <;> by_cases hj : j ∈ ks <;> simp [erased, hji, hj]
    have tail := ih hd (Function.update s i [])
    rw [lengths, bank] at tail
    simpa only [cleanup, List.map_cons, List.sum_cons, List.length_cons, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using (clear_runs i s).followedBy tail

/-- Visit the private stacks in numerical order and return with all of them empty. -/
def routine (k : ℕ) : FiniteRoutine (Fin k) := cleanup (List.finRange k)

/-- Every private bit is popped exactly once, including on a completely empty bank. -/
theorem runs (s : Stacks (Fin k)) : (routine k).Runs (steps s) s (fun _ => []) := by
  have h := cleanup_exact (List.finRange k) (List.nodup_finRange k) s
  have hb : erased (List.finRange k) s = fun _ => [] := by funext i; simp [erased]
  simpa only [routine, steps, Fintype.card_fin, ← List.sum_toFinset _ (List.nodup_finRange k),
    List.toFinset_finRange, List.length_finRange, hb] using h

/-- The installed routine empties its private bank and preserves every other port. -/
theorem runs_onPorts [DecidableEq L] (ports : Fin k → L) (hp : Function.Injective ports)
    (base : Stacks L) :
    ((routine k).onPorts ports).Runs (steps (base ∘ ports)) base
      (installStacks ports base (fun _ => [])) := by
  have h := (routine k).runs_onPorts hp base (runs (base ∘ ports))
  rwa [installStacks_eq hp base (base ∘ ports) (fun _ => rfl)] at h

/-- Choose a fixed order for any finite set of private port names. -/
noncomputable def all (K : Type) [Fintype K] : FiniteRoutine K :=
  cleanup (List.ofFn (Fintype.equivFin K).symm)

/-- Cleanup of a finite named bank has the same exact cost as cleanup in numerical order. -/
theorem all_runs [Fintype K] [DecidableEq K] (s : Stacks K) :
    (all K).Runs (steps s) s (fun _ => []) := by
  let e := (Fintype.equivFin K).symm
  have h := cleanup_exact (List.ofFn e) (List.nodup_ofFn.mpr e.injective) s
  have hm (i : K) : i ∈ List.ofFn e := List.mem_ofFn.mpr (e.surjective i)
  have hb : erased (List.ofFn e) s = fun _ => [] := by funext i; simp [erased, hm]
  have hs := e.sum_comp (fun i => (s i).length)
  simpa only [all, e, steps, List.map_ofFn, List.sum_ofFn, Function.comp_apply, hs,
    List.length_ofFn, hb] using h

/-- An installed cleanup resumes at the caller's designated label in exactly its local time.
Using one label map per saved sign retains that sign through every pop and the return. -/
theorem all_linked [Fintype K] [DecidableEq K] [DecidableEq L] (target : StackCode L R)
    (ports : K → L) (hp : Function.Injective ports) (label : (all K).State → R)
    (resume : R) (base : Stacks L)
    (rows : ∀ q, target (label q) = ((all K).body.code q).rename ports (fun x => x.elim resume label)) :
    StackRuns target (steps (base ∘ ports)) (label (all K).body.entry) base resume
      (installStacks ports base (fun _ => [])) := by
  have h := (all_runs (base ∘ ports)).lift ports hp (fun x => x.elim resume label) base (by
    rintro (_ | q) hr
    · contradiction
    · exact rows q)
  rwa [installStacks_eq hp base (base ∘ ports) (fun _ => rfl)] at h

end TeamPrivateCleanup

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSignedStack
section


/-! # Realizing signed finite-stack validators inside the universal processor

The signed path count of a fixed stack machine is realized by a single literal two-tape
program. A halt in a designated negative state writes the sign symbol. The quadratic physical
overhead is explicit, so the `n^25` private calls and polynomial local work of Lemma 7.1
fit the signed universal clock whenever their elementary stack steps meet its local bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamStack

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

variable {k : ℕ} {Q : Type*}

/-- Signed leaves of a stack program. A control label fixes the sign on an accepting halt. -/
def paths {K : Type*} [DecidableEq K] (code : StackCode K Q) (neg : Q → Bool) : ℕ → Q → Stacks K → ℤ
  | 0, _, _ => 0
  | n + 1, q, s => match code q with
    | .push i b r => paths code neg n r (Function.update s i (b :: s i))
    | .pop i f => paths code neg n (f (s i).head?) (Function.update s i (s i).tail)
    | .goto r => paths code neg n r s
    | .choose low high => paths code neg n low s + paths code neg n high s
    | .halt accept => TeamTape.haltWeight accept (neg q)

/-- Only ready phases of the stack interpreter can reach a halt instruction. -/
def phaseNegative (neg : Q → Bool) : Phase k Q → Bool
  | .ready q => neg q
  | _ => false

variable [Fintype Q]

/-- The actual signed two-tape table for a finite stack machine. -/
noncomputable abbrev machine (code : StackCode (Fin k) Q) (neg : Q → Bool) (start : Q) : Program :=
  TeamTape.table (.ready start) (rows code) (phaseNegative neg)

private noncomputable abbrev physical (code : StackCode (Fin k) Q) (neg : Q → Bool) (start : Q)
    (ticks : ℕ) (q : Q) (s : Stacks (Fin k)) : ℤ :=
  TeamTape.value (.ready start) (rows code) (phaseNegative neg) ticks (.ready q)
    (tapeList (packed s)) (tapeList [])

private theorem physical_step (code : StackCode (Fin k) Q) (neg : Q → Bool) (start : Q)
    {t B ticks : ℕ} {q s r s'} (step : StackStep code q s r s') (size : (packed s).length+t+1 ≤ B)
    (clock : (t+1)*(6*B+4) ≤ ticks)
    (ih : ∀ left, (packed s').length+t ≤ B → t*(6*B+4) ≤ left →
      physical code neg start left r s' = paths code neg t r s') :
    physical code neg start ticks q s = paths code neg t r s' := by
  obtain ⟨d, hd, run⟩ := step_run code step
  have grow := step_size code step
  have bound : d ≤ 6*B+4 := by omega
  rw [Nat.succ_mul] at clock
  have he : ticks - d + d = ticks := by omega
  have hr := TeamTape.runs_value run (.ready start) (phaseNegative neg) (ticks-d)
  rw [he] at hr
  exact hr.trans (ih _ (by omega) (by omega))

/-- Every elementary stack path has its signed weight in the compiled machine, with the
same quadratic tape overhead as the unsigned compiler. -/
theorem physical_eq (code : StackCode (Fin k) Q) (neg : Q → Bool) (start : Q)
    (t : ℕ) (q : Q) (s : Stacks (Fin k)) (B ticks : ℕ)
    (stops : StopsWithin code t q s) (size : (packed s).length+t ≤ B) (clock : t*(6*B+4) ≤ ticks) :
    TeamTape.value (.ready start) (rows code) (phaseNegative neg) ticks (.ready q)
      (tapeList (packed s)) (tapeList []) = paths code neg t q s := by
  induction t generalizing q s ticks with
  | zero => exact stops.elim
  | succ t ih =>
    cases h : code q with
    | push i b r =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code neg start (.push h) (by omega) clock (fun _ => ih _ _ _ stops)
    | pop i f =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code neg start (.pop h) (by omega) clock (fun _ => ih _ _ _ stops)
    | goto r =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code neg start (.goto h) (by omega) clock (fun _ => ih _ _ _ stops)
    | choose low high =>
      simp only [StopsWithin, h] at stops
      rw [Nat.succ_mul] at clock
      obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      rw [TeamTape.value_step]
      simp only [rows, h, TeamTape.after, update_stay, paths]
      exact congrArg₂ Int.add (ih low s ticks stops.1 (by omega) (by omega))
        (ih high s ticks stops.2 (by omega) (by omega))
    | halt b =>
      rw [Nat.succ_mul] at clock
      obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      rw [TeamTape.value_step]
      simp only [rows, h, TeamTape.after, phaseNegative, paths]

/-- On its own prefix and arbitrary payload the signed table contributes exactly its signed
stack path sum to the coefficient in (2.1). -/
theorem prefix_value (code : StackCode (Fin (k+1)) Q) (neg : Q → Bool) (start : Q)
    (payload : Word) (T : ℕ) :
    let P := machine code neg start
    let raw := programPrefix P ++ payload
    StopsWithin code T start (inputStacks raw) →
    T * (6 * (raw.length + (k+1) + T) + 4) ≤ raw.length^100 →
    signedCount raw.get = paths code neg T start (inputStacks raw) := by
  intro P raw stops clock
  simp only [signedCount, List.ofFn_get, raw, decode_programPrefix]
  change signedPaths P (raw.length^100) (initial (program code start) raw) = _
  rw [physical_initial]
  exact physical_eq code neg start T start (inputStacks raw) (raw.length+(k+1)+T) _ stops
    (by simp [packed_input]) clock

/-- The published local bound allows `n` private routines of `O(n^25)` elementary steps
and `O(n²)` record operations of `O(n⁴)` steps. Even after physical compilation, a single
length threshold for the fixed program puts every such path inside `n^100`. -/
theorem eventually_physical_clock (c ports : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, T ≤ c * (n * n^25 + n^2 * n^4) →
      T * (6 * (n + ports + T) + 4) ≤ n^100 := by
  filter_upwards [eventually_ge_atTop (max 28 (max (2*c) ports))] with n hn
  have hn28 := (le_max_left ..).trans hn
  have hco := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have hp := (le_max_right ..).trans ((le_max_right ..).trans hn)
  have hn1 : 1 ≤ n := by omega
  have hn27 : n ≤ n^27 := Nat.le_self_pow (by decide) _
  have six : n^6 ≤ n^26 := Nat.pow_le_pow_right hn1 (by decide)
  intro T hT
  rw [← Nat.pow_succ', ← pow_add] at hT
  have hb : T ≤ n^27 := calc
    _ ≤ c * (n^26 + n^26) := hT.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left six _))
    _ = (2*c)*n^26 := by ring
    _ ≤ n*n^26 := Nat.mul_le_mul_right _ hco
    _ = n^27 := (Nat.pow_succ' ..).symm
  calc
    _ ≤ n^27 * (28*n^27) := Nat.mul_le_mul hb (by omega)
    _ = 28 * n^54 := by ring
    _ ≤ n * n^54 := Nat.mul_le_mul_right _ hn28
    _ = n^55 := (Nat.pow_succ' ..).symm
    _ ≤ n^100 := Nat.pow_le_pow_right hn1 (by decide)

end TeamStack

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamPrivateTape
section


/-!
# Fixed finite-control simulation of a private multitape computation

A bit track has two stacks and a head bit in the control. A transition fetches
all heads simultaneously, then sweeps the fixed set of tracks to update them.
The sweep takes exactly two stack instructions per track and creates no choices.
Only the original binary branch creates two children.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTape

open VPVNP.RAMTape

/-- A binary track of a two-sided tape. The nearest neighbor is first in each list.
Unoccupied cells beyond either end are blank (zero). -/
structure Track where
  /-- Cells to the left in nearest-first order. -/
  left : List Bool
  /-- The scanned bit. -/
  head : Bool
  /-- Cells to the right in nearest-first order. -/
  right : List Bool

/-- Write the scanned cell and either stay, move left (`some false`) or move right
(`some true`). -/
def Track.move (t : Track) (write : Bool) : Option Bool → Track
  | none => { t with head := write }
  | some false => ⟨t.left.tail, t.left.head?.getD false, write :: t.right⟩
  | some true => ⟨write :: t.left, t.right.head?.getD false, t.right.tail⟩

/-- Finite table entry, with the head symbols already decoded by the current control. -/
structure Command (Q : Type*) (d : ℕ) where
  /-- Continuing native control state. -/
  next : Q
  /-- Bit written at each scanned position. -/
  write : Fin d → Bool
  /-- Direction of each track, shared by all tracks of a single tape. -/
  direction : Fin d → Option Bool
  deriving Fintype

/-- Signed accepting/rejecting halts, deterministic transitions and binary choices. -/
inductive Choice (Q : Type*) (d : ℕ)
  | halt (accept negative : Bool)
  | one (cmd : Command Q d)
  | two (low high : Command Q d)

/-- A fixed private machine with `d` binary tracks. -/
abbrev Table (Q : Type*) (d : ℕ) := Q → (Fin d → Bool) → Choice Q d

variable {Q : Type*} {d : ℕ}

/-- The complete simultaneous write and motion of one native transition. -/
def Command.apply (cmd : Command Q d) (t : Fin d → Track) : Fin d → Track :=
  fun j => (t j).move (cmd.write j) (cmd.direction j)

/-- Left and right bit-stack indices. -/
abbrev Port (d : ℕ) := Fin d × Bool

/-- The unbounded private tape memory represented by bit stacks. -/
def bank (t : Fin d → Track) : Stacks (Port d)
  | (i, false) => (t i).left
  | (i, true) => (t i).right

/-- The finitely many scanned bits kept in the simulation's control. -/
def heads (t : Fin d → Track) : Fin d → Bool := fun i => (t i).head

/-- Finite simulation phases. A sweep cursor equal to `d` finishes the transition. -/
inductive State (Q : Type*) (d : ℕ) where
  | ready (q : Q) (bits : Fin d → Bool)
  | sweep (cmd : Command Q d) (cursor : Fin (d + 1)) (bits : Fin d → Bool)
  | popSide (cmd : Command Q d) (cursor : Fin d) (side : Bool) (bits : Fin d → Bool)
  | stay (cmd : Command Q d) (cursor : Fin d) (bits : Fin d → Bool)
  deriving Fintype

/-- Elementary bit-stack instructions for one fixed private routine. The state table
and named stacks depend on the machine and alphabet, independently of the time bound. -/
def code (P : Table Q d) : StackCode (Port d) (State Q d)
  | .ready q bs =>
    match P q bs with
    | .halt accept _ => .halt accept
    | .one cmd => .goto (.sweep cmd 0 bs)
    | .two low high => .choose (.sweep low 0 bs) (.sweep high 0 bs)
  | .sweep cmd i bs =>
    if hi : i.val < d then
      let j : Fin d := ⟨i, hi⟩
      match cmd.direction j with
      | none => .goto (.stay cmd j bs)
      | some side => .push (j, !side) (cmd.write j) (.popSide cmd j side bs)
    else .goto (.ready cmd.next bs)
  | .stay cmd j bs => .goto (.sweep cmd j.succ (Function.update bs j (cmd.write j)))
  | .popSide cmd j side bs => .pop (j, side) fun b =>
    .sweep cmd j.succ (Function.update bs j (b.getD false))

/-- The sign of a compiled terminal state. -/
def negative (P : Table Q d) : State Q d → Bool
  | .ready q bs => match P q bs with | .halt _ sign => sign | _ => false
  | _ => false

private def updateLane (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) : Fin d → Track :=
  Function.update t i ((cmd.apply t) i)

private theorem heads_update (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) :
    heads (updateLane cmd t i) = Function.update (heads t) i ((cmd.apply t i).head) := by
  funext j
  by_cases h : j = i <;> simp [h, updateLane, heads]

private theorem bank_stay (cmd : Command Q d) (t : Fin d → Track) (i : Fin d)
    (h : cmd.direction i = none) : bank (updateLane cmd t i) = bank t := by
  funext j
  obtain ⟨j, side⟩ := j
  by_cases hj : j = i <;> cases side <;> simp [bank, updateLane, hj, Command.apply, h, Track.move]

private theorem bank_move (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) (side : Bool)
    (h : cmd.direction i = some side) :
    Function.update (Function.update (bank t) (i, !side) (cmd.write i :: bank t (i, !side)))
      (i, side) ((bank t (i, side)).tail) = bank (updateLane cmd t i) := by
  funext j
  obtain ⟨j, k⟩ := j
  by_cases hj : j = i <;> cases side <;> cases k <;>
    simp [Function.update, bank, updateLane, hj, Command.apply, h, Track.move]

private theorem sweep_lane (P : Table Q d) (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) :
    StackRuns (code P) 2 (.sweep cmd i.castSucc (heads t)) (bank t)
      (.sweep cmd i.succ (heads (updateLane cmd t i))) (bank (updateLane cmd t i)) := by
  cases h : cmd.direction i with
  | none =>
    have step : code P (.sweep cmd i.castSucc (heads t)) = .goto (.stay cmd i (heads t)) := by
      simp [code, i.isLt, h]
    rw [bank_stay cmd t i h, heads_update]
    simp only [Command.apply, h, Track.move]
    exact .cons (.goto step) (.cons (.goto rfl) (.nil ..))
  | some side =>
    have step : code P (.sweep cmd i.castSucc (heads t)) =
        .push (i, !side) (cmd.write i) (.popSide cmd i side (heads t)) := by simp [code, i.isLt, h]
    have hdiff : (i, side) ≠ (i, !side) := by cases side <;> simp
    rw [heads_update, ← bank_move cmd t i side h]
    have hhead : (cmd.apply t i).head = (bank t (i, side)).head?.getD false := by
      cases side <;> simp [Command.apply, h, Track.move, bank]
    rw [hhead]
    refine .cons (.push step) (.cons (.pop rfl) ?_)
    rw [Function.update_of_ne hdiff]
    exact .nil ..

private def partialTape (cmd : Command Q d) (t : Fin d → Track) (p : ℕ) : Fin d → Track :=
  fun j => if j.val < p then cmd.apply t j else t j

private theorem partial_succ (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) :
    partialTape cmd t (i.val + 1) = updateLane cmd (partialTape cmd t i.val) i := by
  funext j
  by_cases he : j = i
  · subst j
    simp [updateLane, partialTape, Command.apply]
  · have hn : j.val ≠ i.val := fun e => he (Fin.ext e)
    have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [partialTape, updateLane, he, hlt]

private theorem sweep_suffix (P : Table Q d) (cmd : Command Q d) (t : Fin d → Track)
    (remaining : ℕ) (i : Fin (d+1)) (h : i.val + remaining = d) :
    StackRuns (code P) (2 * remaining + 1) (.sweep cmd i (heads (partialTape cmd t i.val)))
      (bank (partialTape cmd t i.val)) (.ready cmd.next (heads (cmd.apply t))) (bank (cmd.apply t)) := by
  induction remaining generalizing i with
  | zero =>
    have hi : i.val = d := by omega
    have he : partialTape cmd t i.val = cmd.apply t := by
      funext j; simp [partialTape, hi, j.isLt]
    rw [he]
    exact .cons (.goto (by simp [code, hi])) (.nil ..)
  | succ n ih =>
    let j : Fin d := ⟨i, by omega⟩
    have he : i = j.castSucc := Fin.ext rfl
    have run := (sweep_lane P cmd (partialTape cmd t i.val) j).trans
      (show StackRuns (code P) (2*n+1)
        (.sweep cmd j.succ (heads (updateLane cmd (partialTape cmd t i.val) j)))
        (bank (updateLane cmd (partialTape cmd t i.val) j))
        (.ready cmd.next (heads (cmd.apply t))) (bank (cmd.apply t)) by
          rw [← partial_succ cmd t j]
          exact ih j.succ (by dsimp [j]; omega))
    rw [show 2 * (n+1) + 1 = 2 + (2*n+1) by omega, he]
    exact run

/-- The entire deterministic sweep between native steps. It includes a final jump to
the ready state and has an exact linear-in-tracks cost. -/
theorem sweep_run (P : Table Q d) (cmd : Command Q d) (t : Fin d → Track) :
    StackRuns (code P) (2 * d + 1) (.sweep cmd 0 (heads t)) (bank t)
      (.ready cmd.next (heads (cmd.apply t))) (bank (cmd.apply t)) := by
  have hz : partialTape cmd t 0 = t := by funext j; simp [partialTape]
  simpa only [Fin.val_zero, hz] using sweep_suffix P cmd t d 0 (by simp)

/-- The signed path sum of the native multitape table at a given transition bound. -/
def paths (P : Table Q d) : ℕ → Q → (Fin d → Track) → ℤ
  | 0, _, _ => 0
  | fuel + 1, q, t => match P q (heads t) with
    | .halt accept sign => TeamTape.haltWeight accept sign
    | .one c => paths P fuel c.next (c.apply t)
    | .two low high => paths P fuel low.next (low.apply t) + paths P fuel high.next (high.apply t)

/-- A deterministic sequence of stack moves preserves all remaining signed paths. -/
theorem signedPaths_runs {K R : Type*} [DecidableEq K] {C : StackCode K R} {neg : R → Bool}
    {n : ℕ} {q s q' s'} (h : StackRuns C n q s q' s') (fuel : ℕ) :
    TeamStack.paths C neg (fuel+n) q s = TeamStack.paths C neg fuel q' s' := by
  induction h with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [TeamStack.paths]

/-- The compiled machine has the same signed multiplicity for every native bound,
even if a binary choice has two equal transition slots. -/
theorem compiled_paths (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track) :
    TeamStack.paths (code P) (negative P) (fuel * (2 * d + 2)) (.ready q (heads t)) (bank t) =
      paths P fuel q t := by
  induction fuel generalizing q t with
  | zero => simp [TeamStack.paths, paths]
  | succ f ih =>
    rw [Nat.succ_mul, show f * (2*d+2) + (2*d+2) = (f * (2*d+2) + (2*d+1)) + 1 by omega]
    cases h : P q (heads t) with
    | halt accept sign => simp [TeamStack.paths, code, h, negative, paths]
    | one c =>
      simp only [TeamStack.paths, code, h, paths]
      exact (signedPaths_runs (sweep_run P c t) _).trans (ih _ _)
    | two low high =>
      simp only [TeamStack.paths, code, h, paths]
      exact congrArg₂ Int.add ((signedPaths_runs (sweep_run P low t) _).trans (ih _ _))
        ((signedPaths_runs (sweep_run P high t) _).trans (ih _ _))

end TeamPrivateTape

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0178x0
section


-- SOURCE OAI.Computability.BorderVNP.TeamGuard
section
/-! # A total signed validator with a unary stack clock

A timeout rejects canonically before the next instruction. One stack holds one bit per
remaining instruction. All other stacks and all genuine nondeterministic choices agree with
the original machine. The stopping bound applies on arbitrary stack contents and controls.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamGuard

open VPVNP.RAMTape TeamStack VPVNP.UniversalMachine StackCompiler

variable {K L Q R : Type*} [DecidableEq K] [DecidableEq L]

/-- Signed counts are preserved by relabeling the registers and finite control. -/
theorem paths_lift {src : StackCode K Q} {target : StackCode L R} {neg : Q → Bool} {neg' : R → Bool}
    (ports : K → L) (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels) (hs : ∀ q, neg' (labels q) = neg q)
    (t : ℕ) (q : Q) (s : Stacks K) :
    TeamStack.paths target neg' t (labels q) (installStacks ports base s) = TeamStack.paths src neg t q s := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih =>
    rw [TeamStack.paths, hc, TeamStack.paths]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih, hs]

/-- Deterministic preparatory steps preserve the entire signed count at the remaining clock. -/
theorem runs_paths {src : StackCode K Q} {t q s q' s'} (run : StackRuns src t q s q' s')
    (neg : Q → Bool) (fuel : ℕ) :
    TeamStack.paths src neg (fuel+t) q s = TeamStack.paths src neg fuel q' s' := by
  induction run with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [TeamStack.paths]

/-- Signed version of the named-port compiler, with the program's literal prefix on input. -/
theorem prefix_named [Fintype K] [Fintype Q] (input : K) (code : StackCode K Q)
    (neg : Q → Bool) (start : Q) (payload : Word) (T : ℕ) :
    let P := machine (labeledCode input code) neg start
    let raw := programPrefix P ++ payload
    StopsWithin code T start (labeledInput input raw) →
    T * (6 * (raw.length + (Fintype.card K+1) + T) + 4) ≤ raw.length^100 →
    signedCount raw.get = TeamStack.paths code neg T start (labeledInput input raw) := by
  intro P raw stops clock
  have h := (stopsWithin_lift (target := labeledCode input code) (labeledPort input)
    (labeledPort_injective input) id (inputStacks raw) (fun _ => rfl) T start _).2 stops
  have hp := paths_lift (target := labeledCode input code) (neg := neg) (neg' := neg) (labeledPort input)
    (labeledPort_injective input) id (inputStacks raw) (fun _ => rfl) (fun _ => rfl) T start (labeledInput input raw)
  rw [installedInput] at h hp
  exact (prefix_value (labeledCode input code) neg start payload T h clock).trans hp

/-- Before each instruction, a fresh state pops a single tick from the budget. -/
inductive Phase (Q : Type*) where
  | check (q : Q)
  | execute (q : Q)
  | timeout
  deriving Fintype

/-- The validator can only access its own ports, independently of the dedicated fuel stack. -/
def code (src : StackCode K Q) : StackCode (K ⊕ Unit) (Phase Q)
  | .check q => .pop (.inr ()) fun b => if b.isSome then .execute q else .timeout
  | .execute q => (src q).rename Sum.inl Phase.check
  | .timeout => .halt false

/-- Timeouts and clock checks have zero sign bit. -/
def negative (neg : Q → Bool) : Phase Q → Bool
  | .execute q => neg q
  | _ => false

/-- The clock stack is disjoint from the original data, including the input. -/
def bank (s : Stacks K) (fuel : ℕ) : Stacks (K ⊕ Unit) :=
  Sum.elim s fun _ => List.replicate fuel true

private theorem consume (s : Stacks K) (t : ℕ) :
    Function.update (bank s (t+1)) (.inr ()) ((bank s (t+1) (.inr ())).tail) = bank s t := by
  funext i
  cases i with
  | inl => simp [bank]
  | inr u => cases u; simp [bank, List.replicate_succ]

omit [DecidableEq K] in
@[simp] private theorem bank_inl (s : Stacks K) (t : ℕ) (k : K) : bank s t (.inl k) = s k := rfl

private theorem modify (s : Stacks K) (t : ℕ) (k : K) (v : List Bool) :
    Function.update (bank s t) (.inl k) v = bank (Function.update s k v) t := by
  funext i
  cases i with
  | inl j => by_cases h : j = k <;> simp [bank, h]
  | inr u => simp [bank]

/-- On every initial bank, malformed or otherwise, the guarded validator stops and returns
precisely the signed path sum of its source at the fuel limit. -/
theorem executes (src : StackCode K Q) (neg : Q → Bool) (q : Q) (s : Stacks K) (fuel : ℕ) :
    StopsWithin (code src) (2*fuel+2) (.check q) (bank s fuel) ∧
    TeamStack.paths (code src) (negative neg) (2*fuel+2) (.check q) (bank s fuel) =
      TeamStack.paths src neg fuel q s := by
  induction fuel generalizing q s with
  | zero => simp [StopsWithin, TeamStack.paths, code, bank, TeamTape.haltWeight]
  | succ t ih =>
    rw [show 2*(t+1)+2 = ((2*t+2)+1)+1 by omega]
    generalize he : 2*t+2 = left at ih ⊢
    have hp : (bank s (t+1) (.inr ())).head?.isSome = true := by simp [bank, List.replicate_succ]
    simp only [StopsWithin, code, hp, ↓reduceIte, consume, TeamStack.paths]
    cases h : src q with
    | push k b r => simpa only [StackOp.rename, bank_inl, modify] using ih r (Function.update s k (b :: s k))
    | pop k f => simpa only [StackOp.rename, Function.comp_apply, bank_inl, modify] using ih (f (s k).head?) (Function.update s k (s k).tail)
    | goto r => exact ih r s
    | choose l r => exact ⟨⟨(ih l s).1, (ih r s).1⟩, congrArg₂ (· + ·) (ih l s).2 (ih r s).2⟩
    | halt b => simp [negative]

end TeamGuard

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamGuessWord
section
/-! # Guessing one previous word on the signed processor

The finite stack program makes exactly one genuine binary choice for each bit of its width
template. It restores the complete template and pushes the guessed bits onto its result stack.
The contextual counting identity holds with any signed continuation after the guess.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamGuessWord

open VPVNP.RAMTape TeamStack

/-- The word-width template, its temporary copy, and the guessed old word. -/
inductive Port | width | saved | out
  deriving DecidableEq

instance : Fintype Port := derive_fintype% Port

/-- States for guessing each bit and restoring the width template. -/
inductive State | scan | save (b : Bool) | choose | write (b : Bool) | restore | put (b : Bool) | done
  deriving DecidableEq, Fintype

/-- The guessed bits are emitted in reverse temporal order. No guess is made for padding. -/
def code : StackCode Port State
  | .scan => .pop .width fun b => b.elim .restore .save
  | .save b => .push .saved b .choose
  | .choose => .choose (.write false) (.write true)
  | .write b => .push .out b .scan
  | .restore => .pop .saved fun b => b.elim .done .put
  | .put b => .push .width b .restore
  | .done => .halt true

/-- Stack contents during a word guess. -/
def bank (width saved out : List Bool) : Stacks Port
  | .width => width
  | .saved => saved
  | .out => out

private theorem update_bank (w s out bits : List Bool) (p : Port) :
    Function.update (bank w s out) p bits = match p with
      | .width => bank bits s out | .saved => bank w bits out | .out => bank w s bits := by
  funext i; cases p <;> cases i <;> rfl

/-- Restore the width template after guessing. -/
theorem restore_run (w saved out : List Bool) :
    StackRuns code (2*saved.length+1) .restore (bank w saved out) .done (bank (saved.reverse++w) [] out) := by
  induction saved generalizing w with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [update_bank, bank, List.head?_nil, List.tail_nil, Option.elim_none, List.reverse_nil, List.nil_append, List.length_nil, Nat.mul_zero]
    exact .nil ..
  | cons b bs ih =>
    rw [List.length_cons, show 2*(bs.length+1)+1 = ((2*bs.length+1)+1)+1 by omega]
    refine .cons (.pop rfl) (.cons (.push rfl) ?_)
    simp only [update_bank, bank, List.tail_cons,
      List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: w)

variable {K Q : Type*} [DecidableEq K]

/-- The entire physical choice tree, embedded into a larger validator. Every width-bit string
contributes the signed value of the caller's continuation exactly once. -/
theorem sum_guesses (target : StackCode K Q) (neg : Q → Bool) (ports : Port → K)
    (hp : Function.Injective ports) (labels : State → Q) (base : Stacks K)
    (rows : ∀ q, q ≠ .done → target (labels q) = (code q).rename ports labels)
    (w saved out : List Bool) (fuel : ℕ) :
    TeamStack.paths target neg (fuel + (4*w.length+1 + (2*(w.length+saved.length)+1)))
      (labels .scan) (installStacks ports base (bank w saved out)) =
    ∑ bits : Fin w.length → Bool, TeamStack.paths target neg fuel (labels .done)
      (installStacks ports base (bank (saved.reverse ++ w) [] ((List.ofFn bits).reverse ++ out))) := by
  induction w generalizing saved out with
  | nil =>
    have hre := (restore_run [] saved out).lift ports hp labels base
      (fun q h => rows q (fun e => by subst q; contradiction))
    have hscan : target (labels .scan) = (code .scan).rename ports labels := rows _ (by decide)
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.reverse_nil, List.append_nil,
      List.ofFn_zero, List.nil_append, Fintype.sum_unique]
    rw [show fuel+(1+(2*saved.length+1)) = (fuel+(2*saved.length+1))+1 by omega,
      TeamStack.paths, hscan]
    simp only [code, StackOp.rename, Function.comp_apply, installStacks_at hp, installStacks_update hp,
      bank, List.head?_nil, Option.elim_none, List.tail_nil, update_bank]
    simpa only [List.append_nil] using TeamGuard.runs_paths hre neg fuel
  | cons a w ih =>
    let t := fuel + (4*w.length+1 + (2*(w.length+(a::saved).length)+1))
    have time : fuel + (4*(a::w).length+1 + (2*((a::w).length+saved.length)+1)) = (((t+1)+1)+1)+1 := by
      dsimp [t]; omega
    rw [time]
    have hscan := rows .scan (by decide)
    have hsave := rows (.save a) (by simp)
    have hchoice := rows .choose (by decide)
    have hwrite (b : Bool) := rows (.write b) (by simp)
    simp only [TeamStack.paths, hscan, code, StackOp.rename, installStacks_at hp, installStacks_update hp,
      bank, update_bank, Function.comp_apply, List.head?_cons, List.tail_cons, Option.elim_some, hsave, hchoice, hwrite]
    change TeamStack.paths target neg t _ (installStacks ports base (bank w (a::saved) (false::out))) +
      TeamStack.paths target neg t _ (installStacks ports base (bank w (a::saved) (true::out))) = _
    rw [ih (a::saved) (false::out), ih (a::saved) (true::out)]
    simp only [List.length_cons]
    rw [← (Fin.consEquiv (fun _ : Fin (w.length+1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp [Fin.consEquiv, List.append_assoc]

end TeamGuessWord

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0178x2
section


-- SOURCE OAI.Computability.BorderVNP.CellBytecode
section
/-! # Elementary private instructions for the cell validator

The instruction stream and all intermediate Boolean values live on stacks. Offsets count
backwards from the most recently produced value. A read scans the stack and restores it.
One guess is one genuine binary branch, even if the bit is never used.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro

open VPVNP.RAMTape

/-- Instructions for Boolean tests and signed weights inside one cell. -/
inductive Op where
  | literal (bit : Bool)
  | guess
  | read (offset : ℕ)
  | nand
  | guard
  | sign
  deriving DecidableEq

/-- Prefix code for a single instruction. A read offset is unary in the private working copy. -/
def Op.bits : Op → List Bool
  | .literal b => [false, b]
  | .guess => [true, false]
  | .read k => [true, true, false] ++ List.replicate k true ++ [false]
  | .nand => [true, true, true, false]
  | .guard => [true, true, true, true, false]
  | .sign => [true, true, true, true, true]

/-- Three independent bit stacks used by the finite instruction interpreter. -/
inductive Port where
  | stream | values | scratch
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Accumulated guard and sign, retained across all instructions. -/
structure Flags where
  /-- All checks up to this point passed. -/
  ok : Bool
  /-- Parity of the selected negative factors. -/
  minus : Bool
  deriving DecidableEq, Fintype

/-- Finite control for prefix decoding, a temporary Boolean, and the two sweeps of a read. -/
inductive Phase where
  | fetch | literal | second | third | fourth | fifth
  | choose | emit (b : Bool) | seek | advance | save (b : Bool)
  | restore (b : Bool) | putBack (value bit : Bool) | pick | replace (b : Bool)
  | nandFirst | nandSecond (b : Bool) | guard | sign | stop | bad
  deriving DecidableEq, Fintype

/-- A complete instruction-boundary control label. -/
abbrev State := Flags × Phase

def decode (f : Flags) (lo hi : Phase) : Option Bool → State
  | none => (f, .bad)
  | some false => (f, lo)
  | some true => (f, hi)

/-- Fixed signed stack machine. Unused suffixes of a truncated instruction reject. -/
def code : StackCode Port State
  | (f, .fetch) => .pop .stream fun v => v.elim (f,.stop) (fun b => (f, if b then .second else .literal))
  | (f, .literal) => .pop .stream fun v => v.elim (f,.bad) (fun b => (f,.emit b))
  | (f, .second) => .pop .stream (decode f .choose .third)
  | (f, .third) => .pop .stream (decode f .seek .fourth)
  | (f, .fourth) => .pop .stream (decode f .nandFirst .fifth)
  | (f, .fifth) => .pop .stream (decode f .guard .sign)
  | (f, .choose) => .choose (f,.emit false) (f,.emit true)
  | (f, .emit b) => .push .values b (f,.fetch)
  | (f, .seek) => .pop .stream (decode f .pick .advance)
  | (f, .advance) => .pop .values fun v => v.elim (f,.seek) (fun b => (f,.save b))
  | (f, .save b) => .push .scratch b (f,.seek)
  | (f, .pick) => .pop .values fun v => v.elim (f,.restore false) (fun b => (f,.replace b))
  | (f, .replace b) => .push .values b (f,.restore b)
  | (f, .restore b) => .pop .scratch fun v => v.elim (f,.emit b) (fun x => (f,.putBack b x))
  | (f, .putBack b x) => .push .values x (f,.restore b)
  | (f, .nandFirst) => .pop .values fun v => (f, .nandSecond (v.getD false))
  | (f, .nandSecond b) => .pop .values fun v => (f, .emit (!(b && v.getD false)))
  | (f, .guard) => .pop .values fun v => (⟨f.ok && v.getD false, f.minus⟩,.fetch)
  | (f, .sign) => .pop .values fun v => (⟨f.ok, f.minus ^^ v.getD false⟩,.fetch)
  | (f, .stop) => .halt f.ok
  | (_, .bad) => .halt false

/-- Only a successful terminal contributes its accumulated sign. -/
def negative : State → Bool := fun q => q.1.minus

/-- Input stream, persistent Boolean values and scan scratch. -/
def bank (stream values scratch : List Bool) : Stacks Port
  | .stream => stream
  | .values => values
  | .scratch => scratch

@[simp] private theorem setStream (s v a s' : List Bool) :
    Function.update (bank s v a) .stream s' = bank s' v a := by funext i; cases i <;> simp [bank]

@[simp] theorem setValues (s v a v' : List Bool) :
    Function.update (bank s v a) .values v' = bank s v' a := by funext i; cases i <;> simp [bank]

@[simp] private theorem setScratch (s v a a' : List Bool) :
    Function.update (bank s v a) .scratch a' = bank s v a' := by funext i; cases i <;> simp [bank]

local macro "machine_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
    Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode,
    Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])

private theorem seek_run (f : Flags) (s a : List Bool) (k : ℕ) (v : List Bool) :
    ∃ t ≤ 3*k+1, StackRuns code t (f,.seek) (bank (List.replicate k true ++ false :: s) v a)
      (f,.pick) (bank s (v.drop k) ((v.take k).reverse ++ a)) := by
  induction k generalizing v a with
  | zero =>
    refine ⟨1, by omega, ?_⟩
    simp only [List.replicate_zero, List.nil_append, List.drop_zero, List.take_zero, List.reverse_nil]
    machine_step
    exact .nil ..
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    cases v with
    | nil =>
      obtain ⟨t, ht, h⟩ := ih a []
      refine ⟨t+1+1, by omega, ?_⟩
      machine_step
      machine_step
      simpa using h
    | cons x v =>
      obtain ⟨t, ht, h⟩ := ih (x::a) v
      refine ⟨t+1+1+1, by omega, ?_⟩
      machine_step
      machine_step
      machine_step
      simpa using h

private theorem restore_run (f : Flags) (s : List Bool) (b : Bool) (a v : List Bool) :
    StackRuns code (2*a.length+1) (f,.restore b) (bank s v a)
      (f,.emit b) (bank s (a.reverse ++ v) []) := by
  induction a generalizing v with
  | nil =>
    simp only [List.length_nil, mul_zero, zero_add, List.reverse_nil, List.nil_append]
    machine_step
    exact .nil ..
  | cons x a ih =>
    rw [List.length_cons, Nat.mul_succ, show 2*a.length+2+1=(2*a.length+1)+1+1 by omega]
    machine_step
    machine_step
    simpa using ih (x::v)

private theorem pick_run (f : Flags) (s a v : List Bool) :
    ∃ t ≤ 2, StackRuns code t (f,.pick) (bank s v a) (f,.restore (v.head?.getD false)) (bank s v a) := by
  cases v with
  | nil => refine ⟨1, by decide, ?_⟩; machine_step; exact .nil ..
  | cons b v => refine ⟨2, by decide, ?_⟩; machine_step; machine_step; exact .nil ..

/-- A read copies the selected bit and leaves all earlier bits at their original addresses
under the new top. Out-of-range reads copy a zero. -/
theorem read_run (f : Flags) (s v : List Bool) (k : ℕ) :
    ∃ t ≤ 5*k+8, StackRuns code t (f,.fetch) (bank ((Op.read k).bits ++ s) v [])
      (f,.fetch) (bank s (((v.drop k).head?.getD false) :: v) []) := by
  obtain ⟨t, ht, h⟩ := seek_run f s [] k v
  rw [List.append_nil] at h
  obtain ⟨u, hu, hp⟩ := pick_run f s (v.take k).reverse (v.drop k)
  have r := restore_run f s ((v.drop k).head?.getD false) (v.take k).reverse (v.drop k)
  rw [List.length_reverse, List.reverse_reverse, List.take_append_drop] at r
  have emit : StackRuns code 1 (f,.emit ((v.drop k).head?.getD false)) (bank s v [])
      (f,.fetch) (bank s (((v.drop k).head?.getD false) :: v) []) := by machine_step; exact .nil ..
  have all := (((h.trans hp).trans r).trans emit)
  have hk : (v.take k).length ≤ k := by simp
  refine ⟨t+u+(2*(v.take k).length+1)+1+1+1+1, ?_, ?_⟩
  · exact show t+u+(2*(v.take k).length+1)+1+1+1+1 ≤ 5*k+8 by omega
  simp [Op.bits]
  machine_step
  machine_step
  machine_step
  simpa using all


/-- Stack and flag effect of one private instruction with its choice bit supplied. -/
def Op.effect (f : Flags) (v : List Bool) (choice : Bool) : Op → Flags × List Bool
  | .literal b => (f, b :: v)
  | .guess => (f, choice :: v)
  | .read k => (f, (v.drop k).head?.getD false :: v)
  | .nand => (f, (!(v.head?.getD false && v.tail.head?.getD false)) :: v.tail.tail)
  | .guard => (⟨f.ok && v.head?.getD false, f.minus⟩, v.tail)
  | .sign => (⟨f.ok, f.minus ^^ v.head?.getD false⟩, v.tail)

/-- A uniform branch clock for one instruction at any initial stack contents. -/
def Op.ticks : Op → ℕ
  | .literal _ => 3
  | .guess => 4
  | .read k => 5*k+8
  | .nand => 7
  | .guard | .sign => 6

theorem deterministic_run (o : Op) (ho : o ≠ .guess) (f : Flags) (s v : List Bool) :
    ∃ t ≤ o.ticks, StackRuns code t (f,.fetch) (bank (o.bits ++ s) v [])
      ((o.effect f v false).1,.fetch) (bank s (o.effect f v false).2 []) := by
  cases o with
  | guess => exact (ho rfl).elim
  | read k => exact read_run f s v k
  | literal b =>
    refine ⟨3, le_rfl, ?_⟩
    simp only [Op.bits, List.cons_append, List.nil_append, Op.effect]
    iterate 3 machine_step
    exact .nil ..
  | nand =>
    refine ⟨7, le_rfl, ?_⟩
    simp only [Op.bits, List.cons_append, List.nil_append, Op.effect]
    iterate 7 machine_step
    exact .nil ..
  | guard | sign =>
    refine ⟨6, le_rfl, ?_⟩
    simp only [Op.bits, List.cons_append, List.nil_append, Op.effect]
    iterate 6 machine_step
    exact .nil ..

theorem guess_decode (f : Flags) (s v : List Bool) :
    StackRuns code 2 (f,.fetch) (bank (Op.guess.bits ++ s) v []) (f,.choose) (bank s v []) := by
  simp only [Op.bits, List.cons_append, List.nil_append]
  iterate 2 machine_step
  exact .nil ..

/-- Contiguous binary encoding of the whole working instruction stream. -/
def stream (program : List Op) : List Bool := program.flatMap Op.bits

/-- Worst-case branch clock, including the end-of-stream test and terminal instruction. -/
def budget (program : List Op) : ℕ := (program.map Op.ticks).sum + 2

/-- Signed private multiplicity, summing both children only at genuine fresh guesses. -/
def value : List Op → Flags → List Bool → ℤ
  | [], f, _ => TeamTape.haltWeight f.ok f.minus
  | .guess :: ops, f, v => value ops f (false :: v) + value ops f (true :: v)
  | o :: ops, f, v => let (f', v') := o.effect f v false; value ops f' v'

private theorem value_deterministic {o : Op} (h : o ≠ .guess) (ops : List Op)
    (f : Flags) (v : List Bool) :
    value (o :: ops) f v = value ops (o.effect f v false).1 (o.effect f v false).2 := by
  cases o <;> first | rfl | exact (h rfl).elim

/-- On every initial value stack every branch of the actual finite machine stops at this
clock and its signed sum is exactly the instruction-stream semantics. -/
theorem execute (ops : List Op) (f : Flags) (v : List Bool) (t : ℕ) (ht : budget ops ≤ t) :
    StopsWithin code t (f,.fetch) (bank (stream ops) v []) ∧
      TeamStack.paths code negative t (f,.fetch) (bank (stream ops) v []) = value ops f v := by
  induction ops generalizing f v t with
  | nil =>
    have h : 2 ≤ t := ht
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm 2 l]
    simp only [stream, List.flatMap_nil, StopsWithin, code, bank, TeamStack.paths,
      List.head?_nil, Option.elim_none, negative, value, true_and]
  | cons o ops ih =>
    have h : o.ticks + budget ops ≤ t := by simpa [budget, Nat.add_assoc] using ht
    change StopsWithin code t (f,.fetch) (bank (o.bits ++ stream ops) v []) ∧
      TeamStack.paths code negative t (f,.fetch) (bank (o.bits ++ stream ops) v []) = _
    by_cases hg : o = .guess
    · subst o
      change 4 + budget ops ≤ t at h
      obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ t by omega)
      have hb : budget ops ≤ l := by omega
      have hlo := ih f (false::v) l hb
      have hhi := ih f (true::v) l hb
      have hd := guess_decode f (stream ops) v
      rw [show t = (l+1+1)+2 by omega, hd.stopsWithin_iff, TeamGuard.runs_paths hd negative]
      simp only [StopsWithin, code, TeamStack.paths, setValues, bank, value]
      exact ⟨⟨hlo.1, hhi.1⟩, congrArg₂ (·+·) hlo.2 hhi.2⟩
    · obtain ⟨d, hd, run⟩ := deterministic_run o hg f (stream ops) v
      have he : t = t-d+d := by omega
      rw [he, run.stopsWithin_iff, TeamGuard.runs_paths run negative, value_deterministic hg]
      exact ih _ _ _ (by omega)

/-- The physical cost of decoding the bytecode is linear in the length of its private
working stream. The read offset is paid for on each use. -/
theorem budget_le (ops : List Op) : budget ops ≤ 5*(stream ops).length+2 := by
  induction ops with
  | nil => simp [budget, stream]
  | cons o ops ih =>
    have h : o.ticks ≤ 5*o.bits.length := by
      cases o <;> simp [Op.ticks, Op.bits]
      omega
    change (o.ticks + (ops.map Op.ticks).sum) + 2 ≤ 5*(o.bits ++ stream ops).length+2
    rw [List.length_append, Nat.mul_add]
    unfold budget at ih
    omega

end CellMacro

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseGenerator
section
/-! # Private bounded-loop generators for sparse cell records

Loop variables are lexical indices, with index zero for the innermost copy or lane.
The generator describes private instructions before their reads are expanded into unary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro (Op)

/-- An integer expression over constants and enclosing loop counters. -/
inductive NatExpr where
  | lit (n : ℕ)
  | index (depth : ℕ)
  | add (a b : NatExpr)
  | mul (a b : NatExpr)
  | sub (a b : NatExpr)
  deriving DecidableEq

/-- Evaluate a generator address without reading any nondeterministic wire bits. -/
def NatExpr.eval (env : List ℕ) : NatExpr → ℕ
  | .lit n => n
  | .index i => env.getD i 0
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env
  | .sub a b => a.eval env - b.eval env

/-- Instructions in the private generator, with lexical bounds and addresses.
`bit` extracts a bit of an index or a parameter at expansion time. `fixed` emits
one instruction without inspecting the value bank. -/
inductive Stmt where
  | nil
  | fixed (op : Op)
  | read (address : NatExpr)
  | bit (value index : NatExpr)
  | seq (left right : Stmt)
  | loop (bound : NatExpr) (body : Stmt)
  | ifEq (a b : NatExpr) (yes no : Stmt)
  deriving DecidableEq

/-- Privately unfold the loops, emitting the elementary stack instructions in order. -/
def Stmt.expand (s : Stmt) (env : List ℕ) : List Op :=
  match s with
  | .nil => []
  | .fixed op => [op]
  | .read a => [.read (a.eval env)]
  | .bit v i => [.literal ((v.eval env).testBit (i.eval env))]
  | .seq a b => a.expand env ++ b.expand env
  | .loop bound body => (List.range (bound.eval env)).flatMap fun i => body.expand (i :: env)
  | .ifEq a b yes no => if a.eval env = b.eval env then yes.expand env else no.expand env

/-- Concatenate generator fragments without duplicating either branch of an iteration. -/
def sequence (fs : List Stmt) : Stmt := fs.foldr Stmt.seq .nil

/-- Concatenation emits each component's working bytecode consecutively. -/
theorem expand_sequence (fs : List Stmt) (env : List ℕ) :
    (sequence fs).expand env = fs.flatMap (fun s => s.expand env) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [sequence, Stmt.expand] at ih ⊢; exact ih

/-- Prefix framing used for natural-number fields in private generator literals. -/
def encodeNat (n : ℕ) : List Bool := n.bits.flatMap (fun b => [true, b]) ++ [false]

/-- Binary-tagged prefix representation of an address expression. -/
def NatExpr.code : NatExpr → List Bool
  | .lit n => [false, false, false] ++ encodeNat n
  | .index d => [false, false, true] ++ encodeNat d
  | .add a b => [false, true, false] ++ a.code ++ b.code
  | .mul a b => [false, true, true] ++ a.code ++ b.code
  | .sub a b => [true, false, false] ++ a.code ++ b.code

/-- Compact command encoding. A loop stores its body only once and uses binary
integer fields in read offsets, including offsets of fixed read instructions. -/
def Stmt.code : Stmt → List Bool
  | .nil => [false, false, false]
  | .fixed (.read k) => [false, true, false] ++ (NatExpr.lit k).code
  | .fixed op => [false, false, true] ++ op.bits
  | .read a => [false, true, false] ++ a.code
  | .bit a b => [false, true, true] ++ a.code ++ b.code
  | .seq a b => [true, false, false] ++ a.code ++ b.code
  | .loop n body => [true, false, true] ++ n.code ++ body.code
  | .ifEq a b yes no => [true, true, false] ++ a.code ++ b.code ++ yes.code ++ no.code

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellBooleanBytecode
section
/-! # Boolean constraints in the bounded-loop cell compiler

A formula leaves one result above the original bank. Every argument is evaluated once.
Negation duplicates the result by a read of stack offset zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Boolean expressions used in a sparse guard, with parameter-dependent static addresses. -/
inductive Term where
  | lit (b : Bool)
  | wire (a : NatExpr)
  | paramBit (a i : NatExpr)
  | not (a : Term)
  | and (a b : Term)
  | or (a b : Term)
  deriving DecidableEq

/-- Value of a guard at its lexical counters and immutable wire bank. -/
def Term.eval (env : List ℕ) (bank : ℕ → Bool) : Term → Bool
  | .lit b => b
  | .wire a => bank (a.eval env)
  | .paramBit a i => (a.eval env).testBit (i.eval env)
  | .not a => !(a.eval env bank)
  | .and a b => a.eval env bank && b.eval env bank
  | .or a b => a.eval env bank || b.eval env bank

/-- Value of the named wire, with the zero extension used by the private machine. -/
def lookup (v : List Bool) (i : ℕ) : Bool := (v.drop i).head?.getD false

/-- Negate the top of the value stack. -/
def flip : Stmt := .seq (.fixed (.read 0)) (.fixed .nand)

/-- Emit an arithmetic-indexed Boolean expression above `d` scratch values. -/
def Term.emit : Term → ℕ → Stmt
  | .lit b, _ => .fixed (.literal b)
  | .wire a, d => .read (.add (.lit d) a)
  | .paramBit a i, _ => .bit a i
  | .not a, d => .seq (a.emit d) flip
  | .and a b, d => sequence [a.emit d, b.emit (d + 1), .fixed .nand, flip]
  | .or a b, d => sequence [a.emit d, flip, b.emit (d + 1), flip, .fixed .nand]

private theorem value_flip (ops : List Op) (f : Flags) (b : Bool) (v : List Bool) :
    value (.read 0 :: .nand :: ops) f (b :: v) = value ops f ((!b) :: v) := by
  cases b <;> rfl

private theorem drop_prefix (tmp v : List Bool) (i : ℕ) :
    (tmp ++ v).drop (tmp.length + i) = v.drop i := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega)]
  simp

/-- The emitted instructions produce exactly one result and restore every earlier
stack bit. The continuation can be arbitrary, including further private choices. -/
theorem Term.value_emit (a : Term) (env : List ℕ) (ops : List Op)
    (f : Flags) (tmp bank : List Bool) :
    value (((a.emit tmp.length).expand env) ++ ops) f (tmp ++ bank) =
      value ops f (a.eval env (lookup bank) :: (tmp ++ bank)) := by
  induction a generalizing tmp ops with
  | lit b => rfl
  | paramBit a i => rfl
  | wire a =>
    change value ops f (((tmp ++ bank).drop (tmp.length + a.eval env)).head?.getD false :: _) = _
    rw [drop_prefix]
    rfl
  | not a ih =>
    simp only [emit, Stmt.expand, List.append_assoc, flip, List.singleton_append, eval]
    rw [ih]
    apply value_flip
  | and a b ha hb =>
    simp only [emit, expand_sequence, List.flatMap_cons, List.flatMap_nil, Stmt.expand,
      flip, List.append_nil, List.append_assoc, List.cons_append, List.nil_append, eval]
    rw [ha]
    have h := hb (.nand :: .read 0 :: .nand :: ops) (a.eval env (lookup bank) :: tmp)
    simp only [List.length_cons, List.cons_append] at h
    rw [h]
    cases a.eval env (lookup bank) <;> cases b.eval env (lookup bank) <;> rfl
  | or a b ha hb =>
    simp only [emit, expand_sequence, List.flatMap_cons, List.flatMap_nil, Stmt.expand,
      flip, List.append_nil, List.append_assoc, List.cons_append, List.nil_append, eval]
    rw [ha, value_flip]
    have h := hb (.read 0 :: .nand :: .nand :: ops) ((!(a.eval env (lookup bank))) :: tmp)
    simp only [List.length_cons, List.cons_append] at h
    rw [h, value_flip]
    cases a.eval env (lookup bank) <;> cases b.eval env (lookup bank) <;> rfl

/-- Boolean equality, used for cable and transcript checks. -/
def Term.equal (a b : Term) : Term := .or (.and a b) (.and (.not a) (.not b))

/-- Boolean implication, used to guard a routing equality by a selector code. -/
def Term.implies (a b : Term) : Term := .or (.not a) b

/-- Conjunction of a list of local tests. -/
def Term.all (xs : List Term) : Term := xs.foldr Term.and (.lit true)

/-- Disjunction of a list of local tests. -/
def Term.any (xs : List Term) : Term := xs.foldr Term.or (.lit false)

@[simp] theorem Term.eval_equal (a b : Term) (env : List ℕ) (bank : ℕ → Bool) :
    (a.equal b).eval env bank = decide (a.eval env bank = b.eval env bank) := by
  simp only [equal, eval]
  cases a.eval env bank <;> cases b.eval env bank <;> rfl

@[simp] theorem Term.eval_all (xs : List Term) (env : List ℕ) (bank : ℕ → Bool) :
    (Term.all xs).eval env bank = xs.all (Term.eval env bank) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [Term.all, eval] at ih ⊢; rw [ih]

@[simp] theorem Term.eval_any (xs : List Term) (env : List ℕ) (bank : ℕ → Bool) :
    (Term.any xs).eval env bank = xs.any (Term.eval env bank) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [Term.any, eval] at ih ⊢; rw [ih]

/-- Compile a guard while preserving the immutable bank. -/
def Term.guard (a : Term) : Stmt := .seq (a.emit 0) (.fixed .guard)

/-- Multiply the private sign by minus one exactly when the expression holds. -/
def Term.sign (a : Term) : Stmt := .seq (a.emit 0) (.fixed .sign)

/-- Failed guards propagate to the signed halt, with all input bits restored. -/
theorem Term.value_guard (a : Term) (env : List ℕ) (ops : List Op) (f : Flags) (v : List Bool) :
    value ((a.guard.expand env) ++ ops) f v =
      value ops ⟨f.ok && a.eval env (lookup v), f.minus⟩ v := by
  simpa [guard, Stmt.expand, List.append_assoc, value, Op.effect] using
    a.value_emit env (.guard :: ops) f [] v

/-- A sign instruction toggles parity without consuming a wire assignment. -/
theorem Term.value_sign (a : Term) (env : List ℕ) (ops : List Op) (f : Flags) (v : List Bool) :
    value ((a.sign.expand env) ++ ops) f v =
      value ops ⟨f.ok, f.minus ^^ a.eval env (lookup v)⟩ v := by
  simpa [sign, Stmt.expand, List.append_assoc, value, Op.effect] using
    a.value_emit env (.sign :: ops) f [] v

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseChecks
section
/-! # Compiling sparse equality ranges and zero pins into private instructions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Symbolic bit address of a copy and lane inside a bounded generator loop. -/
def Port.expr (p : Port) (i k : NatExpr) : NatExpr :=
  .add (.add (.lit p.base) (.mul i (.lit p.copyStride))) (.mul k (.lit p.laneStride))

@[simp] theorem Port.eval_expr (p : Port) (i k : NatExpr) (e : List ℕ) :
    (p.expr i k).eval e = p.atBit (i.eval e) (k.eval e) := rfl

/-- A deterministic compiler fragment checks a Boolean property and preserves the
value bank and accumulated sign for every following instruction stream. -/
def Checks (s : Stmt) (e : List ℕ) (test : (ℕ → Bool) → Bool) : Prop :=
  ∀ (ops : List Op) (f : Flags) (v : List Bool),
    value (s.expand e ++ ops) f v = value ops ⟨f.ok && test (lookup v), f.minus⟩ v

/-- A single expression guard checks precisely its truth value. -/
theorem term_checks (a : Term) (e : List ℕ) : Checks a.guard e (fun bank => a.eval e bank) :=
  a.value_guard e

private theorem flat_checks {α : Type*} (rows : List α) (emit : α → List Op)
    (test : α → (ℕ → Bool) → Bool)
    (h : ∀ i ∈ rows, ∀ ops (f : Flags) v, value (emit i ++ ops) f v =
      value ops ⟨f.ok && test i (lookup v), f.minus⟩ v) (ops : List Op) (f : Flags) (v : List Bool) :
    value (rows.flatMap emit ++ ops) f v =
      value ops ⟨f.ok && rows.all (fun i => test i (lookup v)), f.minus⟩ v := by
  induction rows generalizing f with
  | nil => simp
  | cons i is ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.all_cons]
    rw [h i (by simp)]
    rw [ih (fun x hx => h x (by simp [hx]))]
    simp [Bool.and_assoc]

/-- Repeating a guard over an interval checks all copies in their original order. -/
theorem loop_checks (b : NatExpr) (s : Stmt) (e : List ℕ) (test : ℕ → (ℕ → Bool) → Bool)
    (h : ∀ i < b.eval e, Checks s (i :: e) (test i)) :
    Checks (.loop b s) e (fun bank => (List.range (b.eval e)).all fun i => test i bank) :=
  fun ops f v => flat_checks (List.range (b.eval e)) (fun i => s.expand (i :: e)) test
    (fun i hi => h i (List.mem_range.mp hi)) ops f v

/-- Concatenating a list of guard fragments conjoins their checks. -/
theorem sequence_checks {α : Type*} (xs : List α) (s : α → Stmt) (e : List ℕ)
    (test : α → (ℕ → Bool) → Bool) (h : ∀ x ∈ xs, Checks (s x) e (test x)) :
    Checks (sequence (xs.map s)) e (fun bank => xs.all fun x => test x bank) := by
  intro ops f v
  rw [expand_sequence, List.flatMap_map]
  exact flat_checks xs _ test h ops f v

/-- One generator row handles every copy and lane of a zero-pinned range. -/
def zeroRow (copies lanes : ℕ) (p : Port) : Stmt :=
  .loop (.lit copies) (.loop (.lit lanes) ((Term.wire (p.expr (.index 1) (.index 0))).not.guard))

/-- One generator row joins two repeated ranges lane for lane. -/
def equalRow (copies lanes : ℕ) (p q : Port) : Stmt :=
  .loop (.lit copies) (.loop (.lit lanes)
    ((Term.wire (p.expr (.index 1) (.index 0))).equal (.wire (q.expr (.index 1) (.index 0)))).guard)

/-- Acceptance of the emitted zero-pinning instructions is equivalent to the
pointwise condition on all designated addresses. -/
theorem zeroRow_correct (copies lanes : ℕ) (p : Port) (e : List ℕ) :
    Checks (zeroRow copies lanes p) e
      (fun bank => (List.range copies).all fun i => (List.range lanes).all fun k => !(bank (p.atBit i k))) := by
  apply loop_checks
  intro i _
  apply loop_checks
  intro k _
  apply term_checks

/-- Compiled equality rows test all designated bit equalities and leave every wire intact. -/
theorem equalRow_correct (copies lanes : ℕ) (p q : Port) (e : List ℕ) :
    Checks (equalRow copies lanes p q) e
      (fun bank => (List.range copies).all fun i => (List.range lanes).all fun k =>
        decide (bank (p.atBit i k) = bank (q.atBit i k))) := by
  apply loop_checks
  intro i _
  apply loop_checks
  intro k _
  simpa only [Term.eval_equal, Term.eval, Port.eval_expr, NatExpr.eval, List.getD_cons_zero,
    List.getD_cons_succ] using term_checks
    ((Term.wire (p.expr (.index 1) (.index 0))).equal (.wire (q.expr (.index 1) (.index 0)))) (k :: i :: e)

/-- The Boolean zero test is the semantic zero-pin record. -/
theorem zero_checks_iff (copies lanes : ℕ) (p : Port) (bank : ℕ → Bool) :
    ((List.range copies).all fun i => (List.range lanes).all fun k => !(bank (p.atBit i k))) =
      true ↔ zeroValid bank copies lanes p := by simp [zeroValid]

/-- The Boolean wire-pairing test is the semantic interval equality. -/
theorem equal_checks_iff (copies lanes : ℕ) (p q : Port) (bank : ℕ → Bool) :
    ((List.range copies).all fun i => (List.range lanes).all fun k =>
      decide (bank (p.atBit i k) = bank (q.atBit i k))) = true ↔ equalValid bank copies lanes p q := by
  simp [equalValid]

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellTermCost
section
/-! # Costs of Boolean tests in a private cell program

The private interpreter pays for the unary representation of every read offset.
Temporary stack positions are included in the read bound. Boolean syntax is
compiled linearly without expanding an already-emitted subterm twice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Number of nodes in a local Boolean expression. -/
def Term.nodes : Term → ℕ
  | .lit _ | .wire _ | .paramBit .. => 1
  | .not a => a.nodes+1
  | .and a b | .or a b => a.nodes+b.nodes+1

/-- Every named wire read by the expression lies at most at address `A`. -/
def Term.Bounded (e : List ℕ) (A : ℕ) : Term → Prop
  | .lit _ | .paramBit .. => True
  | .wire x => x.eval e ≤ A
  | .not a => a.Bounded e A
  | .and a b | .or a b => a.Bounded e A ∧ b.Bounded e A

/-- Length of the fully expanded private instruction stream in binary symbols. -/
def work (s : Stmt) (e : List ℕ) := (stream (s.expand e)).length

@[simp] theorem work_seq (a b : Stmt) (e : List ℕ) : work (.seq a b) e = work a e + work b e := by
  simp [work,Stmt.expand,stream]

@[simp] theorem work_fixed (o : Op) (e : List ℕ) : work (.fixed o) e = o.bits.length := by
  simp [work,Stmt.expand,stream]

@[simp] theorem work_flip (e : List ℕ) : work flip e = 8 := rfl

private theorem stream_flatMap {α : Type*} (l : List α) (f : α → List Op) :
    (stream (l.flatMap f)).length = (l.map fun i => (stream (f i)).length).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [stream] at ih ⊢; omega

/-- Public sequence concatenation adds the lengths of the emitted binary programs. -/
theorem work_sequence (l : List Stmt) (e : List ℕ) :
    work (sequence l) e = (l.map fun s => work s e).sum := by
  simp [work,expand_sequence,stream_flatMap]

/-- The cost of a private lexical loop is the sum over its concrete iterations. -/
theorem work_loop (bound : NatExpr) (s : Stmt) (e : List ℕ) :
    work (.loop bound s) e = ((List.range (bound.eval e)).map (fun i => work s (i::e))).sum := by
  simp [work,Stmt.expand,stream_flatMap]

/-- Uniform per-element cost implies a linear bound on the summed loop work. -/
theorem sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ) (h : ∀ i ∈ l, f i ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h₁ := h x List.mem_cons_self
    have h₂ := ih (fun a ha => h _ (.tail _ ha))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega

/-- Bound a compiled loop by its number of iterations times a uniform body bound. -/
theorem work_loop_le (bound : NatExpr) (s : Stmt) (e : List ℕ) (B : ℕ)
    (h : ∀ i < bound.eval e, work s (i::e) ≤ B) : work (.loop bound s) e ≤ bound.eval e * B := by
  rw [work_loop]
  simpa using sum_map_le (List.range (bound.eval e)) _ B (fun i hi => h _ (List.mem_range.mp hi))

/-- Every emitted wire read is at the true offset including all pushed scratch
values. The private binary program has the following uniform length bound. -/
theorem Term.work_emit_le (t : Term) (e : List ℕ) (A d : ℕ) (h : t.Bounded e A) :
    work (t.emit d) e ≤ t.nodes * (A+d+t.nodes+20) := by
  induction t generalizing d with
  | lit b => simp [emit,work,Stmt.expand,stream,Op.bits,nodes]
  | paramBit a i => simp [emit,work,Stmt.expand,stream,Op.bits,nodes]
  | wire a =>
    change a.eval e ≤ A at h
    simp [emit,work,Stmt.expand,stream,Op.bits,NatExpr.eval,nodes]; omega
  | not a ih =>
    rw [emit,work_seq,work_flip]
    have ha := ih d h
    simp only [nodes]; nlinarith
  | and a b ha hb | or a b ha hb =>
    have h₁ := ha d h.1
    have h₂ := hb (d+1) h.2
    simp only [emit,work_sequence,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      work_fixed,work_flip,nodes]
    change _ ≤ (a.nodes+b.nodes+1)*(A+d+(a.nodes+b.nodes+1)+20)
    simp [Op.bits]
    nlinarith

/-- In a guard, all expression operands are private instructions; the final test adds
five binary symbols and does not move an external cable. -/
theorem Term.work_guard_le (t : Term) (e : List ℕ) {A N : ℕ} (hA : t.Bounded e A) (hN : t.nodes ≤ N) :
    work t.guard e ≤ N*(A+N+20)+5 := by
  rw [guard,work_seq,work_fixed]
  have h := t.work_emit_le e A 0 hA
  have hh := Nat.mul_le_mul hN (show A+0+t.nodes+20 ≤ A+N+20 by omega)
  change _ + 5 ≤ _
  omega

/-- A conjunction or disjunction of independently bounded tests has the same
address bound as its constituent tests. -/
theorem Term.bounded_any (ts : List Term) (e : List ℕ) (A : ℕ)
    (h : ∀ t ∈ ts, t.Bounded e A) : (Term.any ts).Bounded e A := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨h _ List.mem_cons_self, ih (fun j hj => h _ (.tail _ hj))⟩

/-- Node count for a disjunction with its terminal false leaf. -/
theorem Term.nodes_any (ts : List Term) : (Term.any ts).nodes = (ts.map Term.nodes).sum + ts.length + 1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.any,Term.nodes] at ih ⊢; omega

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellGuessBlock
section
/-! # Guessing and discharging finite private flag blocks

Guesses push bits in temporal order. Enumerating the resulting stacks instead
of the temporal words is a bijection. After checking a block the deterministic
discard code removes its slots without changing the sign or guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro

/-- A block of actual binary guess instructions sums once over every physical
top-of-stack vector, in the order in which offsets subsequently address it. -/
theorem value_guessBlock (n : ℕ) (ops : List Op) (f : Flags) (bank : List Bool) :
    value (List.replicate n .guess ++ ops) f bank =
      ∑ x : Fin n → Bool, value ops f (List.ofFn x ++ bank) := by
  induction n generalizing ops with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', List.append_assoc, ih,
      ← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [value, Fin.consEquiv, Finset.sum_add_distrib, add_comm]

/-- Failed acceptance remains zero through arbitrary guesses and later tests. -/
theorem value_failed (ops : List Op) (minus : Bool) (v : List Bool) :
    value ops ⟨false, minus⟩ v = 0 := by
  induction ops generalizing minus v with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp [value, Op.effect, ih]

/-- One three-instruction fragment discards a top slot by replacing it with
the constant truth value and consuming that truth value as a successful guard. -/
def discardBlock (n : ℕ) : List Op :=
  (List.replicate n [.literal false, .nand, .guard]).flatten

/-- Discarding a block restores the untouched data and preserves both flags. -/
theorem value_discardBlock (pushed bank : List Bool) (ops : List Op) (f : Flags) :
    value (discardBlock pushed.length ++ ops) f (pushed ++ bank) = value ops f bank := by
  induction pushed with
  | nil => rfl
  | cons b xs ih =>
    change value (([.literal false, .nand, .guard] ++ discardBlock xs.length) ++ ops) f
      (b :: xs ++ bank) = _
    rw [List.append_assoc]
    cases b <;> cases f with | mk ok minus => cases ok <;> exact ih

end CellMacro

namespace CellSparse

/-- Stack lookup agrees with a finite vector at every address in the freshly
guessed prefix. The remaining stack may have arbitrary contents. -/
theorem lookup_prefix {n : ℕ} (x : Fin n → Bool) (tail : List Bool) (i : Fin n) :
    lookup (List.ofFn x ++ tail) i.val = x i := by
  simp [lookup, List.head?_drop, List.getElem?_append_left, i.isLt]

/-- An offset past the guessed prefix reads the untouched continuation bank,
including the zero extension past its end. -/
theorem lookup_after_prefix {n : ℕ} (x : Fin n → Bool) (tail : List Bool) (i : ℕ) :
    lookup (List.ofFn x ++ tail) (n + i) = lookup tail i := by
  simp [lookup, List.drop_append, List.drop_eq_nil_of_le]

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPrefixCount
section
/-!
# Unique prefix counts in the cell's Boolean witness bank

The row for prefix length `i` has one flag for each integer count from zero to the
cap. If a count exceeds the cap, all those flags are false. The transition checks
force every auxiliary bit, including flags on overflowed prefixes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Prefix

/-- Number of matches among the first `i` entries of a fixed assignment. -/
def count (m : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => count m i + (m i).toNat

/-- There is at most one contribution per position. -/
theorem count_le (m : ℕ → Bool) (i : ℕ) : count m i ≤ i := by
  induction i with
  | zero => rfl
  | succ i ih => cases h : m i <;> simp [count,h] <;> omega

/-- Row-major address of a prefix flag. -/
def address (base cap i k : ℕ) : ℕ := base + i*(cap+1) + k

/-- The Boolean transition at count `k`; count zero has no predecessor on a match. -/
def next (m : Bool) (f : ℕ → Bool) (k : ℕ) : Bool :=
  ((!m) && f k) || (m && (if k = 0 then false else f (k-1)))

/-- Initial row: only zero matches occur in the empty prefix. -/
def Initial (cap : ℕ) (flags : ℕ → ℕ → Bool) : Prop :=
  ∀ k ≤ cap, flags 0 k = decide (k=0)

/-- A single row is obtained from its predecessor by a conditional unit shift. -/
def Step (cap i : ℕ) (m : Bool) (flags : ℕ → ℕ → Bool) : Prop :=
  ∀ k ≤ cap, flags (i+1) k = next m (flags i) k

/-- The auxiliary flags pass their initialization and all prefix transitions. -/
def Valid (copies cap : ℕ) (m : ℕ → Bool) (flags : ℕ → ℕ → Bool) : Prop :=
  Initial cap flags ∧ ∀ i < copies, Step cap i (m i) flags

private theorem next_canonical (m : ℕ → Bool) (i k : ℕ) :
    next (m i) (fun s => decide (count m i = s)) k = decide (count m (i+1) = k) := by
  cases hm : m i <;> cases k <;> simp [next,count,hm]

/-- Each auxiliary bit has the unique value prescribed by the true prefix count. -/
theorem valid_iff (copies cap : ℕ) (m : ℕ → Bool) (flags : ℕ → ℕ → Bool) :
    Valid copies cap m flags ↔ ∀ i ≤ copies, ∀ k ≤ cap, flags i k = decide (count m i = k) := by
  constructor
  · rintro ⟨h₀,hs⟩ i
    induction i with
    | zero =>
      intro _ k hk
      simpa [count, eq_comm] using h₀ k hk
    | succ i ih =>
      intro hi k hk
      rw [hs i (by omega) k hk, ← next_canonical, next, next, ih (by omega) k hk, ih (by omega) (k-1) (by omega)]
  · intro h
    refine ⟨fun k hk => ?_, fun i hi k hk => ?_⟩
    · simpa [count, eq_comm] using h 0 (Nat.zero_le _) k hk
    · rw [h (i+1) (by omega) k hk, ← next_canonical, next, next, h i hi.le k hk, h i hi.le (k-1) (by omega)]

/-- Zero-extend a finite flag table for the natural-index recurrence. -/
def getFlags {copies cap : ℕ} (f : Fin (copies+1) → Fin (cap+1) → Bool) (i k : ℕ) : Bool :=
  if hi : i ≤ copies then if hk : k ≤ cap then f ⟨i, by omega⟩ ⟨k,by omega⟩ else false else false

/-- The rectangular auxiliary bank has exactly one satisfying assignment for each
input match sequence. The finite indices cover every bit in the allocated block. -/
theorem existsUnique_flags (copies cap : ℕ) (m : ℕ → Bool) :
    ∃! f : Fin (copies+1) → Fin (cap+1) → Bool, Valid copies cap m (getFlags f) := by
  refine ⟨fun i k => decide (count m i.val = k.val), (valid_iff ..).mpr ?_, ?_⟩
  · intro i hi k hk
    simp [getFlags,hi,hk]
  · intro f h
    funext i k
    have hi : i.val ≤ copies := by omega
    have hk : k.val ≤ cap := by omega
    simpa [getFlags,hi,hk] using (valid_iff copies cap m (getFlags f)).mp h i.val hi k.val hk

end CellSparse.Prefix

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseTable
section
/-! # Boolean tests for one-copy private truth tables and gadget positions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Test a little-endian bit word against a fixed nonnegative integer. The
empty suffix also checks that no high bit of the integer remains. -/
def wordIs : List NatExpr → ℕ → Term
  | [], j => .lit (decide (j = 0))
  | a :: as, j => .and ((Term.wire a).equal (.lit (decide (j % 2 = 1)))) (wordIs as (j / 2))

/-- This test includes the full range check, so out-of-width rows cannot alias
in-range rows. -/
theorem wordIs_correct (as : List NatExpr) (j : ℕ) (e : List ℕ) (bank : ℕ → Bool) :
    (wordIs as j).eval e bank = true ↔ word bank (as.map (NatExpr.eval e)) = j := by
  induction as generalizing j with
  | nil => simp [wordIs, Term.eval, word, eq_comm]
  | cons a as ih =>
    simp only [wordIs, Term.eval, Bool.and_eq_true, Term.eval_equal,
      List.map_cons, word]
    rw [ih]
    by_cases hb : bank (a.eval e) = true
    · simp [hb]; omega
    · have hz := Bool.eq_false_iff.mpr hb
      simp [hz]; omega

/-- Select the truth-table rows satisfying the requested test. Each row is emitted
once, with its actual integer row number. -/
def rowTest {α : Type} (as : List NatExpr) (test : α → Bool) (rows : List α) : Term :=
  Term.any (rows.zipIdx.filterMap fun r => if test r.1 then some (wordIs as r.2) else none)

/-- Table selection reads precisely the row addressed by the local bits. -/
theorem rowTest_correct {α : Type} (as : List NatExpr) (test : α → Bool) (rows : List α)
    (e : List ℕ) (bank : ℕ → Bool) :
    (rowTest as test rows).eval e bank = true ↔
      ∃ v, rows[word bank (as.map (NatExpr.eval e))]? = some v ∧ test v = true := by
  simp only [rowTest, Term.eval_any, List.any_eq_true, List.mem_filterMap]
  constructor
  · rintro ⟨_, ⟨⟨v, i⟩, hm, hv⟩, ht⟩
    cases h : test v <;> simp [h] at hv
    subst_vars
    rw [wordIs_correct] at ht
    refine ⟨v, ?_, h⟩
    simpa [ht] using (List.mem_zipIdx_iff_getElem?.mp hm)
  · rintro ⟨v, hv, h⟩
    let i := word bank (as.map (NatExpr.eval e))
    exact ⟨wordIs as i, ⟨(v, i), List.mem_zipIdx_iff_getElem?.mpr hv, by simp [h]⟩,
      (wordIs_correct ..).mpr rfl⟩

/-- Shift each local wire offset into its physical copy in the assignment bank. -/
def tableWires (offset : NatExpr) (wires : List ℕ) : List NatExpr :=
  wires.map fun i => .add offset (.lit i)

/-- The selected row address uses the same actual wire numbers as the one-copy
table's denotation. -/
theorem tableWires_eval (offset : NatExpr) (wires : List ℕ) (e : List ℕ) :
    (tableWires offset wires).map (NatExpr.eval e) = wires.map (offset.eval e + ·) := by
  simp [tableWires, List.map_map, Function.comp_def, NatExpr.eval]

/-- First conjunct for a one-copy table: its Boolean read passes, or its signed
or gadget row exists. A unary weight checks exactly its announced use bit. -/
def factorPass (offset copy : NatExpr) : Factor → Term
  | .truth wires rows => rowTest (tableWires offset wires) id rows
  | .sign wires rows => rowTest (tableWires offset wires) (fun _ => true) rows
  | .gadget wires rows => rowTest (tableWires offset wires) (fun _ => true) rows
  | .unary i p => (Term.wire (.add offset (.lit i))).equal (.wire (p.expr copy (.lit 0)))

/-- Local negative weight for a passing entry. -/
def factorSign (offset : NatExpr) : Factor → Term
  | .sign wires rows => rowTest (tableWires offset wires) id rows
  | _ => .lit false

/-- Whether the observed table position names this gadget. The test reads the
ID, and never consults the corresponding field scalar. -/
def factorSelect (offset : NatExpr) (id : ℕ) : Factor → Term
  | .gadget wires rows => rowTest (tableWires offset wires) (fun r => decide (r = id)) rows
  | _ => .lit false

/-- The compiled validity check accepts just the successful one-copy reads. -/
theorem factorPass_correct (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (factorPass off copy f).eval e bank = true ↔
      (f.observe bank (off.eval e) (copy.eval e)).isSome := by
  cases f with
  | truth wires rows => simp [factorPass, Factor.observe, rowTest_correct, tableWires_eval]
  | sign wires rows =>
    rw [factorPass, rowTest_correct, tableWires_eval]
    simp only [Factor.observe, Option.isSome_map, Option.isSome_iff_exists, and_true]
  | gadget wires rows =>
    rw [factorPass, rowTest_correct, tableWires_eval]
    simp only [Factor.observe, Option.isSome_map, Option.isSome_iff_exists, and_true]
  | unary i p => simp [factorPass, Factor.observe, Term.eval, NatExpr.eval]; exact decide_eq_true_iff

/-- The bit emitted into the sign accumulator is the sign of the selected row. -/
theorem factorSign_correct (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool)
    (b : Bool) (g : Option ℕ) (h : f.observe bank (off.eval e) (copy.eval e) = some (b, g)) :
    (factorSign off f).eval e bank = b := by
  apply Bool.eq_iff_iff.mpr
  cases f with
  | truth wires rows => simp only [Factor.observe] at h; split at h <;> simp_all [factorSign, Term.eval]
  | sign wires rows =>
    simp only [Factor.observe, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [factorSign, rowTest_correct, tableWires_eval, hv]
  | gadget wires rows =>
    simp only [Factor.observe, Option.map_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  | unary i p => simp only [Factor.observe] at h; split at h <;> simp_all [factorSign, Term.eval]

/-- The selected gadget flag counts each genuine row, including any zero-valued row. -/
theorem factorSelect_correct (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool)
    (id : ℕ) (b : Bool) (g : Option ℕ)
    (h : f.observe bank (off.eval e) (copy.eval e) = some (b, g)) :
    (factorSelect off id f).eval e bank = true ↔ g = some id := by
  cases f with
  | truth wires rows => simp only [Factor.observe] at h; split at h <;> simp_all [factorSelect, Term.eval] ; simp [← h.2]
  | sign wires rows =>
    simp only [Factor.observe, Option.map_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [factorSelect, Term.eval]
  | gadget wires rows =>
    simp only [Factor.observe, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [factorSelect, rowTest_correct, tableWires_eval, hv]
  | unary i p => simp only [Factor.observe] at h; split at h <;> simp_all [factorSelect, Term.eval] ; simp [← h.2]

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLiteralLoops
section
/-! # Statically literal repetition counts in a cell descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Each loop count occurs literally in the finite descriptor, including in unchosen branches. -/
def Stmt.LiteralLoops : Stmt → Prop
  | .seq a b => a.LiteralLoops ∧ b.LiteralLoops
  | .loop e b => (∃ k, e = .lit k) ∧ b.LiteralLoops
  | .ifEq _ _ y n => y.LiteralLoops ∧ n.LiteralLoops
  | _ => True

/-- Scanning a finite sequence preserves literal bounds. -/
theorem sequence_literalLoops (ss : List Stmt) (h : ∀ s ∈ ss, s.LiteralLoops) :
    (sequence ss).LiteralLoops := by
  induction ss with
  | nil => trivial
  | cons s ss ih => exact ⟨h _ List.mem_cons_self, ih (fun x hx => h x (.tail _ hx))⟩

/-- Emitting a Boolean expression introduces no computed repeat count. -/
theorem Term.emit_literalLoops (t : Term) (d : ℕ) : (t.emit d).LiteralLoops := by
  induction t generalizing d with
  | lit | wire | paramBit => trivial
  | not a ha => simp [emit,Stmt.LiteralLoops,ha,flip]
  | and a b ha hb | or a b ha hb =>
    simp [emit,sequence,Stmt.LiteralLoops,ha,hb,flip]

/-- The final guard instruction introduces no loop. -/
theorem Term.guard_literalLoops (t : Term) : t.guard.LiteralLoops := ⟨t.emit_literalLoops 0,trivial⟩

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPrefixGenerator
section
/-!
# Bounded-loop bytecode for one-hot prefix recurrences

Each row is a single loop over candidate counts. A caller can supply the row index
and the match predicate from an enclosing box/copy loop. Entering the candidate
loop shifts those lexical counters by one, preserving their denotations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Embed an address expression under a fresh innermost lexical counter. -/
def NatExpr.weaken : NatExpr → NatExpr
  | .lit n => .lit n
  | .index d => .index (d+1)
  | .add a b => .add a.weaken b.weaken
  | .mul a b => .mul a.weaken b.weaken
  | .sub a b => .sub a.weaken b.weaken

@[simp] theorem NatExpr.eval_weaken (a : NatExpr) (k : ℕ) (e : List ℕ) :
    a.weaken.eval (k :: e) = a.eval e := by
  induction a <;> simp [weaken, eval, *]

/-- Move a Boolean test under one new lexical loop, without changing its bank reads. -/
def Term.weaken : Term → Term
  | .lit b => .lit b
  | .wire a => .wire a.weaken
  | .paramBit a i => .paramBit a.weaken i.weaken
  | .not a => .not a.weaken
  | .and a b => .and a.weaken b.weaken
  | .or a b => .or a.weaken b.weaken

@[simp] theorem Term.eval_weaken (a : Term) (k : ℕ) (e : List ℕ) (bank : ℕ → Bool) :
    a.weaken.eval (k :: e) bank = a.eval e bank := by
  induction a <;> simp [weaken, eval, *]

namespace Prefix

/-- Address of a single Boolean prefix flag in a symbolic row and column. -/
def flagTerm (base cap : ℕ) (i k : NatExpr) : Term :=
  .wire (.add (.add (.lit base) (.mul i (.lit (cap+1)))) k)

@[simp] theorem eval_flagTerm (base cap : ℕ) (i k : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (flagTerm base cap i k).eval e bank = bank (address base cap (i.eval e) (k.eval e)) := rfl

/-- Initialization of the entire zero-prefix row from a single descriptor body. -/
def initGen (base cap : ℕ) : Stmt :=
  let f := flagTerm base cap (.lit 0) (.index 0)
  .loop (.lit (cap+1)) (.ifEq (.index 0) (.lit 0) f.guard f.not.guard)

/-- Compare one next-row flag to the selected preceding candidate. -/
def rowTest (base cap : ℕ) (i k : NatExpr) (m : Term) (prior : Term) : Term :=
  (flagTerm base cap (.add i (.lit 1)) k).equal
    (.or (.and m.not (flagTerm base cap i k)) (.and m prior))

/-- Verify one row at a symbolic prefix index; only the match predicate for this
one occurrence is embedded, independent of the number of preceding occurrences. -/
def stepGen (base cap : ℕ) (i : NatExpr) (m : Term) : Stmt :=
  let j := i.weaken
  let t := m.weaken
  let k := NatExpr.index 0
  .loop (.lit (cap+1)) (.ifEq k (.lit 0)
    (rowTest base cap j k t (.lit false)).guard
    (rowTest base cap j k t (flagTerm base cap j (.sub k (.lit 1)))).guard)

/-- The complete two-loop check with a caller-supplied match predicate. -/
def generator (base copies cap : ℕ) (matched : NatExpr → Term) : Stmt :=
  .seq (initGen base cap) (.loop (.lit copies) (stepGen base cap (.index 0) (matched (.index 0))))

/-- Replacing a guard's predicate by a pointwise equal predicate preserves its bytecode semantics. -/
theorem checks_congr {a : Stmt} {e : List ℕ} {p q : (ℕ → Bool) → Bool}
    (h : Checks a e p) (he : ∀ bank, p bank = q bank) : Checks a e q := fun ops f v =>
  (h ops f v).trans (by rw [he])

/-- Sequencing two compiled guard blocks conjoins the two checks. -/
theorem seq_checks {a b : Stmt} {e : List ℕ} {p q : (ℕ → Bool) → Bool}
    (ha : Checks a e p) (hb : Checks b e q) : Checks (.seq a b) e (fun bank => p bank && q bank) := by
  intro ops f v
  rw [Stmt.expand, List.append_assoc, ha, hb]
  simp [Bool.and_assoc]

open scoped Classical

/-- Initialization checks the exact initial row, with the value and sign stacks restored. -/
theorem initGen_checks (base cap : ℕ) (e : List ℕ) :
    Checks (initGen base cap) e (fun bank => decide (Initial cap fun i k => bank (address base cap i k))) := by
  let t (k : ℕ) (bank : ℕ → Bool) := decide (bank (address base cap 0 k) = decide (k=0))
  apply checks_congr (p := fun bank => (List.range (cap+1)).all (fun k => t k bank))
  · apply loop_checks
    intro k _
    unfold Checks
    intro ops f v
    by_cases hk : k = 0 <;> simp [Stmt.expand,NatExpr.eval,hk,Term.guard,
      CellMacro.value, CellMacro.Op.effect, flagTerm,Term.emit,flip,t,address,lookup]
  · intro bank
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [t, Initial]

/-- Each generated row checks the exact prefix-count recurrence for the indicated
symbolic index and the indicated Boolean expression. -/
theorem stepGen_checks (base cap : ℕ) (i : NatExpr) (m : Term) (e : List ℕ) :
    Checks (stepGen base cap i m) e (fun bank => decide (Step cap (i.eval e) (m.eval e bank)
      fun j k => bank (address base cap j k))) := by
  let t (k : ℕ) (bank : ℕ → Bool) := decide (bank (address base cap (i.eval e + 1) k) =
    next (m.eval e bank) (fun j => bank (address base cap (i.eval e) j)) k)
  apply checks_congr (p := fun bank => (List.range (cap+1)).all (fun k => t k bank))
  · apply loop_checks
    intro k _
    unfold Checks
    intro ops f v
    by_cases hk : k=0 <;> simp only [Stmt.expand, NatExpr.eval, List.getD_cons_zero, ite_true,
      ite_false, Term.value_guard, rowTest, Term.eval_equal, Term.eval, eval_flagTerm, NatExpr.eval_weaken,
      Term.eval_weaken, NatExpr.eval, List.getD_cons_zero, t, next, hk]
  · intro bank
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [t, Step]

/-- The full generator enforces exactly the unique prefix-count flag table. -/
theorem generator_checks (base copies cap : ℕ) (matched : NatExpr → Term) (e : List ℕ)
    (m : (ℕ → Bool) → ℕ → Bool)
    (hm : ∀ bank i, (matched (.index 0)).eval (i :: e) bank = m bank i) :
    Checks (generator base copies cap matched) e (fun bank =>
      decide (Valid copies cap (m bank) fun i k => bank (address base cap i k))) := by
  apply checks_congr (seq_checks (initGen_checks base cap e)
    (loop_checks (.lit copies) _ e (fun i bank => decide (Step cap i (m bank i)
      fun j k => bank (address base cap j k))) ?_))
  · intro bank
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [Valid,NatExpr.eval]
  · intro i _
    apply checks_congr (stepGen_checks base cap (.index 0) (matched (.index 0)) (i :: e))
    intro bank
    simp [NatExpr.eval, hm]

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPrefixCost
section
/-! # Explicit private clock bounds for one-hot prefix tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse
open CellMacro (stream)

@[simp] theorem Term.nodes_weaken (t : Term) : t.weaken.nodes = t.nodes := by
  induction t <;> simp [weaken,nodes, *]

@[simp] theorem Term.bounded_weaken (t : Term) (e : List ℕ) (k A : ℕ) :
    t.weaken.Bounded (k::e) A ↔ t.Bounded e A := by
  induction t <;> simp [weaken,Bounded, *]

@[simp] theorem Term.nodes_equal (a b : Term) : (a.equal b).nodes = 2*a.nodes+2*b.nodes+5 := by
  simp [equal,nodes]; omega

@[simp] theorem Term.bounded_equal (a b : Term) (e : List ℕ) (A : ℕ) :
    (a.equal b).Bounded e A ↔ a.Bounded e A ∧ b.Bounded e A := by
  simp [equal,Bounded]

/-- Uniform cost of one expression guard in a private program. -/
def guardCost (A N : ℕ) := N*(A+N+20)+5

namespace Prefix

@[simp] theorem nodes_flagTerm (base cap : ℕ) (i k : NatExpr) :
    (flagTerm base cap i k).nodes = 1 := rfl

@[simp] theorem bounded_flagTerm (base cap : ℕ) (i k : NatExpr) (e : List ℕ) (A : ℕ) :
    (flagTerm base cap i k).Bounded e A ↔ address base cap (i.eval e) (k.eval e) ≤ A := Iff.rfl

/-- Initialize a complete row in one guard per candidate. -/
theorem initGen_work_le (base cap A N : ℕ) (e : List ℕ) (hN : 2 ≤ N)
    (hA : ∀ k ≤ cap, address base cap 0 k ≤ A) :
    work (initGen base cap) e ≤ (cap+1)*guardCost A N := by
  apply work_loop_le
  intro k hk
  change k < cap+1 at hk
  change (stream (if k=0 then _ else _)).length ≤ _
  split
  · apply Term.work_guard_le
    · exact hA k (by omega)
    · simp; omega
  · apply Term.work_guard_le
    · exact hA k (by omega)
    · simp [Term.nodes]; omega

/-- Each count candidate of a single symbolic row costs one local expression
guard. The bound charges the true address of every selected flag. -/
theorem stepGen_work_le (base cap A N : ℕ) (i : NatExpr) (m : Term) (e : List ℕ)
    (hm : m.Bounded e A) (hn : 4*m.nodes+19 ≤ N)
    (ha : ∀ k ≤ cap, address base cap (i.eval e) k ≤ A ∧ address base cap (i.eval e+1) k ≤ A) :
    work (stepGen base cap i m) e ≤ (cap+1)*guardCost A N := by
  apply work_loop_le
  intro k hk
  change k < cap+1 at hk
  have h₁ := (ha k (by omega)).1
  have h₂ := (ha k (by omega)).2
  have h₃ := (ha (k-1) (by omega)).1
  change (stream (if k=0 then _ else _)).length ≤ _
  split <;> apply Term.work_guard_le
  · simp [rowTest,Term.Bounded,Term.bounded_weaken,hm,h₁,h₂,NatExpr.eval]
  · simp [rowTest,Term.nodes]; omega
  · simp [rowTest,Term.Bounded,Term.bounded_weaken,hm,h₁,h₂,h₃,NatExpr.eval]
  · simp [rowTest,Term.nodes]; omega

/-- A complete prefix table requires exactly one guard per rectangular candidate
slot, with the same upper bound for initialization and each transition. -/
theorem generator_work_le (base copies cap A N : ℕ) (m : NatExpr → Term) (e : List ℕ)
    (hm : ∀ i < copies, (m (.index 0)).Bounded (i::e) A) (hn : 4*(m (.index 0)).nodes+19 ≤ N)
    (ha : ∀ i ≤ copies, ∀ k ≤ cap, address base cap i k ≤ A) :
    work (generator base copies cap m) e ≤ (copies+1)*(cap+1)*guardCost A N := by
  rw [generator, work_seq]
  have h₀ := initGen_work_le base cap A N e (by omega) (ha 0 (Nat.zero_le _))
  have hs := work_loop_le (.lit copies) (stepGen base cap (.index 0) (m (.index 0))) e
    ((cap+1)*guardCost A N) (fun i hi => stepGen_work_le base cap A N _ _ _ (hm i hi) hn
      (fun k hk => ⟨ha i hi.le k hk, ha (i+1) hi k hk⟩))
  change _ ≤ copies*((cap+1)*guardCost A N) at hs
  rw [Nat.succ_mul, Nat.add_mul, Nat.mul_assoc]
  omega

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0177
section


-- SOURCE OAI.Computability.BorderVNP.ShortenSeedDescriptorRanks
section
/-!
# Computing a bin ordinal from public cable names and widths

The order is exactly the allocator's lexicographic order. A segmented prefix
sum over the cable descriptors therefore supplies the ordinal of every bit
of a cable, without enumerating its bit positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A)

/-- Public finite name used in the allocator's cable sort. -/
noncomputable def cableName (e : N.Edge) : ℕ := (Fintype.equivFin N.Edge e).val

/-- Prefix sum of all earlier cable widths in the same bin. -/
noncomputable def cableOffset (a : A) (e : N.Edge) : ℕ :=
  ∑ c : {c : N.Edge // bin c = some a},
    if cableName N c.val < cableName N e then N.width c.val else 0

private theorem count_below {n : ℕ} (k : Fin n) : (∑ i : Fin n, if i < k then 1 else 0) = k.val := by
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter fun i => i < k) = Finset.Iio k := by ext; simp
  rw [h]
  simp [Fin.card_Iio]

private theorem rank_lt_iff (a : A) (u v : BinBits N bin a) :
    rank N bin a u < rank N bin a v ↔ cableName N u.1.val < cableName N v.1.val ∨
      ∃ h : u.1 = v.1, h ▸ u.2 < v.2 := by
  let : LinearOrder N.Edge := LinearOrder.lift' (Fintype.equivFin N.Edge) (Fintype.equivFin N.Edge).injective
  let iso := (Fintype.orderIsoFinOfCardEq (Lex (BinBits N bin a)) rfl).symm
  exact iso.lt_iff_lt.trans Sigma.Lex.lt_def

/-- The sorted global ordinal equals the segmented prefix sum plus the original local ordinal. -/
theorem rank_eq_offset (a : A) (e : {e : N.Edge // bin e = some a}) (k : Fin (N.width e.val)) :
    (rank N bin a ⟨e,k⟩).val = cableOffset N bin a e.val + k.val := by
  let r := rank N bin a
  let x : BinBits N bin a := ⟨e,k⟩
  rw [← count_below (r x), ← r.sum_comp (fun i => if i < r x then 1 else 0), Fintype.sum_sigma]
  have hf (c : {c : N.Edge // bin c = some a}) :
      (∑ t : Fin (N.width c.val), if r ⟨c,t⟩ < r x then 1 else 0) =
        (if cableName N c.val < cableName N e.val then N.width c.val else 0) +
          (if c = e then k.val else 0) := by
    by_cases he : c = e
    · subst c
      simp only [lt_irrefl, ite_false, ite_true, zero_add]
      have h (t : Fin (N.width e.val)) : r ⟨e,t⟩ < r x ↔ t < k := by
        rw [rank_lt_iff]
        simp [x]
      simp_rw [h]
      exact count_below k
    · have h (t : Fin (N.width c.val)) :
          r ⟨c,t⟩ < r x ↔ cableName N c.val < cableName N e.val := by
        rw [rank_lt_iff]
        simp [x, he]
      simp_rw [h]
      by_cases hl : cableName N c.val < cableName N e.val <;> simp [hl, he]
  simp_rw [hf]
  rw [Finset.sum_add_distrib]
  simp [cableOffset]

/-- Equivalent formula on the complete descriptor list, masking other bins. -/
theorem cableOffset_eq_sum (a : A) (e : N.Edge) :
    cableOffset N bin a e = ∑ c, if bin c = some a ∧ cableName N c < cableName N e
      then N.width c else 0 := by
  unfold cableOffset
  rw [← Finset.sum_subtype (p := fun c => bin c = some a) (Finset.univ.filter (fun c => bin c = some a)) (fun c => by simp)
    (fun c => if cableName N c < cableName N e then N.width c else 0), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> grind

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSeedDescriptor
section
/-!
# Interval descriptor arithmetic for shortening

A cable record has a public name, bin, bin offset and width. A pool interval
has two cut positions in the same bin. These six words determine the retained
width and the ordinal read at either terminal using only word arithmetic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing
open scoped Classical BigOperators

/-- Six public integer fields locating a cable interval inside one direction pool. -/
structure CutDescriptor where
  /-- The old cable name. -/
  cableId : ℕ
  /-- The bin number in the public ordering. -/
  binId : ℕ
  /-- Sum of earlier cable widths in this bin. -/
  start : ℕ
  /-- Original cable width. -/
  width : ℕ
  /-- Left cut position in the bin. -/
  lo : ℕ
  /-- Right cut position in the bin. -/
  hi : ℕ

namespace CutDescriptor

/-- First retained position in the original cable. -/
def localStart (d : CutDescriptor) := cutOffset d.start d.width d.lo

/-- Number of retained bits. -/
def span (d : CutDescriptor) := overlapWidth d.start d.width d.lo d.hi

/-- First retained position in the pool interval. -/
def ordinal (d : CutDescriptor) := d.start + d.localStart - d.lo

/-- Read one bit of the original word by adding its relative offset. -/
def oldBit (d : CutDescriptor) (i : ℕ) := d.localStart + i

/-- Read the corresponding bit in the concatenation at either terminal. -/
def terminalBit (d : CutDescriptor) (i : ℕ) := d.ordinal + i

/-- Seven-word public record; the final word caches the terminal offset for direct lookup. -/
def record (d : CutDescriptor) : Fin 7 → ℕ :=
  ![d.cableId, d.binId, d.start, d.width, d.lo, d.hi, d.ordinal]

/-- Endpoint formula for an intersection of two half-open integer intervals. -/
theorem span_eq_intersection (d : CutDescriptor) : d.span =
    min (d.start + d.width) d.hi - max d.start d.lo := by
  unfold span overlapWidth cutOffset
  omega

/-- The two arithmetic lookups name the same global ordinal on every retained bit. -/
theorem sameOrdinal (d : CutDescriptor) {i : ℕ} (h : i < d.span) :
    d.lo + d.terminalBit i = d.start + d.oldBit i := by
  simp only [terminalBit, ordinal, oldBit, localStart, span, overlapWidth, cutOffset] at *
  omega

end CutDescriptor

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ)

/-- Endpoints of a prefix, a pool residue, or the final tail in the sorted bin. -/
def bandCuts (count pool : ℕ) (take : Fin D → ℕ) : Band D → ℕ × ℕ
  | none => (D * pool, count)
  | some (d,true) => (d.val * pool, d.val * pool + take d)
  | some (d,false) => (d.val * pool + take d, (d.val + 1) * pool)

/-- The public arithmetic record for one labelled cable of the actual split network. -/
noncomputable def descriptor {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D) :
    CutDescriptor :=
  let n := count N bin c
  let cuts := bandCuts n (n / D) (take N bin perm m c) b
  ⟨cableName N e.val, binName c, cableOffset N bin c e.val, N.width e.val, cuts.1, cuts.2⟩

private theorem global_mem {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D)
    (k : Fin (N.width e.val)) :
    label N bin perm m e.val k = b ↔
      (descriptor N bin perm m binName e b).lo ≤ cableOffset N bin c e.val + k.val ∧
        cableOffset N bin c e.val + k.val < (descriptor N bin perm m binName e b).hi := by
  rw [label_at]
  have hr := rank_eq_offset N bin c e k
  cases b with
  | none =>
    rw [poolLabel_tail (take_le N bin perm m c), hr]
    exact (and_iff_left (hr ▸ (rank N bin c ⟨e,k⟩).isLt)).symm
  | some z =>
    rcases z with ⟨d,b⟩
    cases b
    · rw [poolLabel_residual (take_le N bin perm m c), hr]
      rfl
    · rw [poolLabel_prefix (take_le N bin perm m c), hr]
      rfl

/-- Membership in the allocated physical band is exactly the interval test on word offsets. -/
theorem label_iff_descriptor {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D)
    (k : Fin (N.width e.val)) : label N bin perm m e.val k = b ↔
      let d := descriptor N bin perm m binName e b
      d.localStart ≤ k.val ∧ k.val < cutOffset d.start d.width d.hi := by
  exact (global_mem N bin perm m binName e b k).trans (in_overlap_iff _ _ _ _ k.val k.isLt).symm

private noncomputable def offsetOrder {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D) :
    Fin (descriptor N bin perm m binName e b).span ≃o N.BandBits (label N bin perm m) e.val b := by
  let d := descriptor N bin perm m binName e b
  let last := cutOffset d.start d.width d.hi
  have hend : last ≤ N.width e.val := min_le_left _ _
  have hspan : d.span = last - d.localStart := rfl
  refine {
    toFun := fun i => ⟨⟨d.oldBit i.val, ?_⟩, ?_⟩
    invFun := fun k => ⟨k.val.val - d.localStart, ?_⟩
    left_inv := ?_
    right_inv := ?_
    map_rel_iff' := ?_ }
  · change d.localStart + i.val < _
    have hi := i.isLt
    change i.val < d.span at hi
    omega
  · apply (label_iff_descriptor N bin perm m binName e b _).mpr
    change d.localStart ≤ d.localStart + i.val ∧ d.localStart + i.val < last
    have hi := i.isLt
    change i.val < d.span at hi
    omega
  · have hk := (label_iff_descriptor N bin perm m binName e b k.val).mp k.property
    change d.localStart ≤ k.val.val ∧ k.val.val < last at hk
    change k.val.val - d.localStart < d.span
    omega
  · intro i; apply Fin.ext; exact Nat.add_sub_cancel_left _ _
  · intro k
    apply Subtype.ext
    apply Fin.ext
    exact Nat.add_sub_of_le ((label_iff_descriptor N bin perm m binName e b k.val).mp k.property).1
  · intro i j
    change d.localStart + i.val ≤ d.localStart + j.val ↔ i.val ≤ j.val
    omega

/-- The stored intersection width is the actual width of the named new cable. -/
theorem descriptor_width {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D) :
    (layout N bin perm m).width (e.val,b) = (descriptor N bin perm m binName e b).span := by
  let E := (N.bandOrder (label N bin perm m) e.val b).toEquiv.trans
    (offsetOrder N bin perm m binName e b).symm.toEquiv
  simpa only [Fintype.card_fin] using Fintype.card_congr E

/-- The allocator's increasing lookup on the old cable is exactly addition of one word offset. -/
theorem bandOrder_eq_oldBit {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D)
    (k : Fin ((layout N bin perm m).width (e.val,b))) :
    ((N.bandOrder (label N bin perm m) e.val b k).val).val =
      (descriptor N bin perm m binName e b).oldBit k.val := by
  let alt := (Fin.castOrderIso (descriptor_width N bin perm m binName e b)).trans
    (offsetOrder N bin perm m binName e b)
  exact congrArg (fun f : Fin ((layout N bin perm m).width (e.val,b)) ≃o
      N.BandBits (label N bin perm m) e.val b => (f k).val.val)
    (Subsingleton.elim (N.bandOrder (label N bin perm m) e.val b) alt)

/-- At both ends of the actual seed bundle the matching ordinal is the cached base plus the
piece-relative index. Orientation only selects the terminal. -/
theorem bundle_order_eq_terminalBit (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)})
    (k : Fin ((layout N bin perm m).width (e.val,some (d,true)))) :
    ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val =
      (descriptor N bin perm m binName e (some (d,true))).terminalBit k.val := by
  let desc := descriptor N bin perm m binName e (some (d,true))
  have hk : k.val < desc.span := k.isLt.trans_eq (descriptor_width N bin perm m binName e _)
  rw [bundle_order_rank, rank_eq_offset, bandOrder_eq_oldBit N bin perm m binName]
  change desc.start + desc.oldBit k.val - desc.lo = desc.terminalBit k.val
  have h := desc.sameOrdinal hk
  omega

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNames
section
/-! # Stable public cable numbers under adaptive replacement

The order used by the formal interval allocator is the one induced by `Fintype.equivFin`.
After each dynamic epoch we may choose any injective public row numbers, padding unoccupied rows
by zero-width loops. The construction below presents the same tensor with the requested *actual*
allocator order. No runtime lookup of a permutation depending on the chosen profile is required.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening.SeedIntervals Epoch
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M) (dummy : Fin M → N.Site)

noncomputable def namePerm (M : ℕ) : Fin M ≃ Fin M :=
  (Fintype.equivFin (Fin M)).trans (finCongr (Fintype.card_fin M))

/-- Translate a public row number to the edge of the padded layout carrying that name. -/
noncomputable def rowSlot {M : ℕ} (r : Fin M) : Fin M := (namePerm M).symm r

/-- Physical edge in the padded layout whose allocator name is the assigned public row. -/
noncomputable def slot (e : N.Edge) : Fin M := rowSlot (rows e)

/-- Reindexing by a bijective row map uses every actual slot exactly once. -/
noncomputable def slotEquiv (number : N.Edge ≃ Fin M) : N.Edge ≃ Fin M :=
  number.trans (namePerm M).symm

/-- The bijective presentation uses the same slot convention as the padded presentation. -/
theorem slotEquiv_apply (number : N.Edge ≃ Fin M) (e : N.Edge) :
    slotEquiv N number e = slot N number.toEmbedding e := rfl

noncomputable def decode (i : Fin M) : Option N.Edge :=
  if h : ∃ e, slot N rows e = i then some h.choose else none

private theorem decode_slot (e : N.Edge) : decode N rows (slot N rows e) = some e := by
  unfold decode
  rw [dite_eq_left ⟨e,rfl⟩]
  congr 1
  exact rows.injective ((namePerm M).symm.injective (Exists.choose_spec (show ∃ i, slot N rows i = slot N rows e from ⟨e,rfl⟩)))

private theorem slot_decode {i : Fin M} {e : N.Edge} (h : decode N rows i = some e) :
    slot N rows e = i := by
  unfold decode at h
  split at h
  · rename_i he
    have hx := Option.some.inj h
    exact hx ▸ he.choose_spec
  · contradiction

/-- A public array with one row per candidate cable. Unoccupied rows are harmless loops of
width zero, placed at the caller's own reserved site for that row. -/
noncomputable abbrev layout : Network D P bits where
  Site := N.Site
  Edge := Fin M
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src i := ((decode N rows i).map N.src).getD (dummy i)
  dst i := ((decode N rows i).map N.dst).getD (dummy i)
  width i := ((decode N rows i).map N.width).getD 0
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- The interval allocator reads exactly the assigned public name. -/
theorem cableName_slot (e : N.Edge) : cableName (layout N rows dummy) (slot N rows e) = (rows e).val :=
  congrArg Fin.val ((namePerm M).apply_symm_apply _)

/-- The allocator name also agrees with the requested row at unoccupied positions. -/
theorem cableName_rowSlot (r : Fin M) : cableName (layout N rows dummy) (rowSlot r) = r.val :=
  congrArg Fin.val ((namePerm M).apply_symm_apply r)

/-- An occupied public row retains the original cable width. -/
theorem width_slot (e : N.Edge) :
    (layout N rows dummy).width (slot N rows e) = N.width e := by simp [decode_slot]

/-- An occupied public row retains the original source site. -/
theorem src_slot (e : N.Edge) :
    (layout N rows dummy).src (slot N rows e) = N.src e := by simp [layout,decode_slot]

/-- An occupied public row retains the original destination site. -/
theorem dst_slot (e : N.Edge) :
    (layout N rows dummy).dst (slot N rows e) = N.dst e := by simp [layout,decode_slot]

/-- An unused public row has both endpoints at its reserved site and has width zero. -/
theorem unused_row (r : Fin M) (hr : r ∉ Set.range rows) :
    let i := rowSlot r
    (layout N rows dummy).src i = dummy i ∧ (layout N rows dummy).dst i = dummy i ∧
      (layout N rows dummy).width i = 0 := by
  have hn : ¬ ∃ e, slot N rows e = rowSlot r :=
    fun ⟨e,he⟩ => hr ⟨e, (namePerm M).symm.injective he⟩
  simp [layout,decode,hn]

/-- The original local tensors read only occupied row slots, at their own endpoints. -/
noncomputable def tables {R : Type*} (T : N.Tables R) : (layout N rows dummy).Tables R :=
  fun v a x => T v (fun e j => a ⟨slot N rows e.val, e.property.imp
    (fun h => (src_slot N rows dummy e.val).trans h) (fun h => (dst_slot N rows dummy e.val).trans h)⟩
    (Fin.cast (width_slot N rows dummy e.val).symm j)) x

theorem same_bit {E : Type*} (width : E → ℕ) (a : ∀ e, Fin (width e) → Bool)
    {e e' : E} (he : e = e') (i : Fin (width e)) (j : Fin (width e')) (hi : i.val = j.val) :
    a e i = a e' j := by subst e'; exact congrArg (a e) (Fin.ext hi)

/-- Assigning all words on the public grid is equivalent to assigning the real wires. -/
noncomputable def assignmentEquiv : (layout N rows dummy).Assignment ≃ N.Assignment where
  toFun a e j := a (slot N rows e) (Fin.cast (width_slot N rows dummy e).symm j)
  invFun a i j := if h : ∃ e, slot N rows e = i then
      a h.choose ⟨j.val, by
        exact j.isLt.trans_eq ((congrArg (layout N rows dummy).width h.choose_spec).symm.trans (width_slot N rows dummy h.choose))⟩
    else false
  left_inv a := by
    funext i j
    by_cases h : ∃ e, slot N rows e = i
    · dsimp only
      rw [dite_eq_left h]
      exact same_bit (layout N rows dummy).width a h.choose_spec _ _ rfl
    · have hd : decode N rows i = none := by simp [decode,h]
      have : (layout N rows dummy).width i = 0 := by simp [hd]
      exact False.elim (Nat.not_lt_zero j.val (this ▸ j.isLt))
  right_inv a := by
    funext e j
    have h : ∃ i, slot N rows i = slot N rows e := ⟨e,rfl⟩
    dsimp only
    rw [dite_eq_left h]
    have hc : h.choose = e := rows.injective ((namePerm M).symm.injective h.choose_spec)
    exact same_bit N.width a hc _ _ rfl

set_option maxHeartbeats 1000000 in
/-- Re-presenting a pack in stable row order leaves its full tensor unchanged. -/
theorem value_layout {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports bits) :
    (layout N rows dummy).value (tables N rows dummy T) x = N.value T x := by
  let _ : DecidableEq (layout N rows dummy).Edge := Classical.decEq _
  unfold Network.value
  refine @Fintype.sum_equiv (layout N rows dummy).Assignment N.Assignment R _ _ _
    (assignmentEquiv N rows dummy) (fun a => ∏ v, (layout N rows dummy).read (tables N rows dummy T) a x v)
    (fun a => ∏ v, N.read T a x v) ?_
  exact fun _ => rfl

/-- The lengths and concentration estimates can ignore unused rows; they have zero width. -/
theorem sum_rows {R : Type*} [AddCommMonoid R] (f : N.Edge → R) :
    (∑ i : Fin M, ((decode N rows i).map f).getD 0) = ∑ e, f e := by
  classical
  have per (i : Fin M) :
      ((decode N rows i).map f).getD 0 = ∑ e : N.Edge, if slot N rows e = i then f e else 0 := by
    cases h : decode N rows i with
    | none =>
      have hn : ∀ e, slot N rows e ≠ i := by intro e he; subst i; rw [decode_slot] at h; contradiction
      simp [hn]
    | some e =>
      have hs := slot_decode N rows h
      subst i
      have hinj : Function.Injective (slot N rows) := (namePerm M).symm.injective.comp rows.injective
      simp [hinj.eq_iff]
  simp_rw [per]
  rw [Finset.sum_comm]
  simp

/-- The charged bit length is identical on the padded public presentation. -/
theorem chargedLength_layout {H : Type*} [PseudoMetricSpace H] (place : N.Site → H)
    (charged : N.Edge → Bool) :
    chargedLength (layout N rows dummy) place (fun i => ((decode N rows i).map charged).getD false) =
      chargedLength N place charged := by
  let f := fun e : N.Edge => if charged e then (N.width e : ℝ) * dist (place (N.src e)) (place (N.dst e)) else 0
  apply Eq.trans _ (sum_rows N rows f)
  apply Finset.sum_congr rfl
  intro i _
  cases h : decode N rows i <;> simp [h,f]

end Packing.Names

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSeedDescriptorPorts
section
/-!
# Wiring the compressed interval descriptors into sparse cells

A slice advances only the lane base of the original port. The copy and lane
strides may be arbitrary. Every matched interval is represented by a single
repeated equality record between its old-cable and crossing-terminal slices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing CellSparse

namespace CutDescriptor

/-- Advance a port by an offset in lanes; its two strides are preserved. -/
def slice (p : Port) (offset : ℕ) : Port :=
  ⟨p.base + offset * p.laneStride, p.copyStride, p.laneStride⟩

/-- Looking up a lane in a shifted port adds the offset to its original lane index. -/
theorem slice_atBit (p : Port) (offset copy lane : ℕ) :
    (slice p offset).atBit copy lane = p.atBit copy (offset + lane) := by
  unfold slice Port.atBit
  ring

/-- The slice on the old cable, in original bit order. -/
def oldPort (d : CutDescriptor) (p : Port) := slice p d.localStart

/-- The slice on the crossing terminal, in common matched-prefix order. -/
def terminalPort (d : CutDescriptor) (p : Port) := slice p d.ordinal

/-- One sparse concatenation record for all retained lanes across all copies. -/
def concatRow (d : CutDescriptor) (copies : ℕ) (old terminal : Port) : Record :=
  .equal copies d.span (d.oldPort old) (d.terminalPort terminal)

end CutDescriptor

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ)

/-- The source address of the sparse equality is the old allocation's physical bit address. -/
theorem oldPort_atBit {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D)
    (old : Port) (copy : ℕ) (k : Fin ((layout N bin perm m).width (e.val,b))) :
    ((descriptor N bin perm m binName e b).oldPort old).atBit copy k.val =
      old.atBit copy (N.bandOrder (label N bin perm m) e.val b k).val.val := by
  rw [bandOrder_eq_oldBit N bin perm m binName]
  exact CutDescriptor.slice_atBit old _ _ _

/-- The destination address is the bundle's original, public matched ordinal in every copy. -/
theorem terminalPort_atBit (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)}) (terminal : Port) (copy : ℕ)
    (k : Fin ((layout N bin perm m).width (e.val,some (d,true)))) :
    ((descriptor N bin perm m binName e (some (d,true))).terminalPort terminal).atBit copy k.val =
      terminal.atBit copy ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val := by
  rw [bundle_order_eq_terminalBit N bin perm m binName]
  exact CutDescriptor.slice_atBit terminal _ _ _

/-- Equality of the sparse slices checks exactly the original cable-to-terminal concatenation
at both endpoint orientations, including empty intervals and zero copies. -/
theorem concatRow_iff (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)}) (old terminal : Port) (copies : ℕ)
    (bank : ℕ → Bool) :
    let desc := descriptor N bin perm m binName e (some (d,true))
    (∀ copy < copies, ∀ i < desc.span,
      bank ((desc.oldPort old).atBit copy i) = bank ((desc.terminalPort terminal).atBit copy i)) ↔
      ∀ copy < copies, ∀ k : Fin ((layout N bin perm m).width (e.val,some (d,true))),
        bank (old.atBit copy (N.bandOrder (label N bin perm m) e.val (some (d,true)) k).val.val) =
          bank (terminal.atBit copy
            ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val) := by
  dsimp only
  let hw := descriptor_width N bin perm m binName e (some (d,true))
  constructor
  · intro h copy hc k
    rw [← oldPort_atBit N bin perm m binName e (some (d,true)),
      ← terminalPort_atBit N bin perm m binName positive a d e]
    exact h copy hc k.val (k.isLt.trans_eq hw)
  · intro h copy hc i hi
    let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨i, hi.trans_eq hw.symm⟩
    exact (congrArg bank (oldPort_atBit N bin perm m binName e (some (d,true)) old copy k)).trans
      ((h copy hc k).trans (congrArg bank (terminalPort_atBit N bin perm m binName positive a d e terminal copy k)).symm)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSeedDescriptorFrozen
section
/-!
# Uncharged cable rows

A cable outside the matching bins travels intact in its tail. All its
other reserved band rows are empty. The stable serializer therefore uses the
original width and local bit ordinal, independent of the size of the word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing
open scoped Classical

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Frozen cable record: the tail spans the old width and all direction pieces have width zero. -/
noncomputable def frozenDescriptor (unusedBin : ℕ) (e : N.Edge) (b : Band D) : CutDescriptor :=
  ⟨cableName N e, unusedBin, 0, N.width e, 0, if b.isNone then N.width e else 0⟩

private theorem frozen_label (e : N.Edge) (he : bin e = none) (k : Fin (N.width e)) :
    label N bin perm m e k = none := by
  unfold label
  split
  · rfl
  · rename_i c hc
    cases he.symm.trans hc

private noncomputable def frozenOrder (e : N.Edge) (he : bin e = none) :
    Fin (N.width e) ≃o N.BandBits (label N bin perm m) e none where
  toFun k := ⟨k, frozen_label N bin perm m e he k⟩
  invFun k := k.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private theorem frozen_tail (e : N.Edge) (he : bin e = none) :
    (layout N bin perm m).width (e,none) = N.width e := by
  let E := (N.bandOrder (label N bin perm m) e none).toEquiv.trans (frozenOrder N bin perm m e he).symm.toEquiv
  simpa only [Fintype.card_fin] using Fintype.card_congr E

/-- Frozen width records agree with every actual reserved row, including empty direction rows. -/
theorem frozen_width (unusedBin : ℕ) (e : N.Edge) (he : bin e = none) (b : Band D) :
    (layout N bin perm m).width (e,b) = (frozenDescriptor N unusedBin e b).span := by
  cases b with
  | none => simpa [frozenDescriptor, CutDescriptor.span, overlapWidth, cutOffset] using frozen_tail N bin perm m e he
  | some z =>
    simp only [frozenDescriptor, Option.isNone_some, Bool.false_eq_true, ite_false, CutDescriptor.span,
      overlapWidth, cutOffset, Nat.min_zero, Nat.sub_self]
    by_contra hn
    let k : Fin ((layout N bin perm m).width (e,some z)) := ⟨0,Nat.pos_of_ne_zero hn⟩
    let u := N.bandOrder (label N bin perm m) e (some z) k
    cases (frozen_label N bin perm m e he u.val).symm.trans u.property

/-- The frozen tail reads the identical ordinal of the old cable. -/
theorem frozen_oldBit (e : N.Edge) (he : bin e = none) (k : Fin ((layout N bin perm m).width (e,none))) :
    (N.bandOrder (label N bin perm m) e none k).val.val = k.val := by
  let alt := (Fin.castOrderIso (frozen_tail N bin perm m e he)).trans (frozenOrder N bin perm m e he)
  exact congrArg (fun f : Fin ((layout N bin perm m).width (e,none)) ≃o
    N.BandBits (label N bin perm m) e none => (f k).val.val)
    (Subsingleton.elim (N.bandOrder (label N bin perm m) e none) alt)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSeedDescriptorEndpoints
section
/-!
# Names of the two endpoint records of a matched segment

The seed ID, direction and side identify the terminal. The old site name and
source/destination bit identify the retained slot. The two rows share the same
cable name, width and starting ordinal in the common terminal word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing

/-- Public fields identifying one endpoint of a matched piece. -/
structure EndpointRecord where
  /-- Cable descriptor, including its original local offset and common matched ordinal. -/
  wire : CutDescriptor
  /-- Public address of the seed. -/
  seedId : ℕ
  /-- Axis of the terminal pair. -/
  axis : ℕ
  /-- Which end of the old cable this row represents. -/
  source : Bool
  /-- Positive or negative crossing terminal. -/
  side : Bool
  /-- Public name of the retained endpoint's site. -/
  oldSite : ℕ

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ) (siteName : N.Site → ℕ) (positive : N.Edge → Bool)

/-- Serialize the actual old site, seed, direction, sign and interval at a single cut end. -/
noncomputable def endpointRecord (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)}) (source : Bool) : EndpointRecord :=
  ⟨descriptor N bin perm m binName e (some (d,true)), binName a, d.val, source,
    if source then positive e.val else !(positive e.val),
    siteName (if source then N.src e.val else N.dst e.val)⟩

/-- The actual cut slot to which one public endpoint record refers. -/
noncomputable def cutSlot (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)})
    (source : Bool) : (layout N bin perm m).CutPorts ((partition N bin perm m).part a) :=
  if source then .inl (prefixEdge N bin perm m a d e).val else .inr (prefixEdge N bin perm m a d e).val

/-- The public site name agrees with the old endpoint's actual attachment in the cut network. -/
theorem endpointRecord_attach (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)})
    (source : Bool) :
    let row := endpointRecord N bin perm m binName siteName positive a d e source
    siteName (((layout N bin perm m).cut ((partition N bin perm m).part a)).attach
      (.inr (cutSlot N bin perm m a d e source))) = row.oldSite := by
  cases source <;> rfl

/-- The axis and sign fields of the record agree with the bundle's actual terminal map. -/
theorem endpointRecord_terminal (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)})
    (source : Bool) :
    let row := endpointRecord N bin perm m binName siteName positive a d e source
    let terminal := (bundle N bin perm m positive a).terminal (cutSlot N bin perm m a d e source)
    (terminal.1.val, terminal.2) = (row.axis, row.side) := by
  cases source <;> rfl

/-- The record's terminal-side field and relative ordinal read the old source or destination
slot, even when the orientation flag reverses the pair of terminals. -/
theorem endpointRecord_gather (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)})
    (source : Bool) (s : Ports ((layout N bin perm m).cutWidths ((partition N bin perm m).part a)))
    (k : Fin ((layout N bin perm m).width (e.val,some (d,true)))) :
    let row := endpointRecord N bin perm m binName siteName positive a d e source
    let b := bundle N bin perm m positive a
    b.gather s (d, row.side) (b.order d ⟨prefixEdge N bin perm m a d e,k⟩) =
      if source then s (.inl (prefixEdge N bin perm m a d e).val) k
      else s (.inr (prefixEdge N bin perm m a d e).val) k := by
  let b := bundle N bin perm m positive a
  let z := (prefixEdge N bin perm m a d e).val
  cases source with
  | false =>
    have h := b.gather_order s z k (!(positive e.val))
    change b.gather s (d, !(positive e.val)) (b.order d ⟨⟨z,rfl⟩, k⟩) = s (.inr z) k
    change b.gather s (d, !(positive e.val)) (b.order d ⟨⟨z,rfl⟩, k⟩) = (if positive e.val = !(positive e.val) then s (.inl z) k else s (.inr z) k) at h
    cases hp : positive e.val <;> simpa only [hp, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      Bool.true_eq_false, ite_false] using h
  | true =>
    have h := b.gather_order s z k (positive e.val)
    change b.gather s (d, positive e.val) (b.order d ⟨⟨z,rfl⟩, k⟩) = s (.inl z) k
    change b.gather s (d, positive e.val) (b.order d ⟨⟨z,rfl⟩, k⟩) = (if positive e.val = positive e.val then s (.inl z) k else s (.inr z) k) at h
    simpa only [ite_true] using h

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSeedDescriptorBank
section
/-!
# Capacity of local bank slices for repeated interval records

A cable name identifies the record. Bit lookups use the bank addresses of
the owning cell. Restricting an existing rectangular port to any selected
interval preserves the cell's address bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing CellSparse

/-- Every copy and lane of a rectangular port lies in the given cell's local bit bank. -/
def FitsBank (capacity copies width : ℕ) (p : Port) : Prop :=
  ∀ copy < copies, ∀ lane < width, p.atBit copy lane < capacity

/-- A single upper-endpoint test suffices for a nonempty repeated, strided port. -/
theorem fitsBank_iff (capacity copies width : ℕ) (p : Port) :
    FitsBank capacity copies width p ↔ copies = 0 ∨ width = 0 ∨
      p.atBit (copies-1) (width-1) < capacity := by
  constructor
  · intro h
    by_cases hc : copies = 0
    · exact Or.inl hc
    by_cases hw : width = 0
    · exact Or.inr (Or.inl hw)
    exact Or.inr (Or.inr (h _ (by omega) _ (by omega)))
  · rintro (rfl | rfl | hend) copy hc lane hl
    · omega
    · omega
    · apply lt_of_le_of_lt _ hend
      unfold Port.atBit
      gcongr <;> omega

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Both sides of the sparse concatenation row stay in their owning cell's bank whenever the
original full cable port and the common terminal-word port fit there. -/
theorem concatRow_fits (binName : A → ℕ) (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)}) (capacity copies : ℕ) (old terminal : Port)
    (ho : FitsBank capacity copies (N.width e.val) old)
    (ht : FitsBank capacity copies (blocks N bin perm m a * m) terminal) :
    let desc := descriptor N bin perm m binName e (some (d,true))
    FitsBank capacity copies desc.span (desc.oldPort old) ∧
      FitsBank capacity copies desc.span (desc.terminalPort terminal) := by
  dsimp only
  have hw := descriptor_width N bin perm m binName e (some (d,true))
  constructor <;> intro copy hc lane hl
  · let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨lane,hl.trans_eq hw.symm⟩
    exact (oldPort_atBit N bin perm m binName e (some (d,true)) old copy k).trans_lt
      (ho copy hc _ (N.bandOrder (label N bin perm m) e.val (some (d,true)) k).val.isLt)
  · let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨lane,hl.trans_eq hw.symm⟩
    exact (terminalPort_atBit N bin perm m binName positive a d e terminal copy k).trans_lt
      (ht copy hc _ ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).isLt)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankHooks
section
/-! # Canonical hook words at a sewn terminal

A physical hook in the sewn layout already carries only the clipped interval.
Its local source index therefore starts at zero. At the gathered terminal the
interval starts at its public ordinal. Both orientation choices use that same
ordinal. The complete set of sparse rows forces every bit of the gathered word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open CellSparse Shortening Shortening.SeedIntervals Crossing
open scoped Classical

/-- Bind an already clipped physical hook to the common terminal word. -/
def directHook (desc : CutDescriptor) (hook gathered : Port) : Record :=
  .equal 1 desc.span hook (desc.terminalPort gathered)

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ) (siteName : N.Site → ℕ) (positive : N.Edge → Bool) (a : A)

abbrev Old (d : Fin D) := {e : N.Edge // bin e = some (perm d a)}

noncomputable abbrev W (d : Fin D) (e : Old N bin perm a d) := (layout N bin perm m).width (e.val,some (d,true))

/-- Every axis interval in the ordered matched bundle has its public old-cable preimage. -/
theorem prefixEdge_onto (d : Fin D) : Function.Surjective (prefixEdge N bin perm m a d) := by
  intro z
  have hbin := (bin_selected N bin perm m z.val).trans (by rw [z.property])
  refine ⟨⟨z.val.val.1,hbin⟩,Subtype.ext (Subtype.ext (Prod.ext rfl ?_))⟩
  have h := (Finset.mem_filter.mp z.val.property).2.1
  rw [z.property] at h
  exact h.symm

variable (s : Ports ((layout N bin perm m).cutWidths ((partition N bin perm m).part a)))

/-- The physical value on a specific retained source or destination hook. -/
noncomputable def hookBit (d : Fin D) (e : Old N bin perm a d) (source : Bool) (k : Fin (W N bin perm m a d e)) : Bool :=
  let z := (prefixEdge N bin perm m a d e).val
  if source then s (.inl z) k else s (.inr z) k

variable (hooks : ∀ d, Old N bin perm a d → Bool → Port) (terminal : Fin D × Bool → Port)
private theorem hook_interval_iff (d : Fin D) (e : Old N bin perm a d) (source : Bool)
    (boxes : List (List Factor)) (bank : ℕ → Bool)
    (hread : ∀ k, bank ((hooks d e source).atBit 0 k.val) = hookBit N bin perm m a s d e source k) :
    let B := bundle N bin perm m positive a
    let r := endpointRecord N bin perm m binName siteName positive a d e source
    (directHook r.wire (hooks d e source) (terminal (d,r.side))).Valid boxes bank ↔
        ∀ k : Fin (W N bin perm m a d e), let i := B.order d ⟨prefixEdge N bin perm m a d e,k⟩
          bank ((terminal (d,r.side)).atBit 0 i.val) = B.gather s (d,r.side) i := by
  intro B r
  have hw := descriptor_width N bin perm m binName e (some (d,true))
  have hslot (k : Fin (W N bin perm m a d e)) :=
    terminalPort_atBit N bin perm m binName positive a d e (terminal (d,r.side)) 0 k
  have hvalue (k : Fin (W N bin perm m a d e)) :=
    endpointRecord_gather N bin perm m binName siteName positive a d e source s k
  constructor
  · intro h k i
    exact (congrArg bank (hslot k)).symm.trans
      ((h 0 (by decide) k.val (k.isLt.trans_eq hw)).symm.trans
        ((hread k).trans (hvalue k).symm))
  · intro h copy hcopy k hk
    have hzero : copy = 0 := by omega
    subst copy
    let i : Fin (W N bin perm m a d e) := ⟨k,hk.trans_eq hw.symm⟩
    exact (hread i).trans ((hvalue i).symm.trans
      ((h i).symm.trans (congrArg bank (hslot i)).symm))


/-- Exactly the clipped rows owned by a specified terminal fix its gathered word;
the other cells' wire assignments can be chosen independently. -/
theorem directHooksOne_iff (t : Fin D × Bool) (boxes : List (List Factor)) (bank : ℕ → Bool)
    (hread : ∀ d e src, let r := endpointRecord N bin perm m binName siteName positive a d e src
      (d,r.side) = t → ∀ k, bank ((hooks d e src).atBit 0 k.val) = hookBit N bin perm m a s d e src k) :
    (∀ d e src, let r := endpointRecord N bin perm m binName siteName positive a d e src
      (d,r.side) = t → (directHook r.wire (hooks d e src) (terminal t)).Valid boxes bank) ↔
      ∀ k, bank ((terminal t).atBit 0 k.val) = (bundle N bin perm m positive a).gather s t k := by
  let B := bundle N bin perm m positive a
  obtain ⟨d,side⟩ := t
  constructor
  · intro h k
    obtain ⟨⟨z,i⟩,rfl⟩ := (B.order d).surjective k
    obtain ⟨e,rfl⟩ := prefixEdge_onto N bin perm m a d z
    have fromSide (src : Bool) (hs : (endpointRecord N bin perm m binName siteName positive a d e src).side = side) :
        bank ((terminal (d,side)).atBit 0 (B.order d ⟨prefixEdge N bin perm m a d e,i⟩).val) =
          B.gather s (d,side) (B.order d ⟨prefixEdge N bin perm m a d e,i⟩) := by
      have hpair := congrArg (Prod.mk d) hs
      have hi := hook_interval_iff N bin perm m binName siteName positive a s hooks terminal d e src boxes bank
        (hread d e src hpair)
      dsimp only at hi
      rw [hs] at hi
      exact hi.mp (h d e src hpair) i
    by_cases hs : positive e.val = side
    · exact fromSide true hs
    · have hn : (!(positive e.val)) = side := by cases he : positive e.val <;> cases side <;> simp_all
      exact fromSide false hn
  · intro h d' e src r he
    have hi := hook_interval_iff N bin perm m binName siteName positive a s hooks terminal d' e src boxes bank
      (hread d' e src he)
    dsimp only at hi
    change (directHook r.wire (hooks d' e src) (terminal (d',r.side))).Valid boxes bank ↔ _ at hi
    rw [he] at hi
    exact hi.mpr (fun _ => h _)

/-- In the assignment bank of each terminal's owning cell, the clipped-hook rows
recover the concatenated word at every public ordinal and both orientations. -/
theorem directHooksAt_iff
    (boxesAt : Fin D × Bool → List (List Factor)) (bankAt : Fin D × Bool → ℕ → Bool)
    (hread : ∀ d e source k, let r := endpointRecord N bin perm m binName siteName positive a d e source
      bankAt (d,r.side) ((hooks d e source).atBit 0 k.val) =
      hookBit N bin perm m a s d e source k) :
    (∀ d e source,
      let r := endpointRecord N bin perm m binName siteName positive a d e source
      (directHook r.wire (hooks d e source) (terminal (d,r.side))).Valid (boxesAt (d,r.side)) (bankAt (d,r.side))) ↔
      ∀ t k, bankAt t ((terminal t).atBit 0 k.val) = (bundle N bin perm m positive a).gather s t k := by
  let B := bundle N bin perm m positive a
  have one (d : Fin D) (e : Old N bin perm a d) (source : Bool) :=
    let r := endpointRecord N bin perm m binName siteName positive a d e source
    hook_interval_iff N bin perm m binName siteName positive a s hooks terminal d e source
      (boxesAt (d,r.side)) (bankAt (d,r.side)) (fun k => hread d e source k)
  constructor
  · intro h ⟨d,side⟩ k
    obtain ⟨⟨z,t⟩,rfl⟩ := (B.order d).surjective k
    obtain ⟨e,rfl⟩ := prefixEdge_onto N bin perm m a d z
    by_cases hs : positive e.val = side
    · exact hs ▸ (one d e true).mp (h d e true) t
    · have hn : (!(positive e.val)) = side := by
        cases he : positive e.val <;> cases side <;> simp_all
      exact hn ▸ (one d e false).mp (h d e false) t
  · intro h d e source
    exact (one d e source).mpr (fun _ => h _ _)

variable (boxes : List (List Factor)) (bank : ℕ → Bool)

/-- All the physical clipped-hook rows are valid exactly when the bank's gathered
terminal words agree with the bundle's true concatenation, at every public ordinal. -/
theorem directHooks_iff
    (hread : ∀ d e source k, bank ((hooks d e source).atBit 0 k.val) =
      hookBit N bin perm m a s d e source k) :
    (∀ d e source,
      let r := endpointRecord N bin perm m binName siteName positive a d e source
      (directHook r.wire (hooks d e source) (terminal (d,r.side))).Valid boxes bank) ↔
      ∀ t k, bank ((terminal t).atBit 0 k.val) = (bundle N bin perm m positive a).gather s t k :=
  directHooksAt_iff N bin perm m binName siteName positive a s hooks terminal (fun _ => boxes) (fun _ => bank) hread

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCanonicalChart
section
/-!
# Choosing canonical representatives for occupied crossing bins

The seed bin itself can be empty in the moved pack. If any selected bin
`A_j b` contains a unit segment, involutivity of its signed flip nevertheless
provides a unit representative of `b` in the same center window. The choice
therefore works at every matched slot. Unoccupied seeds can use a fixed
fallback point and unit direction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Epoch Crossing Set
open scoped Classical

variable {D : ℕ}

/-- A public seed's actual signed endpoint, with the negative port denoted by `true`. -/
noncomputable def endpoint (c : HyperbolicHost (Cube D)) (v : Direction D ℂ) (s : ℝ) (neg : Bool) :=
  shiftTo c (productLine (if neg then -v else v) s)

/-- Finite relative tests and canonical seed sites at one scale and speed class. -/
structure BinChart (D : ℕ) (window : Set (HyperbolicHost (Cube D))) (s η : ℝ) where
  /-- Number of relative bin names. -/
  bins : ℕ
  /-- Actual bin test, evaluated on a center and its whole product direction. -/
  code : HyperbolicHost (Cube D) × Direction D ℂ → Fin bins
  /-- Direction action on the finite names. -/
  perm : Fin D → Equiv.Perm (Fin bins)
  /-- This code transforms under the actual signed axis maps. -/
  equivariant : ∀ j c v, code (c,signedFlip j v) = perm j (code (c,v))
  /-- Chosen center for every seed. -/
  center : Fin bins → HyperbolicHost (Cube D)
  /-- Chosen unit direction giving all the perpendicular axes at once. -/
  vector : Fin bins → Direction D ℂ
  /-- Each chosen direction has unit norm. -/
  unit : ∀ b, ‖vector b‖ = 1
  /-- Each slot in a matched direction has the correct signed terminal tolerance. -/
  close : ∀ b j, ∀ c ∈ window, ∀ v : Direction D ℂ, ‖v‖ = 1 → code (c,v) = perm j b →
    ∀ sign, dist (endpoint c v s sign) (endpoint (center b) (signedFlip j (vector b)) s sign) ≤ η*s

/-- The physical Euclidean gadget is embedded along the perpendicular signed-flip axes. -/
noncomputable def BinChart.seed {window : Set (HyperbolicHost (Cube D))} {s η : ℝ}
    (C : BinChart D window s η) (b : Fin C.bins) : SeedChart (Cube D) D :=
  ⟨s,crossingAxes (C.vector b) (C.unit b),C.center b⟩

/-- The terminal positions of the actual gadget are the two signed geodesic endpoints. -/
theorem BinChart.terminal_eq {window : Set (HyperbolicHost (Cube D))} {s η : ℝ}
    (C : BinChart D window s η) (b : Fin C.bins) (j : Fin D) (neg : Bool) :
    (C.seed b).atTerminal (j,neg) = endpoint (C.center b) (signedFlip j (C.vector b)) s neg := by
  cases neg <;> simp [SeedChart.atTerminal,BinChart.seed,antipodalPosition,endpoint,crossingAxes_axis]

/-- Canonical representatives exist at every sufficiently short scale, with the
Haar-null frontier and invariant masses of the same tests used in the motion law. -/
theorem exists_binChart_subset {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Ioc (0:ℝ) h, ∀ (position : MeasureTheory.Measure (HyperbolicHost (Cube D)))
      [MeasureTheory.SFinite position] (speed : Cube D → ℝ)
      (window : Set (HyperbolicHost (Cube D))), IsCompact window →
      ∀ (allowed : Set (HyperbolicHost (Cube D))), allowed ⊆ window →
      ∀ (c₀ : HyperbolicHost (Cube D)) (u₀ : Direction D ℂ), ‖u₀‖ = 1 →
      ∃ C : BinChart D allowed s η,
        (∀ b, C.center b ∈ allowed ∨ C.center b = c₀) ∧
        (∀ b, MeasurableSet (C.code ⁻¹' {b}) ∧
          configurationLaw position speed (frontier (C.code ⁻¹' {b})) = 0) ∧
        (∀ j b, configurationLaw position speed (C.code ⁻¹' {C.perm j b}) =
          configurationLaw position speed (C.code ⁻¹' {b})) := by
  obtain ⟨h,hh,hbins⟩ := canonical_crossing_bins (D := D) hη
  refine ⟨h,hh,?_⟩
  intro s hs pos inst speed window hwin allowed hal c₀ u₀ hu₀
  obtain ⟨n,code,A,ha,hnull,hinv,_,hnear⟩ := hbins s hs pos speed hwin
  let good (b : Fin n) (x : HyperbolicHost (Cube D) × Direction D ℂ) :=
    x.1 ∈ allowed ∧ ‖x.2‖ = 1 ∧ code x = b
  let rep (b : Fin n) := if H : ∃ x, good b x then H.choose else (c₀,u₀)
  have hrs (b : Fin n) (H : ∃ x, good b x) : good b (rep b) := by simpa only [rep,dite_eq_left H] using H.choose_spec
  have hu (b : Fin n) : ‖(rep b).2‖ = 1 := by
    by_cases H : ∃ x, good b x
    · exact (hrs b H).2.1
    · simpa only [rep,dite_eq_right H] using hu₀
  refine ⟨⟨n,code,A,ha,fun b => (rep b).1,fun b => (rep b).2,hu,?_⟩,?_,hnull,hinv⟩
  swap
  · intro b
    by_cases H : ∃ x, good b x
    · exact Or.inl (hrs b H).1
    · exact Or.inr (by simp only [rep,dite_eq_right H])
  intro b j c hc v hv hcode sign
  have hx : code (c,signedFlip j v) = b := by
    apply (A j).injective
    rw [← ha, signedFlip_involutive]
    exact hcode
  have hr := hrs b ⟨(c,signedFlip j v),hc,(signedFlip_orthonormal v hv).1 j,hx⟩
  have hsame : code (c,v) = code ((rep b).1,signedFlip j (rep b).2) := by rw [ha,hr.2.2,hcode]
  have hterminal := hnear c (hal hc) (rep b).1 (hal hr.1) v (signedFlip j (rep b).2) hv.le
    ((signedFlip_orthonormal _ (hu b)).1 j).le hsame (!sign)
  cases sign <;> exact hterminal

/-- Canonical charts for the full compact center window. -/
theorem exists_binChart {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Ioc (0:ℝ) h, ∀ (position : MeasureTheory.Measure (HyperbolicHost (Cube D)))
      [MeasureTheory.SFinite position] (speed : Cube D → ℝ)
      (window : Set (HyperbolicHost (Cube D))), IsCompact window →
      ∀ (u₀ : Direction D ℂ), ‖u₀‖ = 1 →
      ∃ C : BinChart D window s η,
        (∀ b, MeasurableSet (C.code ⁻¹' {b}) ∧
          configurationLaw position speed (frontier (C.code ⁻¹' {b})) = 0) ∧
        (∀ j b, configurationLaw position speed (C.code ⁻¹' {C.perm j b}) =
          configurationLaw position speed (C.code ⁻¹' {b})) := by
  obtain ⟨h,hh,hbin⟩ := exists_binChart_subset (D := D) hη
  refine ⟨h,hh,?_⟩
  intro s hs pos inst speed window hwin u₀ hu₀
  obtain ⟨C,_,hreg,hinv⟩ := hbin s hs pos speed window hwin window Subset.rfl
    (WithLp.toLp 2 (fun _ => UpperHalfPlane.I)) u₀ hu₀
  exact ⟨C,hreg,hinv⟩

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateRepresentation
section
/-!
# Ordinary finite-alphabet multitapes in the private stack interpreter

All bit tracks of a tape share its head movement. Every finite alphabet admits
a fixed-width encoding whose blank is all zero. The width and number of tapes
are constants of a private routine, independent of its input and clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTape

variable {Q Γ : Type*} {m g d : ℕ}

/-- Finite-width symbol encoding with the correct implicit symbol past either end. -/
structure Alphabet (Γ : Type*) (g : ℕ) where
  /-- Blank symbol beyond the visited cells. -/
  blank : Γ
  /-- Injective fixed-width representation. -/
  bits : Γ ↪ (Fin g → Bool)
  /-- Empty bit stacks give the native blank symbol. -/
  blank_bits : bits blank = fun _ => false

/-- A one-hot track encoding with the blank assigned the all-zero word. -/
noncomputable def Alphabet.ofFintype [Fintype Γ] (blank : Γ) : Alphabet Γ (Fintype.card Γ) := by
  classical
  let e := Fintype.equivFin Γ
  let f (x : Γ) (i : Fin (Fintype.card Γ)) := decide (x ≠ blank ∧ e x = i)
  refine ⟨blank, ⟨f, ?_⟩, ?_⟩
  · intro x y h
    by_contra hxy
    by_cases hx : x = blank
    · have hy : y ≠ blank := by rintro rfl; exact hxy hx
      have h' := congrFun h (e y)
      simp [f, hx, hy] at h'
    · have h' := congrFun h (e x)
      have hyx : e y ≠ e x := fun he => hxy (e.injective he).symm
      simp [f, hx, hyx] at h'
  · funext i; simp [f]

/-- Decode a symbol in the fixed control, treating an unused bit pattern as blank. -/
noncomputable def Alphabet.read (a : Alphabet Γ g) (b : Fin g → Bool) : Γ :=
  open Classical in if h : ∃ x, a.bits x = b then h.choose else a.blank

/-- The decoded head of an encoded tape has exactly the original symbol. -/
theorem Alphabet.read_bits (a : Alphabet Γ g) (x : Γ) : a.read (a.bits x) = x := by
  unfold Alphabet.read
  split
  · rename_i h; exact a.bits.injective h.choose_spec
  · rename_i h; exact (h ⟨x, rfl⟩).elim

/-- Ordinary two-sided tape with an arbitrary symbol type. -/
structure SymbolTape (Γ : Type*) where
  /-- Nearest left neighbor first. -/
  left : List Γ
  /-- The scanned symbol. -/
  head : Γ
  /-- Nearest right neighbor first. -/
  right : List Γ

/-- Simultaneous write and stay/left/right transition at a native tape. -/
def SymbolTape.move (t : SymbolTape Γ) (blank write : Γ) : Option Bool → SymbolTape Γ
  | none => { t with head := write }
  | some false => ⟨t.left.tail, t.left.head?.getD blank, write :: t.right⟩
  | some true => ⟨write :: t.left, t.right.head?.getD blank, t.right.tail⟩

/-- One bit plane of a symbol tape. -/
def SymbolTape.track (t : SymbolTape Γ) (a : Alphabet Γ g) (j : Fin g) : Track :=
  ⟨t.left.map (fun x => a.bits x j), a.bits t.head j, t.right.map (fun x => a.bits x j)⟩

/-- Each synchronized bit-track move implements the exact symbol-tape move, including
when the first step enters previously unvisited blank cells. -/
theorem SymbolTape.track_move (t : SymbolTape Γ) (a : Alphabet Γ g) (j : Fin g)
    (write : Γ) (dir : Option Bool) :
    (t.move a.blank write dir).track a j = (t.track a j).move (a.bits write j) dir := by
  rcases t with ⟨l, x, r⟩
  cases dir with
  | none => rfl
  | some dir =>
    cases dir <;> cases l <;> cases r <;> simp [SymbolTape.move, SymbolTape.track, Track.move, a.blank_bits]

/-- A finite native transition on `m` symbol tapes. -/
structure TapeCommand (Q Γ : Type*) (m : ℕ) where
  /-- Next machine state. -/
  next : Q
  /-- Symbols written in parallel. -/
  write : Fin m → Γ
  /-- Directions assigned to the tapes. -/
  direction : Fin m → Option Bool

/-- One native simultaneous multitape step. -/
def TapeCommand.apply (cmd : TapeCommand Q Γ m) (blank : Γ) (ts : Fin m → SymbolTape Γ) :
    Fin m → SymbolTape Γ := fun i => (ts i).move blank (cmd.write i) (cmd.direction i)

/-- Synchronize all bit tracks of each tape while writing its new symbol. -/
def TapeCommand.tracks (c : TapeCommand Q Γ m) (a : Alphabet Γ g) : Command Q (m*g) :=
  ⟨c.next, fun j => a.bits (c.write (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2,
    fun j => c.direction (finProdFinEquiv.symm j).1⟩

/-- Flatten tape and bit coordinates into the interpreter's fixed finite track set. -/
def tracks (a : Alphabet Γ g) (ts : Fin m → SymbolTape Γ) : Fin (m*g) → Track :=
  fun j => (ts (finProdFinEquiv.symm j).1).track a (finProdFinEquiv.symm j).2

/-- Applying the compiled parallel movement commutes with encoding. -/
theorem tracks_apply (a : Alphabet Γ g) (c : TapeCommand Q Γ m) (ts : Fin m → SymbolTape Γ) :
    (c.tracks a).apply (tracks a ts) = tracks a (c.apply a.blank ts) := by
  funext j
  exact (SymbolTape.track_move ..).symm

/-- Native table choices on the entire tuple of scanned symbols. -/
inductive TapeChoice (Q Γ : Type*) (m : ℕ) where
  | halt (accept negative : Bool)
  | one (cmd : TapeCommand Q Γ m)
  | two (low high : TapeCommand Q Γ m)

/-- Fixed finite-state, finite-alphabet multitape transition table. -/
abbrev TapeTable (Q Γ : Type*) (m : ℕ) := Q → (Fin m → Γ) → TapeChoice Q Γ m

/-- The table after compiling symbols into fixed bit tracks. -/
noncomputable def trackTable (a : Alphabet Γ g) (P : TapeTable Q Γ m) : Table Q (m*g) := fun q h =>
  match P q (fun i => a.read (fun j => h (finProdFinEquiv (i,j)))) with
  | .halt accept sign => .halt accept sign
  | .one c => .one (c.tracks a)
  | .two l r => .two (l.tracks a) (r.tracks a)

/-- Signed multiplicity of the finite-alphabet native paths. -/
def tapePaths (P : TapeTable Q Γ m) (blank : Γ) : ℕ → Q → (Fin m → SymbolTape Γ) → ℤ
  | 0, _, _ => 0
  | t+1, q, ts => match P q (fun i => (ts i).head) with
    | .halt accept sign => TeamTape.haltWeight accept sign
    | .one c => tapePaths P blank t c.next (c.apply blank ts)
    | .two l r => tapePaths P blank t l.next (l.apply blank ts) +
        tapePaths P blank t r.next (r.apply blank ts)

/-- The bit-track simulation preserves every signed accepting multiplicity and its clock. -/
theorem track_paths (a : Alphabet Γ g) (P : TapeTable Q Γ m) (fuel : ℕ)
    (q : Q) (ts : Fin m → SymbolTape Γ) :
    paths (trackTable a P) fuel q (tracks a ts) = tapePaths P a.blank fuel q ts := by
  induction fuel generalizing q ts with
  | zero => rfl
  | succ n ih =>
    have he : (fun i : Fin m => a.read (fun j => heads (tracks a ts) (finProdFinEquiv (i,j)))) =
        (fun i => (ts i).head) := by
      funext i
      simpa only [heads, tracks, Equiv.symm_apply_apply, SymbolTape.track] using a.read_bits (ts i).head
    rw [paths, tapePaths]
    unfold trackTable
    rw [he]
    cases P q (fun i => (ts i).head) with
    | halt => rfl
    | one c =>
      change paths (trackTable a P) n c.next ((c.tracks a).apply (tracks a ts)) = _
      rw [tracks_apply, ih]
    | two l r =>
      change paths (trackTable a P) n l.next ((l.tracks a).apply (tracks a ts)) +
        paths (trackTable a P) n r.next ((r.tracks a).apply (tracks a ts)) = _
      rw [tracks_apply, tracks_apply, ih, ih]

/-- Arbitrary binary input is placed on the selected tape, with its first cell scanned.
All other tapes start blank. -/
def input (blank : Γ) (digit : Bool → Γ) (inputTape : Fin m) (bs : List Bool) : Fin m → SymbolTape Γ :=
  fun i => if i = inputTape then ⟨[], (bs.map digit).head?.getD blank, (bs.map digit).tail⟩
    else ⟨[], blank, []⟩

/-- Total number of occupied unbounded bit-stack cells. -/
def cells (t : Fin d → Track) : ℕ := ∑ j, ((t j).left.length + (t j).right.length)

/-- The total length of all private bit stacks is exactly the occupied-cell count. -/
theorem bank_cells (t : Fin d → Track) : (∑ i : Port d, (bank t i).length) = cells t := by
  rw [Fintype.sum_prod_type]
  simp [cells, bank, Nat.add_comm]

/-- One native transition adds at most one occupied cell on each track. -/
theorem cells_apply_le (c : Command Q d) (t : Fin d → Track) : cells (c.apply t) ≤ cells t + d := by
  calc
    _ ≤ ∑ j, (((t j).left.length + (t j).right.length) + 1) := by
      apply Finset.sum_le_sum
      intro j _
      cases h : c.direction j with
      | none => simp [Command.apply, h, Track.move]
      | some dir =>
        cases dir <;> simp [Command.apply, h, Track.move] <;> omega
    _ = _ := by simp [cells, Finset.sum_add_distrib]

/-- The binary input occupies at most its length times the fixed symbol width. -/
theorem input_cells_le (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool) :
    cells (tracks a (input a.blank digit i bs)) ≤ bs.length * g := by
  unfold cells tracks
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun z : Fin m × Fin g =>
    ((input a.blank digit i bs z.1).track a z.2).left.length +
      ((input a.blank digit i bs z.1).track a z.2).right.length) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ j : Fin m, ∑ _ : Fin g, if j = i then bs.length else 0 := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      by_cases he : j = i <;> simp [input, SymbolTape.track, he]
    _ = _ := by simp [Nat.mul_comm]

end TeamPrivateTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateInput
section
/-! # Loading a binary string onto the input tape of a private machine

The first pop supplies the scanned symbol. The loader reverses the remaining bits onto
scratch, then pops them in reverse order and pushes each digit onto the input tape's right
bit stacks. The two passes restore the original order and empty the scratch stack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateInput

open VPVNP.RAMTape TeamPrivateTape

variable {g m : ℕ} {Γ R : Type*}

/-- Ports touched by the input loader. Each lane is one right-neighbor stack. -/
inductive Port (g : ℕ)
  /-- Unconsumed binary input, first bit at the top. -/
  | raw
  /-- Holds the reversed tail while the loader fills the output lanes. -/
  | scratch
  /-- Right-neighbor bits of one symbol track of the selected input tape. -/
  | lane (j : Fin g)
  deriving DecidableEq, Fintype

/-- The first digit, the digit being distributed, and the bounded lane cursor are finite. -/
inductive State (g : ℕ)
  /-- Pop the initial scanned digit, including the empty-input case. -/
  | start
  /-- Read the next bit of the tail. -/
  | reverse (head : Option Bool)
  /-- Save one tail bit on the reversal stack. -/
  | stash (head : Option Bool) (b : Bool)
  /-- Read the next bit from the reversed tail. -/
  | take (head : Option Bool)
  /-- Push the encoded digit onto the remaining symbol tracks. -/
  | spread (head : Option Bool) (b : Bool) (j : Fin (g+1))
  /-- Return the original first digit to the simulator. -/
  | done (head : Option Bool)
  deriving Fintype

/-- Fixed elementary instructions for any binary-to-symbol encoding. -/
def code (enc : Bool → Fin g → Bool) : StackCode (Port g) (State g)
  | .start => .pop .raw .reverse
  | .reverse h => .pop .raw fun b => b.elim (.take h) (.stash h)
  | .stash h b => .push .scratch b (.reverse h)
  | .take h => .pop .scratch fun b => b.elim (.done h) (fun x => .spread h x 0)
  | .spread h b j => if hj : j.val < g then
      .push (.lane ⟨j.val, hj⟩) (enc b ⟨j.val, hj⟩) (.spread h b (⟨j.val, hj⟩ : Fin g).succ)
    else .goto (.take h)
  | .done _ => .halt false

/-- Raw stack, reversal scratch, and the right neighbors in each bit plane. -/
def store (raw scratch : List Bool) (lanes : Fin g → List Bool) : Stacks (Port g)
  | .raw => raw
  | .scratch => scratch
  | .lane j => lanes j

private theorem setRaw (x y : List Bool) (z : Fin g → List Bool) (w : List Bool) :
    Function.update (store x y z) .raw w = store w y z := by
  funext j; cases j <;> simp [store]

private theorem setScratch (x y : List Bool) (z : Fin g → List Bool) (w : List Bool) :
    Function.update (store x y z) .scratch w = store x w z := by
  funext j; cases j <;> simp [store]

private theorem setLane (x y : List Bool) (z : Fin g → List Bool) (i : Fin g) (w : List Bool) :
    Function.update (store x y z) (.lane i) w = store x y (Function.update z i w) := by
  funext j
  cases j with
  | raw | scratch => simp [store]
  | lane j => by_cases he : j = i <;> simp [store, he]

variable (enc : Bool → Fin g → Bool) (h : Option Bool)

private theorem reverse_run (xs acc : List Bool) (z : Fin g → List Bool) :
    StackRuns (code enc) (2*xs.length+1) (.reverse h) (store xs acc z)
      (.take h) (store [] (xs.reverse ++ acc) z) := by
  induction xs generalizing acc with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_nil, Option.elim_none, List.tail_nil, List.reverse_nil,
      List.nil_append, setRaw]
    exact .nil ..
  | cons b xs ih =>
    rw [List.length_cons, Nat.mul_succ, show 2*xs.length+2+1 = (2*xs.length+1)+1+1 by omega]
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_cons, Option.elim_some, List.tail_cons, setRaw]
    refine .cons (.push rfl) ?_
    simpa only [store, setScratch, List.reverse_cons, List.append_assoc, List.singleton_append]
      using ih (b :: acc)

private def filledLanes (b : Bool) (z : Fin g → List Bool) (n : ℕ) (j : Fin g) : List Bool :=
  if j.val < n then enc b j :: z j else z j

private theorem spread_run (b : Bool) (scratch : List Bool) (z : Fin g → List Bool)
    (n : ℕ) (i : Fin (g+1)) (hn : i.val + n = g) :
    StackRuns (code enc) (n+1) (.spread h b i) (store [] scratch (filledLanes enc b z i.val))
      (.take h) (store [] scratch (fun j => enc b j :: z j)) := by
  induction n generalizing i with
  | zero =>
    have hi : i.val = g := by omega
    have hz : filledLanes enc b z i.val = fun j => enc b j :: z j := by
      funext j; simp [filledLanes, hi, j.isLt]
    rw [hz]
    exact .cons (.goto (by simp [code, hi])) (.nil ..)
  | succ n ih =>
    let j : Fin g := ⟨i.val, by omega⟩
    have hc : code enc (.spread h b i) = .push (.lane j) (enc b j) (.spread h b j.succ) := by
      simp [code, j.isLt, j]
    have hz : Function.update (filledLanes enc b z i.val) j (enc b j :: filledLanes enc b z i.val j) =
        filledLanes enc b z j.succ.val := by
      funext l
      by_cases hl : l = j
      · subst l; simp [filledLanes, j]
      · have hd : l.val ≠ i.val := fun he => hl (Fin.ext he)
        have he : l.val < i.val+1 ↔ l.val < i.val := by omega
        simp [filledLanes, hl, j, he]
    refine .cons (.push hc) ?_
    rw [setLane]
    simp only [store]
    rw [hz]
    exact ih j.succ (by dsimp [j]; omega)

private theorem take_run (xs : List Bool) (z : Fin g → List Bool) :
    StackRuns (code enc) ((g+2)*xs.length+1) (.take h) (store [] xs z)
      (.done h) (store [] [] (fun j => (xs.map (fun b => enc b j)).reverse ++ z j)) := by
  induction xs generalizing z with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_nil, List.tail_nil, Option.elim_none, setScratch,
      List.map_nil, List.reverse_nil, List.nil_append]
    exact .nil ..
  | cons b xs ih =>
    have hs := spread_run enc h b xs z g 0 (by simp)
    have hz : filledLanes enc b z 0 = z := by funext j; simp [filledLanes]
    rw [Fin.val_zero, hz] at hs
    have hr := hs.trans (ih (fun j => enc b j :: z j))
    rw [List.length_cons, Nat.mul_succ, show (g+2)*xs.length+(g+2)+1 =
      (g+1 + ((g+2)*xs.length+1))+1 by omega]
    refine .cons (.pop rfl) ?_
    simpa only [store, List.head?_cons, List.tail_cons, Option.elim_some, setScratch,
      List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using hr

/-- Exact loading time, valid also for an empty input or zero symbol tracks. -/
def steps (g : ℕ) (bs : List Bool) : ℕ := (g+4)*bs.tail.length+3

/-- The first bit is retained in control and all remaining bits occur in their original order
in every lane. Both unbounded auxiliary stacks are empty on return. -/
theorem runs (bs : List Bool) :
    StackRuns (code enc) (steps g bs) .start (store bs [] (fun _ => []))
      (.done bs.head?) (store [] [] (fun j => bs.tail.map (fun b => enc b j))) := by
  have r := reverse_run enc bs.head? bs.tail [] (fun _ => [])
  have t := take_run enc bs.head? bs.tail.reverse (fun _ => [])
  simp only [List.append_nil, List.length_reverse, List.map_reverse, List.reverse_reverse] at r t
  have he : steps g bs = ((2*bs.tail.length+1)+((g+2)*bs.tail.length+1))+1 := by
    unfold steps; ring
  rw [he]
  refine .cons (.pop rfl) ?_
  simpa only [store, setRaw] using r.trans t

/-- Raw and scratch stacks alongside the full bank of native tape bit tracks. -/
abbrev NativePort (m g : ℕ) := Bool ⊕ TeamPrivateTape.Port (m*g)

/-- Install the loader's output lanes as the selected tape's right-neighbor stacks. -/
def ports (i : Fin m) : Port g → NativePort m g
  | .raw => .inl false
  | .scratch => .inl true
  | .lane j => .inr (finProdFinEquiv (i,j), true)

/-- Every stack used by the loader has a distinct physical port. -/
theorem ports_injective (i : Fin m) : Function.Injective (ports (g := g) i) := by
  intro p q h
  cases p <;> cases q <;> simp_all [ports]

/-- Before loading, only the raw binary input port is occupied. -/
def initial (bs : List Bool) : Stacks (NativePort m g) :=
  Sum.elim (fun b => if b then [] else bs) (fun _ => [])

/-- The native simulator sees its prescribed tape bank, with both loader auxiliaries empty. -/
def loaded (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool) :
    Stacks (NativePort m g) := Sum.elim (fun _ => []) (bank (tracks a (input a.blank digit i bs)))

/-- Fixed lookup of the initial scanned bits from the first pop of the input stack. -/
def headBits (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (b : Option Bool) :
    Fin (m*g) → Bool := fun j =>
  let p := finProdFinEquiv.symm j
  if p.1 = i then a.bits ((b.map digit).getD a.blank) p.2 else false

/-- Initial head bits agree with the native tape input, including its empty case. -/
theorem headBits_eq (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool) :
    headBits a digit i bs.head? = heads (tracks a (input a.blank digit i bs)) := by
  funext j
  obtain ⟨⟨t, k⟩, rfl⟩ := finProdFinEquiv.surjective j
  by_cases he : t = i <;>
    simp [headBits, heads, tracks, input, SymbolTape.track, he, a.blank_bits, List.head?_map]

/-- Replace the return for each possible first pop by the caller's simulator entry for
the corresponding native tuple of scanned bits. -/
def withHead (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (label : State g → R)
    (entry : (Fin (m*g) → Bool) → R) : State g → R
  | .done h => entry (headBits a digit i h)
  | q => label q

theorem loaded_at (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool)
    (j : Port g) :
    loaded a digit i bs (ports i j) =
      store [] [] (fun k => bs.tail.map (fun b => a.bits (digit b) k)) j := by
  cases j with
  | raw | scratch => rfl
  | lane k =>
    cases bs <;> simp [loaded, ports, store, bank, tracks, input, SymbolTape.track, List.map_map,
      Function.comp_def]

theorem loaded_outside (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool)
    (p : NativePort m g) (hp : ∀ j, ports i j ≠ p) :
    loaded a digit i bs p = initial bs p := by
  rcases p with (b | ⟨k, side⟩)
  · cases b
    · exact (hp .raw rfl).elim
    · rfl
  · obtain ⟨⟨t, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    by_cases ht : t = i
    · subst t
      cases side
      · simp [loaded, initial, bank, tracks, input, SymbolTape.track]
      · exact (hp (.lane j) rfl).elim
    · cases side <;> simp [loaded, initial, bank, tracks, input, SymbolTape.track, ht]

/-- Link the loader to an arbitrary native simulator entry. On every raw binary string its
deterministic run prepares exactly the native input tapes and scanned bits in linear time. -/
theorem native_runs (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool)
    (target : StackCode (NativePort m g) R) (label : State g → R)
    (entry : (Fin (m*g) → Bool) → R)
    (rows : ∀ q, ((code (fun b => a.bits (digit b))) q).returns = false →
      target (withHead a digit i label entry q) =
        ((code (fun b => a.bits (digit b))) q).rename (ports i) (withHead a digit i label entry)) :
    StackRuns target (steps g bs) (label .start) (initial bs)
      (entry (heads (tracks a (input a.blank digit i bs)))) (loaded a digit i bs) := by
  have r := (runs (fun b => a.bits (digit b)) bs).lift (ports i) (ports_injective i)
    (withHead a digit i label entry) (initial bs) rows
  have hin (p : Port g) : initial bs (ports i p) = store bs [] (fun _ => []) p := by
    cases p <;> rfl
  rw [installStacks_eq (ports_injective i) _ _ hin, installStacks_frame (ports_injective i)
    (loaded_at a digit i bs) (loaded_outside a digit i bs)] at r
  simpa only [withHead, headBits_eq] using r

end TeamPrivateInput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateFragment
section
/-!
# Linking a private multitape call to the processor validator

The outer finite control designates a continuation for each of the three returned
weights. A native branch uses exactly one bit on its choice tape. Movement of
the bit planes and cleanup of every private work stack are deterministic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateFragment

open VPVNP.RAMTape TeamPrivateTape

variable {K R : Type} {Q : Type*} {d : ℕ}

/-- A path with its exact list of binary choices. Its natural index counts continuing
transitions, and the result records the sign on the terminal (or zero on rejection). -/
inductive Run (P : Table Q d) : ℕ → Q → (Fin d → Track) → List Bool → Option Bool →
    (Fin d → Track) → Prop
  | stop {q t accept neg} (h : P q (heads t) = .halt accept neg) :
    Run P 0 q t [] (if accept then some neg else none) t
  | one {q t c n bs out u} (h : P q (heads t) = .one c) (rest : Run P n c.next (c.apply t) bs out u) :
    Run P (n+1) q t bs out u
  | two {q t l r n bs out u} (b : Bool) (h : P q (heads t) = .two l r)
    (rest : let c := if b then r else l; Run P n c.next (c.apply t) bs out u) :
    Run P (n+1) q t (b :: bs) out u

/-- Space along a native path grows by at most one cell per track per transition. -/
theorem Run.cells_le {P : Table Q d} {n q t bs out u} (run : Run P n q t bs out u) :
    cells u ≤ cells t + n * d := by
  induction run with
  | stop => simp
  | @one q t c n bs out u _ _ ih =>
    have := cells_apply_le c t
    exact ih.trans (by rw [Nat.succ_mul]; omega)
  | @two q t l r n bs out u b _ _ ih =>
    have := cells_apply_le (if b then r else l) t
    exact ih.trans (by rw [Nat.succ_mul]; omega)

/-- An auxiliary deterministic replay of a stack code on a supplied list of choice bits.
Ordinary instructions preserve the entire list and a binary row consumes its head. -/
def replay (C : StackCode K R) : StackCode K (R × List Bool)
  | (q, bs) => match C q with
    | .choose l r => match bs with
      | [] => .halt false
      | b :: tail => .goto ((if b then r else l), tail)
    | op => op.rename id (fun q' => (q', bs))

/-- Lifting a deterministic stack segment to replay leaves all choice bits untouched. -/
theorem replay_segment [DecidableEq K] {C : StackCode K R} {n q s q' s'}
    (run : StackRuns C n q s q' s') (bs : List Bool) :
    StackRuns (replay C) n (q, bs) s (q', bs) s' := by
  induction run with
  | nil => exact .nil ..
  | cons step _ ih =>
    cases step with
    | push h => exact .cons (.push (by simp [replay, h])) ih
    | @pop k f h => exact .cons (.pop (k := k) (f := fun b => (f b, bs)) (by simp [replay, h, Function.comp_def])) ih
    | goto h => exact .cons (.goto (by simp [replay, h])) ih

/-- Named fragment labels, including separate cleanup controls for the three possible returns. -/
abbrev Label (Q : Type*) (d : ℕ) := State Q d ⊕ (Option Bool × (TeamPrivateCleanup.all (Port d)).State)

/-- Install the private code at caller labels. Every halt first jumps into cleanup and
resumes at the caller's continuation for that sign. -/
noncomputable def rows (P : Table Q d) (ports : Port d → K) (label : Label Q d → R)
    (resume : Option Bool → R) : Label Q d → StackOp K R
  | .inl q => match code P q with
    | .halt accept => .goto (label (.inr (if accept then some (negative P q) else none,
        (TeamPrivateCleanup.all (Port d)).body.entry)))
    | op => op.rename ports (label ∘ Sum.inl)
  | .inr (out, z) => ((TeamPrivateCleanup.all (Port d)).body.code z).rename ports
      (fun next => next.elim (resume out) (fun z' => label (.inr (out, z'))))

/-- Entry label of the installed routine with the prescribed initial scanned symbols. -/
def entry (label : Label Q d → R) (start : Q) (t : Fin d → Track) : R :=
  label (.inl (.ready start (heads t)))

private theorem install_twice (ports : Port d → K) (hp : Function.Injective ports)
    (base : Stacks K) (s u : Stacks (Port d)) :
    installStacks ports (installStacks ports base s) u = installStacks ports base u := by
  funext k
  by_cases hk : ∃ j, ports j = k
  · obtain ⟨j, rfl⟩ := hk; simp [installStacks_at hp]
  · simp [installStacks_outside (hl := not_exists.mp hk)]

private theorem linked_sweep [DecidableEq K] (P : Table Q d) (ports : Port d → K)
    (hp : Function.Injective ports) (label : Label Q d → R) (resume : Option Bool → R)
    (C : StackCode K R) (hr : ∀ z, C (label z) = rows P ports label resume z)
    (base : Stacks K) (c : Command Q d) (t : Fin d → Track) (bits : List Bool) :
    StackRuns (replay C) (2*d+1) (label (.inl (.sweep c 0 (heads t))), bits)
      (installStacks ports base (bank t)) (entry label c.next (c.apply t), bits)
      (installStacks ports base (bank (c.apply t))) := by
  apply replay_segment
  apply (sweep_run P c t).lift ports hp (label ∘ Sum.inl) base
  intro u hu
  rw [Function.comp_apply, hr]
  cases h : code P u <;> simp_all [rows]

/-- Replay of an actual native path enters the specified sign continuation with its exact
choices consumed, all private bit stacks empty, and every caller stack outside the bank
preserved. The exact cost includes clearing all occupied cells and checking each empty port. -/
theorem run_linked [DecidableEq K] {P : Table Q d} {n q t bs out u} (native : Run P n q t bs out u)
    (ports : Port d → K) (hp : Function.Injective ports) (label : Label Q d → R)
    (resume : Option Bool → R) (C : StackCode K R) (hr : ∀ z, C (label z) = rows P ports label resume z)
    (base : Stacks K) (suffix : List Bool) :
    StackRuns (replay C) (n * (2*d+2) + 1 + TeamPrivateCleanup.steps (bank u))
      (entry label q t, bs ++ suffix) (installStacks ports base (bank t))
      (resume out, suffix) (installStacks ports base (fun _ => [])) := by
  induction native with
  | @stop q t accept neg h =>
    let out := if accept then some neg else none
    have hc := TeamPrivateCleanup.all_linked C ports hp (fun z => label (.inr (out,z))) (resume out)
      (installStacks ports base (bank t)) (fun z => hr (.inr (out,z)))
    have hb : installStacks ports base (bank t) ∘ ports = bank t := funext (fun j => installStacks_at hp base (bank t) j)
    rw [hb, install_twice ports hp] at hc
    have he : C (entry label q t) =
        .goto (label (.inr (out, (TeamPrivateCleanup.all (Port d)).body.entry))) := by
      rw [entry, hr]; simp [rows, TeamPrivateTape.code, h, negative, out]
    simpa only [Nat.zero_mul, Nat.zero_add, Nat.add_comm 1, List.nil_append] using
      (StackRuns.cons (StackStep.goto (by simp [replay, he])) (replay_segment hc suffix))
  | @one q t c n bs out u h _ ih =>
    have he : C (entry label q t) = .goto (label (.inl (.sweep c 0 (heads t)))) := by
      rw [entry, hr]; simp [rows, TeamPrivateTape.code, h]
    have sweep := linked_sweep P ports hp label resume C hr base c t (bs ++ suffix)
    rw [show (n+1)*(2*d+2) + 1 + TeamPrivateCleanup.steps (bank u) =
      ((2*d+1) + (n*(2*d+2)+1+TeamPrivateCleanup.steps (bank u))) + 1 by ring]
    exact .cons (.goto (by simp [replay, he])) (sweep.trans ih)
  | @two q t l r n bs out u b h _ ih =>
    have he : C (entry label q t) = .choose (label (.inl (.sweep l 0 (heads t))))
        (label (.inl (.sweep r 0 (heads t)))) := by rw [entry, hr]; simp [rows, TeamPrivateTape.code, h]
    have sweep := linked_sweep P ports hp label resume C hr base (if b then r else l) t (bs ++ suffix)
    rw [show (n+1)*(2*d+2) + 1 + TeamPrivateCleanup.steps (bank u) =
      ((2*d+1) + (n*(2*d+2)+1+TeamPrivateCleanup.steps (bank u))) + 1 by ring]
    exact .cons (.goto (by cases b <;> simp [replay, he])) (sweep.trans ih)

/-- The total elementary time, including cleanup, is linear in the private input space
and native transition bound for fixed track count. -/
theorem run_cost_le {P : Table Q d} {n q t bs out u} (native : Run P n q t bs out u) :
    n * (2*d+2) + 1 + TeamPrivateCleanup.steps (bank u) ≤
      n * (3*d+2) + cells t + 2*d + 2 := by
  have h := native.cells_le
  rw [TeamPrivateCleanup.steps, bank_cells, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  calc
    _ ≤ n*(2*d+2)+1 + (cells t + n*d + d*2 + 1) := by omega
    _ = _ := by ring

end TeamPrivateFragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateCall
section
/-!
# Private tape calls in the signed team RAM

A private routine receives the concatenation of the fixed-width binary words it
read. At a signed halt it returns its weight to the outer RAM. The exact list
of branch choices is passed only to that routine.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCall

open TeamPrivateTape TeamPrivateFragment VPVNP.RAMTape
open VPVNP.BurstRAM (Word)

variable {Q Γ S : Type*} {w m g d : ℕ}

/-- Replay an exact private choice tape for at most `fuel` native steps, counting
the final halt check. Running out of fuel or bits, or leaving surplus bits, rejects. -/
def evaluate (P : Table Q d) : ℕ → Q → (Fin d → Track) → List Bool → Option (Option Bool × (Fin d → Track))
  | 0, _, _, _ => none
  | f+1, q, t, bits => match P q (heads t) with
    | .halt accept neg => if bits = [] then some (if accept then some neg else none, t) else none
    | .one c => evaluate P f c.next (c.apply t) bits
    | .two l r => match bits with
      | [] => none
      | b :: tail => let c := if b then r else l; evaluate P f c.next (c.apply t) tail

/-- Successful native replay yields an exact bounded path with all private choices. -/
theorem evaluate_spec {P : Table Q d} {fuel q t bits out u}
    (h : evaluate P fuel q t bits = some (out,u)) :
    ∃ n < fuel, Run P n q t bits out u := by
  induction fuel generalizing q t bits with
  | zero => simp [evaluate] at h
  | succ f ih =>
    cases ht : P q (heads t) with
    | halt a s =>
      by_cases hb : bits = []
      · subst bits
        obtain ⟨rfl, rfl⟩ : (if a then some s else none) = out ∧ t = u := by simpa [evaluate, ht] using h
        exact ⟨0, Nat.zero_lt_succ _, .stop ht⟩
      · simp [evaluate, ht, hb] at h
    | one c =>
      obtain ⟨n, hn, hr⟩ := ih (by simpa [evaluate, ht] using h)
      exact ⟨n+1, Nat.succ_lt_succ hn, .one ht hr⟩
    | two l r =>
      cases bits with
      | nil => simp [evaluate, ht] at h
      | cons b bs =>
        obtain ⟨n, hn, hr⟩ := ih (by simpa [evaluate, ht] using h)
        exact ⟨n+1, Nat.succ_lt_succ hn, .two b ht hr⟩

/-- Every native path is accepted by the choice-tape decoder at all sufficient clocks. -/
theorem evaluate_of_run {P : Table Q d} {n q t bits out u} (r : Run P n q t bits out u)
    {fuel : ℕ} (hf : n < fuel) : evaluate P fuel q t bits = some (out,u) := by
  induction r generalizing fuel with
  | stop h => cases fuel <;> simp_all [evaluate]
  | one h _ ih => cases fuel <;> simp_all [evaluate]
  | two b h _ ih => cases fuel <;> simp_all [evaluate]

/-- Little-endian fixed-width encoding of the words supplied to one private call. -/
def inputBits (vs : List (Word w)) : List Bool :=
  vs.flatMap (fun x => List.ofFn (fun i : Fin w => x.val.testBit i.val))

/-- Input preparation uses exactly the advertised word width per probe. -/
theorem inputBits_length (vs : List (Word w)) : (inputBits vs).length = vs.length * w := by
  induction vs with
  | nil => simp [inputBits]
  | cons v vs ih =>
    change (List.ofFn (fun i : Fin w => v.val.testBit i.val) ++ inputBits vs).length = (vs.length+1)*w
    rw [List.length_append, List.length_ofFn, ih, Nat.succ_mul, Nat.add_comm]

/-- Decode the three possible terminal weights. -/
def sign : Option Bool → TeamRAM.Sign
  | none => .zero
  | some false => .plus
  | some true => .minus

/-- Actual finite-alphabet private routine as a RAM instruction. The original outer
register state fixes its address, read length and next state. Private tapes are
unavailable to the resumed RAM. -/
noncomputable def call (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (entry : Q) (fuel : ℕ) (address : Word w) (len : ℕ) (next : S) : TeamRAM.Instr w S :=
  .call address len (fun vs bits =>
    let t := tracks a (input a.blank digit i (inputBits vs))
    (evaluate (trackTable a P) fuel entry t bits).map (fun result => sign result.1)) next

/-- The RAM's private transition accepts precisely the signed native paths on the
read interval. The resulting outer state is its prescribed continuation. -/
theorem call_advance_iff (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (entry : Q) (fuel : ℕ) (address : Word w) (len : ℕ) (next : S) (vs : List (Word w))
    (bits : List Bool) (result : TeamRAM.Sign) :
    (call a digit i P entry fuel address len next).advance bits vs = some (next, result) ↔
      vs.length = len ∧ ∃ n < fuel, ∃ o u,
        Run (trackTable a P) n entry (tracks a (input a.blank digit i (inputBits vs))) bits o u ∧
          sign o = result := by
  simp only [call, TeamRAM.Instr.advance]
  split
  · rename_i hl
    rw [and_iff_right hl]
    cases he : evaluate (trackTable a P) fuel entry (tracks a (input a.blank digit i (inputBits vs))) bits with
    | none =>
      simp only [Option.map_none, reduceCtorEq, false_iff]
      rintro ⟨n, hn, o, u, hrun, _⟩
      rw [evaluate_of_run hrun hn] at he
      contradiction
    | some outcome =>
      obtain ⟨o, u⟩ := outcome
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · intro hs
        obtain ⟨n, hn, hrun⟩ := evaluate_spec he
        exact ⟨n, hn, o, u, hrun, hs⟩
      · rintro ⟨n, hn, o', u', hrun, hs⟩
        have heq := Option.some.inj (he.symm.trans (evaluate_of_run hrun hn))
        exact (congrArg sign (congrArg Prod.fst heq)).trans hs
  · rename_i hl; simp [hl]

end TeamPrivateCall

end BorderVNP
end Computability
end OAI
end
end
