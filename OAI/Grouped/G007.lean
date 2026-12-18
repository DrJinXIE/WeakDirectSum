module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G006
public import OAI.Compact.P004
public import OAI.Compact.P013
public import OAI.Compact.P011
public import OAI.Compact.P029
public import OAI.Grouped.G003
public import OAI.Grouped.G002
public import OAI.Grouped.G004
public import Mathlib.Tactic.FinCases

@[expose] public section

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalResidueRAM
section


/-!
# A fixed word-RAM reader for a Boolean residue-entry verifier

The binary circuit is advice. The input words hold the query bits, followed by
room for one word per private guess and one per shared gate. Each gate has
three advice words: two absolute source addresses and a complement bit.
Thus AND and NOT use the same instruction sequence. A field element, pin or
exponent can occupy arbitrarily many bits; only addresses must fit in words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

/-- Number of the first valuation cell containing a gate rather than an input. -/
def gateBase (base u v : ℕ) : ℕ := base + 2 + u + v

/-- Absolute address of an input, constant or earlier shared gate. -/
def address {u v k : ℕ} (base : ℕ) : Ref Bool (Fin u ⊕ Fin v) k → ℕ
  | .const b => base + b.toNat
  | .var (.inl i) => base + 2 + i.val
  | .var (.inr j) => base + 2 + u + j.val
  | .gate i => gateBase base u v + i.val

/-- Three consecutive advice words describe a single gate. -/
structure Row where
  /-- Left source address. -/
  left : ℕ
  /-- Right source address. For NOT this repeats the left source. -/
  right : ℕ
  /-- Complement the AND of the two source bits. -/
  invert : Bool

/-- Emit the literal advice words for one gate. -/
def gateRow {u v k : ℕ} (base : ℕ) : Gate (Fin u ⊕ Fin v) k → Row
  | .and a b => ⟨address base a, address base b, false⟩
  | .not a => ⟨address base a, address base a, true⟩

/-- Read the gate at a specified position in the typed program. -/
def rows {u v : ℕ} (base : ℕ) : {k : ℕ} → Program (Fin u ⊕ Fin v) k → Fin k → Row
  | _, .nil => Fin.elim0
  | _, .snoc prog g => Fin.snoc (rows base prog) (gateRow base g)

/-- Set the unit, zero, first guess address and guess counter. -/
def setup : Code := .block [
  .constant 38 1, .constant 39 0, .constant 40 2,
  .binary .add 40 35 40, .binary .add 40 40 37, .copy 41 39]

/-- Guess one input bit, store it, and advance both counters. -/
def guessBody : Code := .block [
  .choose (.copy 42 38) (.copy 42 39),
  .store 40 42, .binary .add 40 40 38, .binary .add 41 41 38]

/-- Execute the three-word advice record, append its value and advance. -/
def gateBody : Code := .block [
  .load 43 42, .binary .add 42 42 38, .load 44 42, .binary .add 42 42 38,
  .load 45 42, .binary .add 42 42 38, .load 43 43, .load 44 44,
  .binary .bitAnd 46 43 44, .binary .bitXor 46 46 45, .store 40 46,
  .binary .add 40 40 38, .binary .add 41 41 38]

/-- The interpreter uses registers 32–46. On entry 32,33 hold the gate and
guess counts, 34,35 the advice and valuation bases, 36 the absolute output
address, and 37 the number of query bits. On return 42 holds the output. -/
def evaluate : Code := .block [
  setup, .whileLt 41 33 guessBody, .copy 41 39, .copy 42 34,
  .whileLt 41 32 gateBody, .load 42 36]

/-- An accepting path falls through. A zero result rejects. -/
def reader : Code := .seq evaluate (.ifEq 42 38 .nop .reject)

/-- The native table is fixed before the circuit, prime, lengths and input. -/
def machine : TeamOpcode.Program (reader.slots + 1) 64 32 8 := reader.program

/-- The fixed advice consists of three words per shared gate, and one header
word each for the dimensions, addresses and designated output. -/
def adviceWords (g : ℕ) : ℕ := 3 * g + 6

/-- Exact number of ordinary ticks through the final result test on a
successful path. The fall-through accept occupies the next PC. -/
def ticks (g v : ℕ) : ℕ := 6 * v + 14 * g + 13

/-- The RAM instruction and advice costs are linear in the bit verifier's size. -/
theorem costs_le (g v : ℕ) :
    ticks g v + adviceWords g ≤ 20 * (g + v + 1) := by
  unfold ticks adviceWords
  omega

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Fused.B0187x0
section


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputHeader
section
/-! # Public field lengths in the processor literal

The first bits of a processor's literal are its own self-delimiting machine table. The
two cut lengths follow in compact binary fields. The parser reads the parameters on a
copy of the tape. Its original bit stream, including the machine's complete prefix and
the public length fields themselves, remains available for time-zero memory initialization.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput

open VPVNP RAMTape InputReader SuccessorFields

/-- Named stacks for the full original input, its separate parameter-reader copy, and
the bit-to-tally decoder. Each destination counter is a distinct input-cutter port. -/
inductive Port
  | cut (p : InputPort)
  | peek (p : InputPort)
  | bits | high | scratch
  deriving DecidableEq, Fintype

/-- The binary counts specify the input-memory and physical routing lengths. -/
inductive LengthField | memory | routing
  deriving DecidableEq

/-- The public unary counter obtained after decoding a length parameter. -/
def counter : LengthField → Port
  | .memory => .cut .count
  | .routing => .cut .incidentCount

def readPorts : Option Unit → Port
  | none => .peek .input
  | some _ => .bits

def decodePorts (f : LengthField) : AffinePin.Index.Port → Port
  | .bits => .bits
  | .high => .high
  | .index => counter f
  | .tmp => .scratch

/-- Read one tagged binary public length and expand its little-endian bits into a unary
count. The large unary count exists only on work stacks. -/
def readLength (f : LengthField) : FiniteRoutine Port :=
  ((FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).onPorts readPorts).followedBy
    (AffinePin.Index.decode.onPorts (decodePorts f))

/-- Scratch fields are empty on entry. The public length's tagged bits are consumed only
from the peek stack, leaving the original input untouched. -/
theorem readLength_runs (f : LengthField) (s : Stacks Port) (bs tail : List Bool)
    (hin : s (.peek .input) = Evaluator.InputBank.fieldBits bs ++ tail)
    (hb : s .bits = []) (hh : s .high = []) (hs : s .scratch = []) (hc : s (counter f) = []) :
    ∃ t ≤ 7*TapeWord.value bs + 9*bs.length+3, (readLength f).Runs t s
      (Function.update (Function.update s (.peek .input) tail) (counter f)
        (List.replicate (TapeWord.value bs) true)) := by
  let u := Function.update (Function.update s (.peek .input) tail) Port.bits bs
  let z := Function.update (Function.update s (.peek .input) tail) (counter f) (List.replicate (TapeWord.value bs) true)
  have raw := Evaluator.InputBank.readField_runs () bs tail (fun _ => [])
  have r : ((FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).onPorts readPorts).Runs
      (3*bs.length+1) s u := by
    apply (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).runs_onPorts_framed
      (by decide : Function.Injective readPorts) raw
    · intro k; cases k <;> first | exact hin | exact hb
    · intro k; cases k <;> simp [readPorts, u, Evaluator.InputBank.frame]
    · intro k hk
      have h₁ : k ≠ .peek .input := fun e => hk none e.symm
      have h₂ : k ≠ .bits := fun e => hk (some ()) e.symm
      simp [u, h₁, h₂]
  obtain ⟨t, ht, dec⟩ := AffinePin.Index.decode_runs bs
  have hd : (AffinePin.Index.decode.onPorts (decodePorts f)).Runs t u z := by
    apply AffinePin.Index.decode.runs_onPorts_framed
      (by cases f <;> decide : Function.Injective (decodePorts f)) dec
    · intro k; cases k <;> cases f <;> simp_all [u, decodePorts, counter, AffinePin.Index.bank]
    · intro k; cases k <;> cases f <;> simp_all [z, decodePorts, counter, AffinePin.Index.bank]
    · intro k hk
      have h₁ : k ≠ .bits := fun e => hk .bits e.symm
      have h₂ : k ≠ counter f := fun e => hk .index e.symm
      simp [z, u, h₁, h₂]
  exact ⟨_, by omega, r.followedBy hd⟩

def copyInput : FiniteRoutine Port :=
  prependCopy (.cut .input) (.peek .input) .scratch

def readPrefix : FiniteRoutine Port :=
  (FiniteRoutine.ofRoutine InputReader.prefixRoutine).onPorts Port.peek

/-- Look at the machine table, then read both length parameters. -/
def header : FiniteRoutine Port :=
  (copyInput.followedBy readPrefix).followedBy ((readLength .memory).followedBy (readLength .routing))

/-- The two tagged binary fields follow the prefix and are themselves part of the literal. -/
def parameters (memory routing : List Bool) : List Bool :=
  Evaluator.InputBank.fieldBits memory ++ Evaluator.InputBank.fieldBits routing

/-- Input bank before any tape bit is consumed. -/
def initial (raw : List Bool) : Stacks Port
  | .cut .input => raw
  | _ => []

/-- Retained raw tape and parsed counters. The peek and prefix stacks also preserve the
public parser's remaining data, allowing another fixed public field to be read later. -/
def prepared (raw savedPrefix rest : List Bool) (mem inc : ℕ) : Stacks Port
  | .cut .input => raw
  | .peek .input => rest
  | .peek .prefix => savedPrefix
  | .cut .count => List.replicate mem true
  | .cut .incidentCount => List.replicate inc true
  | _ => []

/-- The finite table starts on the unmodified whole input. Its running time is linear in
the input length, the tagged binary lengths, and the two decoded numerical values. -/
theorem header_runs (table mem inc rest : List Bool) :
    let pref := UniversalMachine.unary table.length ++ table
    let raw := pref ++ parameters mem inc ++ rest
    ∃ t ≤ 5*raw.length + 10*table.length + 7*(TapeWord.value mem + TapeWord.value inc) +
      9*(mem.length+inc.length) + 14, header.Runs t (initial raw)
      (prepared raw pref rest (TapeWord.value mem) (TapeWord.value inc)) := by
  intro pref raw
  let s := Function.update (initial raw) (.peek .input) raw
  let u := Function.update (Function.update s (.peek .input) (parameters mem inc ++ rest)) (.peek .prefix) pref
  let z := Function.update (Function.update u (.peek .input) (Evaluator.InputBank.fieldBits inc ++ rest))
    (counter .memory) (List.replicate (TapeWord.value mem) true)
  have c : copyInput.Runs (5*raw.length+2) (initial raw) s := by
    have h := prependCopy_runs (Port.cut .input) (.peek .input) .scratch
      (by decide) (by decide) (by decide) (initial raw) rfl
    simpa [copyInput, initial, s] using h
  have p : readPrefix.Runs (10*table.length+6) s u := by
    have src := InputReader.prefixRoutine_runs (s ∘ Port.peek) table (parameters mem inc ++ rest)
      (by simp [s, raw, pref, List.append_assoc]) rfl rfl rfl
    apply (FiniteRoutine.ofRoutine InputReader.prefixRoutine).runs_onPorts_framed
      (by decide : Function.Injective Port.peek) src
    · exact fun _ => rfl
    · intro k; cases k <;> rfl
    · intro k hk
      simp [u, Function.update_of_ne (fun e => hk .input e.symm), Function.update_of_ne (fun e => hk .prefix e.symm)]
  obtain ⟨t₁, ht₁, a⟩ := readLength_runs .memory u mem (Evaluator.InputBank.fieldBits inc ++ rest)
    (by simp [u, parameters, List.append_assoc]) rfl rfl rfl rfl
  obtain ⟨t₂, ht₂, b⟩ := readLength_runs .routing z inc rest rfl rfl rfl rfl rfl
  have out : Function.update (Function.update z (.peek .input) rest) (counter .routing)
        (List.replicate (TapeWord.value inc) true) =
      prepared raw pref rest (TapeWord.value mem) (TapeWord.value inc) := by
    funext k; rcases k with k | k | _ | _ | _ <;> first | cases k <;> rfl | rfl
  rw [out] at b
  refine ⟨_, by omega, (c.followedBy p).followedBy (a.followedBy b)⟩

end TeamTapeInput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInput
section
/-! # Extracting all input-memory bits from a team processor tape

The literal (including the processor's own machine prefix), exterior inputs and any extra
pins initialize successive RAM addresses. Interior routing bits follow them and go to
a separate stack. The final physical padding must be zero. The cut lengths are decoded
from pinned binary public parameters in the literal and the cutter operates on the
original complete tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput

open VPVNP RAMTape InputReader

/-- After the two public counters have been decoded, separate the whole RAM initialization
stream and the interior routing bits. Finally scan the remaining input as zero padding. -/
def cutData : FiniteRoutine Port :=
  (((FiniteRoutine.ofRoutine (InputReader.readField .header)).followedBy
    (FiniteRoutine.ofRoutine (InputReader.readField .incident))).followedBy
    (FiniteRoutine.ofRoutine InputReader.padding)).onPorts Port.cut

/-- Complete tape splitter, including the physical copy and public parameter reads. -/
def program : FiniteRoutine Port := header.followedBy cutData

/-- Final stacks keep the complete initialized data and the separate routing input, in their
original orders, as well as the peek parser's saved machine prefix and suffix. -/
def loaded (savedPrefix suffix data routing : List Bool) : Stacks Port
  | .peek .prefix => savedPrefix
  | .peek .input => suffix
  | .cut .header => data
  | .cut .incident => routing
  | _ => []

private theorem cut_runs (pref rest data routing : List Bool) (z : ℕ) :
    let raw := data ++ routing ++ List.replicate z false
    cutData.Runs (5*data.length+5*routing.length+2*z+5)
      (prepared raw pref rest data.length routing.length) (loaded pref rest data routing) := by
  intro raw
  let s := prepared raw pref rest data.length routing.length
  let a := fieldResult (s ∘ Port.cut) .header data (routing ++ List.replicate z false)
  let b := fieldResult a .incident routing (List.replicate z false)
  have first := readField_runs (s ∘ Port.cut) .header data (routing ++ List.replicate z false)
    (by simp [s, prepared, raw, List.append_assoc]) rfl rfl
  have second := readField_runs a .incident routing (List.replicate z false) rfl rfl rfl
  have last := padding_runs b z rfl
  let src := ((FiniteRoutine.ofRoutine (InputReader.readField .header)).followedBy
    (FiniteRoutine.ofRoutine (InputReader.readField .incident))).followedBy (FiniteRoutine.ofRoutine InputReader.padding)
  have run : src.Runs ((5*data.length+2)+(5*routing.length+2)+(2*z+1))
      (s ∘ Port.cut) (Function.update b .input []) :=
    (FiniteRoutine.Runs.followedBy (a := FiniteRoutine.ofRoutine (InputReader.readField .header))
      (b := FiniteRoutine.ofRoutine (InputReader.readField .incident)) first second).followedBy last
  change (src.onPorts Port.cut).Runs _ _ _
  rw [show 5*data.length+5*routing.length+2*z+5 = (5*data.length+2)+(5*routing.length+2)+(2*z+1) by omega]
  apply src.runs_onPorts_framed (by decide : Function.Injective Port.cut) run
  · exact fun _ => rfl
  · intro k
    cases k <;> simp [b, a, s, fieldResult, Field.output, Field.counter, prepared, loaded]
  · intro k hk
    rcases k with p | p | _ | _ | _
    · exact (hk p rfl).elim
    · cases p <;> rfl
    all_goals rfl

/-- Physical field order inside a processor's initialized RAM segment. Each exterior
field retains its own bit order; the last list gives the optional extra pins. -/
def inputData (literal : List Bool) (exterior : List (List Bool)) (pins : List Bool) : List Bool :=
  literal ++ exterior.flatten ++ pins

/-- On every data and routing assignment with pinned field lengths, the fixed machine
extracts exactly the four-field layout, checks the canonical trailing zeros, and returns
in time linear in the whole input and in the public width parameters. -/
theorem runs (table mem inc literalRest pins routing : List Bool)
    (exterior : List (List Bool)) (z : ℕ) :
    let pref := UniversalMachine.unary table.length ++ table
    let literal := pref ++ parameters mem inc ++ literalRest
    let data := inputData literal exterior pins
    let raw := data ++ routing ++ List.replicate z false
    let rest := literalRest ++ exterior.flatten ++ pins ++ routing ++ List.replicate z false
    TapeWord.value mem = data.length → TapeWord.value inc = routing.length →
      ∃ t ≤ 5*raw.length + 10*table.length + 12*(data.length+routing.length) +
        9*(mem.length+inc.length) + 2*z + 19,
      program.Runs t (initial raw) (loaded pref rest data routing) := by
  intro pref literal data raw rest hm hi
  obtain ⟨t, ht, run⟩ := header_runs table mem inc rest
  change t ≤ 5*(pref ++ parameters mem inc ++ rest).length + 10*table.length +
    7*(TapeWord.value mem + TapeWord.value inc) + 9*(mem.length+inc.length) + 14 at ht
  have hr : pref ++ parameters mem inc ++ rest = raw := by
    simp [raw, data, inputData, literal, rest, List.append_assoc]
  rw [hr, hm, hi] at ht run
  have cut := cut_runs pref rest data routing z
  exact ⟨_, by omega, run.followedBy cut⟩

end TeamTapeInput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeHandoffCapacity
section
/-!
# Physical charge tests and clock updates before a team instruction

An ordinary instruction has burst length zero. A subroutine with burst length
`q` costs `q+1`. Comparing `q` against the two *remaining* capacities avoids
overflow in the guard itself. A local refusal performs neither the subroutine
nor any clock updates. Otherwise exceeding the global cap rejects.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP RAMTape BurstRAM TapeWord

/-- Local refusal hands off the unchanged state. Global overrun rejects. -/
inductive Decision where
  | handoff | reject | execute
  deriving DecidableEq

instance : Fintype Decision := derive_fintype% _

/-- Classification with the paper's strict post-instruction overflow rule. -/
def decision (remaining global burst : ℕ) : Decision :=
  if remaining ≤ burst then .handoff else if global ≤ burst then .reject else .execute

/-- A greedy handoff occurs exactly when the next instruction would exceed this processor's block. -/
theorem decision_handoff_iff (remaining global burst : ℕ) :
    decision remaining global burst = .handoff ↔ remaining < 1 + burst := by
  unfold decision
  split_ifs <;> simp_all <;> omega

/-- Both remaining budgets suffice on the execution branch. -/
theorem decision_execute_iff (remaining global burst : ℕ) :
    decision remaining global burst = .execute ↔ 1+burst ≤ remaining ∧ 1+burst ≤ global := by
  unfold decision
  split_ifs <;> simp_all <;> omega

/-- Scratch and read-only operands for the two fixed binary comparison scans. -/
inductive GuardPort where
  | remaining | global | burst | tmp | out
  deriving DecidableEq

instance : Fintype GuardPort := derive_fintype% _

/-- Switch to the global comparison only when the instruction fits locally. -/
inductive GuardState where
  | scan (global : Bool) (q : SuccessorCap.State)
  | done (d : Decision)
  deriving Fintype

def guardPorts (global : Bool) : ScanPort → GuardPort
  | .left => if global then .global else .remaining
  | .right => .burst
  | .tmp => .tmp
  | .out => .out

private theorem guardPorts_injective (global : Bool) : Function.Injective (guardPorts global) := by
  intro x y h
  cases global <;> cases x <;> cases y <;> simp_all [guardPorts]

def guardLabel (global : Bool) : SuccessorCap.State → GuardState
  | .done noSpace => if global then .done (if noSpace then .reject else .execute)
    else if noSpace then .done .handoff else .scan true (.left true)
  | q => .scan global q

/-- A single finite table, independent of word width. The comparison loops restore every operand. -/
def guardCode : StackCode GuardPort GuardState
  | .scan b q => (SuccessorCap.code q).rename (guardPorts b) (guardLabel b)
  | .done d => .halt (d != .reject)

/-- Layout of the charged counts on the three read-only input ports. -/
def guardBank {w : ℕ} (remaining global burst : Word w) : Stacks GuardPort
  | .remaining => wordBits remaining
  | .global => wordBits global
  | .burst => wordBits burst
  | .tmp | .out => []

private theorem guardScan {w : ℕ} (b : Bool) (l g q : Word w) :
    StackRuns guardCode (8*w+2) (.scan b (.left true)) (guardBank l g q)
      (guardLabel b (.done (decide ((if b then g.val else l.val) ≤ q.val)))) (guardBank l g q) := by
  have h := SuccessorCap.run_lift (guardPorts b) (guardPorts_injective b) (guardLabel b)
    (target := guardCode) (by intro u hu; cases u <;> first | rfl | simp [SuccessorCap.code] at hu)
    (guardBank l g q) (by cases b <;> simp [guardBank, guardPorts])
    (by rfl) (by rfl)
  cases b <;> simpa [guardLabel, guardBank, guardPorts, value_wordBits] using h

/-- The actual bit scans compute the pre-burst branch. Both scans leave the complete
bank unchanged, so a refused instruction hands off its original state. -/
theorem guard_run {w : ℕ} (l g q : Word w) :
    StackRuns guardCode (if l.val ≤ q.val then 8*w+2 else 2*(8*w+2)) (.scan false (.left true))
      (guardBank l g q) (.done (decision l.val g.val q.val)) (guardBank l g q) := by
  have h := guardScan false l g q
  by_cases hl : l.val ≤ q.val
  · simpa [guardLabel, hl, decision] using h
  · have h' : StackRuns guardCode (8*w+2) (.scan false (.left true)) (guardBank l g q)
        (.scan true (.left true)) (guardBank l g q) := by simpa [guardLabel, hl] using h
    simpa [guardLabel, decision, hl, two_mul] using h'.trans (guardScan true l g q)

open RAMTape.PublicExprMachine

/-- Physical register file for a clock update. Slots zero and one hold remaining local and
global ticks, slot two holds elapsed global ticks, slots three and four are the burst length
and one, and slot five receives the charge. -/
def chargeRegisters {w : ℕ} (l g elapsed q : Word w) : Fin 6 → Word w := ![l,g,elapsed,q,1,0]

/-- Four physical word operations, with an exact unit increment even when the burst is empty. -/
def chargeCode : FiniteRoutine (ISA.Port 6 0) :=
  (((Arithmetic.add.code 5 3 4).followedBy (Arithmetic.sub.code 0 0 5)).followedBy
    (Arithmetic.sub.code 1 1 5)).followedBy (Arithmetic.add.code 2 2 5)

/-- The word updates after a passing guard are mathematical (unwrapped) additions and
subtractions. The outer clock plus remaining global capacity is represented by a word. -/
theorem charge_run {w : ℕ} (l g elapsed q : Word w)
    (pass : decision l.val g.val q.val = .execute)
    (persist : Word w) (log : BurstRAM.PrivateRAM.WriteLog w) :
    ∃ T ≤ 600*(w+1)^2, chargeCode.Runs T
      (ISA.bank Fin.elim0 persist (chargeRegisters l g elapsed q) log)
      (ISA.bank Fin.elim0 persist
        ![packed w (l.val-(1+q.val)), packed w (g.val-(1+q.val)), packed w (elapsed.val+(1+q.val)),
          q, (1 : Word w), packed w (1+q.val)] log) := by
  obtain ⟨hl, hg⟩ := (decision_execute_iff ..).mp pass
  have hcharge : 1+q.val < 2^w := hl.trans_lt l.isLt
  have hunit : (1 : Word w).val = 1 := by
    change 1 % (2^w) = 1
    exact Nat.mod_eq_of_lt (by omega)
  let reg := chargeRegisters l g elapsed q
  let c := packed w (1+q.val)
  have hc : c.val = 1+q.val := packed_val hcharge
  let r₁ := Function.update reg 5 c
  let r₂ := Function.update r₁ 0 (packed w (l.val-(1+q.val)))
  let r₃ := Function.update r₂ 1 (packed w (g.val-(1+q.val)))
  let r₄ := Function.update r₃ 2 (packed w (elapsed.val+(1+q.val)))
  obtain ⟨t₁, h₁, s₁⟩ := Arithmetic.runs Arithmetic.add 5 3 4 Fin.elim0 persist reg log
  have ha : (Arithmetic.add.eval (reg 3).val (reg 4).val) = 1+q.val := by
    change q.val + (1 : Word w).val = _; rw [hunit, Nat.add_comm]
  rw [ha] at s₁
  obtain ⟨t₂, h₂, s₂⟩ := Arithmetic.runs Arithmetic.sub 0 0 5 Fin.elim0 persist r₁ log
  have hb : Arithmetic.sub.eval (r₁ 0).val (r₁ 5).val = l.val - (1+q.val) := by
    simp [r₁, Arithmetic.eval, hc, reg, chargeRegisters]
  rw [hb] at s₂
  obtain ⟨t₃, h₃, s₃⟩ := Arithmetic.runs Arithmetic.sub 1 1 5 Fin.elim0 persist r₂ log
  have hd : Arithmetic.sub.eval (r₂ 1).val (r₂ 5).val = g.val - (1+q.val) := by
    simp [r₂, r₁, Arithmetic.eval, hc, reg, chargeRegisters]
  rw [hd] at s₃
  obtain ⟨t₄, h₄, s₄⟩ := Arithmetic.runs Arithmetic.add 2 2 5 Fin.elim0 persist r₃ log
  have he : Arithmetic.add.eval (r₃ 2).val (r₃ 5).val = elapsed.val + (1+q.val) := by
    simp [r₃, r₂, r₁, Arithmetic.eval, hc, reg, chargeRegisters]
  rw [he] at s₄
  have hfinal : r₄ = ![packed w (l.val-(1+q.val)), packed w (g.val-(1+q.val)),
        packed w (elapsed.val+(1+q.val)), q, (1 : Word w), c] := by
    funext j; fin_cases j <;> rfl
  refine ⟨t₁+t₂+t₃+t₄, by omega, ?_⟩
  rw [← hfinal]
  exact ((s₁.followedBy s₂).followedBy s₃).followedBy s₄

/-- No information is lost in the three updated counter words. -/
theorem charge_values {w : ℕ} (l g elapsed q : Word w)
    (pass : decision l.val g.val q.val = .execute) (safe : elapsed.val+g.val < 2^w) :
    (packed w (l.val-(1+q.val))).val = l.val-(1+q.val) ∧
      (packed w (g.val-(1+q.val))).val = g.val-(1+q.val) ∧
      (packed w (elapsed.val+(1+q.val))).val = elapsed.val+(1+q.val) := by
  obtain ⟨_, hg⟩ := (decision_execute_iff ..).mp pass
  exact ⟨packed_val ((Nat.sub_le ..).trans_lt l.isLt), packed_val ((Nat.sub_le ..).trans_lt g.isLt),
    packed_val (by omega)⟩

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeHandoffStep
section
/-!
# Executable admission of a single team RAM instruction

Before entering an ordinary or private instruction, this control reads the
remaining local and global capacities. On a successful test it performs the
four word-kernel updates in the same register bank. Handoffs and rejections
exit directly from the comparison code with the entire bank untouched.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine

/-- The pre-instruction code has separate guard, clock-update and terminal phases. -/
inductive StepState where
  | guard (q : GuardState)
  | charge (q : chargeCode.State)
  | done (d : Decision)
  deriving Fintype

def stepPorts : GuardPort → ISA.Port 6 0
  | .remaining => .reg 0
  | .global => .reg 1
  | .burst => .reg 3
  | .tmp => .work 0
  | .out => .work 1

private theorem stepPorts_injective : Function.Injective stepPorts := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

def dispatch : GuardState → StepState
  | .done .execute => .charge chargeCode.body.entry
  | .done d => .done d
  | q => .guard q

/-- Branch to the charged instruction, unchanged handoff, or rejected clock overrun.
The row table depends only on the fixed layout and is independent of word width. -/
def stepCode : StackCode (ISA.Port 6 0) StepState
  | .guard q => (guardCode q).rename stepPorts dispatch
  | .charge q => (chargeCode.body.code q).rename id (fun next => next.elim (.done .execute) StepState.charge)
  | .done d => .halt (d != .reject)

/-- The six physical counter words on returning from a successful charge. -/
def chargedRegisters {w : ℕ} (l g elapsed q : Word w) : Fin 6 → Word w :=
  ![packed w (l.val-(1+q.val)), packed w (g.val-(1+q.val)), packed w (elapsed.val+(1+q.val)),
    q, (1 : Word w), packed w (1+q.val)]

/-- Local capacity is tested first. Exactly the execute branch commits new counters,
and the saved data outside these six clock registers are preserved in every case. -/
theorem step_run {w : ℕ} (l g elapsed q : Word w) (persist : Word w) (log : PrivateRAM.WriteLog w) :
    ∃ T ≤ 2*(8*w+2) + 600*(w+1)^2, StackRuns stepCode T (.guard (.scan false (.left true)))
      (ISA.bank Fin.elim0 persist (chargeRegisters l g elapsed q) log) (.done (decision l.val g.val q.val))
      (ISA.bank Fin.elim0 persist (if decision l.val g.val q.val = .execute then chargedRegisters l g elapsed q
        else chargeRegisters l g elapsed q) log) := by
  let s := ISA.bank Fin.elim0 persist (chargeRegisters l g elapsed q) log
  let cost := if l.val ≤ q.val then 8*w+2 else 2*(8*w+2)
  have hb : cost ≤ 2*(8*w+2) := by dsimp [cost]; split <;> omega
  have hguard := (guard_run l g q).lift stepPorts stepPorts_injective dispatch s (target := stepCode) (by
    intro u h
    cases u with
    | scan => rfl
    | done d => simp [guardCode] at h)
  have hi : installStacks stepPorts s (guardBank l g q) = s :=
    installStacks_eq stepPorts_injective _ _ (by intro p; cases p <;> rfl)
  rw [hi] at hguard
  cases hdec : decision l.val g.val q.val with
  | handoff =>
    exact ⟨cost, hb.trans (Nat.le_add_right ..), by simpa only [hdec, dispatch, reduceCtorEq,
      ↓reduceIte] using hguard⟩
  | reject =>
    exact ⟨cost, hb.trans (Nat.le_add_right ..), by simpa only [hdec, dispatch, reduceCtorEq,
      ↓reduceIte] using hguard⟩
  | execute =>
    obtain ⟨t, ht, hcharge⟩ := charge_run l g elapsed q hdec persist log
    let label (u : Option chargeCode.State) : StepState := u.elim (.done .execute) StepState.charge
    have hc := hcharge.lift id Function.injective_id label s (target := stepCode) (by
      intro u hu; cases u with | none => contradiction | some _ => rfl)
    have hid (b : Stacks (ISA.Port 6 0)) : installStacks id s b = b :=
      funext fun p => installStacks_at Function.injective_id s b p
    rw [hid, hid] at hc
    rw [hdec] at hguard
    exact ⟨cost+t, Nat.add_le_add hb ht, by simpa only [label, dispatch, Option.elim_none,
      Option.elim_some, ↓reduceIte, cost, s, chargedRegisters] using hguard.trans hc⟩

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalResidueRAMAdvice
section


/-!
# Semantics of the three-word gate records

A gate appended at the next fresh address preserves all preceding inputs and
wires. The initial memory may carry unrelated data outside the valuation bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BooleanTranscript VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w u v : ℕ}

/-- Word encoding of a bit on the external RAM. -/
def wordBit (w : ℕ) (b : Bool) : Word w := Fin.ofNat _ b.toNat

/-- A canonical bit has its own natural representative at every positive width. -/
theorem wordBit_val (hw : 1 < 2^w) (b : Bool) : (wordBit w b).val = b.toNat := by
  cases b <;> simp [wordBit, Nat.mod_eq_of_lt hw]

/-- The raw word arithmetic executed by one row. -/
def Row.value (r : Row) (m : Memory w) : Word w :=
  BinaryOp.bitXor.eval (BinaryOp.bitAnd.eval (m r.left) (m r.right)) (wordBit w r.invert)

private theorem bit_ops (hw : 1 < 2^w) (x y z : Bool) :
    BinaryOp.bitXor.eval (BinaryOp.bitAnd.eval (wordBit w x) (wordBit w y)) (wordBit w z) =
      wordBit w (Bool.xor (x && y) z) := by
  cases x <;> cases y <;> cases z <;>
    simp [BinaryOp.eval, wordBit, Nat.mod_eq_of_lt hw]

/-- The input and already materialized gate registers agree with the designated valuation. -/
def Knows {k : ℕ} (base : ℕ) (x : Fin u → Bool) (y : Fin v → Bool)
    (g : Fin k → Bool) (m : Memory w) : Prop :=
  ∀ r : Ref Bool (Fin u ⊕ Fin v) k,
    m (address base r) = wordBit w (r.read id (Sum.elim x y) g)

/-- All possible sources for a gate precede its destination. -/
theorem address_lt {k : ℕ} (base : ℕ) (r : Ref Bool (Fin u ⊕ Fin v) k) :
    address base r < gateBase base u v + k := by
  cases r with
  | const b => cases b <;> simp [address, gateBase] <;> omega
  | var i => cases i <;> simp [address, gateBase] <;> omega
  | gate i => simp [address]

/-- Evaluating two loads and the Boolean word operations computes the specified gate. -/
theorem gateRow_value {k base : ℕ} (hw : 1 < 2^w) {x : Fin u → Bool} {y : Fin v → Bool}
    {g : Fin k → Bool} {m : Memory w} (h : Knows base x y g m) (r : Gate (Fin u ⊕ Fin v) k) :
    (gateRow base r).value m = wordBit w (r.eval (Sum.elim x y) g) := by
  cases r with
  | and a b =>
    simp only [gateRow, Row.value, h a, h b, bit_ops hw, Bool.xor_false, Gate.eval]
  | not a =>
    simp only [gateRow, Row.value, h a, bit_ops hw, Bool.and_self, Bool.xor_true, Gate.eval]

/-- Writing the new gate bit extends the semantic invariant to its snoc. -/
theorem knows_snoc {k base : ℕ} (hw : 1 < 2^w) {x : Fin u → Bool} {y : Fin v → Bool}
    {g : Fin k → Bool} {m : Memory w} (h : Knows base x y g m) (r : Gate (Fin u ⊕ Fin v) k) :
    Knows base x y (Fin.snoc g (r.eval (Sum.elim x y) g))
      (Function.update m (gateBase base u v + k) ((gateRow base r).value m)) := by
  intro source
  cases source with
  | const b =>
    have hne : base + b.toNat ≠ gateBase base u v + k := (address_lt base (.const b : Ref Bool (Fin u ⊕ Fin v) k)).ne
    rw [address, Function.update_of_ne hne]
    exact h (.const b)
  | var i =>
    cases i with
    | inl i =>
      have hne : base + 2 + i.val ≠ gateBase base u v + k :=
        (address_lt base (.var (.inl i) : Ref Bool (Fin u ⊕ Fin v) k)).ne
      rw [address, Function.update_of_ne hne]
      exact h (.var (.inl i))
    | inr i =>
      have hne : base + 2 + u + i.val ≠ gateBase base u v + k :=
        (address_lt base (.var (.inr i) : Ref Bool (Fin u ⊕ Fin v) k)).ne
      rw [address, Function.update_of_ne hne]
      exact h (.var (.inr i))
  | gate i =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [address, Ref.read, gateRow_value hw h]
    · have hne : gateBase base u v + j.val ≠ gateBase base u v + k := by omega
      simp only [address, Fin.val_castSucc, Ref.read, Fin.snoc_castSucc, Function.update_of_ne hne]
      exact h (.gate j)

/-- Gate evaluation in physical memory, in increasing gate order. -/
def executeGates (base : ℕ) (m : Memory w) : {k : ℕ} → Program (Fin u ⊕ Fin v) k → Memory w
  | _, .nil => m
  | k+1, .snoc p r =>
    let prev := executeGates base m p
    Function.update prev (gateBase base u v + k) ((gateRow base r).value prev)

/-- At the end of the row scan the designated output is its Boolean circuit value. -/
theorem executeGates_correct {base : ℕ} (hw : 1 < 2^w) {x : Fin u → Bool} {y : Fin v → Bool}
    {m : Memory w} (h : Knows base x y Fin.elim0 m) {k : ℕ} (p : Program (Fin u ⊕ Fin v) k) :
    Knows base x y (p.run (Sum.elim x y)) (executeGates base m p) := by
  induction p with
  | nil => exact h
  | snoc p r ih => exact knows_snoc hw ih r

/-- Word-level projection to the verifier's final bit after shared-gate evaluation. -/
theorem read_output {base : ℕ} (hw : 1 < 2^w) {x : Fin u → Bool} {y : Fin v → Bool}
    {m : Memory w} (h : Knows base x y Fin.elim0 m) {k : ℕ} (c : Circuit (Fin u ⊕ Fin v) k) :
    executeGates base m c.program (address base c.output) = wordBit w (c.eval (Sum.elim x y)) :=
  executeGates_correct hw h c.program c.output

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end
