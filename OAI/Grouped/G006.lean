module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G002
public import OAI.Fused.B0159x0
public import OAI.Fused.B0104
public import OAI.Compact.P011
public import OAI.Compact.P017
public import Mathlib.Tactic.FinCases
public import OAI.Compact.P013
public import OAI.Compact.P004
public import OAI.Grouped.G005
public import OAI.Grouped.G004
public import Mathlib.Data.Fintype.BigOperators
public import OAI.Fused.B0076x4
public import Mathlib.Algebra.Order.Floor.Ring
public import OAI.Compact.P029
public import Mathlib.Data.Fintype.Sigma
public import OAI.Compact.P009
public import OAI.Fused.B0021
public import OAI.Compact.P007
public import OAI.Computability.MachineProofs
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

-- CLEAN MODULE OAI.Compact.P036
section


-- ORIGINAL MODULE OAI.Fused.B0179
section


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputEmitWord
section
/-! # Word staging for consecutive time-zero team records

The finite word scanner restores its source and overwrites its destination. Copy, increment,
fixed literals and a left shift with a specified low bit suffice to form the five words of
a read or write half and advance the current address. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMTape TapeWord

/-- The unread input, the running address, and the physical record buffer. -/
inductive Port where
  | bits | cursor | buffer (p : RecordBuffer.Port)
  deriving DecidableEq, Fintype

/-- A staging scan copies the cursor to a field, or advances it from the last address field. -/
inductive Move where
  | stage (j : Fin 5) | advance

/-- Source of the scan. -/
def Move.src : Move → Port
  | .stage _ => .cursor
  | .advance => .buffer (.field 1)

/-- Destination overwritten by the scan. -/
def Move.dst : Move → Port
  | .stage j => .buffer (.field j)
  | .advance => .cursor

def ports (m : Move) : ScanPort → Port
  | .left => m.src
  | .right => .buffer .temp
  | .tmp => .buffer .output
  | .out => m.dst

private theorem ports_inj (m : Move) : Function.Injective (ports m) := by
  intro i j h
  cases m <;> cases i <;> cases j <;> simp_all [ports, Move.src, Move.dst]

/-- Word transformations in the two initialization records and the address counter. -/
inductive Op where
  | copy | literal (n : ℕ) | double (phase : Bool) | increment

/-- Numeric interpretation; taking the word residue implements fixed-width arithmetic. -/
def Op.eval (op : Op) (a : ℕ) : ℕ :=
  match op with
  | .copy => a
  | .literal n => n
  | .double p => 2*a+p.toNat
  | .increment => a+1

def normal {A : Type} : Operand.State A → Bool
  | .done _ => true
  | _ => false

def scan {A : Type} [Fintype A] (m : Move) (step : A → Bool → Bool × A) (a : A) :=
  FiniteRoutine.ofStackCode (Operand.code step) (ports m) (.clear a) normal

private theorem scan_runs {A : Type} [Fintype A] (m : Move) (step : A → Bool → Bool × A)
    (a final : A) (s : Stacks Port) (z : List Bool) {t : ℕ}
    (ht : s (.buffer .temp) = []) (ho : s (.buffer .output) = [])
    (h : StackRuns (Operand.code step) t (.clear a) (scanStacks (s m.src) [] [] (s m.dst))
      (.done final) (scanStacks (s m.src) [] [] z)) :
    (scan m step a).Runs t s (Function.update s m.dst z) := by
  apply FiniteRoutine.runs_ofStackCode_framed (ports_inj m) (normal := normal) rfl
    (exit := .done final) rfl (fun q hn => by cases q <;> first | rfl | contradiction) h
  · intro i; cases i <;> first | rfl | exact ht | exact ho
  · intro i
    cases m <;> cases i <;> simp [ports, Move.dst, Move.src, scanStacks, ht, ho]
  · intro k hk; exact Function.update_of_ne (Ne.symm (hk .out)) ..

def delay (prev b : Bool) := (prev, b)
def inc (carry b : Bool) := (b ^^ carry, b && carry)

private theorem delay_spec (p : Bool) (xs : List Bool) :
    (Operand.emitted delay p xs).1.length = xs.length ∧
    value (Operand.emitted delay p xs).1 + 2^xs.length * (Operand.emitted delay p xs).2.toNat =
      p.toNat + 2*value xs := by
  induction xs generalizing p with
  | nil => simp [Operand.emitted, value]
  | cons b xs ih =>
    obtain ⟨hl, hv⟩ := ih b
    simp only [Operand.emitted, delay, List.length_cons, hl, value, pow_succ]
    constructor
    · trivial
    · rw [show 2^xs.length*2*(Operand.emitted delay b xs).2.toNat =
          2*(2^xs.length*(Operand.emitted delay b xs).2.toNat) by ring]
      omega

private theorem inc_emitted (p : Bool) (xs : List Bool) :
    Operand.emitted inc p xs = UnaryWord.incScan p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons b xs ih => simp [Operand.emitted, UnaryWord.incScan, inc, ih]

/-- Fixed named-stack word table. Its number of control states depends only on the operation. -/
def load (m : Move) : Op → FiniteRoutine Port
  | .copy => scan m Operand.copyBit ()
  | .literal n => scan m (Operand.literalBit n) (Fin.last n)
  | .double p => scan m delay p
  | .increment => scan m inc true

/-- The word scanner performs one pass in each direction and clears the old destination. -/
theorem load_runs {w : ℕ} (m : Move) (op : Op) (s : Stacks Port) (a : Word w)
    (hs : s m.src = wordBits a) (ht : s (.buffer .temp) = []) (ho : s (.buffer .output) = []) :
    (load m op).Runs ((s m.dst).length + 7*w+3) s
      (Function.update s m.dst (wordBits (Fin.ofNat (2^w) (op.eval a.val)))) := by
  let xs := wordBits a
  have len : xs.length = w := length_wordBits _
  cases op with
  | copy =>
    have ha : Fin.ofNat (2^w) a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    rw [Op.eval, ha]
    apply scan_runs m _ _ () _ _ ht ho
    simpa only [hs, length_wordBits] using Operand.copy_run (wordBits a) (s m.dst)
  | literal n =>
    obtain ⟨z, hr⟩ := Operand.literal_run n a (s m.dst)
    apply scan_runs m _ _ z _ _ ht ho
    simpa only [hs, Op.eval] using hr
  | double p =>
    obtain ⟨hl, hv⟩ := delay_spec p xs
    let z := Operand.emitted delay p xs
    have hlo := value_lt z.1
    rw [show z.1.length = w from hl.trans len] at hlo
    have he : z.1 = wordBits (Fin.ofNat (2^w) (2*a.val+p.toNat)) := by
      apply eq_of_length_value (by simp only [length_wordBits]; exact hl.trans len)
      rw [value_wordBits, Fin.val_ofNat, Nat.add_comm]
      rw [← Nat.mod_eq_of_lt hlo]
      have hmod := congrArg (· % (2^w)) hv
      simpa only [len, Nat.add_mul_mod_self_left, xs, value_wordBits] using hmod
    apply scan_runs m _ _ z.2 _ _ ht ho
    simpa only [hs, xs, length_wordBits, Op.eval, ← he] using Operand.run delay p xs (s m.dst)
  | increment =>
    let z := UnaryWord.incScan true xs
    have hl : z.1.length = w := (UnaryWord.incScan_length ..).trans len
    have hlo := value_lt z.1
    rw [hl] at hlo
    have he : z.1 = wordBits (Fin.ofNat (2^w) (a.val+1)) := by
      apply eq_of_length_value (by simp only [length_wordBits]; exact hl)
      rw [← Nat.mod_eq_of_lt hlo]
      have hmod := congrArg (· % (2^w)) (UnaryWord.incScan_value true xs)
      simpa only [len, Nat.add_mul_mod_self_left, xs, value_wordBits,
        Bool.toNat_true, Fin.val_ofNat] using hmod
    apply scan_runs m _ _ z.2 _ _ ht ho
    simpa only [hs, inc_emitted, xs, length_wordBits, Op.eval, ← he] using Operand.run inc true xs (s m.dst)

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputEmitRecord
section
/-! # Building the two physical slots for a time-zero team input word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMTape RAMSerialization
open BurstRAM (wordBits)

/-- Width-limited integer written as one tape word. -/
abbrev word (w a : ℕ) : Word w := Fin.ofNat (2^w) a

/-- Physical read or write half of the initialization of one input bit. -/
def half (w a : ℕ) (b phase : Bool) : WordRecord w :=
  ⟨if phase then .write else .read, word w a, word w (phase && b).toNat, 0,
    word w (2*a+phase.toNat)⟩

/-- The corresponding four-word probe, before expansion into two ordered slots. -/
def probe (w a : ℕ) (b : Bool) : TeamRecords.Record (Word w) :=
  ⟨a, 0, 0, word w b.toNat⟩

/-- Both serialized halves are the physical representation of the time-zero probe. -/
theorem halves_eq_wordPair (w a : ℕ) (b : Bool) (h : 2*a+1 < 2^w) :
    [half w a b false, half w a b true] = TeamTapeSorting.wordPair (probe w a b)
      (show TeamTapeSorting.ProbeFits (probe w a b) from ⟨h, Nat.two_pow_pos w⟩) := by
  simp only [TeamTapeSorting.wordPair, List.cons.injEq, and_true]
  constructor <;> apply WordRecord.record_injective <;>
    simp [WordRecord.ofRecord, WordRecord.record, half, word, probe, TeamRecords.inputRecord, TeamRecords.outputRecord,
      Nat.mod_eq_of_lt (show a < 2^w by omega),
      Nat.mod_eq_of_lt (show 2*a < 2^w by omega), Nat.mod_eq_of_lt h]

/-- The five field computations in their physical serialization order. -/
def fieldOp (phase b : Bool) : Fin 5 → Op :=
  ![.literal (if phase then 3 else 2), .copy, .literal (phase && b).toNat, .literal 0, .double phase]

private theorem field_value {w a : ℕ} (hw : 2 ≤ w) (ha : a < 2^w) (phase b : Bool) (j : Fin 5) :
    word w ((fieldOp phase b j).eval (word w a).val) =
      (recordFormat hw).words (some (half w a b phase)) j := by
  have small : 4 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  fin_cases j <;> cases phase <;> apply Fin.ext <;>
    first | rfl | (change (_ % (2^w)) = _; simp [fieldOp, Op.eval, word, half,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show 2 < 2^w by omega),
      Nat.mod_eq_of_lt (show 3 < 2^w by omega), recordFormat])
  all_goals rfl

/-- Between emissions the cursor and unread bits remain in their own ports; staged words
are bounded in length, and the buffer contains precisely the indicated record prefix. -/
structure Ready {w : ℕ} (hw : 2 ≤ w) (H a : ℕ) (bs : List Bool)
    (rs : List (WordRecord w)) (s : Stacks Port) : Prop where
  bits : s .bits = bs
  cursor : s .cursor = BurstRAM.wordBits (word w a)
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.buffer)
  fields : ∀ j, (s (.buffer (.field j))).length ≤ w

variable {w H a : ℕ} {hw : 2 ≤ w} {bs : List Bool} {rs : List (WordRecord w)} {s : Stacks Port}

private theorem updateField (ready : Ready hw H a bs rs s) (j : Fin 5) (z : Word w) :
    Ready hw H a bs rs (Function.update s (.buffer (.field j)) (BurstRAM.wordBits z)) := by
  refine ⟨by simpa using ready.bits, by simpa using ready.cursor, ?_, ?_⟩
  · rcases ready.buffer with ⟨h1,h2,h3,h4,h5,h6⟩
    exact ⟨h1, by simpa using h2, by simpa using h3, by simpa using h4,
      by simpa using h5, by simpa using h6⟩
  · intro i
    by_cases hij : i = j
    · subst i; simp
    · simpa [hij] using ready.fields i

def stage (phase b : Bool) : List (Fin 5) → FiniteRoutine Port
  | [] => .ret
  | j :: js => (load (.stage j) (fieldOp phase b j)).followedBy (stage phase b js)

private theorem stage_runs (ready : Ready hw H a bs rs s) (ha : a < 2^w) (phase b : Bool)
    (js : List (Fin 5)) :
    ∃ t out, t ≤ js.length*(8*w+3)+1 ∧ (stage phase b js).Runs t s out ∧
      Ready hw H a bs rs out ∧
      ∀ j, out (.buffer (.field j)) =
        if j ∈ js then BurstRAM.wordBits ((recordFormat hw).words (some (half w a b phase)) j)
        else s (.buffer (.field j)) := by
  induction js generalizing s with
  | nil => exact ⟨1,s,by simp,Routine.runs_ret s,ready,by simp⟩
  | cons j js ih =>
    let z := (recordFormat hw).words (some (half w a b phase)) j
    let mid := Function.update s (.buffer (.field j)) (BurstRAM.wordBits z)
    have run := load_runs (.stage j) (fieldOp phase b j) s (word w a) ready.cursor
      ready.buffer.scratch ready.buffer.output
    simp only [Move.dst, field_value hw ha] at run
    obtain ⟨t,out,ht,hr,hs,hf⟩ := ih (s := mid) (updateField ready j z)
    refine ⟨_, out, ?_, run.followedBy hr, hs, ?_⟩
    · rw [List.length_cons, Nat.succ_mul js.length (8*w+3)]; have := ready.fields j; omega
    · intro i
      rw [hf]
      by_cases hi : i ∈ js <;> by_cases hj : i = j <;> simp_all [mid,z]

/-- Stage a complete five-word slot, then append it to the physical reverse buffer. -/
def emitHalf (phase b : Bool) : FiniteRoutine Port :=
  (stage phase b (List.finRange 5)).followedBy (RecordBuffer.appendRecord.onPorts Port.buffer)

/-- Emission restores the address and consumes exactly one free slot. Field one keeps the
address available to the subsequent increment even after the final write. -/
theorem emitHalf_runs (ready : Ready hw H a bs rs s) (ha : a < 2^w)
    (free : rs.length < 4*H) (phase b : Bool) :
    ∃ t out, t ≤ 65*w+28 ∧ (emitHalf phase b).Runs t s out ∧
      Ready hw H a bs (rs ++ [half w a b phase]) out ∧
      out (.buffer (.field 1)) = BurstRAM.wordBits (word w a) := by
  obtain ⟨t,mid,ht,hr,hm,hfields⟩ := stage_runs ready ha phase b (List.finRange 5)
  let r := half w a b phase
  have hf (j : Fin 5) : mid (.buffer (.field j)) = BurstRAM.wordBits ((recordFormat hw).words (some r) j) :=
    by simpa only [List.mem_finRange, ite_true] using hfields j
  obtain ⟨em, holds⟩ := hm.buffer.emit free r hf
  let small := RecordBuffer.emitted (mid ∘ Port.buffer) (List.replicate (4*H-(rs.length+1)) true)
    (List.ofFn ((recordFormat hw).encode (some r)))
  let out := installStacks Port.buffer mid small
  have hu (k : RecordBuffer.Port) : out (.buffer k) = small k := installStacks_at (fun _ _ he => Port.buffer.inj he) ..
  have ho {k : Port} (hk : ∀ p, Port.buffer p ≠ k) : out k = mid k := installStacks_outside _ _ hk
  have he : (RecordBuffer.appendRecord.onPorts Port.buffer).Runs (25*w+12) mid out := by
    exact RecordBuffer.appendRecord.runs_onPorts_framed (fun _ _ he => Port.buffer.inj he) em (fun _ => rfl) hu
      (fun _ hk => ho hk)
  refine ⟨_,out,?_,hr.followedBy he,?_,?_⟩
  · rw [List.length_finRange] at ht; omega
  · refine ⟨(ho (by simp)).trans hm.bits, (ho (by simp)).trans hm.cursor, ?_, ?_⟩
    · have eq : out ∘ Port.buffer = small := funext hu
      rw [eq]
      exact holds
    · intro j
      rw [hu]
      simpa [small, RecordBuffer.emitted] using hm.fields j
  · rw [hu]
    simpa [small, RecordBuffer.emitted, r, recordFormat, half] using hf 1

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputEmit
section
/-! # Emitting the team's time-zero input records

One finite named-stack table consumes a consecutive segment of arbitrary input bits. Each
bit contributes the read of a zero followed by the write of its value at the running global
address. The table preserves already buffered records and returns before the next processor
phase. Its deterministic execution bound is linear in the number of input bits times the
physical word width. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMTape RAMSerialization

/-- All time-zero probes supplied by this input segment. -/
def probes (w : ℕ) : ℕ → List Bool → List (TeamRecords.Record (Word w))
  | _, [] => []
  | a, b :: bs => probe w a b :: probes w (a+1) bs

/-- Canonical read/write halves in the order emitted. -/
def records (w : ℕ) : ℕ → List Bool → List (WordRecord w)
  | _, [] => []
  | a, b :: bs => half w a b false :: half w a b true :: records w (a+1) bs

/-- Reading back the emitted words recovers exactly the expanded input-initialization
probes at successive addresses. -/
theorem records_decode {w a : ℕ} (bs : List Bool) (hf : 2*(a+bs.length) ≤ 2^w) :
    (records w a bs).map WordRecord.record = (probes w a bs).flatMap TeamRecords.pair := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at hf
    have ha : 2*a+1 < 2^w := by omega
    have hp := TeamTapeSorting.wordPair_decode (probe w a b) ⟨ha, Nat.two_pow_pos w⟩
    rw [← halves_eq_wordPair w a b ha] at hp
    have rest := ih (a := a+1) (by omega)
    simpa only [records, probes, List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append] using congrArg₂ (fun l r : List _ => l ++ r) hp rest

@[simp] theorem length_records (w a : ℕ) (bs : List Bool) :
    (records w a bs).length = 2*bs.length := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp only [records, List.length_cons, ih]; omega

def step (b : Bool) : FiniteRoutine Port :=
  ((emitHalf false b).followedBy (emitHalf true b)).followedBy (load .advance .increment)

/-- Finite control independent of word width, starting address, and input length. -/
def program : FiniteRoutine Port := .ofRoutine
  (Routine.popLoop Port.bits (fun _ => true) (step false).body (step true).body)

/-- Time allowed for the two staged emissions, one increment, and one input pop per bit. -/
def budget (w count : ℕ) : ℕ := count*(138*w+60)+1

variable {w H a : ℕ} {hw : 2 ≤ w} {bs : List Bool} {rs : List (WordRecord w)} {s : Stacks Port}

private theorem popReady {b : Bool} (ready : Ready hw H a (b :: bs) rs s) :
    Ready hw H a bs rs (Function.update s .bits bs) := by
  exact ⟨Function.update_self .., by simpa using ready.cursor, ready.buffer, ready.fields⟩

private theorem step_runs (ready : Ready hw H a bs rs s) (b : Bool)
    (ha : a < 2^w) (free : rs.length+2 ≤ 4*H) :
    ∃ t out, t ≤ 138*w+59 ∧ (step b).Runs t s out ∧
      Ready hw H (a+1) bs (rs ++ [half w a b false,half w a b true]) out := by
  obtain ⟨t₁,mid,h₁,r₁,m,_⟩ := emitHalf_runs ready ha (by omega) false b
  obtain ⟨t₂,next,h₂,r₂,n,hn⟩ := emitHalf_runs m ha (by simp; omega) true b
  have r₃ := load_runs .advance .increment next (word w a) hn n.buffer.scratch n.buffer.output
  rw [Move.dst, n.cursor, length_wordBits, Op.eval, show (word w a).val = a from Nat.mod_eq_of_lt ha] at r₃
  let out := Function.update next .cursor (BurstRAM.wordBits (word w (a+1)))
  have same : (rs ++ [half w a b false]) ++ [half w a b true] =
      rs ++ [half w a b false,half w a b true] := by simp
  rw [same] at n
  exact ⟨_,out,by omega,(r₁.followedBy r₂).followedBy r₃,
    ⟨by simpa [out] using n.bits, Function.update_self .., n.buffer, n.fields⟩⟩

/-- Starting with an arbitrary admitted prefix, the single table appends the two canonical
initialization halves for each input bit and returns its exact stopping cost. -/
theorem runs (ready : Ready hw H a bs rs s)
    (fits : 2*(a+bs.length) ≤ 2^w) (free : rs.length+2*bs.length ≤ 4*H) :
    ∃ t out, t ≤ budget w bs.length ∧ program.Runs t s out ∧
      Ready hw H (a+bs.length) [] (rs ++ records w a bs) out := by
  induction bs generalizing a rs s with
  | nil =>
    exact ⟨1,s,by simp [budget],Routine.Runs.popLoop_empty Port.bits (fun _ => true)
      (step false).body (step true).body ready.bits, by simpa [records] using ready⟩
  | cons b bs ih =>
    simp only [List.length_cons] at fits free
    obtain ⟨n,mid,hn,hr,hm⟩ := step_runs (popReady ready) b (by omega) (by omega)
    obtain ⟨m,out,ht,htail,hout⟩ := ih hm (by omega) (by simp; omega)
    refine ⟨1+n+m,out,?_,?_,?_⟩
    · unfold budget at ht ⊢
      rw [List.length_cons, Nat.succ_mul bs.length (138*w+60)]; omega
    · exact Routine.Runs.popLoop_continue Port.bits (fun _ => true) (step false).body (step true).body
        ready.bits rfl (by cases b <;> exact hr) htail
    · simpa only [records, List.length_cons, List.append_assoc, List.cons_append, List.nil_append,
        show a+1+bs.length = a+(bs.length+1) by omega] using hout

/-- The deterministic run consumes one path and stops on every bit stream, giving the
residual clock and the appended record buffer to the caller. -/
theorem spec (ready : Ready hw H a bs rs s) (fits : 2*(a+bs.length) ≤ 2^w)
    (free : rs.length+2*bs.length ≤ 4*H) (fuel : ℕ) (enough : budget w bs.length ≤ fuel) :
    ∃ t out, t ≤ budget w bs.length ∧ Ready hw H (a+bs.length) [] (rs ++ records w a bs) out ∧
      (∀ c, program.body.count c fuel s = c (fuel-t) out) ∧
      ∀ c, program.body.AllStops c fuel s ↔ c (fuel-t) out := by
  obtain ⟨t,out,ht,run,ho⟩ := runs ready fits free
  have he : fuel-t+t = fuel := by omega
  exact ⟨t,out,ht,ho,fun c => by simpa only [he] using run.count_eq c (fuel-t),
    fun c => by simpa only [he] using run.allStops_iff c (fuel-t)⟩

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputEmitChunks
section
/-! # Reassembling time-zero records across processor input segments

The start address of a processor is the sum of preceding header lengths. Empty
headers contribute no records. Joining the separate read/write buffers in address order
therefore gives exactly the initialization prefix of the global chronological transcript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMSerialization

/-- A split in the bit stream gives a split between whole read/write pairs. -/
theorem records_append (w a : ℕ) (first second : List Bool) :
    records w a (first ++ second) =
      records w a first ++ records w (a+first.length) second := by
  induction first generalizing a with
  | nil => simp [records]
  | cons b bs ih =>
    simp only [List.cons_append, records, List.length_cons, ih]
    rw [show a+1+bs.length = a+(bs.length+1) by omega]

/-- Successive physical record segments, concatenated in processor order. -/
def chunkRecords (w : ℕ) : ℕ → List (List Bool) → List (WordRecord w)
  | _, [] => []
  | a, chunk :: rest => records w a chunk ++ chunkRecords w (a+chunk.length) rest

/-- The local buffers use the same absolute addresses as the unsplit global input. -/
theorem chunkRecords_eq (w a : ℕ) (chunks : List (List Bool)) :
    chunkRecords w a chunks = records w a chunks.flatten := by
  induction chunks generalizing a with
  | nil => rfl
  | cons _ _ ih => simp only [chunkRecords, List.flatten_cons, records_append, ih]

private theorem probes_ofFn (w a n : ℕ) (f : Fin n → Bool) :
    probes w a (List.ofFn f) = List.ofFn (fun i : Fin n => probe w (a+i.val) (f i)) := by
  induction n generalizing a with
  | zero => simp [probes]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [probes, Fin.val_zero, Nat.add_zero, Fin.val_succ, ih]
    apply congrArg (_ :: ·)
    apply congrArg List.ofFn
    funext i
    rw [show a+1+i.val = a+(i.val+1) by omega]

/-- Absolute start of row `i`, after all physically preceding header bits. -/
def rowStart {n : ℕ} (chunks : Fin n → List Bool) (i : Fin n) : ℕ :=
  ((List.ofFn chunks).take i.val).flatten.length

/-- Reassemble the fixed finite site banks using each row's explicit public start address. -/
theorem chunkRecords_ofFn (w a n : ℕ) (chunks : Fin n → List Bool) :
    chunkRecords w a (List.ofFn chunks) =
      (List.ofFn fun i => records w (a+rowStart chunks i) (chunks i)).flatten := by
  induction n generalizing a with
  | zero => simp [chunkRecords]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, chunkRecords, List.flatten_cons, ih]
    simp [rowStart, List.ofFn_succ, Nat.add_assoc]

/-- Memory on time-zero input words, extended by zero past the prescribed header. -/
def headerWord (w : ℕ) (bs : List Bool) (i : ℕ) : Word w :=
  word w (bs[i]?.getD false).toNat

/-- The four-word probes reconstructed from the local header bits are precisely the
records of the paper's time-zero initialization accesses from zero memory. -/
theorem probes_initialization (w : ℕ) (bs : List Bool) :
    probes w 0 bs = TeamRecords.transcript (fun _ => 0)
      (TeamRecords.initialization bs.length (headerWord w bs)) := by
  have h := TeamRecords.transcript_initialization bs.length (headerWord w bs) []
  simp only [List.append_nil, TeamRecords.transcript] at h
  have enumerated := probes_ofFn w 0 bs.length (fun i => bs[i.val])
  rw [List.ofFn_getElem] at enumerated
  rw [h, enumerated]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < bs.length := by simpa using hi
    simp [probe, headerWord, List.getElem?_eq_getElem hi']

/-- Joining independently emitted buffers gives the exact read/write expansion of the
global time-zero initialization. All later instructions may start from this same memory. -/
theorem chunkRecords_decode {w : ℕ} (chunks : List (List Bool))
    (fit : 2*chunks.flatten.length ≤ 2^w) :
    (chunkRecords w 0 chunks).map WordRecord.record =
      (TeamRecords.transcript (fun _ => 0) (TeamRecords.initialization chunks.flatten.length
        (headerWord w chunks.flatten))).flatMap TeamRecords.pair := by
  rw [chunkRecords_eq, records_decode _ (by simpa using fit), probes_initialization]

/-- Reading all processor rows in order yields the exact paired initialization records
from the single flattened input header. -/
theorem rows_decode {w n : ℕ} (chunks : Fin n → List Bool)
    (fit : 2*(List.ofFn chunks).flatten.length ≤ 2^w) :
    ((List.ofFn fun i => records w (rowStart chunks i) (chunks i)).flatten).map WordRecord.record =
      (TeamRecords.transcript (fun _ => 0) (TeamRecords.initialization (List.ofFn chunks).flatten.length
        (headerWord w (List.ofFn chunks).flatten))).flatMap TeamRecords.pair := by
  have eq := chunkRecords_ofFn w 0 n chunks
  simp only [Nat.zero_add] at eq
  rw [← eq]
  exact chunkRecords_decode _ fit

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputEmitSetup
section
/-! # Initializing the team record-buffer stacks from the processor's public fields

The padded binary starting address supplies the width for the zero word. Four scans
of the unary bucket capacity allocate every sorting slot. The header, the address
word, and the public capacity are preserved while the fixed named-stack table prepares
the cursor and buffer. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit.Setup

open VPVNP BurstRAM RAMTape

/-- Public data and named ports of the emitter. -/
inductive Port where
  | start | bucket | emit (p : TeamTapeInputEmit.Port)
  deriving DecidableEq, Fintype

abbrev scratch := Port.emit (.buffer .temp)
abbrev zeros := Port.emit (.buffer .zeros)
abbrev remaining := Port.emit (.buffer .remaining)

def copyCursor := SuccessorFields.prependCopy Port.start (.emit .cursor) scratch
def zeroWord := WordCopy.mapWord scratch zeros (fun _ => false) .start
def addSlots := WordCopy.mapWord scratch remaining (fun _ => true) .bucket

def slotCopies : ℕ → FiniteRoutine Port
  | 0 => .ret
  | k+1 => addSlots.followedBy (slotCopies k)

/-- Copy the starting address, form the zero word and install four free slots per
unit of the public capacity. -/
def setup : FiniteRoutine Port :=
  (copyCursor.followedBy zeroWord).followedBy (slotCopies 4)

/-- Initial public parameters and input bits, with empty scratch and record storage. -/
def input (w H a : ℕ) (bs : List Bool) : Stacks Port
  | .start => wordBits (word w a)
  | .bucket => List.replicate H true
  | .emit .bits => bs
  | _ => []

/-- Public parameters preserved, cursor and empty record buffer installed. -/
def prepared (w H a : ℕ) (bs : List Bool) : Stacks Port
  | .emit .cursor => wordBits (word w a)
  | .emit (.buffer .zeros) => List.replicate w false
  | .emit (.buffer .remaining) => List.replicate (4*H) true
  | p => input w H a bs p

private theorem slotCopies_runs (k H : ℕ) (s : Stacks Port) (hs : s scratch = [])
    (hH : (s .bucket).length = H) :
    (slotCopies k).Runs (k*(5*H+2)+1) s
      (Function.update s remaining (List.replicate (k*H) true ++ s remaining)) := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, List.nil_append, Function.update_eq_self]
    exact Routine.runs_ret s
  | succ k ih =>
    let mid := Function.update s remaining (List.replicate H true ++ s remaining)
    have h₁ : addSlots.Runs (5*H+2) s mid := by
      simpa [addSlots, mid, List.map_const', hH] using
        WordCopy.mapWord_run scratch remaining (fun _ => true) (by decide : Port.bucket ≠ scratch)
          (by decide) (by decide) s hs
    have h₂ := ih mid (by simpa [mid] using hs) (by simpa [mid] using hH)
    have run := h₁.followedBy h₂
    rw [show (k+1)*(5*H+2)+1 = (5*H+2)+(k*(5*H+2)+1) by ring, Nat.succ_mul k H, List.replicate_add]
    simpa only [slotCopies, mid, Function.update_self, Function.update_idem, List.append_assoc] using run

/-- Exact deterministic execution from the parsed layout and header. The table derives the
word width from the address and the free-slot marks from the bucket tally. -/
theorem setup_runs (w H a : ℕ) (bs : List Bool) :
    setup.Runs (10*w+20*H+13) (input w H a bs) (prepared w H a bs) := by
  let s := input w H a bs
  let x := Function.update s (.emit .cursor) (wordBits (word w a))
  let y := Function.update x zeros (List.replicate w false)
  have hx : copyCursor.Runs (5*w+2) s x := by
    simpa [copyCursor, s, x, input] using SuccessorFields.prependCopy_runs Port.start (.emit .cursor)
      scratch (by decide) (by decide) (by decide) s rfl
  have hy : zeroWord.Runs (5*w+2) x y := by
    simpa [zeroWord, x, y, s, input] using WordCopy.zero_template scratch zeros
      (by decide : Port.start ≠ scratch) (by decide) (by decide) x rfl rfl
  have hz := slotCopies_runs 4 H y rfl (by simp [y,x,s,input])
  have hout : Function.update y remaining (List.replicate (4*H) true ++ y remaining) =
      prepared w H a bs := by
    funext p; cases p with
    | start => rfl
    | bucket => rfl
    | emit q =>
      cases q with
      | bits => rfl
      | cursor => rfl
      | buffer r => cases r <;> simp [prepared,y,x,s,input]
  rw [hout] at hz
  simpa only [setup, show 5*w+2+(5*w+2)+(4*(5*H+2)+1) = 10*w+20*H+13 by omega] using
    (hx.followedBy hy).followedBy hz

/-- The prepared bank meets every entry condition of the physical initialization emitter. -/
theorem ready {w : ℕ} (hw : 2 ≤ w) (H a : ℕ) (bs : List Bool) :
    Ready hw H a bs [] (prepared w H a bs ∘ Port.emit) :=
  ⟨rfl, rfl, ⟨by simp, rfl, rfl, rfl, rfl, rfl⟩, fun _ => Nat.zero_le _⟩

end TeamTapeInputEmit.Setup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeHandoffCodec
section
/-!
# Physical decoding and serialization of a team successor frame

The status occupies one bit. The finite register count fixes the field order
in the control table. A reusable unary width stack delimits each field, so the
same table handles every word width. Both routines leave the following link
data at the indicated suffix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff.Codec

open VPVNP RAMTape BurstRAM

/-- Physical link, unary word width, scratch space, status and individual word stacks. -/
inductive Port (k : ℕ) where
  | wire | width | tmp | tag | field (i : Fin (k + 2))
  deriving DecidableEq, Fintype

variable {w k : ℕ}

theorem words_length (f : Frame w k) : f.words.length = k + 2 := by
  cases f <;> simp [Frame.words]

/-- The word held on an individual field stack after decoding. -/
def fields (f : Frame w k) (i : Fin (k + 2)) : List Bool :=
  wordBits (f.words.get (Fin.cast (words_length f).symm i))

theorem fields_length (f : Frame w k) (i : Fin (k + 2)) : (fields f i).length = w :=
  length_wordBits _

theorem fields_flatten (f : Frame w k) :
    (List.ofFn (fields f)).flatten = f.words.flatMap wordBits := by
  have h := List.ofFn_congr (words_length f) (fun i => wordBits (f.words.get i))
  unfold fields
  rw [← h, List.ofFn_comp', List.ofFn_get, List.flatMap_def]

/-- The wire before decoding, with the unary width and empty destination stacks. -/
def incoming (k w : ℕ) (raw : List Bool) : Stacks (Port k)
  | .wire => raw
  | .width => List.replicate w true
  | _ => []

/-- Physical status and words of a frame, with subsequent wire bits ready to read. -/
def bank (f : Frame w k) (suffix : List Bool) : Stacks (Port k)
  | .wire => suffix
  | .width => List.replicate w true
  | .tmp => []
  | .tag => [f.halted]
  | .field i => fields f i

def wordPorts (i : Fin (k + 2)) : SuccessorFields.WordPort → Port k
  | .input => .wire
  | .width => .width
  | .tmp => .tmp
  | .out => .field i

private theorem wordPorts_injective (i : Fin (k + 2)) : Function.Injective (wordPorts i) := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

def readWord (i : Fin (k + 2)) : FiniteRoutine (Port k) :=
  .ofStackCode SuccessorFields.wordCode (wordPorts i) .collect (fun q => decide (q = .done))

private theorem readWord_runs (i : Fin (k + 2)) (s : Stacks (Port k)) (data tail : List Bool)
    (hin : s .wire = data ++ tail) (hw : s .width = List.replicate data.length true)
    (ht : s .tmp = []) : (readWord i).Runs (6 * data.length + 2) s
      (Function.update (Function.update s .wire tail) (.field i) (data ++ s (.field i))) := by
  let small := s ∘ wordPorts i
  apply FiniteRoutine.runs_ofStackCode_framed (wordPorts_injective i)
    (src := SuccessorFields.wordCode) (normal := fun q => decide (q = .done))
    (entry := .collect) (exit := .done) rfl rfl
    (fun q h => by obtain rfl := of_decide_eq_true h; rfl)
    (SuccessorFields.word_runs small data tail hin hw ht) (fun _ => rfl)
  · intro j
    cases j <;> simp [wordPorts, small]
  · intro j hj
    have hi : j ≠ .wire := Ne.symm (hj .input)
    have ho : j ≠ .field i := Ne.symm (hj .out)
    simp [hi, ho]

def readWords : List (Fin (k + 2)) → FiniteRoutine (Port k)
  | [] => .ret
  | i :: is => (readWord i).followedBy (readWords is)

private def afterRead (s : Stacks (Port k)) (data : Fin (k + 2) → List Bool)
    (is : List (Fin (k + 2))) (tail : List Bool) : Stacks (Port k)
  | .wire => tail
  | .field i => if i ∈ is then data i ++ s (.field i) else s (.field i)
  | p => s p

private theorem readWords_runs (data : Fin (k + 2) → List Bool) (hdata : ∀ i, (data i).length = w)
    (is : List (Fin (k + 2))) (hd : is.Nodup) (s : Stacks (Port k)) (tail : List Bool)
    (hin : s .wire = is.flatMap data ++ tail) (hw : s .width = List.replicate w true)
    (ht : s .tmp = []) :
    (readWords is).Runs (is.length * (6 * w + 2) + 1) s (afterRead s data is tail) := by
  induction is generalizing s with
  | nil =>
    have he : afterRead s data [] tail = s := by
      funext p
      cases p <;> simp_all [afterRead]
    rw [he, List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact Routine.runs_ret s
  | cons i is ih =>
    let rest := is.flatMap data ++ tail
    let mid := Function.update (Function.update s .wire rest) (.field i) (data i ++ s (.field i))
    have first : (readWord i).Runs (6 * w + 2) s mid := by
      rw [← hdata i]
      exact readWord_runs i s (data i) rest (by simpa [rest, List.append_assoc] using hin)
        (by simpa [hdata] using hw) ht
    obtain ⟨hni, hdis⟩ := List.nodup_cons.mp hd
    have last := ih hdis mid (by simp [mid, rest])
      (by simpa [mid] using hw) (by simpa [mid] using ht)
    have he : afterRead mid data is tail = afterRead s data (i :: is) tail := by
      funext p
      cases p with
      | field j => by_cases hj : j = i <;> simp_all [afterRead, mid]
      | wire | tag | width | tmp => simp [afterRead, mid]
    rw [he] at last
    rw [List.length_cons, Nat.add_mul, Nat.one_mul,
      show is.length * (6 * w + 2) + (6 * w + 2) + 1 =
        (6 * w + 2) + (is.length * (6 * w + 2) + 1) by omega]
    exact first.followedBy last

def readTag (k : ℕ) : FiniteRoutine (Port k) :=
  .ofRoutine (Routine.popCase .wire (Routine.halt false)
    (Routine.push .tag false) (Routine.push .tag true))

private theorem readTag_runs (b : Bool) (s : Stacks (Port k)) (tail : List Bool)
    (hin : s .wire = b :: tail) :
    (readTag k).Runs 2 s (Function.update (Function.update s .wire tail) .tag (b :: s .tag)) := by
  have push := Routine.runs_push (.tag : Port k) b (Function.update s .wire tail)
  simp only [Function.update_of_ne (show (Port.tag : Port k) ≠ .wire by simp)] at push
  cases b with
  | false => exact Routine.runs_popCase_false _ _ _ _ hin push
  | true => exact Routine.runs_popCase_true _ _ _ _ hin push

/-- Pop the status and then the fixed number of word fields. A missing tag or
premature end in a word reaches a rejecting halt. -/
def decode (k : ℕ) : FiniteRoutine (Port k) :=
  (readTag k).followedBy (readWords (List.finRange (k + 2)))

private theorem field_order (f : Frame w k) :
    (List.finRange (k + 2)).flatMap (fields f) = f.words.flatMap wordBits := by
  rw [List.flatMap_def, ← List.ofFn_eq_map, fields_flatten]

/-- Decode the actual checked link bits, including canonical zero PC and
registers for a halted predecessor. The width stack is restored even at width zero. -/
theorem decode_runs (f : Frame w k) (suffix : List Bool) :
    (decode k).Runs ((k + 2) * (6 * w + 2) + 3)
      (incoming k w (f.bits ++ suffix)) (bank f suffix) := by
  let raw := incoming k w (f.bits ++ suffix)
  let tail := f.words.flatMap wordBits ++ suffix
  let mid := Function.update (Function.update raw .wire tail) .tag [f.halted]
  have first : (readTag k).Runs 2 raw mid := readTag_runs f.halted raw tail rfl
  have last := readWords_runs (fields f) (fields_length f) (List.finRange (k + 2))
    (List.nodup_finRange _) mid suffix (by simp [mid, tail, field_order])
    (by simp [mid, raw, incoming]) (by simp [mid, raw, incoming])
  have he : afterRead mid (fields f) (List.finRange (k + 2)) suffix = bank f suffix := by
    funext p
    cases p <;> simp [afterRead, bank, mid, raw, incoming]
  rw [he, List.length_finRange] at last
  rw [show (k + 2) * (6 * w + 2) + 3 = 2 + ((k + 2) * (6 * w + 2) + 1) by omega]
  exact first.followedBy last

def prependWords : List (Fin (k + 2)) → FiniteRoutine (Port k)
  | [] => .ret
  | i :: is => (prependWords is).followedBy (SuccessorFields.prependCopy (.field i) .wire .tmp)

private theorem prependWords_runs (is : List (Fin (k + 2))) (s : Stacks (Port k))
    (ht : s .tmp = []) (hw : ∀ i, (s (.field i)).length = w) :
    (prependWords is).Runs (is.length * (5 * w + 2) + 1) s
      (Function.update s .wire (is.flatMap (fun i => s (.field i)) ++ s .wire)) := by
  induction is with
  | nil =>
    simp only [prependWords, List.length_nil, Nat.zero_mul, Nat.zero_add, List.flatMap_nil,
      List.nil_append, Function.update_eq_self]
    exact Routine.runs_ret s
  | cons i is ih =>
    let tail := is.flatMap (fun j => s (.field j)) ++ s .wire
    let mid := Function.update s .wire tail
    have first : (prependWords is).Runs (is.length * (5 * w + 2) + 1) s mid := ih
    have last := SuccessorFields.prependCopy_runs (Port.field i) .wire .tmp
      (by simp) (by simp) (by simp) mid (by simpa [mid] using ht)
    simp only [mid, Function.update_of_ne (show Port.field i ≠ .wire by simp), hw,
      Function.update_self, Function.update_idem] at last
    rw [List.length_cons, Nat.add_mul, Nat.one_mul,
      show is.length * (5 * w + 2) + (5 * w + 2) + 1 =
        is.length * (5 * w + 2) + 1 + (5 * w + 2) by omega]
    simp only [List.flatMap_cons, List.append_assoc]
    exact first.followedBy last

/-- Restore each source field while serializing onto the outgoing link, then prepend the status. -/
def serialize (k : ℕ) : FiniteRoutine (Port k) :=
  (prependWords (List.finRange (k + 2))).followedBy (SuccessorFields.prependCopy .tag .wire .tmp)

/-- The outgoing wire contains the canonical successor frame followed by its original suffix. -/
theorem serialize_runs (f : Frame w k) (suffix : List Bool) :
    (serialize k).Runs ((k + 2) * (5 * w + 2) + 8) (bank f suffix)
      (Function.update (bank f suffix) .wire (f.bits ++ suffix)) := by
  let mid := Function.update (bank f suffix) .wire (f.words.flatMap wordBits ++ suffix)
  have first : (prependWords (List.finRange (k + 2))).Runs
      ((k + 2) * (5 * w + 2) + 1) (bank f suffix) mid := by
    simpa only [List.length_finRange, bank, field_order, mid] using
      prependWords_runs (List.finRange (k + 2)) (bank f suffix) rfl (fields_length f)
  have last := SuccessorFields.prependCopy_runs (Port.tag : Port k) .wire .tmp
    (by simp) (by simp) (by simp) mid (by simp [mid, bank])
  simpa [serialize, mid, bank, Frame.bits, Nat.add_assoc] using first.followedBy last

end TeamTapeHandoff.Codec

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeHandoffLink
section
/-!
# Physical sender and receiver on a shared team link

The sender builds its message from the local field stacks before comparing it
with the guessed link. At the other endpoint the receiver reads those same
shared bits before the next part of its incident stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff.Link

open VPVNP.RAMTape

variable {w k : ℕ}

/-- The codec workspace and the independent incoming guess of the outgoing wire. -/
abbrev Port (k : ℕ) := Codec.Port k ⊕ Unit

/-- The fixed states of the sender's word serializer and bit comparison. -/
abbrev State (k : ℕ) := (Codec.serialize k).State ⊕ CompareState

def afterWrite : Option (Codec.serialize k).State → State k
  | some q => .inl q
  | none => .inr (.left true)

def comparePort : Bool → Port k
  | false => .inl .wire
  | true => .inr ()

private theorem comparePort_injective : Function.Injective (@comparePort k) := by
  intro x y h
  cases x <;> cases y <;> first | rfl | cases h

/-- The sender serializes the locally computed fields onto its wire workspace,
then compares that stack with the physical candidate until the first end test. -/
def sender (k : ℕ) : StackCode (Port k) (State k)
  | .inl q => ((Codec.serialize k).body.code q).rename Sum.inl afterWrite
  | .inr q => (compareCode q).rename comparePort Sum.inr

/-- Workspace with the local successor fields and the physical guess on a separate stack. -/
def senderBank (f : Frame w k) (raw : List Bool) : Stacks (Port k) :=
  Sum.elim (Codec.bank f []) (fun _ => raw)

/-- Sender execution starts at the entry instruction of the width-independent serializer. -/
def entry (k : ℕ) : State k := .inl (Codec.serialize k).body.entry

/-- Every raw guess, including a truncated or overlong one, reaches the comparison outcome
after the stated number of bit instructions. Only the wire and guess stacks may be consumed. -/
theorem sender_run (f : Frame w k) (raw : List Bool) :
    ∃ out, StackRuns (sender k)
      ((k + 2) * (5 * w + 2) + 8 + (2 * min (1 + (k + 2) * w) raw.length + 2))
      (entry k) (senderBank f raw) (.inr (.done (decide (f.bits = raw)))) out ∧
      ∀ p : Codec.Port k, p ≠ .wire → out (.inl p) = Codec.bank f [] p := by
  let start := senderBank f raw
  let staged := Function.update (Codec.bank f []) .wire f.bits
  let mid : Stacks (Port k) := Sum.elim staged (fun _ => raw)
  have serialize := Codec.serialize_runs f []
  rw [List.append_nil] at serialize
  have first := serialize.lift (target := sender k) Sum.inl Sum.inl_injective
    afterWrite start (fun q h => by cases q <;> first | rfl | contradiction)
  have hstart : installStacks Sum.inl start (Codec.bank f []) = start :=
    installStacks_eq Sum.inl_injective start _ (fun _ => rfl)
  have hmid : installStacks Sum.inl start staged = mid := by
    apply installStacks_frame (target := mid) (small := staged) Sum.inl_injective (fun _ => rfl)
    intro p hp
    cases p with
    | inl p => exact (hp p rfl).elim
    | inr => rfl
  rw [hstart, hmid] at first
  obtain ⟨lastStacks, comparison⟩ := outgoing_checked f raw
  have last := comparison.lift (target := sender k) comparePort comparePort_injective
    Sum.inr mid (fun _ _ => rfl)
  have hcmp := installStacks_eq comparePort_injective mid (streams f.bits raw)
    (fun b => by
      cases b with
      | false => exact Function.update_self .wire f.bits (Codec.bank f [])
      | true => rfl)
  rw [hcmp] at last
  refine ⟨_, first.trans last, ?_⟩
  intro p hp
  have outside : ∀ b, comparePort b ≠ Sum.inl p := by
    intro b
    cases b <;> simp [comparePort, hp.symm]
  rw [installStacks_outside _ _ outside]
  exact Function.update_of_ne hp ..

/-- A physical guess admits an accepting sender execution exactly when it equals
the locally prescribed frame, including the zero PC and registers at a halt. -/
theorem sender_accept_iff (f : Frame w k) (raw : List Bool) :
    (∃ t out, StackRuns (sender k) t (entry k) (senderBank f raw) (.inr (.done true)) out) ↔
      f.bits = raw := by
  obtain ⟨s, run, _⟩ := sender_run f raw
  constructor
  · rintro ⟨t, out, accept⟩
    let bound := (k + 2) * (5 * w + 2) + 8 + (2 * min (1 + (k + 2) * w) raw.length + 2)
    have a := accept.paths (bound + 1)
    have b := run.paths (t + 1)
    rw [show bound + 1 + t = t + 1 + bound by omega, b] at a
    simpa [stackPaths, sender, compareCode, StackOp.rename] using a
  · intro h
    exact ⟨_, s, by simpa only [h, decide_true] using run⟩

/-- The actual accepting sender branch determines every field read by the next endpoint,
leaves its incident suffix available, and allows just one typed interpretation of the guess. -/
theorem receiver_of_accept (f : Frame w k) (raw suffix : List Bool) {t : ℕ}
    {out : Stacks (Port k)} (accept : StackRuns (sender k) t (entry k) (senderBank f raw)
      (.inr (.done true)) out) :
    (Codec.decode k).Runs ((k + 2) * (6 * w + 2) + 3)
        (Codec.incoming k w (raw ++ suffix)) (Codec.bank f suffix) ∧
      ∃! g : Frame w k, g.bits = raw := by
  have he := (sender_accept_iff f raw).mp ⟨t, out, accept⟩
  exact ⟨he ▸ Codec.decode_runs f suffix, unique_frame_on_link raw f he⟩

/-- A raw halt with a separately supplied PC, register file and timestamp passes the
physical sender check exactly for the canonical zeros and the prescribed elapsed time. -/
theorem halted_candidate_iff (pc ticks guessTime : VPVNP.BurstRAM.Word w)
    (regs : Fin k → VPVNP.BurstRAM.Word w) :
    let f : Frame w k := .accepted ticks
    let raw := true :: (Frame.live pc regs guessTime).words.flatMap VPVNP.BurstRAM.wordBits
    (∃ t out, StackRuns (sender k) t (entry k) (senderBank f raw) (.inr (.done true)) out) ↔
      pc = 0 ∧ regs = (fun _ => 0) ∧ guessTime = ticks := by
  intro f raw
  rw [sender_accept_iff]
  constructor
  · intro h
    have he : (Frame.live 0 (fun _ : Fin k => 0) ticks).bits =
        (Frame.live pc regs guessTime).bits := by
      apply congrArg (List.cons false)
      simpa only [f, Frame.words, List.ofFn_const] using (List.cons.inj h).2
    obtain ⟨hpc, hregs, htime⟩ := Frame.live.inj (Frame.bits_injective he)
    exact ⟨hpc.symm, hregs.symm, htime.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp only [f, raw, Frame.bits, Frame.halted, Frame.words, List.ofFn_const]

end TeamTapeHandoff.Link

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamWordAssignments
section
/-! # Overwriting words between the RAM registers and physical probe slots

Clearing the destination and prepending a preserved source copies one complete word in
its original little-endian order. Sequencing the copies leaves the common scratch empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamWords

open VPVNP.RAMTape VPVNP.SliceArithmetic.CallClear

variable {K : Type} [DecidableEq K]

/-- Overwrite a separate destination by the complete source word. -/
def assign (src dst tmp : K) : FiniteRoutine K :=
  (clear dst).followedBy (SuccessorFields.prependCopy src dst tmp)

/-- A complete copy is linear in the old destination length and source word width. -/
theorem assign_runs (src dst tmp : K) (hd : src ≠ dst) (ht : src ≠ tmp) (dt : dst ≠ tmp)
    (s : Stacks K) (blank : s tmp = []) :
    (assign src dst tmp).Runs ((s dst).length + 5*(s src).length + 3) s
      (Function.update s dst (s src)) := by
  have a := clear_runs dst s
  have b := SuccessorFields.prependCopy_runs src dst tmp hd ht dt (Function.update s dst [])
    (by simpa [dt.symm] using blank)
  simpa only [assign, Function.update_of_ne hd, Function.update_self, Function.update_idem, List.append_nil,
    show (s dst).length + 1 + (5*(s src).length+2) = (s dst).length+5*(s src).length+3 by omega] using
    a.followedBy b

end TeamWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamBurstProbeGuard
section
/-! # Checking a burst probe against its cap and address space

The controller preserves all three RAM operands. It consumes their temporary copies in
little-endian order, subtracting the requested length from the cap and adding it to
the starting address. A carry out of the address sum is legal precisely when every
lower sum bit was zero, so a half-open interval may end at the address-space boundary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstGuard

open VPVNP RAMTape BurstRAM TapeWord

/-- Original operands, their disposable copies, the common copy scratch, and the verdict stack. -/
inductive Port
  | address | length | cap | addressCopy | lengthCopy | capCopy | temp | flag
  deriving DecidableEq

instance : Fintype Port := derive_fintype% Port

/-- Three one-bit registers carried from a less significant column to the next. -/
structure Flags where
  carry : Bool
  nonzero : Bool
  borrow : Bool
  deriving DecidableEq, Fintype

def initial : Flags := ⟨false, false, false⟩

def next (f : Flags) (a q c : Bool) : Flags :=
  let digit := addBit f.carry a q
  ⟨digit.2, f.nonzero || digit.1, (subBit f.borrow c q).2⟩

def ok (f : Flags) : Bool := !f.borrow && !(f.carry && f.nonzero)

private def test (f : Flags) (as qs cs : List Bool) : Prop :=
  value qs + f.borrow.toNat ≤ value cs ∧
    value as + value qs + f.carry.toNat + f.nonzero.toNat ≤ 2^as.length

private instance (f : Flags) (as qs cs : List Bool) : Decidable (test f as qs cs) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem subtract_column (b q c : Bool) (x y : ℕ) :
    q.toNat + 2*x + b.toNat ≤ c.toNat + 2*y ↔ x + (subBit b c q).2.toNat ≤ y := by
  cases b <;> cases q <;> cases c <;> simp [subBit] <;> omega

private theorem add_column (k z a q : Bool) (x y limit : ℕ) :
    a.toNat + 2*x + (q.toNat + 2*y) + k.toNat + z.toNat ≤ limit*2 ↔
      x + y + (addBit k a q).2.toNat + (z || (addBit k a q).1).toNat ≤ limit := by
  cases k <;> cases z <;> cases a <;> cases q <;> simp [addBit] <;> omega

private theorem test_cons (f : Flags) (a q c : Bool) (as qs cs : List Bool) :
    test f (a :: as) (q :: qs) (c :: cs) ↔ test (next f a q c) as qs cs := by
  simp only [test, next, value, List.length_cons, pow_succ, subtract_column, add_column]

private theorem ok_nil (f : Flags) : ok f = decide (test f [] [] []) := by
  obtain ⟨a,b,c⟩ := f
  cases a <;> cases b <;> cases c <;> decide

inductive Phase
  | address (f : Flags)
  | length (f : Flags) (a : Bool)
  | cap (f : Flags) (a q : Bool)
  | finish (b : Bool)
  deriving Fintype

def readCopies : Routine Port Phase where
  entry := .address initial
  code
    | .address f => .pop .addressCopy fun v => some (v.elim (.finish (ok f)) (.length f))
    | .length f a => .pop .lengthCopy fun v => some (v.elim (.finish false) (.cap f a))
    | .cap f a q => .pop .capCopy fun v => some (v.elim (.finish false) (fun c => .address (next f a q c)))
    | .finish b => .push .flag b none

def frame (s : Stacks Port) (as qs cs flags : List Bool) : Stacks Port
  | .addressCopy => as | .lengthCopy => qs | .capCopy => cs | .flag => flags
  | k => s k

private theorem write_address (s : Stacks Port) (as qs cs fs bits : List Bool) :
    Function.update (frame s as qs cs fs) .addressCopy bits = frame s bits qs cs fs := by
  funext i; cases i <;> rfl

private theorem write_length (s : Stacks Port) (as qs cs fs bits : List Bool) :
    Function.update (frame s as qs cs fs) .lengthCopy bits = frame s as bits cs fs := by
  funext i; cases i <;> rfl

private theorem write_cap (s : Stacks Port) (as qs cs fs bits : List Bool) :
    Function.update (frame s as qs cs fs) .capCopy bits = frame s as qs bits fs := by
  funext i; cases i <;> rfl

private theorem write_flag (s : Stacks Port) (as qs cs fs bits : List Bool) :
    Function.update (frame s as qs cs fs) .flag bits = frame s as qs cs bits := by
  funext i; cases i <;> rfl

private theorem read_runs (s : Stacks Port) (flags : List Bool) (f : Flags) (as qs cs : List Bool)
    (hq : as.length = qs.length) (hc : as.length = cs.length) :
    StackRuns readCopies.standalone (3*as.length+2) (some (.address f)) (frame s as qs cs flags)
      none (frame s [] [] [] (decide (test f as qs cs) :: flags)) := by
  induction as generalizing f qs cs with
  | nil =>
    cases qs <;> cases cs <;> simp_all only [List.length_cons, List.length_nil, Nat.zero_ne_add_one]
    refine .cons (.pop rfl) (.cons (.push rfl) ?_)
    simp only [frame, write_address, write_flag, List.tail_nil, ok_nil]
    exact .nil ..
  | cons a as ih =>
    cases qs with
    | nil => simp at hq
    | cons q qs =>
      cases cs with
      | nil => simp at hc
      | cons c cs =>
        rw [List.length_cons, show 3*(as.length+1)+2 = ((3*as.length+2)+1)+1+1 by omega]
        refine .cons (.pop rfl) (.cons (.pop rfl) (.cons (.pop rfl) ?_))
        simp only [frame, write_address, write_length, write_cap, List.head?_cons, List.tail_cons, Option.elim_some]
        simpa only [test_cons] using ih (next f a q c) qs cs (Nat.succ.inj hq) (Nat.succ.inj hc)

/-- Fixed finite routine for validating one burst. It pushes one decision bit. -/
def program : FiniteRoutine Port :=
  (((SuccessorFields.prependCopy .address .addressCopy .temp).followedBy
     (SuccessorFields.prependCopy .length .lengthCopy .temp)).followedBy
     (SuccessorFields.prependCopy .cap .capCopy .temp)).followedBy (.ofRoutine readCopies)

/-- Input representation for the guard, including all four initially empty work stacks. -/
structure Ready {w : ℕ} (a q c : Word w) (s : Stacks Port) : Prop where
  /-- Little-endian address. -/
  address : s .address = wordBits a
  /-- Little-endian requested length. -/
  length : s .length = wordBits q
  /-- Little-endian public cap. -/
  cap : s .cap = wordBits c
  /-- No pending address-copy bits. -/
  addressCopy : s .addressCopy = []
  /-- No pending length-copy bits. -/
  lengthCopy : s .lengthCopy = []
  /-- No pending cap-copy bits. -/
  capCopy : s .capCopy = []
  /-- The shared copy scratch is clean. -/
  temp : s .temp = []

/-- The complete physical guard costs exactly eighteen instructions per bit and eight
instructions for empty scans and the verdict. The sole change to the bank is the new flag. -/
theorem runs {w : ℕ} (a q c : Word w) (s : Stacks Port) (h : Ready a q c s) :
    program.Runs (18*w+8) s
      (Function.update s .flag (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w) :: s .flag)) := by
  let as := wordBits a
  let qs := wordBits q
  let cs := wordBits c
  let fs := s .flag
  have clean : frame s [] [] [] fs = s := by
    funext i; cases i <;> first | rfl | exact h.addressCopy.symm | exact h.lengthCopy.symm | exact h.capCopy.symm
  have h1 := SuccessorFields.prependCopy_runs Port.address .addressCopy .temp (by decide) (by decide)
    (by decide) (frame s [] [] [] fs) h.temp
  have h2 := SuccessorFields.prependCopy_runs Port.length .lengthCopy .temp (by decide) (by decide)
    (by decide) (frame s as [] [] fs) h.temp
  have h3 := SuccessorFields.prependCopy_runs Port.cap .capCopy .temp (by decide) (by decide)
    (by decide) (frame s as qs [] fs) h.temp
  simp only [frame, write_address, h.address, length_wordBits, List.append_nil] at h1
  simp only [frame, write_length, h.length, length_wordBits, List.append_nil] at h2
  simp only [frame, write_cap, h.cap, length_wordBits, List.append_nil] at h3
  have h4 := read_runs s fs initial as qs cs (by simp [as, qs]) (by simp [as, cs])
  have he : test initial as qs cs ↔ q.val ≤ c.val ∧ a.val+q.val ≤ 2^w := by
    simp [test, initial, as, qs, cs, value_wordBits]
  have h4' : (FiniteRoutine.ofRoutine readCopies).Runs (3*w+2) (frame s as qs cs fs)
      (frame s [] [] [] (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w) :: fs)) := by
    change StackRuns readCopies.standalone (3*w+2) (some (.address initial)) _ none _
    simpa only [as, length_wordBits, he] using h4
  have all := ((h1.followedBy h2).followedBy h3).followedBy h4'
  rw [← write_flag s [] [] [] fs (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w) :: fs), clean] at all
  simpa only [program, show 5*w+2+(5*w+2)+(5*w+2)+(3*w+2) = 18*w+8 by omega] using all

/-- Every continuation receives the decision and the exact remaining fuel. -/
theorem allStops {w : ℕ} (a q c : Word w) (s : Stacks Port) (h : Ready a q c s)
    (cont : ℕ → Stacks Port → Prop) (fuel : ℕ) :
    program.body.AllStops cont (fuel+(18*w+8)) s ↔
      cont fuel (Function.update s .flag (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w) :: s .flag)) :=
  (runs a q c s h).allStops_iff cont fuel

end TeamBurstGuard

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeIdentity
section
/-!
# Antipodal equality wires as ordinary sums of edge networks

This is Lemma 8.1 of the border circuit manuscript. Each supply label names a
vertex and a coordinate. Thus both orientations of an edge are available. A
selected supply has nonzero width on only its named edge. The spectral comparison
produces an ordinary sum of local linear maps, over the original coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open VPVNP VPVNP.MotifBase VPVNP.WireTensor

/-- A directed cube edge. The corresponding equality wire can be used in either orientation. -/
abbrev Edge (a : ℕ) := Vertex a × Fin a

/-- The head of a directed edge at its toggled coordinate. -/
def head {a : ℕ} (e : Edge a) := e.1 + step e.2

/-- The width profile that assigns all its bits to one edge. -/
def onEdge {a : ℕ} (s : ℕ) (e j : Edge a) : ℕ := if j = e then s else 0

private theorem colors_constant {a : ℕ} (c : Vertex a → Fin 2)
    (hedge : ∀ e : Edge a, c e.1 = c (head e)) (i j : Vertex a) : c i = c j := by
  have invariant (w : Vertex a) : ∀ x, c x = c (x+w) := by
    refine Pi.single_induction (fun w : Vertex a ↦ ∀ x, c x = c (x+w)) w ?_ ?_ ?_
    · simp
    · intro w z hw hz x
      exact (hw x).trans (by simpa only [add_assoc] using hz (x+w))
    · intro i v
      rcases (show ∀ v : ZMod 2, v = 0 ∨ v = 1 by decide) v with rfl | rfl
      · simp
      · intro x; exact hedge (x,i)
  simpa only [add_sub_cancel] using invariant (j-i) i

private theorem strict_on_edge (k : Type*) [Field k] (n b s : ℕ)
    (hs : b * ((2 : ℝ)^n * Real.sqrt (n+1)) < s) :
    StrictAtSpectrum k (@start n) (@stop n) Prod.fst head (fun _ ↦ b) (onEdge s) := by
  classical
  intro F
  let d (e : Edge (n+1)) := F.wireDistance e.1 (head e)
  obtain ⟨e, _, he⟩ := Finset.exists_max_image (Finset.univ : Finset (Edge (n+1))) d
    Finset.univ_nonempty
  have hm : 0 < d e := by
    obtain ⟨j, hj⟩ := F.exists_pos_connected_wireDistance Prod.fst head colors_constant
    exact hj.trans_le (he j (Finset.mem_univ _))
  obtain ⟨X, _, hc, f, hdist⟩ := F.catZero_embedding
  have hb := antipodal_distance_le n hc f hm.le (fun x i ↦ by
    rw [hdist]; exact he (x,i) (Finset.mem_univ _))
  simp_rw [hdist] at hb
  refine ⟨e, ?_⟩
  rw [← Finset.mul_sum]
  calc
    _ ≤ (b : ℝ) * (2^n * Real.sqrt (n+1) * d e) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ < (s : ℝ) * d e := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hs hm
    _ = _ := by simp [onEdge, d]

/-- Arbitrarily large block widths admit the cube identity. The term index consists of
one of `K` copies and `h` edges, whose local maps appear in an ordinary sum.
Selector and edge width are bounded separately as in Lemma 8.1. -/
theorem antipodal_wire_identity (k : Type*) [Field k] (n B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ b h K s : ℕ, B ≤ h * b ∧ 0 < h * b ∧ 1 ≤ K ∧
      BaseIdentity k (@start n) (@stop n) Prod.fst head (fun _ ↦ b) (onEdge s) K h ∧
      (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η * (h*b : ℕ) ∧
      ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
        2 * 2^n * Real.sqrt (n+1) * (h*b : ℕ) := by
  classical
  let A := (2 : ℝ)^n * Real.sqrt (n+1)
  have hA : 1 ≤ A := by
    apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) _
    exact (Real.one_le_sqrt).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let s₀ := ⌊A⌋₊ + 1
  have hs₀ : A < (s₀ : ℝ) := by
    simpa only [s₀, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one A
  have hupper : (s₀ : ℝ) ≤ 2 * A := by
    simp only [s₀, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (zero_le_one.trans hA), hA]
  let width (t : ℕ) := t * (B+1)
  have identities (t : ℕ) : ∃ K : ℕ, 1 ≤ K ∧
      (0 < t → ∀ h, BaseIdentity k (@start n) (@stop n) Prod.fst head
        (fun _ ↦ width t) (onEdge (width t * s₀)) K h) := by
    by_cases ht : 0 < t
    · have hw : 0 < width t := Nat.mul_pos ht (by omega)
      have hs : (width t : ℝ) * A < (width t * s₀ : ℕ) := by
        exact_mod_cast (mul_lt_mul_of_pos_left hs₀ (Nat.cast_pos.mpr hw))
      obtain ⟨K, hK, hid⟩ := uniform_base_identity (@start n) (@stop n) Prod.fst head
        (fun _ : Unit ↦ fun _ ↦ width t) (onEdge (width t * s₀))
        (fun _ ↦ strict_on_edge k n _ _ hs)
      exact ⟨K, hK, fun _ ↦ hid ()⟩
    · exact ⟨1, le_rfl, fun h ↦ (ht h).elim⟩
  choose K hK hid using identities
  obtain ⟨t, h, ht, hh, hsel⟩ := MotifWidths.exists_selector_block (B+1)
    (Fintype.card (Edge (n+1))) (by omega) K hη
  have hw : 0 < width t := Nat.mul_pos ht (by omega)
  have hbw : B ≤ width t :=
    (Nat.le_succ B).trans (Nat.le_mul_of_pos_left _ ht)
  refine ⟨width t, h, K t, width t * s₀, hbw.trans (Nat.le_mul_of_pos_left _ hh),
    Nat.mul_pos hh hw, hK t, hid t ht h, ?_, ?_⟩
  · change (MotifWidths.selectorBits _ _ _ : ℝ) ≤ η * (h * (t * (B+1)) : ℕ)
    push_cast
    simpa only [Nat.cast_add, Nat.cast_one] using ((div_lt_iff₀ (by positivity)).mp hsel).le
  · intro σ
    have total : (∑ e, payload (onEdge (width t * s₀)) σ e) = h * (width t * s₀) := by
      unfold payload
      rw [Finset.sum_comm]
      simp [onEdge]
    rw [← Nat.cast_sum, total]
    push_cast
    change (h : ℝ) * ((width t : ℝ) * s₀) ≤ _
    calc
      _ ≤ (h : ℝ) * ((width t : ℝ) * (2 * A)) := by gcongr
      _ = _ := by dsimp [A]; ring

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTableSpecialization
section
/-!
# Integral equations for a fixed cube identity

The local maps in Lemma 8.1 are a finite array of constants. Each input
coefficient of the identity gives one integral polynomial equation in
these constants. Their specialization preserves the chosen widths,
summand counts, and local table positions simultaneously.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open VPVNP.WireTensor VPVNP.MotifBase MvPolynomial
open scoped BigOperators Classical

/-- The copy and ordered sequence of cube edges selecting an ordinary summand. -/
abbrev Selector (n K h : ℕ) := Fin K × (Fin h → Edge (n+1))

/-- Endpoint words incident to one site of a binary wire topology. -/
abbrev PortWords {I V : Type} (a b : I → V) (w : I → ℕ) (v : V) :=
  ((i : I) → v = a i → Fin (2 ^ w i)) × ((i : I) → v = b i → Fin (2 ^ w i))

/-- The local input basis of the antipodal binary-wire tensor. -/
abbrev DemandBasis (n b h : ℕ) := PortWords (@start n) (@stop n) (fun _ => h*b)

/-- The local basis for the supply edges of one ordinary summand. -/
abbrev SupplyBasis {n K h : ℕ} (s : ℕ) (u : Selector n K h) :=
  PortWords (@Prod.fst (Vertex (n+1)) (Fin (n+1))) head (payload (onEdge s) u.2)

/-- An address in one of the actual local matrices chosen for Lemma 8.1. -/
abbrev TableEntry (n b h K s : ℕ) :=
  Σ u : Selector n K h, Σ v : Vertex (n+1), DemandBasis n b h v × SupplyBasis s u v

/-- All local matrix positions form a fixed finite alphabet of gadget labels. -/
noncomputable instance tableEntryFintype (n b h K s : ℕ) : Fintype (TableEntry n b h K s) := by
  let (v : Vertex (n+1)) : Fintype (DemandBasis n b h v) :=
    (binaryWires (k := ℤ) (@start n) (@stop n) (fun _ => h*b)).finiteBasis v
  let (u : Selector n K h) (v : Vertex (n+1)) : Fintype (SupplyBasis s u v) :=
    (binaryWires (k := ℤ) Prod.fst head (payload (onEdge s) u.2)).finiteBasis v
  unfold TableEntry
  infer_instance

variable {n b h K s : ℕ} {R : Type*} [CommRing R]

/-- The product of all old wire equalities is a zero-one integer tensor. -/
noncomputable def targetCoeff (a : ∀ v, DemandBasis n b h v) : ℤ :=
  ∏ i, if (a (start i)).1 i rfl = (a (stop i)).2 i rfl then 1 else 0

private theorem targetCoeff_cast (a : ∀ v, DemandBasis n b h v) :
    (Int.castRingHom R) (targetCoeff a) =
      (binaryWires (k := R) (@start n) (@stop n) (fun _ => h*b)).coeff a := by
  rw [targetCoeff, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  split <;> simp_all

/-- Evaluation of one ordinary summand uses one shared index per supply edge. -/
noncomputable def term (x : TableEntry n b h K s → R) (u : Selector n K h)
    (a : ∀ v, DemandBasis n b h v) : R := by
  letI : DecidableEq (Edge (n+1)) := Classical.decEq _
  exact ∑ z : ∀ e : Edge (n+1), Fin (2 ^ payload (onEdge s) u.2 e),
    ∏ v, x ⟨u,v,a v,edgeAssignment Prod.fst head z v⟩

private theorem local_eq_term (x : TableEntry n b h K s → R) (u : Selector n K h)
    (a : ∀ v, DemandBasis n b h v) :
    @applyLocal R (Vertex (n+1)) _ _ (SupplyBasis s u) (DemandBasis n b h)
      (binaryWires (k := R) Prod.fst head (payload (onEdge s) u.2)).finiteBasis
      (fun v i z => x ⟨u,v,i,z⟩) (binaryWires (k := R) Prod.fst head (payload (onEdge s) u.2)).coeff a = term x u a :=
  applyLocal_wireNetwork Prod.fst head (fun e => Fin (2 ^ payload (onEdge s) u.2 e))
    (C := DemandBasis n b h) (fun v i z => x ⟨u,v,i,z⟩) a

/-- The fixed entry tuple satisfies the base identity coordinate by coordinate. -/
def ValidTables (x : TableEntry n b h K s → R) : Prop :=
  ∀ a : ∀ v, DemandBasis n b h v, (Int.castRingHom R) (targetCoeff a) = ∑ u, term x u a

set_option backward.isDefEq.respectTransparency false in
/-- Naming the tuple loses none of the local-map data in the base identity. -/
theorem exists_validTables_iff :
    (∃ x : TableEntry n b h K s → R, ValidTables x) ↔
      BaseIdentity R (@start n) (@stop n) Prod.fst head (fun _ => b) (onEdge s) K h := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun u v a z => x ⟨u,v,a,z⟩, ?_⟩
    funext a
    rw [Finset.sum_apply, ← targetCoeff_cast (R := R) (b := b) (h := h) a]
    have heq := hx a
    rw [heq]
    apply Finset.sum_congr _ (fun u _ => (local_eq_term x u a).symm)
    exact congrArg (@Fintype.elems (Selector n K h)) (Subsingleton.elim _ _)
  · rintro ⟨L,hL⟩
    let x : TableEntry n b h K s → R := fun i => L i.1 i.2.1 i.2.2.1 i.2.2.2
    refine ⟨x, fun a => ?_⟩
    have he := congrFun hL a
    rw [targetCoeff_cast (R := R), he, Finset.sum_apply]
    apply Finset.sum_congr _ (fun u _ => local_eq_term x u a)
    exact congrArg (@Fintype.elems (Selector n K h)) (Subsingleton.elim _ _)

/-- One integral equation per demand-tensor coordinate. Its variables are the
matrix positions, so even equal-valued entries retain distinct addresses. -/
noncomputable def tableEquation (K s : ℕ) (a : ∀ v, DemandBasis n b h v) :
    MvPolynomial (TableEntry n b h K s) ℤ :=
  C (targetCoeff a) - ∑ u : Selector n K h, term (R := MvPolynomial (TableEntry n b h K s) ℤ) X u a

private theorem eval_term (x : TableEntry n b h K s → R) (u : Selector n K h)
    (a : ∀ v, DemandBasis n b h v) :
    eval₂Hom (Int.castRingHom R) x (term (R := MvPolynomial (TableEntry n b h K s) ℤ) X u a) =
      term x u a := by
  simp only [term, map_sum, map_prod, eval₂Hom_X']

/-- The vanishing of the explicit integral equations is equivalent to the exact
ordinary tensor identity over the current coefficient ring. -/
theorem validTables_iff_equations (x : TableEntry n b h K s → R) :
    ValidTables x ↔ ∀ a, eval₂Hom (Int.castRingHom R) x (tableEquation K s a) = 0 := by
  simp only [ValidTables, tableEquation, map_sub, eval₂Hom_C, map_sum, eval_term, sub_eq_zero]

/-- Read the fixed cube matrices using one shared index per supply edge.
The right side tests every original antipodal wire and allows loops to retain
their separate endpoint slots. -/
theorem ValidTables.read {x : TableEntry n b h K s → R} (hx : ValidTables x)
    (a : ∀ v, DemandBasis n b h v) :
    (∑ u : Selector n K h, ∑ z : ∀ e : Edge (n+1), Fin (2 ^ payload (onEdge s) u.2 e),
      ∏ v, x ⟨u,v,a v,edgeAssignment Prod.fst head z v⟩) =
      ∏ i, if (a (start i)).1 i rfl = (a (stop i)).2 i rfl then (1 : R) else 0 := by
  calc
    _ = ∑ u, term x u a := by
      apply Finset.sum_congr rfl
      intro u _
      unfold term
      apply Finset.sum_congr _ fun _ _ => rfl
      exact congrArg (@Fintype.elems ((e : Edge (n+1)) → Fin (2 ^ payload (onEdge s) u.2 e)))
        (Subsingleton.elim _ _)
    _ = (Int.castRingHom R) (targetCoeff a) := (hx a).symm
    _ = _ := by simp only [targetCoeff, map_prod, apply_ite, map_one, map_zero]

/-- Specialize all local matrices without changing the underlying cube, its
ports, any edge width, or its exact ordinary sum. -/
theorem ValidTables.specialize {E : Type*} [CommRing E] {x : TableEntry n b h K s → R}
    (hx : ValidTables x) (y : TableEntry n b h K s → E)
    (hrel : ∀ q : MvPolynomial (TableEntry n b h K s) ℤ, eval₂Hom (Int.castRingHom R) x q = 0 →
      eval₂Hom (Int.castRingHom E) y q = 0) : ValidTables y :=
  (validTables_iff_equations y).mpr fun a => hrel _ ((validTables_iff_equations x).mp hx a)

/-- Joint relations of the paid shortening and cube tuple preserve the latter
as well, using the right-hand block of the same specialization. -/
theorem ValidTables.specializeWith {F E : Type*} [Field F] [Field E] {D m : ℕ}
    (e : Crossing.PaidIdentity F D m) {x : TableEntry n b h K s → F} (hx : ValidTables x)
    (y : e.Entry ⊕ TableEntry n b h K s → E)
    (hrel : ∀ q : MvPolynomial (e.Entry ⊕ TableEntry n b h K s) ℤ,
      eval₂Hom (Int.castRingHom F) (Sum.elim e.entry x) q = 0 →
      eval₂Hom (Int.castRingHom E) y q = 0) : ValidTables (y ∘ Sum.inr) := by
  apply hx.specialize
  intro q hq
  have hs := hrel (rename (Sum.inr : TableEntry n b h K s → e.Entry ⊕ TableEntry n b h K s) q)
  simpa [eval₂Hom_rename, Function.comp_def, hq] using hs

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePackets
section
/-!
# Cube packets and coordinate selection

Section 8.2 assigns every ordered label pair differing in all coordinates to its
unique binary cube. Its first coordinate fixes the orientation, leaving one bit per
remaining coordinate to index the antipodal pairs in the packet. Pairs agreeing in
some coordinate are charged separately. Averaging the new edge widths over the cuts
gives the bound (8.1).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- The two distinct symbols in one coordinate of a binary subcube, in increasing order. -/
abbrev Symbols (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

/-- A label in a product of equal alphabets. -/
abbrev Label (a d : ℕ) := Fin a → Fin d

/-- The ordered label pairs that belong to a binary cube packet. -/
abbrev FullPair (a d : ℕ) := {p : Label a d × Label a d // ∀ i, p.1 i ≠ p.2 i}

def ordered {d : ℕ} (u v : Fin d) (h : u ≠ v) : Symbols d :=
  if hlt : u < v then ⟨(u,v), hlt⟩ else ⟨(v,u), lt_of_le_of_ne (le_of_not_gt hlt) h.symm⟩

/-- Full pairs correspond to one unique binary subcube and one corner of it. -/
def fullPairEquiv (a d : ℕ) : FullPair a d ≃ (Fin a → Symbols d) × (Fin a → Bool) where
  toFun p := (fun i ↦ ordered (p.val.1 i) (p.val.2 i) (p.property i),
    fun i ↦ decide (p.val.2 i < p.val.1 i))
  invFun q :=
    ⟨(fun i ↦ if q.2 i then (q.1 i).val.2 else (q.1 i).val.1,
      fun i ↦ if q.2 i then (q.1 i).val.1 else (q.1 i).val.2),
      fun i ↦ by
        cases hi : q.2 i
        · simpa [hi] using (q.1 i).property.ne
        · simpa [hi] using (q.1 i).property.ne'⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> rcases lt_or_gt_of_ne (p.property i) with h | h <;>
      simp [ordered, h, h.not_gt]
  right_inv q := by
    rcases q with ⟨box,corner⟩
    apply Prod.ext <;> funext i <;> cases hi : corner i <;>
      simp [ordered, hi, (box i).property, (box i).property.not_gt]

/-- Every block of full-pair wires is enumerated by packet (cube, orientation, block),
antipodal pair within that packet, and bit position. -/
def packetEquiv (n d blocks b : ℕ) :
    FullPair (n+1) d × (Fin blocks × Fin b) ≃
      (((Fin (n+1) → Symbols d) × Bool) × Fin blocks) × ((Fin n → Bool) × Fin b) :=
  calc
    _ ≃ ((Fin (n+1) → Symbols d) × (Fin (n+1) → Bool)) × (Fin blocks × Fin b) :=
      (fullPairEquiv _ _).prodCongr (Equiv.refl _)
    _ ≃ ((Fin (n+1) → Symbols d) × (Bool × (Fin n → Bool))) × (Fin blocks × Fin b) :=
      ((Equiv.refl _).prodCongr (Fin.consEquiv (fun _ ↦ Bool)).symm).prodCongr (Equiv.refl _)
    _ ≃ _ := Equiv.prodAssoc .. |>.trans (by
      exact
        { toFun := fun ⟨box,⟨o,c⟩,k,j⟩ ↦ (((box,o),k),c,j)
          invFun := fun ⟨⟨⟨box,o⟩,k⟩,c,j⟩ ↦ (box,⟨o,c⟩,k,j)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })

/-- The labels sharing a coordinate with a specified source are precisely the
possible singleton destinations. -/
def singletons {a d : ℕ} (u : Label a d) : Finset (Label a d) :=
  Finset.univ.filter fun v ↦ ∃ i, v i = u i

/-- The union bound counts at most `a*d^(a-1)` singleton destinations per label. -/
theorem singleton_count {n d : ℕ} (u : Label (n+1) d) :
    (singletons u).card ≤ (n+1) * d^n := by
  let agree (i : Fin (n+1)) := Finset.univ.filter (fun v : Label (n+1) d ↦ v i = u i)
  have h (i : Fin (n+1)) : (agree i).card = d^n := by
    simpa only [agree, Fintype.piFinset_univ, Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] using Fintype.card_filter_piFinset_const_eq_of_mem
        (Finset.univ : Finset (Fin d)) i (Finset.mem_univ (u i))
  have hu : singletons u = Finset.univ.biUnion agree := by ext v; simp [singletons, agree]
  rw [hu]
  exact Finset.card_biUnion_le.trans (by simp [h])

/-- Padded singleton wires occupy at most the fraction `(n+1)/d` of all padded wires. -/
theorem singleton_fraction (n d S : ℕ) (hd : 0 < d) :
    (∑ u : Label (n+1) d, ((S * (singletons u).card : ℕ) : ℝ)) ≤
      (S * (d^(n+1))^2 : ℕ) * ((n+1 : ℕ) / (d : ℝ)) := by
  have hc : Fintype.card (Label (n+1) d) = d^(n+1) := by simp [Label]
  calc
    _ ≤ ∑ _u : Label (n+1) d, ((S * ((n+1) * d^n) : ℕ) : ℝ) :=
      Finset.sum_le_sum fun u _ ↦ by exact_mod_cast Nat.mul_le_mul_left S (singleton_count u)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
      push_cast
      rw [pow_succ (d : ℝ) n]
      field_simp [show (d : ℝ) ≠ 0 by exact_mod_cast hd.ne']

/-- If each packet edge is charged to its unique coordinate and the singleton and
selector budgets are bounded as in Section 8.2, a minimizing coordinate satisfies (8.1). -/
theorem minimizing_coordinate {n : ℕ} (edge single : Fin (n+1) → ℝ) {P d η sel : ℝ}
    (hwidth : ∑ i, edge i ≤ 2 * Real.sqrt (n+1) * P)
    (hsingle : ∀ i, single i ≤ P * ((n+1)/d))
    (hsel : sel ≤ P * η) :
    ∃ i, (∀ j, edge i + single i ≤ edge j + single j) ∧
      edge i + single i + sel ≤ P * (2 / Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin (n+1) ↦ edge i + single i) Finset.univ_nonempty
  refine ⟨i, fun j ↦ hi j (Finset.mem_univ _), ?_⟩
  have lower := Finset.sum_le_sum (s := Finset.univ) hi
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hsingle j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib] at lower upper
  have hs := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
  have hroot : 0 < Real.sqrt ((n : ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have hfirst : edge i + single i ≤ P*(2 / Real.sqrt (n+1) + (n+1)/d) := by
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < n+1 by positivity)).mp
    calc
      _ ≤ _ := lower
      _ ≤ 2 * Real.sqrt (n+1) * P + (n+1)*(P*((n+1)/d)) := add_le_add hwidth upper
      _ = _ := by
        have hr : 2 * Real.sqrt (n+1) = (n+1) * (2 / Real.sqrt (n+1)) := by
          field_simp
          linarith only [hs]
        rw [hr]; ring
  linarith only [hfirst, hsel]

/-- Every antipodal pair meets both selected symbol groups of its binary packet. -/
theorem packet_meets_group {a d : ℕ} (p : FullPair a d) (i : Fin a) (s : Fin d) :
    let box := ((fullPairEquiv a d) p).1 i
    (s = box.val.1 ∨ s = box.val.2) ↔ s = p.val.1 i ∨ s = p.val.2 i := by
  dsimp [fullPairEquiv]
  rcases lt_or_gt_of_ne (p.property i) with h | h
  · simp [ordered,h]
  · simp [ordered,h.not_gt,or_comm]

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupPacketFormat
section
/-! # Fixed packet identities for group assignment over a field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open VPVNP VPVNP.MotifBase

universe u

/-- One admissible cube packet format, chosen before the processor length. -/
structure PacketFormat (F : Type u) [Field F] (n : ℕ) (η : ℝ) where
  /-- Width of a base antipodal word. -/
  b : ℕ
  /-- Number of supply-edge choices. -/
  h : ℕ
  /-- Number of copies of the packet tables. -/
  K : ℕ
  /-- Width of each selected supply edge. -/
  s : ℕ
  /-- The repeated block contains wires. -/
  blockPositive : 0 < h*b
  /-- There is a legal choice of the table copy. -/
  copiesPositive : 1 ≤ K
  /-- The packet implements the ordinary antipodal-wire identity over this field. -/
  identity : BaseIdentity F (@start n) (@stop n) Prod.fst head (fun _ => b) (onEdge s) K h
  /-- Fixed-width selector words fit the prescribed tolerance. -/
  selector : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η*(h*b : ℕ)
  /-- Each selected summand meets the cube-edge width estimate. -/
  width : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
    2*2^n*Real.sqrt (n+1)*(h*b : ℕ)

/-- The fixed shared-to-raw expansion bound used in the group histogram. -/
def PacketFormat.expansion {F : Type u} [Field F] {n : ℕ} {η : ℝ} (p : PacketFormat F n η) :=
  p.h*p.s+MotifWidths.selectorBits p.K (Fintype.card (Edge (n+1))) p.h+1

/-- The local expansion constant pays for every selected bit and its complete selector. -/
theorem PacketFormat.expansion_le {F : Type u} [Field F] {n : ℕ} {η : ℝ} (p : PacketFormat F n η) :
    p.h*p.s+MotifWidths.selectorBits p.K (Fintype.card (Edge (n+1))) p.h ≤
      p.expansion*(2^n*(p.h*p.b)) :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos (by decide) _) p.blockPositive))

/-- A single power-of-two dimension and positive tolerance suffice for all
fields. Within each field, an admissible packet block can be chosen arbitrarily
large before specifying the native processor length. -/
theorem exists_packet_format :
    ∃ n k : ℕ, ∃ η : ℝ, n+1 = 2^k ∧ 0 < η ∧ 100*(2/Real.sqrt (n+1)+η) < 1/10^6 ∧
      ∀ (F : Type u) [Field F] (B : ℕ), ∃ p : PacketFormat F n η, B ≤ p.h*p.b := by
  obtain ⟨k,η,hη,rate⟩ := TeamScales.exists_cube_dimension
  let n := 2^k-1
  have dim : n+1 = 2^k := by have h := pow_pos (by decide : 0 < 2) k; dsimp only [n]; omega
  have dimR : (n : ℝ)+1 = (2 : ℝ)^k := by exact_mod_cast dim
  refine ⟨n,k,η,dim,hη,?_,?_⟩
  · rw [dimR,Real.sqrt_eq_rpow,div_eq_mul_inv,← Real.rpow_neg (by positivity),
      show -(1/(2:ℝ)) = -1/2 by ring]
    exact rate
  · intro F inst B
    obtain ⟨b,h,K,s,hB,hpos,hK,identity,selector,width⟩ := antipodal_wire_identity F n B η hη
    exact ⟨⟨b,h,K,s,hpos,hK,identity,selector,width⟩,hB⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupLoad
section
/-!
# Padding and group incidence in the cube schedule

Every ordered pair of labels receives the same width, an integer multiple of the
packet block width. A group selected by one coordinate contains exactly a (1/d)
fraction of the labels. Every raw wire in a packet meeting the group has one end
in that group, giving the factor two in the raw-load estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Finset

/-- Padded width per ordered pair in Section 8.2. -/
noncomputable def pairWidth (W : ℝ) (b Z : ℕ) : ℕ :=
  b * ⌈4*W/(b*Z^2 : ℕ)⌉₊

/-- Padding uses less than one extra block per label pair. -/
theorem pairWidth_bounds {W : ℝ} (hW : 0 ≤ W) {b Z : ℕ} (hb : 0 < b) (hZ : 0 < Z) :
    4*W ≤ (pairWidth W b Z : ℝ)*Z^2 ∧
      (pairWidth W b Z : ℝ)*Z^2 < 4*W + b*Z^2 := by
  let D := (b * Z^2 : ℕ)
  have hD : (0 : ℝ) < D := by dsimp [D]; positivity
  have lo := (div_le_iff₀ hD).mp (Nat.le_ceil (4*W/D))
  have hi := Nat.ceil_lt_add_one (show 0 ≤ 4*W/D by positivity)
  have hi' := (mul_lt_mul_iff_left₀ hD).mpr hi
  rw [add_mul,div_mul_cancel₀ _ hD.ne',one_mul] at hi'
  simp only [pairWidth,Nat.cast_mul]
  dsimp [D] at lo hi'
  push_cast at lo hi' ⊢
  constructor <;> linarith only [lo,hi']

/-- A group with symbol `s` at coordinate `i` counts exactly the padded wires
having at least one endpoint in that group. -/
def groupRaw {n d : ℕ} (S : ℕ) (i : Fin (n+1)) (s : Fin d) :=
  ∑ u : Label (n+1) d, ∑ v : Label (n+1) d, if u i = s ∨ v i = s then S else 0

/-- Fixing one coordinate leaves exactly one free choice at each of the other coordinates. -/
theorem card_fixed_symbol {n d : ℕ} (i : Fin (n+1)) (s : Fin d) :
    (Finset.univ.filter fun u : Label (n+1) d ↦ u i = s).card = d^n := by
  simpa only [Fintype.piFinset_univ, Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] using Fintype.card_filter_piFinset_const_eq_of_mem
        (Finset.univ : Finset (Fin d)) i (Finset.mem_univ s)

/-- Raw load is at most `2P/d` with `P = S*(d^(n+1))²`. -/
theorem groupRaw_le {n d : ℕ} (S : ℕ) (i : Fin (n+1)) (s : Fin d) :
    groupRaw S i s * d ≤ 2*(S*(d^(n+1))^2) := by
  let wt (u : Label (n+1) d) := if u i = s then S else 0
  have hs : (∑ u, wt u) = d^n*S := by
    unfold wt
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,card_fixed_symbol,Nat.cast_id]
  have hc : Fintype.card (Label (n+1) d) = d^(n+1) := by simp [Label]
  have h (u v : Label (n+1) d) :
      (if u i = s ∨ v i = s then S else 0) ≤ wt u + wt v := by
    unfold wt; split_ifs <;> omega
  have sum := Finset.sum_le_sum (s := univ) (fun u _ ↦ Finset.sum_le_sum (s := univ) (fun v _ ↦ h u v))
  change groupRaw S i s ≤ _ at sum
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,
    ← Finset.mul_sum,hs,Nat.cast_id] at sum
  calc
    _ ≤ _ := Nat.mul_le_mul_right d sum
    _ = _ := by ring

end Cube

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0181
section


-- SOURCE OAI.Computability.VPVNP.AdviceCountAdapter
section
/-! # Using the circuit-advice interpreter as a counting verifier

Each invocation copies the persistent advice, query, and current witness into
the interpreter's work stacks. After evaluation it transfers just the designated
output to the enumeration flag and empties the valuation stack. This restores
the state required for the next witness without copying the count itself.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AdviceCountAdapter

open UniversalCountStack AdviceCircuit

/-- Ports for the persistent query and advice, the circuit interpreter’s work stacks, and the
scratch stack used to copy its inputs. -/
inductive AuxPort where
  | query | advice | vmStream | vmValues | vmScratch | vmResult | copyTmp
  deriving DecidableEq

instance : Fintype AuxPort := derive_fintype% _

/-- The witness counter’s ports extended by the query, advice, and working stacks for the
Boolean circuit verifier. -/
abbrev Port := UniversalCountStack.Port AuxPort

def workspace (query advice stream values : List Bool) : Stacks AuxPort
  | .query => query
  | .advice => advice
  | .vmStream => stream
  | .vmValues => values
  | _ => []

/-- Persistent strings with every private work stack empty. -/
def inputs (query advice : List Bool) : Stacks AuxPort := workspace query advice [] []

def vmPort : AdviceBitLookup.Port → Port
  | .stream => .aux .vmStream
  | .values => .aux .vmValues
  | .scratch => .aux .vmScratch
  | .result => .aux .vmResult

private theorem vmPort_injective : Function.Injective vmPort := by
  intro x y h
  cases x <;> cases y <;> simp_all [vmPort]

def copy (src dst : Port) : FiniteRoutine Port :=
  SuccessorFields.prependCopy src dst (.aux .copyTmp)

def pushValue (bit : Bool) : FiniteRoutine Port :=
  FiniteRoutine.ofRoutine (Routine.push (.aux .vmValues) bit)

def prepare : FiniteRoutine Port :=
  ((((copy (.aux .advice) (.aux .vmStream)).followedBy (copy .choice (.aux .vmValues))).followedBy
    (copy (.aux .query) (.aux .vmValues))).followedBy (pushValue true)).followedBy (pushValue false)

/-- The verifier called by `UniversalCountStack.enumerate`. -/
def verify : FiniteRoutine Port :=
  (prepare.followedBy (AdviceInterpreter.routine.onPorts vmPort)).followedBy
    (AdviceReturnBit.takeTopAndClear (.aux .vmValues) .flag)

private abbrev bankState (q a c t x v flag : List Bool) : Stacks Port :=
  bank (workspace q a x v) c t [] flag

private theorem update_stream (q a c t x v f xs : List Bool) :
    Function.update (bankState q a c t x v f) (.aux .vmStream) xs = bankState q a c t xs v f := by
  funext p
  cases p with
  | aux j => cases j <;> simp [bankState, bank, workspace, Function.update]
  | _ => simp [bankState, bank, Function.update]

private theorem update_values (q a c t x v f xs : List Bool) :
    Function.update (bankState q a c t x v f) (.aux .vmValues) xs = bankState q a c t x xs f := by
  funext p
  cases p with
  | aux j => cases j <;> simp [bankState, bank, workspace, Function.update]
  | _ => simp [bankState, bank, Function.update]

private theorem update_flag (q a c t x v f xs : List Bool) :
    Function.update (bankState q a c t x v f) .flag xs = bankState q a c t x v xs := by
  funext p
  cases p <;> simp [bankState, bank, Function.update]

private theorem prepare_runs (q a c t : List Bool) :
    prepare.Runs (5 * (a.length + c.length + q.length) + 8) (bankState q a c t [] [] [])
      (bankState q a c t a (false :: true :: (q ++ c)) []) := by
  have ha := SuccessorFields.prependCopy_runs (K := Port) (.aux .advice) (.aux .vmStream)
    (.aux .copyTmp) (by decide) (by decide) (by decide) (bankState q a c t [] [] []) rfl
  have hc := SuccessorFields.prependCopy_runs (K := Port) .choice (.aux .vmValues)
    (.aux .copyTmp) (by decide) (by decide) (by decide) (bankState q a c t a [] []) rfl
  have hq := SuccessorFields.prependCopy_runs (K := Port) (.aux .query) (.aux .vmValues)
    (.aux .copyTmp) (by decide) (by decide) (by decide) (bankState q a c t a c []) rfl
  have push (v : List Bool) (b : Bool) : (pushValue b).Runs 1 (bankState q a c t a v [])
      (bankState q a c t a (b :: v) []) := by
    have step := Routine.runs_push (.aux .vmValues : Port) b (bankState q a c t a v [])
    rw [update_values] at step
    exact step
  rw [update_stream] at ha
  rw [update_values] at hc hq
  change (copy (.aux .advice) (.aux .vmStream)).Runs (5 * a.length + 2) _
    (bankState q a c t (a ++ []) [] []) at ha
  change (copy .choice (.aux .vmValues)).Runs (5 * c.length + 2) _
    (bankState q a c t a (c ++ []) []) at hc
  change (copy (.aux .query) (.aux .vmValues)).Runs (5 * q.length + 2) _
    (bankState q a c t a (q ++ c) []) at hq
  rw [List.append_nil] at ha hc
  have result := (((ha.followedBy hc).followedBy hq).followedBy (push _ true)).followedBy (push _ false)
  rw [show 5 * (a.length + c.length + q.length) + 8 =
    (5*a.length + 2) + (5*c.length + 2) + (5*q.length + 2) + 1 + 1 by omega]
  exact result

/-- A successful advice program returns its first valuation bit to the flag,
restoring the complete persistent input and both counter registers. -/
theorem verify_runs (p : List Instruction) (query choice total : List Bool)
    {ok : Bool} {tail : List Bool}
    (hu : run p (false :: true :: (query ++ choice)) = some (ok :: tail)) :
    ∃ ticks ≤ 32 * ((encode p).length + p.length + query.length + choice.length + 1),
      verify.Runs ticks (bank (inputs query (encode p)) choice total [] [])
        (bank (inputs query (encode p)) choice total [] [ok]) := by
  let a := encode p
  let v := false :: true :: (query ++ choice)
  obtain ⟨u, htime, hv⟩ := AdviceInterpreter.routine_runs p v (ok :: tail) hu
  have hvm : (AdviceInterpreter.routine.onPorts vmPort).Runs u
      (bankState query a choice total a v []) (bankState query a choice total [] (ok :: tail) []) := by
    apply FiniteRoutine.runs_onPorts_framed _ vmPort_injective hv
    · intro j; cases j <;> rfl
    · intro j; cases j <;> rfl
    · intro j hj
      cases j with
      | aux i => cases i <;> first | rfl | exact (hj .stream rfl).elim | exact (hj .values rfl).elim
      | _ => rfl
  have hout := AdviceReturnBit.takeTopAndClear_runs (K := Port) (src := .aux .vmValues)
    (dst := .flag) (by decide) (bankState query a choice total [] (ok :: tail) []) ok tail rfl
  rw [update_values, update_flag] at hout
  have hh := ((prepare_runs query a choice total).followedBy hvm).followedBy hout
  refine ⟨_, ?_, hh⟩
  have hlen := AdviceCircuit.length_run hu
  simp only [List.length_cons, List.length_append] at hlen
  dsimp only [a]
  omega

end RAMTape.AdviceCountAdapter

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSiteTerminal
section
/-!
# Terminal predecessor check on the actual sorted site tapes

The address selects the missing-edge cases. The record scan adds its verdict
to the list of flags produced by the sort. A final linear pass halts with the
conjunction of all of these flags, including after a failed comparison.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteTerminal

open BurstRAM Boundary RAMBoundary

variable {K : Type} [DecidableEq K]

def branch (ports : Boundary.Port → K) (flags : K) (outgoing incoming : Bool) : FiniteRoutine K :=
  FiniteRoutine.ofRoutine ({
    entry := .start
    code
      | .done b => .push flags b none
      | q => (Boundary.code incoming outgoing q).rename ports some
  } : Routine K Boundary.Phase)

noncomputable def after (ports : Boundary.Port → K) (s : Stacks K) (hp hs : Bool)
    {w : ℕ} (previous sent : RawSlot w) (xs : List (RawSlot w)) : Stacks K :=
  let last := (rows previous xs (hp || (recordBytes previous).all (!·))).1
  installStacks ports s (store [] (recordBytes (if hs then sent else last)) [] (List.replicate w true) [] [] [])

/-- Prepare the final sorted block, the predecessor and sent boundary records, a unary
word-width counter and one marker per slot for the boundary scan. -/
def inputs {w : ℕ} (previous sent : RawSlot w) (xs : List (RawSlot w)) : Stacks Boundary.Port :=
  store (blockBytes xs) (recordBytes previous) (recordBytes sent) (List.replicate w true) [] []
    (List.replicate xs.length true)

private theorem branch_runs (ports : Boundary.Port → K) (hi : Function.Injective ports) (flags : K)
    (hf : ∀ j, ports j ≠ flags) (hp hs : Bool) (s : Stacks K) {w : ℕ} (prev sent : RawSlot w)
    (xs : List (RawSlot w)) (hb : ∀ j, s (ports j) = inputs prev sent xs j) :
    (branch ports flags hs hp).Runs (Boundary.work hp hs xs.length w+1) s
      (Function.update (after ports s hp hs prev sent xs) flags
        (decision hp hs prev sent xs :: s flags)) := by
  let r := (branch ports flags hs hp).body
  have h := (Boundary.runs hp hs prev sent xs).lift ports hi some s (target := r.standalone)
    (by intro q hq; cases q <;> first | rfl | contradiction)
  have hin := installStacks_eq hi s (inputs prev sent xs) hb
  change StackRuns r.standalone _ (some .start) (installStacks ports s (inputs prev sent xs))
    (some (.done (decision hp hs prev sent xs))) (after ports s hp hs prev sent xs) at h
  rw [hin] at h
  have endFlag : after ports s hp hs prev sent xs flags = s flags := installStacks_outside _ _ hf
  have push := StackStep.push (s := after ports s hp hs prev sent xs) (code := r.standalone)
    (q := some (.done (decision hp hs prev sent xs)))
    (show r.standalone (some (.done _)) = .push flags (decision hp hs prev sent xs) none from rfl)
  rw [endFlag] at push
  exact h.trans (.cons push (.nil ..))

def verdicts (flags : K) : FiniteRoutine K :=
  FiniteRoutine.ofRoutine ({
    entry := none
    code
      | none => .pop flags fun bit => some (if bit.isNone then some true else
          if bit = some true then none else some false)
      | some b => .halt b
  } : Routine K (Option Bool))

private theorem verdicts_count (flags : K) (c : ℕ → Stacks K → ℕ) (extra : ℕ)
    (xs : List Bool) (s : Stacks K) (hf : s flags = xs) :
    (verdicts flags).body.count c (extra+xs.length+2) s = (xs.all id).toNat := by
  induction xs generalizing s extra with
  | nil =>
    change (verdicts flags).body.countFrom c ((extra+1)+1) (some none) s = 1
    change (verdicts flags).body.countFrom c (extra+1) (some (if (s flags).head?.isNone then some true else
      if (s flags).head? = some true then none else some false)) _ = _
    rw [hf]; rfl
  | cons b xs ih =>
    rw [List.length_cons, show extra+(xs.length+1)+2 = (extra+xs.length+2)+1 by omega]
    change (verdicts flags).body.countFrom c ((extra+xs.length+2)+1) (some none) s = _
    change (verdicts flags).body.countFrom c (extra+xs.length+2) (some (if (s flags).head?.isNone then
      some true else if (s flags).head? = some true then none else some false))
      (Function.update s flags (s flags).tail) = _
    rw [hf]
    cases b with
    | false => rfl
    | true => exact ih extra (Function.update s flags xs) (Function.update_self ..)

private theorem verdicts_total (flags : K) (c : ℕ → Stacks K → Prop) (extra : ℕ)
    (xs : List Bool) (s : Stacks K) (hf : s flags = xs) :
    (verdicts flags).body.AllStops c (extra+xs.length+2) s := by
  induction xs generalizing s extra with
  | nil =>
    change (verdicts flags).body.AllStopsFrom c ((extra+1)+1) (some none) s
    change (verdicts flags).body.AllStopsFrom c (extra+1) (some (if (s flags).head?.isNone then some true else
      if (s flags).head? = some true then none else some false)) _
    rw [hf]; trivial
  | cons b xs ih =>
    rw [List.length_cons, show extra+(xs.length+1)+2 = (extra+xs.length+2)+1 by omega]
    change (verdicts flags).body.AllStopsFrom c ((extra+xs.length+2)+1) (some none) s
    change (verdicts flags).body.AllStopsFrom c (extra+xs.length+2) (some (if (s flags).head?.isNone then
      some true else if (s flags).head? = some true then none else some false))
      (Function.update s flags (s flags).tail)
    rw [hf]
    cases b with
    | false => trivial
    | true => exact ih extra (Function.update s flags xs) (Function.update_self ..)

/-- Use the site address to choose the endpoint checks, scan the sorted records, then halt with
the conjunction of the scan verdict and the accumulated sort flags. -/
def routine (ports : Boundary.Port → K) (addr tmp flags : K) : FiniteRoutine K :=
  (SuccessorEnds.dispatch addr tmp (branch ports flags)).followedBy (verdicts flags)

/-- Tick allowance for selecting the endpoint case, checking the sorted records and consuming
every accumulated verdict flag. -/
def steps (d w B : ℕ) (v : Word d) (flags : List Bool) : ℕ :=
  flags.length+3+(4*d+3+(Boundary.work (decide (0<v.val)) (decide (v.val+1<2^d)) B w+1))

theorem steps_le (d w B : ℕ) (v : Word d) (flags : List Bool) :
    steps d w B v flags ≤ flags.length + 4*d + 96*(B+1)*(w+1) + 7 := by
  have h := Boundary.work_le (decide (0<v.val)) (decide (v.val+1<2^d)) B w
  unfold steps
  omega

variable (ports : Boundary.Port → K) (hi : Function.Injective ports) (addr tmp flags : K)
  (hat : addr ≠ tmp) (hf : ∀ j, ports j ≠ flags) {w d : ℕ} (prev sent : RawSlot w)
  (xs : List (RawSlot w)) (v : Word d) (s : Stacks K)
  (ha : s addr = BurstRAM.wordBits v) (ht : s tmp = []) (hb : ∀ j, s (ports j) = inputs prev sent xs j)

include hi hat hf ha ht hb

theorem count (c : ℕ → Stacks K → ℕ) (extra : ℕ) :
    (routine ports addr tmp flags).body.count c (extra + steps d w xs.length v (s flags)) s =
      (decision (decide (0<v.val)) (decide (v.val+1<2^d)) prev sent xs && (s flags).all id).toNat := by
  let hp := decide (0<v.val)
  let hs := decide (v.val+1<2^d)
  let b := decision hp hs prev sent xs
  let out := Function.update (after ports s hp hs prev sent xs) flags (b :: s flags)
  have h := SuccessorEnds.dispatch_runs addr tmp hat (branch ports flags) s v ha ht
    (branch_runs ports hi flags hf hp hs s prev sent xs hb)
  rw [show extra+steps d w xs.length v (s flags) =
    (extra+(b::s flags).length+2)+(4*d+3+(Boundary.work hp hs xs.length w+1)) by simp [steps,hp,hs]; omega]
  change ((SuccessorEnds.dispatch addr tmp (branch ports flags)).body.followedBy (verdicts flags).body).count c _ s = _
  rw [Routine.count_followedBy, h.count_eq]
  exact verdicts_count flags c extra (b::s flags) out (Function.update_self ..)

theorem total (c : ℕ → Stacks K → Prop) (extra : ℕ) :
    (routine ports addr tmp flags).body.AllStops c (extra + steps d w xs.length v (s flags)) s := by
  let hp := decide (0<v.val)
  let hs := decide (v.val+1<2^d)
  let b := decision hp hs prev sent xs
  let out := Function.update (after ports s hp hs prev sent xs) flags (b :: s flags)
  have h := SuccessorEnds.dispatch_runs addr tmp hat (branch ports flags) s v ha ht
    (branch_runs ports hi flags hf hp hs s prev sent xs hb)
  rw [show extra+steps d w xs.length v (s flags) =
    (extra+(b::s flags).length+2)+(4*d+3+(Boundary.work hp hs xs.length w+1)) by simp [steps,hp,hs]; omega]
  change ((SuccessorEnds.dispatch addr tmp (branch ports flags)).body.followedBy (verdicts flags).body).AllStops c _ s
  rw [Routine.allStops_followedBy, h.allStops_iff]
  exact verdicts_total flags c extra (b::s flags) out (Function.update_self ..)

end RAMTape.SiteTerminal

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeISAPrepare
section
/-!
# Compiling the deterministic work of every RAM instruction

Each fixed instruction selects one finite stack routine. Register operands are
copied before overwriting a destination. Conditional branches leave one test
bit. Operations handled by the outer call controller return immediately.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM TapeWord

variable {v w p r k : ℕ}

/-- Compile the deterministic portion of an instruction, staging operands and leaving a
comparison bit for a conditional jump. -/
def prepare : Instr v p r k → FiniteRoutine (Port r k)
  | .constant dst val _ => loadLiteral val.val dst
  | .publicWord dst j _ => loadOperand (.pub j) (.reg dst)
  | .stateWord dst _ => loadOperand .persistent (.reg dst)
  | .copy dst src _ => if src = dst then FiniteRoutine.ret else loadOperand (.reg src) (.reg dst)
  | .binary op dst x y _ => binary op dst x y
  | .loadPrivate dst addr _ => loadPrivate dst addr
  | .storePrivate addr src _ => storePrivate addr src
  | .jumpEq x y _ _ => compareRegs .eq x y
  | .jumpLt x y _ _ => compareRegs .lt x y
  | _ => FiniteRoutine.ret

/-- Bank after the instruction’s local effects, with its jump-test bit placed on work stack
zero when applicable. -/
def preparedBank (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) : Stacks (Port r k) :=
  let s := configBank pub (post i pub c)
  match jumpTest i c with
  | none => s
  | some b => Function.update s (.work 0) [b]

private theorem loadReg_at (pub : Fin k → Word w) (c : LogConfig w p r) (src : Port r k) (dst : Fin r)
    (v : Word w) (hd : src ≠ .reg dst) (hs : copySafe src) (he : configBank pub c src = wordBits v) :
    (loadOperand src (.reg dst)).Runs (8*w + 3) (configBank pub c)
      (bank pub c.persistent (Function.update c.reg dst v) c.writes) := by
  have h := loadOperand_runs hd hs (by simp [copySafe]) (configBank pub c) rfl rfl
  rw [he] at h
  change (loadOperand src (.reg dst)).Runs ((wordBits (c.reg dst)).length + 7*(wordBits v).length+3)
    (configBank pub c) (Function.update (bank pub c.persistent c.reg c.writes) (.reg dst) (wordBits v)) at h
  rw [bank_updateReg, length_wordBits, length_wordBits] at h
  convert h using 1
  omega

/-- The dispatch bound is independent of register values, addresses, and
private branch choices. Each private load may inspect every prior write. -/
def prepareBound (width writes : ℕ) := 100 * (width + 1)^2 * (writes + 1)

private theorem basic_bound (w n : ℕ) : 100 * (w + 1)^2 ≤ prepareBound w n :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

private theorem linear_bound (w n : ℕ) : 26*w+11 ≤ prepareBound w n :=
  (by nlinarith [Nat.zero_le (w^2)] : 26*w+11 ≤ 100*(w+1)^2).trans (basic_bound ..)

private theorem private_bound (a : Word w) (log : WriteLog w) :
    17*w+8+AddressLog.loadCost a log ≤ prepareBound w log.length := by
  apply (loadPrivate_cost_le a log).trans
  unfold prepareBound
  ring_nf
  omega

theorem prepare_runs (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    ∃ t ≤ prepareBound w c.writes.length, (prepare i).Runs t (configBank pub c) (preparedBank i pub c) := by
  have hlin := linear_bound w c.writes.length
  cases i with
  | constant dst val pc => exact ⟨_, by omega, loadLiteral_run ..⟩
  | publicWord dst j pc => exact ⟨_, by omega, loadReg_at pub c (.pub j) dst (pub j)
      (by simp) (by simp [copySafe]) rfl⟩
  | stateWord dst pc => exact ⟨_, by omega, loadReg_at pub c .persistent dst c.persistent
      (by simp) (by simp [copySafe]) rfl⟩
  | copy dst src pc =>
    by_cases h : src = dst
    · subst src
      refine ⟨1, by omega, ?_⟩
      simpa [prepare, preparedBank, jumpTest, post, configBank, FiniteRoutine.ret, FiniteRoutine.ofRoutine] using
        Routine.runs_ret (configBank pub c)
    · refine ⟨8*w+3, by omega, ?_⟩
      simpa only [prepare, h, ↓reduceIte, preparedBank, jumpTest, post, configBank] using
        loadReg_at pub c (.reg src) dst (c.reg src) (by simpa using h) (by simp [copySafe]) rfl
  | binary op dst x y pc =>
    obtain ⟨t, ht, hr⟩ := binary_runs op dst x y pub c.persistent c.reg c.writes
    exact ⟨t, ht.trans (basic_bound ..), hr⟩
  | loadPrivate dst addr pc => exact ⟨_, private_bound .., loadPrivate_run ..⟩
  | storePrivate addr src pc => exact ⟨_, hlin, storePrivate_run ..⟩
  | jumpEq x y yes no => exact ⟨_, by omega, compareRegs_run .eq x y pub c.persistent c.reg c.writes⟩
  | jumpLt x y yes no => exact ⟨_, by omega, compareRegs_run .lt x y pub c.persistent c.reg c.writes⟩
  | choose | readExternal | writeExternal | returnState | accept | reject =>
    exact ⟨1, by omega, Routine.runs_ret _⟩

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeISADispatch
section
/-!
# One finite stack control for a fixed RAM instruction table

The control for a template contains entry and exit states for every program
counter and the finite states of its operand routines. Its states and code
are fixed before choosing a word width, public data, or a private execution.
The typed boundary states allow the caller to implement external accesses,
binary choices, the per-instruction clock and return propagation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {v w p r k : ℕ}

/-- Dispatcher states for program-counter entry, execution of its preparation routine,
instruction exit, and typed callback. -/
abbrev State (T : Template p r k) :=
  Fin p ⊕ ((i : Fin p) × (prepare (T.code i)).State) ⊕ Fin p ⊕ Callback p r

/-- Enter the fixed table at the given program counter. -/
def entry (T : Template p r k) (pc : Fin p) : State T := .inl pc

/-- Embed a typed instruction exit in the dispatcher state space. -/
def callback (T : Template p r k) (cb : Callback p r) : State T := .inr (.inr (.inr cb))

def localState (T : Template p r k) (i : Fin p) (q : (prepare (T.code i)).State) : State T :=
  .inr (.inl ⟨i, q⟩)

def finishState (T : Template p r k) (i : Fin p) : State T := .inr (.inr (.inl i))

/-- Identify precisely the outer-controller callback boundaries. -/
def resume? (T : Template p r k) : State T → Option (Callback p r)
  | .inr (.inr (.inr cb)) => some cb
  | _ => none

@[simp] theorem resume_callback (T : Template p r k) (cb : Callback p r) :
    resume? T (callback T cb) = some cb := rfl

@[simp] theorem resume_entry (T : Template p r k) (i : Fin p) : resume? T (entry T i) = none := rfl

def finishOp (T : Template p r k) (i : Instr v p r k) : StackOp (Port r k) (State T) :=
  match i with
  | .jumpEq .. | .jumpLt .. => .pop (.work 0) fun flag => callback T (exitFor i (flag.getD false))
  | _ => .goto (callback T (exitFor i false))

/-- The complete deterministic dispatch table, with callbacks initially
represented by halts. Linking replaces their behavior in the caller. -/
def code (T : Template p r k) : StackCode (Port r k) (State T)
  | .inl i => .goto (localState T i (prepare (T.code i)).body.entry)
  | .inr (.inl ⟨i, q⟩) => ((prepare (T.code i)).body.code q).rename id
      (fun next => next.elim (finishState T i) (localState T i))
  | .inr (.inr (.inl i)) => finishOp T (T.code i)
  | .inr (.inr (.inr _)) => .halt true

theorem resume_none_of_continuing (T : Template p r k) (q : State T) (h : (code T q).returns = false) :
    resume? T q = none := by
  rcases q with i | q | i | cb <;> first | rfl | contradiction

private theorem prepare_link (T : Template p r k) (i : Fin p) {t : ℕ} {s out : Stacks (Port r k)}
    (h : (prepare (T.code i)).Runs t s out) :
    StackRuns (code T) t (localState T i (prepare (T.code i)).body.entry) s (finishState T i) out := by
  let routine := prepare (T.code i)
  let labels (q : Option routine.State) : State T := q.elim (finishState T i) (localState T i)
  have hc (q : Option routine.State) (hn : (routine.body.standalone q).returns = false) :
      code T (labels q) = (routine.body.standalone q).rename id labels := by
    cases q with
    | none => contradiction
    | some q => rfl
  have hi (t : Stacks (Port r k)) : installStacks id s t = t := by
    funext j
    exact installStacks_at Function.injective_id s t j
  simpa only [labels, Option.elim_none, Option.elim_some, hi] using
    h.lift id Function.injective_id labels s hc

private theorem finish_step (T : Template p r k) (pc : Fin p) (pub : Fin k → Word w) (c : LogConfig w p r) :
    let i := T.code pc
    StackStep (code T) (finishState T pc) (preparedBank i pub c)
      (callback T (exitFor i ((jumpTest i c).getD false))) (configBank pub (post i pub c)) := by
  dsimp only
  cases h : T.code pc <;> try exact .goto (by simp [code, finishState, h, finishOp, jumpTest])
  all_goals
    let s := configBank pub c
    let b := (jumpTest (T.code pc) c).getD false
    have hs : s (.work 0) = [] := rfl
    have he : code T (finishState T pc) = .pop (.work 0)
        (fun flag => callback T (exitFor (T.code pc) (flag.getD false))) := by
      simp only [code, finishState, h, finishOp]
    have hh := StackStep.pop (s := Function.update s (.work 0) [b]) he
    have hu : Function.update s (.work 0) [] = s := by rw [← hs, Function.update_eq_self]
    simp only [Function.update_self, List.head?_cons, Option.getD_some, List.tail_cons,
      Function.update_idem, hu] at hh
    simpa only [s, b, h, preparedBank, post, jumpTest, Option.getD_some] using hh

/-- The outgoing bank and the typed callback are explicitly determined by the
instruction, independently of how the caller uses either one. -/
theorem dispatch_step (T : Template p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    let i := T.code c.pc
    ∃ steps ≤ prepareBound w c.writes.length + 2,
      StackRuns (code T) steps (entry T c.pc) (configBank pub c)
        (callback T (exitFor i ((jumpTest i c).getD false))) (configBank pub (post i pub c)) := by
  dsimp only
  let i := T.code c.pc
  obtain ⟨t, ht, hprep⟩ := prepare_runs i pub c
  have hb : StackStep (code T) (entry T c.pc) (configBank pub c)
      (localState T c.pc (prepare i).body.entry) (configBank pub c) := .goto rfl
  have he := finish_step T c.pc pub c
  exact ⟨(t+1)+1, by omega, .cons hb ((prepare_link T c.pc hprep).trans (.cons he (.nil ..)))⟩

/-- Every reached instruction follows its fixed template table to a typed exit
and implements exactly one native small step. The pathwise cost includes the
initial transfer and the final callback selection. -/
theorem dispatch_run (T : Template p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    ∃ steps cb postCfg, steps ≤ prepareBound w c.writes.length + 2 ∧
      StackRuns (code T) steps (entry T c.pc) (configBank pub c) (callback T cb) (configBank pub postCfg) ∧
      cb.action postCfg = (T.instantiate w pub).logProgram.step c := by
  obtain ⟨t, ht, hrun⟩ := dispatch_step T pub c
  exact ⟨t, _, _, ht, hrun, callback_action (T.code c.pc) pub c⟩

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapePublicExprArithmetic
section
/-! # Physical word operations for the length-only public expressions

All arithmetic uses the fixed RAM word kernels. Natural subtraction tests
the unsigned order first, since the expression language truncates at zero.
Powers of two shift a literal unit and constant division uses the physical
word divider.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.PublicExprMachine

open BurstRAM PrivateRAM LiveProgram

/-- Represent a natural number as a word by reduction modulo two to the word width. -/
abbrev packed (w n : ℕ) : Word w := Fin.ofNat (2^w) n

/-- The four geometry inputs in register order, namely input length, site address width, bucket
capacity, and RAM word width. -/
def geometryNat (g : Geometry) : Fin 4 → ℕ := ![g.n, g.d, g.H, g.w]

/-- Encode the selected geometry parameter at the RAM word width. -/
def geometryWords (g : Geometry) (i : Fin 4) : Word g.w := packed g.w (geometryNat g i)

theorem packed_val {w n : ℕ} (h : n < 2^w) : (packed w n).val = n := Nat.mod_eq_of_lt h

variable {r k w : ℕ}

/-- Copy one geometry word into an arithmetic register. -/
def load (dst : Fin r) (i : Fin k) : FiniteRoutine (ISA.Port r k) :=
  ISA.loadOperand (.pub i) (.reg dst)

theorem load_runs (dst : Fin r) (i : Fin k) (pub : Fin k → Word w) (persist : Word w)
    (rs : Fin r → Word w) (log : WriteLog w) :
    (load dst i).Runs (8*w+3) (ISA.bank pub persist rs log)
      (ISA.bank pub persist (Function.update rs dst (pub i)) log) := by
  let s := ISA.bank pub persist rs log
  have hr := ISA.loadOperand_runs (src := ISA.Port.pub i) (dst := .reg dst) (by simp)
    (by simp [ISA.copySafe]) (by simp [ISA.copySafe]) s rfl rfl
  change (load dst i).Runs ((wordBits (rs dst)).length + 7*(wordBits (pub i)).length+3)
    s (Function.update s (.reg dst) (wordBits (pub i))) at hr
  simpa only [length_wordBits, s, ISA.bank_updateReg, show w+7*w+3=8*w+3 by omega] using hr

/-- Compare unsigned operands and return zero on underflow, otherwise compute their word
difference. -/
def subtract (dst a b : Fin r) : FiniteRoutine (ISA.Port r k) :=
  (ISA.compareRegs .lt a b).followedBy (.ofRoutine (Routine.popCase (.work 0) (Routine.halt false)
    (ISA.binary .sub dst a b).body (ISA.loadLiteral 0 dst).body))

theorem subtract_runs (dst a b : Fin r) (pub : Fin k → Word w) (persist : Word w)
    (rs : Fin r → Word w) (log : WriteLog w) :
    ∃ t ≤ 150*(w+1)^2, (subtract dst a b).Runs t (ISA.bank pub persist rs log)
      (ISA.bank pub persist (Function.update rs dst (packed w ((rs a).val-(rs b).val))) log) := by
  let s := ISA.bank pub persist rs log
  have cmp := ISA.compareRegs_run .lt a b pub persist rs log
  let branch := Routine.popCase (ISA.Port.work 0) (Routine.halt false)
    (ISA.binary (k := k) .sub dst a b).body (ISA.loadLiteral 0 dst).body
  have back (bit : Bool) : Function.update (Function.update s (.work 0) [bit]) (.work 0) [] = s := by
    rw [Function.update_idem]
    exact Function.update_eq_self ..
  by_cases h : (rs a).val < (rs b).val
  · have hb : TapeWord.Comparison.Op.lt.eval (rs a) (rs b) = true := decide_eq_true h
    rw [hb] at cmp
    have val : (rs a).val - (rs b).val = 0 := Nat.sub_eq_zero_of_le h.le
    rw [val]
    have put := ISA.loadLiteral_run 0 dst pub persist rs log
    have select : branch.Runs ((8*w+3)+1) (Function.update s (.work 0) [true]) _ :=
      Routine.runs_popCase_true _ _ _ _ (Function.update_self ..) (by rw [back]; exact put)
    refine ⟨_, ?_, FiniteRoutine.Runs.followedBy cmp (b := .ofRoutine branch) select⟩
    nlinarith [Nat.zero_le (w*w)]
  · have hb : TapeWord.Comparison.Op.lt.eval (rs a) (rs b) = false := decide_eq_false h
    rw [hb] at cmp
    obtain ⟨u, hu, hr⟩ := ISA.binary_runs .sub dst a b pub persist rs log
    have he : BinaryOp.sub.eval (rs a) (rs b) = packed w ((rs a).val-(rs b).val) := by
      apply Fin.ext
      change ((2^w - (rs b).val + (rs a).val) % 2^w) = _
      have hlt := (rs b).isLt
      have hadd : 2^w - (rs b).val + (rs a).val = ((rs a).val-(rs b).val)+2^w := by omega
      rw [hadd, Nat.add_mod_right]
      rfl
    rw [he] at hr
    have select : branch.Runs (u+1) (Function.update s (.work 0) [false]) _ :=
      Routine.runs_popCase_false _ _ _ _ (Function.update_self ..) (by rw [back]; exact hr)
    refine ⟨_, ?_, FiniteRoutine.Runs.followedBy cmp (b := .ofRoutine branch) select⟩
    nlinarith [Nat.zero_le (w*w)]

/-- Binary operations of the public expression language, namely addition, truncated
subtraction, and multiplication. -/
inductive Arithmetic where | add | sub | mul
  deriving DecidableEq

/-- Interpret the binary operation on natural numbers, with subtraction truncated at zero. -/
def Arithmetic.eval : Arithmetic → ℕ → ℕ → ℕ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- Compile the binary operation to a word routine, using an unsigned comparison for truncated
subtraction. -/
def Arithmetic.code (op : Arithmetic) (dst a b : Fin r) : FiniteRoutine (ISA.Port r k) :=
  match op with
  | .add => ISA.binary .add dst a b
  | .sub => subtract dst a b
  | .mul => ISA.binary .mul dst a b

theorem Arithmetic.runs (op : Arithmetic) (dst a b : Fin r) (pub : Fin k → Word w)
    (persist : Word w) (rs : Fin r → Word w) (log : WriteLog w) :
    ∃ t ≤ 150*(w+1)^2, (op.code dst a b).Runs t (ISA.bank pub persist rs log)
      (ISA.bank pub persist (Function.update rs dst (packed w (op.eval (rs a).val (rs b).val))) log) := by
  cases op with
  | add =>
    obtain ⟨t, ht, hr⟩ := ISA.binary_runs .add dst a b pub persist rs log
    exact ⟨t, ht.trans (Nat.mul_le_mul_right _ (by decide)), hr⟩
  | sub => exact subtract_runs ..
  | mul =>
    obtain ⟨t, ht, hr⟩ := ISA.binary_runs .mul dst a b pub persist rs log
    exact ⟨t, ht.trans (Nat.mul_le_mul_right _ (by decide)), hr⟩

/-- Unary public-expression operations that need an auxiliary literal, namely division by a
fixed natural and raising two to a power. -/
inductive ConstantOp where
  | divConst (denominator : ℕ)
  | pow2

/-- The auxiliary literal loaded for a constant operation, either its divisor or the unit to
shift left. -/
def ConstantOp.literal : ConstantOp → ℕ
  | .divConst b => b
  | .pow2 => 1

/-- Interpret the fixed-divisor or power-of-two operation on a natural input. -/
def ConstantOp.eval : ConstantOp → ℕ → ℕ
  | .divConst b => (· / b)
  | .pow2 => (2^·)

/-- Load the auxiliary literal, then divide the destination word or shift a unit left by its
value. -/
def ConstantOp.code (op : ConstantOp) (dst tmp : Fin r) : FiniteRoutine (ISA.Port r k) :=
  (ISA.loadLiteral op.literal tmp).followedBy (match op with
    | .divConst _ => ISA.binary .div dst dst tmp
    | .pow2 => ISA.binary .shiftLeft dst tmp dst)

theorem ConstantOp.runs (op : ConstantOp) (dst tmp : Fin r) (hne : dst ≠ tmp)
    (pub : Fin k → Word w) (persist : Word w) (rs : Fin r → Word w) (log : WriteLog w)
    (hlit : op.literal < 2^w) (hout : op.eval (rs dst).val < 2^w) :
    ∃ t ≤ 150*(w+1)^2, (op.code dst tmp).Runs t (ISA.bank pub persist rs log)
      (ISA.bank pub persist (Function.update (Function.update rs tmp (packed w op.literal))
        dst (packed w (op.eval (rs dst).val))) log) := by
  let mid := Function.update rs tmp (packed w op.literal)
  have load := ISA.loadLiteral_run op.literal tmp pub persist rs log
  have htmp : (mid tmp).val = op.literal := by simp only [mid, Function.update_self, packed_val hlit]
  have hdst : mid dst = rs dst := Function.update_of_ne hne ..
  cases op with
  | divConst b =>
    obtain ⟨u, hu, hr⟩ := ISA.binary_runs .div dst dst tmp pub persist mid log
    have he : BinaryOp.div.eval (mid dst) (mid tmp) = packed w ((rs dst).val / b) := by
      simp only [BinaryOp.eval, hdst, htmp, ConstantOp.literal, packed]
    rw [he] at hr
    exact ⟨_, by nlinarith [Nat.zero_le (w*w)], FiniteRoutine.Runs.followedBy load hr⟩
  | pow2 =>
    have hexp : (rs dst).val < w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hout
    obtain ⟨u, hu, hr⟩ := ISA.binary_runs .shiftLeft dst tmp dst pub persist mid log
    have he : BinaryOp.shiftLeft.eval (mid tmp) (mid dst) = packed w (2^(rs dst).val) := by
      simp only [BinaryOp.eval, hdst, hexp, ↓reduceIte, htmp, ConstantOp.literal, Nat.shiftLeft_eq,
        Nat.one_mul, packed]
    rw [he] at hr
    exact ⟨_, by nlinarith [Nat.zero_le (w*w)], FiniteRoutine.Runs.followedBy load hr⟩

end RAMTape.PublicExprMachine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.AffinePinIndex
section
/-! # Computing packed pin-table offsets from the live binary row index

The little-endian index is consumed once. Its unary value is multiplied by
the stride of the table on scratch stacks. The multiplication preserves the
unary index and stride for the next table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace AffinePin.Index

open RAMTape EvaluatorRadixDivision

/-- The binary input, reversed bit stream, unary output, and scratch stacks for decoding a
coordinate index. -/
inductive Port where | bits | high | index | tmp
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Initialize the index decoder with the supplied bit streams, a unary index tally, and empty
scratch. -/
def bank (bits high : List Bool) (index : ℕ) : Stacks Port
  | .bits => bits | .high => high | .index => List.replicate index true | .tmp => []

def unaryPorts : SortRowAddress.Unary.Port → Port
  | .bits => .high | .out => .index | .tmp => .tmp

/-- Reverse the little-endian index bits and decode them into a tally with one true marker per
unit of the index. -/
def decode : FiniteRoutine Port :=
  (reverseOnto .bits .high).followedBy (SortRowAddress.Unary.routine.onPorts unaryPorts)

theorem decode_runs (xs : List Bool) : ∃ k ≤ 7*TapeWord.value xs + 6*xs.length+2,
    decode.Runs k (bank xs [] 0) (bank [] [] (TapeWord.value xs)) := by
  have rev := reverseOnto_runs (src := Port.bits) (dst := .high) (by decide)
    (bank xs [] 0) (bank [] xs.reverse 0) rfl (by simp [bank])
    (by intro j h h'; cases j <;> first | rfl | exact (h rfl).elim | exact (h' rfl).elim)
  obtain ⟨k,hk,hr⟩ := SortRowAddress.Unary.runs xs
  have dec : (SortRowAddress.Unary.routine.onPorts unaryPorts).Runs k (bank [] xs.reverse 0)
      (bank [] [] (TapeWord.value xs)) := by
    apply FiniteRoutine.runs_onPorts_framed _ (by decide) hr
    · intro j; cases j <;> rfl
    · intro j; cases j <;> rfl
    · intro j hj; cases j <;> first | rfl | exact (hj .bits rfl).elim | exact (hj .out rfl).elim
  refine ⟨_, ?_, rev.followedBy dec⟩
  change 2*xs.length+1+k ≤ _
  omega

/-- Tally stacks for an index, stride, and accumulated offset together with the two work stacks
for multiplication. -/
inductive OffsetPort where | index | stride | offset | outer | tmp
  deriving DecidableEq

instance : Fintype OffsetPort := derive_fintype% _

/-- Set the index, stride, and offset tallies to the supplied natural numbers and initialize
the two work tallies to zero. -/
def tallies (index stride offset : ℕ) : Tally.State OffsetPort
  | .index => index | .stride => stride | .offset => offset | _ => 0

/-- Add the product of the unary index and stride to the offset tally while preserving the
index and stride. -/
def scale : FiniteRoutine OffsetPort :=
  .ofRoutine (Tally.mulAdd .index .stride .offset .outer .tmp)

theorem scale_runs (i w : ℕ) : scale.Runs (i*(5*w+6)+2)
    (Tally.encode (tallies i w 0)) (Tally.encode (tallies i w (i*w))) := by
  have h := Tally.mulAdd_runs (K := OffsetPort) .index .stride .offset .outer .tmp
    (by decide) (tallies i w 0) rfl rfl
  have upd : Function.update (tallies i w 0) OffsetPort.offset
      ((tallies i w 0) .offset + (tallies i w 0) .index * (tallies i w 0) .stride) =
      tallies i w (i*w) := by
    funext j; cases j <;> simp [tallies]
  rwa [upd] at h

end AffinePin.Index

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0198x0
section


-- SOURCE OAI.Computability.BorderVNP.TeamLocalClockPC
section
/-!
# Restoring the program counter from a checked successor frame

A live receiver reverses the little-endian PC onto a scratch stack. As it
restores the bits, a finite table accumulates their value in most-significant
order. An out-of-range prefix stays out of range. An accepted halt requires
only the status bit and returns directly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClockPC

open VPVNP RAMTape BurstRAM TeamTapeHandoff

variable {w p k : ℕ}

/-- The machine reads the status, PC and an empty scratch stack. -/
inductive Port where
  | tag | pc | tmp
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- A fixed instruction label, a propagated halt or a rejecting bad PC. -/
inductive Outcome (p : ℕ) where
  | live (pc : Fin p) | accepted | reject
  deriving DecidableEq, Fintype

/-- The PC accumulator is a fixed program label or the out-of-range marker. -/
inductive State (p : ℕ) where
  | status | restoreTag (b : Bool) | reverse | save (b : Bool)
  | read (acc : Option (Fin p)) | put (acc : Option (Fin p)) (b : Bool)
  | done (result : Outcome p)
  deriving DecidableEq, Fintype

def clip (p n : ℕ) : Option (Fin p) :=
  if h : n < p then some ⟨n, h⟩ else none

def extend (b : Bool) : Option (Fin p) → Option (Fin p)
  | some i => clip p (2 * i.val + b.toNat)
  | none => none

private theorem extend_clip (p n : ℕ) (b : Bool) :
    extend b (clip p n) = clip p (2 * n + b.toNat) := by
  by_cases h : n < p
  · simp [clip, h, extend]
  · have h' : ¬ 2 * n + b.toNat < p := by omega
    simp [clip, h, h', extend]

def outcome : Option (Fin p) → Outcome p
  | none => .reject
  | some i => .live i

/-- Exact program-label dispatch on the unsigned value of a word. -/
def lookup (p n : ℕ) : Outcome p := outcome (clip p n)

theorem lookup_reject_iff (p n : ℕ) : lookup p n = .reject ↔ p ≤ n := by
  by_cases h : n < p
  · simp [lookup, clip, outcome, h, Nat.not_le.mpr h]
  · simp [lookup, clip, outcome, h, Nat.not_lt.mp h]

/-- This finite table depends on the instruction count and works for every width. -/
def code (p : ℕ) : StackCode Port (State p)
  | .status => .pop .tag (fun b => b.elim (.done .reject) .restoreTag)
  | .restoreTag b => .push .tag b (if b then .done .accepted else .reverse)
  | .reverse => .pop .pc (fun b => b.elim (.read (clip p 0)) .save)
  | .save b => .push .tmp b .reverse
  | .read a => .pop .tmp (fun b => b.elim (.done (outcome a)) (fun bit => .put (extend bit a) bit))
  | .put a b => .push .pc b (.read a)
  | .done .reject => .halt false
  | .done _ => .halt true

private def pcBank (tag pc tmp : List Bool) : Stacks Port
  | .tag => tag
  | .pc => pc
  | .tmp => tmp

private theorem update_stacks (tag pc tmp bits : List Bool) (port : Port) :
    Function.update (pcBank tag pc tmp) port bits = match port with
      | .tag => pcBank bits pc tmp
      | .pc => pcBank tag bits tmp
      | .tmp => pcBank tag pc bits := by
  funext j
  cases port <;> cases j <;> rfl

local macro "pc_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [pcBank, List.head?_nil, List.head?_cons, List.tail_cons, List.tail_nil,
    update_stacks, Option.elim_none, Option.elim_some])

private theorem reverse_run (p : ℕ) (tag pc tmp : List Bool) :
    StackRuns (code p) (2 * pc.length + 1) .reverse (pcBank tag pc tmp)
      (.read (clip p 0)) (pcBank tag [] (pc.reverse ++ tmp)) := by
  induction pc generalizing tmp with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.mul_zero, Nat.zero_add]
    pc_step
    exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc]
    pc_step
    pc_step
    exact ih (b :: tmp)

private def digit (n : ℕ) (b : Bool) := 2 * n + b.toNat

private theorem fold_digits (xs : List Bool) :
    xs.reverse.foldl digit 0 = TapeWord.value xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp [List.reverse_cons, List.foldl_append, ih, digit, TapeWord.value, Nat.add_comm]

private theorem restore_run (p : ℕ) (tag pc tmp : List Bool) (acc : ℕ) :
    StackRuns (code p) (2 * tmp.length + 1) (.read (clip p acc)) (pcBank tag pc tmp)
      (.done (lookup p (tmp.foldl digit acc))) (pcBank tag (tmp.reverse ++ pc) []) := by
  induction tmp generalizing pc acc with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.mul_zero, Nat.zero_add]
    pc_step
    exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.foldl_cons]
    pc_step
    pc_step
    rw [extend_clip]
    exact ih (b :: pc) (digit acc b)

private theorem status_run (p : ℕ) (b : Bool) (tag pc tmp : List Bool) :
    StackRuns (code p) 2 .status (pcBank (b :: tag) pc tmp)
      (if b then .done .accepted else .reverse) (pcBank (b :: tag) pc tmp) := by
  pc_step
  pc_step
  exact .nil ..

private theorem stack_eta (s : Stacks Port) : pcBank (s .tag) (s .pc) (s .tmp) = s := by
  funext i
  cases i <;> rfl

/-- On a live tag, decode any PC bit list and restore all three stacks exactly.
The same running time covers out-of-range PC values and an empty program. -/
theorem live_run (p : ℕ) (s : Stacks Port) (tail : List Bool)
    (tag : s .tag = false :: tail) (scratch : s .tmp = []) :
    StackRuns (code p) (4 * (s .pc).length + 4) .status s
      (.done (lookup p (TapeWord.value (s .pc)))) s := by
  have start := status_run p false tail (s .pc) []
  have scan := reverse_run p (false :: tail) (s .pc) []
  have restore := restore_run p (false :: tail) [] (s .pc).reverse 0
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, fold_digits] at restore
  rw [List.append_nil] at scan
  have he : pcBank (false :: tail) (s .pc) [] = s := by rw [← tag, ← scratch, stack_eta]
  rw [he] at start scan restore
  rw [show 4 * (s .pc).length + 4 =
    (2 + (2 * (s .pc).length + 1)) + (2 * (s .pc).length + 1) by omega]
  exact (start.trans scan).trans restore

/-- Halt propagation preserves the decoded frame without looking up an instruction. -/
theorem halted_run (p : ℕ) (s : Stacks Port) (tail : List Bool) (tag : s .tag = true :: tail) :
    StackRuns (code p) 2 .status s (.done .accepted) s := by
  simpa only [← tag, stack_eta, ite_true] using status_run p true tail (s .pc) (s .tmp)

/-- The names of the three physical stacks in the receiver's decoded bank. -/
def framePorts : Port → Codec.Port k
  | .tag => .tag
  | .pc => .field 0
  | .tmp => .tmp

theorem framePorts_injective : Function.Injective (@framePorts k) := by
  intro x y h
  cases x <;> cases y <;> first | rfl | cases h

/-- The actual live PC occupies field zero of the decoded bank. -/
theorem frame_pc (pc ticks : Word w) (regs : Fin k → Word w) (suffix : List Bool) :
    Codec.bank (.live pc regs ticks) suffix (framePorts .pc) = wordBits pc := rfl

/-- On an incoming live frame, the exact program label is recovered if it fits the program.
The caller can redirect the terminal labels, and its full bank is preserved. -/
theorem frame_live_run {Q : Type} (p : ℕ) (pc ticks : Word w) (regs : Fin k → Word w)
    (suffix : List Bool) (labels : State p → Q) (target : StackCode (Codec.Port k) Q)
    (rows : ∀ q, ((code p) q).returns = false →
      target (labels q) = ((code p) q).rename framePorts labels) :
    let s := Codec.bank (.live pc regs ticks) suffix
    StackRuns target (4 * w + 4) (labels .status) s (labels (.done (lookup p pc.val))) s := by
  let s := Codec.bank (.live pc regs ticks) suffix
  have base := live_run p (s ∘ framePorts) [] rfl rfl
  have h := base.lift framePorts framePorts_injective labels s rows
  have he := installStacks_eq framePorts_injective s (s ∘ framePorts) (fun _ => rfl)
  simpa only [he, Function.comp_apply, s, frame_pc, length_wordBits,
    TapeWord.value_wordBits] using h

/-- A PC packed from any actual label is recovered exactly when the program fits the width. -/
theorem lookup_packed (pc : Fin p) (fits : p ≤ 2 ^ w) :
    lookup p (PublicExprMachine.packed w pc.val).val = .live pc := by
  rw [PublicExprMachine.packed_val (pc.isLt.trans_le fits)]
  simp [lookup, outcome, clip, pc.isLt]

/-- The accepted frame takes the short halt branch on any caller continuation. -/
theorem frame_halted_run {Q : Type} (p : ℕ) (ticks : Word w) (suffix : List Bool)
    (labels : State p → Q) (target : StackCode (Codec.Port k) Q)
    (rows : ∀ q, ((code p) q).returns = false →
      target (labels q) = ((code p) q).rename framePorts labels) :
    let s := Codec.bank (.accepted ticks) suffix
    StackRuns target 2 (labels .status) s (labels (.done .accepted)) s := by
  let s : Stacks (Codec.Port k) := Codec.bank (.accepted ticks) suffix
  have h := (halted_run p (s ∘ framePorts) [] rfl).lift
    framePorts framePorts_injective labels s rows
  simpa only [installStacks_eq framePorts_injective s (s ∘ framePorts) (fun _ => rfl)] using h

end TeamLocalClockPC

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamOpcodeSelect
section
/-! # Selecting a private routine by its live register word

The finite routine table has one label per routine. Its selector scans the
logical word in the named register and rejects indices outside that table. The
input register and both scratch stacks are restored before returning a label.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamOpcodeSelect

open VPVNP BurstRAM RAMTape

variable {r k w a : ℕ}

/-- A word names a routine exactly when its unsigned value is in the fixed library. -/
def select (a n : ℕ) : Option (Fin a) := if h : n < a then some ⟨n,h⟩ else none

/-- The selected routine has exactly the register's unsigned index. -/
@[simp] theorem select_some_iff (a n : ℕ) (j : Fin a) : select a n = some j ↔ n = j.val := by
  by_cases h : n < a
  · simp [select,h,Fin.ext_iff]
  · have ne : n ≠ j.val := fun eq => h (eq ▸ j.isLt)
    simp [select,h,ne]

/-- Indices outside the fixed table always return the rejecting continuation. -/
@[simp] theorem select_none_iff (a n : ℕ) : select a n = none ↔ a ≤ n := by
  by_cases h : n < a <;> simp [select,h,not_le.mpr,not_lt.mp]

def routine : TeamLocalClockPC.Outcome a → Option (Fin a)
  | .live j => some j
  | .accepted | .reject => none

private theorem routine_lookup (a n : ℕ) : routine (TeamLocalClockPC.lookup a n) = select a n := by
  let clipped := select a n
  change routine (match clipped with | none => .reject | some j => .live j) = clipped
  cases clipped <;> rfl

/-- Selector entry, the finite index decoder, and the possibly missing routine label. -/
inductive State (a : ℕ) where
  | enter
  | scan (q : TeamLocalClockPC.State a)
  | done (j : Option (Fin a))
  deriving Fintype

/-- The temporary live-status bit and reversal scratch use separate ISA work
ports. The decoded word is the opcode's designated live RAM register. -/
def ports (idReg : Fin r) : TeamLocalClockPC.Port → ISA.Port r k
  | .tag => .work 14
  | .pc => .reg idReg
  | .tmp => .work 15

theorem ports_injective (idReg : Fin r) : Function.Injective (ports (k := k) idReg) := by
  intro i j h; cases i <;> cases j <;> simp_all [ports, show (14 : Fin 16) ≠ 15 by decide, show (15 : Fin 16) ≠ 14 by decide]

/-- Push a live-status bit, decode the complete word, then pop just that status
bit before continuing. The library size and register label are fixed in the code. -/
def code (a : ℕ) (idReg : Fin r) : StackCode (ISA.Port r k) (State a)
  | .enter => .push (.work 14) false (.scan .status)
  | .scan (.done out) => .pop (.work 14) (fun _ => .done (routine out))
  | .scan q => (TeamLocalClockPC.code a q).rename (ports idReg) State.scan
  | .done j => .halt j.isSome

/-- The real finite selector takes four stack operations per bit and six fixed
operations. An empty library and a zero-width word obey the same bound. The
original contents of the tag scratch and every architectural port are restored. -/
theorem run (a : ℕ) (idReg : Fin r) (bank : Stacks (ISA.Port r k)) (idWord : Word w)
    (register : bank (.reg idReg) = wordBits idWord) (scratch : bank (.work 15) = []) :
    StackRuns (code a idReg) (4*w+6) .enter bank (.done (select a idWord.val)) bank := by
  let s := Function.update bank (.work 14) (false :: bank (.work 14))
  have first : StackRuns (code a idReg) 1 .enter bank (.scan .status) s :=
    .cons (.push rfl) (.nil ..)
  have tag : s (ports idReg .tag) = false :: bank (.work 14) := Function.update_self ..
  have ne : (ISA.Port.work 15 : ISA.Port r k) ≠ .work 14 := fun he =>
    (by decide : (15 : Fin 16) ≠ 14) (ISA.Port.work.inj he)
  have tmp : s (ports idReg .tmp) = [] := (Function.update_of_ne ne ..).trans scratch
  have word : s (ports idReg .pc) = wordBits idWord :=
    (Function.update_of_ne (by simp : (ISA.Port.reg idReg : ISA.Port r k) ≠ .work 14) ..).trans register
  have inner := TeamLocalClockPC.live_run a (s ∘ ports idReg) (bank (.work 14)) tag tmp
  have lifted := inner.lift (ports idReg) (ports_injective idReg) State.scan s (target := code a idReg) (by
    intro q h
    cases q with
    | done out => cases out <;> contradiction
    | _ => rfl)
  rw [installStacks_eq (ports_injective idReg) s (s ∘ ports idReg) (fun _ => rfl)] at lifted
  simp only [Function.comp_apply,word,length_wordBits,TapeWord.value_wordBits] at lifted
  let out := TeamLocalClockPC.lookup a idWord.val
  have endStep := StackStep.pop (k := ISA.Port.work 14) (s := s)
    (f := fun _ => State.done (routine out)) (q := State.scan (.done out)) (code := code a idReg) rfl
  have done : Function.update s (.work 14) (s (.work 14)).tail = bank := by
    change Function.update s (.work 14) (s (ports idReg .tag)).tail = bank
    rw [tag,List.tail_cons,Function.update_idem,Function.update_eq_self]
  rw [done] at endStep
  have last : StackRuns (code a idReg) 1 (.scan (.done out)) s (.done (select a idWord.val)) bank := by
    rw [← routine_lookup]
    exact .cons endStep (.nil ..)
  simpa only [show 1+(4*w+4)+1 = 4*w+6 by omega] using (first.trans lifted).trans last

/-- The selector embedded at arbitrary caller labels returns the dynamic routine
identifier on the original ISA bank. The caller chooses the actions for both
an out-of-range index and a valid routine. -/
theorem run_linked {Z : Type} (a : ℕ) (idReg : Fin r) (bank : Stacks (ISA.Port r k))
    (idWord : Word w) (register : bank (.reg idReg) = wordBits idWord) (scratch : bank (.work 15) = [])
    (target : StackCode (ISA.Port r k) Z) (label : State a → Z)
    (rows : ∀ q, ((code (k := k) a idReg) q).returns = false →
      target (label q) = ((code a idReg) q).rename id label) :
    StackRuns target (4*w+6) (label .enter) bank (label (.done (select a idWord.val))) bank := by
  have h := (run a idReg bank idWord register scratch).lift id Function.injective_id label bank rows
  have eq : installStacks id bank bank = bank := funext (installStacks_at Function.injective_id bank bank)
  simpa only [eq] using h

end TeamOpcodeSelect

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamOpcode
section


/-! # The finite instruction table of the signed team RAM

Ordinary word instructions use the project's register arithmetic and jumps. Explicit
sign and private call opcodes extend that fixed table. A call reads the consecutive words
selected by its address and length registers. Registers and the counter persist across all
ordinary and private calls. A zero divisor and forbidden operations reject.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamOpcode

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.RAMTape

variable {v w p r k m : ℕ}

/-- Choose the base opcode or one of the two additional kinds of signed team instruction. -/
inductive Tag (p r m : ℕ) where
  | native
  | sign (negative : Bool) (next : Fin p)
  | call (routine : Fin m) (address length : Fin r) (next : Fin p)
  | callReg (routineID address length : Fin r) (next : Fin p)
  deriving DecidableEq

/-- One fixed table, whose literals can be installed at any runtime width. -/
structure Program (p r k m : ℕ) where
  /-- Finite register, arithmetic, conditional, and external probe table. -/
  base : Template p r k
  /-- Signed instructions and read-only private macro calls. -/
  tag : Fin p → Tag p r m

/-- Control and the finite register bank at an instruction boundary. -/
structure State (w p r : ℕ) where
  /-- Instruction counter. -/
  pc : Fin p
  /-- Words carried across instructions and handoffs. -/
  reg : Fin r → Word w

/-- Lift the registers into the existing physical arithmetic dispatcher, with no private log. -/
def State.logged (s : State w p r) : LogConfig w p r := ⟨s.pc, 0, s.reg, []⟩

/-- Register actions dispatched without involving hidden private memory or a return stack. -/
def permitted : Instr v p r k → Bool
  | .loadPrivate .. | .storePrivate .. | .returnState .. => false
  | _ => true

/-- Register requiring a nonzero operand for Euclidean division. -/
def divisor : Instr v p r k → Option (Fin r)
  | .binary .div _ _ y _ | .binary .mod _ _ y _ => some y
  | _ => none

/-- The admissibility check uses the original bank before a binary opcode can overwrite its
own divisor. -/
def enabled (i : Instr v p r k) (s : State w p r) : Bool :=
  permitted i && (divisor i).all fun y => decide (s.reg y ≠ 0)

/-- Translate a decoded ordinary action to the local/shared instructions of §7.2. -/
def nativeAction : CallAction w (LogConfig w p r) → TeamRAM.Instr w (State w p r)
  | .localStep s => .localStep ⟨s.pc, s.reg⟩ .plus
  | .branch f => .choose fun b => ⟨(f b).pc, (f b).reg⟩
  | .read a f => .load a fun v => ⟨(f v).pc, (f v).reg⟩
  | .write a v s => .store a v ⟨s.pc, s.reg⟩
  | .finish none => .accept
  | .finish (some _) | .reject => .reject

/-- The signed private macros have exactly the private word input and choice list in the
manuscript's local call semantics. -/
abbrev Macros (w m : ℕ) := Fin m → List (Word w) → List Bool → Option TeamRAM.Sign

/-- The decoded finite table operating on actual persistent register values. -/
def Program.fetch (P : Program p r k m) (pub : Fin k → Word w) (macros : Macros w m)
    (s : State w p r) : TeamRAM.Instr w (State w p r) :=
  match P.tag s.pc with
  | .native => let i := P.base.code s.pc
               if enabled i s then nativeAction ((i.resize w).runLogged pub s.logged) else .reject
  | .sign minus next => .localStep { s with pc := next } (if minus then .minus else .plus)
  | .call j a l next => .call (s.reg a) (s.reg l).val (macros j) {s with pc := next}
  | .callReg idReg a l next =>
    match TeamOpcodeSelect.select m (s.reg idReg).val with
    | some j => .call (s.reg a) (s.reg l).val (macros j) {s with pc := next}
    | none => .reject

/-- A typed exit tells the enclosing processor which continuation and old-word probes to run. -/
inductive Exit (p r m : ℕ) where
  | native (action : ISA.Callback p r)
  | sign (negative : Bool) (next : Fin p)
  | call (routine : Fin m) (address length : Fin r) (next : Fin p)
  deriving DecidableEq, Fintype

/-- A dynamically selected subroutine reaches the same typed callback as a literal
routine number. An invalid identifier rejects before any private choice or probe. -/
def selectedExit (id : Option (Fin m)) (address length : Fin r) (next : Fin p) : Exit p r m :=
  id.elim (.native .reject) (fun j => .call j address length next)

/-- The semantics of the physical exit after arithmetic register preparation. -/
def Exit.action (macros : Macros w m) (s : LogConfig w p r) : Exit p r m → TeamRAM.Instr w (State w p r)
  | .native cb => nativeAction (cb.action s)
  | .sign b next => .localStep ⟨next, s.reg⟩ (if b then .minus else .plus)
  | .call j a l next => .call (s.reg a) (s.reg l).val (macros j) ⟨next, s.reg⟩

/-- The typed exit and the bank prepared before the external word or choice is obtained. -/
def prepare (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) : Exit p r m × LogConfig w p r :=
  match P.tag s.pc with
  | .native => let i := P.base.code s.pc
               if enabled i s then
                 (.native (ISA.exitFor i ((ISA.jumpTest i s.logged).getD false)), ISA.post i pub s.logged)
               else (.native .reject, s.logged)
  | .sign b next => (.sign b next, s.logged)
  | .call j a l next => (.call j a l next, s.logged)
  | .callReg idReg a l next => (selectedExit (TeamOpcodeSelect.select m (s.reg idReg).val) a l next,s.logged)

/-- The word-level dispatcher obtains precisely the next adaptive instruction, with no
prior access to the unknown word returned by a shared-memory load. -/
theorem prepare_action (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) (macros : Macros w m) :
    (prepare P pub s).1.action macros (prepare P pub s).2 = P.fetch pub macros s := by
  cases h : P.tag s.pc with
  | native =>
    by_cases he : enabled (P.base.code s.pc) s = true
    · simp only [prepare, Program.fetch, h, he, ↓reduceIte, Exit.action, ISA.callback_action]
    · simp [prepare, Program.fetch, h, he, Exit.action, nativeAction, ISA.Callback.action]
  | sign b j => simp [prepare, Program.fetch, h, Exit.action, State.logged]
  | call j a l q => simp [prepare, Program.fetch, h, Exit.action, State.logged]

  | callReg idReg a l next =>
    cases hs : TeamOpcodeSelect.select m (s.reg idReg).val <;>
      simp [prepare,Program.fetch,h,hs,selectedExit,Exit.action,nativeAction,ISA.Callback.action,State.logged]

end TeamOpcode

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.RoutingISA
section


/-!
# Fixed instruction tables for the packed evaluator

Straight-line statements, conditionals, binary choices, and bounded loops
compile to the finite team instruction set. The emitted table and all of its
jump targets are independent of the input length and of every runtime word.
Arithmetic, memory probes, and private macro calls occupy individual opcodes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Register bank shared by all fragments of the packed evaluator. -/
abbrev Reg := Fin 64

/-- Fixed public operand indices. Runtime arrays reside in addressed memory. -/
abbrev Arg := Fin 32

/-- Fixed entry points for read-only private routines. -/
abbrev Macro := Fin 8

/-- Structured assembly on the ordinary signed team opcodes. No statement
takes a function of the runtime word bank or shared memory as its operand. -/
inductive Code where
  | nop
  | constant (dst : Reg) (value : Word 8)
  | publicWord (dst : Reg) (arg : Arg)
  | copy (dst src : Reg)
  | binary (op : BinaryOp) (dst x y : Reg)
  | load (dst addr : Reg)
  | store (addr src : Reg)
  | sign (negative : Bool)
  | call (routine : Macro) (addr len : Reg)
  | reject
  | accept
  | seq (first second : Code)
  | ifEq (x y : Reg) (yes no : Code)
  | ifLt (x y : Reg) (yes no : Code)
  | choose (yes no : Code)
  | whileLt (x y : Reg) (body : Code)

/-- A straight-line or branching block whose statements share the same bank. -/
def Code.block : List Code → Code
  | [] => .nop
  | [x] => x
  | x :: y :: tail => .seq x (.block (y :: tail))

/-- The number of fixed opcode slots before the fragment's continuation. -/
def Code.slots : Code → ℕ
  | .seq a b => a.slots + b.slots
  | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => 1 + a.slots + b.slots
  | .whileLt _ _ a => 1 + a.slots
  | _ => 1

/-- Every statement, including the empty block, has an actual entry slot. -/
theorem Code.slots_pos (c : Code) : 0 < c.slots := by
  induction c <;> simp only [slots] <;> omega

/-- The ordinary opcode and its optional signed/private extension at one PC. -/
abbrev Line (p : ℕ) := Instr 8 p 64 32 × TeamOpcode.Tag p 64 8

/-- Resolve structured labels relative to the start of a fragment and emit one
actual instruction. A sequence exits its first part directly into its second. -/
def Code.emit {p : ℕ} (label : ℕ → Fin p) (pc start finish : ℕ) : Code → Line p
  | .nop => (.jumpEq 0 0 (label finish) (label finish), .native)
  | .constant d v => (.constant d v (label finish), .native)
  | .publicWord d i => (.publicWord d i (label finish), .native)
  | .copy d s => (.copy d s (label finish), .native)
  | .binary op d x y => (.binary op d x y (label finish), .native)
  | .load d a => (.readExternal d a (label finish), .native)
  | .store a s => (.writeExternal a s (label finish), .native)
  | .sign b => (.reject, .sign b (label finish))
  | .call j a l => (.reject, .call j a l (label finish))
  | .reject => (.reject, .native)
  | .accept => (.accept, .native)
  | .seq a b =>
    if pc < start + a.slots then a.emit label pc start (start + a.slots)
    else b.emit label pc (start + a.slots) finish
  | .ifEq x y a b =>
    if pc = start then (.jumpEq x y (label (start+1)) (label (start+1+a.slots)), .native)
    else if pc < start + 1 + a.slots then a.emit label pc (start+1) finish
    else b.emit label pc (start+1+a.slots) finish
  | .ifLt x y a b =>
    if pc = start then (.jumpLt x y (label (start+1)) (label (start+1+a.slots)), .native)
    else if pc < start + 1 + a.slots then a.emit label pc (start+1) finish
    else b.emit label pc (start+1+a.slots) finish
  | .choose a b =>
    if pc = start then (.choose (label (start+1)) (label (start+1+a.slots)), .native)
    else if pc < start + 1 + a.slots then a.emit label pc (start+1) finish
    else b.emit label pc (start+1+a.slots) finish
  | .whileLt x y body =>
    if pc = start then (.jumpLt x y (label (start+1)) (label finish), .native)
    else body.emit label pc (start+1) start

/-- The final program counter accepts normal fall-through from the complete table. -/
def Code.row (c : Code) (pc : Fin (c.slots + 1)) : Line (c.slots + 1) :=
  if pc.val < c.slots then c.emit (fun j ↦ ⟨min j c.slots, by omega⟩) pc.val 0 c.slots
  else (.accept, .native)

/-- Compile the length-independent control graph to the same table the signed
physical processor dispatcher fetches. -/
def Code.program (c : Code) : TeamOpcode.Program (c.slots + 1) 64 32 8 where
  base := { literalWidth := 8, entry := 0, code := fun pc ↦ (c.row pc).1 }
  tag := fun pc ↦ (c.row pc).2

/-- The final fall-through instruction of the emitted table really accepts. -/
theorem Code.fetch_finish (c : Code) {w : ℕ} (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (regs : Reg → Word w) :
    c.program.fetch pub macros ⟨Fin.last c.slots, regs⟩ = .accept := by
  simp [program, row, TeamOpcode.Program.fetch, TeamOpcode.enabled, TeamOpcode.permitted,
    TeamOpcode.divisor, Instr.resize, Instr.runLogged, Instr.run, CallAction.mapState, TeamOpcode.nativeAction]

/-- Read a frame word at `public[0]+field` using an address and constant scratch
register. The frame is shared addressed memory, so dynamically computed values
come from actual earlier stores. -/
def readFrame (dst address scratch : Reg) (field : Word 8) : Code :=
  .block [.publicWord address 0, .constant scratch field, .binary .add address address scratch,
    .load dst address]

/-- Store a frame word through the same fixed addressing convention. -/
def writeFrame (src address scratch : Reg) (field : Word 8) : Code :=
  .block [.publicWord address 0, .constant scratch field, .binary .add address address scratch,
    .store address src]

end RoutingISA

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0208
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISARuns
section
/-!
# Execution of structured team assembly

The trace retains every fetched old word, binary branch choice, private macro
choice, and signed contribution. A conditional or loop test takes one ordinary
tick. A straight-line operation uses the same action and word semantics as
the physical instruction dispatcher.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Contents of all 64 word registers. -/
abbrev Bank (w : ℕ) := Reg → Word w

/-- Ordinary no-probe instruction event. -/
def tick (w : ℕ) : TeamRAM.Event w := ⟨.ordinary none, [], [], .plus⟩

/-- One binary guess, retaining its identity in the trace. -/
def choiceTick (w : ℕ) (b : Bool) : TeamRAM.Event w := ⟨.ordinary none, [], [b], .plus⟩

/-- Single instruction with a fall-through destination. -/
def Code.isAtom : Code → Bool
  | .nop | .constant .. | .publicWord .. | .copy .. | .binary .. | .load .. | .store .. |
    .sign .. | .call .. => true
  | _ => false

/-- Data and signed contribution of one primitive statement, ignoring just its
fixed successor PC. Division and remainder reject on a zero divisor. -/
def Code.atom {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    Code → TeamRAM.Instr w (Bank w)
  | .nop => .localStep s .plus
  | .constant d v => .localStep (Function.update s d (Fin.ofNat _ v.val)) .plus
  | .publicWord d i => .localStep (Function.update s d (pub i)) .plus
  | .copy d x => .localStep (Function.update s d (s x)) .plus
  | .binary op d x y =>
    if (op = .div ∨ op = .mod) ∧ s y = 0 then .reject
    else .localStep (Function.update s d (op.eval (s x) (s y))) .plus
  | .load d a => .load (s a) (Function.update s d)
  | .store a v => .store (s a) (s v) s
  | .sign b => .localStep s (if b then .minus else .plus)
  | .call j a l => .call (s a) (s l).val (macros j) s
  | .accept => .accept
  | _ => .reject

/-- Normal return of one fixed assembly fragment. Early rejection or acceptance
does not return to the fragment's continuation. -/
inductive Runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) :
    Code → Bank w → Memory w → List (TeamRAM.Event w) → Bank w → Memory w → Prop where
  | atom {c s m a s' sign bits} (hc : c.isAtom = true)
      (ha : (c.atom pub macros s).action = some a)
      (hs : (c.atom pub macros s).advance bits (TeamRAM.previous m a) = some (s', sign)) :
      Runs pub macros c s m [⟨a, TeamRAM.previous m a, bits, sign⟩] s' (TeamRAM.afterAction m a)
  | seq {a b s m es s' m' fs s'' m''} (first : Runs pub macros a s m es s' m')
      (second : Runs pub macros b s' m' fs s'' m'') :
      Runs pub macros (.seq a b) s m (es ++ fs) s'' m''
  | ifEq {x y a b s m es s' m'} (h : Runs pub macros (if s x = s y then a else b) s m es s' m') :
      Runs pub macros (.ifEq x y a b) s m (tick w :: es) s' m'
  | ifLt {x y a b s m es s' m'} (h : Runs pub macros (if s x < s y then a else b) s m es s' m') :
      Runs pub macros (.ifLt x y a b) s m (tick w :: es) s' m'
  | choose {a b s m es s' m'} (bit : Bool)
      (h : Runs pub macros (if bit then a else b) s m es s' m') :
      Runs pub macros (.choose a b) s m (choiceTick w bit :: es) s' m'
  | whileDone {x y body s m} (h : ¬ s x < s y) :
      Runs pub macros (.whileLt x y body) s m [tick w] s m
  | whileStep {x y body s m es s' m' fs s'' m''} (guard : s x < s y)
      (step : Runs pub macros body s m es s' m')
      (loop : Runs pub macros (.whileLt x y body) s' m' fs s'' m'') :
      Runs pub macros (.whileLt x y body) s m (tick w :: (es ++ fs)) s'' m''

/-- Native execution up to a control-flow join, retaining the final registers
and actual memory. -/
inductive NativePrefix {w : ℕ} {S : Type*} (P : S → TeamRAM.Instr w S) :
    S → Memory w → List (TeamRAM.Event w) → S → Memory w → Prop where
  | nil (s m) : NativePrefix P s m [] s m
  | cons {s m a bits next sign rest z mz}
      (ha : (P s).action = some a)
      (hs : (P s).advance bits (TeamRAM.previous m a) = some (next, sign))
      (tail : NativePrefix P next (TeamRAM.afterAction m a) rest z mz) :
      NativePrefix P s m (⟨a, TeamRAM.previous m a, bits, sign⟩ :: rest) z mz

/-- Sequencing two fetched native paths preserves all the events and states. -/
theorem NativePrefix.append {w : ℕ} {S : Type*} {P : S → TeamRAM.Instr w S} {s m es t mt fs z mz}
    (first : NativePrefix P s m es t mt) (second : NativePrefix P t mt fs z mz) :
    NativePrefix P s m (es ++ fs) z mz := by
  induction first with
  | nil => exact second
  | cons ha hs _ ih => exact .cons ha hs (ih second)

/-- Closing a native prefix at an actual accepting halt gives the exact
shared-memory execute result on the recorded binary choices. -/
theorem NativePrefix.execute {w : ℕ} {S : Type*} {P : S → TeamRAM.Instr w S} {s m es t mt}
    (h : NativePrefix P s m es t mt) (halt : P t = .accept) :
    TeamRAM.execute P s m (es.map TeamRAM.Event.choices) = some es := by
  induction h with
  | nil => simp [TeamRAM.execute, halt]
  | cons ha hs _ ih => simp [TeamRAM.execute, ha, hs, ih halt]

/-- Execute a fixed single instruction which takes an ordinary local tick. -/
theorem Runs.localStep {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s s' : Bank w} (m : Memory w) (hc : c.isAtom = true)
    (h : c.atom pub macros s = .localStep s' .plus) :
    Runs pub macros c s m [tick w] s' m :=
  .atom hc (by rw [h]; rfl) (by rw [h]; rfl)

/-- Load from the actual word address and record its previous contents. -/
theorem Runs.load {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (d a : Reg) (s : Bank w) (m : Memory w) :
    Runs pub macros (.load d a) s m [⟨.ordinary (some ((s a).val, none)), [m (s a).val], [], .plus⟩]
      (Function.update s d (m (s a).val)) m :=
  .atom rfl rfl rfl

/-- Store a shared word, preserving its true prior value in the chronological record. -/
theorem Runs.store {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (a v : Reg) (s : Bank w) (m : Memory w) :
    Runs pub macros (.store a v) s m
      [⟨.ordinary (some ((s a).val, some (s v))), [m (s a).val], [], .plus⟩]
      s (Function.update m (s a).val (s v)) :=
  .atom rfl rfl rfl

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISALink
section
/-!
# Instruction fetching in linked evaluator fragments

A fragment occupies a half-open interval of the fixed instruction table.
Its final label can be the next fragment's entry or the enclosing loop test.
The decoder preserves the runtime word bank and chronological events.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w p : ℕ}

/-- Interpret one fixed ordinary/signed opcode row at the current machine state. -/
def fetchLine (row : Line p) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : TeamOpcode.State w p 64) : TeamRAM.Instr w (TeamOpcode.State w p 64) :=
  match row.2 with
  | .native => if TeamOpcode.enabled row.1 s then
      TeamOpcode.nativeAction ((row.1.resize w).runLogged pub s.logged) else .reject
  | .sign b next => .localStep {s with pc := next} (if b then .minus else .plus)
  | .call j a l next => .call (s.reg a) (s.reg l).val (macros j) {s with pc := next}
  | .callReg idReg a l next =>
    match TeamOpcodeSelect.select 8 (s.reg idReg).val with
    | some j => .call (s.reg a) (s.reg l).val (macros j) {s with pc := next}
    | none => .reject

/-- Interpret an indexed table without changing the runtime instruction semantics. -/
def fetch (rows : Fin p → Line p) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : TeamOpcode.State w p 64) : TeamRAM.Instr w (TeamOpcode.State w p 64) :=
  fetchLine (rows s.pc) pub macros s

/-- Fetch of the assembled table uses the standard signed team dispatcher. -/
theorem fetch_row (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : TeamOpcode.State w (c.slots+1) 64) :
    fetch c.row pub macros s = c.program.fetch pub macros s := by
  cases h : (c.row s.pc).2 <;> simp [fetch, fetchLine, Code.program, TeamOpcode.Program.fetch, h]
  all_goals first | rfl | (split <;> rename_i he <;> simp [he])

/-- Install a fixed continuation on every successful transition of a primitive
statement. No chronological memory event or private choice changes. -/
def resume (pc : Fin p) : TeamRAM.Instr w (Bank w) → TeamRAM.Instr w (TeamOpcode.State w p 64)
  | .accept => .accept
  | .reject => .reject
  | .localStep next b => .localStep ⟨pc, next⟩ b
  | .choose f => .choose fun b ↦ ⟨pc, f b⟩
  | .load a f => .load a fun v ↦ ⟨pc, f v⟩
  | .store a v s => .store a v ⟨pc, s⟩
  | .call a q run s => .call a q run ⟨pc, s⟩

/-- Installing the next PC preserves the requested memory operation. -/
theorem resume_action (pc : Fin p) (i : TeamRAM.Instr w (Bank w)) :
    (resume pc i).action = i.action := by cases i <;> rfl

/-- A resumed opcode carries exactly the same new bank and path sign. -/
theorem resume_advance (pc : Fin p) (i : TeamRAM.Instr w (Bank w))
    (bits : List Bool) (vs : List (Word w)) :
    (resume pc i).advance bits vs = (i.advance bits vs).map fun (s,b) ↦ (⟨pc,s⟩,b) := by
  cases i <;> cases bits <;> cases vs <;>
    simp [resume, TeamRAM.Instr.advance]
  all_goals first | rename_i tail; cases tail <;> rfl | split <;> simp_all [Function.comp_def]


/-- Fetching a primitive row gives its word operation with the linked continuation. -/
theorem fetch_atom (label : ℕ → Fin p) (pc start finish : ℕ) (c : Code)
    (hc : c.isAtom = true) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    fetchLine (c.emit label pc start finish) pub macros ⟨label pc,s⟩ =
      resume (label finish) (c.atom pub macros s) := by
  cases c <;> try contradiction
  case binary op d x y =>
    cases op <;> by_cases hz : s y = 0 <;>
      simp [Code.emit, Code.atom, fetchLine, TeamOpcode.enabled, TeamOpcode.permitted,
        TeamOpcode.divisor, Instr.resize, Instr.runLogged, Instr.nextLog, Instr.run,
        TeamOpcode.State.logged, TeamOpcode.nativeAction, CallAction.mapState, Config.put,
        LogConfig.denote, resume, hz]
  all_goals
    simp [Code.emit, Code.atom, fetchLine, TeamOpcode.enabled, TeamOpcode.permitted,
      TeamOpcode.divisor, Instr.resize, Instr.runLogged, Instr.nextLog, Instr.run,
      TeamOpcode.State.logged, TeamOpcode.nativeAction, CallAction.mapState, Config.put,
      LogConfig.denote, resume]

/-- The equality test changes only the program counter. -/
theorem fetch_jumpEq (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (pc a b : Fin p) (s : Bank w) (x y : Reg) :
    fetchLine (.jumpEq x y a b, .native) pub macros ⟨pc,s⟩ =
      .localStep ⟨if s x = s y then a else b, s⟩ .plus := by
  rfl

/-- The unsigned less-than test changes only the program counter. -/
theorem fetch_jumpLt (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (pc a b : Fin p) (s : Bank w) (x y : Reg) :
    fetchLine (.jumpLt x y a b, .native) pub macros ⟨pc,s⟩ =
      .localStep ⟨if s x < s y then a else b, s⟩ .plus := by
  rfl

/-- A guess chooses one of two fixed destinations, preserving the registers. -/
theorem fetch_choose (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (pc a b : Fin p) (s : Bank w) :
    fetchLine (.choose a b, .native) pub macros ⟨pc,s⟩ =
      .choose fun v ↦ ⟨if v then a else b, s⟩ := by rfl

/-- All fetched rows in the fragment's interval are the fixed rows emitted
for this fragment, including the jump to its enclosing continuation. -/
def Contains (rows : Fin p → Line p) (label : ℕ → Fin p) (start finish : ℕ) (c : Code) : Prop :=
  ∀ i, start ≤ i → i < start+c.slots → rows (label i) = c.emit label i start finish

private theorem NativePrefix.jump {S : Type*} {P : S → TeamRAM.Instr w S} {s m q es z mz}
    (hp : P s = .localStep q .plus) (tail : NativePrefix P q m es z mz) :
    NativePrefix P s m (tick w :: es) z mz :=
  .cons (by rw [hp]; rfl) (by rw [hp]; rfl) tail

theorem NativePrefix.guess {S : Type*} {P : S → TeamRAM.Instr w S} {s m f es z mz} (b : Bool)
    (hp : P s = .choose f) (tail : NativePrefix P (f b) m es z mz) :
    NativePrefix P s m (choiceTick w b :: es) z mz :=
  .cons (by rw [hp]; rfl) (by rw [hp]; rfl) tail

/-- The true branch occupies the interval immediately after its test. -/
theorem Contains.forkLeft {rows : Fin p → Line p} {label : ℕ → Fin p}
    {c a b : Code} {start finish : ℕ} (hc : Contains rows label start finish c)
    (size : c.slots = 1 + a.slots + b.slots)
    (emit : ∀ i, start < i → i < start+1+a.slots →
      c.emit label i start finish = a.emit label i (start+1) finish) :
    Contains rows label (start+1) finish a := by
  intro i hlo hhi
  exact (hc i (by omega) (by omega)).trans (emit i (by omega) hhi)

/-- The false branch follows the test and the entire true branch. -/
theorem Contains.forkRight {rows : Fin p → Line p} {label : ℕ → Fin p}
    {c a b : Code} {start finish : ℕ} (hc : Contains rows label start finish c)
    (size : c.slots = 1 + a.slots + b.slots)
    (emit : ∀ i, start < i → start+1+a.slots ≤ i →
      c.emit label i start finish = b.emit label i (start+1+a.slots) finish) :
    Contains rows label (start+1+a.slots) finish b := by
  intro i hlo hhi
  exact (hc i (by omega) (by omega)).trans (emit i (by omega) hlo)

/-- Fetch the entry of a fragment from the containing table. -/
theorem fetch_entry {rows : Fin p → Line p} {label : ℕ → Fin p} {start finish : ℕ}
    {c : Code} (hc : Contains rows label start finish c) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    fetch rows pub macros ⟨label start,s⟩ =
      fetchLine (c.emit label start start finish) pub macros ⟨label start,s⟩ := by
  exact congrArg (fun l ↦ fetchLine l pub macros ⟨label start,s⟩)
    (hc start le_rfl (Nat.lt_add_of_pos_right c.slots_pos))

/-- Every normal structured execution is the actual word-ISA path in any
instruction table that contains the fragment at the given interval. -/
theorem Runs.nativePrefix {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt)
    (rows : Fin p → Line p) (label : ℕ → Fin p) {start finish : ℕ}
    (hc : Contains rows label start finish c) :
    NativePrefix (fetch rows pub macros) ⟨label start,s⟩ m es ⟨label finish,t⟩ mt := by
  induction run generalizing start finish with
  | @atom c s m a s' sign bits atomic action advance =>
    have hf := (fetch_entry hc pub macros s).trans
      (fetch_atom label start start finish c atomic pub macros s)
    exact .cons (by rw [hf, resume_action, action])
      (by rw [hf, resume_advance, advance]; rfl) (.nil ..)
  | @seq a b s m es s' m' fs t mt first second ih₁ ih₂ =>
    have left : Contains rows label start (start+a.slots) a := by
      intro i hi hj
      rw [hc i hi (by simp only [Code.slots]; omega)]
      simp [Code.emit, hj]
    have right : Contains rows label (start+a.slots) finish b := by
      intro i hi hj
      rw [hc i (by omega) (by simp only [Code.slots]; omega)]
      simp [Code.emit, not_lt.mpr hi]
    exact (ih₁ left).append (ih₂ right)
  | @ifEq x y a b s m es t mt branch ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_jumpEq pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
    by_cases hbit : s x = s y
    · have child := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left (hi)])
      simp only [hbit, ite_true] at ih
      apply NativePrefix.jump _ (ih child)
      simpa only [hbit, ite_true] using hf
    · have child := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [hbit, ite_false] at ih
      apply NativePrefix.jump _ (ih child)
      simpa only [hbit, ite_false] using hf
  | @ifLt x y a b s m es t mt branch ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_jumpLt pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
    by_cases hbit : s x < s y
    · have child := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left (hi)])
      simp only [hbit, ite_true] at ih
      apply NativePrefix.jump _ (ih child)
      simpa only [hbit, ite_true] using hf
    · have child := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [hbit, ite_false] at ih
      apply NativePrefix.jump _ (ih child)
      simpa only [hbit, ite_false] using hf
  | @choose a b s m es t mt bit branch ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_choose pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s)
    by_cases hb : bit = true
    · have child := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left (hi)])
      simp only [hb, ite_true] at ih
      apply NativePrefix.guess bit hf
      simpa only [hb, ite_true] using ih child
    · have child := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp [hb] at ih
      apply NativePrefix.guess bit hf
      simpa [hb] using ih child
  | @whileDone x y body s m h =>
    have hf := fetch_entry hc pub macros s
    apply NativePrefix.jump _ (.nil ..)
    simpa only [Code.emit, ite_true, fetch_jumpLt, ite_eq_right h] using hf
  | @whileStep x y body s m es s' m' fs t mt guard first loop ih₁ ih₂ =>
    have child : Contains rows label (start+1) start body := by
      intro i hlo hhi
      rw [hc i (by omega) (by simp only [Code.slots]; omega)]
      simp only [Code.emit, ite_eq_right (by omega : i ≠ start)]
    apply NativePrefix.jump _ ((ih₁ child).append (ih₂ hc))
    simpa only [Code.emit, ite_true, fetch_jumpLt, ite_eq_left guard] using fetch_entry hc pub macros s

/-- Closing the emitted top-level table at its accepting continuation gives
exactly the events and private choices of the structured execution. -/
theorem Runs.execute {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt) :
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es := by
  let lab (i : ℕ) : Fin (c.slots+1) := ⟨min i c.slots, by omega⟩
  have hc : Contains c.row lab 0 c.slots c := by
    intro i _ hi
    have hlt : i < c.slots := by omega
    simp [lab, Code.row, min_eq_left hlt.le, hlt]
  have pref := run.nativePrefix c.row lab hc
  rw [show fetch c.row pub macros = c.program.fetch pub macros by funext q; exact fetch_row c pub macros q] at pref
  have atZero : lab 0 = 0 := Fin.ext (by simp [lab])
  have atLast : lab c.slots = Fin.last c.slots := Fin.ext (by simp [lab])
  rw [atZero, atLast] at pref
  exact pref.execute (c.fetch_finish pub macros t)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISADeterministic
section
/-! # Unique execution of deterministic structured instruction fragments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- These fragments contain neither a private call nor a branch guess. -/
def Code.deterministic : Code → Bool
  | .choose .. | .call .. => false
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b => a.deterministic && b.deterministic
  | .whileLt _ _ a => a.deterministic
  | _ => true

theorem deterministic_atom_bits {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {bs : List Bool} {v : List (Word w)} {z : TeamRAM.Sign}
    (h : c.deterministic = true) (ha : (c.atom pub macros s).advance bs v = some (t,z)) : bs = [] := by
  by_contra hn
  obtain ⟨b,bs,rfl⟩ := List.exists_cons_of_ne_nil hn
  cases c <;> simp [Code.atom, TeamRAM.Instr.advance, Code.deterministic] at h ha
  case binary op dst x y =>
    by_cases hz : (op = .div ∨ op = .mod) ∧ s y = 0 <;> simp [hz] at ha

/-- The full event trace and both return values of deterministic assembly are unique.
The claim includes loops whose bounds are held in registers. -/
theorem Runs.unique_of_deterministic {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) (hc : c.deterministic = true)
    {fs u mu} (r' : Runs pub macros c s m fs u mu) : es = fs ∧ t = u ∧ mt = mu := by
  induction r generalizing fs u mu with
  | @atom c s m a t z bs atomic action advance =>
    cases r' with
    | @atom _ _ _ a' t' z' bs' _ action' advance' =>
      have he := Option.some.inj (action.symm.trans action')
      subst a'
      have hb := deterministic_atom_bits hc advance
      have hb' := deterministic_atom_bits hc advance'
      subst bs
      subst bs'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (advance.symm.trans advance'))
      exact ⟨rfl,rfl,rfl⟩
    | _ => contradiction
  | seq first second ih₁ ih₂ =>
    obtain ⟨hd,he⟩ := Bool.and_eq_true_iff.mp hc
    cases r' with
    | atom ha _ _ => cases ha
    | seq a b =>
      obtain ⟨rfl,rfl,rfl⟩ := ih₁ hd a
      obtain ⟨rfl,rfl,rfl⟩ := ih₂ he b
      exact ⟨rfl,rfl,rfl⟩
  | ifEq branch ih =>
    obtain ⟨hd,he⟩ := Bool.and_eq_true_iff.mp hc
    cases r' with
    | atom ha _ _ => cases ha
    | ifEq other =>
      obtain ⟨rfl,rfl,rfl⟩ := ih (by split <;> assumption) other
      exact ⟨rfl,rfl,rfl⟩
  | ifLt branch ih =>
    obtain ⟨hd,he⟩ := Bool.and_eq_true_iff.mp hc
    cases r' with
    | atom ha _ _ => cases ha
    | ifLt other =>
      obtain ⟨rfl,rfl,rfl⟩ := ih (by split <;> assumption) other
      exact ⟨rfl,rfl,rfl⟩
  | choose => contradiction
  | whileDone guard =>
    cases r' with
    | atom ha _ _ => cases ha
    | whileDone => exact ⟨rfl,rfl,rfl⟩
    | whileStep => contradiction
  | whileStep guard first next ih₁ ih₂ =>
    cases r' with
    | atom ha _ _ => cases ha
    | whileDone => contradiction
    | whileStep _ a b =>
      obtain ⟨rfl,rfl,rfl⟩ := ih₁ hc a
      obtain ⟨rfl,rfl,rfl⟩ := ih₂ hc b
      exact ⟨rfl,rfl,rfl⟩

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISABlockAppend
section
/-! # Joining nonempty instruction blocks

Splitting a block at an interior boundary preserves its instruction count and
the full event trace, register bank and memory of each successful execution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Normal execution of a sequence splits at the state reached by the first statement. -/
theorem Runs.seq_iff {a b : Code} {s m es t mt} :
    Runs pub macros (.seq a b) s m es t mt ↔
      ∃ u mu fs gs, es = fs ++ gs ∧ Runs pub macros a s m fs u mu ∧
        Runs pub macros b u mu gs t mt := by
  constructor
  · intro run
    cases run with
    | atom ha _ _ => cases ha
    | seq first second => exact ⟨_, _, _, _, rfl, first, second⟩
  · rintro ⟨_, _, _, _, rfl, first, second⟩
    exact first.seq second

theorem seq_assoc {a b c : Code} {s m es t mt} :
    Runs pub macros (.seq a (.seq b c)) s m es t mt ↔
      Runs pub macros (.seq (.seq a b) c) s m es t mt := by
  constructor
  · intro run
    obtain ⟨_, _, _, _, rfl, first, tail⟩ := Runs.seq_iff.mp run
    obtain ⟨_, _, _, _, rfl, mid, last⟩ := Runs.seq_iff.mp tail
    simpa only [List.append_assoc] using (first.seq mid).seq last
  · intro run
    obtain ⟨_, _, _, _, rfl, head, last⟩ := Runs.seq_iff.mp run
    obtain ⟨_, _, _, _, rfl, first, mid⟩ := Runs.seq_iff.mp head
    simpa only [List.append_assoc] using first.seq (mid.seq last)

/-- Running concatenated nonempty blocks is equivalent to sequencing their executions. -/
theorem Runs.block_append_iff {a b : List Code} (ha : a ≠ []) (hb : b ≠ [])
    {s m es t mt} :
    Runs pub macros (.block (a ++ b)) s m es t mt ↔
      Runs pub macros (.seq (.block a) (.block b)) s m es t mt := by
  obtain ⟨z, zs, rfl⟩ := List.exists_cons_of_ne_nil hb
  induction a generalizing s m es t mt with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change Runs _ _ (.seq x (.block ((y :: ys) ++ (z :: zs)))) _ _ _ _ _ ↔
        Runs _ _ (.seq (.seq x (.block (y :: ys))) (.block (z :: zs))) _ _ _ _ _
      rw [← seq_assoc]
      simp only [Runs.seq_iff, ih (List.cons_ne_nil _ _)]

/-- The split of a nonempty instruction block introduces no additional opcode slot. -/
theorem Code.slots_block_append {a b : List Code} (ha : a ≠ []) (hb : b ≠ []) :
    (Code.block (a ++ b)).slots = (Code.block a).slots + (Code.block b).slots := by
  obtain ⟨z, zs, rfl⟩ := List.exists_cons_of_ne_nil hb
  induction a with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change x.slots + (Code.block ((y :: ys) ++ (z :: zs))).slots =
        x.slots + (Code.block (y :: ys)).slots + (Code.block (z :: zs)).slots
      rw [ih (List.cons_ne_nil _ _), Nat.add_assoc]

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISARegisterFrame
section
/-! # Register preservation across structured native RAM executions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A fixed assembly fragment never assigns to this register on either branch or inside a loop. -/
def Code.keeps (k : Reg) : Code → Bool
  | .constant d _ | .publicWord d _ | .copy d _ | .binary _ d _ _ | .load d _ => decide (k ≠ d)
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => a.keeps k && b.keeps k
  | .whileLt _ _ a => a.keeps k
  | _ => true

private theorem atom_keep {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {bs : List Bool} {vs : List (Word w)} {z : TeamRAM.Sign}
    {k : Reg} (keep : c.keeps k = true) (ok : (c.atom pub macros s).advance bs vs = some (t,z)) :
    t k = s k := by
  cases c <;> simp only [Code.keeps, decide_eq_true_eq] at keep <;> simp only [Code.atom] at ok
  case binary op d x y =>
    split at ok
    · simp [TeamRAM.Instr.advance] at ok
    · cases bs <;> cases vs <;> simp [TeamRAM.Instr.advance] at ok
      exact ok.1 ▸ Function.update_of_ne keep ..
  case load d a =>
    cases vs with
    | nil => cases bs <;> simp [TeamRAM.Instr.advance] at ok
    | cons v vs => cases vs <;> cases bs <;> simp [TeamRAM.Instr.advance] at ok
                   exact ok.1 ▸ Function.update_of_ne keep ..
  case store a v =>
    cases vs with
    | nil => cases bs <;> simp [TeamRAM.Instr.advance] at ok
    | cons x xs => cases xs <;> cases bs <;> simp [TeamRAM.Instr.advance] at ok
                   exact congrFun ok.1.symm k
  case call j a l =>
    simp only [TeamRAM.Instr.advance] at ok
    split at ok
    · obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp ok
      exact congrFun (congrArg Prod.fst he).symm k
    · contradiction
  all_goals
    cases bs <;> cases vs <;> simp [TeamRAM.Instr.advance] at ok
  all_goals first | exact congrFun ok.1.symm k | exact ok.1 ▸ Function.update_of_ne keep ..

/-- Every genuine run preserves registers that are never destinations in the assembled code. -/
theorem Runs.keepsReg {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt) {k : Reg}
    (keep : c.keeps k = true) : t k = s k := by
  induction run with
  | atom _ _ advance => exact atom_keep keep advance
  | seq _ _ h₁ h₂ =>
    obtain ⟨h₁',h₂'⟩ := Bool.and_eq_true_iff.mp keep
    exact (h₂ h₂').trans (h₁ h₁')
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp keep
    apply ih
    split <;> assumption
  | whileDone => rfl
  | whileStep _ _ _ ih₁ ih₂ => exact (ih₂ keep).trans (ih₁ keep)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAInverse
section
/-!
# Inverting the signed instruction table

Every accepting path from an assembled fragment either reaches an explicit
accept inside that fragment or returns normally and accepts in the continuation.
The decomposition retains the entire chronological trace, including private choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w p : ℕ}

/-- A structured path that stops inside a fragment at an explicit accept instruction. -/
inductive EarlyAccept {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) :
    Code → Bank w → Memory w → List (TeamRAM.Event w) → Prop where
  | accept {s m} : EarlyAccept pub macros .accept s m []
  | seqLeft {a b s m es} (h : EarlyAccept pub macros a s m es) :
      EarlyAccept pub macros (.seq a b) s m es
  | seqRight {a b s m es t mt fs} (r : Runs pub macros a s m es t mt)
      (h : EarlyAccept pub macros b t mt fs) : EarlyAccept pub macros (.seq a b) s m (es ++ fs)
  | ifEq {x y a b s m es} (h : EarlyAccept pub macros (if s x = s y then a else b) s m es) :
      EarlyAccept pub macros (.ifEq x y a b) s m (tick w :: es)
  | ifLt {x y a b s m es} (h : EarlyAccept pub macros (if s x < s y then a else b) s m es) :
      EarlyAccept pub macros (.ifLt x y a b) s m (tick w :: es)
  | choose {a b s m es} (bit : Bool)
      (h : EarlyAccept pub macros (if bit then a else b) s m es) :
      EarlyAccept pub macros (.choose a b) s m (choiceTick w bit :: es)
  | whileBody {x y a s m es} (guard : s x < s y) (h : EarlyAccept pub macros a s m es) :
      EarlyAccept pub macros (.whileLt x y a) s m (tick w :: es)
  | whileNext {x y a s m es t mt fs} (guard : s x < s y)
      (r : Runs pub macros a s m es t mt) (h : EarlyAccept pub macros (.whileLt x y a) t mt fs) :
      EarlyAccept pub macros (.whileLt x y a) s m (tick w :: (es ++ fs))

/-- A fragment whose successful paths can only leave by normal return. -/
def Code.withoutAccept : Code → Bool
  | .accept => false
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => a.withoutAccept && b.withoutAccept
  | .whileLt _ _ a => a.withoutAccept
  | _ => true

/-- Successful early termination requires an explicit accept somewhere in the fragment. -/
theorem EarlyAccept.containsAccept {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c s m es} (h : EarlyAccept pub macros c s m es) : c.withoutAccept = false := by
  induction h with
  | accept => rfl
  | seqLeft _ ih | seqRight _ _ ih | whileBody _ _ ih =>
    simp [Code.withoutAccept, ih]
  | whileNext _ _ _ ih => exact ih
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    split at ih <;> simp [Code.withoutAccept, ih]

/-- An accepting native trace with every previous word recovered from memory. -/
abbrev Path {S : Type*} (P : S → TeamRAM.Instr w S) (s : S) (m : Memory w)
    (es : List (TeamRAM.Event w)) := TeamRAM.Local P s es ∧ TeamRAM.Correct m es

private theorem Path.halt {S : Type*} {P : S → TeamRAM.Instr w S} {s m es}
    (h : Path P s m es) (ha : P s = .accept) : es = [] := by
  cases es with
  | nil => rfl
  | cons e es => simpa [TeamRAM.Local, ha, TeamRAM.Instr.action] using h.1

theorem Path.reject {S : Type*} {P : S → TeamRAM.Instr w S} {s m es}
    (h : Path P s m es) (ha : P s = .reject) : False := by
  cases es <;> simpa [TeamRAM.Local, ha, TeamRAM.Instr.action] using h.1

private theorem Path.uncons {S : Type*} {P : S → TeamRAM.Instr w S} {s m es}
    (h : Path P s m es) (hne : P s ≠ .accept) :
    ∃ a bits next sign fs, (P s).action = some a ∧
      (P s).advance bits (TeamRAM.previous m a) = some (next, sign) ∧
      Path P next (TeamRAM.afterAction m a) fs ∧ es = ⟨a, TeamRAM.previous m a, bits, sign⟩ :: fs := by
  cases es with
  | nil => exact (hne h.1).elim
  | cons e es =>
    obtain ⟨ha, next, hn, hl⟩ := h.1
    obtain ⟨ho, hm⟩ := h.2
    rcases e with ⟨a,vs,bs,sg⟩
    change vs = TeamRAM.previous m a at ho
    subst vs
    exact ⟨a,bs,next,sg,es,ha,hn,⟨hl,hm⟩,rfl⟩

private theorem Path.jump {S : Type*} {P : S → TeamRAM.Instr w S} {s m es next}
    (h : Path P s m es) (hp : P s = .localStep next .plus) :
    ∃ fs, es = tick w :: fs ∧ Path P next m fs := by
  obtain ⟨a,bits,t,sign,fs,ha,hn,ht,rfl⟩ := h.uncons (by simp [hp])
  rw [hp] at ha hn
  have := Option.some.inj ha
  subst a
  cases bits <;> simp [TeamRAM.Instr.advance, TeamRAM.previous] at hn
  obtain ⟨rfl,rfl⟩ := hn
  exact ⟨fs,rfl,ht⟩

theorem Path.guess {S : Type*} {P : S → TeamRAM.Instr w S} {s m es} {next : Bool → S}
    (h : Path P s m es) (hp : P s = .choose next) :
    ∃ b fs, es = choiceTick w b :: fs ∧ Path P (next b) m fs := by
  obtain ⟨a,bits,t,sign,fs,ha,hn,ht,rfl⟩ := h.uncons (by simp [hp])
  rw [hp] at ha hn
  have := Option.some.inj ha
  subst a
  cases bits with
  | nil => simp [TeamRAM.Instr.advance] at hn
  | cons b bs =>
    cases bs <;> simp [TeamRAM.Instr.advance, TeamRAM.previous] at hn
    obtain ⟨rfl,rfl⟩ := hn
    exact ⟨b,fs,rfl,ht⟩

/-- Either a fragment reaches an explicit accepting instruction or its normal
trace ends at the prescribed continuation, where the remaining native trace accepts. -/
private def Parsed (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (P : TeamOpcode.State w p 64 → TeamRAM.Instr w (TeamOpcode.State w p 64))
    (finish : Fin p) (c : Code) (s : Bank w) (m : Memory w) (es : List (TeamRAM.Event w)) :=
  EarlyAccept pub macros c s m es ∨ ∃ gs t mt fs, es = gs ++ fs ∧
    Runs pub macros c s m gs t mt ∧ Path P ⟨finish,t⟩ mt fs

private theorem Parsed.wrap {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {P : TeamOpcode.State w p 64 → TeamRAM.Instr w (TeamOpcode.State w p 64)}
    {finish c d s m z mz es} (h : Parsed pub macros P finish c s m es)
    (front : List (TeamRAM.Event w))
    (early : ∀ {gs}, EarlyAccept pub macros c s m gs → EarlyAccept pub macros d z mz (front ++ gs))
    (normal : ∀ {gs t mt}, Runs pub macros c s m gs t mt → Runs pub macros d z mz (front ++ gs) t mt) :
    Parsed pub macros P finish d z mz (front ++ es) := by
  rcases h with ha | ⟨gs,t,mt,fs,rfl,hr,hp⟩
  · exact .inl (early ha)
  · exact .inr ⟨front ++ gs,t,mt,fs,List.append_assoc .. |>.symm,normal hr,hp⟩

private theorem atom_ne_accept {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} (s : Bank w) (h : c.isAtom = true) (pc : Fin p) :
    resume pc (c.atom pub macros s) ≠ .accept := by
  cases c <;> try contradiction
  case binary op d x y =>
    by_cases bad : (op = .div ∨ op = .mod) ∧ s y = 0 <;> simp [Code.atom, bad, resume]
  all_goals simp [Code.atom, resume]

private theorem parseAtom {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {rows : Fin p → Line p} {label : ℕ → Fin p} {start finish : ℕ}
    {c : Code} {s m es} (hc : Contains rows label start finish c)
    (ha : c.isAtom = true) (path : Path (fetch rows pub macros) ⟨label start,s⟩ m es) :
    Parsed pub macros (fetch rows pub macros) (label finish) c s m es := by
  have hf := (fetch_entry hc pub macros s).trans
    (fetch_atom label start start finish c ha pub macros s)
  obtain ⟨act,bits,z,sign,fs,hact,hstep,ht,rfl⟩ :=
    path.uncons (hf ▸ atom_ne_accept s ha _)
  rw [hf, resume_action] at hact
  rw [hf, resume_advance, Option.map_eq_some_iff] at hstep
  obtain ⟨⟨t,sg⟩,hadv,he⟩ := hstep
  cases he
  exact .inr ⟨[_],t,_,fs,rfl,.atom ha hact hadv,ht⟩

private theorem parse {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {rows : Fin p → Line p} {label : ℕ → Fin p} (k : ℕ) :
    ∀ {c : Code} {start finish : ℕ} {s : Bank w} {m es},
      es.length + c.slots = k → Contains rows label start finish c →
      Path (fetch rows pub macros) ⟨label start,s⟩ m es →
      Parsed pub macros (fetch rows pub macros) (label finish) c s m es := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro c start finish s m es hk hc hp
    by_cases hatom : c.isAtom = true
    · exact parseAtom hc hatom hp
    cases c <;> try contradiction
    case accept =>
      have hf : fetch rows pub macros ⟨label start,s⟩ = .accept := fetch_entry hc pub macros s
      obtain rfl := hp.halt hf
      exact .inl .accept
    case reject =>
      have hf : fetch rows pub macros ⟨label start,s⟩ = .reject := fetch_entry hc pub macros s
      exact (hp.reject hf).elim
    case seq a b =>
      have hca : Contains rows label start (start+a.slots) a := by
        intro i hi hj
        rw [hc i hi (by simp only [Code.slots]; omega)]
        simp [Code.emit, hj]
      have hcb : Contains rows label (start+a.slots) finish b := by
        intro i hi hj
        rw [hc i (by omega) (by simp only [Code.slots]; omega)]
        simp [Code.emit, not_lt.mpr hi]
      simp only [Code.slots] at hk
      have hleft := ih _ (by have := b.slots_pos; omega) rfl hca hp
      rcases hleft with early | ⟨gs,t,mt,fs,rfl,hr,hp'⟩
      · exact .inl (.seqLeft early)
      · have hright := ih _ (by simp only [List.length_append] at hk; have := a.slots_pos; omega)
          rfl hcb hp'
        exact hright.wrap gs (.seqRight hr ·) (.seq hr ·)
    case ifEq x y a b =>
      have hf := (fetch_entry hc pub macros s).trans (by
        simp only [Code.emit, ite_true]
        exact fetch_jumpEq pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
      obtain ⟨fs,rfl,ht⟩ := hp.jump hf
      have hca := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi])
      have hcb := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [List.length_cons, Code.slots] at hk
      have hchild : Parsed pub macros (fetch rows pub macros) (label finish)
          (if s x = s y then a else b) s m fs := by
        split <;> rename_i hb
        · simp only [hb, ite_true] at ht
          exact ih _ (by omega) rfl hca ht
        · simp only [hb, ite_false] at ht
          exact ih _ (by omega) rfl hcb ht
      exact hchild.wrap [tick w] (.ifEq ·) (.ifEq ·)
    case ifLt x y a b =>
      have hf := (fetch_entry hc pub macros s).trans (by
        simp only [Code.emit, ite_true]
        exact fetch_jumpLt pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
      obtain ⟨fs,rfl,ht⟩ := hp.jump hf
      have hca := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi])
      have hcb := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [List.length_cons, Code.slots] at hk
      have hchild : Parsed pub macros (fetch rows pub macros) (label finish)
          (if s x < s y then a else b) s m fs := by
        split <;> rename_i hb
        · simp only [hb, ite_true] at ht
          exact ih _ (by omega) rfl hca ht
        · simp only [hb, ite_false] at ht
          exact ih _ (by omega) rfl hcb ht
      exact hchild.wrap [tick w] (.ifLt ·) (.ifLt ·)
    case choose a b =>
      have hf := (fetch_entry hc pub macros s).trans (by
        simp only [Code.emit, ite_true]
        exact fetch_choose pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s)
      obtain ⟨bit,fs,rfl,ht⟩ := hp.guess hf
      have hca := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi])
      have hcb := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [List.length_cons, Code.slots] at hk
      have hchild : Parsed pub macros (fetch rows pub macros) (label finish)
          (if bit then a else b) s m fs := by
        split <;> rename_i hb
        · simp only [hb, ite_true] at ht
          exact ih _ (by omega) rfl hca ht
        · simp only [hb] at ht
          exact ih _ (by omega) rfl hcb ht
      exact hchild.wrap [choiceTick w bit] (.choose bit ·) (.choose bit ·)
    case whileLt x y body =>
      have hf := (fetch_entry hc pub macros s).trans (by
        simp only [Code.emit, ite_true]
        exact fetch_jumpLt pub macros (label start) (label (start+1)) (label finish) s x y)
      obtain ⟨fs,rfl,ht⟩ := hp.jump hf
      by_cases guard : s x < s y
      · simp only [guard, ite_true] at ht
        have child : Contains rows label (start+1) start body := by
          intro i hlo hhi
          rw [hc i (by omega) (by simp only [Code.slots]; omega)]
          simp only [Code.emit, ite_eq_right (by omega : i ≠ start)]
        have bodyPath := ih _ (by simp only [List.length_cons, Code.slots] at hk; omega) rfl child ht
        rcases bodyPath with early | ⟨gs,t,mt,fs',rfl,hr,hp'⟩
        · exact .inl (.whileBody guard early)
        · have loopPath := ih _ (by simp only [List.length_cons, List.length_append] at hk; omega)
            rfl hc hp'
          exact loopPath.wrap (tick w :: gs) (.whileNext guard hr ·) (.whileStep guard hr ·)
      · simp only [guard, ite_false] at ht
        exact .inr ⟨[tick w],s,m,fs,rfl,.whileDone guard,ht⟩

/-- An accepting native execution is either an early structured accept or a full
structured run to the table's accepting continuation. The event choices are the
exact supplied choice tape. -/
theorem Code.of_execute {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m bits es}
    (he : TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es) :
    (EarlyAccept pub macros c s m es ∨ ∃ t mt, Runs pub macros c s m es t mt) ∧
      es.map TeamRAM.Event.choices = bits := by
  obtain ⟨hl,hm,hbits⟩ := TeamRAM.execute_spec he
  refine ⟨?_, hbits⟩
  let lab (i : ℕ) : Fin (c.slots+1) := ⟨min i c.slots, by omega⟩
  have hc : Contains c.row lab 0 c.slots c := by
    intro i _ hi
    have hlt : i < c.slots := by omega
    simp [lab, Code.row, min_eq_left hlt.le, hlt]
  have atZero : lab 0 = 0 := Fin.ext (by simp [lab])
  have atLast : lab c.slots = Fin.last c.slots := Fin.ext (by simp [lab])
  have fetchEq : fetch c.row pub macros = c.program.fetch pub macros := by
    funext q
    exact fetch_row c pub macros q
  have hp : Path (fetch c.row pub macros) ⟨lab 0,s⟩ m es := by
    rw [fetchEq, atZero]; exact ⟨hl,hm⟩
  rcases parse _ rfl hc hp with early | ⟨gs,t,mt,fs,rfl,hr,ht⟩
  · exact .inl early
  · obtain rfl := ht.halt (by rw [fetchEq,atLast]; exact c.fetch_finish pub macros t)
    exact .inr ⟨t,mt,by simpa using hr⟩

/-- For a table with only fall-through success, native acceptance coincides with
structured execution at exactly the given sequence of private choices. -/
theorem Code.execute_iff_runs {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} (hc : c.withoutAccept = true) {s : Bank w} {m bits es} :
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros c s m es t mt) ∧ es.map TeamRAM.Event.choices = bits := by
  constructor
  · intro he
    obtain ⟨early | h, hbits⟩ := of_execute he
    · simp [early.containsAccept] at hc
    · exact ⟨h,hbits⟩
  · rintro ⟨⟨t,mt,h⟩, rfl⟩
    exact h.execute


private theorem Path.prepend {S : Type*} {P : S → TeamRAM.Instr w S} {s m gs t mt fs}
    (head : NativePrefix P s m gs t mt) (tail : Path P t mt fs) : Path P s m (gs ++ fs) := by
  induction head with
  | nil => exact tail
  | cons ha hn _ ih => exact ⟨⟨ha,_,hn,(ih tail).1⟩,rfl,(ih tail).2⟩

private theorem Path.consJump {S : Type*} {P : S → TeamRAM.Instr w S} {s m q es}
    (hp : P s = .localStep q .plus) (tail : Path P q m es) : Path P s m (tick w :: es) :=
  ⟨⟨by rw [hp]; rfl, q, by rw [hp]; rfl, tail.1⟩,rfl,tail.2⟩

private theorem Path.consGuess {S : Type*} {P : S → TeamRAM.Instr w S} {s m f es} (b : Bool)
    (hp : P s = .choose f) (tail : Path P (f b) m es) : Path P s m (choiceTick w b :: es) :=
  ⟨⟨by rw [hp]; rfl, f b, by rw [hp]; rfl, tail.1⟩,rfl,tail.2⟩

theorem EarlyAccept.path {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c s m es} (h : EarlyAccept pub macros c s m es)
    (rows : Fin p → Line p) (label : ℕ → Fin p) {start finish : ℕ}
    (hc : Contains rows label start finish c) : Path (fetch rows pub macros) ⟨label start,s⟩ m es := by
  induction h generalizing start finish with
  | @accept s m => exact ⟨fetch_entry hc pub macros s,trivial⟩
  | @seqLeft a b s m es early ih =>
    apply ih (finish := start+a.slots)
    intro i hi hj
    rw [hc i hi (by simp only [Code.slots]; omega)]
    simp [Code.emit, hj]
  | @seqRight a b s m es t mt fs r early ih =>
    have hca : Contains rows label start (start+a.slots) a := by
      intro i hi hj
      rw [hc i hi (by simp only [Code.slots]; omega)]
      simp [Code.emit, hj]
    apply Path.prepend (r.nativePrefix rows label hca) (ih (finish := finish) _)
    intro i hi hj
    rw [hc i (by omega) (by simp only [Code.slots]; omega)]
    simp [Code.emit, not_lt.mpr hi]
  | @ifEq x y a b s m es early ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_jumpEq pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
    apply Path.consJump hf
    by_cases hbit : s x = s y
    · simp only [hbit, ite_true] at ih ⊢
      exact ih (hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi]))
    · simp only [hbit, ite_false] at ih ⊢
      exact ih (hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)]))
  | @ifLt x y a b s m es early ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_jumpLt pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
    apply Path.consJump hf
    by_cases hbit : s x < s y
    · simp only [hbit, ite_true] at ih ⊢
      exact ih (hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi]))
    · simp only [hbit, ite_false] at ih ⊢
      exact ih (hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)]))
  | @choose a b s m es bit early ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_choose pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s)
    apply Path.consGuess bit hf
    by_cases hbit : bit = true
    · simp only [hbit, ite_true] at ih ⊢
      exact ih (hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi]))
    · simp only [hbit] at ih ⊢
      exact ih (hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)]))
  | @whileBody x y a s m es guard early ih =>
    refine Path.consJump (q := ⟨label (start+1),s⟩) ?_ ?_
    · simpa only [Code.emit, ite_true, fetch_jumpLt, ite_eq_left guard] using fetch_entry hc pub macros s
    apply ih (finish := start)
    intro i hlo hhi
    rw [hc i (by omega) (by simp only [Code.slots]; omega)]
    simp only [Code.emit, ite_eq_right (by omega : i ≠ start)]
  | @whileNext x y a s m es t mt fs guard r early ih =>
    have child : Contains rows label (start+1) start a := by
      intro i hlo hhi
      rw [hc i (by omega) (by simp only [Code.slots]; omega)]
      simp only [Code.emit, ite_eq_right (by omega : i ≠ start)]
    apply Path.consJump _ ((ih hc).prepend (r.nativePrefix rows label child))
    simpa only [Code.emit, ite_true, fetch_jumpLt, ite_eq_left guard] using fetch_entry hc pub macros s

/-- An explicit structured accepting halt gives a successful native execution
on the entire tape of recorded ordinary and private choices. -/
theorem EarlyAccept.execute {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m es} (h : EarlyAccept pub macros c s m es) :
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es := by
  let lab (i : ℕ) : Fin (c.slots+1) := ⟨min i c.slots, by omega⟩
  have hc : Contains c.row lab 0 c.slots c := by
    intro i _ hi
    have hlt : i < c.slots := by omega
    simp [lab, Code.row, min_eq_left hlt.le, hlt]
  have hp := h.path c.row lab hc
  have fetchEq : fetch c.row pub macros = c.program.fetch pub macros := by
    funext q
    exact fetch_row c pub macros q
  have atZero : lab 0 = 0 := Fin.ext (by simp [lab])
  rw [fetchEq, atZero] at hp
  exact TeamRAM.execute_iff.mpr ⟨hp.1,hp.2,rfl⟩

/-- Complete native accepting trace correspondence, including early accepting
halts and implicit acceptance on returning to the top-level continuation. -/
theorem Code.execute_iff {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m bits es} :
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      (EarlyAccept pub macros c s m es ∨ ∃ t mt, Runs pub macros c s m es t mt) ∧
        es.map TeamRAM.Event.choices = bits := by
  refine ⟨of_execute, ?_⟩
  rintro ⟨early | ⟨t,mt,normal⟩,rfl⟩
  · exact early.execute
  · exact normal.execute

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAAddress
section
/-!
# Physical address fragments of the fixed team evaluator

The frame carries the local team number, processor count and field widths.
The first private word of each processor is its literal. Exterior fields are
listed by increasing partner, with the local team omitted. The extra pin field
follows them. A physical block concatenates the `ℓlink` bits of each processor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Address of flat block position in the actual initialization memory. -/
def physicalBitAddress (team teams literal link partner pos : ℕ) : ℕ :=
  let stride := 2*literal + (teams-1)*link
  let rank := if partner < team then partner else partner-1
  pos/link * stride + literal + rank*link + pos%link

/-- The processor and offset are the quotient and remainder in a nonempty block.
The address stays inside the exterior part of this processor's input. -/
theorem physicalBitAddress_bounds {team teams literal link partner pos processors : ℕ}
    (ht : team < teams) (hp : partner < teams) (hd : partner ≠ team) (hl : 0 < link)
    (hpos : pos < processors*link) :
    let stride := 2*literal + (teams-1)*link
    pos/link < processors ∧ pos/link*stride + literal ≤ physicalBitAddress team teams literal link partner pos ∧
    physicalBitAddress team teams literal link partner pos < pos/link*stride + literal + (teams-1)*link := by
  have hrank : (if partner < team then partner else partner-1) < teams-1 := by split <;> omega
  have hr := Nat.mod_lt pos hl
  have hh := Nat.mul_le_mul_right link (Nat.succ_le_of_lt hrank)
  rw [Nat.succ_mul] at hh
  dsimp only [physicalBitAddress]
  exact ⟨(Nat.div_lt_iff_lt_mul hl).mpr hpos, by omega, by omega⟩

/-- Input registers 30 and 31 name the physical partner and flat block position.
The emitted instructions return the true shared-memory bit address in register
48. Registers 0 through 29 are preserved. -/
def physicalAddress : Code := .block [
  readFrame 36 62 63 0, readFrame 37 62 63 1,
  readFrame 38 62 63 4, readFrame 39 62 63 3,
  .constant 51 1, .constant 52 2,
  .binary .sub 53 37 51, .binary .mul 53 53 38,
  .binary .mul 54 39 52, .binary .add 53 53 54,
  .binary .div 48 31 38, .binary .mul 48 48 53, .binary .add 48 48 39,
  .ifLt 30 36 (.copy 54 30) (.binary .sub 54 30 51),
  .binary .mul 54 54 38, .binary .add 48 48 54,
  .binary .mod 54 31 38, .binary .add 48 48 54]

/-- Address of an oriented pair entry in a row-major public table. -/
def pairAddress (out first second teams base : Reg) : Code := .block [
  .binary .mul out first teams, .binary .add out out second, .binary .add out out base]

/-- Address of a three-index entry in a row-major public table. -/
def tripleAddress (out first second third teams base : Reg) : Code := .block [
  .binary .mul out first teams, .binary .add out out second, .binary .mul out out teams,
  .binary .add out out third, .binary .add out out base]

/-- Address of one two-hop leg. Inputs are endpoint, relay, opposite endpoint
and local quotient in registers 32–35. The calling team may be either endpoint
of the physical block. Register 48 is the returned word address. -/
def legAddress : Code := .block [
  readFrame 36 62 63 0, readFrame 37 62 63 1, readFrame 40 62 63 5,
  readFrame 41 62 63 18, readFrame 42 62 63 17,
  tripleAddress 46 32 33 34 37 42, .load 31 46, .binary .add 31 31 35,
  .binary .add 31 31 40,
  .ifLt 33 32 (.block [pairAddress 46 33 32 37 41, .load 47 46, .binary .add 31 31 47]) .nop,
  .ifEq 36 32 (.copy 30 33) (.copy 30 32), physicalAddress]

/-- Fixed-word code for the ordinal skip at one endpoint. -/
def skipRegister (value missing one : Reg) : Code :=
  .ifLt value missing .nop (.binary .add value value one)

/-- Endpoint-side address of ordinal `j` in the unordered demand list to the
partner team. Input registers are 30 (other endpoint) and 31 (ordinal).
The result is in register 48. Registers 0–29 are preserved. -/
def endpointAddress : Code := .block [
  readFrame 32 62 63 0, readFrame 37 62 63 1, .copy 34 30,
  .constant 51 1, .constant 52 2, .binary .sub 53 37 52,
  .binary .div 35 31 53, .binary .mod 33 31 53,
  .ifLt 32 34 (.block [skipRegister 33 32 51, skipRegister 33 34 51])
    (.block [skipRegister 33 34 51, skipRegister 33 32 51]),
  legAddress]

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISANatural
section
/-! # Natural address arithmetic on read-only signed team instructions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Integer results of the five unsigned address arithmetic operations. -/
def addressOp : BinaryOp → ℕ → ℕ → ℕ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y
  | .mod, x, y => x % y
  | _, _, _ => 0

/-- Arithmetic bounds ensuring that the actual operation has its ordinary
natural value, including a nonzero divisor for division and remainder. -/
def addressOpFits (w : ℕ) : BinaryOp → ℕ → ℕ → Prop
  | .add, x, y => x + y < 2^w
  | .sub, x, y => y ≤ x
  | .mul, x, y => x * y < 2^w
  | .div, _, y | .mod, _, y => 0 < y
  | _, _, _ => False

/-- Natural interpretation of a loop-free read-only fragment. Its bounds
are checked separately by `Code.safeReadOnly`. -/
def Code.evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) : Code → (Reg → ℕ) → Reg → ℕ
  | .nop, s => s
  | .constant d v, s => Function.update s d v.val
  | .publicWord d i, s => Function.update s d (pub i)
  | .copy d i, s => Function.update s d (s i)
  | .binary op d x y, s => Function.update s d (addressOp op (s x) (s y))
  | .load d a, s => Function.update s d (mem (s a))
  | .seq a b, s => b.evalNat pub mem (a.evalNat pub mem s)
  | .ifLt x y a b, s => if s x < s y then a.evalNat pub mem s else b.evalNat pub mem s
  | .ifEq x y a b, s => if s x = s y then a.evalNat pub mem s else b.evalNat pub mem s
  | _, s => s

/-- Every arithmetic instruction reached by this fragment fits its word, every
divisor is positive, and the fragment uses only the address-calculation opcodes. -/
def Code.safeReadOnly (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Code → (Reg → ℕ) → Prop
  | .nop, _ | .publicWord .., _ | .load .., _ | .copy .., _ => True
  | .constant _ v, _ => v.val < 2^w
  | .binary op _ x y, s => addressOpFits w op (s x) (s y)
  | .seq a b, s => a.safeReadOnly w pub mem s ∧ b.safeReadOnly w pub mem (a.evalNat pub mem s)
  | .ifLt x y a b, s => if s x < s y then a.safeReadOnly w pub mem s else b.safeReadOnly w pub mem s
  | .ifEq x y a b, s => if s x = s y then a.safeReadOnly w pub mem s else b.safeReadOnly w pub mem s
  | _, _ => False

/-- Numeric readings of a finite word array. -/
def readings {ι : Type*} {w : ℕ} (s : ι → Word w) (i : ι) : ℕ := (s i).val

private theorem readings_update {ι : Type*} [DecidableEq ι] {w : ℕ}
    (s : ι → Word w) (i : ι) (v : Word w) :
    readings (Function.update s i v) = Function.update (readings s) i v.val := by
  funext j
  by_cases h : j = i <;> simp [readings, h]

private theorem eval_addressOp {w : ℕ} {op : BinaryOp} (x y : Word w)
    (h : addressOpFits w op x.val y.val) :
    (op.eval x y).val = addressOp op x.val y.val ∧ ¬ ((op = .div ∨ op = .mod) ∧ y = 0) := by
  cases op <;> simp_all [addressOpFits, addressOp, BinaryOp.eval]
  · exact Nat.mod_eq_of_lt h
  · exact Fin.sub_val_of_le h
  · exact Nat.mod_eq_of_lt h
  · exact ⟨Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt), fun he => by simp [he] at h⟩
  · exact ⟨Nat.mod_eq_of_lt ((Nat.mod_lt _ h).trans y.isLt), fun he => by simp [he] at h⟩

/-- Cost at the actual burst accounting rate of the paper. -/
abbrev traceCost {w : ℕ} (es : List (TeamRAM.Event w)) : ℕ :=
  VPVNP.RAMBuckets.cost (fun e : TeamRAM.Event w ↦ e.action.extra) es

/-- The unsigned, read-only straight-line evaluator executes on the physical bank
and true memory with at most one tick per code slot. Its returned word values
are exactly those of the unbounded interpretation. -/
theorem Code.runReadOnly {w : ℕ} (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (safe : c.safeReadOnly w (readings pub) (readings m) (readings s)) :
    ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ c.slots ∧
      readings t = c.evalNat (readings pub) (readings m) (readings s) := by
  induction c generalizing s with
  | nop =>
    exact ⟨_,_,Runs.localStep m rfl rfl,le_rfl,rfl⟩
  | constant d v =>
    refine ⟨_,_,Runs.localStep m rfl rfl,le_rfl,?_⟩
    rw [readings_update]
    simp only [evalNat, Fin.val_ofNat, Nat.mod_eq_of_lt safe]
  | publicWord d i | copy d i =>
    exact ⟨_,_,Runs.localStep m rfl rfl,le_rfl,readings_update ..⟩
  | load d a => exact ⟨_,_,Runs.load pub macros d a s m,le_rfl,readings_update ..⟩
  | binary op d x y =>
    obtain ⟨hv,hn⟩ := eval_addressOp (s x) (s y) safe
    refine ⟨_,Function.update s d (op.eval (s x) (s y)),Runs.localStep m (by rfl) (by simp [Code.atom, hn]),le_rfl,?_⟩
    rw [readings_update, hv]
    rfl
  | seq a b iha ihb =>
    obtain ⟨es,t,r,hc,hr⟩ := iha s safe.1
    obtain ⟨fs,u,r',hc',hu⟩ := ihb t (hr ▸ safe.2)
    refine ⟨_,u,r.seq r',?_,?_⟩
    · exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hc hc')
    · simpa only [Code.evalNat, ← hr] using hu
  | ifLt x y a b iha ihb =>
    by_cases guard : s x < s y
    · have hg : readings s x < readings s y := guard
      obtain ⟨es,t,r,hc,hr⟩ := iha s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifLt (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_true] using hr
    · have hg : ¬ readings s x < readings s y := guard
      obtain ⟨es,t,r,hc,hr⟩ := ihb s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifLt (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_false] using hr
  | ifEq x y a b iha ihb =>
    by_cases guard : s x = s y
    · have hg : readings s x = readings s y := congrArg Fin.val guard
      obtain ⟨es,t,r,hc,hr⟩ := iha s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifEq (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_true] using hr
    · have hg : readings s x ≠ readings s y := fun he => guard (Fin.ext he)
      obtain ⟨es,t,r,hc,hr⟩ := ihb s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifEq (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_false] using hr
  | _ => exact safe.elim

/-- A read-only calculation changes none of the registers below a given boundary. -/
def Code.protects (lo : ℕ) : Code → Bool
  | .constant d _ | .publicWord d _ | .copy d _ | .binary _ d _ _ | .load d _ => decide (lo ≤ d.val)
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b => a.protects lo && b.protects lo
  | _ => true

/-- Protected register values survive address evaluation, independently of all
the loaded words and the path of the conditionals. -/
theorem Code.evalNat_protected (c : Code) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    {lo : ℕ} (hc : c.protects lo = true) (i : Reg) (hi : i.val < lo) :
    c.evalNat pub mem s i = s i := by
  induction c generalizing s with
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    exact (ihb _ hb).trans (iha s ha)
  | ifEq x y a b iha ihb | ifLt x y a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    simp only [Code.evalNat]
    split
    · exact iha _ ha
    · exact ihb _ hb
  | constant d _ | publicWord d _ | copy d _ | binary _ d _ _ | load d _ =>
    have hd : lo ≤ d.val := of_decide_eq_true hc
    exact Function.update_of_ne (fun he => by subst i; omega) ..
  | _ => rfl

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISABoot
section
/-!
# Initializing the evaluator's shared-memory frame

Initially only the prescribed literal, exterior and pin words occupy RAM.
Public operand zero names the scratch frame. The remaining 31 public words
are read from the pinned processor parameters and stored by actual RAM
instructions. Fields counting dynamic records can initially be zero and are
written by the descriptor stages after reconstruction from the common header.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Install one public operand at the corresponding scratch-frame index. -/
def bootStep (i : Fin 31) : Code := .block [
  .publicWord 59 ⟨i.val + 1, by omega⟩, .constant 63 (Fin.ofNat _ i.val),
  .binary .add 62 60 63, .store 62 59]

/-- The initializer is a statically unrolled sequence of genuine stores. -/
def bootRows : (n : ℕ) → n ≤ 31 → Code
  | 0, _ => .nop
  | n+1, h => .seq (bootRows n (by omega)) (bootStep ⟨n, by omega⟩)

/-- Copy the finite parameter tuple into previously uninitialized shared RAM. -/
def bootFrame : Code := .seq (.publicWord 60 0) (bootRows 31 le_rfl)

/-- The initialization image at an intermediate program boundary. -/
def bootMemory {w : ℕ} (pub : Arg → Word w) (initial : Memory w) (count addr : ℕ) : Word w :=
  if h : (pub 0).val ≤ addr ∧ addr - (pub 0).val < count ∧ addr - (pub 0).val < 31 then
    pub ⟨addr - (pub 0).val + 1, by omega⟩
  else initial addr

private theorem bootMemory_zero {w : ℕ} (pub : Arg → Word w) (initial : Memory w) :
    bootMemory pub initial 0 = initial := by funext a; simp [bootMemory]

private theorem bootMemory_succ {w : ℕ} (pub : Arg → Word w) (initial : Memory w) (i : Fin 31) :
    Function.update (bootMemory pub initial i.val) ((pub 0).val + i.val)
      (pub ⟨i.val + 1, by omega⟩) = bootMemory pub initial (i.val+1) := by
  funext a
  by_cases ha : a = (pub 0).val+i.val
  · subst a
    simp [bootMemory, i.isLt]
  · rw [Function.update_of_ne ha]
    unfold bootMemory
    split_ifs with h₁ h₂ <;> first | rfl | omega

private theorem bootStep_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (i : Fin 31) (hs : s 60 = pub 0)
    (fits : (pub 0).val+31 ≤ 2^w) :
    ∃ es t, Runs pub macros (bootStep i) s m es t
      (Function.update m ((pub 0).val+i.val) (pub ⟨i.val+1, by omega⟩)) ∧
      t 60 = pub 0 ∧ traceCost es = 4 := by
  let r₁ : Bank w := Function.update s 59 (pub ⟨i.val+1, by omega⟩)
  let imm : Word 8 := Fin.ofNat _ i.val
  let v : Word w := Fin.ofNat _ imm.val
  let r₂ : Bank w := Function.update r₁ 63 v
  let r₃ : Bank w := Function.update r₂ 62 (BinaryOp.add.eval (r₂ 60) (r₂ 63))
  have a : Runs pub macros (.publicWord 59 ⟨i.val+1,by omega⟩) s m [tick w] r₁ m :=
    Runs.localStep m rfl rfl
  have b : Runs pub macros (.constant 63 imm) r₁ m [tick w] r₂ m := Runs.localStep m rfl rfl
  have c : Runs pub macros (.binary .add 62 60 63) r₂ m [tick w] r₃ m := Runs.localStep m rfl rfl
  have d := Runs.store pub macros 62 59 r₃ m
  have addr : (r₃ 62).val = (pub 0).val + i.val := by
    have hi := i.isLt
    simp only [r₃, Function.update_self, BinaryOp.eval, r₂, Function.update_of_ne (by decide : (60:Reg) ≠ 63),
      r₁, Function.update_of_ne (by decide : (60:Reg) ≠ 59), hs, Fin.val_add,
      v, imm, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2^8),
      Nat.mod_eq_of_lt (by omega : i.val < 2^w), Nat.mod_eq_of_lt (by omega : (pub 0).val+i.val < 2^w)]
  have val : r₃ 59 = pub ⟨i.val+1,by omega⟩ := by simp [r₃,r₂,r₁,Function.update]
  have final := a.seq (b.seq (c.seq d))
  rw [addr, val] at final
  refine ⟨_,r₃,final,?_,?_⟩
  · simp [r₃,r₂,r₁,Function.update,hs]
  · rfl

private theorem bootRows_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hs : s 60 = pub 0) (fits : (pub 0).val+31 ≤ 2^w)
    (n : ℕ) (hn : n ≤ 31) :
    ∃ es t, Runs pub macros (bootRows n hn) s m es t (bootMemory pub m n) ∧
      t 60 = pub 0 ∧ traceCost es = 1+4*n := by
  induction n with
  | zero =>
    rw [bootMemory_zero]
    exact ⟨_,s,Runs.localStep m rfl rfl,hs,rfl⟩
  | succ j ih =>
    obtain ⟨es,t,r,ht,he⟩ := ih (by omega)
    let i : Fin 31 := ⟨j,by omega⟩
    obtain ⟨fs,z,r',hz,hf⟩ := bootStep_run pub macros t (bootMemory pub m j) i ht fits
    rw [bootMemory_succ pub m i] at r'
    refine ⟨_,z,r.seq r',hz,?_⟩
    change VPVNP.RAMBuckets.cost _ (es++fs) = _
    rw [VPVNP.RAMBuckets.cost_append]
    change traceCost es + traceCost fs = _
    omega

/-- On true shared memory the fixed initializer writes exactly the declared
31 words, preserves every outside address, and uses 126 logical ticks. -/
theorem bootFrame_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (fits : (pub 0).val+31 ≤ 2^w) :
    ∃ es t, Runs pub macros bootFrame s m es t (bootMemory pub m 31) ∧ traceCost es = 126 := by
  let t := Function.update s 60 (pub 0)
  have first : Runs pub macros (.publicWord 60 0) s m [tick w] t m := Runs.localStep m rfl rfl
  obtain ⟨es,z,next,_,hcost⟩ := bootRows_run pub macros t m (Function.update_self ..) fits 31 le_rfl
  refine ⟨_,z,first.seq next,?_⟩
  change 1 + traceCost es = 126
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAAddressProof
section
/-! # The addressed word returned by each routing fragment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Natural value stored at a field of the physically addressed input frame. -/
def frameField (pub : Arg → ℕ) (mem : ℕ → ℕ) (i : ℕ) : ℕ := mem (pub 0 + i)

private theorem readFrameNat {d a b : Reg} (ha : a ≠ b) (f : Word 8) (pub : Arg → ℕ)
    (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (readFrame d a b f).evalNat pub mem s =
      Function.update (Function.update (Function.update s b f.val) a (pub 0 + f.val)) d
        (frameField pub mem f.val) := by
  simp [readFrame, Code.block, Code.evalNat, addressOp, frameField, Function.update_comm ha,
    ha]

/-- The evaluator scratch registers 62 and 63 hold the frame address and field offset. -/
theorem readFrameFixed (d : Reg) (f : Word 8) (pub : Arg → ℕ)
    (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (readFrame d 62 63 f).evalNat pub mem s =
      Function.update (Function.update (Function.update s 63 f.val) 62 (pub 0 + f.val)) d
        (frameField pub mem f.val) :=
  readFrameNat (by decide) f pub mem s

/-- Symbolic calculation at the output of the physical-address fragment. -/
theorem physicalAddress_evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    physicalAddress.evalNat pub mem s 48 =
      physicalBitAddress (frameField pub mem 0) (frameField pub mem 1)
        (frameField pub mem 3) (frameField pub mem 4) (s 30) (s 31) := by
  by_cases side : s 30 < frameField pub mem 0 <;>
    simp (config := { decide := true }) [physicalAddress, Code.block, readFrameFixed, Code.evalNat,
      addressOp, physicalBitAddress, side, Nat.mul_comm, Nat.add_comm]

/-- Address of the beginning of the interval in the row-major triple table. -/
def tripleIndex (base teams a b c : ℕ) : ℕ := ((a*teams+b)*teams+c)+base

/-- Address of an ordered block total in the row-major pair table. -/
def pairIndex (base teams a b : ℕ) : ℕ := (a*teams+b)+base

/-- Position within the concatenated partner block of a bit with local quotient
`q`. The first positions are the common broadcast. The reverse-oriented data
follow the whole forward-oriented leg. -/
def legPosition (pub : Arg → ℕ) (mem : ℕ → ℕ) (endpoint relay other q : ℕ) : ℕ :=
  let R := frameField pub mem 1
  let front := mem (tripleIndex (frameField pub mem 17) R endpoint relay other)
  let total := mem (pairIndex (frameField pub mem 18) R relay endpoint)
  (front + q + frameField pub mem 5) + (if relay < endpoint then total else 0)

/-- Address calculated at either end of an oriented physical leg. -/
def routedAddress (pub : Arg → ℕ) (mem : ℕ → ℕ) (endpoint relay other q : ℕ) : ℕ :=
  let team := frameField pub mem 0
  physicalBitAddress team (frameField pub mem 1) (frameField pub mem 3) (frameField pub mem 4)
    (if team = endpoint then relay else endpoint) (legPosition pub mem endpoint relay other q)

/-- The table address uses the true triple-prefix and oriented total read from
memory and then the physical layout at the calling end of the link. -/
theorem legAddress_evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    legAddress.evalNat pub mem s 48 = routedAddress pub mem (s 32) (s 33) (s 34) (s 35) := by
  by_cases reverse : s 33 < s 32 <;> by_cases localEnd : frameField pub mem 0 = s 32 <;>
    simp (config := { decide := true }) [legAddress, Code.block, readFrameFixed, Code.evalNat,
      physicalAddress_evalNat, pairAddress, tripleAddress, addressOp, routedAddress, legPosition,
      pairIndex, tripleIndex, reverse, localEnd]

/-- The ordinal is assigned cyclically among the `R-2` relays after skipping the
two ends, in increasing order. -/
def endpointRelay (R first other j : ℕ) : ℕ :=
  Routing.skip (max first other) (Routing.skip (min first other) (j % (R-2)))

/-- The endpoint code chooses the scheduled relay and passes the quotient, with
both skipped endpoint numbers interpreted in increasing order. -/
theorem endpointAddress_evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    endpointAddress.evalNat pub mem s 48 =
      routedAddress pub mem (frameField pub mem 0)
        (endpointRelay (frameField pub mem 1) (frameField pub mem 0) (s 30) (s 31))
        (s 30) (s 31 / (frameField pub mem 1 - 2)) := by
  by_cases side : frameField pub mem 0 < s 30
  · by_cases first : s 31 % (frameField pub mem 1 - 2) < frameField pub mem 0 <;>
      by_cases second : Routing.skip (frameField pub mem 0) (s 31 % (frameField pub mem 1 - 2)) < s 30 <;>
      simp only [Routing.skip, first, ite_true, ite_false] at second <;>
      simp (config := { decide := true }) [endpointAddress, Code.block, readFrameFixed, Code.evalNat,
        legAddress_evalNat, skipRegister, addressOp, endpointRelay, min_eq_left side.le, max_eq_right side.le,
        Routing.skip, side, first, second]
  · by_cases first : s 31 % (frameField pub mem 1 - 2) < s 30 <;>
      by_cases second : Routing.skip (s 30) (s 31 % (frameField pub mem 1 - 2)) < frameField pub mem 0 <;>
      simp only [Routing.skip, first, ite_true, ite_false] at second <;>
      simp (config := { decide := true }) [endpointAddress, Code.block, readFrameFixed, Code.evalNat,
        legAddress_evalNat, skipRegister, addressOp, endpointRelay, min_eq_right (le_of_not_gt side),
        max_eq_left (le_of_not_gt side), Routing.skip, side, first, second]

/-- The numeric endpoint calculation agrees with the order embedding of the
entire allowed relay pool. -/
theorem endpointRelay_eq {R : ℕ} (hR : 2 < R) {u other : Fin R} (h : u ≠ other) (j : ℕ) :
    endpointRelay R u other j = (Routing.relay hR h j).val := (Routing.relay_formula hR h j).symm

/-- The shared offset tables occupy the frame-designated regions and contain the
natural prefix and total of every list. -/
structure AddressTables {R : ℕ} (hR : 2 < R) (width : Fin R → Fin R → ℕ)
    (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Team count as read from frame field one. -/
  teams : frameField pub mem 1 = R
  /-- Row-major triple entries contain the prefix of the opposite endpoint. -/
  front (u v y : Fin R) :
    mem (tripleIndex (frameField pub mem 17) R u v y) = Routing.baseOffset width u v y
  /-- Row-major ordered-pair entries contain the complete oriented leg length. -/
  total (u v : Fin R) : mem (pairIndex (frameField pub mem 18) R u v) = Routing.legLoad hR width u v

/-- The physical position of a scheduled bit is its ordinal in the leg bijection,
following the header and the earlier orientation of the same block. -/
theorem AddressTables.legPosition_eq {R : ℕ} {hR : 2 < R} {width : Fin R → Fin R → ℕ}
    {pub : Arg → ℕ} {mem : ℕ → ℕ} (h : AddressTables hR width pub mem) {u v : Fin R}
    (bit : Routing.Hop hR width u v) :
    legPosition pub mem u v bit.1 (bit.2.val / (R-2)) =
      (Routing.legEquiv hR width u v bit).val + frameField pub mem 5 +
      (if v < u then Routing.legLoad hR width v u else 0) := by
  simp only [legPosition, h.teams, h.front, h.total, Routing.lookup_address]
  rfl

variable {w : ℕ}

/-- A genuine read-only returned path, including the charged ticks, protected
registers and the native accepting execution of the assembled word table. -/
def AddressRun (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (c : Code) (result : ℕ) : Prop :=
  ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ c.slots ∧ (t 48).val = result ∧
    (∀ i : Reg, i.val < 30 → t i = s i) ∧
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es

private theorem addressRun_of_eval {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {c : Code} {result : ℕ}
    (safe : c.safeReadOnly w (readings pub) (readings m) (readings s)) (hc : c.protects 30 = true)
    (value : c.evalNat (readings pub) (readings m) (readings s) 48 = result) :
    AddressRun pub macros m s c result := by
  obtain ⟨es,t,run,cost,agree⟩ := c.runReadOnly pub macros m s safe
  exact ⟨es,t,run,cost,(congrFun agree 48).trans value,
    fun i hi => Fin.ext ((congrFun agree i).trans (c.evalNat_protected _ _ _ hc i hi)),run.execute⟩

/-- Native physical address computation returns the literal–exterior–pin layout address. -/
theorem physicalAddress_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (safe : physicalAddress.safeReadOnly w (readings pub) (readings m) (readings s)) :
    let field := frameField (readings pub) (readings m)
    AddressRun pub macros m s physicalAddress
      (physicalBitAddress (field 0) (field 1) (field 3) (field 4) (s 30).val (s 31).val) :=
  addressRun_of_eval safe (by decide) (physicalAddress_evalNat ..)

/-- Native leg address computation uses the two physical schedule tables. -/
theorem legAddress_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (safe : legAddress.safeReadOnly w (readings pub) (readings m) (readings s)) :
    AddressRun pub macros m s legAddress
      (routedAddress (readings pub) (readings m) (s 32).val (s 33).val (s 34).val (s 35).val) :=
  addressRun_of_eval safe (by decide) (legAddress_evalNat ..)

/-- Native endpoint address computation places the demand bit on its round-robin leg. -/
theorem endpointAddress_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (safe : endpointAddress.safeReadOnly w (readings pub) (readings m) (readings s)) :
    let field := frameField (readings pub) (readings m)
    AddressRun pub macros m s endpointAddress
      (routedAddress (readings pub) (readings m) (field 0)
        (endpointRelay (field 1) (field 0) (s 30).val (s 31).val) (s 30).val ((s 31).val / (field 1 - 2))) :=
  addressRun_of_eval safe (by decide) (endpointAddress_evalNat ..)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATable
section
/-!
# The sparse physical scheduling program

Each transmission record is a seven-word interval. A first pass stores its
starting ordinal and accumulates a width for its unordered endpoint pair.
Three nested team loops tabulate all prefix offsets from lengths alone. The
code never visits individual wire bits while constructing the schedule.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Reject when an unsigned loop counter is outside its declared interval. -/
def requireLt (x bound : Reg) : Code := .ifLt x bound .nop .reject

/-- Reject when the two unsigned operands differ. -/
def requireEq (x y : Reg) : Code := .ifEq x y .nop .reject

/-- Set register `out` to the lower of two team numbers, and `high` to the higher. -/
def orderPair (x y out high : Reg) : Code :=
  .ifLt x y (.block [.copy out x, .copy high y]) (.block [.copy out y, .copy high x])

/-- Common constants, sizes and the four writable tables for public scheduling. -/
def tableSetup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 2, .constant 12 7,
  readFrame 3 62 63 1, requireLt 2 3, .binary .mul 4 3 3, .binary .sub 5 3 2,
  readFrame 6 62 63 12, readFrame 7 62 63 13, readFrame 8 62 63 16,
  readFrame 9 62 63 17, readFrame 10 62 63 18, readFrame 11 62 63 20]

/-- Clear one word per unordered-pair table address, including the unused
lower triangle. -/
def clearPairWidths : Code := .block [
  .copy 13 0, .whileLt 13 4 (.block [.binary .add 14 8 13, .store 14 0, .binary .add 13 13 1])]

/-- Process one public interval, saving the prior pair width as its first
ordinal. A co-located interval needs no paired transmission positions. -/
def tabulateInterval : Code := .block [
  .binary .mul 14 13 12, .binary .add 14 14 6, .load 15 14, requireLt 15 2,
  .binary .add 14 14 1, .load 16 14, requireLt 16 3,
  .binary .add 14 14 1, .load 17 14, requireLt 17 3,
  .binary .add 14 14 1, .load 18 14, .binary .add 29 11 13,
  .ifEq 16 17 (.store 29 0) (.block [
    orderPair 16 17 26 27, pairAddress 19 26 27 3 8, .load 20 19, .store 29 20,
    .binary .add 28 20 18, .ifLt 28 20 .reject .nop, .store 19 28]),
  .binary .add 13 13 1]

/-- Prefix the lists in record order, retaining their whole widths as word
descriptors instead of expanding their contents. -/
def intervalPass : Code := .block [.copy 13 0, .whileLt 13 7 tabulateInterval]

/-- Evaluate the arithmetic length formula for one partner. Registers 21,
22, 23 name the endpoint, relay and partner; register 28 receives the length.
Register 5 stores the strictly positive period `R−2`. -/
def scheduledLengthWord : Code := .block [
  .copy 28 0, .ifEq 21 22 .nop (.ifEq 21 23 .nop (.ifEq 22 23 .nop (.block [
    orderPair 21 23 26 27, pairAddress 19 26 27 3 8, .load 18 19,
    .copy 29 22, .ifLt 26 22 (.binary .sub 29 29 1) .nop,
    .ifLt 27 22 (.binary .sub 29 29 1) .nop,
    .ifLt 29 18 (.block [.binary .sub 28 18 1, .binary .sub 28 28 29,
      .binary .div 28 28 5, .binary .add 28 28 1]) .nop])))]

/-- Store one prefix and update the running count by quotient arithmetic. -/
def tabulatePartner : Code := .block [
  tripleAddress 24 21 22 23 3 9, .store 24 20, scheduledLengthWord,
  .binary .add 29 20 28, .ifLt 29 20 .reject .nop, .copy 20 29, .binary .add 23 23 1]

/-- Tabulate all prefix offsets for one oriented physical block, then store
its total width so that the reverse use can be placed after it. -/
def tabulateLeg : Code := .block [
  .copy 20 0, .copy 23 0, .whileLt 23 3 tabulatePartner,
  pairAddress 25 21 22 3 10, .store 25 20, .binary .add 22 22 1]

/-- The whole public cubic table; all traversal counters are held in the
fixed register bank and the only large objects are addressable arrays. -/
def offsetPass : Code := .block [
  .copy 21 0, .whileLt 21 3 (.block [
    .copy 22 0, .whileLt 22 3 tabulateLeg, .binary .add 21 21 1])]

/-- Compute the actual public schedule from interval descriptors, using the
two possible orientations of each physical block. -/
def scheduleTable : Code := .block [tableSetup, clearPairWidths, intervalPass, offsetPass]

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISALoops
section
/-!
# Counted loops in the finite word evaluator

The converse invariant applies even when the loop body has rejecting branches.
Every successful loop history satisfies the checked exit condition.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Any returned history of a loop preserves every invariant preserved by
successful body executions and leaves its actual guard false. -/
theorem Runs.while_invariant {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt)
    (cursor bound : Reg) (body : Code) (Inv : Bank w → Memory w → Prop)
    (step : ∀ {s m es t mt}, Inv s m → s cursor < s bound →
      Runs pub macros body s m es t mt → Inv t mt)
    (same : c = .whileLt cursor bound body) (init : Inv s m) :
    Inv t mt ∧ ¬ t cursor < t bound := by
  induction run with
  | atom ha _ _ => subst same; cases ha
  | seq | ifEq | ifLt | choose => contradiction
  | whileDone guard => cases same; exact ⟨init,guard⟩
  | whileStep guard first loop ih₁ ih₂ =>
    cases same
    exact ih₂ rfl (step init guard first)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAChecked
section
/-! # Reflection of read-only arithmetic and rejecting guards -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Erase only rejecting checks in the arithmetic-fit test. The original
fragment still executes its rejection instructions. -/
def Code.relaxReject : Code → Code
  | .reject => .nop
  | .seq a b => .seq a.relaxReject b.relaxReject
  | .ifEq x y a b => .ifEq x y a.relaxReject b.relaxReject
  | .ifLt x y a b => .ifLt x y a.relaxReject b.relaxReject
  | c => c

/-- Erasing a guard leaves the register updates of the natural evaluator unchanged. -/
theorem Code.evalNat_relaxReject (c : Code) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    c.relaxReject.evalNat pub mem s = c.evalNat pub mem s := by
  induction c generalizing s <;> simp_all [Code.relaxReject, Code.evalNat]

/-- Successful executions of a fitted read-only fragment pass its actual
rejecting guards. The registers at every later guard are the registers reached
by the earlier physical instructions. -/
theorem Runs.checked {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt) (det : c.deterministic = true)
    (fit : c.relaxReject.safeReadOnly w (readings pub) (readings m) (readings s)) :
    c.safeReadOnly w (readings pub) (readings m) (readings s) := by
  induction run with
  | @atom c s m a t sg bs atomic _ _ =>
    cases c <;> try contradiction
    all_goals exact fit
  | @seq a b s m es u mu fs t mt first second ih₁ ih₂ =>
    obtain ⟨da,db⟩ := Bool.and_eq_true_iff.mp det
    have h₁ := ih₁ da fit.1
    obtain ⟨gs,z,rz,_,hz⟩ := a.runReadOnly pub macros m s h₁
    obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic da rz
    have h₂ := fit.2
    rw [Code.evalNat_relaxReject, ← hz] at h₂
    exact ⟨h₁,hz ▸ ih₂ db h₂⟩
  | @ifEq x y a b s m es t mt branch ih =>
    obtain ⟨da,db⟩ := Bool.and_eq_true_iff.mp det
    by_cases h : s x = s y
    · have hn : readings s x = readings s y := congrArg Fin.val h
      simp only [h, ite_true] at ih
      simp only [Code.safeReadOnly, hn, ite_true]
      apply ih da
      simpa only [Code.relaxReject, Code.safeReadOnly, hn, ite_true] using fit
    · have hn : readings s x ≠ readings s y := fun e => h (Fin.ext e)
      simp only [h, ite_false] at ih
      simp only [Code.safeReadOnly, hn, ite_false]
      apply ih db
      simpa only [Code.relaxReject, Code.safeReadOnly, hn, ite_false] using fit
  | @ifLt x y a b s m es t mt branch ih =>
    obtain ⟨da,db⟩ := Bool.and_eq_true_iff.mp det
    by_cases h : s x < s y
    · have hn : readings s x < readings s y := h
      simp only [h, ite_true] at ih
      simp only [Code.safeReadOnly, hn, ite_true]
      apply ih da
      simpa only [Code.relaxReject, Code.safeReadOnly, hn, ite_true] using fit
    · have hn : ¬ readings s x < readings s y := h
      simp only [h, ite_false] at ih
      simp only [Code.safeReadOnly, hn, ite_false]
      apply ih db
      simpa only [Code.relaxReject, Code.safeReadOnly, hn, ite_false] using fit
  | choose | whileDone | whileStep => exact fit.elim

end RoutingISA

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
section


/-! # Tick counts of deterministic ordinary assembly -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- A deterministic fragment has no private burst charge, so its logical
tick cost is exactly its event count. -/
theorem Runs.deterministic_cost {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) (hc : c.deterministic = true) :
    traceCost es = es.length := by
  induction r with
  | @atom c s m a t z bits atomic action _ =>
    suffices h : a.extra = 0 by simp [traceCost,VPVNP.RAMBuckets.cost,h]
    cases c <;> try {simp [Code.isAtom,Code.deterministic] at atomic hc}
    all_goals try {simp [Code.atom,TeamRAM.Instr.action] at action; subst a; rfl}
    case binary op d x y =>
      simp only [Code.atom] at action
      split at action
      · contradiction
      · cases action; rfl
  | seq _ _ ih ih' =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    simp only [traceCost,VPVNP.RAMBuckets.cost_append,List.length_append]
    exact congrArg₂ (·+·) (ih hl) (ih' hr)
  | ifEq _ ih | ifLt _ ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    have h := ih (by split <;> assumption)
    change 1+traceCost _ = _+1
    omega
  | choose => contradiction
  | whileDone => rfl
  | whileStep _ _ _ ih ih' =>
    have a := ih hc
    have b := ih' hc
    simp only [traceCost,VPVNP.RAMBuckets.cost,VPVNP.RAMBuckets.cost_append,tick,
      TeamTranscript.Action.extra,List.length_cons,List.length_append] at a b ⊢
    omega

/-- An ordinary deterministic native fragment incurs no burst charge at any event. -/
theorem Runs.deterministic_extra {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) (hc : c.deterministic = true)
    (e : TeamRAM.Event w) (he : e ∈ es) : e.action.extra = 0 := by
  have eq := r.deterministic_cost hc
  rw [traceCost,VPVNP.RAMBuckets.cost_eq_length_add_probes] at eq
  suffices bound : e.action.extra ≤ VPVNP.RAMBuckets.probeCount (fun z => z.action.extra) es by omega
  clear r eq
  induction es with
  | nil => simp at he
  | cons a es ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact Nat.le_add_right ..
    · exact (ih he).trans (Nat.le_add_left ..)

end RoutingISA

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P018
section


-- ORIGINAL MODULE OAI.Computability.VPVNP.VerifierMachineDecodeCanonical
section


/-!
# Recognizing the program prefix

A successful decode consumes exactly the canonical prefix of the returned machine. The length of
that prefix bounds the state space to be represented by a verifier on a fixed input length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine



private theorem readUnary_canonical {input rest : Word} {k : ℕ}
    (h : readUnary input = some (k, rest)) : input = unary k ++ rest := by
  induction input generalizing k rest with
  | nil => simp [readUnary] at h
  | cons b xs ih =>
    cases b with
    | false =>
      simp [readUnary] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | true =>
      obtain ⟨⟨j, ys⟩, hj, heq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [ih hj]
      rfl

private theorem readFields_canonical {input : Word} {fields : List ℕ}
    (h : readFields input = some fields) : input = fields.flatMap unary := by
  induction input generalizing fields with
  | nil =>
    simp [readFields] at h
    subst fields
    rfl
  | cons b xs ih =>
    cases b with
    | false =>
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ih hy]
      rfl
    | true =>
      simp only [readFields] at h
      obtain ⟨ks, hk, heq⟩ := Option.bind_eq_some_iff.mp h
      cases ks with
      | nil => contradiction
      | cons j ys =>
        change some ((j + 1) :: ys) = some fields at heq
        obtain rfl := Option.some.inj heq
        rw [ih hk]
        rfl

private theorem checkFin_canonical {m k : ℕ} {a : Fin m} (h : checkFin m k = some a) :
    k = a.val := by
  unfold checkFin at h
  split at h
  · obtain rfl := Option.some.inj h
    rfl
  · contradiction

private theorem readInstruction_canonical {extra : ℕ} {xs tail : List ℕ} {a : Instruction extra}
    (h : readInstruction extra xs = some (a, tail)) : xs = instructionFields a ++ tail := by
  unfold readInstruction at h
  split at h
  · obtain ⟨target, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨first, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨move₁, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨second, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨move₂, hv, eq⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    simp [instructionFields, checkFin_canonical hq, checkFin_canonical hx,
      checkFin_canonical hu, checkFin_canonical hy, checkFin_canonical hv]
  · contradiction

private theorem readBranch_canonical {extra : ℕ} {xs tail : List ℕ} {b : Branches extra}
    (h : readBranch extra xs = some (b, tail)) : xs = branchFields b ++ tail := by
  unfold readBranch at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  · obtain ⟨⟨a, rest⟩, ha, heq⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    rw [readInstruction_canonical ha]
    rfl
  · obtain ⟨⟨a, rest⟩, ha, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c, last⟩, hc, heq⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    rw [readInstruction_canonical ha, readInstruction_canonical hc]
    simp [branchFields, List.append_assoc]
  · contradiction

private theorem readRows_canonical {extra count : ℕ} {xs tail : List ℕ} {bs : List (Branches extra)}
    (h : readRows extra count xs = some (bs, tail)) : xs = bs.flatMap branchFields ++ tail := by
  induction count generalizing xs bs with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  | succ count ih =>
    obtain ⟨⟨b, rest⟩, hb, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rows, last⟩, hr, heq⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    rw [readBranch_canonical hb, ih hr]
    simp [List.flatMap_cons, List.append_assoc]


private theorem decodeTable_canonical {bits : Word} {p : Program}
    (h : decodeTable bits = some p) : bits = tableBits p := by
  obtain ⟨fields, hfields, heq⟩ := Option.bind_eq_some_iff.mp h
  rw [readFields_canonical hfields]
  cases fields with
  | nil =>
    change some emptyProgram = some p at heq
    obtain rfl := Option.some.inj heq
    rfl
  | cons k xs =>
    obtain ⟨⟨rows, tail⟩, hrows, hp⟩ := Option.bind_eq_some_iff.mp heq
    cases tail with
    | cons _ _ => contradiction
    | nil =>
      change (if h : rows.length = (k + 1) * 9 then some ⟨k + 1, rows, h⟩ else none) =
        some p at hp
      split at hp
      · obtain rfl := Option.some.inj hp
        simpa [tableBits] using congrArg (fun ns => (k :: ns).flatMap unary)
          (readRows_canonical hrows)
      · contradiction

/-- An input successfully decodes to a given program exactly when it begins with that program's
self-delimiting code. -/
theorem decode_eq_some_iff {input : Word} {p : Program} :
    decode input = some p ↔ ∃ payload, input = programPrefix p ++ payload := by
  constructor
  · intro h
    obtain ⟨⟨len, rest⟩, hlen, hp⟩ := Option.bind_eq_some_iff.mp h
    change (if len ≤ rest.length then decodeTable (rest.take len) else none) = some p at hp
    split at hp
    next hle =>
      have ht := decodeTable_canonical hp
      have hl : (tableBits p).length = len := by simp [← ht, hle]
      refine ⟨rest.drop len, ?_⟩
      rw [readUnary_canonical hlen, programPrefix, hl, List.append_assoc, ← ht,
        List.take_append_drop]
    next => contradiction
  · rintro ⟨payload, rfl⟩
    exact decode_programPrefix p payload

private theorem row_fields_length {extra : ℕ} (rows : List (Branches extra)) :
    rows.length ≤ (rows.flatMap branchFields).length := by
  induction rows with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hb : 1 ≤ (branchFields b).length := by cases b <;> simp [branchFields]
    omega

private theorem unary_fields_length (fields : List ℕ) :
    fields.length ≤ (fields.flatMap unary).length := by
  induction fields with
  | nil => rfl
  | cons k fields ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append, unary,
      List.length_replicate]
    change _ ≤ k + 1 + _
    omega

/-- A nonempty table spends one unary bit per running state in its header and at least nine bits
per running state on its rows. The empty table satisfies the same bound. -/
theorem tableBits_length_ge (p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program) : 10 * p.extra ≤ (tableBits p).length := by
  by_cases h : p.extra = 0
  · simp [h]
  · have h₁ := row_fields_length p.rows
    have h₂ := unary_fields_length (p.rows.flatMap branchFields)
    rw [p.rows_length] at h₁
    simp only [tableBits, ite_eq_right h, List.flatMap_cons, List.length_append, unary,
      List.length_replicate]
    change _ ≤ p.extra - 1 + 1 + _
    omega

/-- A decoded program occupies a unary-framed prefix of length at least twenty bits per running
state, plus the terminator. -/
theorem decoded_state_bound {p : Program} {input : Word} (h : decode input = some p) :
    20 * p.extra + 1 ≤ input.length := by
  obtain ⟨payload, rfl⟩ := decode_eq_some_iff.mp h
  have htable := tableBits_length_ge p
  simp only [List.length_append, programPrefix, unary, List.length_replicate]
  change _ ≤ (tableBits p).length + 1 + (tableBits p).length + payload.length
  omega

theorem decoded_extra_le_length {p : Program} {input : Word} (h : decode input = some p) :
    p.extra ≤ input.length := by
  have := decoded_state_bound h
  omega

end UniversalMachine

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0175x0a
section


-- SOURCE OAI.Computability.VPVNP.VerifierMachineDecodeMatch
section
/-!
# Literal substring tests for the universal machine

The table interpreter tests an encoded field or row at a specified position
in its input. Every bit is checked by an input literal. An empty word can match
at the end of the input, and any test that extends past the input fails.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

def literal {n : ℕ} (i : Fin n) (b : Bool) : Expr (Fin n) :=
  if b then .input i else .not (.input i)

private theorem eval_literal {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    (literal i b).eval x = true ↔ x i = b := by
  cases b <;> simp [literal, Expr.eval]

/-- Conjunction of the literals of `word`, starting at zero-based position `j`. -/
def matchAt (n j : ℕ) : Word → Expr (Fin n)
  | [] => .const (decide (j ≤ n))
  | b :: word =>
    if hj : j < n then .and (literal ⟨j, hj⟩ b) (matchAt n (j + 1) word)
    else .const false

theorem eval_matchAt_drop {n : ℕ} (x : Fin n → Bool) (j : ℕ) (word : Word) :
    (matchAt n j word).eval x = true ↔ j ≤ n ∧ ∃ t, (List.ofFn x).drop j = word ++ t := by
  induction word generalizing j with
  | nil => simp [matchAt, Expr.eval]
  | cons b word ih =>
    by_cases hj : j < n
    · have hj' : j < (List.ofFn x).length := by simpa using hj
      rw [List.drop_eq_getElem_cons hj']
      simp [matchAt, Expr.eval, hj, eval_literal, ih, hj.le, Nat.succ_le_of_lt hj]
    · have hd : (List.ofFn x).drop j = [] :=
        List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hj)
      simp [matchAt, hj, Expr.eval, hd]

/-- The input contains `word` after a prefix of length `j`. -/
def MatchAt (input : Word) (j : ℕ) (word : Word) : Prop :=
  ∃ s t, input = s ++ word ++ t ∧ s.length = j

theorem matchAt_iff_drop (input : Word) (j : ℕ) (word : Word) :
    MatchAt input j word ↔ j ≤ input.length ∧ ∃ t, input.drop j = word ++ t := by
  constructor
  · rintro ⟨s, t, rfl, rfl⟩
    exact ⟨by simp, t, by simp [List.append_assoc]⟩
  · rintro ⟨hj, t, ht⟩
    exact ⟨input.take j, t, by rw [List.append_assoc, ← ht, List.take_append_drop],
      by simp [hj]⟩

theorem MatchAt.end_le {input word : Word} {j : ℕ} (h : MatchAt input j word) :
    j + word.length ≤ input.length := by
  obtain ⟨s, t, rfl, rfl⟩ := h
  simp

/-- Matching two adjacent words is equivalent to matching their concatenation. -/
theorem matchAt_append_iff (input : Word) (j : ℕ) (a b : Word) :
    MatchAt input j (a ++ b) ↔ MatchAt input j a ∧ MatchAt input (j + a.length) b := by
  constructor
  · rintro ⟨s, t, rfl, rfl⟩
    exact ⟨⟨s, b ++ t, by simp [List.append_assoc], rfl⟩,
      ⟨s ++ a, t, by simp [List.append_assoc], by simp⟩⟩
  · rintro ⟨⟨s, rest, rfl, rfl⟩, hb⟩
    obtain ⟨_, t, ht⟩ := (matchAt_iff_drop _ _ _).mp hb
    have hrest : rest = b ++ t := by
      rw [← List.length_append, List.drop_left] at ht
      exact ht
    exact ⟨s, t, by simp [hrest, List.append_assoc], rfl⟩

/-- Acceptance is exactly occurrence of the specified word after a prefix of length `j`. -/
theorem eval_matchAt {n : ℕ} (x : Fin n → Bool) (j : ℕ) (word : Word) :
    (matchAt n j word).eval x = true ↔ MatchAt (List.ofFn x) j word := by
  rw [eval_matchAt_drop, matchAt_iff_drop, List.length_ofFn]

/-- Each bit contributes at most an input node, a negation, and a conjunction. -/
theorem size_matchAt (n j : ℕ) (word : Word) :
    (matchAt n j word).size ≤ 3 * word.length + 1 := by
  induction word generalizing j with
  | nil => simp [matchAt, Expr.size]
  | cons b word ih =>
    specialize ih (j + 1)
    by_cases hj : j < n
    · cases b <;> simp [matchAt, hj, literal, Expr.size] <;> omega
    · simp [matchAt, hj, Expr.size]

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineDecodeRows
section
/-!
# One row of the table interpreter

For each possible row ending at a specified input position, the expression
tests its literal encoding and the preceding position's reachability wire.
The row predicate can restrict the transition record for a particular lookup.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

/-- Concatenated unary fields of one machine row, including the branch count. -/
def rowBits {extra : ℕ} (b : Branches extra) : Word := (branchFields b).flatMap unary

theorem tableBits_rows (p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program) (h : p.extra ≠ 0) :
    tableBits p = unary (p.extra - 1) ++ p.rows.flatMap rowBits := by
  simp only [tableBits, ite_eq_right h, List.flatMap_cons, List.flatMap_assoc]
  rfl

def rowStart {n : ℕ} (j : Fin (n + 1)) (len : ℕ) : Fin (n + 1) :=
  ⟨j.val - len, lt_of_le_of_lt (Nat.sub_le ..) j.isLt⟩

def rowOption {n extra : ℕ} (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (b : Branches extra) : Expr (Fin n ⊕ Fin (n + 1)) :=
  if keep b = true ∧ (rowBits b).length ≤ j.val then
    let i := rowStart j (rowBits b).length
    .and (.input (.inr i)) ((matchAt n i.val (rowBits b)).rename Sum.inl)
  else .const false

private theorem rowOption_eval {n extra : ℕ} (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (b : Branches extra) (x : Fin n → Bool) (prev : Fin (n + 1) → Bool) :
    (rowOption j keep b).eval (Sum.elim x prev) = true ↔
      ∃ i : Fin (n + 1), keep b = true ∧ prev i = true ∧
        i.val + (rowBits b).length = j.val ∧ MatchAt (List.ofFn x) i.val (rowBits b) := by
  by_cases h : keep b = true ∧ (rowBits b).length ≤ j.val
  · simp only [rowOption, ite_eq_left h, Expr.eval, Sum.elim_inr, Expr.eval_rename, Sum.elim_inl,
      Bool.and_eq_true, eval_matchAt]
    constructor
    · rintro ⟨hp, hm⟩
      exact ⟨rowStart j _, h.1, hp, Nat.sub_add_cancel h.2, hm⟩
    · rintro ⟨i, _, hp, hi, hm⟩
      have e : i = rowStart j (rowBits b).length := Fin.ext (by change i.val = j.val - _; omega)
      subst i
      exact ⟨hp, hm⟩
  · simp only [rowOption, ite_eq_right h, Expr.eval, Bool.false_eq_true, false_iff]
    rintro ⟨i, hk, _, hi, _⟩
    exact h ⟨hk, by omega⟩

/-- Reachability of a row endpoint, using the previous layer's start-position wires. -/
noncomputable def rowStep (n extra : ℕ) (j : Fin (n + 1)) (keep : Branches extra → Bool) :
    Expr (Fin n ⊕ Fin (n + 1)) :=
  Expr.disjoin (Finset.univ.toList.map (rowOption j keep))

theorem rowStep_eval (n extra : ℕ) (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (x : Fin n → Bool) (prev : Fin (n + 1) → Bool) :
    (rowStep n extra j keep).eval (Sum.elim x prev) = true ↔
      ∃ (b : Branches extra) (i : Fin (n + 1)), keep b = true ∧ prev i = true ∧
        i.val + (rowBits b).length = j.val ∧ MatchAt (List.ofFn x) i.val (rowBits b) := by
  simp [rowStep, Expr.eval_disjoin_true, rowOption_eval]

private theorem size_rowOption {n extra : ℕ} (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (b : Branches extra) : (rowOption j keep b).size ≤ 3 * n + 3 := by
  unfold rowOption
  split
  · rename_i h
    simp only [Expr.size, Expr.size_rename]
    have := size_matchAt n (rowStart j (rowBits b).length).val (rowBits b)
    have := j.isLt
    omega
  · simp [Expr.size]

/-- The number of possible rows is quadratic in the number of states. Each literal
test costs at most linearly many gates in the input length. -/
theorem rowStep_size_le (n extra : ℕ) (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (h : extra ≤ n) : (rowStep n extra j keep).size ≤ 200000 * (n + 1) ^ 3 := by
  unfold rowStep
  have hb : ∀ e ∈ Finset.univ.toList.map (rowOption j keep), e.size ≤ 3 * n + 3 := by
    intro e he
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp he
    exact size_rowOption j keep b
  have hs := Expr.size_disjoin_le _ _ hb
  simp only [List.length_map, Finset.length_toList, Finset.card_univ, card_branches] at hs
  calc
    _ ≤ _ := hs
    _ ≤ (1 + ((n + 2) * 81) + ((n + 2) * 81)^2) * (3 * n + 3 + 1) + 1 := by gcongr
    _ ≤ _ := by ring_nf; omega

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineDecodeLanguage
section
/-!
# A dynamic program for reading the table

Fix the declared table length and the number of running states. After reading each row,
the parser marks the offsets at which the first rows could have ended. A requested slot
constrains just the indexed row. After the prescribed number of rows the marks stay fixed.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine

/-- Bits preceding the rows of a nonempty table, or the length field for an empty one. -/
def header (len extra : ℕ) : Word :=
  unary len ++ if extra = 0 then [] else unary (extra - 1)

theorem header_length (len extra : ℕ) : (header len extra).length = len + 1 + extra := by
  cases extra <;> simp [header, unary, Nat.add_assoc]
  omega

private theorem rowsKeep_snoc {n extra : ℕ} (q : DecoderWire n)
    (rows : List (Branches extra)) (b : Branches extra) :
    RowsKeep q (rows ++ [b]) ↔ RowsKeep q rows ∧ keepRow q rows.length b = true := by
  constructor
  · intro h
    refine ⟨?_, h rows.length b (by simp)⟩
    intro i b' hi
    exact h i b' (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1, hi])
  · rintro ⟨h, hlast⟩ i b' hi
    by_cases hlt : i < rows.length
    · exact h i b' (by rwa [List.getElem?_append_left hlt] at hi)
    · have hib := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_append, List.length_singleton] at hib
      have heq : i = rows.length := by omega
      subst i
      simp only [List.getElem?_concat_length, Option.some.injEq] at hi
      exact hi ▸ hlast

/-- Position reached by the first `min t (9*extra)` rows, when their bits agree with the input. -/
def Reach {n : ℕ} (input : Word) (q : DecoderWire n) (len extra t pos : ℕ) : Prop :=
  ∃ rows : List (Branches extra), rows.length = min t (9 * extra) ∧ RowsKeep q rows ∧
    pos = (header len extra ++ rows.flatMap rowBits).length ∧
    MatchAt input 0 (header len extra ++ rows.flatMap rowBits)

theorem Reach_zero {n : ℕ} {input : Word} (q : DecoderWire n) (len extra pos : ℕ) :
    Reach input q len extra 0 pos ↔
      pos = (header len extra).length ∧ MatchAt input 0 (header len extra) := by
  simp [Reach, RowsKeep]

theorem Reach_succ_of_le {n : ℕ} {input : Word} (q : DecoderWire n) (len extra t pos : ℕ)
    (h : 9 * extra ≤ t) :
    Reach input q len extra (t+1) pos ↔ Reach input q len extra t pos := by
  simp only [Reach, min_eq_right h, min_eq_right (Nat.le_succ_of_le h)]

theorem Reach_succ_of_lt {n : ℕ} {input : Word} (q : DecoderWire n) (len extra t pos : ℕ)
    (h : t < 9 * extra) :
    Reach input q len extra (t+1) pos ↔
      ∃ (b : Branches extra) (i : Fin (input.length+1)),
        keepRow q t b = true ∧ Reach input q len extra t i.val ∧
          i.val + (rowBits b).length = pos ∧ MatchAt input i.val (rowBits b) := by
  simp only [Reach, min_eq_left (Nat.succ_le_of_lt h), min_eq_left h.le]
  constructor
  · rintro ⟨allRows, hlen, hkeep, hpos, hword⟩
    obtain rfl | ⟨rows, b, rfl⟩ := List.eq_nil_or_concat' allRows
    · simp at hlen
    simp only [List.length_append, List.length_singleton] at hlen
    have hlen : rows.length = t := by omega
    obtain ⟨hrows, hb⟩ := (rowsKeep_snoc q rows b).mp hkeep
    let prefixWord := header len extra ++ rows.flatMap rowBits
    have he : header len extra ++ (rows ++ [b]).flatMap rowBits = prefixWord ++ rowBits b := by
      simp [prefixWord, List.flatMap_append, List.append_assoc]
    rw [he] at hpos hword
    obtain ⟨hp, hm⟩ := (matchAt_append_iff input 0 prefixWord (rowBits b)).mp hword
    have hbound := hp.end_le
    exact ⟨b, ⟨prefixWord.length, by omega⟩, hlen ▸ hb, ⟨rows, hlen, hrows, rfl, hp⟩,
      by simpa using hpos.symm, by simpa using hm⟩
  · rintro ⟨b, i, hb, ⟨rows, hlen, hrows, hi, hp⟩, hpos, hm⟩
    let prefixWord := header len extra ++ rows.flatMap rowBits
    have he : header len extra ++ (rows ++ [b]).flatMap rowBits = prefixWord ++ rowBits b := by
      simp [prefixWord, List.flatMap_append, List.append_assoc]
    refine ⟨rows ++ [b], by simp [hlen], (rowsKeep_snoc q rows b).mpr ⟨hrows, hlen ▸ hb⟩, ?_, ?_⟩
    · rw [he, List.length_append, ← hpos, hi]
    · apply (he ▸ (matchAt_append_iff input 0 prefixWord (rowBits b))).mpr
      exact ⟨hp, by simpa [hi, prefixWord] using hm⟩

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineDecodeFinish
section
/-!
# Correctness of the completed row scan

The final endpoint has to agree with both the number of bits actually scanned and the outer
unary length. Together these checks identify exactly the canonical prefix of a valid machine.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine

private theorem header_rows (len : ℕ) (p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program) :
    header len p.extra ++ p.rows.flatMap rowBits = unary len ++ tableBits p := by
  by_cases h : p.extra = 0
  · have hrows : p.rows = [] := List.length_eq_zero_iff.mp (by simp [p.rows_length, h])
    simp [header, h, hrows, tableBits]
  · simp [header, h, tableBits_rows p h, List.append_assoc]

private theorem length_programPrefix (p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program) :
    (programPrefix p).length = 2 * (tableBits p).length + 1 := by
  simp [programPrefix, unary]
  omega

/-- Finishing at the end of the announced table length is equivalent to successful decoding
of a program satisfying the requested wire. -/
theorem finished_iff {n : ℕ} (x : Fin n → Bool) (q : DecoderWire n) :
    (∃ len extra : Fin (n + 1), queryAllowed q extra ∧ ∃ pos : Fin (n + 1),
      pos.val = 2 * len.val + 1 ∧ Reach (List.ofFn x) q len extra (9 * n) pos) ↔
      ∃ p, decode (List.ofFn x) = some p ∧ wireHolds p q := by
  constructor
  · rintro ⟨len, extra, hq, pos, hend, rows, hcount, hkeep, hpos, hmatch⟩
    have he : extra.val ≤ n := Nat.lt_succ_iff.mp extra.isLt
    have hr : rows.length = extra.val * 9 := by
      rw [hcount, min_eq_right (Nat.mul_le_mul_left 9 he), Nat.mul_comm]
    let p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program := ⟨extra.val, rows, hr⟩
    have hword : header len extra ++ rows.flatMap rowBits = unary len ++ tableBits p :=
      header_rows len p
    rw [hword, List.length_append] at hpos
    have hul : (unary len).length = len.val + 1 := by simp [unary]
    have hlen : len.val = (tableBits p).length := by omega
    rw [hword, hlen] at hmatch
    obtain ⟨_, payload, hp⟩ := (matchAt_iff_drop _ _ _).mp hmatch
    exact ⟨p, decode_eq_some_iff.mpr ⟨payload, by simpa [programPrefix] using hp⟩,
      (query_iff q p).mpr ⟨hq, hkeep⟩⟩
  · rintro ⟨p, hd, hq⟩
    obtain ⟨payload, hinput⟩ := decode_eq_some_iff.mp hd
    have hprefix : (programPrefix p).length ≤ n := by
      have h := congrArg List.length hinput
      simp only [List.length_ofFn, List.length_append] at h
      omega
    have hbits : (tableBits p).length ≤ n := by rw [length_programPrefix] at hprefix; omega
    have he : p.extra ≤ n := by simpa using decoded_extra_le_length hd
    obtain ⟨hallowed, hkeep⟩ := (query_iff q p).mp hq
    refine ⟨⟨_, Nat.lt_succ_of_le hbits⟩, ⟨_, Nat.lt_succ_of_le he⟩, hallowed,
      ⟨_, Nat.lt_succ_of_le hprefix⟩, length_programPrefix p, p.rows, ?_, hkeep, ?_, ?_⟩
    · rw [p.rows_length, min_eq_right (Nat.mul_le_mul_left 9 he), Nat.mul_comm]
    · rw [header_rows]
      rfl
    · rw [header_rows]
      exact ⟨[], payload, hinput, rfl⟩

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0175x0b
section


-- SOURCE OAI.Computability.VPVNP.VerifierMachineCook
section
/-!
# Boolean circuits for the gate-transcript verifier

The Cook–Levin compiler uses numbered wires and the AND/OR/NOT basis.
Translate its output to the AND/NOT basis of the VNP transcript construction,
with a bound of four gates per original gate and arbitrary input pinning.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CookCircuit

open BinPackingGames.Foundations.Complexity

variable {σ : Type*}

/-- The translated program and the current translation of each source wire. -/
structure Builder (σ : Type*) where
  size : ℕ
  program : BooleanTranscript.Program σ size
  wire : ℕ → Ref Bool σ size

private def Builder.read (b : Builder σ) (x : σ → Bool) (i : ℕ) : Bool :=
  (b.wire i).read id x (b.program.run x)

private theorem read_ref (b : Builder σ) (x : σ → Bool) (i : ℕ) :
    (b.wire i).read id x (b.program.run x) = b.read x i := rfl

def weaken {n : ℕ} : Ref Bool σ n → Ref Bool σ (n + 1)
  | .const v => .const v
  | .var i => .var i
  | .gate i => .gate i.castSucc

private theorem read_weaken {n : ℕ} (r : Ref Bool σ n) (x : σ → Bool)
    (v : Fin n → Bool) (w : Bool) :
    (weaken r).read id x (Fin.snoc v w) = r.read id x v := by
  cases r <;> simp [weaken, Ref.read]

/-- Write one translated gate at the specified source-wire address. -/
def emit (b : Builder σ) (i : ℕ) (g : BooleanTranscript.Gate σ b.size) :
    Builder σ where
  size := b.size + 1
  program := b.program.snoc g
  wire := Function.update (fun j => weaken (b.wire j)) i (.gate (Fin.last b.size))

private theorem emit_read_self (b : Builder σ) (i : ℕ) (g : BooleanTranscript.Gate σ b.size)
    (x : σ → Bool) : (emit b i g).read x i = g.eval x (b.program.run x) := by
  simp [emit, Builder.read, Ref.read, BooleanTranscript.Program.run]

private theorem emit_read_other (b : Builder σ) (i j : ℕ) (h : j ≠ i)
    (g : BooleanTranscript.Gate σ b.size) (x : σ → Bool) :
    (emit b i g).read x j = b.read x j := by
  simp [emit, Builder.read, Function.update_of_ne h, BooleanTranscript.Program.run, read_weaken]

/-- Temporary wires of the De Morgan expansion lie above every live source wire. -/
def next (b : Builder σ) (i : ℕ) : CookLevin.Gate → Builder σ
  | .const v => { b with wire := Function.update b.wire i (.const v) }
  | .not a => emit b i (.not (b.wire a))
  | .and a c => emit b i (.and (b.wire a) (b.wire c))
  | .or a c =>
    let p := emit b (i + 1) (.not (b.wire a))
    let q := emit p (i + 2) (.not (p.wire c))
    let r := emit q (i + 3) (.and (q.wire (i + 1)) (q.wire (i + 2)))
    emit r i (.not (r.wire (i + 3)))

private theorem next_read_other (b : Builder σ) (g : CookLevin.Gate) (x : σ → Bool)
    {i j : ℕ} (hj : j < i) : (next b i g).read x j = b.read x j := by
  have h0 : j ≠ i := Nat.ne_of_lt hj
  have h1 : j ≠ i + 1 := by omega
  have h2 : j ≠ i + 2 := by omega
  have h3 : j ≠ i + 3 := by omega
  cases g with
  | const v => simp [next, Builder.read, Function.update_of_ne h0]
  | not a | and a c | or a c =>
    simp only [next, emit_read_other _ _ _ h0, emit_read_other _ _ _ h1,
      emit_read_other _ _ _ h2, emit_read_other _ _ _ h3]

private theorem next_read_self (b : Builder σ) (g : CookLevin.Gate) (x : σ → Bool)
    (i : ℕ) (hg : g.Bounded i) : (next b i g).read x i = g.eval (b.read x) := by
  cases g with
  | const v => simp [next, Builder.read, Ref.read, CookLevin.Gate.eval]
  | not a | and a c =>
    rw [next, emit_read_self]
    rfl
  | or a c =>
    have hc : c < i := hg.2
    have h1 : c ≠ i + 1 := by omega
    have h2 : i + 1 ≠ i + 2 := by omega
    simp only [next, emit_read_self, BooleanTranscript.Gate.eval, CookLevin.Gate.eval,
      read_ref, emit_read_other _ _ _ h2, emit_read_other _ _ _ h1]
    cases b.read x a <;> cases b.read x c <;> rfl

private theorem next_size_le (b : Builder σ) (i : ℕ) (g : CookLevin.Gate) :
    (next b i g).size ≤ b.size + 4 := by
  cases g <;> simp only [next, emit] <;> omega

def compile (start : ℕ) (b : Builder σ) : List CookLevin.Gate → Builder σ
  | [] => b
  | g :: gs => compile (start + 1) (next b start g) gs

private theorem compile_size_le (gs : List CookLevin.Gate) (start : ℕ) (b : Builder σ) :
    (compile start b gs).size ≤ b.size + 4 * gs.length := by
  induction gs generalizing start b with
  | nil => simp [compile]
  | cons g gs ih =>
    have h := ih (start + 1) (next b start g)
    have h' := next_size_le b start g
    simp only [compile, List.length_cons]
    omega

private theorem compile_correct (gs : List CookLevin.Gate) (start : ℕ) (b : Builder σ)
    (h : CookLevin.Ordered start gs) (x : σ → Bool) (A : ℕ → Bool)
    (ha : ∀ j < start, b.read x j = A j) :
    ∀ j < start + gs.length, (compile start b gs).read x j = CookLevin.run start gs A j := by
  induction gs generalizing start b A with
  | nil => simpa [compile, CookLevin.run] using ha
  | cons g gs ih =>
    obtain ⟨hg, hgs⟩ := (CookLevin.ordered_cons _ _ _).mp h
    apply fun j hj => ih (start + 1) (next b start g) hgs
      (Function.update A start (g.eval A)) ?_ j (by simp only [List.length_cons] at hj; omega)
    intro j hj
    by_cases he : j = start
    · subst j
      rw [Function.update_self, next_read_self _ _ _ _ hg]
      exact CookLevin.Gate.eval_congr _ hg _ _ ha
    · rw [Function.update_of_ne he, next_read_other _ _ _ (by omega)]
      exact ha _ (by omega)

/-- Each primary source input can be either an input variable or a Boolean constant. -/
def initial {n : ℕ} (pins : Fin n → σ ⊕ Bool) : Builder σ where
  size := 0
  program := .nil
  wire j := if hj : j < n then (pins ⟨j, hj⟩).elim .var .const else .const false

/-- Size of the compiled AND/NOT verifier circuit. -/
def transcriptSize (C : CookLevin.Circuit) : ℕ :=
  (compile C.inputs (initial (fun i : Fin C.inputs => Sum.inl i)) C.gates).size

theorem compile_size_eq {τ : Type*} (gs : List CookLevin.Gate) (start : ℕ)
    (b : Builder σ) (c : Builder τ) (h : b.size = c.size) :
    (compile start b gs).size = (compile start c gs).size := by
  induction gs generalizing start b c with
  | nil => exact h
  | cons g gs ih =>
    apply ih
    cases g <;> simp only [next, emit, h]

/-- Compile an ordered Boolean circuit while substituting inputs or constants. -/
def toTranscriptWith (C : CookLevin.Circuit) (pins : Fin C.inputs → σ ⊕ Bool) :
    BooleanTranscript.Circuit σ (transcriptSize C) :=
  let b := compile C.inputs (initial pins) C.gates
  let he : b.size = transcriptSize C := compile_size_eq C.gates _ _ _ rfl
  he ▸ (⟨b.program, b.wire C.output⟩ : BooleanTranscript.Circuit σ b.size)

private theorem eval_cast {n m : ℕ} (h : n = m) (c : BooleanTranscript.Circuit σ n)
    (x : σ → Bool) : ((h ▸ c : BooleanTranscript.Circuit σ m).eval x) = c.eval x := by
  cases h
  rfl

/-- Input pinning and gate translation agree with ordinary Boolean evaluation on every input. -/
theorem toTranscriptWith_eval (C : CookLevin.Circuit) (pins : Fin C.inputs → σ ⊕ Bool)
    (x : σ → Bool) :
    (toTranscriptWith C pins).eval x = C.eval (fun i => (pins i).elim x id) := by
  have hc := compile_correct C.gates C.inputs (initial pins) C.ordered x
    (CookLevin.inputEnv (fun i => (pins i).elim x id)) (by
      intro j hj
      cases hh : pins ⟨j, hj⟩ <;> simp [initial, Builder.read, CookLevin.inputEnv, hj, hh, Ref.read])
    C.output C.output.isLt
  exact (eval_cast _ _ x).trans hc

/-- Translate with all primary inputs free. -/
def toTranscript (C : CookLevin.Circuit) : BooleanTranscript.Circuit (Fin C.inputs) (transcriptSize C) :=
  toTranscriptWith C Sum.inl

theorem toTranscript_eval (C : CookLevin.Circuit) (x : Fin C.inputs → Bool) :
    (toTranscript C).eval x = C.eval x := toTranscriptWith_eval C Sum.inl x

theorem toTranscript_size_le (C : CookLevin.Circuit) : transcriptSize C ≤ 4 * C.gates.length := by
  simpa [transcriptSize, initial] using
    compile_size_le C.gates C.inputs (initial (fun i : Fin C.inputs => Sum.inl i))

end CookCircuit

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineSelector
section
/-!
# Selecting one transition from the decoded program

The current state and the two symbols under the heads determine a row. The next witness
bit selects its branch. The disjunction tests every possible instruction in that slot
against a Boolean predicate on its fields. It returns false for a halted state, a missing
branch, or an instruction failing the predicate.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierMachineDecode

/-- Represent an instruction in the fixed range allocated for an input of length `n`. -/
def instructionKey {e n : ℕ} (h : e ≤ n) (a : Instruction e) : InstructionKey n :=
  (a.target.castLE (by omega), a.firstSymbol, a.firstMove, a.secondSymbol, a.secondMove)

theorem keyMatches_iff {e n : ℕ} (h : e ≤ n) (a : Instruction e) (k : InstructionKey n) :
    KeyMatches k a ↔ instructionKey h a = k := by
  rcases k with ⟨q, x, u, y, v⟩
  simp [KeyMatches, instructionKey, Prod.mk.injEq, Fin.ext_iff]

abbrev SelectIndex (n : ℕ) := Fin n × Symbol × Symbol × InstructionKey n

def SelectIndex.state {n : ℕ} (z : SelectIndex n) : Fin (n + 2) :=
  ⟨z.1.val + 2, by have := z.1.isLt; omega⟩

def SelectIndex.row {n : ℕ} (z : SelectIndex n) : Fin (9 * n) :=
  ⟨z.1.val * 9 + z.2.1.val * 3 + z.2.2.1.val, by
    have := z.1.isLt
    have := z.2.1.isLt
    have := z.2.2.1.isLt
    omega⟩

variable {ι : Type*} {n r : ℕ}
variable (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
variable (reg : WindowRegister n r → Expr ι) (choice : Expr ι) (f : InstructionKey n → Bool)

def selectTerm (z : SelectIndex n) : Expr ι :=
  .and (reg (.inl z.state))
    (.and (reg (.inr (false, windowCenter r, z.2.1)))
      (.and (reg (.inr (true, windowCenter r, z.2.2.1)))
        (.and (.const (f z.2.2.2))
          (Expr.mux choice (slots z.row true z.2.2.2) (slots z.row false z.2.2.2)))))

/-- Test whether the instruction selected by the current state, scanned symbols, and branch bit
satisfies the supplied predicate. -/
noncomputable def selectedExpr : Expr ι :=
  Expr.disjoin (Finset.univ.toList.map (selectTerm slots reg choice f))

private def currentRow {e : ℕ} (c : WindowConfig e r) : ℕ :=
  (c.state.val - 2) * 9 + (c.firstTape (windowCenter r)).val * 3 +
    (c.secondTape (windowCenter r)).val

private theorem rowInstruction_eq_chosen {e : ℕ} (row : Branches e) (bit : Bool) :
    rowInstruction row bit = chosenInstruction row bit := by
  cases row <;> cases bit <;> rfl

private theorem windowInstruction_some (p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program) (c : WindowConfig p.extra r)
    (bit : Bool) (a : Instruction p.extra) :
    windowInstruction p c bit = some a ↔ 2 ≤ c.state.val ∧
      ∃ row, p.rows[currentRow c]? = some row ∧ rowInstruction row bit = some a := by
  by_cases h : 2 ≤ c.state.val
  · simp only [windowInstruction, h, ite_true, true_and, ← rowInstruction_eq_chosen]
    change rowInstruction (p.rows[currentRow c]?.getD .stop) bit = some a ↔ _
    cases hr : p.rows[currentRow c]? with
    | none => simp [rowInstruction]
    | some b => simp
  · simp [windowInstruction, h]

private theorem eval_selectTerm (z : SelectIndex n) (input : ι → Bool) (p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program)
    (c : WindowConfig p.extra r) (bit : Bool)
    (hslot : ∀ i b k, (slots i b k).eval input = true ↔ wireHolds p (.slot i b k))
    (hreg : ∀ i, (reg i).eval input = registerEncoding c i) (hchoice : choice.eval input = bit) :
    (selectTerm slots reg choice f z).eval input = true ↔
      c.state.val = z.1.val + 2 ∧ c.firstTape (windowCenter r) = z.2.1 ∧
      c.secondTape (windowCenter r) = z.2.2.1 ∧ f z.2.2.2 = true ∧
      wireHolds p (.slot z.row bit z.2.2.2) := by
  cases bit <;>
    simp [selectTerm, Expr.eval, Expr.eval_mux, hreg, hchoice, hslot, registerEncoding,
      SelectIndex.state]

theorem eval_selectedExpr (input : ι → Bool) (p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program) (h : p.extra ≤ n)
    (c : WindowConfig p.extra r) (bit : Bool)
    (hslot : ∀ i b k, (slots i b k).eval input = true ↔ wireHolds p (.slot i b k))
    (hreg : ∀ i, (reg i).eval input = registerEncoding c i) (hchoice : choice.eval input = bit) :
    (selectedExpr slots reg choice f).eval input =
      (windowInstruction p c bit).any (fun a => f (instructionKey h a)) := by
  apply Bool.eq_iff_iff.mpr
  rw [selectedExpr, Expr.eval_disjoin_true, Option.any_eq_true]
  constructor
  · rintro ⟨t, ht, ht'⟩
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hq, hx, hy, hf, row, a, hrow, ha, hk⟩ :=
      (eval_selectTerm slots reg choice f z input p c bit hslot hreg hchoice).mp ht'
    have hr : currentRow c = z.row.val := by simp [currentRow, SelectIndex.row, hq, hx, hy]
    exact ⟨a, (windowInstruction_some p c bit a).mpr
      ⟨by omega, row, hr ▸ hrow, ha⟩, (keyMatches_iff h a _).mp hk ▸ hf⟩
  · rintro ⟨a, ha, hf⟩
    obtain ⟨hrun, row, hrow, hbranch⟩ := (windowInstruction_some p c bit a).mp ha
    let q : Fin n := ⟨c.state.val - 2, by have := c.state.isLt; omega⟩
    let z : SelectIndex n :=
      (q, c.firstTape (windowCenter r), c.secondTape (windowCenter r), instructionKey h a)
    refine ⟨selectTerm slots reg choice f z, List.mem_map.mpr ⟨z, by simp, rfl⟩,
      (eval_selectTerm slots reg choice f z input p c bit hslot hreg hchoice).mpr ?_⟩
    exact ⟨by change c.state.val = c.state.val - 2 + 2; omega, rfl, rfl, hf,
      row, a, hrow, hbranch, (keyMatches_iff h a _).mpr rfl⟩

/-- Each possible source and instruction contributes one constant-depth selector term. -/
theorem size_selectedExpr
    (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
    (reg : WindowRegister n r → Expr ι) (choice : Expr ι) (f : InstructionKey n → Bool)
    (C : ℕ) (hslot : ∀ i b k, (slots i b k).size ≤ C) (hreg : ∀ i, (reg i).size ≤ C)
    (hchoice : choice.size ≤ C) : (selectedExpr slots reg choice f).size ≤
      20000 * (n + 2) ^ 2 * (C + 1) := by
  unfold selectedExpr
  have hb : ∀ e ∈ Finset.univ.toList.map (selectTerm slots reg choice f), e.size ≤ 7 * C + 9 := by
    intro e he
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp he
    simp only [selectTerm, Expr.mux, Expr.size]
    have hq := hreg (.inl z.state)
    have h₁ := hreg (.inr (false, windowCenter r, z.2.1))
    have h₂ := hreg (.inr (true, windowCenter r, z.2.2.1))
    have ht := hslot z.row true z.2.2.2
    have hf := hslot z.row false z.2.2.2
    omega
  have hs := Expr.size_disjoin_le _ _ hb
  simp only [List.length_map, Finset.length_toList, Finset.card_univ, SelectIndex,
    InstructionKey, Symbol, Fintype.card_prod, Fintype.card_fin] at hs
  exact hs.trans (by ring_nf; omega)

end UniversalMachine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineCell
section
/-!
# One tape cell in the Boolean coefficient verifier

For a fixed candidate move, the destination reads a blank at the boundary, the written
symbol at the old head, and the old symbol at every other source. A disjunction over the
three moves selects this candidate, and a multiplexer preserves the tape on halted branches.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {ι : Type*} {r : ℕ}

/-- The symbol bit at a destination for a fixed candidate move. -/
def movedCell (old : WindowCell r → Symbol → Expr ι) (write : Symbol → Expr ι)
    (d : Fin 3) (i : WindowCell r) (s : Symbol) : Expr ι :=
  match shiftSource d i with
  | none => .const (decide ((0 : Symbol) = s))
  | some j => if j = windowCenter r then write s else old j s

/-- The new one-hot bit for symbol `s` at tape cell `i`. -/
def cellNext (old : WindowCell r → Symbol → Expr ι) (present : Expr ι)
    (write move : Fin 3 → Expr ι) (i : WindowCell r) (s : Symbol) : Expr ι :=
  Expr.mux present
    (Expr.disjoin (List.ofFn fun d => Expr.and (move d) (movedCell old write d i s)))
    (old i s)

theorem cellNext_eval_none (old : WindowCell r → Symbol → Expr ι) (present : Expr ι)
    (write move : Fin 3 → Expr ι) (i : WindowCell r) (s : Symbol) (x : ι → Bool)
    (hp : present.eval x = false) :
    (cellNext old present write move i s).eval x = (old i s).eval x := by
  simp [cellNext, hp]

private theorem movedCell_eval (old : WindowCell r → Symbol → Expr ι)
    (write : Symbol → Expr ι) (d : Fin 3) (i : WindowCell r) (s : Symbol)
    (x : ι → Bool) (tape : WindowTape r) (w : Symbol)
    (ho : ∀ j a, (old j a).eval x = decide (tape j = a))
    (hw : ∀ a, (write a).eval x = decide (w = a)) :
    (movedCell old write d i s).eval x = decide (windowUpdate tape w d i = s) := by
  cases h : shiftSource d i with
  | none => simp [movedCell, windowUpdate, h, Expr.eval]
  | some j =>
    by_cases hc : j = windowCenter r <;> simp [movedCell, windowUpdate, h, hc, ho, hw]

theorem cellNext_eval_some (old : WindowCell r → Symbol → Expr ι) (present : Expr ι)
    (write move : Fin 3 → Expr ι) (i : WindowCell r) (s : Symbol) (x : ι → Bool)
    (tape : WindowTape r) (w d : Fin 3)
    (hp : present.eval x = true)
    (ho : ∀ j a, (old j a).eval x = decide (tape j = a))
    (hw : ∀ a, (write a).eval x = decide (w = a))
    (hm : ∀ k, (move k).eval x = decide (d = k)) :
    (cellNext old present write move i s).eval x = decide (windowUpdate tape w d i = s) := by
  simp only [cellNext, Expr.eval_mux, hp, ite_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and, Expr.eval,
    Bool.and_eq_true, hm, decide_eq_true_eq, movedCell_eval old write _ i s x tape w ho hw]
  simp

theorem cellNext_size_le (old : WindowCell r → Symbol → Expr ι) (present : Expr ι)
    (write move : Fin 3 → Expr ι) (i : WindowCell r) (s : Symbol) (C : ℕ)
    (ho : ∀ j a, (old j a).size ≤ C) (hp : present.size ≤ C)
    (hw : ∀ a, (write a).size ≤ C) (hm : ∀ k, (move k).size ≤ C) :
    (cellNext old present write move i s).size ≤ 12 * (C + 1) := by
  have hpos := present.size_pos
  have hcell (d : Fin 3) : (movedCell old write d i s).size ≤ C := by
    unfold movedCell
    split
    · simp only [Expr.size]
      omega
    · split <;> first | exact hw s | exact ho _ s
  have hall := Expr.size_disjoin_le
    (List.ofFn fun d => Expr.and (move d) (movedCell old write d i s)) (2 * C + 1) (by
      intro e he
      obtain ⟨d, rfl⟩ := List.mem_ofFn.mp he
      simp only [Expr.size]
      have := hcell d
      have := hm d
      omega)
  simp only [List.length_ofFn] at hall
  simp only [cellNext, Expr.mux, Expr.size]
  have := ho i s
  omega

end UniversalMachine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineRegisters
section
/-!
# Boolean register transitions for the coefficient machine

Each register tests one state or one symbol in a cell of one of the two tapes.
The decoder supplies one bit per transition record. A Boolean choice selects the
branch of the current row, including its write and motion fields. A missing
branch rejects, except for canonical zero padding after an accepting halt.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierMachineDecode

variable {ι : Type*} {n r : ℕ}

def fallbackState (accept choice : Expr ι) (q : Fin (n + 2)) : Expr ι :=
  Expr.mux (.and accept (.not choice)) (.const (decide (1 = q.val))) (.const (decide (0 = q.val)))

private theorem fallbackState_eval (input : ι → Bool) {e : ℕ} (c : WindowConfig e r) (bit : Bool)
    (accept choice : Expr ι) (ha : accept.eval input = decide (c.state.val = 1))
    (hb : choice.eval input = bit) (q : Fin (n + 2)) :
    (fallbackState accept choice q).eval input =
      decide ((if c.state.val = 1 ∧ bit = false then (1 : Fin (e + 2)) else 0).val = q.val) := by
  by_cases h : c.state.val = 1 <;> cases bit <;>
    simp [fallbackState, Expr.eval_mux, Expr.eval, ha, hb, h]

def keyWrite (tape : Bool) (k : InstructionKey n) : Symbol :=
  if tape then k.2.2.2.1 else k.2.1

def keyMove (tape : Bool) (k : InstructionKey n) : Fin 3 :=
  if tape then k.2.2.2.2 else k.2.2.1

/-- Formula for one output register, using shared input wires for the decoded table
and the previous configuration. -/
noncomputable def registerStepExpr
    (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
    (reg : WindowRegister n r → Expr ι) (choice : Expr ι) :
    WindowRegister n r → Expr ι
  | .inl q =>
    let sel := selectedExpr slots reg choice
    Expr.mux (sel fun _ => true) (sel fun k => decide (k.1 = q))
      (fallbackState (reg (.inl ⟨1, by omega⟩)) choice q)
  | .inr (t, i, s) =>
    let sel := selectedExpr slots reg choice
    cellNext (fun j a => reg (.inr (t, j, a))) (sel fun _ => true)
      (fun a => sel fun k => decide (keyWrite t k = a))
      (fun d => sel fun k => decide (keyMove t k = d)) i s

/-- Evaluating the next Boolean register gives the corresponding bit of the machine step. -/
theorem registerStepExpr_eval (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
    (reg : WindowRegister n r → Expr ι) (choice : Expr ι) (input : ι → Bool)
    (p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program) (h : p.extra ≤ n) (c : WindowConfig p.extra r) (bit : Bool)
    (hs : ∀ i b k, (slots i b k).eval input = true ↔ wireHolds p (.slot i b k))
    (hr : ∀ i, (reg i).eval input = registerEncoding c i)
    (hb : choice.eval input = bit) (j : WindowRegister n r) :
    (registerStepExpr slots reg choice j).eval input = registerEncoding (windowStep p c bit) j := by
  have sel (f : InstructionKey n → Bool) :=
    eval_selectedExpr slots reg choice f input p h c bit hs hr hb
  rcases j with q | ⟨t, i, s⟩
  · cases ha : windowInstruction p c bit with
    | none =>
      simp only [registerStepExpr, Expr.eval_mux, sel, ha, Option.any_none, Bool.false_eq_true,
        ite_false, windowStep, registerEncoding]
      exact fallbackState_eval input c bit _ _ (hr _) hb q
    | some a =>
      simp only [registerStepExpr, Expr.eval_mux, sel, ha, Option.any_some, ite_true, windowStep,
        windowAdvance, registerEncoding]
      simp [Fin.ext_iff, instructionKey]
  · cases ha : windowInstruction p c bit with
    | none =>
      rw [registerStepExpr, cellNext_eval_none _ _ _ _ _ _ _ (by simp [sel, ha]), hr]
      cases t <;> simp [windowStep, ha, registerEncoding]
    | some a =>
      cases t <;>
        simp only [registerStepExpr, windowStep, ha, windowAdvance, registerEncoding] <;>
        apply cellNext_eval_some <;> first
          | exact fun j b => hr _
          | intro k; rw [sel, ha]; rfl
          | simp only [sel, ha, Option.any_some]

/-- One step has quadratic formula size per register in the bound on the number of
states. Its cost is independent of the tape radius, since each destination uses at most
three neighboring cells. -/
theorem registerStepExpr_size_le (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
    (reg : WindowRegister n r → Expr ι) (choice : Expr ι) (C : ℕ)
    (hs : ∀ i b k, (slots i b k).size ≤ C) (hr : ∀ j, (reg j).size ≤ C)
    (hb : choice.size ≤ C) (j : WindowRegister n r) :
    (registerStepExpr slots reg choice j).size ≤ 500000 * (n + 2) ^ 2 * (C + 1) := by
  let B := 20000 * (n + 2) ^ 2 * (C + 1)
  have sel (f : InstructionKey n → Bool) : (selectedExpr slots reg choice f).size ≤ B :=
    size_selectedExpr slots reg choice f C hs hr hb
  have hbase : C + 1 ≤ (n + 2) ^ 2 * (C + 1) := by
    have hn : 0 < (n + 2) ^ 2 := by positivity
    simpa using Nat.mul_le_mul_right (C + 1) hn
  have hlarge : C ≤ B := by
    dsimp [B]
    rw [Nat.mul_assoc]
    omega
  rcases j with q | ⟨t, i, s⟩
  · have h₁ := sel fun _ => true
    have h₂ := sel fun k => decide (k.1 = q)
    have h₃ := hr (.inl ⟨1, by omega⟩)
    simp only [registerStepExpr, Expr.mux, fallbackState, Expr.size]
    dsimp [B] at h₁ h₂
    rw [Nat.mul_assoc] at h₁ h₂ ⊢
    omega
  · have hc := cellNext_size_le (fun j a => reg (.inr (t, j, a))) _ _ _ i s B
        (fun j a => (hr _).trans hlarge) (sel fun _ => true)
        (fun a => sel fun k => decide (keyWrite t k = a))
        (fun d => sel fun k => decide (keyMove t k = d))
    apply hc.trans
    dsimp [B]
    rw [Nat.mul_assoc, Nat.mul_assoc 500000]
    omega

end UniversalMachine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineInitial
section
/-!
# Loading the coefficient machine's Boolean registers

An initial state bit reads the decoder's empty-program flag or its complement.
At a first-tape input position the symbol-two register reads the input bit, and
the symbol-one register reads its complement.
All other cells initially contain the blank symbol.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {ι : Type*} {n r : ℕ}

/-- Initialize each one-hot register using at most a single input and a negation. -/
def initialRegisterExpr (input : Fin n → ι) (empty : ι) : WindowRegister n r → Expr ι
  | .inl q =>
    if 1 = q.val then .input empty else if 2 = q.val then .not (.input empty) else .const false
  | .inr (true, _, s) => .const (decide ((0 : Symbol) = s))
  | .inr (false, i, s) =>
    if h : r ≤ i.val ∧ i.val - r < n then
      let j : Fin n := ⟨i.val - r, h.2⟩
      if (2 : Symbol) = s then .input (input j) else if (1 : Symbol) = s then .not (.input (input j)) else .const false
    else .const (decide ((0 : Symbol) = s))

theorem initialRegisterExpr_eval (input : Fin n → ι) (empty : ι) (v : ι → Bool) (x : Fin n → Bool)
    (p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program) (hx : ∀ i, v (input i) = x i) (he : v empty = decide (p.extra = 0))
    (j : WindowRegister n r) :
    (initialRegisterExpr input empty j).eval v = registerEncoding (windowInitial p r x) j := by
  cases j with
  | inl q =>
    have hs : (windowInitial p r x).state.val = if p.extra = 0 then 1 else 2 := by
      unfold windowInitial
      split <;> rfl
    simp only [registerEncoding, hs]
    by_cases h : p.extra = 0 <;> by_cases h₁ : 1 = q.val <;> by_cases h₂ : 2 = q.val <;>
      simp [initialRegisterExpr, h, h₁, h₂, Expr.eval, he]
    omega
  | inr reg =>
    rcases reg with ⟨b,i,s⟩
    cases b with
    | true => rfl
    | false =>
      by_cases h : r ≤ i.val ∧ i.val - r < n
      · cases hb : x ⟨i.val - r, h.2⟩ <;> by_cases h₁ : (1 : Symbol) = s <;> by_cases h₂ : (2 : Symbol) = s <;>
          simp [initialRegisterExpr, registerEncoding, windowInitial, h, h₁, h₂, Expr.eval, hx,
            hb]
        exact (by decide : (1 : Symbol) ≠ 2) (h₁.trans h₂.symm)
      · simp [initialRegisterExpr, registerEncoding, windowInitial, h, Expr.eval]

theorem initialRegisterExpr_size_le (input : Fin n → ι) (empty : ι) (j : WindowRegister n r) :
    (initialRegisterExpr input empty j).size ≤ 2 := by
  rcases j with q | ⟨b,i,s⟩
  · simp only [initialRegisterExpr]
    split_ifs <;> simp [Expr.size]
  · cases b <;> simp only [initialRegisterExpr]
    · split_ifs <;> simp [Expr.size]
    · simp [Expr.size]

end UniversalMachine

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0264
section


-- SOURCE OAI.Computability.VPVNP.VerifierMachineNetwork
section
/-!
# Compiling finite arrays of local Boolean formulas

The coefficient verifier in §1.1 parses a table and then simulates one chosen transition
per clock tick. This interface indexes the existing Cook–Levin circuit compiler by named
finite types, so that table fields, tape cells, and input bits can be used directly as wire
indices. A layer preserves sharing between all previous gates.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierNetwork

open BinPackingGames.Foundations.Complexity.CookLevin

/-- Boolean expressions over the live wires of a verifier circuit. -/
abbrev Expr := StatementCircuit.Expr

/-- An array of live wire references in a circuit whose free inputs are indexed by `σ`. -/
structure Frame (σ τ : Type*) [Fintype σ] [Fintype τ] where
  /-- The gate fragment and its live wire references, with the input and output index types
  enumerated by finite ordinals. -/
  core : CircuitBatch.Frame (Fintype.card σ) (Fintype.card τ)

namespace Frame

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

/-- Read the value of a chosen live wire under an assignment to the free inputs. -/
noncomputable def eval (f : Frame σ τ) (x : σ → Bool) (i : τ) : Bool :=
  f.core.eval (x ∘ (Fintype.equivFin σ).symm) (Fintype.equivFin τ i)

/-- Number of gates already emitted into the frame's circuit fragment. -/
def size (f : Frame σ τ) : ℕ := f.core.fragment.gates.length

/-- The gate-free frame that selects its live wires directly from the inputs. -/
noncomputable def initial (wire : τ → σ) : Frame σ τ :=
  ⟨CircuitBatch.Frame.initial (Fintype.equivFin σ ∘ wire ∘ (Fintype.equivFin τ).symm)⟩

@[simp] theorem initial_eval (wire : τ → σ) (x : σ → Bool) (i : τ) :
    (initial wire).eval x i = x (wire i) := by simp [initial, eval]

@[simp] theorem initial_size (wire : τ → σ) : (initial wire).size = 0 := rfl

/-- Append a batch of Boolean expressions over the current live wires and expose their outputs
as the next frame. -/
noncomputable def step (f : Frame σ τ) (es : ρ → Expr τ) : Frame σ ρ :=
  ⟨f.core.step (fun i => (es ((Fintype.equivFin ρ).symm i)).rename (Fintype.equivFin τ))⟩

@[simp] theorem step_eval (f : Frame σ τ) (es : ρ → Expr τ) (x : σ → Bool) (i : ρ) :
    (f.step es).eval x i = (es i).eval (f.eval x) := by
  simp [step, eval, CircuitBatch.Frame.step_eval]
  rfl

theorem step_size_le (f : Frame σ τ) (es : ρ → Expr τ) (D : ℕ)
    (h : ∀ i, (es i).size ≤ D) :
    (f.step es).size ≤ f.size + Fintype.card ρ * D := by
  apply f.core.step_gate_count_le
  intro i
  simpa using h ((Fintype.equivFin ρ).symm i)

/-- Perform a sequence of indexed expression batches, retaining all previously emitted gates. -/
noncomputable def steps (f : Frame σ τ) (es : ℕ → τ → Expr τ) : ℕ → Frame σ τ
  | 0 => f
  | t + 1 => (steps f es t).step (es t)

@[simp] theorem steps_zero (f : Frame σ τ) (es : ℕ → τ → Expr τ) : f.steps es 0 = f := rfl

theorem steps_succ (f : Frame σ τ) (es : ℕ → τ → Expr τ) (t : ℕ) :
    f.steps es (t + 1) = (f.steps es t).step (es t) := rfl

theorem steps_size_le (f : Frame σ τ) (es : ℕ → τ → Expr τ) (T D : ℕ)
    (h : ∀ t < T, ∀ i, (es t i).size ≤ D) :
    (f.steps es T).size ≤ f.size + T * (Fintype.card τ * D) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [steps_succ, Nat.succ_mul]
    have hp := ih fun t ht => h t (by omega)
    have hs := step_size_le (f.steps es T) (es T) D (h T (by omega))
    omega

/-- Select live outputs without emitting any gates. -/
noncomputable def select (f : Frame σ τ) (wire : ρ → τ) : Frame σ ρ :=
  ⟨⟨f.core.fragment, f.core.wires ∘ Fintype.equivFin τ ∘ wire ∘ (Fintype.equivFin ρ).symm⟩⟩

@[simp] theorem select_size (f : Frame σ τ) (wire : ρ → τ) : (f.select wire).size = f.size := rfl

@[simp] theorem select_eval (f : Frame σ τ) (wire : ρ → τ) (x : σ → Bool) (i : ρ) :
    (f.select wire).eval x i = f.eval x (wire i) := by
  simp [select, eval, CircuitBatch.Frame.eval]

/-- Retain free inputs alongside a block's outputs for later layers. -/
noncomputable def withInput (f : Frame σ τ) : Frame σ (σ ⊕ τ) :=
  ⟨⟨f.core.fragment, fun j => ((Fintype.equivFin (σ ⊕ τ)).symm j).elim
    (fun i => Fin.castLE (Nat.le_add_right _ _) (Fintype.equivFin σ i))
    (fun i => f.core.wires (Fintype.equivFin τ i))⟩⟩

@[simp] theorem withInput_size (f : Frame σ τ) : f.withInput.size = f.size := rfl

@[simp] theorem withInput_eval_inl (f : Frame σ τ) (x : σ → Bool) (i : σ) :
    f.withInput.eval x (.inl i) = x i := by
  simp [withInput, eval, CircuitBatch.Frame.eval, CircuitBatch.Fragment.evalWires_input]

@[simp] theorem withInput_eval_inr (f : Frame σ τ) (x : σ → Bool) (i : τ) :
    f.withInput.eval x (.inr i) = f.eval x i := by
  simp [withInput, eval, CircuitBatch.Frame.eval]

/-- Designate a live wire as the output of the AND/NOT transcript circuit. -/
noncomputable def circuitSize (f : Frame σ τ) (out : τ) : ℕ :=
  CookCircuit.transcriptSize (f.core.toCircuit (Fintype.equivFin τ out))

/-- Compile one selected output of the gate fragment as a single-output Boolean transcript
circuit. -/
noncomputable def circuit (f : Frame σ τ) (out : τ) :
    BooleanTranscript.Circuit σ (f.circuitSize out) :=
  CookCircuit.toTranscriptWith (f.core.toCircuit (Fintype.equivFin τ out))
    (Sum.inl ∘ (Fintype.equivFin σ).symm)

@[simp] theorem circuit_eval (f : Frame σ τ) (out : τ) (x : σ → Bool) :
    (f.circuit out).eval x = f.eval x out :=
  CookCircuit.toTranscriptWith_eval _ _ _

theorem circuitSize_le (f : Frame σ τ) (out : τ) : f.circuitSize out ≤ 4 * f.size :=
  CookCircuit.toTranscript_size_le _

end Frame
end VerifierNetwork

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineDecodeNetwork
section
/-!
# Boolean circuit for decoding a literal transition table

The circuit simultaneously tests candidate lengths and state counts. For each output
query it stores a bit at each possible endpoint of the prefix parsed so far. One
layer consumes a complete transition row. Once a candidate has consumed all its
rows, later layers copy its bits. The final disjunction checks the endpoint against
the outer length header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine
open VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

abbrev Offset (n : ℕ) := Fin (n + 1)

abbrev DecodeState (n : ℕ) :=
  Fin n ⊕ (DecoderWire n × Offset n × Offset n × Offset n)

def beginExpr (n : ℕ) : DecodeState n → Expr (Fin n)
  | .inl i => .input i
  | .inr (_, len, extra, pos) =>
    if pos.val = (header len extra).length then matchAt n 0 (header len extra) else .const false

noncomputable def nextExpr (n t : ℕ) : DecodeState n → Expr (DecodeState n)
  | .inl i => .input (.inl i)
  | .inr (q, len, extra, pos) =>
    if t < 9 * extra.val then
      (rowStep n extra pos (keepRow q t)).rename
        (Sum.elim Sum.inl (fun i => .inr (q, len, extra, i)))
    else .input (.inr (q, len, extra, pos))

noncomputable def parse (n t : ℕ) : Frame (Fin n) (DecodeState n) :=
  ((Frame.initial id).step (beginExpr n)).steps (nextExpr n) t

private theorem parse_eval {n : ℕ} (x : Fin n → Bool) (t : ℕ) :
    (∀ i, (parse n t).eval x (.inl i) = x i) ∧
    (∀ (q : DecoderWire n) (len extra pos : Offset n),
      (parse n t).eval x (.inr (q, len, extra, pos)) = true ↔
        Reach (List.ofFn x) q len extra t pos) := by
  induction t with
  | zero =>
    have hx : (Frame.initial id : Frame (Fin n) (Fin n)).eval x = x := by
      funext i
      simp
    constructor
    · intro i
      simp [parse, beginExpr, Expr.eval, hx]
    · intro q len extra pos
      rw [Reach_zero]
      by_cases hp : pos.val = (header len extra).length <;>
        simp [parse, beginExpr, hp, hx, Expr.eval, eval_matchAt]
  | succ t ih =>
    have hstep : parse n (t + 1) = (parse n t).step (nextExpr n t) := rfl
    constructor
    · intro i
      simpa [hstep, nextExpr, Expr.eval] using ih.1 i
    · intro q len extra pos
      rw [hstep, Frame.step_eval]
      by_cases ht : t < 9 * extra.val
      · have he : (fun i : Fin n ⊕ Offset n =>
              (parse n t).eval x (Sum.elim Sum.inl (fun j => .inr (q, len, extra, j)) i)) =
            Sum.elim x (fun j => (parse n t).eval x (.inr (q, len, extra, j))) := by
          funext i
          cases i with
          | inl i => exact ih.1 i
          | inr i => rfl
        simp only [nextExpr, ite_eq_left ht, Expr.eval_rename, he, rowStep_eval, ih.2]
        rw [Reach_succ_of_lt q len extra t pos ht]
        constructor <;> rintro ⟨b, i, hb, hi, hp, hm⟩ <;>
          exact ⟨b, ⟨i.val, by simpa using i.isLt⟩, hb, hi, hp, hm⟩
      · simpa only [nextExpr, ite_eq_right ht, Expr.eval,
          Reach_succ_of_le q len extra t pos (Nat.le_of_not_gt ht)] using ih.2 q len extra pos

def endpointExpr {n : ℕ} (q : DecoderWire n) :
    Offset n × Offset n × Offset n → Expr (DecodeState n)
  | (len, extra, pos) =>
    if queryAllowed q extra ∧ pos.val = 2 * len.val + 1 then .input (.inr (q, len, extra, pos))
    else .const false

noncomputable def finishExpr {n : ℕ} (q : DecoderWire n) : Expr (DecodeState n) :=
  Expr.disjoin (Finset.univ.toList.map (endpointExpr q))

private theorem finishExpr_eval {n : ℕ} (q : DecoderWire n) (s : DecodeState n → Bool) :
    (finishExpr q).eval s = true ↔
    ∃ len extra : Offset n, queryAllowed q extra ∧
      ∃ pos : Offset n, pos.val = 2 * len.val + 1 ∧ s (.inr (q, len, extra, pos)) = true := by
  simp only [finishExpr, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and, exists_exists_eq_and]
  constructor
  · rintro ⟨⟨len, extra, pos⟩, h⟩
    simp only [endpointExpr] at h
    split at h
    · rename_i hp
      exact ⟨len, extra, hp.1, pos, hp.2, h⟩
    · contradiction
  · rintro ⟨len, extra, hq, pos, hp, h⟩
    exact ⟨⟨len, extra, pos⟩, by simpa [endpointExpr, hq, hp, Expr.eval] using h⟩

/-- Decode every output bit of the literal table from the same input fragment. -/
noncomputable def decoder (n : ℕ) : Frame (Fin n) (DecoderWire n) :=
  (parse n (9 * n)).step finishExpr

/-- Every accepted bit describes the unique program parsed from the input. -/
theorem decoder_eval_iff {n : ℕ} (x : Fin n → Bool) (q : DecoderWire n) :
    (decoder n).eval x q = true ↔ ∃ p, decode (List.ofFn x) = some p ∧ wireHolds p q := by
  simp only [decoder, Frame.step_eval, finishExpr_eval, (parse_eval x (9 * n)).2]
  exact finished_iff x q

private theorem beginExpr_size_le (n : ℕ) (i : DecodeState n) :
    (beginExpr n i).size ≤ 8 * (n + 1) := by
  rcases i with i | ⟨q, len, extra, pos⟩
  · simp only [beginExpr, Expr.size]
    omega
  · simp only [beginExpr]
    split
    · have h := size_matchAt n 0 (header len extra)
      rw [header_length] at h
      have := len.isLt
      have := extra.isLt
      omega
    · simp only [Expr.size]
      omega

private theorem nextExpr_size_le (n t : ℕ) (i : DecodeState n) :
    (nextExpr n t i).size ≤ 200000 * (n + 1) ^ 3 := by
  rcases i with i | ⟨q, len, extra, pos⟩
  · simp only [nextExpr, Expr.size]
    exact Nat.succ_le_of_lt (by positivity)
  · simp only [nextExpr]
    split
    · rw [Expr.size_rename]
      exact rowStep_size_le n extra pos (keepRow q t) (Nat.le_of_lt_succ extra.isLt)
    · simp only [Expr.size]
      exact Nat.succ_le_of_lt (by positivity)

private theorem finishExpr_size_le {n : ℕ} (q : DecoderWire n) :
    (finishExpr q).size ≤ 2 * (n + 1) ^ 3 + 1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [Offset, pow_succ, Nat.mul_assoc, Nat.mul_comm]
  · intro e he
    obtain ⟨⟨len, extra, pos⟩, _, rfl⟩ := List.mem_map.mp he
    simp only [endpointExpr]
    split <;> simp [Expr.size]

private theorem query_count_le (n : ℕ) :
    Fintype.card (DecoderWire n) ≤ 2000 * (n + 1) ^ 2 := by
  rw [decoderWire_card]
  nlinarith [Nat.zero_le (n ^ 2)]

private theorem parse_width_le (n : ℕ) :
    Fintype.card (DecodeState n) ≤ 2001 * (n + 1) ^ 5 := by
  simp only [DecodeState, Offset, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hn : n ≤ (n + 1) ^ 5 := by
    calc n ≤ n + 1 := by omega
         _ ≤ (n + 1) ^ 5 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ (n + 1) ^ 5 + 2000 * (n + 1) ^ 2 * ((n + 1) * ((n + 1) * (n + 1))) := by
      gcongr
      exact query_count_le n
    _ = _ := by ring

/-- The number of gates is polynomial even though the table is part of the input. -/
theorem decoder_size_le (n : ℕ) : (decoder n).size ≤ 6000000000 * (n + 1) ^ 9 := by
  let first := (Frame.initial id).step (beginExpr n)
  have hfirst := Frame.step_size_le (Frame.initial id) (beginExpr n) _ (beginExpr_size_le n)
  have hparse := Frame.steps_size_le first (nextExpr n) (9 * n) _
    (fun t _ => nextExpr_size_le n t)
  have hfinish := Frame.step_size_le (parse n (9 * n)) finishExpr _ finishExpr_size_le
  change (decoder n).size ≤ (first.steps (nextExpr n) (9 * n)).size + _ at hfinish
  rw [Frame.initial_size, Nat.zero_add] at hfirst
  change first.size ≤ _ at hfirst
  have hw := parse_width_le n
  have hq := query_count_le n
  calc
    _ ≤ Fintype.card (DecodeState n) * (8 * (n + 1)) +
        9 * n * (Fintype.card (DecodeState n) * (200000 * (n + 1) ^ 3)) +
        Fintype.card (DecoderWire n) * (2 * (n + 1) ^ 3 + 1) := by omega
    _ ≤ 2001 * (n + 1) ^ 5 * (8 * (n + 1)) +
        9 * (n + 1) * (2001 * (n + 1) ^ 5 * (200000 * (n + 1) ^ 3)) +
        2000 * (n + 1) ^ 2 * (2 * (n + 1) ^ 3 + 1) := by
      gcongr
      omega
    _ ≤ _ := by ring_nf; omega

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineIteration
section
/-!
# Iterating the universal verifier on its bounded tape window

One circuit layer consumes the next choice bit and computes the next configuration.
The decoded table and the input and choice bits remain accessible by wire references
at every layer. After exactly `T` layers the circuit tests validity and the accepting state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineIteration

open UniversalMachine VerifierMachineDecode
open VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

/-- Inputs and choices, decoded table flags, and configuration registers for a radius-`r` window. -/
abbrev Slice (n T r : ℕ) := (Fin n ⊕ Fin T) ⊕ (DecoderWire n ⊕ WindowRegister n r)

theorem card_slice (n T r : ℕ) : Fintype.card (Slice n T r) =
    n + T + (2 + 9 * n * 2 * (n + 2) * 81 + (n + 2 + 2 * ((2 * r + 1) * 3))) := by
  simp [Slice, decoderWire_card, WindowRegister, WindowCell, UniversalMachine.Symbol]

variable {n T r : ℕ} {σ : Type*} [Fintype σ]

def choiceAt (t : ℕ) : Expr (Slice n T r) :=
  if h : t < T then .input (.inl (.inr ⟨t, h⟩)) else .const false

def slotWire (i : Fin (9 * n)) (b : Bool) (k : InstructionKey n) : Expr (Slice n T r) :=
  .input (.inr (.inl (.slot i b k)))

def regWire (j : WindowRegister n r) : Expr (Slice n T r) := .input (.inr (.inr j))

noncomputable def layer (t : ℕ) : Slice n T r → Expr (Slice n T r)
  | .inl i => .input (.inl i)
  | .inr (.inl d) => .input (.inr (.inl d))
  | .inr (.inr j) => registerStepExpr slotWire regWire (choiceAt t) j

/-- Append exactly one Boolean circuit layer per choice bit, in order. -/
noncomputable def simulate (f : Frame σ (Slice n T r)) : Frame σ (Slice n T r) := f.steps layer T

private theorem steps_eval_input (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (i : Fin n ⊕ Fin T) (t : ℕ) : (f.steps layer t).eval input (.inl i) = f.eval input (.inl i) := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [Frame.steps_succ, layer, Expr.eval] using ih

private theorem steps_eval_decoder (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (d : DecoderWire n) (t : ℕ) :
    (f.steps layer t).eval input (.inr (.inl d)) = f.eval input (.inr (.inl d)) := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [Frame.steps_succ, layer, Expr.eval] using ih

/-- All bounded configuration bits after `T` layers encode the run on the supplied choices. -/
theorem simulate_eval_register (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (p : UniversalMachine.Program) (hp : p.extra ≤ n) (c : WindowConfig p.extra r) (w : Fin T → Bool)
    (hslots : ∀ i b k, f.eval input (.inr (.inl (.slot i b k))) = true ↔
      wireHolds p (.slot i b k))
    (hreg : ∀ j, f.eval input (.inr (.inr j)) = registerEncoding c j)
    (hw : ∀ i, f.eval input (.inl (.inr i)) = w i) (j : WindowRegister n r) :
    (simulate f).eval input (.inr (.inr j)) = registerEncoding (windowRun p c (List.ofFn w)) j := by
  have run (t : ℕ) (ht : t ≤ T) (a : WindowRegister n r) :
      (f.steps layer t).eval input (.inr (.inr a)) =
        registerEncoding (windowRun p c ((List.ofFn w).take t)) a := by
    induction t generalizing a with
    | zero => simpa [windowRun] using hreg a
    | succ t ih =>
      have hlt : t < T := ht
      have hlen : t < (List.ofFn w).length := by simpa using hlt
      rw [Frame.steps_succ, Frame.step_eval, List.take_succ_eq_append_getElem hlen]
      simp only [layer, windowRun, List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_ofFn]
      refine registerStepExpr_eval _ _ _ _ p hp _ _ ?_ ?_ ?_ a
      · intro i b k
        simpa only [slotWire, Expr.eval, steps_eval_decoder] using hslots i b k
      · intro i
        exact ih (by omega) i
      · simpa [choiceAt, hlt, Expr.eval, steps_eval_input] using hw ⟨t, hlt⟩
  have hfull : (List.ofFn w).take T = List.ofFn w := List.take_of_length_le (by simp)
  simpa only [simulate, hfull] using run T le_rfl j

def acceptanceBit : Fin (n + 2) := ⟨1, by omega⟩

def outputExpr (_ : Unit) : Expr (Slice n T r) :=
  .and (.input (.inr (.inl .valid))) (.input (.inr (.inr (.inl acceptanceBit))))

/-- Circuit output after executing the entire witness and checking that its table was valid. -/
noncomputable def accept (f : Frame σ (Slice n T r)) : Frame σ Unit := (simulate f).step outputExpr

theorem accept_eval_invalid (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (hv : f.eval input (.inr (.inl .valid)) = false) : (accept f).eval input () = false := by
  simp [accept, outputExpr, Expr.eval, simulate, steps_eval_decoder, hv]

theorem accept_eval_valid (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (p : UniversalMachine.Program) (hp : p.extra ≤ n) (c : WindowConfig p.extra r) (w : Fin T → Bool)
    (hv : f.eval input (.inr (.inl .valid)) = true)
    (hslots : ∀ i b k, f.eval input (.inr (.inl (.slot i b k))) = true ↔
      wireHolds p (.slot i b k))
    (hreg : ∀ j, f.eval input (.inr (.inr j)) = registerEncoding c j)
    (hw : ∀ i, f.eval input (.inl (.inr i)) = w i) :
    (accept f).eval input () = decide ((windowRun p c (List.ofFn w)).state.val = 1) := by
  have hv' : (simulate f).eval input (.inr (.inl .valid)) = true :=
    (steps_eval_decoder f input .valid T).trans hv
  simp only [accept, Frame.step_eval, outputExpr, Expr.eval, hv', Bool.true_and]
  exact simulate_eval_register f input p hp c w hslots hreg hw (.inl acceptanceBit)

private theorem layer_size_le (t : ℕ) (a : Slice n T r) :
    (layer t a).size ≤ 1000000 * (n + 2) ^ 2 := by
  rcases a with i | d | j
  · change 1 ≤ 1000000 * (n + 2) ^ 2
    exact Nat.succ_le_of_lt (by positivity)
  · change 1 ≤ 1000000 * (n + 2) ^ 2
    exact Nat.succ_le_of_lt (by positivity)
  · have hc : (choiceAt (n := n) (T := T) (r := r) t).size ≤ 1 := by
      unfold choiceAt
      split <;> rfl
    have h := registerStepExpr_size_le slotWire regWire (choiceAt (T := T) t) 1
      (fun _ _ _ => le_rfl) (fun _ => le_rfl) hc j
    calc
      (layer t (.inr (.inr j))).size ≤ _ := h
      _ = _ := by ring

/-- The simulation has a fixed width, and the output test uses three more circuit nodes. -/
theorem accept_size_le (f : Frame σ (Slice n T r)) :
    (accept f).size ≤ f.size + T * (Fintype.card (Slice n T r) * (1000000 * (n + 2) ^ 2)) + 3 := by
  have hs := Frame.steps_size_le f layer T (1000000 * (n + 2) ^ 2)
    (fun t _ a => layer_size_le t a)
  have ho := Frame.step_size_le (simulate f) outputExpr 3 (fun _ => le_rfl)
  simp only [Fintype.card_unit, Nat.one_mul] at ho
  exact ho.trans (Nat.add_le_add_right hs 3)

end VerifierMachineIteration

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineSplice
section
/-!
# Substitution of compiled Boolean networks

Feeding all outputs of one circuit block into another takes the disjoint union of their
gate lists. Wires of the second block either select an output of the first block or
reference a gate in the appended list. This allows a verifier to use a compiled subroutine
more than once while sharing intermediate wires within each invocation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierNetwork

open BinPackingGames.Foundations.Complexity.CookLevin

def renameGate (wire : ℕ → ℕ) : Gate → Gate
  | .const b => .const b
  | .not i => .not (wire i)
  | .and i j => .and (wire i) (wire j)
  | .or i j => .or (wire i) (wire j)

private theorem renameGate_eval (wire : ℕ → ℕ) (g : Gate) (A : ℕ → Bool) :
    (renameGate wire g).eval A = g.eval (A ∘ wire) := by
  cases g <;> rfl

private theorem renameGate_bounded (wire : ℕ → ℕ) (g : Gate) {a b : ℕ}
    (h : g.Bounded a) (hw : ∀ j < a, wire j < b) : (renameGate wire g).Bounded b := by
  cases g with
  | const => trivial
  | not i => exact hw i h
  | and i j => exact ⟨hw i h.1, hw j h.2⟩
  | or i j => exact ⟨hw i h.1, hw j h.2⟩

def relocate {p n : ℕ} (g : CircuitBatch.Frame p n) (j : ℕ) : ℕ :=
  if h : j < n then g.wires ⟨j, h⟩ else p + g.fragment.gates.length + (j - n)

theorem relocate_lt {p n : ℕ} (g : CircuitBatch.Frame p n) {i j : ℕ}
    (hj : j < n + i) : relocate g j < p + g.fragment.gates.length + i := by
  unfold relocate
  split
  · next h => exact lt_of_lt_of_le (g.wires ⟨j, h⟩).isLt (Nat.le_add_right _ _)
  · omega

theorem relocate_ordered {p n : ℕ} (g : CircuitBatch.Frame p n)
    (f : CircuitBatch.Fragment n) :
    Ordered (p + g.fragment.gates.length) (f.gates.map (renameGate (relocate g))) := by
  intro i hi
  have hi' : i < f.gates.length := by simpa using hi
  rw [List.getElem_map]
  exact renameGate_bounded _ _ (f.ordered i hi') (fun _ hj => relocate_lt g hj)

def spliceCore {p n m : ℕ} (f : CircuitBatch.Frame n m)
    (g : CircuitBatch.Frame p n) : CircuitBatch.Frame p m where
  fragment := g.fragment.append (f.fragment.gates.map (renameGate (relocate g)))
    (relocate_ordered g f.fragment)
  wires := fun i => ⟨relocate g (f.wires i), by
    simpa [CircuitBatch.Fragment.append, Nat.add_assoc] using relocate_lt g (f.wires i).isLt⟩

theorem spliceCore_eval {p n m : ℕ} (f : CircuitBatch.Frame n m)
    (g : CircuitBatch.Frame p n) (x : Fin p → Bool) (i : Fin m) :
    (spliceCore f g).eval x i = f.eval (g.eval x) i := by
  let A := (spliceCore f g).fragment.evalWires x
  let gs := f.fragment.gates.map (renameGate (relocate g))
  have hc : Consistent (p + g.fragment.gates.length) gs A :=
    ((consistent_append p g.fragment.gates gs A).mp
      ((spliceCore f g).fragment.evalWires_consistent x)).2
  have hf : Consistent n f.fragment.gates (A ∘ relocate g) := by
    intro k hk
    have h := hc k (by simpa [gs] using hk)
    simp only [gs, List.getElem_map, renameGate_eval] at h
    simpa [Function.comp_apply, relocate] using h
  have hx : ∀ j < n, inputEnv (g.eval x) j = (A ∘ relocate g) j := by
    intro j hj
    simp only [inputEnv, dite_eq_left hj, Function.comp_apply, relocate]
    exact (g.fragment.evalWires_append_old gs (relocate_ordered g f.fragment) x
      (g.wires ⟨j, hj⟩) (g.wires ⟨j, hj⟩).isLt).symm
  exact (run_unique n f.fragment.gates _ _ f.fragment.ordered hf hx _ (f.wires i).isLt).symm

namespace Frame

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

/-- Substitute a compiled network for the free inputs of another. -/
def subst (f : Frame σ τ) (g : Frame ρ σ) : Frame ρ τ :=
  ⟨spliceCore f.core g.core⟩

@[simp] theorem subst_size (f : Frame σ τ) (g : Frame ρ σ) :
    (f.subst g).size = g.size + f.size := by
  simp [subst, size, spliceCore, CircuitBatch.Fragment.append]

@[simp] theorem subst_eval (f : Frame σ τ) (g : Frame ρ σ) (x : ρ → Bool) (i : τ) :
    (f.subst g).eval x i = f.eval (g.eval x) i := by
  simp [subst, eval, spliceCore_eval, Function.comp_def]

end Frame
end VerifierNetwork

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.OracleCNFExpr
section
/-! # Boolean expressions for the coefficient oracle's CNF

Each clause becomes a disjunction of its signed input flags. Negating the
disjunction of failed clauses enforces their conjunction, including the empty
formula and formulas containing empty clauses.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace OracleCNFExpr

open HardnessCNF
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {W : Type*} {k : ℕ}

def lit (wire : Fin k → W) (l : Literal k) : Expr W :=
  if l.2 then .input (wire l.1) else .not (.input (wire l.1))

def clause (wire : Fin k → W) (c : List (Literal k)) : Expr W :=
  Expr.disjoin (c.map (lit wire))

/-- Expression testing the CNF on the indicated wires of a larger Boolean frame. -/
def formula (wire : Fin k → W) (φ : CNF k) : VerifierNetwork.Expr W :=
  .not (Expr.disjoin (φ.map (fun c => .not (clause wire c))))

private theorem eval_lit (wire : Fin k → W) (x : W → Bool) (l : Literal k) :
    (lit wire l).eval x = true ↔ x (wire l.1) = l.2 := by
  rcases l with ⟨i, b⟩
  cases b <;> simp [lit, Expr.eval]

private theorem eval_clause (wire : Fin k → W) (x : W → Bool) (c : List (Literal k)) :
    (clause wire c).eval x = true ↔ ∃ l ∈ c, x (wire l.1) = l.2 := by
  rw [clause, Expr.eval_disjoin_true]
  constructor
  · rintro ⟨e, he, hv⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
    exact ⟨l, hl, (eval_lit wire x l).mp hv⟩
  · rintro ⟨l, hl, hv⟩
    exact ⟨lit wire l, List.mem_map.mpr ⟨l, hl, rfl⟩, (eval_lit wire x l).mpr hv⟩

private theorem eval_not_true (x : W → Bool) (e : Expr W) :
    (Expr.not e).eval x = true ↔ ¬ e.eval x = true := by
  cases h : e.eval x <;> simp [Expr.eval, h]

theorem formula_eval_iff (wire : Fin k → W) (φ : CNF k) (x : W → Bool) :
    (formula wire φ).eval x = true ↔ Satisfies φ (x ∘ wire) := by
  simp [formula, eval_not_true, Expr.eval_disjoin_true, eval_clause, Satisfies]

private theorem clause_size_le (wire : Fin k → W) (c : List (Literal k)) :
    (clause wire c).size ≤ 3 * c.length + 1 := by
  have h := Expr.size_disjoin_le (c.map (lit wire)) 2 (by
    rintro e he
    obtain ⟨⟨i,b⟩, _, rfl⟩ := List.mem_map.mp he
    cases b <;> simp [lit, Expr.size])
  simpa [clause, Nat.mul_comm] using h

/-- The expression has linear size in the number of literals and clauses. -/
theorem formula_size_le (wire : Fin k → W) (φ : CNF k) :
    (formula wire φ).size ≤ 3 * literalCount φ + 3 * φ.length + 2 := by
  induction φ with
  | nil => simp [formula, Expr.disjoin, Expr.size, literalCount]
  | cons c φ ih =>
    have h := clause_size_le wire c
    simp only [formula, List.map_cons, Expr.disjoin, Expr.size, literalCount, List.sum_cons,
      List.length_cons] at ih ⊢
    omega

end OracleCNFExpr

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.OracleBinaryTarget
section
/-!
# Comparing a queried exponent against a count register

One static Boolean expression per possible count compares the query's binary
digits with the fixed count. Values exceeding the number of available flags
therefore produce a zero target row and are rejected by the row-count circuit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace OracleBinaryTarget

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {V : Type*} {w : ℕ}

def mismatch (wire : Fin w → V) (j : ℕ) (i : Fin w) : Expr V :=
  if j.testBit i.val then .not (.input (wire i)) else .input (wire i)

/-- Boolean equality test between the wired binary word and the natural-number target,
returning false when the target exceeds the word's range. -/
def expr (wire : Fin w → V) (j : ℕ) : Expr V :=
  if j < 2 ^ w then .not (Expr.disjoin ((List.finRange w).map (mismatch wire j)))
  else .const false

private theorem mismatch_eval (wire : Fin w → V) (j : ℕ) (i : Fin w) (x : V → Bool) :
    (mismatch wire j i).eval x = true ↔ x (wire i) ≠ j.testBit i.val := by
  cases h : j.testBit i.val <;> cases h' : x (wire i) <;> simp [mismatch, Expr.eval, h, h']

theorem expr_eval (wire : Fin w → V) (j z : ℕ) (hz : z < 2 ^ w) (x : V → Bool)
    (hx : ∀ i, x (wire i) = z.testBit i.val) : (expr wire j).eval x = decide (z = j) := by
  apply Bool.eq_iff_iff.mpr
  by_cases hj : j < 2 ^ w
  · simp only [expr, hj, ite_true, Expr.eval, Bool.not_eq_true', decide_eq_true_eq]
    rw [Bool.eq_false_iff]
    simp only [ne_eq, Expr.eval_disjoin_true, List.mem_map, List.mem_finRange, true_and,
      exists_exists_eq_and, mismatch_eval, not_exists, not_not, hx]
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq
      intro t
      by_cases ht : t < w
      · exact h ⟨t, ht⟩
      · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt ht)
        rw [Nat.testBit_eq_false_of_lt (hz.trans_le hp), Nat.testBit_eq_false_of_lt (hj.trans_le hp)]
    · rintro rfl
      exact fun _ ↦ rfl
  · have hne : z ≠ j := by omega
    simp [expr, hj, hne, Expr.eval]

theorem expr_size_le (wire : Fin w → V) (j : ℕ) : (expr wire j).size ≤ w * 3 + 2 := by
  unfold expr
  split
  · have h := Expr.size_disjoin_le ((List.finRange w).map (mismatch wire j)) 2 (by
      intro e he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      unfold mismatch
      split <;> simp [Expr.size])
    simp only [List.length_map, List.length_finRange] at h
    change _ + 1 ≤ _
    omega
  · change 1 ≤ _
    omega

end OracleBinaryTarget

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachine
section
/-!
# Boolean circuits for the coefficient verifier

The input consists of the word and one choice bit per clock tick. The first circuit
decodes the transition table from the word. The next layer initializes the tape windows,
and the simulation applies one transition per choice bit. This gives a polynomial-size
Boolean verifier for the coefficients in equation (1.1).
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachine

open UniversalMachine VerifierMachineDecode VerifierMachineIteration VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size)

abbrev Inputs (n T : ℕ) := Fin n ⊕ Fin T
abbrev Decoded (n T : ℕ) := Inputs n T ⊕ DecoderWire n

noncomputable def parseInputs (n T : ℕ) : Frame (Inputs n T) (Decoded n T) :=
  ((decoder n).subst (Frame.initial Sum.inl)).withInput

def initExpr (n T : ℕ) : Slice n T T → Expr (Decoded n T)
  | .inl i => .input (.inl i)
  | .inr (.inl d) => .input (.inr d)
  | .inr (.inr j) => initialRegisterExpr (fun i => .inl (.inl i)) (.inr .empty) j

noncomputable def initialFrame (n T : ℕ) : Frame (Inputs n T) (Slice n T T) :=
  (parseInputs n T).step (initExpr n T)

private theorem wordInputs_eval {n T : ℕ} (x : Fin n → Bool) (w : Fin T → Bool) :
    (Frame.initial Sum.inl : Frame (Inputs n T) (Fin n)).eval (Sum.elim x w) = x := by
  funext i
  simp

private theorem initialize_decoder {n T : ℕ} (x : Fin n → Bool) (w : Fin T → Bool)
    (d : DecoderWire n) :
    (initialFrame n T).eval (Sum.elim x w) (.inr (.inl d)) = (decoder n).eval x d := by
  simp [initialFrame, initExpr, Expr.eval, parseInputs, wordInputs_eval]

private theorem initialize_size_le (n T : ℕ) :
    (initialFrame n T).size ≤ (decoder n).size + Fintype.card (Slice n T T) * 2 := by
  have h := Frame.step_size_le (parseInputs n T) (initExpr n T) 2 (by
    rintro (i | d | j)
    · exact Nat.le_succ _
    · exact Nat.le_succ _
    · dsimp only [initExpr]
      exact initialRegisterExpr_size_le _ _ j)
  simpa [initialFrame, parseInputs] using h

/-- The final Boolean circuit checks that the literal program is valid and that its
canonical path choices end in acceptance after the universal clock. -/
noncomputable def verifierFrame (n : ℕ) : Frame (Inputs n (n ^ clockExponent)) Unit :=
  accept (initialFrame n (n ^ clockExponent))

theorem verifierFrame_eval {n : ℕ} (x : Fin n → Bool)
    (w : Fin (n ^ clockExponent) → Bool) :
    (verifierFrame n).eval (Sum.elim x w) () = verifiesInput x w := by
  let T := n ^ clockExponent
  unfold verifierFrame
  simp only [verifiesInput]
  cases hd : decode (List.ofFn x) with
  | none =>
    apply accept_eval_invalid
    rw [initialize_decoder, Bool.eq_false_iff]
    simp [decoder_eval_iff, hd]
  | some p =>
    have hv (q : DecoderWire n) : (decoder n).eval x q = true ↔ wireHolds p q := by
      simp [decoder_eval_iff, hd]
    have hp : p.extra ≤ n := by simpa using decoded_extra_le_length hd
    rw [accept_eval_valid (initialFrame n T) (Sum.elim x w) p hp (windowInitial p T x) w]
    · exact windowRun_acceptsChoices p T T le_rfl x w
    · rw [initialize_decoder, hv]
      trivial
    · intro i b k
      rw [initialize_decoder, hv]
    · intro j
      rw [initialFrame, Frame.step_eval]
      dsimp only [initExpr]
      apply initialRegisterExpr_eval _ _ _ x p
      · intro i
        simp [parseInputs]
      · simp only [parseInputs, Frame.withInput_eval_inr, Frame.subst_eval, wordInputs_eval]
        exact Bool.eq_iff_iff.mpr (by simpa [wireHolds] using hv .empty)
    · intro i
      simp [initialFrame, initExpr, Expr.eval, parseInputs]

/-- Size of the compiled verifier, counting binary AND and unary NOT gates. -/
noncomputable def verifierSize (n : ℕ) := (verifierFrame n).circuitSize ()

/-- The single-output Boolean circuit on the input bits and its canonical path-choice bits. -/
noncomputable def verifierCircuit (n : ℕ) :
    BooleanTranscript.Circuit (Fin n ⊕ Fin (n ^ clockExponent)) (verifierSize n) :=
  (verifierFrame n).circuit ()

theorem verifierCircuit_eval {n : ℕ} (x : Fin n → Bool)
    (w : Fin (n ^ clockExponent) → Bool) :
    (verifierCircuit n).eval (Sum.elim x w) = verifiesInput x w :=
  (Frame.circuit_eval ..).trans (verifierFrame_eval x w)

theorem verifierFrame_polynomiallyBounded : PolynomiallyBounded (fun n => (verifierFrame n).size) := by
  let t (n : ℕ) := n ^ clockExponent
  have ht : PolynomiallyBounded t := PolynomiallyBounded.id.pow _
  have h₂ : PolynomiallyBounded (fun n => n + 2) := PolynomiallyBounded.id.add (.const 2)
  have hcard : PolynomiallyBounded (fun n => Fintype.card (Slice n (t n) (t n))) := by
    simp only [card_slice]
    have table := (PolynomiallyBounded.const 2).add
      (((((PolynomiallyBounded.const 9).mul .id).mul (.const 2)).mul h₂).mul (.const 81))
    have cells := ((PolynomiallyBounded.const 2).mul ht).add (.const 1)
    have tapes := (PolynomiallyBounded.const 2).mul (cells.mul (.const 3))
    exact (PolynomiallyBounded.id.add ht).add (table.add (h₂.add tapes))
  have hdecode := (PolynomiallyBounded.const 6000000000).mul (PolynomiallyBounded.succ.pow 9)
  have hinit : PolynomiallyBounded (fun n => (initialFrame n (t n)).size) :=
    (hdecode.add (hcard.mul (.const 2))).of_le (fun n => (initialize_size_le n (t n)).trans
      (Nat.add_le_add_right (decoder_size_le n) _))
  have hstep := (PolynomiallyBounded.const 1000000).mul (h₂.pow 2)
  exact
    ((hinit.add (ht.mul (hcard.mul hstep))).add (.const 3)).of_le
      (fun n => accept_size_le (initialFrame n (t n)))

theorem verifierSize_polynomiallyBounded : PolynomiallyBounded verifierSize :=
  ((PolynomiallyBounded.const 4).mul verifierFrame_polynomiallyBounded).of_le
    (fun n => (verifierFrame n).circuitSize_le ())

end VerifierMachine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.UniversalCountAdvice
section
/-!
# The circuit advice for the integer coefficient of the paired family

The same advice program verifies every input and candidate path of a given
length. It simulates the decoded machine on the full input, including its own
prefix, using the canonical zero-padded choices. The deterministic enumeration
thus computes the integer coefficient before reduction into any field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalCountStack

open RAMTape TapeWord VerifierMachine

/-- The gate instructions for checking a canonical path of the universal machine on an input of
length n, shared by every input and candidate path of that length. -/
noncomputable def verifierProgram (n : ℕ) := AdviceCircuit.compile (verifierCircuit n)

theorem verifierProgram_run {n : ℕ} (x : Fin n → Bool) (bits : Fin (n^clockExponent) → Bool) :
    ∃ tail, AdviceCircuit.run (verifierProgram n) (AdviceCircuit.inputs x bits) =
      some (verifiesInput x bits :: tail) := by
  simpa only [verifierProgram, verifierCircuit_eval] using
    AdviceCircuit.compile_run (verifierCircuit n) x bits

theorem verifierProgram_advice_polynomial :
    PolynomiallyBounded (fun n => (AdviceCircuit.encode (verifierProgram n)).length) := by
  have hs := verifierSize_polynomiallyBounded
  have hsum := (((hs.add .id).add (PolynomiallyBounded.id.pow clockExponent)).add (.const 2))
  exact ((hs.add (.const 2)).mul (((PolynomiallyBounded.const 2).mul hsum).add (.const 3))).of_le
    (fun n => AdviceCircuit.compile_size (verifierCircuit n))

/-- The raw integer count fits even when every path branches and accepts. -/
theorem acceptingCount_le {n : ℕ} (x : Fin n → Bool) : acceptingCount x ≤ 2^(n^clockExponent) := by
  rw [acceptingCount_eq_card_witnesses]
  simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset (Fin (n^clockExponent) → Bool)))

/-- Reading the final stack as a natural number retains the entire path count. -/
theorem count_digits_value {n : ℕ} (x : Fin n → Bool) :
    value (digits (n^clockExponent + 1) (acceptingCount x)) = acceptingCount x := by
  rw [value_digits, Nat.mod_eq_of_lt]
  have := acceptingCount_le x
  rw [pow_succ]
  have : 0 < 2^(n^clockExponent) := pow_pos (by decide) _
  omega

end UniversalCountStack

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.UniversalCountQuery
section
/-!
# Executable coefficient queries for the universal path-count family

The coefficient query uses one fixed finite bit-stack control for all lengths.
Its only circuit-specific input is the unary-addressed gate stream. The final
binary count includes all and only accepting canonical choices. Both its width
and the maximum height of every intermediate stack are polynomial in the
length for the concrete coefficient verifier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalCountStack

open RAMTape VerifierMachine
open AdviceCountAdapter (AuxPort verify)

/-- A fixed stack routine that enumerates all witnesses of the advised Boolean circuit and
returns their accepting count in binary. -/
abbrev countCircuit := enumerate verify.body

variable {u w g : ℕ}

/-- Instruction budget per candidate witness, including the ripple counters. -/
def perChoice (c : BooleanTranscript.Circuit (Fin u ⊕ Fin w) g) : ℕ :=
  32 * ((AdviceCircuit.encode (AdviceCircuit.compile c)).length + (AdviceCircuit.compile c).length +
    u + w + 1) + 8*w + 9

/-- Space per stack, measured at every instruction of the full count. -/
def stackLimit (c : BooleanTranscript.Circuit (Fin u ⊕ Fin w) g) : ℕ :=
  max (max u (AdviceCircuit.encode (AdviceCircuit.compile c)).length) (w+1) + perChoice c

/-- Install the advice and query, leaving the verifier's work ports empty. -/
def scalarInputs (c : BooleanTranscript.Circuit (Fin u ⊕ Fin w) g) (x : Fin u → Bool) : Stacks AuxPort :=
  AdviceCountAdapter.inputs (List.ofFn x) (AdviceCircuit.encode (AdviceCircuit.compile c))

/-- One uniform machine counts satisfying witnesses of any topologically ordered
Boolean circuit supplied on its advice port. Its control and number of stacks
are independent of all circuit parameters. -/
theorem countCircuit_runs (c : BooleanTranscript.Circuit (Fin u ⊕ Fin w) g) (x : Fin u → Bool) :
    ∃ t ≤ 2^w * perChoice c, SpaceRun countCircuit.standalone (stackLimit c) t
      (some countCircuit.entry) (bank (scalarInputs c x) (digits w 0) (digits (w+1) 0) [] []) none
      (bank (scalarInputs c x) (digits w 0) (digits (w+1) (∑ bits, (c.eval (Sum.elim x bits)).toNat)) [] []) := by
  let p := AdviceCircuit.compile c
  let a := AdviceCircuit.encode p
  let B := 32 * (a.length + p.length + u + w + 1)
  apply enumerate_runs (B := B) (A := max u a.length)
  · intro k
    cases k with
    | query => change (List.ofFn x).length ≤ max u a.length; simp
    | advice => exact le_max_right ..
    | vmStream | vmValues | vmScratch | vmResult | copyTmp => exact Nat.zero_le _
  · intro bits count _
    obtain ⟨tail, h⟩ := AdviceCircuit.compile_run c x bits
    obtain ⟨t, ht, hr⟩ := AdviceCountAdapter.verify_runs p (List.ofFn x) (List.ofFn bits) count h
    exact ⟨t, by simpa only [B, a, List.length_ofFn] using ht, hr⟩

private theorem sum_verifier_eval {n : ℕ} (x : Fin n → Bool) :
    (∑ bits, ((verifierCircuit n).eval (Sum.elim x bits)).toNat) = acceptingCount x := by
  have h := acceptingCount_eq_sum_witnesses (R := ℕ) x
  simp only [Nat.cast_id] at h
  rw [h]
  refine Finset.sum_congr rfl fun bits _ => ?_
  rw [verifierCircuit_eval]
  cases verifiesInput x bits <;> rfl

/-- The §8.1 constant-term oracle for the polynomial family (1.1), including
malformed input prefixes and early accepting halts. No interpreter assumptions
are required. The exact integer output is read by `count_digits_value`. -/
theorem coefficient_query_runs {n : ℕ} (x : Fin n → Bool) :
    ∃ t ≤ 2^(n^clockExponent) * perChoice (verifierCircuit n),
      SpaceRun countCircuit.standalone (stackLimit (verifierCircuit n)) t (some countCircuit.entry)
        (bank (scalarInputs (verifierCircuit n) x) (digits (n^clockExponent) 0)
          (digits (n^clockExponent+1) 0) [] []) none
        (bank (scalarInputs (verifierCircuit n) x) (digits (n^clockExponent) 0)
          (digits (n^clockExponent+1) (acceptingCount x)) [] []) := by
  simpa only [sum_verifier_eval] using countCircuit_runs (verifierCircuit n) x

private theorem perChoice_polynomial :
    PolynomiallyBounded (fun n => perChoice (verifierCircuit n)) := by
  have hsize := verifierProgram_advice_polynomial
  have ht := PolynomiallyBounded.id.pow clockExponent
  have hp := verifierSize_polynomiallyBounded.add (.const 2)
  simp only [perChoice, AdviceCircuit.compile_length]
  exact (((PolynomiallyBounded.const 32).mul
    ((((hsize.add hp).add .id).add ht).add (.const 1))).add ((PolynomiallyBounded.const 8).mul ht)).add (.const 9)

/-- The entire physical bit-stack bank uses polynomial space, since the
program has a fixed finite number of ports. -/
theorem coefficient_query_space :
    PolynomiallyBounded (fun n => stackLimit (verifierCircuit n)) := by
  have ht := PolynomiallyBounded.id.pow clockExponent
  have hsize := verifierProgram_advice_polynomial
  refine ((((PolynomiallyBounded.id.add hsize).add (ht.add (.const 1))).add perChoice_polynomial)).of_le ?_
  intro n
  dsimp only [stackLimit, verifierProgram]
  omega

/-- A single polynomial exponent bounds the entire running time over all query words. -/
theorem coefficient_query_time : ∃ e : ℕ → ℕ, PolynomiallyBounded e ∧ ∀ n,
    2^(n^clockExponent) * perChoice (verifierCircuit n) ≤ 2^(e n) := by
  refine ⟨_, (PolynomiallyBounded.id.pow clockExponent).add perChoice_polynomial, fun n => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.lt_pow_self (by decide : 1 < 2)).le

end UniversalCountStack

end VPVNP
end Computability
end OAI
end
end
end
