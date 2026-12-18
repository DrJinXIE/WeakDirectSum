module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import OAI.Compact.P013
public import OAI.Grouped.G003
public import OAI.Compact.P024
public import OAI.Compact.P007
public import OAI.Compact.P017
public import OAI.Grouped.G005
public import OAI.Fused.B0159x0
public import OAI.Compact.P015
public import OAI.Compact.P002
public import OAI.Fused.B0021
public import OAI.Fused.B0022
public import OAI.Compact.P004
public import OAI.Compact.P025
public import OAI.Grouped.G002
public import OAI.Grouped.G004
public import OAI.Grouped.G006
public import Mathlib.Tactic.FinCases
public import OAI.Fused.B0076x4
public import Mathlib.Data.Sym.Card

@[expose] public section

-- ORIGINAL MODULE OAI.Fused.B0196
section


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputParameters
section
/-!
# Preparing the physical reader's field lengths

Copy the unary input length before computing the address width and the live
bucket on separate passes. The incident width calculation reads both results,
after which the bucket tally can be erased. The raw input and the reader's data
fields are carried through every pass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputParameters

/-- Work ports for the saved length, unary bucket, and the separate bucket and incident-width
computations. -/
inductive Work (K L : Type) where
  | lengthCopy | bucket | bucketWork (k : K) | widthWork (l : L)
  deriving DecidableEq, Fintype

abbrev Registers (K L : Type) := InputPort ⊕ Work K L
abbrev ones (k : ℕ) := List.replicate k true

variable {K L : Type} [DecidableEq K] [DecidableEq L]

def frame (base : Stacks InputPort) (size copy address bucket incident : ℕ) :
    Stacks (Registers K L)
  | .inl .size => ones size
  | .inl .addressCount => ones address
  | .inl .incidentCount => ones incident
  | .inl .tmp => []
  | .inl i => base i
  | .inr .lengthCopy => ones copy
  | .inr .bucket => ones bucket
  | .inr (.bucketWork _) | .inr (.widthWork _) => []

def copyPort : CeilLog.Port → Registers K L
  | .src => .inl .size
  | .tmp => .inl .tmp
  | .out => .inr .lengthCopy

def addressPort : CeilLog.Port → Registers K L
  | .src => .inr .lengthCopy
  | .tmp => .inl .tmp
  | .out => .inl .addressCount

def copyLength : FiniteRoutine (Registers K L) :=
  (FiniteRoutine.ofRoutine (Tally.copyAdd CeilLog.Port.src .out .tmp)).onPorts copyPort

def addressWidth (B : ℕ) : FiniteRoutine (Registers K L) :=
  FiniteRoutine.ofStackCode (CeilLog.code B) addressPort .scan (· == .done)

private theorem copy_run (base : Stacks InputPort) (n : ℕ) :
    (copyLength (K := K) (L := L)).Runs (5*n+2) (frame base n 0 0 0 0) (frame base n n 0 0 0) := by
  let s : Tally.State CeilLog.Port := fun i => if i = .src then n else 0
  have run := Tally.copyAdd_runs CeilLog.Port.src .out .tmp (by decide) (by decide) (by decide) s rfl
  apply FiniteRoutine.runs_onPorts_framed _ (by intro a b h; cases a <;> cases b <;> simp_all [copyPort]) run
  · intro i; cases i <;> rfl
  · intro i; cases i <;> simp [frame, copyPort, Tally.encode, s, Function.update]
  · rintro (i | u) h
    · cases i <;> rfl
    · cases u <;> first | rfl | exact (h .out rfl).elim

private theorem address_run (B n : ℕ) (base : Stacks InputPort) :
    (addressWidth (K := K) (L := L) B).Runs (CeilLog.cost B n)
      (frame base n n 0 0 0) (frame base n 0 (B * Nat.clog 2 n) 0 0) := by
  apply FiniteRoutine.runs_ofStackCode_framed
    (by intro a b h; cases a <;> cases b <;> simp_all [addressPort])
    rfl rfl (fun z hz => by simp only [beq_iff_eq] at hz; subst z; rfl) (CeilLog.runs B n [])
  · intro i; cases i <;> rfl
  · intro i; cases i <;> simp [frame, CeilLog.store, addressPort]
  · rintro (i | u) h
    · cases i <;> first | rfl | exact (h .out rfl).elim
    · cases u <;> first | rfl | exact (h .src rfl).elim

def clearCode : StackCode Unit Bool
  | false => .pop () (fun b => b.isNone)
  | true => .halt true

def clearBucket : FiniteRoutine (Registers K L) :=
  FiniteRoutine.ofStackCode clearCode (fun _ => .inr .bucket) false id

private theorem clear_run (base : Stacks InputPort) (d H width : ℕ) :
    (clearBucket (K := K) (L := L)).Runs (H+1) (frame base 0 0 d H width) (frame base 0 0 d 0 width) := by
  have hh (h : ℕ) : StackRuns clearCode (h+1) false (fun _ => ones h) true (fun _ => []) := by
    induction h with
    | zero => exact .cons (.pop rfl) (.nil ..)
    | succ h ih =>
      refine .cons (.pop rfl) ?_
      convert ih using 1
      · simp [ones, List.replicate_succ]
      · funext j; cases j; simp [ones, List.replicate_succ]
  apply FiniteRoutine.runs_ofStackCode_framed (fun _ _ _ => Subsingleton.elim ..) rfl rfl
    (by intro z hz; cases z <;> simp_all [clearCode]) (hh H)
  · intro i; cases i; rfl
  · intro i; cases i; rfl
  · rintro (i | u) h
    · cases i <;> rfl
    · cases u <;> first | rfl | exact (h () rfl).elim

def bucketPort : InputBucketFromSize.Port → Registers InputBucketFromSize.Port L
  | .size => .inl .size
  | .bucket => .inr .bucket
  | r => .inr (.bucketWork r)

def computeBucket (p q : ℕ) (hq : 0 < q) :
    FiniteRoutine (Registers InputBucketFromSize.Port L) :=
  (InputBucketFromSize.routine p q hq).onPorts bucketPort

private theorem computeBucket_run (base : Stacks InputPort) (d p q n : ℕ)
    (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n) :
    ∃ t ≤ InputBucketFromSize.clockCoefficient p q * (n+1)^2,
      (computeBucket (L := L) p q hq).Runs t (frame base n 0 d 0 0)
        (frame base 0 0 d (2^BurstRAM.roundedUp p q n) 0) := by
  obtain ⟨t, ht, run⟩ := InputBucketFromSize.runs p q n hq hpq hn
  refine ⟨t, ht, ?_⟩
  apply FiniteRoutine.runs_onPorts_framed _ (by intro a b h; cases a <;> cases b <;> simp_all [bucketPort]) run
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i | u) h
    · cases i <;> first | rfl | exact (h .size rfl).elim
    · cases u <;> first | rfl | exact (h .bucket rfl).elim

/-- Scratch bank for preparing the physical input fields with the bucket and width subroutines. -/
abbrev Scratch := Work InputBucketFromSize.Port InputWidth.Port

def widthPort : InputWidth.Port → InputPort ⊕ Scratch
  | .address => .inl .addressCount
  | .bucket => .inr .bucket
  | .incident => .inl .incidentCount
  | r => .inr (.widthWork r)

def incidentWidth : FiniteRoutine (InputPort ⊕ Scratch) :=
  (FiniteRoutine.ofRoutine InputWidth.program.code).onPorts widthPort

private theorem incident_run (base : Stacks InputPort) (d H : ℕ) :
    incidentWidth.Runs (InputWidth.program.work (InputWidth.initial d H))
      (frame base 0 0 d H 0) (frame base 0 0 d H (RAMLayout.width d H ((d+10)^4))) := by
  apply FiniteRoutine.runs_onPorts_framed _ (by intro a b h; cases a <;> cases b <;> simp_all [widthPort])
    (InputWidth.runs d H)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i | u) h
    · cases i <;> first | rfl | exact (h .incident rfl).elim
    · cases u <;> rfl

/-- The only length-dependent data are on stacks. The finite control depends
on the fixed address multiplier and rational exponent. -/
def routineKeep (B p q : ℕ) (hq : 0 < q) : FiniteRoutine (InputPort ⊕ Scratch) :=
  ((copyLength.followedBy (addressWidth B)).followedBy (computeBucket p q hq)).followedBy incidentWidth

/-- A parser-only run erases the bucket tally after preparing the two lengths. -/
def routine (B p q : ℕ) (hq : 0 < q) : FiniteRoutine (InputPort ⊕ Scratch) :=
  (routineKeep B p q hq).followedBy clearBucket

/-- The parameter stage preserves all reader stacks outside its working registers. -/
def readerFrame (base : Stacks InputPort) (size copy d H width : ℕ) : Stacks (InputPort ⊕ Scratch) :=
  frame base size copy d H width

/-- Parser stacks with their literal input and the unary counters. -/
def bank (raw : List Bool) (size copy d H width : ℕ) : Stacks (InputPort ⊕ Scratch) :=
  readerFrame (InputReader.prepared raw 0 0 []) size copy d H width

theorem bank_inl (raw : List Bool) (size copy d H width : ℕ) (i : InputPort) :
    bank raw size copy d H width (.inl i) =
      InputReader.prepared raw d width (List.replicate size true) i := by cases i <;> rfl

@[simp] theorem bank_bucket (raw : List Bool) (size copy d H width : ℕ) :
    bank raw size copy d H width (.inr .bucket) = List.replicate H true := rfl

theorem bank_inr_other (raw : List Bool) (size d H width : ℕ) (i : Scratch) (hi : i ≠ .bucket) :
    bank raw size 0 d H width (.inr i) = [] := by cases i <;> first | rfl | contradiction

theorem bank_inr_empty (raw : List Bool) (size d width : ℕ) (i : Scratch) :
    bank raw size 0 d 0 width (.inr i) = [] := by cases i <;> rfl

/-- Sum of instruction bounds for the five passes. -/
def prepBudget (B p q n : ℕ) : ℕ :=
  let d := B * Nat.clog 2 n
  let H := 2^BurstRAM.roundedUp p q n
  5*n+2 + CeilLog.cost B n + InputBucketFromSize.clockCoefficient p q * (n+1)^2 +
    InputWidth.program.work (InputWidth.initial d H)

/-- Step budget for preparing field widths, including erasure of the unary bucket copy. -/
def budget (B p q n : ℕ) := prepBudget B p q n + (2^BurstRAM.roundedUp p q n + 1)

set_option maxHeartbeats 1000000 in
private theorem keep_framed (B p q n : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n)
    (base : Stacks InputPort) :
    let d := B * Nat.clog 2 n
    let H := 2^BurstRAM.roundedUp p q n
    ∃ t ≤ prepBudget B p q n, (routineKeep B p q hq).Runs t (readerFrame base n 0 0 0 0)
      (readerFrame base 0 0 d H (RAMLayout.width d H ((d+10)^4))) := by
  let d := B * Nat.clog 2 n
  let H := 2^BurstRAM.roundedUp p q n
  obtain ⟨t, ht, hb⟩ := computeBucket_run (L := InputWidth.Port) base d p q n hq hpq hn
  have copy := copy_run (K := InputBucketFromSize.Port) (L := InputWidth.Port) base n
  have addr := address_run (K := InputBucketFromSize.Port) (L := InputWidth.Port) B n base
  have first := FiniteRoutine.Runs.followedBy copy addr
  have second := FiniteRoutine.Runs.followedBy first hb
  have third := FiniteRoutine.Runs.followedBy second (incident_run base d H)
  refine ⟨_, ?_, third⟩
  unfold prepBudget
  exact Nat.add_le_add_right (Nat.add_le_add_left ht _) _

/-- Keep the bucket tally for subsequent validation after parsing the address and incident fields. -/
theorem runs_keep (B p q n : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n) (raw : List Bool) :
    let d := B * Nat.clog 2 n
    let H := 2^BurstRAM.roundedUp p q n
    ∃ t ≤ budget B p q n, (routineKeep B p q hq).Runs t (bank raw n 0 0 0 0)
      (bank raw 0 0 d H (RAMLayout.width d H ((d+10)^4))) := by
  obtain ⟨t, ht, h⟩ := keep_framed B p q n hq hpq hn (InputReader.prepared raw 0 0 [])
  exact ⟨t, ht.trans (Nat.le_add_right ..), h⟩

theorem runs_framed (B p q n : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n)
    (base : Stacks InputPort) :
    let d := B * Nat.clog 2 n
    let H := 2^BurstRAM.roundedUp p q n
    ∃ t ≤ budget B p q n, (routine B p q hq).Runs t (readerFrame base n 0 0 0 0)
      (readerFrame base 0 0 d 0 (RAMLayout.width d H ((d+10)^4))) := by
  let d := B * Nat.clog 2 n
  let H := 2^BurstRAM.roundedUp p q n
  obtain ⟨t, ht, h⟩ := keep_framed B p q n hq hpq hn base
  exact ⟨_, Nat.add_le_add_right ht _, FiniteRoutine.Runs.followedBy h
    (clear_run base d H (RAMLayout.width d H ((d+10)^4)))⟩

/-- On the physical input tape the address and incident counts become available
to the parser and all private scratch stacks finish empty. -/
theorem runs (B p q n : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n) (raw : List Bool) :
    let d := B * Nat.clog 2 n
    let H := 2^BurstRAM.roundedUp p q n
    ∃ t ≤ budget B p q n, (routine B p q hq).Runs t (bank raw n 0 0 0 0)
      (bank raw 0 0 d 0 (RAMLayout.width d H ((d+10)^4))) :=
  runs_framed B p q n hq hpq hn _

/-- A constant depending only on the address multiplier and fixed exponent. -/
def clockCoefficient (B p q : ℕ) : ℕ :=
  7 + (B+32) + InputBucketFromSize.clockCoefficient p q + 917*(B+13)^7 + 3

/-- A polynomial clock for preparing both input fields, uniform in the tape length. -/
theorem budget_le (B p q n : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n) :
    budget B p q n ≤ clockCoefficient B p q * (n+1)^7 := by
  let d := B * Nat.clog 2 n
  let H := 2^BurstRAM.roundedUp p q n
  have hc : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hd : d ≤ B*n := Nat.mul_le_mul_left _ hc
  have hH : H ≤ 2*n := InputBucketFromSize.bucket_le hq hpq hn
  have hw : d+H+11 ≤ (B+13)*(n+1) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have h₁ : n+1 ≤ (n+1)^7 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 1 ≤ 7)
  have h₂ : (n+1)^2 ≤ (n+1)^7 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have hcopy : 5*n+2 ≤ 7*(n+1)^7 := by
    apply (show 5*n+2 ≤ 7*(n+1) by omega).trans
    exact Nat.mul_le_mul_left _ h₁
  have hlog := (CeilLog.cost_le B n).trans (Nat.mul_le_mul_left _ h₁)
  have hwidth := (InputWidth.work_le_seventh d H).trans
    (Nat.mul_le_mul_left 917 (Nat.pow_le_pow_left hw 7))
  rw [Nat.mul_pow, ← Nat.mul_assoc] at hwidth
  have hclear : H+1 ≤ 3*(n+1)^7 := (show H+1 ≤ 3*(n+1) by omega).trans (Nat.mul_le_mul_left _ h₁)
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hcopy hlog)
    (Nat.mul_le_mul_left (InputBucketFromSize.clockCoefficient p q) h₂)) hwidth) hclear
  simpa only [budget, prepBudget, clockCoefficient, d, H, Nat.add_mul] using hsum

end RAMTape.InputParameters

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortLayerRowsModel
section
/-!
# Streams after a prefix of sorting rows

The local record array is immutable during one layer. The selected records
accumulate in reverse bit order and the row checks accumulate in reverse
row order. At a cross-site stride the unread messages are suffixes of the
supplied outgoing and incoming fields.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary Boundary

variable {h d w : ℕ}

/-- Right comparator operand at a row, obtained from the partner in the local block for a local
stride and from the received row for a cross-site stride. -/
def other (s : Stage (h+d)) (current recv : Wires h (RawSlot w)) (i : Word h) : RawSlot w :=
  if s.stride < h then current (peerIndex s i) else recv i

/-- Output record at this row after comparing it with its partner and applying the stage's
minimum-or-maximum orientation. -/
def selected (s : Stage (h+d)) (v : Word d) (current recv : Wires h (RawSlot w))
    (i : Word h) : RawSlot w :=
  SortRow.chosen (keepMin s v i) (current i) (other s current recv i)

/-- Per-row validity bits checking both operands' formats and, on a cross-site stride, equality
of the sent record with the current row. -/
def checks (s : Stage (h+d)) (current send recv : Wires h (RawSlot w)) (i : Word h) : List Bool :=
  SortRow.selectOK (current i) (other s current recv i) ::
    (if s.stride < h then [] else [SortRow.verifyOK (current i) (send i)])

/-- The pending suffix for a given direction. On a local stride the following
fields have not been consumed. -/
def pending (s : Stage (h+d)) (field : Wires h (RawSlot w)) (tail : List Bool) (k : ℕ) : List Bool :=
  if s.stride < h then tail else blockBytes ((List.ofFn field).drop k) ++ tail

/-- Bits of the first k chosen records in reverse order prepended to the existing next-block
stack. -/
def pushed (f : Wires h (RawSlot w)) (next : List Bool) (k : ℕ) : List Bool :=
  (blockBytes ((List.ofFn f).take k)).reverse ++ next

/-- Flags for the first k completed rows, stacked in reverse row order ahead of earlier flags. -/
def latched (f : Word h → List Bool) (flags : List Bool) (k : ℕ) : List Bool :=
  ((List.ofFn f).take k).reverse.flatten ++ flags

theorem pending_cross {s : Stage (h+d)} (hj : ¬s.stride < h) (field : Wires h (RawSlot w))
    (tail : List Bool) (i : Word h) :
    pending s field tail i.val = recordBytes (field i) ++ pending s field tail (i.val+1) := by
  have hi : i.val < (List.ofFn field).length := by simp
  simp [pending, hj, List.drop_eq_getElem_cons hi, blockBytes, List.append_assoc]

theorem pushed_succ (f : Wires h (RawSlot w)) (next : List Bool) (i : Word h) :
    pushed f next (i.val+1) = (recordBytes (f i)).reverse ++ pushed f next i.val := by
  have hi : i.val < (List.ofFn f).length := by simp
  simp [pushed, List.take_succ_eq_append_getElem hi, blockBytes, List.append_assoc]

theorem latched_succ (f : Word h → List Bool) (flags : List Bool) (i : Word h) :
    latched f flags (i.val+1) = f i ++ latched f flags i.val := by
  have hi : i.val < (List.ofFn f).length := by simp
  simp [latched, List.take_succ_eq_append_getElem hi, List.append_assoc]

/-- Ambient state between callbacks, with all address and record scratch free. -/
def prefixBank (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) (k : ℕ) : Stacks Data :=
  bank v s.phase s.stride w (blockBytes (List.ofFn current)) (pushed (selected s v current recv) next k)
    (pending s send sendTail k) (pending s recv recvTail k) (latched (checks s current send recv) flags k)

/-- The incident stream at layer entry, beginning with the stage's record block exactly when
the stride crosses sites. -/
def fieldsBefore (s : Stage (h+d)) (field : Wires h (RawSlot w)) (tail : List Bool) :=
  if s.stride < h then tail else blockBytes (List.ofFn field) ++ tail

theorem prefixBank_zero (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) :
    prefixBank s v current send recv next sendTail recvTail flags 0 =
      bank v s.phase s.stride w (blockBytes (List.ofFn current)) next
        (fieldsBefore s send sendTail) (fieldsBefore s recv recvTail) flags := by
  simp [prefixBank, pushed, pending, latched, fieldsBefore, blockBytes]

theorem prefixBank_all (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) :
    prefixBank s v current send recv next sendTail recvTail flags (2^h) =
      bank v s.phase s.stride w (blockBytes (List.ofFn current))
        ((blockBytes (List.ofFn (selected s v current recv))).reverse ++ next) sendTail recvTail
        ((List.ofFn (checks s current send recv)).reverse.flatten ++ flags) := by
  have ht {α : Type} (f : Word h → α) : (List.ofFn f).take (2^h) = List.ofFn f :=
    List.take_of_length_le (by simp)
  have hd {α : Type} (f : Word h → α) : (List.ofFn f).drop (2^h) = [] :=
    List.drop_eq_nil_of_le (by simp)
  simp [prefixBank, pushed, pending, latched, ht, hd, blockBytes]

/-- The counter pass and the two physical record lookups per row have a quadratic
bound in the local row count, with linear dependence on the two widths. -/
def budget (h d w a j : ℕ) : ℕ :=
  6*h+7 + 2^h*(SortRowAddress.budget h d a j + 4096*(2^h+1)*(w+1) + 4*h+6)

theorem budget_le (s : Stage (h+d)) :
    budget h d w s.phase s.stride ≤ 8192*(2^h+1)^2*(h+d+w+1) := by
  let N := 2^h
  let m := h+d+w+1
  have ha := s.phase_le
  have hj := s.stride_lt
  have hm : 1 ≤ m := by dsimp [m]; omega
  let C := (N+1)*m
  have hn : 1 ≤ N+1 := Nat.succ_pos _
  have hnm : h+d+w+1 ≤ C := Nat.le_mul_of_pos_left m hn
  have hnn : N ≤ C := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hm)
  have hmul : (N+1)*(w+1) ≤ C := Nat.mul_le_mul_left _ (by dsimp [m]; omega)
  have hstep : SortRowAddress.budget h d s.phase s.stride + 4096*(N+1)*(w+1) + 4*h+6 ≤
      8192*((N+1)*m) := by
    unfold SortRowAddress.budget
    rw [Nat.mul_assoc 4096]
    change 28*h+16*d+6*s.phase+12*s.stride+7*N+29 + 4096*((N+1)*(w+1)) + 4*h+6 ≤ 8192*C
    omega
  have hsmall : 6*h+7 ≤ 8192*C := by omega
  calc
    budget h d w s.phase s.stride ≤ 8192*((N+1)*m) + N*(8192*((N+1)*m)) :=
      Nat.add_le_add hsmall (Nat.mul_le_mul_left N hstep)
    _ = 8192*(N+1)^2*m := by ring

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortOneStageModel
section
/-! # The incident stream and cost of one physical sorting layer -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOneStage

open BurstRAM RAMSort RAMBoundary Boundary

variable {h d w : ℕ}

/-- The next two physical blocks precede the remaining stream at a cross-site layer. -/
def stream (s : Stage (h+d)) (send recv : Wires h (RawSlot w)) (tail : List Bool) : List Bool :=
  if s.stride < h then tail else blockBytes (List.ofFn send) ++ (blockBytes (List.ofFn recv) ++ tail)

theorem prepare_runs (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (tail flags : List Bool) :
    ∃ t ≤ 6*h+8+SortBoundary.splitCost (2^h) w,
      prepare.Runs t (bank v s.phase s.stride w h (blockBytes (List.ofFn current)) [] []
        (stream s send recv tail) flags)
        (bank v s.phase s.stride w h (blockBytes (List.ofFn current)) []
          (SortLayerRows.fieldsBefore s send []) (SortLayerRows.fieldsBefore s recv tail) flags) := by
  by_cases hl : s.stride < h
  · simp only [stream, SortLayerRows.fieldsBefore, hl, ↓reduceIte]
    exact ⟨_, by omega, prepare_local v s.phase s.stride w h _ _ _ hl⟩
  · simp only [stream, SortLayerRows.fieldsBefore, hl, ↓reduceIte, List.append_nil]
    exact ⟨_, by omega, prepare_cross v s.phase s.stride w h _ _ _ _ (by omega) (by simp)⟩

/-- A common bound for all stages, covering split, row visits, and block reversal. -/
def budget (h d w : ℕ) :=
  6*h+8 + SortBoundary.splitCost (2^h) w + 8192*(2^h+1)^2*(h+d+w+1) + 3*(2^h*(5*w)) + 2

theorem budget_le (h d w : ℕ) : budget h d w ≤ 16384*(2^h+1)^2*(h+d+w+1) := by
  let n := 2^h
  let m := h+d+w+1
  have hnm : n*(w+1) ≤ (n+1)^2*m := by
    gcongr
    · calc
        n ≤ (n+1)*1 := by simp
        _ ≤ (n+1)*(n+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))
        _ = _ := (pow_two _).symm
    · dsimp [m]; omega
  have hbase : m ≤ (n+1)^2*m := Nat.le_mul_of_pos_left _ (by positivity)
  have hn : n ≤ n*(w+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hw : n*w ≤ n*(w+1) := Nat.mul_le_mul_left _ (by omega)
  change 6*h+8 + (n*(40*w+17)+4) + 8192*(n+1)^2*m + 3*(n*(5*w)) + 2 ≤ 16384*(n+1)^2*m
  rw [Nat.mul_add, show n*(40*w) = 40*(n*w) by ring, show n*(5*w) = 5*(n*w) by ring,
    Nat.mul_assoc 8192, Nat.mul_assoc 16384, Nat.mul_comm n 17]
  dsimp only [m] at hbase ⊢
  dsimp only [m] at hnm
  omega

end RAMTape.SortOneStage

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortClock
section
/-! # Pathwise clock for the physical sorting passes -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStages

open BurstRAM Filter

/-- Includes every phase update, row scan, split and array reversal. -/
def ticks (h d w : ℕ) :=
  (h+d)*((SortOneStage.budget h d w+6)*(h+d)+5)+1

/-- The sorting part of the physical stack computation fits a fixed power
when the address and word lengths fit in `n` and the block has at most
eight records per input bit. -/
theorem ticks_le {n h d w : ℕ} (hn : 4000010 ≤ n) (hb : 2^h ≤ 8*n)
    (ha : h+d ≤ n) (hw : w ≤ n) : ticks h d w ≤ n^6 := by
  have h₁ : (2^h+1)^2 ≤ (9*n)^2 := Nat.pow_le_pow_left (by omega) _
  have h₂ : h+d+w+1 ≤ 3*n := by omega
  have hl := (SortOneStage.budget_le h d w).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 16384 h₁) h₂)
  have hp : SortOneStage.budget h d w + 6 ≤ 4000000*n^3 := by
    rw [show 16384*(9*n)^2*(3*n)=3981312*n^3 by ring] at hl
    have hpos : 0 < n^3 := pow_pos (by omega) _
    omega
  calc
    ticks h d w ≤ n*((4000000*n^3)*n+5)+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul ha (Nat.add_le_add_right (Nat.mul_le_mul hp ha) _)) _
    _ = 4000000*n^5 + 5*n + 1 := by ring
    _ ≤ 4000010*n^5 := by
      have hsmall : n ≤ n^5 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<n) (by decide : 1 ≤ 5)
      omega
    _ ≤ n^6 := by rw [show n^6=n*n^5 by ring]; exact Nat.mul_le_mul_right _ hn

/-- In the paper's live construction the constant `B` only affects the
length threshold. The bound applies to every raw incident assignment. -/
theorem eventually_ticks_le (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ e, 2^e ≤ 2*n →
      ticks (2+e) (addressWidth B n) ((addressWidth B n + 10)^4) ≤ n^6 := by
  filter_upwards [eventually_word_stage_le B (B+4), eventually_ge_atTop 4000010] with n hstage hn e he
  have hd : addressWidth B n ≤ B*(n.log2+1) := Nat.mul_le_mul_left _ (clog_le_log2_succ n)
  have hpower : 2^e ≤ 2^(Nat.clog 2 n + 1) :=
    he.trans (by rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right 2 (Nat.le_pow_clog (by decide : 1 < 2) n))
  have hbits := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpower
  have hst : 2+e+addressWidth B n ≤ (B+4)*(n.log2+1) := by
    rw [Nat.add_mul]
    have := clog_le_log2_succ n
    omega
  obtain ⟨hw, ha⟩ := hstage _ _ hd hst
  exact ticks_le hn (by rw [pow_add]; omega) ha hw

end RAMTape.SortStages

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortReplayRow
section
/-! # Comparison outcomes and flags on one physical sorting row -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMSort RAMMemory RAMBoundary

variable {h d w : ℕ}

/-- Return the operand chosen by a minimum or maximum comparison, with the
same equality convention as the finite comparator. -/
def pick (keepMin : Bool) (a b : OrderedSlot (Word w)) : OrderedSlot (Word w) :=
  if decide (a ≤ b) == keepMin then a else b

theorem parsed_chosen (hw : 2 ≤ w) (keepMin : Bool) (a b : RawSlot w) :
    parsedSlot hw (SortRow.chosen keepMin a b) = pick keepMin (parsedSlot hw a) (parsedSlot hw b) := by
  simp only [SortRow.chosen, Sorter.leDecision_eq hw, pick]
  split <;> rfl

theorem chosen_canonical (hw : 2 ≤ w) (keepMin : Bool) {a b : RawSlot w}
    (ha : Canonical hw a) (hb : Canonical hw b) : Canonical hw (SortRow.chosen keepMin a b) := by
  unfold SortRow.chosen
  split <;> assumption

theorem selectOK_iff (hw : 2 ≤ w) (a b : RawSlot w) :
    SortRow.selectOK a b = true ↔ Canonical hw a ∧ Canonical hw b := by
  simp only [SortRow.selectOK, Bool.and_eq_true, canonical_observed hw]

theorem verifyOK_iff (hw : 2 ≤ w) (a b : RawSlot w) :
    SortRow.verifyOK a b = true ↔ (Canonical hw a ∧ Canonical hw b) ∧ a = b := by
  simp only [SortRow.verifyOK, Bool.and_eq_true, selectOK_iff hw, Sorter.equalDecision_eq, decide_eq_true_eq]

private def rowBit (s : Stage (h+d)) (v : Fin (2^d)) (i : Fin (2^h)) : Bool :=
  let g := v.val*2^h+i.val
  g.testBit s.stride == g.testBit s.phase

private theorem bit_eq (s : Stage (h+d)) (v : Fin (2^d)) (i : Fin (2^h)) :
    (decide ((wireIndex h v.val i.val).eval < (wirePartner h v.val i.val s.stride).eval) ==
      decide ((directionBit h v.val i.val s.phase).eval = 0)) = rowBit s v i := by
  rw [wireIndex_eval, wirePartner_eval, directionBit_eval, orientation]
  rfl

variable (hw : 2 ≤ w) (raw : ℕ → Bool) (s : Stage (h+d)) (v : Fin (2^d))
  (cur : Wires h (OrderedSlot (Word w))) (i : Fin (2^h))

theorem cross_ok (hc : h ≤ s.stride) :
    (scanRow hw raw s v cur i).ok = true ↔
      Canonical hw (fieldWords w raw s 0 i) ∧ Canonical hw (fieldWords w raw s 1 i) ∧
      parsedSlot hw (fieldWords w raw s 0 i) = cur i := by
  simp only [scanRow, hc, dite_true, readSlot_eq, compareSlots_result]
  by_cases ho : Canonical hw (fieldWords w raw s 0 i) <;>
    by_cases hi : Canonical hw (fieldWords w raw s 1 i) <;>
    simp [ho, hi, Bool.and_eq_true]
  rw [ite_eq_left ho, Option.getD_some]
  exact ⟨fun h => ⟨ho,hi,le_antisymm h.1.2 h.2⟩,
    fun h => ⟨⟨⟨ho,hi⟩,h.2.2.le⟩,h.2.2.ge⟩⟩

theorem cross_value (hc : h ≤ s.stride) (hi : Canonical hw (fieldWords w raw s 1 i)) :
    (scanRow hw raw s v cur i).slot =
      pick ((v.val*2^h+i.val).testBit s.stride == (v.val*2^h+i.val).testBit s.phase)
        (cur i) (parsedSlot hw (fieldWords w raw s 1 i)) := by
  simp only [scanRow, hc, dite_true, readSlot_eq]
  change (if (compareSlots _ _).1 == _ then cur i else _) = _
  rw [compareSlots_result, bit_eq, ite_eq_left hi, Option.getD_some]
  rfl

theorem local_ok (hc : s.stride < h) : (scanRow hw raw s v cur i).ok = true := by
  simp [scanRow, Nat.not_le.mpr hc]

theorem local_value (hc : s.stride < h) :
    (scanRow hw raw s v cur i).slot =
      pick ((v.val*2^h+i.val).testBit s.stride == (v.val*2^h+i.val).testBit s.phase)
        (cur i) (cur ⟨partner s.stride i, partner_lt i.isLt hc⟩) := by
  simp only [scanRow, Nat.not_le.mpr hc, dite_false]
  change (if (compareSlots _ _).1 == _ then cur i else _) = _
  rw [compareSlots_result, bit_eq]
  rfl

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortReplayLayer
section
/-! # One materialized sorting layer agrees with the checked RAM replay

The machine compares arbitrary fixed-width record fields. Its initially
canonical local block supplies the left operand at every row. If every
new row flag passes, the next block is canonical and parses to the checked
replay's next block. The acceptance test also covers malformed incident fields.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMMemory RAMSort RAMBoundary SortLayerRows

variable {h d w : ℕ}

/-- The current block of raw five-word rows and the accumulated Boolean validity flags of the
physical replay. -/
abbrev State (h w : ℕ) := Wires h (RawSlot w) × List Bool

/-- Replay one bitonic stage using its incident send and receive fields, replacing the local
block by the selected rows and accumulating their checks. -/
def update (raw : ℕ → Bool) (v : Word d) (x : State h w) (s : Stage (h+d)) : State h w :=
  let send := fieldWords w raw s 0
  let recv := fieldWords w raw s 1
  (selected s v x.1 recv, (List.ofFn (SortLayerRows.checks s x.1 send recv)).reverse.flatten ++ x.2)

/-- Parse every raw five-word row in a physical block to the ordered slot used in the checked
sorting replay. -/
abbrev decoded (hw : 2 ≤ w) (x : Wires h (RawSlot w)) : Wires h (OrderedSlot (Word w)) :=
  fun i => parsedSlot hw (x i)

/-- Each raw row of this block is exactly the canonical encoding of its parsed slot. -/
abbrev CanonicalBlock (hw : 2 ≤ w) (x : Wires h (RawSlot w)) := ∀ i, Canonical hw (x i)

private theorem checks_row (hw : 2 ≤ w) (raw : ℕ → Bool) (s : Stage (h+d)) (v : Word d)
    (cur : Wires h (RawSlot w)) (hcur : CanonicalBlock hw cur) (i : Word h) :
    (SortLayerRows.checks s cur (fieldWords w raw s 0) (fieldWords w raw s 1) i).all id = true ↔
      (scanRow hw raw s v (decoded hw cur) i).ok = true := by
  by_cases hc : s.stride < h
  · rw [local_ok hw raw s v _ i hc]
    simp only [SortLayerRows.checks, other, hc, ite_true, List.all_cons, List.all_nil,
      id_eq, Bool.and_true, selectOK_iff hw]
    exact ⟨fun _ => trivial, fun _ => ⟨hcur _, hcur _⟩⟩
  · rw [cross_ok hw raw s v _ i (Nat.le_of_not_gt hc)]
    simp only [SortLayerRows.checks, other, hc, ite_false, List.all_cons, List.all_nil,
      id_eq, Bool.and_true, Bool.and_eq_true, selectOK_iff hw, verifyOK_iff hw]
    constructor
    · rintro ⟨⟨_, hi⟩, ⟨_, ho⟩, he⟩
      exact ⟨ho, hi, congrArg (parsedSlot hw) he.symm⟩
    · rintro ⟨ho, hi, he⟩
      exact ⟨⟨hcur i, hi⟩, ⟨hcur i, ho⟩, ((parsed_eq_iff hw ho (hcur i)).mp he).symm⟩

private theorem accepted_row (hw : 2 ≤ w) (raw : ℕ → Bool) (s : Stage (h+d)) (v : Word d)
    (cur : Wires h (RawSlot w)) (i : Word h)
    (hp : (SortLayerRows.checks s cur (fieldWords w raw s 0) (fieldWords w raw s 1) i).all id = true) :
    let result := selected s v cur (fieldWords w raw s 1) i
    Canonical hw result ∧ parsedSlot hw result = (scanRow hw raw s v (decoded hw cur) i).slot := by
  have hsel := (selectOK_iff hw ..).mp (Bool.and_eq_true_iff.mp hp).1
  refine ⟨chosen_canonical hw _ hsel.1 hsel.2, ?_⟩
  by_cases hc : s.stride < h
  · rw [local_value hw raw s v _ i hc]
    simp only [selected, parsed_chosen, other, hc, ite_true, peerIndex, dite_true, keepMin]
  · have hi : Canonical hw (fieldWords w raw s 1 i) := by simpa only [other, hc, ite_false] using hsel.2
    rw [cross_value hw raw s v _ i (Nat.le_of_not_gt hc) hi]
    simp only [selected, parsed_chosen, other, hc, ite_false, keepMin]

private theorem all_rows {α : Type} {n : ℕ} (f : Fin n → α) (p : α → Bool) :
    (List.ofFn f).all p = true ↔ ∀ i, p (f i) = true := by
  simp [List.all_eq_true, List.mem_ofFn]

private theorem new_flags (hw : 2 ≤ w) (raw : ℕ → Bool) (s : Stage (h+d)) (v : Word d)
    (cur : Wires h (RawSlot w)) (hcur : CanonicalBlock hw cur) :
    (List.ofFn (SortLayerRows.checks s cur (fieldWords w raw s 0) (fieldWords w raw s 1))).reverse.flatten.all id =
      (scanLayer hw raw s v (decoded hw cur)).ok := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_flatten, List.all_reverse, all_rows]
  simp only [scanLayer, Vector.getElem_ofFn, all_rows, id_eq]
  exact forall_congr' (checks_row hw raw s v cur hcur)

/-- Existing failure flags are retained even when this layer sees arbitrary bits. -/
theorem update_retains (raw : ℕ → Bool) (v : Word d) (x : State h w) (s : Stage (h+d))
    (hp : (update raw v x s).2.all id = true) : x.2.all id = true := by
  simp only [update, List.all_append, Bool.and_eq_true] at hp
  exact hp.2

theorem update_flags (hw : 2 ≤ w) (raw : ℕ → Bool) (v : Word d) (x : State h w)
    (s : Stage (h+d)) (hcur : CanonicalBlock hw x.1) :
    (update raw v x s).2.all id =
      (x.2.all id && (scanLayer hw raw s v (decoded hw x.1)).ok) := by
  simp only [update, List.all_append, new_flags hw raw s v x.1 hcur]
  exact Bool.and_comm ..

theorem update_output (hw : 2 ≤ w) (raw : ℕ → Bool) (v : Word d) (x : State h w)
    (s : Stage (h+d)) (hp : (update raw v x s).2.all id = true) :
    CanonicalBlock hw (update raw v x s).1 ∧
      decoded hw (update raw v x s).1 = (scanLayer hw raw s v (decoded hw x.1)).block := by
  simp only [update, List.all_append, Bool.and_eq_true, List.all_flatten, List.all_reverse, all_rows] at hp
  have rows := fun i => accepted_row hw raw s v x.1 i (hp.1 i)
  exact ⟨fun i => (rows i).1, funext fun i => by simp only [scanLayer, Vector.getElem_ofFn, update, decoded]; exact (rows i).2⟩

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortReplay
section
/-! # Acceptance and output of the chronological physical sorting replay

A failed check is retained through every remaining stage, irrespective of
the later messages. On a successful prefix the physical block is canonical,
so the next stage starts from the exact block of the checked word-work scan.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMSort RAMMemory RAMBoundary

variable {h d w : ℕ}

theorem fold_retains (raw : ℕ → Bool) (v : Word d) (ss : List (Stage (h+d))) (x : State h w)
    (hp : (ss.foldl (update raw v) x).2.all id = true) : x.2.all id = true := by
  induction ss generalizing x with
  | nil => exact hp
  | cons s ss ih => exact update_retains raw v x s (ih _ hp)

/-- Starting from any canonical local block and any saved check flags, both
sort scans have the same acceptance. When they pass, parsing the physical
output gives the replayed record array. -/
theorem fold_spec (hw : 2 ≤ w) (raw : ℕ → Bool) (v : Word d) (ss : List (Stage (h+d)))
    (x : State h w) (hcur : CanonicalBlock hw x.1) :
    let final := ss.foldl (update raw v) x
    let checked := scanStages hw raw v ss (decoded hw x.1)
    (final.2.all id = (x.2.all id && checked.ok)) ∧
      (final.2.all id = true → CanonicalBlock hw final.1 ∧ decoded hw final.1 = checked.block) := by
  induction ss generalizing x with
  | nil =>
    exact ⟨(Bool.and_true _).symm, fun _ => ⟨hcur,rfl⟩⟩
  | cons s ss ih =>
    let y := update raw v x s
    let layer := scanLayer hw raw s v (decoded hw x.1)
    have hy : y.2.all id = (x.2.all id && layer.ok) := update_flags hw raw v x s hcur
    change ((ss.foldl (update raw v) y).2.all id =
        (x.2.all id && (layer.ok && (scanStages hw raw v ss layer.block).ok))) ∧
      ((ss.foldl (update raw v) y).2.all id = true →
        CanonicalBlock hw (ss.foldl (update raw v) y).1 ∧
        decoded hw (ss.foldl (update raw v) y).1 = (scanStages hw raw v ss layer.block).block)
    rw [← Bool.and_assoc, ← hy]
    by_cases hgood : y.2.all id = true
    · obtain ⟨hcanon, hblock⟩ := update_output hw raw v x s hgood
      have ht := ih y hcanon
      change decoded hw y.1 = layer.block at hblock
      rw [← hblock]
      exact ht
    · have hfinal : (ss.foldl (update raw v) y).2.all id = false := by
        cases he : (ss.foldl (update raw v) y).2.all id
        · rfl
        · exact (hgood (fold_retains raw v ss y he)).elim
      have hold : y.2.all id = false := by cases he : y.2.all id <;> simp_all
      simp only [hold, hfinal, Bool.false_and, Bool.false_eq_true, false_implies, and_self]

variable {e : ℕ}

/-- For the actual incident messages, passing the physical rows checks both
canonicality and the typed send constraints at this site. -/
theorem fold_messages (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (b : RAMLayout.SendArrays d (2^e) w)
    (v : Word d) (x : State (2+e) w) (hcur : CanonicalBlock hw x.1) :
    let ss := phases ((2+e)+d) ((2+e)+d) le_rfl
    (ss.foldl (update (sortIncident b v) v) x).2.all id = true ↔
      x.2.all id = true ∧ SortCanonical hw hc b v ∧ RAMSort.checks v ss
        (physicalFieldsEquiv.{0,0} (2+e) d _ (unpackMessages (parseMessages hw hc b)).memory.sortSends)
        (decoded hw x.1) := by
  dsimp only
  rw [(fold_spec hw (sortIncident b v) v _ x hcur).1, Bool.and_eq_true, sortScan_messages hw hc b v]

/-- On passing physical messages the output supplied to the predecessor
test is the sorted record block of the typed distributed validator. -/
theorem fold_messages_output (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (b : RAMLayout.SendArrays d (2^e) w)
    (v : Word d) (x : State (2+e) w) (hcur : CanonicalBlock hw x.1) :
    let ss := phases ((2+e)+d) ((2+e)+d) le_rfl
    let final := ss.foldl (update (sortIncident b v) v) x
    final.2.all id = true →
      (fun i => (parsedSlot hw (final.1 i)).record) =
        outputAt (unpackMessages (parseMessages hw hc b)).memory v (decoded hw x.1) := by
  intro ss final hp
  have hblock := ((fold_spec hw (sortIncident b v) v ss x hcur).2 hp).2
  have hcan := ((fold_messages hw hc b v x hcur).mp hp).2.1
  exact (congrArg (fun f : Wires (2+e) (OrderedSlot (Word w)) => fun i => (f i).record) hblock).trans
    (sortScan_output hw hc b v (decoded hw x.1) hcan)

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortReplayInput
section
/-! # Initial physical records of the sorting replay

A completed local transcript contributes its initialization and probe records
in their original order. The emitter then fills every remaining slot with
the canonical empty record. Its output bytes are exactly the input block for
the finite layer traversal.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMMemory RAMSort RAMSerialization RAMBoundary Boundary

variable {w : ℕ}

/-- Initial five-word records at all row indices of a site, including empty slots. -/
def emittedBlock (hw : 2 ≤ w) (e : ℕ) (records : List (WordRecord w)) : Wires (2+e) (RawSlot w) :=
  fun i => (recordFormat hw).words (RecordBuffer.slots (2^e) records (recordPosition e i))

theorem emittedBlock_canonical (hw : 2 ≤ w) (e : ℕ) (records : List (WordRecord w)) :
    CanonicalBlock hw (emittedBlock hw e records) := by
  intro i
  simp [Canonical, emittedBlock, Format.parse_words]

theorem recordBytes_words (hw : 2 ≤ w) (r : Option (WordRecord w)) :
    recordBytes ((recordFormat hw).words r) = List.ofFn ((recordFormat hw).encode r) := by
  have h := (SuccessorFields.raw_eq_flatten_words ((recordFormat hw).encode r)).symm
  simpa only [recordBytes, recordWords, Format.encode, Equiv.symm_apply_apply] using h

theorem emittedBlock_bytes (hw : 2 ≤ w) (e : ℕ) (records : List (WordRecord w)) :
    blockBytes (List.ofFn (emittedBlock hw e records)) =
      List.ofFn ((blockFormat (2^e) hw).encode (RecordBuffer.slots (2^e) records)) := by
  rw [RecordBuffer.block_serialized]
  simp only [blockBytes, RecordBuffer.serialized, List.flatMap_def, List.map_ofFn]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp [record_width])
  intro j hj hk
  simp only [List.getElem_ofFn, Function.comp_apply, emittedBlock, recordBytes_words]
  rfl

/-- The exact physical output of the record-emission routine supplies the
initial block of the finite sort without any data conversion. -/
theorem close_emittedBlock {hw : 2 ≤ w} {e : ℕ} {records : List (WordRecord w)}
    {s : Stacks RecordBuffer.Port} (h : RecordBuffer.Holds hw (2^e) records s) :
    RecordBuffer.close.Runs ((4*2^e-records.length)*(25*w+12)+1+(2*(4*2^e*5*w)+1)) s
      (Function.update (Function.update (Function.update s .remaining []) .reverseBuffer [])
        .output (blockBytes (List.ofFn (emittedBlock hw e records)))) := by
  rw [emittedBlock_bytes]
  exact h.close

/-- When the records came from this site's report stream, their checked
parse is the typed validator's local input array. -/
theorem decoded_emittedBlock (hw : 2 ≤ w) {e v start : ℕ} (header : ℕ → Word w)
    (rs : List (Report w)) (records : List (WordRecord w))
    (he : records.map WordRecord.record = initRecord header v :: probeRecords start rs) :
    decoded hw (emittedBlock hw e records) = localRecords header e v start rs := by
  funext i
  have hh := RecordBuffer.slots_eq_localRecords header rs records he i
  cases eqn : localRecords header e v start rs i with
  | mk r =>
    rw [eqn] at hh
    simp only [decoded, emittedBlock, parsedSlot, Format.parse_words]
    exact congrArg OrderedSlot.mk hh

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortLayerRowsPost
section
/-!
# Installing a record comparison in the row traversal

The partner offset and decision bits produced by the address routine satisfy
the record routine's input conditions. A comparison changes the pending
output, exchange streams and flags. The traversal retains its binary and
unary row indices for the subsequent increment.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary Boundary

/-- The address computation has prepared all record operands and scratch stacks. -/
theorem prepared_ready {h d w : ℕ} (s : Stage (h+d)) (v : Word d) (i : Word h)
    (block : Word h → RawSlot w) (next send recv flags : List Bool) :
    SortRow.Ready
      (prepared s v i (bank v s.phase s.stride w (blockBytes (List.ofFn block)) next send recv flags) ∘ rowPorts)
      block i (peerIndex s i) (decide (s.stride < h)) (keepMin s v i) := by
  constructor <;> first | rfl | constructor <;> rfl

/-- Install a record routine's execution on the layer ports. The next row
will see the selected record and flags at the heads of their reverse streams. -/
theorem row_run {h d w t : ℕ} (s : Stage (h+d)) (v : Word d) (i : Word h)
    (cur next send recv flags : List Bool) (a b : RawSlot w) (sent : Option (RawSlot w))
    (sendTail recvTail : List Bool) (prog : FiniteRoutine SortRow.Port)
    (hr : let rs := prepared s v i (bank v s.phase s.stride w cur next send recv flags) ∘ rowPorts
          prog.Runs t rs (SortRow.result rs (keepMin s v i) a b sent sendTail recvTail)) :
    (prog.onPorts rowPorts).Runs t
      (prepared s v i (bank v s.phase s.stride w cur next send recv flags))
      (SortOffsets.visit (bank v s.phase s.stride w cur
        ((recordBytes (SortRow.chosen (keepMin s v i) a b)).reverse ++ next) sendTail recvTail
        (SortRow.selectOK a b :: sent.elim flags (fun x => SortRow.verifyOK a x :: flags))) i) := by
  apply FiniteRoutine.runs_onPorts_framed _ rowPorts_injective hr
  · intro p; rfl
  · intro p; cases p <;> rfl
  · intro p hp
    rcases p with (r | e) | f
    · cases r <;> first | rfl | exact (hp .next rfl).elim
                            | exact (hp .crossSend rfl).elim | exact (hp .crossReceive rfl).elim
                            | exact (hp .partner rfl).elim | exact (hp .orientation rfl).elim
                            | exact (hp .localFlag rfl).elim | exact (hp .flags rfl).elim
    · cases e <;> rfl
    · rfl

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortLayerRowsProgram
section
/-!
# Composing the address, record and counter controls for one sorting layer
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary Boundary

/-- Compute the partner and comparison direction from the row address, then execute the record
routine on that row. -/
def row : FiniteRoutine Port :=
  (SortRowAddress.routine.onPorts addressPorts).followedBy (SortRow.program.onPorts rowPorts)

/-- Use the finite row iterator to execute the address and record routines at every row in the
layer. -/
def program : FiniteRoutine Port := SortOffsets.routine row

variable {h d w : ℕ} (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
  (next sendTail recvTail flags : List Bool)

/-- The physical record subroutine consumes the two field heads precisely on
a nonlocal stride. The next unread message offsets are the suffixes at `i+1`. -/
def recordVisit (i : Word h) : Prop :=
  let data := prefixBank s v current send recv next sendTail recvTail flags i.val
  let rs := prepared s v i data ∘ rowPorts
  ∃ t ≤ 4096*(2^h+1)*(w+1), SortRow.program.Runs t rs
    (SortRow.result rs (keepMin s v i) (current i) (other s current recv i)
      (if s.stride < h then none else some (send i))
      (pending s send sendTail (i.val+1)) (pending s recv recvTail (i.val+1)))

/-- Each address preparation reaches the exact inputs of the record routine.
The outputs update all four streams for the subsequent row. -/
theorem visit_run (i : Word h) (hr : recordVisit s v current send recv next sendTail recvTail flags i) :
    let data := prefixBank s v current send recv next sendTail recvTail flags
    ∃ t ≤ SortRowAddress.budget h d s.phase s.stride + 4096*(2^h+1)*(w+1),
      row.Runs t (SortOffsets.visit (data i.val) i) (SortOffsets.visit (data (i.val+1)) i) := by
  let cur := blockBytes (List.ofFn current)
  let output := pushed (selected s v current recv) next i.val
  let ss := pending s send sendTail i.val
  let rr := pending s recv recvTail i.val
  let fs := latched (checks s current send recv) flags i.val
  obtain ⟨t,ht,ha⟩ := address_run s v i cur output ss rr fs
  obtain ⟨u,hu,hrec⟩ := hr
  have hrun := row_run s v i cur output ss rr fs (current i) (other s current recv i)
    (if s.stride < h then none else some (send i)) (pending s send sendTail (i.val+1))
    (pending s recv recvTail (i.val+1)) SortRow.program hrec
  have he :
      SortRow.selectOK (current i) (other s current recv i) ::
        (if s.stride < h then none else some (send i)).elim fs (fun x => SortRow.verifyOK (current i) x :: fs) =
      checks s current send recv i ++ fs := by
    by_cases hj : s.stride < h <;> simp [checks,hj]
  rw [he] at hrun
  refine ⟨_, Nat.add_le_add ht hu, ?_⟩
  simpa only [row, cur, output, ss, rr, fs, prefixBank, pushed_succ, latched_succ, selected] using
    (FiniteRoutine.Runs.followedBy ha hrun)

/-- The concrete counter traversal consumes the message blocks and accumulates
the selected rows and their flags. -/
theorem runs_of_visits
    (hr : ∀ i, recordVisit s v current send recv next sendTail recvTail flags i) :
    ∃ t ≤ budget h d w s.phase s.stride, program.Runs t
      (SortOffsets.idle (bank v s.phase s.stride w (blockBytes (List.ofFn current)) next
        (fieldsBefore s send sendTail) (fieldsBefore s recv recvTail) flags) h)
      (SortOffsets.idle (bank v s.phase s.stride w (blockBytes (List.ofFn current))
        ((blockBytes (List.ofFn (selected s v current recv))).reverse ++ next) sendTail recvTail
        ((List.ofFn (checks s current send recv)).reverse.flatten ++ flags)) h) := by
  have hrun := SortOffsets.runs row (prefixBank s v current send recv next sendTail recvTail flags) h
    (SortRowAddress.budget h d s.phase s.stride + 4096*(2^h+1)*(w+1))
    (fun i => visit_run s v current send recv next sendTail recvTail flags i (hr i))
  simpa only [budget, program, prefixBank_zero, prefixBank_all] using hrun

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowCompare
section
/-!
# Executing a comparator at a local or cross-site sorting row

The selected source determines which physical stream supplies the right
record. Verification consumes the outgoing copy. Selection prepends the
chosen record in reverse bit order to the next block, and both operations
push their validity bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

/-- The comparator starts with w unary width markers and empty width scratch, saved operand
buffers and selection staging. -/
structure CompareReady (w : ℕ) (s : Stacks Port) : Prop where
  width : s .width = List.replicate w true
  widthBack : s .widthBack = []
  savedLeft : s .savedLeft = []
  savedRight : s .savedRight = []
  selectTmp : s .selectTmp = []

/-- The caller retains the unread part of both operands. -/
def compareResult (s : Stacks Port) (src : RightSource) (lt rt chunk : List Bool) (flag : Bool) :
    Stacks Port := fun p =>
  if p = .left then lt else if p = src.port then rt else if p = .next then chunk ++ s .next else
    if p = .flags then flag :: s .flags else s p

def bank (s : Stacks Port) (lt rt : List Bool) : Sorter.Bank :=
  ⟨lt, rt, [], [], [], [], [], s .next, s .flags⟩

private theorem lift_compare {w n : ℕ} (r : FiniteRoutine Sorter.Port) (src : RightSource)
    (s : Stacks Port) (a b : RawSlot w) (lt rt chunk : List Bool) (flag : Bool) (ready : CompareReady w s)
    (hl : s .left = recordBytes a ++ lt) (hr : s src.port = recordBytes b ++ rt)
    (run : r.Runs n (Sorter.ready a b (bank s lt rt)).stacks
      (Sorter.returned w (bank s lt rt) flag chunk).stacks) :
    (r.onPorts (comparePorts src)).Runs n s (compareResult s src lt rt chunk flag) := by
  obtain ⟨hw, hwb, hsl, hsr, ht⟩ := ready
  apply FiniteRoutine.runs_onPorts_framed r (comparePorts_injective src) run
  · intro p
    cases p <;> first | rfl | assumption
  · intro p
    cases src <;> cases p <;> first | rfl | assumption
  · intro p h
    have h₁ : p ≠ .left := Ne.symm (h .left)
    have h₂ : p ≠ src.port := Ne.symm (h .right)
    have h₃ : p ≠ .next := Ne.symm (h .next)
    have h₄ : p ≠ .flags := Ne.symm (h .valid)
    simp only [compareResult, h₁, h₂, h₃, h₄, ite_false]

/-- Verify a cross-site send against the local slot, retaining its unread tail. -/
theorem verify_runs {w : ℕ} (s : Stacks Port) (a b : RawSlot w) (lt rt : List Bool)
    (ready : CompareReady w s) (hl : s .left = recordBytes a ++ lt)
    (hr : s .crossSend = recordBytes b ++ rt) :
    verify.Runs (50*w+18) s (compareResult s .outgoing lt rt [] (verifyOK a b)) :=
  lift_compare Sorter.verify .outgoing s a b lt rt [] (verifyOK a b) ready hl hr
    (Sorter.verify_runs a b (bank s lt rt))

/-- Execute a known comparator orientation on two prepared operand streams. -/
theorem select_runs {w : ℕ} (src : RightSource) (s : Stacks Port) (keepMin : Bool) (a b : RawSlot w)
    (lt rt : List Bool) (ready : CompareReady w s) (hl : s .left = recordBytes a ++ lt)
    (hr : s src.port = recordBytes b ++ rt) :
    (select src keepMin).Runs (65*w+19) s
      (compareResult s src lt rt (recordBytes (chosen keepMin a b)).reverse (selectOK a b)) :=
  lift_compare (Sorter.select keepMin) src s a b lt rt (recordBytes (chosen keepMin a b)).reverse
    (selectOK a b) ready hl hr (Sorter.select_runs keepMin a b (bank s lt rt))

/-- Reading the public orientation takes one instruction before selection. -/
theorem oriented_runs {w : ℕ} (src : RightSource) (s : Stacks Port) (keepMin : Bool) (a b : RawSlot w)
    (lt rt : List Bool) (ready : CompareReady w s) (hkeep : s .orientation = [keepMin])
    (hl : s .left = recordBytes a ++ lt) (hr : s src.port = recordBytes b ++ rt) :
    (oriented src).Runs (65*w+20) s (compareResult (Function.update s .orientation []) src lt rt
      (recordBytes (chosen keepMin a b)).reverse (selectOK a b)) := by
  let t := Function.update s .orientation []
  have ht : CompareReady w t :=
    ⟨ready.width, ready.widthBack, ready.savedLeft, ready.savedRight, ready.selectTmp⟩
  have hr' : t src.port = recordBytes b ++ rt := by cases src <;> exact hr
  have hs := select_runs src t keepMin a b lt rt ht hl hr'
  cases keepMin with
  | false => exact Routine.runs_popCase_false Port.orientation _ _ _ hkeep hs
  | true => exact Routine.runs_popCase_true Port.orientation _ _ _ hkeep hs

end RAMTape.SortRow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowBranch
section
/-!
# Dispatching and closing a comparison row

The public local-stride bit selects the corresponding row pass. The
private partner cursor is emptied when that pass returns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

theorem program_of_local {s m : Stacks Port} {t : ℕ} (hflag : s .localFlag = [true])
    (h : localPass.Runs t (Function.update s .localFlag []) m) :
    program.Runs (t+1+(2*(m .partner).length+1)) s (Function.update m .partner []) := by
  apply FiniteRoutine.Runs.followedBy (a := _) (b := clearPartner) (s := s) (t := m)
  · exact Routine.runs_popCase_true Port.localFlag (Routine.halt false) crossPass.body localPass.body hflag h
  · exact clearPartner_runs m

theorem program_of_cross {s m : Stacks Port} {t : ℕ} (hflag : s .localFlag = [false])
    (h : crossPass.Runs t (Function.update s .localFlag []) m) :
    program.Runs (t+1+(2*(m .partner).length+1)) s (Function.update m .partner []) := by
  apply FiniteRoutine.Runs.followedBy (a := _) (b := clearPartner) (s := s) (t := m)
  · exact Routine.runs_popCase_false Port.localFlag (Routine.halt false) crossPass.body localPass.body hflag h
  · exact clearPartner_runs m

/-- One row visits at most two records of its block, verifies at most one
outgoing field, and selects one of its two operands. -/
theorem rowCost_le {i j B w : ℕ} (hi : i ≤ B) (hj : j ≤ B) :
    (5*i+2+SortGather.cost i w) + (50*w+18) + (5*j+2+SortGather.cost j w) +
      (65*w+20) + 1 + (2*B+1) ≤ 4096*(B+1)*(w+1) := by
  have hiw := Nat.mul_le_mul_right (40*w+12) hi
  have hjw := Nat.mul_le_mul_right (40*w+12) hj
  unfold SortGather.cost
  ring_nf at hiw hjw ⊢
  omega

end RAMTape.SortRow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowCrossPass
section
/-!
# Two physical record comparisons for a cross-site row

The first local fetch is compared with the next outgoing field. After that
check consumes the two operands, the routine fetches the local slot again
and compares it with the incoming field to form the layer output.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

theorem crossPass_runs {w B : ℕ} (s : Stacks Port) (block : Fin B → RawSlot w)
    (i j : Fin B) (keepMin : Bool) (sent peer : RawSlot w) (st rt : List Bool)
    (h : Ready s block i j false keepMin) (hs : s .crossSend = recordBytes sent ++ st)
    (hr : s .crossReceive = recordBytes peer ++ rt) :
    let f := 5*i.val+2+SortGather.cost i.val w
    crossPass.Runs (f + (50*w+18 + (f + (65*w+20)))) (Function.update s .localFlag [])
      (Function.update (result s keepMin (block i) peer (some sent) st rt) .partner (s .partner)) := by
  let t := Function.update s Port.localFlag []
  let a := block i
  let f := 5*i.val+2+SortGather.cost i.val w
  let r₁ := Function.update t Port.left (recordBytes a)
  have ht : FetchReady w t := ⟨h.width, h.lookup, h.widthBack, h.saved, h.recordBack⟩
  have h₁ : (fetch .first).Runs f t r₁ := by
    have he := fetch_runs .first t block i ht h.block_eq h.row_eq
    change (fetch .first).Runs f t (Function.update t Port.left (recordBytes a ++ t .left)) at he
    simpa only [show t .left = [] from h.left, List.append_nil] using he
  let r₂ := compareResult r₁ .outgoing [] st [] (verifyOK a sent)
  have hcmp₁ : CompareReady w r₁ := ⟨h.width,h.widthBack,h.savedLeft,h.savedRight,h.selectTmp⟩
  have h₂ : verify.Runs (50*w+18) r₁ r₂ := verify_runs r₁ a sent [] st hcmp₁ (by
    change recordBytes a = recordBytes a ++ []
    rw [List.append_nil]) hs
  let r₃ := Function.update r₂ Port.left (recordBytes a)
  have ht₂ : FetchReady w r₂ := ⟨h.width, h.lookup, h.widthBack, h.saved, h.recordBack⟩
  have h₃ : (fetch .first).Runs f r₂ r₃ := by
    have he := fetch_runs .first r₂ block i ht₂ h.block_eq h.row_eq
    change (fetch .first).Runs f r₂ (Function.update r₂ Port.left (recordBytes a ++ [])) at he
    simpa only [List.append_nil] using he
  have hcmp₃ : CompareReady w r₃ := ⟨h.width,h.widthBack,h.savedLeft,h.savedRight,h.selectTmp⟩
  have h₄ := oriented_runs .incoming r₃ keepMin a peer [] rt hcmp₃ h.orientation (by
    change recordBytes a = recordBytes a ++ []
    rw [List.append_nil]) hr
  have hrun := h₁.followedBy (h₂.followedBy (h₃.followedBy h₄))
  have he :
      compareResult (Function.update r₃ .orientation []) .incoming [] rt
        (recordBytes (chosen keepMin a peer)).reverse (selectOK a peer) =
      Function.update (result s keepMin a peer (some sent) st rt) .partner (s .partner) := by
    funext p
    cases p <;> first | rfl | exact h.left.symm
  rw [he] at hrun
  exact hrun

end RAMTape.SortRow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowCross
section
/-! # The cross-site branch of the physical sorting row -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

theorem program_cross_runs {w B : ℕ} (s : Stacks Port) (block : Fin B → RawSlot w)
    (i j : Fin B) (keepMin : Bool) (sent peer : RawSlot w) (st rt : List Bool)
    (h : Ready s block i j false keepMin) (hs : s .crossSend = recordBytes sent ++ st)
    (hr : s .crossReceive = recordBytes peer ++ rt) :
    ∃ t ≤ 4096*(B+1)*(w+1), program.Runs t s
      (result s keepMin (block i) peer (some sent) st rt) := by
  let out := result s keepMin (block i) peer (some sent) st rt
  have hp := crossPass_runs s block i j keepMin sent peer st rt h hs hr
  have run := program_of_cross h.localFlag hp
  simp only [Function.update_self, Function.update_idem, h.partner_eq, List.length_replicate] at run
  have hclear : Function.update out Port.partner [] = out := by
    change Function.update out Port.partner (out .partner) = out
    exact Function.update_eq_self ..
  rw [hclear] at run
  have hc := rowCost_le (w := w) i.isLt.le i.isLt.le
  have hj := j.isLt
  refine ⟨_, ?_, run⟩
  omega

end RAMTape.SortRow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowLocal
section
/-!
# The local branch of a physical sorting row

Both comparator operands are read from the current materialized array.
The next block receives the selected record and the validity register
receives its canonical-format check.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

theorem program_local_runs {w B : ℕ} (s : Stacks Port) (block : Fin B → RawSlot w)
    (i j : Fin B) (keepMin : Bool) (h : Ready s block i j true keepMin) :
    ∃ t ≤ 4096*(B+1)*(w+1), program.Runs t s
      (result s keepMin (block i) (block j) none (s .crossSend) (s .crossReceive)) := by
  let t := Function.update s Port.localFlag []
  let a := block i
  let b := block j
  let u := Function.update t Port.left (recordBytes a)
  let v := Function.update u Port.right (recordBytes b)
  have ht : FetchReady w t := ⟨h.width, h.lookup, h.widthBack, h.saved, h.recordBack⟩
  have hu : FetchReady w u := ⟨h.width, h.lookup, h.widthBack, h.saved, h.recordBack⟩
  have h₁ : (fetch .first).Runs (5*i.val+2+SortGather.cost i.val w) t u := by
    have he := fetch_runs .first t block i ht h.block_eq h.row_eq
    change (fetch .first).Runs _ t (Function.update t .left (recordBytes a ++ t .left)) at he
    simpa only [show t .left = [] from h.left, List.append_nil] using he
  have h₂ : (fetch .other).Runs (5*j.val+2+SortGather.cost j.val w) u v := by
    have he := fetch_runs .other u block j hu h.block_eq h.partner_eq
    change (fetch .other).Runs _ u (Function.update u .right (recordBytes b ++ u .right)) at he
    simpa only [show u .right = [] from h.right, List.append_nil] using he
  have hcmp : CompareReady w v := ⟨h.width, h.widthBack, h.savedLeft, h.savedRight, h.selectTmp⟩
  have h₃ := oriented_runs .localRegister v keepMin a b [] [] hcmp h.orientation
    (by change recordBytes a = recordBytes a ++ []; rw [List.append_nil])
    (by change recordBytes b = recordBytes b ++ []; rw [List.append_nil])
  let out := result s keepMin a b none (s .crossSend) (s .crossReceive)
  have hpass := h₁.followedBy (h₂.followedBy h₃)
  have he : compareResult (Function.update v .orientation []) .localRegister [] []
      (recordBytes (chosen keepMin a b)).reverse (selectOK a b) =
      Function.update out .partner (s .partner) := by
    funext p
    cases p <;> first | rfl | exact h.left.symm | exact h.right.symm
  rw [he] at hpass
  have run := program_of_local h.localFlag hpass
  simp only [Function.update_self, Function.update_idem, h.partner_eq, List.length_replicate] at run
  have hclear : Function.update out Port.partner [] = out := by
    change Function.update out Port.partner (out .partner) = out
    exact Function.update_eq_self ..
  rw [hclear] at run
  have hc := rowCost_le (w := w) i.isLt.le j.isLt.le
  have hj := j.isLt
  exact ⟨_, by omega, run⟩

end RAMTape.SortRow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortLayerRows
section
/-!
# Physical execution of a complete sorting layer

The fixed row traversal implements the local and cross-site comparators on
arbitrary five-word inputs. It preserves the input block, consumes exactly
the two exchange fields when the stride crosses sites, and accumulates the
selected records and every canonicality and outgoing-copy check.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary Boundary

variable {h d w : ℕ}

theorem recordVisit_all (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) (i : Word h) :
    recordVisit s v current send recv next sendTail recvTail flags i := by
  let cur := blockBytes (List.ofFn current)
  let output := pushed (selected s v current recv) next i.val
  let ss := pending s send sendTail i.val
  let rr := pending s recv recvTail i.val
  let fs := latched (checks s current send recv) flags i.val
  let data := bank v s.phase s.stride w cur output ss rr fs
  let rs := prepared s v i data ∘ rowPorts
  have hready := prepared_ready s v i current output ss rr fs
  change SortRow.Ready rs current i (peerIndex s i) (decide (s.stride < h)) (keepMin s v i) at hready
  change ∃ t ≤ _, SortRow.program.Runs t rs (SortRow.result rs _ _ _ _ _ _)
  have hs : rs .crossSend = pending s send sendTail i.val := rfl
  have hr : rs .crossReceive = pending s recv recvTail i.val := rfl
  by_cases hj : s.stride < h
  · rw [decide_eq_true hj] at hready
    have run := SortRow.program_local_runs rs current i (peerIndex s i) (keepMin s v i) hready
    simpa only [other, hj, ↓reduceIte, hs, hr, pending] using run
  · rw [decide_eq_false hj] at hready
    have hsend := hs.trans (pending_cross hj send sendTail i)
    have hrecv := hr.trans (pending_cross hj recv recvTail i)
    have run := SortRow.program_cross_runs rs current i (peerIndex s i) (keepMin s v i) (send i) (recv i)
      (pending s send sendTail (i.val+1)) (pending s recv recvTail (i.val+1)) hready hsend hrecv
    simpa only [other, hj, ↓reduceIte] using run


/-- Complete row traversal at the word width of the five-word record format. -/
theorem runs (_hw : 2 ≤ w) (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) :
    ∃ t ≤ budget h d w s.phase s.stride, program.Runs t
      (SortOffsets.idle (bank v s.phase s.stride w (blockBytes (List.ofFn current)) next
        (fieldsBefore s send sendTail) (fieldsBefore s recv recvTail) flags) h)
      (SortOffsets.idle (bank v s.phase s.stride w (blockBytes (List.ofFn current))
        ((blockBytes (List.ofFn (selected s v current recv))).reverse ++ next) sendTail recvTail
        ((List.ofFn (checks s current send recv)).reverse.flatten ++ flags)) h) :=
  runs_of_visits s v current send recv next sendTail recvTail flags
    (recordVisit_all s v current send recv next sendTail recvTail flags)

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteOutputClock
section


/-! # Running a fixed field-valued stack validator on its own literal prefix

The universal processor writes the whole field code at each accepting leaf.
That fixed extra cost is reserved once on a path, after the simulated stack
instructions. The named validator still enforces its prescribed fuel bound
on every input, including malformed metadata and padding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

variable {k : ℕ} {Q F : Type*} [Fintype Q] [Field F] [Fintype F]

/-- An accepting state in the ready phase supplies its value to the finite-field writer. -/
def phaseWeight (w : Q → F) : Phase k Q → F
  | .ready q => w q
  | _ => 0

/-- Literal tape table for the elementary field-valued stack interpreter. -/
noncomputable abbrev machine (code : StackCode (Fin k) Q) (w : Q → F) (start : Q) : Program :=
  FieldTape.machine (.ready start) (rows code) (phaseWeight w)

noncomputable abbrev physical (code : StackCode (Fin k) Q) (w : Q → F) (start : Q)
    (ticks : ℕ) (q : Q) (s : Stacks (Fin k)) : F :=
  FieldTape.value (.ready start) (rows code) (phaseWeight w) ticks (.ready q)
    (tapeList (packed s)) (tapeList [])

private theorem physical_step (code : StackCode (Fin k) Q) (w : Q → F) (start : Q)
    {t B ticks : ℕ} {q s r s'} (step : StackStep code q s r s') (size : (packed s).length+t+1 ≤ B)
    (clock : (t+1)*(6*B+4)+Fintype.card F ≤ ticks)
    (ih : ∀ left, (packed s').length+t ≤ B → t*(6*B+4)+Fintype.card F ≤ left →
      physical code w start left r s' = paths code w t r s') :
    physical code w start ticks q s = paths code w t r s' := by
  obtain ⟨d, hd, run⟩ := step_run code step
  have grow := step_size code step
  have bound : d ≤ 6*B+4 := by omega
  rw [Nat.succ_mul] at clock
  have he : ticks - d + d = ticks := by omega
  have hr := FieldTape.runs_value run (.ready start) (phaseWeight w) (ticks-d)
  rw [he] at hr
  exact hr.trans (ih _ (by omega) (by omega))

/-- Under the physical clock including the field-code trailer, every accepting stack
path has its prescribed field weight in the literal program. -/
theorem physical_eq (code : StackCode (Fin k) Q) (w : Q → F) (start : Q)
    (t : ℕ) (q : Q) (s : Stacks (Fin k)) (B ticks : ℕ)
    (stops : StopsWithin code t q s) (size : (packed s).length+t ≤ B)
    (clock : t*(6*B+4)+Fintype.card F ≤ ticks) :
    FieldTape.value (.ready start) (rows code) (phaseWeight w) ticks (.ready q)
      (tapeList (packed s)) (tapeList []) = paths code w t q s := by
  induction t generalizing q s ticks with
  | zero => exact stops.elim
  | succ t ih =>
    cases h : code q with
    | push i b r =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code w start (.push h) (by omega) clock (fun _ => ih _ _ _ stops)
    | pop i f =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code w start (.pop h) (by omega) clock (fun _ => ih _ _ _ stops)
    | goto r =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code w start (.goto h) (by omega) clock (fun _ => ih _ _ _ stops)
    | choose low high =>
      simp only [StopsWithin, h] at stops
      rw [Nat.succ_mul] at clock
      obtain ⟨ticks,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      rw [FieldTape.value_step _ _ _ _ _ _ _ (by omega)]
      simp only [rows, h, FieldTape.after, update_stay, paths]
      exact congrArg₂ (· + ·) (ih low s ticks stops.1 (by omega) (by omega))
        (ih high s ticks stops.2 (by omega) (by omega))
    | halt b =>
      rw [Nat.succ_mul] at clock
      obtain ⟨ticks,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      rw [FieldTape.value_step _ _ _ _ _ _ _ (by omega)]
      simp only [rows, h, FieldTape.after, phaseWeight, paths]

/-- The one-hot output is evaluated on a machine that includes its own transition table
in the word it reads. -/
theorem prefix_value (code : StackCode (Fin (k+1)) Q) (w : Q → F) (start : Q)
    (payload : Word) (T : ℕ) :
    let raw := programPrefix (machine code w start) ++ payload
    StopsWithin code T start (inputStacks raw) →
    T * (6*(raw.length+(k+1)+T)+4)+Fintype.card F ≤ raw.length^100 →
      FPath.U F raw.get = paths code w T start (inputStacks raw) := by
  intro raw stops clock
  rw [FieldTape.initial_value]
  have ht : tapeList (packed (inputStacks (k := k) raw)) = Turing.Tape.mk₁ (raw.map fun b => if b then 2 else 1) := by
    rw [packed_input]
    exact congrArg (fun r => Turing.Tape.mk' (Turing.ListBlank.mk []) r)
      (show Turing.ListBlank.mk (raw.map bit ++ List.replicate (k+1) 0) = Turing.ListBlank.mk (raw.map bit) from
        Quotient.sound (Or.inr ⟨k+1,rfl⟩))
  change FieldTape.value (.ready start) (rows code) (phaseWeight w) (raw.length^100) (.ready start)
    (Turing.Tape.mk₁ (raw.map fun b => if b then 2 else 1)) (tapeList []) = _
  rw [← ht]
  exact physical_eq code w start T start (inputStacks raw) (raw.length+(k+1)+T)
    (raw.length^100) stops (by simp [packed_input]) clock

variable {K S : Type} [Fintype K] [DecidableEq K] [Fintype S]

/-- The named-port validator embeds into the elementary tape interpreter with the same
input word, path weights and accepting multiplicities. -/
theorem prefix_named (input : K) (code : StackCode K S) (w : S → F) (start : S)
    (payload : Word) (T : ℕ) :
    let raw := programPrefix (machine (labeledCode input code) w start) ++ payload
    StopsWithin code T start (labeledInput input raw) →
    T*(6*(raw.length+(Fintype.card K+1)+T)+4)+Fintype.card F ≤ raw.length^100 →
      FPath.U F raw.get = paths code w T start (labeledInput input raw) := by
  intro raw stops clock
  have h := (stopsWithin_lift (target := labeledCode input code) (labeledPort input)
    (labeledPort_injective input) id (inputStacks raw) (fun _ => rfl) T start _).2 stops
  have hp := paths_lift (target := labeledCode input code) (w := w) (w' := w) (labeledPort input)
    (labeledPort_injective input) id (inputStacks raw) (fun _ => rfl) (fun _ => rfl) T start (labeledInput input raw)
  rw [installedInput] at h hp
  exact (prefix_value (labeledCode input code) w start payload T h clock).trans hp

/-- The fixed program that installs the length-dependent source fuel before the interpreter. -/
noncomputable def clockedMachine (input : K) (u : ℕ) (src : StackCode K S) (w : S → F) (start : S) : Program :=
  machine (labeledCode (TeamClocked.Port.user input) (TeamClocked.code input u src start))
    (clockWeight input u w) (.inl (TeamClocked.startup input u).body.entry)

/-- All sufficiently long physical inputs carrying this one prefix return the field-valued
source path sum with exactly the advertised source clock. The threshold is independent of
the number of processors, links and all payload values. -/
theorem eventually_prefix_value (input : K) (u : ℕ) (hu : 1 ≤ u) (hexp : 2*(u+2)+1 ≤ 100)
    (src : StackCode K S) (w : S → F) (start : S) :
    ∀ᶠ n : ℕ in atTop, ∀ payload : Word,
      let raw := programPrefix (clockedMachine input u src w start) ++ payload
      raw.length = n → FPath.U F raw.get = paths src w (n^u) start (labeledInput input raw) := by
  let ports := Fintype.card (TeamClocked.Port K)+1
  filter_upwards [TeamClocked.eventually_tape_clock (ports+Fintype.card F) u hu hexp] with n hclock
  intro payload raw hlen
  let T := 2*raw.length^u+2+TeamClocked.prepSteps u raw.length
  have ⟨hs,_⟩ := TeamClocked.stack_run input u src (fun _ => false) start raw
  have hv := clock_value input u src w start raw
  have h := prefix_named (TeamClocked.Port.user input) (TeamClocked.code input u src start)
    (clockWeight input u w) (.inl (TeamClocked.startup input u).body.entry) payload T hs
  change T*(6*(raw.length+ports+T)+4)+Fintype.card F ≤ raw.length^100 → _ at h
  rw [← hlen] at hclock ⊢
  change T*(6*(raw.length+(ports+Fintype.card F)+T)+4) ≤ raw.length^100 at hclock
  have ht : 1 ≤ T := by dsimp [T]; omega
  have hcard := Nat.mul_le_mul_right (Fintype.card F) ht
  rw [one_mul] at hcard
  exact (h (le_trans (by nlinarith only [hcard]) hclock)).trans hv

end FieldStack

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0194x2
section


-- SOURCE OAI.Computability.BorderVNP.FiniteOutputProduct
section
/-! # Local field multipliers in the finite-field processors

A fixed finite field is held in the finite control. Each local table lookup
can multiply the accumulator by the element attached to its selected control
label. Compiling the accumulator preserves the instruction count, and the
literal one-hot field machine realizes the resulting path products.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

variable {K Q : Type} [DecidableEq K] {F : Type*} [Field F] [Fintype F]

/-- Sum of the products of local field weights on the accepting paths. -/
def productPaths (c : StackCode K Q) (factor terminal : Q → F) : ℕ → Q → Stacks K → F
  | 0, _, _ => 0
  | t+1, q, s => factor q * (match c q with
    | .push k b r => productPaths c factor terminal t r (Function.update s k (b :: s k))
    | .pop k f => productPaths c factor terminal t (f (s k).head?) (Function.update s k (s k).tail)
    | .goto r => productPaths c factor terminal t r s
    | .choose l r => productPaths c factor terminal t l s + productPaths c factor terminal t r s
    | .halt b => if b then terminal q else 0)

/-- The field accumulator uses one of finitely many control states. Its numbering
works for fields in any type universe. -/
abbrev ProductState (Q : Type) (F : Type*) [Fintype F] := Q × Fin (Fintype.card F)

/-- Each transition carries its running product into the following control label. -/
noncomputable def productCode (c : StackCode K Q) (factor : Q → F) : StackCode K (ProductState Q F) :=
  fun x => (c x.1).rename id
    (fun q => (q, Fintype.equivFin F ((Fintype.equivFin F).symm x.2 * factor x.1)))

/-- The last instruction's factor and terminal output are included at an accepting halt. -/
noncomputable def productOutput (factor terminal : Q → F) (x : ProductState Q F) : F :=
  (Fintype.equivFin F).symm x.2 * factor x.1 * terminal x.1

/-- One elementary instruction suffices for each source instruction with field weight.
Branch multiplicities and the initial accumulator are retained exactly. -/
theorem productCode_value (c : StackCode K Q) (factor terminal : Q → F) (t : ℕ) (q : Q)
    (s : Stacks K) (acc : F) :
    paths (productCode c factor) (productOutput factor terminal) t (q,Fintype.equivFin F acc) s =
      acc * productPaths c factor terminal t q s := by
  induction t generalizing q s acc with
  | zero => simp [paths, productPaths]
  | succ t ih =>
    rw [paths, productPaths]
    cases h : c q <;> simp only [productCode, Equiv.symm_apply_apply, h, StackOp.rename,
      id_eq, Function.comp_apply, ih, productOutput]
    all_goals simp [mul_assoc, mul_add, mul_ite]

variable [Fintype K] [Fintype Q]

/-- A single fixed literal field program realizes the weighted local validator at
every sufficiently large processor length, including arbitrary link and advice bits. -/
theorem eventually_product_program (input : K) (u : ℕ) (hu : 1 ≤ u) (hexp : 2*(u+2)+1 ≤ 100)
    (src : StackCode K Q) (factor terminal : Q → F) (start : Q) :
    ∃ P : Program, ∀ᶠ n : ℕ in atTop, ∀ payload : Word,
      let raw := programPrefix P ++ payload
      raw.length = n → FPath.U F raw.get =
        productPaths src factor terminal (n^u) start (labeledInput input raw) := by
  let q := (start,Fintype.equivFin F 1)
  refine ⟨clockedMachine input u (productCode src factor) (productOutput factor terminal) q, ?_⟩
  filter_upwards [eventually_prefix_value input u hu hexp (productCode src factor)
    (productOutput factor terminal) q] with n compiled
  intro payload raw hlen
  simpa only [q, productCode_value, one_mul] using compiled payload hlen

end FieldStack

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteContraction
section
/-! # Exact finite-field contractions in §§7–8

The live contraction uses the actual field-valued universal program. A proposed
batch network is substituted at the same exterior slots but summed with an
independent internal assignment. Through adaptive packing the substituted
value becomes the sum of products of the contracted cell tables. Each routed
assignment of a fixed expansion term is counted once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing Packing Diagonal
open VPVNP.RAMTape VPVNP.UniversalMachine Filter
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

/-- The batched finite-field tensor of Theorem 3.4, as a bit tensor with one
external port per processor input bit. -/
noncomputable def tensorPower (F : Type*) [Field F] [Fintype F] (n r : ℕ)
    (x : Ports (fun _ : Fin r × Fin n => 1)) : F :=
  ∏ j : Fin r, FPath.U F (fun i => x (j,i) 0)

/-- Restrict the exterior bits of a recursively packed network to a particular
original copy. The remaining indices are its original terminal types and widths. -/
def copyPorts {P : Type} {bits : P → ℕ} (b K : ℕ) : (t : ℕ) →
    Ports (packWidth bits b K t) → PackPorts Unit b K t → Ports bits
  | 0, x, i => fun p => x (i.1,p)
  | t+1, x, i => copyPorts b K t (fun p => x (i.1,p)) i.2

omit [Fintype F] in
/-- Original copies inside a pack have independent internal indices. -/
theorem unshortened_copies {P : Type} {bits : P → ℕ} {D : ℕ}
    (B : ValuedPack F D bits) (b K t : ℕ) (x : Ports (packWidth bits b K t)) :
    (unshortened B b K t).tensor x =
      ∏ i : PackPorts Unit b K t, B.tensor (copyPorts b K t x i) := by
  induction t with
  | zero =>
    calc
      _ = ∏ i : Fin b, B.tensor (fun p => x (i,p)) :=
        Network.parallel_value (fun _ : Fin b => B.1) (fun _ => B.2) x
      _ = _ := by
        change _ = ∏ i : Fin b × Unit, B.tensor (fun p => x (i.1,p))
        rw [Fintype.prod_prod_type]
        simp
  | succ t ih =>
    calc
      _ = ∏ i : Fin K, (unshortened B b K t).tensor (fun p => x (i,p)) :=
        Network.parallel_value (fun _ : Fin K => (unshortened B b K t).1)
          (fun _ => (unshortened B b K t).2) x
      _ = _ := by
        change _ = ∏ i : Fin K × PackPorts Unit b K t, B.tensor (copyPorts b K t (fun p => x (i.1,p)) i.2)
        rw [Fintype.prod_prod_type]
        exact Finset.prod_congr rfl fun i _ => ih (fun p => x (i,p))

variable {n r D b K : ℕ}
abbrev unitBits (n r : ℕ) := fun _ : Fin r × Fin n => 1

/-- With one bit assignment for the shared live links, the exterior values of each
original network copy can be read by the same physical pin layout. -/
noncomputable def live {Wire : Type*} [Fintype Wire] (t : ℕ)
    (inputs : (Wire → Bool) → Ports (packWidth (unitBits n r) b K t)) : F :=
  ∑ links, ∏ team : PackPorts Unit b K t, tensorPower F n r (copyPorts b K t (inputs links) team)

/-- Substituting a network for each team preserves the live scalar contraction
if and only insofar as the network is used on inputs where the batched identity holds. -/
theorem live_eq_substituted {Wire : Type*} [Fintype Wire] (t : ℕ)
    (B : ValuedPack F D (unitBits n r))
    (computes : ∀ x, B.tensor x = tensorPower F n r x)
    (inputs : (Wire → Bool) → Ports (packWidth (unitBits n r) b K t)) :
    live t inputs = ∑ substitutedLinks, (unshortened B b K t).tensor (inputs substitutedLinks) := by
  apply Finset.sum_congr rfl
  intro links _
  rw [unshortened_copies]
  exact Finset.prod_congr rfl fun _ _ => (computes _).symm

/-- The exact adaptive history and its independently assigned cell interiors give
the substituted value in the finite-field model. No invertibility of any local
entry, including zero weights, is required. -/
theorem live_eq_cell_expansion {Wire Cell : Type} [Fintype Wire] [Fintype Cell] [DecidableEq Cell]
    (B : ValuedPack F D (unitBits n r)) (computes : ∀ x, B.tensor x = tensorPower F n r x)
    (t : ℕ) (select : ∀ l (child : Fin K → ValuedPack F D (packWidth (unitBits n r) b K l)),
      Shortening.History (parallelPacks child))
    (inputs : (Wire → Bool) → Ports (packWidth (unitBits n r) b K t)) :
    let epoch := fun l child => replacementProfiles (select l child)
    let H := packHistory (unshortened B b K 0) epoch t
    ∀ (cells : (h : H.Index) → (H.term h).1.Site → Cell)
      (pos : Cell → {x : EuclideanSpace ℝ (Fin D) // ‖x‖ ≤ 1}),
    live t inputs = ∑ links, ∑ h : H.Index,
      let pack := H.term h
      (pack.1.cellNetwork (cells h) pos).value (pack.1.cellTables (cells h) pos pack.2) (inputs links) := by
  intro epoch H cells pos
  rw [live_eq_substituted t B computes]
  apply Finset.sum_congr rfl
  intro links _
  rw [show (unshortened B b K t).tensor (inputs links) =
      ∑ h : H.Index, (H.term h).tensor (inputs links) from
    value_packHistory B epoch (exactEpoch_of_replacements select) t (inputs links)]
  exact Finset.sum_congr rfl fun h _ => (Network.value_cellNetwork _ _ _ _ _).symm

omit [Fintype F] in
/-- The routed header, two checked hops, and padding have exactly one compatible
physical assignment for each fixed contraction term. This also counts the unit term
with its single all-zero padding assignment. -/
theorem sum_routed {R : ℕ} (hR : 2 < R) (width : Fin R → Fin R → ℕ)
    {Header Pad : Type*}
    [Fintype (Routing.Messages hR width Header Pad)] (fixed : Routing.Block R)
    (header : Header) (high payload : Fin R → Fin R → ℕ → Bool) (v : F) :
    (∑ m : Routing.Messages hR width Header Pad,
      if Routing.Checks hR width fixed header high payload m then v else 0) = v := by
  obtain ⟨chosen,ok,unique⟩ := Routing.existsUnique_messages (Pad := Pad) hR width fixed header high payload
  have he m : Routing.Checks hR width fixed header high payload m ↔ m = chosen :=
    ⟨unique m, fun h => h ▸ ok⟩
  simp [he]

/-- Compile one weighted validator for every processor, with its own literal prefix
in the physical input, then evaluate the product over all team and link choices. -/
theorem native_contraction {Port State : Type} [DecidableEq Port] [Fintype Port] [Fintype State]
    (input : Port) (u : ℕ) (hu : 1 ≤ u) (hexp : 2*(u+2)+1 ≤ 100)
    (code : StackCode Port State) (factor terminal : State → F) (start : State) :
    ∃ program : Program, ∀ᶠ n : ℕ in atTop, ∀ (Wire Proc : Type) [Fintype Wire] [Fintype Proc]
      (layout : Proc → Fin n → InputSlot Empty Wire) (tails : Proc → List (InputSlot Empty Wire)),
      (∀ s, List.ofFn (layout s) = (programPrefix program).map InputSlot.literal ++ tails s) →
      (∑ links, ∏ proc, FPath.U F (fun j => (layout proc j).read Empty.elim links)) =
      ∑ links, ∏ proc, FieldStack.productPaths code factor terminal (n^u) start
        (StackCompiler.labeledInput input
          (programPrefix program ++ (tails proc).map (InputSlot.read Empty.elim links))) := by
  obtain ⟨program,hprog⟩ := FieldStack.eventually_product_program input u hu hexp code factor terminal start
  refine ⟨program,?_⟩
  filter_upwards [hprog] with n hn
  intro Wire Proc _ _ layout tails hprefix
  refine Finset.sum_congr rfl fun links _ => Finset.prod_congr rfl fun s _ => ?_
  let word := fun j => (layout s j).read Empty.elim links
  have hr : List.ofFn word = programPrefix program ++ (tails s).map (InputSlot.read Empty.elim links) := by
    change List.ofFn (InputSlot.read Empty.elim links ∘ layout s) = _
    rw [← List.map_ofFn, hprefix s, List.map_append, List.map_map]
    simp [InputSlot.read, Function.comp_def]
  have hlen := congrArg List.length hr.symm
  rw [List.length_ofFn] at hlen
  have h := hn ((tails s).map (InputSlot.read Empty.elim links)) hlen
  rw [← hr] at h ⊢
  change FPath.U F (List.ofFn word).get = _ at h
  simpa only [FPath.U_eq_paths, List.ofFn_get, List.length_ofFn, List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self] using h

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCellPower
section
/-! # Field powers from checked cell multiplicities

The weighted field validator reads the little-endian binary count at each
table position. A control state remembers the current base and squares it at
the next bit. The program scans each reported bit once and has no guesses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldPowers

open VPVNP.RAMTape

/-- Natural value of little-endian count bits. -/
def digits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2*digits bs

/-- Reading designated addresses from the assignment bank supplies exactly the
integer that the sparse cell checker compares with the actual multiplicity. -/
theorem digits_map (bank : ℕ → Bool) (indices : List ℕ) :
    digits (indices.map bank) = CellSparse.word bank indices := by
  induction indices with
  | nil => rfl
  | cons j js ih => cases h : bank j <;> simp [digits, CellSparse.word, h, ih]

/-- Descending table-position loop, bit reader, and weighted transition. -/
inductive State (k f : ℕ) where
  | visit (left : Fin (k+1))
  | read (idx : Fin k) (base : Fin f)
  | useBit (idx : Fin k) (base : Fin f) (bit : Bool)
  deriving DecidableEq, Fintype

variable {F : Type*} [Field F] [Fintype F] {k : ℕ}

/-- A fixed field position has one input stack carrying the bits of its reported count. -/
noncomputable def program (v : Fin k → F) : StackCode (Fin k) (State k (Fintype.card F))
  | .visit l => if h : l.val = 0 then .halt true else
      let i : Fin k := ⟨l.val-1, by have := l.isLt; omega⟩
      .goto (.read i (Fintype.equivFin F (v i)))
  | .read i base => .pop i (fun z => z.elim (.visit i.castSucc) (.useBit i base))
  | .useBit i base _ => .goto (.read i (Fintype.equivFin F ((Fintype.equivFin F).symm base ^ 2)))

/-- Only a set count bit contributes the current power of the field scalar. -/
noncomputable def factor : State k (Fintype.card F) → F
  | .useBit _ base true => (Fintype.equivFin F).symm base
  | _ => 1

private theorem read_loop (v : Fin k → F) (i : Fin k) (bits : List Bool) (fuel : ℕ)
    (base : F) (s : Stacks (Fin k)) (hs : s i = bits) :
    FieldStack.productPaths (program v) factor (fun _ => 1) (2*bits.length+1+fuel)
      (.read i (Fintype.equivFin F base)) s =
    base ^ digits bits * FieldStack.productPaths (program v) factor (fun _ => 1) fuel
      (.visit i.castSucc) (Function.update s i []) := by
  induction bits generalizing base s with
  | nil =>
    rw [show 2*List.length ([] : List Bool)+1+fuel = fuel+1 by simp; omega]
    simp [FieldStack.productPaths, program, factor, hs, digits]
  | cons b bs ih =>
    rw [show 2*(b::bs).length+1+fuel = (2*bs.length+1+fuel)+1+1 by simp; omega]
    simp only [FieldStack.productPaths, program, factor, hs, List.head?_cons, List.tail_cons,
      Option.elim_some, Equiv.symm_apply_apply, one_mul]
    rw [ih (base^2) (Function.update s i bs) (Function.update_self ..)]
    simp only [Function.update_idem, digits, pow_add, pow_mul, mul_assoc]
    cases b <;> simp

private theorem visit_step (v : Fin k → F) (i : Fin k) (s : Stacks (Fin k)) (fuel : ℕ) :
    FieldStack.productPaths (program v) factor (fun _ => 1) (2*(s i).length+2+fuel) (.visit i.succ) s =
    v i ^ digits (s i) * FieldStack.productPaths (program v) factor (fun _ => 1) fuel
      (.visit i.castSucc) (Function.update s i []) := by
  rw [show 2*(s i).length+2+fuel = (2*(s i).length+1+fuel)+1 by omega]
  simpa [FieldStack.productPaths, program, factor] using read_loop v i (s i) fuel (v i) s rfl

/-- With `j` remaining positions, the deterministic program takes two transitions per
bit and two per visited position, then one terminal instruction. -/
theorem visit_value (v : Fin k → F) (j : ℕ) (hj : j ≤ k) (s : Stacks (Fin k)) :
    let read : Fin j → Fin k := Fin.castLE hj
    FieldStack.productPaths (program v) factor (fun _ => 1)
      (1 + ∑ i : Fin j, (2*(s (read i)).length+2)) (.visit ⟨j,by omega⟩) s =
    ∏ i : Fin j, v (read i) ^ digits (s (read i)) := by
  induction j generalizing s with
  | zero => simp [FieldStack.productPaths, program, factor]
  | succ j ih =>
    dsimp only
    let p : Fin k := ⟨j,by omega⟩
    let hle : j ≤ k := by omega
    let r : Fin j → Fin k := Fin.castLE hle
    have cast₁ (i : Fin j) : Fin.castLE hj i.castSucc = r i := rfl
    have cast₂ : Fin.castLE hj (Fin.last j) = p := rfl
    have neq (i : Fin j) : r i ≠ p := by intro he; have hv := congrArg Fin.val he; exact i.isLt.ne hv
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [cast₁, cast₂]
    have he : (⟨j+1,by omega⟩ : Fin (k+1)) = p.succ := rfl
    rw [he, show 1 + ((∑ i : Fin j, (2*(s (r i)).length+2)) + (2*(s p).length+2)) =
      (2*(s p).length+2) + (1 + ∑ i : Fin j, (2*(s (r i)).length+2)) by omega, visit_step]
    have h := ih hle (Function.update s p [])
    change FieldStack.productPaths (program v) factor (fun _ => 1)
      (1 + ∑ i : Fin j, (2*((Function.update s p []) (r i)).length+2)) (.visit p.castSucc)
      (Function.update s p []) = ∏ i : Fin j, v (r i) ^ digits (Function.update s p [] (r i)) at h
    simp only [Function.update_of_ne (neq _)] at h
    rw [h,mul_comm]

/-- The full finite control computes the exact product of powers of all reported entries. -/
theorem evaluate (v : Fin k → F) (s : Stacks (Fin k)) :
    FieldStack.productPaths (program v) factor (fun _ => 1)
      (1 + ∑ i, (2*(s i).length+2)) (.visit (Fin.last k)) s =
      ∏ i, v i ^ digits (s i) := visit_value v k le_rfl s

end FieldPowers

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCellEntries
section
/-! # Exact cell factors from the sparse directory

A finite-field table entry is named by its position in a fixed field table.
The cell validates every proposed multiplicity, including that of a zero scalar.
The independently checked count bits then give the product of precisely the
selected entries, without expanding a shared table description in the advice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldPowers

open CellSparse
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

/-- Look up a finite scalar position. Unallocated positions have value zero. -/
def entry {k : ℕ} (v : Fin k → F) (i : ℕ) : F :=
  if hi : i < k then v ⟨i,hi⟩ else 0

omit [Fintype F] in
theorem prod_counted {k : ℕ} (v : Fin k → F) (ids : List ℕ) (h : ∀ j ∈ ids, j < k) :
    (ids.map (entry v)).prod = ∏ i, v i ^ ids.count i.val := by
  induction ids with
  | nil => simp
  | cons j ids ih =>
    have hj : j < k := h j (by simp)
    let p : Fin k := ⟨j,hj⟩
    have hi := ih (fun z hz => h z (by simp [hz]))
    have factors (i : Fin k) : v i ^ (j::ids).count i.val =
        (if i = p then v i else 1) * v i ^ ids.count i.val := by
      by_cases he : i = p
      · subst i; simp [p, pow_succ, mul_comm]
      · have hn : j ≠ i.val := fun hh => he (Fin.ext hh.symm)
        simp [hn, he]
    simp only [List.map_cons, List.prod_cons, hi, factors, Finset.prod_mul_distrib,
      Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    simp [p, entry, hj]

/-- The sparse checker validates every exponent used by the actual finite-state
power scanner. The result equals the direct product of all observed table positions. -/
theorem checked_count_product (D : Directory) (bank : ℕ → Bool)
    (v : Fin D.reportedCounts.length → F) (obs : List (Bool × Option ℕ))
    (h : countsValid bank D.reportedCounts obs) :
    let counts := fun i : Fin D.reportedCounts.length => D.reportedCounts[i].map bank
    FieldStack.productPaths (program v) factor (fun _ => 1)
      (1 + ∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts =
      ((obs.filterMap Prod.snd).map (entry v)).prod := by
  intro counts
  rw [evaluate, prod_counted v _ h.1]
  apply Finset.prod_congr rfl
  intro i _
  rw [show digits (counts i) = (obs.filterMap Prod.snd).count i.val from
    (digits_map bank D.reportedCounts[i]).trans (h.2 i).symm]

/-- The cell's signed flags times the scanner output reproduce the full field product.
A missing row or invalid declaration contributes zero. -/
theorem cell_weight (D : Directory) (bank : ℕ → Bool) (v : Fin D.reportedCounts.length → F) :
    let counts := fun i : Fin D.reportedCounts.length => D.reportedCounts[i].map bank
    (D.weight bank : F) * FieldStack.productPaths (program v) factor (fun _ => 1)
      (1 + ∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts =
    (D.observations bank).elim 0 (fun obs =>
      if (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs then
        (if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1) * ((obs.filterMap Prod.snd).map (entry v)).prod
      else 0) := by
  intro counts
  unfold Directory.weight
  cases he : D.observations bank with
  | none => simp
  | some obs =>
    by_cases hv : (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs
    · have h := checked_count_product D bank v obs hv.2
      change FieldStack.productPaths _ _ _ _ _ counts = _ at h
      rw [h]
      cases hs : (obs.map Prod.fst).foldl Bool.xor false <;> simp [hv.2, hs]
    · simp [hv]

end FieldPowers

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedFieldWeight
section
/-! # Field interpretation of a sparse site's local observations

Successful factor observations contribute their joint sign and one scalar for
each selected gadget position. This uses the field product in the cell entry
processor's evaluation formula.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

/-- Field interpretation of a successful sequence of local box observations. -/
def fieldWeight {K : Type*} [Field K] (values : ℕ → K) (obs : List (Bool × Option ℕ)) : K :=
  (if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1) * ((obs.filterMap Prod.snd).map values).prod

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellAddressRead
section
/-! # Absolute addresses on the actual assignment stack

The private stack begins with canonical internal wires, followed by the site
staging slabs. Supplied bits follow these guesses. Equality and profile rows
can reference any wire using a single base plus its lane number.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing CellSparse

open scoped Classical

variable {D m n s : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (aux : N.Site → ℕ)

/-- The supplied external block starts directly after all guessed words. -/
noncomputable def externalBase : ℕ := guessedSize N cell c + siteSize N cell c aux

/-- Absolute address of the first lane of a cable read by a fine site. -/
noncomputable def wireBase (v : {v : N.Site // cell v = c})
    (e : {e : N.Edge // N.src e = v.val ∨ N.dst e = v.val}) : ℕ :=
  if h : cell (N.src e.val) = cell (N.dst e.val) then
    CellSlabs.start (guessedRow N cell c edgeID) (fun u => N.width u.val)
      ⟨e.val, ends N cell c v.property e.property h⟩
  else externalBase N cell c aux + CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
    (.inl ⟨⟨e.val,h⟩, incidence N cell c v.property e.property⟩)

/-- Absolute start address of an attached argument port. -/
noncomputable def portBase (v : {v : N.Site // cell v = c}) (p : {p : P // N.attach p = v.val}) : ℕ :=
  externalBase N cell c aux + CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
    (.inr ⟨p.val, (congrArg cell p.property).trans v.property⟩)

/-- Physical bit order at the start of the local checker. -/
noncomputable def bank (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c aux) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) : List Bool :=
  List.ofFn g ++ (List.ofFn a ++ List.ofFn x)

private theorem read_external (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c aux) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (i : Fin (suppliedSize N cell c)) :
    lookup (bank N cell c aux g a x) (externalBase N cell c aux + i.val) = x i := by
  simp only [bank,externalBase,Nat.add_assoc,lookup_after_prefix]
  simpa only [List.append_nil] using lookup_prefix x [] i

/-- Cable reads by the private machine use the shared guessed word or the appropriate crossing endpoint. -/
theorem wire_at (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c aux) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (v : {v : N.Site // cell v = c})
    (e : {e : N.Edge // N.src e = v.val ∨ N.dst e = v.val}) (i : Fin (N.width e.val)) :
    lookup (bank N cell c aux g a x) (wireBase N cell c edgeID portID aux v e + i.val) =
      (wire N cell c edgeID portID v e i).elim g x := by
  by_cases h : cell (N.src e.val) = cell (N.dst e.val)
  · simp only [wireBase,wire,h,dite_true]
    exact lookup_prefix g (List.ofFn a ++ List.ofFn x) (CellSlabs.ordinal (guessedRow N cell c edgeID)
      (fun u => N.width u.val) ⟨⟨e.val,ends N cell c v.property e.property h⟩,i⟩)
  · simp only [wireBase,wire,h,dite_false,Sum.elim_inr,Nat.add_assoc]
    exact read_external N cell c aux g a x (suppliedOrdinal N cell c edgeID portID
      (.inl ⟨⟨e.val,h⟩,incidence N cell c v.property e.property⟩) i)

/-- An attached argument port reads the supplied value on every lane. -/
theorem port_at (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c aux) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (v : {v : N.Site // cell v = c})
    (p : {p : P // N.attach p = v.val}) (i : Fin (bits p.val)) :
    lookup (bank N cell c aux g a x) (portBase N cell c edgeID portID aux v p + i.val) =
      x (port N cell c edgeID portID v p i) := by
  rw [portBase, Nat.add_assoc]
  exact read_external N cell c aux g a x (port N cell c edgeID portID v p i)

/-- Absolute address of a site staging bit in the macro's lookup language. -/
theorem site_at (siteID : N.Site ↪ Fin s) (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c aux) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (v : {v : N.Site // cell v = c}) (i : Fin (aux v.val)) :
    lookup (bank N cell c aux g a x) (siteBase N cell c siteID aux v + i.val) =
      siteWords N cell c siteID aux a v i := by
  rw [bank,siteBase,Nat.add_assoc,lookup_after_prefix]
  exact lookup_prefix a (List.ofFn x) (CellSlabs.ordinal
    (((Function.Embedding.subtype _).trans siteID).trans Fin.valEmbedding) (fun v => aux v.val) ⟨v,i⟩)

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellWireView
section
/-! # Viewing one cell's physical wire inputs as a network assignment

Every incident edge has one unambiguous word, supplied at a crossing or
guessed at an internal wire. Extending these words by zero away from the
cell provides a full network assignment with exactly the local checker reads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing
open scoped Classical

variable {D m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {C : Type} (cell : N.Site → C) (c : C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Complete the physical cable words at this cell to an assignment on the full layout. -/
noncomputable def assignment (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) : N.Assignment := fun e k =>
  if hi : cell (N.src e) = c ∧ cell (N.dst e) = c then
    guessedWords N cell c edgeID g ⟨e,hi⟩ k
  else if ho : cell (N.src e) = c ∨ cell (N.dst e) = c then
    let cross : cell (N.src e) ≠ cell (N.dst e) := fun h => hi (by rcases ho with h'|h' <;> simp_all)
    suppliedWords N cell c edgeID portID x (.inl ⟨⟨e,cross⟩,ho⟩) k
  else false

/-- Every original site in the cell sees the completed assignment at every incident bit. -/
theorem assignment_wire (g : Fin (guessedSize N cell c) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (v : {v : N.Site // cell v = c}) (e : {e : N.Edge // N.src e = v.val ∨ N.dst e = v.val})
    (k : Fin (N.width e.val)) :
    (wire N cell c edgeID portID v e k).elim g x = assignment N cell c edgeID portID g x e.val k := by
  have hv : cell (N.src e.val) = c ∨ cell (N.dst e.val) = c := e.property.imp
    (fun h => (congrArg cell h).trans v.property) (fun h => (congrArg cell h).trans v.property)
  by_cases hs : cell (N.src e.val) = cell (N.dst e.val)
  · have hi : cell (N.src e.val) = c ∧ cell (N.dst e.val) = c := by rcases hv with h|h <;> simp_all
    simp only [assignment,dite_eq_left hi,wire,dite_eq_left hs]
    rfl
  · have hi : ¬ (cell (N.src e.val) = c ∧ cell (N.dst e.val) = c) := fun h => hs (h.1.trans h.2.symm)
    simp only [assignment,dite_eq_right hi,dite_eq_left hv,wire,dite_eq_right hs,Sum.elim_inr]
    rfl

/-- A local bank lookup at the canonical cable base reads this full assignment. -/
theorem assignment_at (aux : N.Site → ℕ) (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c aux) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (v : {v : N.Site // cell v = c}) (e : {e : N.Edge // N.src e = v.val ∨ N.dst e = v.val})
    (k : Fin (N.width e.val)) :
    CellSparse.lookup (bank N cell c aux g a x) (wireBase N cell c edgeID portID aux v e + k.val) =
      assignment N cell c edgeID portID g x e.val k :=
  (wire_at N cell c edgeID portID aux g a x v e k).trans (assignment_wire N cell c edgeID portID g x v e k)

/-- Complete the actual external port inputs of a cell by zero at other cells. -/
noncomputable def external (x : Fin (suppliedSize N cell c) → Bool) : Ports bits := fun p k =>
  if h : cell (N.attach p) = c then suppliedWords N cell c edgeID portID x (.inr ⟨p,h⟩) k else false

/-- The exterior word read at an attached argument port agrees with its physical
address in the supplied bit block. -/
theorem external_port (x : Fin (suppliedSize N cell c) → Bool) (v : {v : N.Site // cell v = c})
    (p : {p : P // N.attach p = v.val}) (k : Fin (bits p.val)) :
    x (port N cell c edgeID portID v p k) = external N cell c edgeID portID x p.val k := by
  have h := (congrArg cell p.property).trans v.property
  rw [external,dite_eq_left h]
  rfl

/-- Lookup at the external base yields the completed external-port assignment. -/
theorem external_at (aux : N.Site → ℕ) (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c aux) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (v : {v : N.Site // cell v = c}) (p : {p : P // N.attach p = v.val}) (k : Fin (bits p.val)) :
    CellSparse.lookup (bank N cell c aux g a x) (portBase N cell c edgeID portID aux v p + k.val) =
      external N cell c edgeID portID x p.val k :=
  (port_at N cell c edgeID portID aux g a x v p k).trans (external_port N cell c edgeID portID x v p k)

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDenseNames
section
/-! # Dense physical layouts behind sparse descriptor arrays

Static rectangles reserve slots for two hooks and a retained cable. A given history uses
only the slots whose cable constructors occur. Order real cables by their stable row IDs
and relabel them by their rank among those rows. This changes neither the tensor nor either
local record count. It also makes sorting by sparse row ID agree with the geometric allocator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening Shortening.SeedIntervals
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M)

/-- Increasing rank among the occupied sparse cable slots. -/
noncomputable def denseRank : N.Edge ≃ Fin (Fintype.card N.Edge) :=
  letI := LinearOrder.lift' rows rows.injective
  (Fintype.orderIsoFinOfCardEq N.Edge rfl).symm.toEquiv

/-- Comparing dense ranks is exactly comparing the stable sparse row IDs. -/
theorem denseRank_lt (e f : N.Edge) :
    denseRank N rows e < denseRank N rows f ↔ rows e < rows f := by
  let _ := LinearOrder.lift' rows rows.injective
  exact (Fintype.orderIsoFinOfCardEq N.Edge rfl).symm.lt_iff_lt

/-- Physical presentation containing one edge per occupied descriptor row. -/
noncomputable abbrev denseLayout : Network D P bits :=
  layout N (denseRank N rows).toEmbedding (fun i => N.src ((denseRank N rows).symm i))

/-- Maps a real cable to its unique edge in the reordered physical presentation. -/
noncomputable def denseSlot : N.Edge ≃ (denseLayout N rows).Edge := slotEquiv N (denseRank N rows)

/-- The physical allocator compares cables in public sparse array order. -/
theorem denseName_lt (e f : N.Edge) :
    cableName (denseLayout N rows) (denseSlot N rows e) <
      cableName (denseLayout N rows) (denseSlot N rows f) ↔ rows e < rows f := by
  rw [denseSlot,slotEquiv_apply,slotEquiv_apply,cableName_slot,cableName_slot]
  exact denseRank_lt N rows e f

/-- Reordering the real cable records preserves the tensor on every exterior input. -/
theorem value_denseLayout {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports bits) :
    (denseLayout N rows).value (tables N (denseRank N rows).toEmbedding
      (fun i => N.src ((denseRank N rows).symm i)) T) x = N.value T x :=
  value_layout N _ _ T x

/-- Both expanded and public local resource counts agree at every set of sites. -/
theorem localRecords_denseLayout [Fintype P] (expanded : Bool)
    (prior payload : N.Site → ℕ) (test : N.Site → Prop) :
    localRecords (denseLayout N rows) expanded prior payload test =
      localRecords N expanded prior payload test := by
  classical
  let L := denseLayout N rows
  let e := denseSlot N rows
  have edges (old : N.Edge → N.Site) (new : L.Edge → L.Site)
      (eq : ∀ i, new (e i) = old i) :
      testedWidth (fun i => recordCost expanded (L.width i)) (fun i => test (new i)) =
        testedWidth (fun i => recordCost expanded (N.width i)) (fun i => test (old i)) := by
    unfold testedWidth
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    change (if test (new (e i)) then recordCost expanded (L.width (e i)) else 0) =
      (if test (old i) then recordCost expanded (N.width i) else 0)
    rw [eq i, show L.width (e i) = N.width i from width_slot N _ _ i]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
    (edges N.src L.src (fun i => src_slot N _ _ i)))
    (edges N.dst L.dst (fun i => dst_slot N _ _ i))) rfl

/-- The ordinal at the first bit of a live cable is the sum of preceding equal-bin
widths in the sparse array. Empty reserved rows contribute zero. -/
theorem denseOffset {A : Type} (bin : N.Edge → Option A) (a : A) (e : N.Edge) :
    cableOffset (denseLayout N rows) (bin ∘ (denseSlot N rows).symm) a (denseSlot N rows e) =
      ∑ f, if bin f = some a ∧ rows f < rows e then N.width f else 0 := by
  classical
  rw [cableOffset_eq_sum, ← (denseSlot N rows).sum_comp]
  apply Finset.sum_congr rfl
  intro f _
  change (if bin ((denseSlot N rows).symm (denseSlot N rows f)) = some a ∧
      cableName (denseLayout N rows) (denseSlot N rows f) <
        cableName (denseLayout N rows) (denseSlot N rows e)
    then (denseLayout N rows).width (denseSlot N rows f) else 0) = _
  rw [Equiv.symm_apply_apply]
  by_cases h : bin f = some a ∧ rows f < rows e
  · have hh := And.intro h.1 ((denseName_lt N rows f e).mpr h.2)
    rw [ite_eq_left h, ite_eq_left hh]
    exact width_slot N _ _ f
  · have hh : ¬(bin f = some a ∧ cableName (denseLayout N rows) (denseSlot N rows f) <
        cableName (denseLayout N rows) (denseSlot N rows e)) :=
      fun t => h ⟨t.1,(denseName_lt N rows f e).mp t.2⟩
    rw [ite_eq_right h,ite_eq_right hh]

end Packing.Names

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTaggedRound
section
/-! # Actual public pool splitting and simultaneous profile insertion on tagged boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening SeedIntervals Packing MvPolynomial
open scoped BigOperators Classical

variable {D m b : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ}
    {Team Param Gadget E : Type*} [Field E]
variable (src : Pack D P bits (Entry Param Gadget))
    {A : Type} [Fintype A] (bin : src.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- The physical interval decomposition used by the seed pools. -/
noncomputable def roundPieces : Pack D P bits (Entry Param Gadget) :=
  ⟨src.layout.bands (label src.layout bin perm m),
    src.layout.bandTables (label src.layout bin perm m) src.table⟩

/-- Use-bit readback in the same sparse cable rows selected by the seed allocator. -/
noncomputable def roundPieceWords [Fintype Team] [Fintype Param]
    (words : PowerWords Team Param Gadget b src.layout src.table) :
    PowerWords Team Param Gadget b (roundPieces src bin perm m).layout
      (roundPieces src bin perm m).table where
  site := words.site
  selected := src.layout.bandTables (label src.layout bin perm m) words.selected
  located v _ _ w h := words.located v _ _ w h
  exact v _ _ := words.exact v _ _

variable {m} (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    (positive : src.layout.Edge → Bool) (first : Fin D × Bool)

/-- The output network and its tagged factors for one attained public count tuple. -/
noncomputable def roundTags (q : ProfileCounts e (blocks src.layout bin perm m)) :
    Pack D P bits (Entry Param Gadget) :=
  seedTags (roundPieces src bin perm m) e position (blocks src.layout bin perm m)
    (partition src.layout bin perm m) (bundle src.layout bin perm m positive) first q

/-- The integer row names and intervals in the output agree with the actual
field-valued shortening step used by the geometric recursion. -/
theorem roundTags_layout (fieldTable : src.layout.Tables E)
    (q : ProfileCounts e (blocks src.layout bin perm m)) :
    (roundTags src bin perm e position positive first q).layout =
      (CombiningStep.output e ⟨src.layout,fieldTable⟩ bin perm positive first q).layout := rfl

/-- Every tagged input gives a genuine exact sum of the tagged outputs in
the parameter polynomial ring. The identity uses precisely the same choices
as the public geometry, which consults the row names and widths. -/
theorem roundTags_sum (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i)
    (x : Ports bits) :
    (interpretPack values src).tensor x =
      ∑ q, (interpretPack values (roundTags src bin perm e position positive first q)).tensor x :=
  (src.layout.value_bands (label src.layout bin perm m) (interpretPack values src).table x).symm.trans
    (sum_seedTags (roundPieces src bin perm m) e position _ _ _ first values lookup x)

/-- Reading the original parameter bits from the current boxes remains
valid after this particular combining round, including cuts of old gadgets. -/
noncomputable def roundWords [Fintype Team] [Fintype Param]
    (words : PowerWords Team Param Gadget b src.layout src.table)
    (q : ProfileCounts e (blocks src.layout bin perm m)) :
    PowerWords Team Param Gadget b (roundTags src bin perm e position positive first q).layout
      (roundTags src bin perm e position positive first q).table :=
  seedWords (roundPieces src bin perm m) e position _ _ _ first q (roundPieceWords src bin perm m words)

/-- Removing unused sparse row names preserves the local readback at the
original host sites and introduces no extra slot or scalar occurrence. -/
noncomputable def denseWords [Fintype Team] [Fintype Param]
    {M : ℕ} (rows : src.layout.Edge ↪ Fin M)
    (words : PowerWords Team Param Gadget b src.layout src.table) :
    PowerWords Team Param Gadget b (Names.denseLayout src.layout rows)
      (Names.tables src.layout (Names.denseRank src.layout rows).toEmbedding
        (fun i => src.layout.src ((Names.denseRank src.layout rows).symm i)) src.table) where
  site := words.site
  selected := Names.tables src.layout (Names.denseRank src.layout rows).toEmbedding
    (fun i => src.layout.src ((Names.denseRank src.layout rows).symm i)) words.selected
  located v _ _ w h := words.located v _ _ w h
  exact v _ _ := words.exact v _ _

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenStaticRows
section
/-!
# Static row numbers for one sewn profile output

Reserve three rectangles over the old cable bands: source hooks, destination
hooks, and retained bands. The new seed cables have one fixed bank rectangle
per seed. These names and capacities are independent of the public histogram.
Unused candidate rows may be padded by the stable-name network presentation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

def appendRows {X Y : Type} {n m : ℕ} (x : X ↪ Fin n) (y : Y ↪ Fin m) :
    X ⊕ Y ↪ Fin (n+m) := (x.sumMap y).trans finSumFinEquiv.toEmbedding

def rectRows {X Y : Type} {n m : ℕ} (x : X ↪ Fin n) (y : Y ↪ Fin m) :
    X × Y ↪ Fin (n*m) := (x.prodMap y).trans finProdFinEquiv.toEmbedding

/-- Static band number: tail zero, then a residual and a matched prefix per axis. -/
def bandRow (D : ℕ) : Band D ↪ Fin (2*D+1) where
  toFun
    | none => ⟨0,by omega⟩
    | some (d,false) => ⟨2*d.val+1,by omega⟩
    | some (d,true) => ⟨2*d.val+2,by omega⟩
  inj' := by
    rintro (_ | ⟨i,b⟩) (_ | ⟨j,c⟩) h
    · rfl
    · cases c <;> have he := congrArg Fin.val h <;> dsimp at he <;> omega
    · cases b <;> have he := congrArg Fin.val h <;> dsimp at he <;> omega
    · cases b <;> cases c <;> have he := congrArg Fin.val h <;> dsimp at he
      all_goals first | omega | (congr 3; apply Fin.ext; omega)

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed site template shared by all multiplicities and all histogram tuples. -/
abbrev TemplateSite := Unit ⊕ (Fin D × Bool) ⊕ Σ a, (e.net a).Site

/-- Fixed cable template shared by all multiplicities and all histogram tuples. -/
abbrev TemplateEdge := (Fin D × Bool) ⊕ (Fin e.count × (Fin D × Bool)) ⊕ Σ a, (e.net a).Edge

variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- Site tags in a sewn output, independent of any chosen histogram. -/
abbrev SiteShape (A : Type) := p.layout.Site ⊕ Σ _ : A, TemplateSite e

/-- Cable tags in a sewn output, including both old cut slots and the retained old bands. -/
noncomputable abbrev EdgeShape :=
  let L := layout p.layout bin perm m
  let t := partition p.layout bin perm m
  L.CutPorts t.selected ⊕ {c : L.Edge // c ∉ t.selected} ⊕ Σ _ : A, TemplateEdge e

variable {nSites nEdges nSeeds : ℕ}

/-- Site-row capacity: one row per old site plus the fixed bank template for each seed. -/
abbrev siteCapacity (old seeds : ℕ) := old + seeds * Fintype.card (TemplateSite e)

/-- Cable-row capacity: three band rectangles plus a fixed cable template for each seed. -/
abbrev edgeCapacity (old seeds : ℕ) :=
  let r := old * (2*D+1)
  (r+r) + (r+seeds * Fintype.card (TemplateEdge e))

omit [NeZero D] in
/-- The rectangular cable capacity grows linearly with the numbers of old records and seeds. -/
theorem edgeCapacity_eq (old seeds : ℕ) : edgeCapacity e old seeds =
    3*(2*D+1)*old + Fintype.card (TemplateEdge e)*seeds := by unfold edgeCapacity; ring

/-- Injective static site-row names. Only the fixed paid-identity template is enumerated. -/
noncomputable def siteRows (old : p.layout.Site ↪ Fin nSites) (seed : A ↪ Fin nSeeds) :
    SiteShape e p A ↪ Fin (siteCapacity e nSites nSeeds) :=
  appendRows old ((Equiv.sigmaEquivProd A (TemplateSite e)).toEmbedding.trans
    (rectRows seed (Fintype.equivFin (TemplateSite e)).toEmbedding))

/-- Injective static cable-row names. Choosing new multiplicities never renumbers old or new records. -/
noncomputable def edgeRows (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds) :
    EdgeShape e p bin perm ↪ Fin (edgeCapacity e nEdges nSeeds) :=
  let t := partition p.layout bin perm m
  let r := rectRows old (bandRow D)
  let selected := (Function.Embedding.subtype (fun c => c ∈ t.selected)).trans r
  let retained := (Function.Embedding.subtype (fun c => c ∉ t.selected)).trans r
  let bank := (Equiv.sigmaEquivProd A (TemplateEdge e)).toEmbedding.trans
    (rectRows seed (Fintype.equivFin (TemplateEdge e)).toEmbedding)
  appendRows (appendRows selected selected) (appendRows retained bank)

variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- Every actual output uses these same site and cable shapes. -/
theorem output_shape :
    (output e p bin perm positive first q).layout.Site = SiteShape e p A ∧
      (output e p bin perm positive first q).layout.Edge = EdgeShape e p bin perm := ⟨rfl,rfl⟩

/-- Static public edge rows supplied directly to the padded stable-name adapter. -/
noncomputable abbrev outputRows (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds) :
    (output e p bin perm positive first q).layout.Edge ↪ Fin (edgeCapacity e nEdges nSeeds) :=
  edgeRows e p bin perm old seed

/-- The next allocator reads these exact row integers from the padded output presentation. -/
theorem next_cableName (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
    (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (c : EdgeShape e p bin perm) :
    let L := (output e p bin perm positive first q).layout
    let rows := outputRows e p bin perm positive first q old seed
    cableName (Packing.Names.layout L rows dummy) (Packing.Names.slot L rows c) =
      (edgeRows e p bin perm old seed c).val :=
  Packing.Names.cableName_slot _ _ _ _

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenStaticRowsAccess
section
/-!
# Accessing the static rows of the sewn pack

Old intervals retain their own sites. Each chosen prefix supplies one hook
at each old end, terminating at the appropriate signed terminal in the
seed bank. Inside the bank the endpoints are fixed and only widths depend
on the histogram counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable {nSites nEdges nSeeds : ℕ}
variable (oldSite : p.layout.Site ↪ Fin nSites) (oldEdge : p.layout.Edge ↪ Fin nEdges)
variable (seed : A ↪ Fin nSeeds)

/-- Arithmetic address of an interval in the old-band rectangle. -/
def bandAddress (c : p.layout.Edge × Band D) : ℕ := (bandRow D c.2).val + (2*D+1)*(oldEdge c.1).val

omit [NeZero D] [Fintype A] in
/-- Static site names keep the old site numbers and shift seed sites into fixed bank rectangles. -/
theorem siteRow_old (v : p.layout.Site) :
    (siteRows e p oldSite seed (.inl v)).val = (oldSite v).val := rfl

omit [NeZero D] [Fintype A] in
/-- Arithmetic address of a seed's site in the fixed paid bank. -/
theorem siteRow_seed (a : A) (v : TemplateSite e) :
    (siteRows e p oldSite seed (.inr ⟨a,v⟩)).val =
      nSites + ((Fintype.equivFin (TemplateSite e) v).val + Fintype.card (TemplateSite e)*(seed a).val) := rfl

/-- Every selected cable has exactly these two reserved hook addresses. -/
theorem hookRows (c : ↥((partition p.layout bin perm m).selected)) :
    (edgeRows e p bin perm oldEdge seed (.inl (.inl c))).val = bandAddress p oldEdge c.val ∧
      (edgeRows e p bin perm oldEdge seed (.inl (.inr c))).val =
        nEdges*(2*D+1) + bandAddress p oldEdge c.val := ⟨rfl,rfl⟩

/-- Arithmetic address of an unselected band, after both hook rectangles. -/
theorem retainedRow (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}) :
    (edgeRows e p bin perm oldEdge seed (.inr (.inl c))).val =
      (nEdges*(2*D+1)+nEdges*(2*D+1)) + bandAddress p oldEdge c.val := rfl

/-- Arithmetic address of a bank edge, after the two hook rectangles and retained-band rectangle. -/
theorem bankRow (a : A) (c : TemplateEdge e) :
    (edgeRows e p bin perm oldEdge seed (.inr (.inr ⟨a,c⟩))).val =
      (nEdges*(2*D+1)+nEdges*(2*D+1)) + (nEdges*(2*D+1) +
        ((Fintype.equivFin (TemplateEdge e) c).val + Fintype.card (TemplateEdge e)*(seed a).val)) := rfl

/-- Fixed initial site of a selector spoke, bank feeder, or original paid-network wire. -/
def templateSrc : TemplateEdge e → TemplateSite e
  | .inl _ => .inl ()
  | .inr (.inl (_,u)) => .inr (.inl u)
  | .inr (.inr ⟨a,z⟩) => .inr (.inr ⟨a,(e.net a).src z⟩)

/-- Fixed destination site of a selector spoke, bank feeder, or original paid-network wire. -/
def templateDst : TemplateEdge e → TemplateSite e
  | .inl u => .inr (.inl u)
  | .inr (.inl (a,u)) => .inr (.inr ⟨a,(e.net a).attach u⟩)
  | .inr (.inr ⟨a,z⟩) => .inr (.inr ⟨a,(e.net a).dst z⟩)

/-- The exact width formula for the three cable kinds in a bank template. -/
def templateWidth (j : ℕ) (histogram : Fin e.count → ℕ) : TemplateEdge e → ℕ
  | .inl _ => j * Nat.clog 2 e.count
  | .inr (.inl (a,_)) => histogram a * m
  | .inr (.inr ⟨a,z⟩) => histogram a * (e.net a).width z

variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- Source, destination and width accessors for retained old bands in the actual sewn layout. -/
theorem retained_fields
    (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}) :
    let L := (output e p bin perm positive first q).layout
    let z : L.Edge := .inr (.inl c)
    L.src z = .inl (p.layout.src c.val.1) ∧ L.dst z = .inl (p.layout.dst c.val.1) ∧
      L.width z = (layout p.layout bin perm m).width c.val := ⟨rfl,rfl,rfl⟩

/-- All bank endpoint and width columns come from the fixed template and actual public histogram. -/
theorem bank_fields (a : A) (u : TemplateEdge e) :
    let L := (output e p bin perm positive first q).layout
    let z : L.Edge := .inr (.inr ⟨a,u⟩)
    L.src z = .inr ⟨a,templateSrc e u⟩ ∧ L.dst z = .inr ⟨a,templateDst e u⟩ ∧
      L.width z = templateWidth e (blocks p.layout bin perm m a) (q a).val u := by
  rcases u with _ | ⟨u,v⟩ | ⟨u,z⟩ <;> exact ⟨rfl,rfl,rfl⟩

/-- The global hook name of one concrete selected cable endpoint. -/
noncomputable def seedHook (a : A) (d : Fin D) (c : {c : p.layout.Edge // bin c = some (perm d a)})
    (source : Bool) : EdgeShape e p bin perm :=
  .inl ((partition p.layout bin perm m).includePort a (cutSlot p.layout bin perm m a d c source))

/-- The public endpoint row gives the exact attachment sites and width of its sewn hook.
In particular no inverse search over the selected cables is needed at a terminal. -/
theorem hook_fields (binName : A → ℕ) (a : A) (d : Fin D)
    (c : {c : p.layout.Edge // bin c = some (perm d a)}) (source : Bool) :
    let L := (output e p bin perm positive first q).layout
    let z := seedHook e p bin perm a d c source
    L.src z = .inl (if source then p.layout.src c.val else p.layout.dst c.val) ∧
      L.dst z = .inr ⟨a,.inr (.inl (d, if source then positive c.val else !(positive c.val)))⟩ ∧
      L.width z = (descriptor p.layout bin perm m binName c (some (d,true))).span := by
  let t := partition p.layout bin perm m
  let j := blocks p.layout bin perm m
  let b := bundle p.layout bin perm m positive
  let G := seedNetwork e j (p := pieces (m := m) p bin perm) t b q
  have hg := t.attach_include G a (cutSlot p.layout bin perm m a d c source)
  refine ⟨?_,?_,?_⟩
  · cases source <;> rfl
  · change Sum.inr ((t.parallel G).attach (t.includePort a (cutSlot p.layout bin perm m a d c source))) = _
    rw [hg]
    cases source <;> rfl
  · cases source <;> exact descriptor_width p.layout bin perm m binName c (some (d,true))

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPaddedCapacity
section
/-!
# Padded site and cable capacities over the full shortening history

The static old-edge rectangles reserve both hooks and a retained band, including
holes. Each combining round first places the complete arrays of all child packs
side by side and then reserves the actual bank templates. Congruence reduction
bounds the number of geometric seed tiles by the starting cover volume.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing
open scoped Classical

/-- Numbers of reserved site and cable identifiers in one stable pack. -/
structure Shape where
  /-- Number of reserved site records. -/
  sites : ℕ
  /-- Number of reserved cable records, including unused band names. -/
  edges : ℕ

/-- Global array length, counting a single query lane per available tile. -/
def Shape.volume (s : Shape) (tiles : ℕ) : ℕ := s.sites+s.edges+tiles+1

/-- Row-major disjoint union of complete child tables. -/
def Shape.parallel (s : Shape) (fan : ℕ) : Shape := ⟨fan*s.sites,fan*s.edges⟩

/-- An epoch's initial subdivision reserves up to `extra` interior sites per
old cable and up to `extra+1` resulting hop cables, including holes. -/
def Shape.subdivide (s : Shape) (extra : ℕ) : Shape :=
  ⟨s.sites+extra*s.edges,(extra+1)*s.edges⟩

/-- Actual capacity of one sparse successor serialization, including all
retained and cut band slots regardless of which histogram selects them. -/
noncomputable def Shape.sew {D m : ℕ} {K : Type*} [Field K] (s : Shape)
    (e : PaidIdentity K D m) (seeds : ℕ) : Shape :=
  ⟨StaticRows.siteCapacity e s.sites seeds,StaticRows.edgeCapacity e s.edges seeds⟩

/-- Congruence reduction gives enough distinct initial tiles for every
intermediate stage, uniformly in the varying cover level. -/
theorem tiles_mono (I : Type*) [Fintype I] {l z : ℕ} (h : l ≤ z) :
    Fintype.card (I → Deck l) ≤ Fintype.card (I → Deck z) :=
  Fintype.card_le_of_surjective (fun x i => deckReduction h (x i))
    (Function.Surjective.piMap fun _ : I => deckReduction_surjective h)

/-- Exact geometric seed arity, bounded using the common starting cover. -/
theorem seed_card_le (I B : Type*) [Fintype I] [Fintype B] {l z bins : ℕ}
    (h : l ≤ z) (hb : Fintype.card B ≤ bins) :
    Fintype.card ((I → Deck l) × B) ≤ Fintype.card (I → Deck z)*bins := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (tiles_mono I h) hb

/-- Subdivision and pack replication multiply the linear volume only by
their fixed arities. -/
theorem Shape.subdivide_volume (s : Shape) (extra V : ℕ) :
    (s.subdivide extra).volume V ≤ (2*extra+1)*s.volume V := by
  simp only [Shape.volume,Shape.subdivide]
  nlinarith

theorem Shape.parallel_volume (s : Shape) {fan : ℕ} (hf : 1 ≤ fan) (V : ℕ) :
    (s.parallel fan).volume V ≤ fan*s.volume V := by
  simp only [Shape.volume,Shape.parallel]
  nlinarith [Nat.mul_le_mul_right (V+1) hf]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed factor covering every rectangular old-band and seed allocation. -/
noncomputable def sewFactor (bins : ℕ) :=
  3*(2*D+1)+bins*(Fintype.card (StaticRows.TemplateSite e)+Fintype.card (StaticRows.TemplateEdge e))+1

theorem sewFactor_pos (bins : ℕ) : 1 ≤ sewFactor e bins := by unfold sewFactor; omega

/-- Concrete stable row capacity of a combine: K complete old arrays plus the
fixed cut and bank rectangles. Unused cable names are all charged in this bound. -/
theorem Shape.sew_volume (s : Shape) (bins V seeds : ℕ) (hs : seeds ≤ V*bins) :
    (s.sew e seeds).volume V ≤ sewFactor e bins*s.volume V := by
  let N := s.volume V
  let bank := Fintype.card (StaticRows.TemplateSite e)+Fintype.card (StaticRows.TemplateEdge e)
  let bands := 3*(2*D+1)
  have hsites : s.sites+V+1 ≤ N := by dsimp [N,Shape.volume]; omega
  have hedges : bands*s.edges ≤ bands*N := Nat.mul_le_mul_left _ (by dsimp [N,Shape.volume]; omega)
  have htiles : V ≤ N := by dsimp [N,Shape.volume]; omega
  have hb : seeds*bank ≤ bins*bank*N := (Nat.mul_le_mul_right _ hs).trans (by
    rw [show V*bins*bank = bins*bank*V by ring]
    exact Nat.mul_le_mul_left _ htiles)
  calc
    _ = s.sites+V+1 + bands*s.edges + seeds*bank := by
      simp only [Shape.volume,Shape.sew,StaticRows.edgeCapacity_eq,StaticRows.siteCapacity,bank,bands]; ring
    _ ≤ N + bands*N + bins*bank*N := Nat.add_le_add (Nat.add_le_add hsites hedges) hb
    _ = _ := by change _ = (bands+bins*bank+1)*N; ring

/-- State after `j` combining subrounds of one epoch. -/
noncomputable def combineRows (fan : ℕ) (seeds : ℕ → ℕ) (base : Shape) : ℕ → Shape
  | 0 => base
  | j+1 => ((combineRows fan seeds base j).parallel fan).sew e (seeds j)

/-- Capacity growth throughout the subrounds, even if every possible band
and bank is reserved at every stage. -/
theorem combineRows_le {fan : ℕ} (hf : 1 ≤ fan) (V bins : ℕ) (seeds : ℕ → ℕ)
    (hs : ∀ j, seeds j ≤ V*bins) (base : Shape) (j : ℕ) :
    (combineRows e fan seeds base j).volume V ≤ (sewFactor e bins*fan)^j * base.volume V := by
  induction j with
  | zero => simp [combineRows]
  | succ j ih =>
    calc
      _ ≤ sewFactor e bins*((combineRows e fan seeds base j).parallel fan).volume V :=
        Shape.sew_volume e _ _ _ _ (hs j)
      _ ≤ sewFactor e bins*(fan*((sewFactor e bins*fan)^j*base.volume V)) :=
        Nat.mul_le_mul_left _ ((Shape.parallel_volume _ hf _).trans (Nat.mul_le_mul_left _ ih))
      _ = _ := by rw [pow_succ]; ring

/-- The static pack at each epoch boundary. Rounding changes physical sites
and charge flags, while the row and cable shapes are those of the sewn layout. -/
noncomputable def epochRows (fan rounds extra : ℕ) (seeds : ℕ → ℕ → ℕ) (initial : Shape) : ℕ → Shape
  | 0 => initial
  | t+1 => combineRows e fan (seeds t) ((epochRows fan rounds extra seeds initial t).subdivide extra) rounds

/-- Total fixed row multiplier in one epoch, including subdivision and all pack copies. -/
noncomputable def epochFactor (fan rounds extra bins : ℕ) :=
  (sewFactor e bins*fan)^rounds*(2*extra+1)

theorem epochFactor_pos {fan : ℕ} (hf : 1 ≤ fan) (rounds extra bins : ℕ) :
    1 ≤ epochFactor e fan rounds extra bins := by
  exact Nat.mul_pos (Nat.one_le_pow _ _ (Nat.mul_pos (sewFactor_pos e bins) hf)) (by omega)

/-- Actual stable rectangle capacity at every epoch boundary. -/
theorem epochRows_le {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) (t : ℕ) :
    (epochRows e fan rounds extra seeds initial t).volume V ≤
      (epochFactor e fan rounds extra bins)^t * initial.volume V := by
  induction t with
  | zero => simp [epochRows]
  | succ t ih =>
    let old := epochRows e fan rounds extra seeds initial t
    calc
      _ ≤ (sewFactor e bins*fan)^rounds * (old.subdivide extra).volume V :=
        combineRows_le e hf V bins (seeds t) (hs t) _ rounds
      _ ≤ (sewFactor e bins*fan)^rounds *
          ((2*extra+1)*((epochFactor e fan rounds extra bins)^t*initial.volume V)) :=
        Nat.mul_le_mul_left _ ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ ih))
      _ = _ := by rw [pow_succ]; unfold epochFactor; ring

/-- Raw histogram inputs include the K children of the currently processed
node. One remaining combining step already pays for this replication. Thus
there is a single geometric-growth power per epoch, including padded holes. -/
theorem joinedRows_le {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) {t T j : ℕ} (ht : t<T) (hj : j<rounds) :
    let old := epochRows e fan rounds extra seeds initial t
    let sub := combineRows e fan (seeds t) (old.subdivide extra) j
    (sub.parallel fan).volume V ≤ (epochFactor e fan rounds extra bins)^T * initial.volume V := by
  intro old sub
  let C := sewFactor e bins*fan
  let G := epochFactor e fan rounds extra bins
  have hp : 1 ≤ C := Nat.mul_pos (sewFactor_pos e bins) hf
  have hfan : fan ≤ C := Nat.le_mul_of_pos_left fan (sewFactor_pos e bins)
  have pow : fan*C^j ≤ C^rounds := (Nat.mul_le_mul_right _ hfan).trans
    ((by rw [←pow_succ']; exact Nat.pow_le_pow_right hp hj : C*C^j ≤ C^rounds))
  have oldcap := epochRows_le e hf rounds extra V bins seeds hs initial t
  have subcap := combineRows_le e hf V bins (seeds t) (hs t) (old.subdivide extra) j
  calc
    _ ≤ fan*(C^j*((2*extra+1)*(G^t*initial.volume V))) :=
      (sub.parallel_volume hf _).trans (Nat.mul_le_mul_left _ (subcap.trans (Nat.mul_le_mul_left _
        ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ oldcap)))))
    _ = (fan*C^j)*((2*extra+1)*(G^t*initial.volume V)) := by ring
    _ ≤ C^rounds*((2*extra+1)*(G^t*initial.volume V)) := Nat.mul_le_mul_right _ pow
    _ = G^(t+1)*initial.volume V := by rw [pow_succ']; dsimp [G,epochFactor,C]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (epochFactor_pos e hf _ _ _) ht)

/-- Across the whole tree, the number of nodes at a level cancels the
fan-in powers already included in each node's rectangle. All levels thus
carry just one full leaf multiplicity, including every padded hole. -/
theorem tree_level_volume {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) {t T j : ℕ} (ht : t<T) (hj : j<rounds) :
    let old := epochRows e fan rounds extra seeds initial t
    let sub := combineRows e fan (seeds t) (old.subdivide extra) j
    fan^(rounds*T-(rounds*t+j+1))*(sub.parallel fan).volume V ≤
      (epochFactor e fan rounds extra bins)^T * initial.volume V := by
  intro old sub
  let F := sewFactor e bins
  let P := 2*extra+1
  let G := epochFactor e fan rounds extra bins
  have hF : 1 ≤ F := sewFactor_pos e bins
  have hP : 1 ≤ P := by dsimp [P]; omega
  have hdepth : rounds*t+j+1 ≤ rounds*T := by
    have hm := Nat.mul_le_mul_left rounds ht
    rw [Nat.mul_succ] at hm
    omega
  have hleaf : fan^(rounds*T-(rounds*t+j+1)) * fan^(rounds*t+j+1) = fan^(rounds*T) := by
    rw [←pow_add,Nat.sub_add_cancel hdepth]
  have each : (sub.parallel fan).volume V ≤
      fan^(rounds*t+j+1)*(F^(rounds*t+j)*P^(t+1))*initial.volume V := by
    have oldcap := epochRows_le e hf rounds extra V bins seeds hs initial t
    have subcap := combineRows_le e hf V bins (seeds t) (hs t) (old.subdivide extra) j
    apply (sub.parallel_volume hf _).trans
    apply (Nat.mul_le_mul_left fan (subcap.trans (Nat.mul_le_mul_left _
      ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ oldcap))))).trans_eq
    dsimp only [G,epochFactor,F,P]
    simp only [mul_pow,pow_add,pow_mul,pow_one]
    ring
  have Fbound := Nat.pow_le_pow_right hF (show rounds*t+j ≤ rounds*T by omega)
  have Pbound := Nat.pow_le_pow_right hP ht
  calc
    _ ≤ fan^(rounds*T-(rounds*t+j+1))*(fan^(rounds*t+j+1)*(F^(rounds*t+j)*P^(t+1))*initial.volume V) :=
      Nat.mul_le_mul_left _ each
    _ = fan^(rounds*T)*(F^(rounds*t+j)*P^(t+1))*initial.volume V := by
      rw [←hleaf]; ring
    _ ≤ fan^(rounds*T)*(F^(rounds*T)*P^T)*initial.volume V :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul Fbound Pbound))
    _ = _ := by dsimp [epochFactor,F,P]; simp only [mul_pow,pow_mul]; ring

/-- Summing over every epoch and combining subround charges at most
the number of levels times the single terminal tree capacity. -/
theorem tree_volume {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) (T : ℕ) :
    (∑ tj : Fin T × Fin rounds,
      let old := epochRows e fan rounds extra seeds initial tj.1.val
      let sub := combineRows e fan (seeds tj.1.val) (old.subdivide extra) tj.2.val
      fan^(rounds*T-(rounds*tj.1.val+tj.2.val+1))*(sub.parallel fan).volume V) ≤
      T*rounds*((epochFactor e fan rounds extra bins)^T*initial.volume V) := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
    Finset.sum_le_sum (s := Finset.univ) fun (tj : Fin T × Fin rounds) _ =>
      tree_level_volume e hf rounds extra V bins seeds hs initial tj.1.isLt tj.2.isLt

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0197x0
section


-- SOURCE OAI.Computability.BorderVNP.ShortenCanonicalPlacement
section
/-!
# Slotwise canonical placement for a real combined pack

Oriented segment data record the two actual endpoints in the chart of their
midpoint tile. Sorted pooling can only select old segments whose direction
bin is the indicated signed permutation of the seed. The canonical
representative therefore gives the required terminal tolerance for every
slot, with each tile projecting its own local lift to the quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CanonicalPlacement

open Epoch Crossing SeedIntervals CombiningStep Set
open scoped Classical

variable {D : ℕ} {T S : Type} {window : Set (HyperbolicHost (Cube D))} {η : ℝ}

/-- A single oriented segment in the tile coordinates that are actually tested. -/
structure Segment (T S : Type) (window : Set (HyperbolicHost (Cube D))) where
  /-- Actual midpoint tile, after any post-translation. -/
  tile : T
  /-- Relative length/speed class of this segment. -/
  kind : S
  /-- The midpoint represented in the tie-resolved base tile. -/
  center : HyperbolicHost (Cube D)
  /-- Product unit tangent at the represented midpoint. -/
  direction : Direction D ℂ
  /-- The center lies in the compact window used to construct the relative bins. -/
  mem : center ∈ window
  /-- The oriented tangent has unit product norm. -/
  norm : ‖direction‖ = 1

variable (r : S → ℝ) (C : ∀ s, BinChart D window (r s) η)

/-- The product-tile address followed by the relative class and its bin. -/
abbrev Address (T : Type) := T × (Σ s, Fin (C s).bins)

/-- Determine the public bin of an oriented cable. -/
def address (y : Segment T S window) : Address r C T :=
  (y.tile,⟨y.kind,(C y.kind).code (y.center,y.direction)⟩)

/-- The direction permutations act solely on the relative bin. -/
def perm (j : Fin D) : Equiv.Perm (Address r C T) :=
  (Equiv.refl T).prodCongr (Equiv.sigmaCongrRight (fun s => (C s).perm j))

/-- Every seed in a tile uses the corresponding canonical representative. -/
noncomputable def chart (a : Address r C T) : SeedChart (Cube D) D :=
  (C a.2.1).seed a.2.2

/-- A classified segment in the appropriate signed bin can attach both of its terminals. -/
theorem hook_bound (a : Address r C T) (j : Fin D) (y : Segment T S window)
    (hy : address r C y = perm r C j a) (neg : Bool) :
    dist (endpoint y.center y.direction (r y.kind) neg) ((chart r C a).atTerminal (j,neg)) ≤
      η * (chart r C a).radius := by
  rcases a with ⟨t,s,b⟩
  rcases y with ⟨t',s',c,v,hc,hv⟩
  change ((t', ⟨s',(C s').code (c,v)⟩) : Address r C T) = (t,⟨s,(C s).perm j b⟩) at hy
  have hkind := congrArg (fun a : Address r C T => a.2.1) hy
  change s' = s at hkind
  subst s'
  have hcode := Sigma.mk.inj_iff.mp (congrArg Prod.snd hy)
  change dist (endpoint c v (r s) neg) ((C s).seed b |>.atTerminal (j,neg)) ≤ η * r s
  rw [BinChart.terminal_eq]
  exact (C s).close b j c hc v hv (eq_of_heq hcode.2) neg

variable {P : Type*} {bits : P → ℕ} {K Q : Type*} [PseudoMetricSpace Q] {m : ℕ} [NeZero D]
    (p : Pack D P bits K) (data : p.layout.Edge → Option (Segment T S window))

/-- Inactive cables have no bin and travel intact with their pack. -/
def bin (e : p.layout.Edge) : Option (Address r C T) := (data e).map (address r C)

private theorem selected_data {a : Address r C T}
    (e : ↥((partition p.layout (bin r C p data) (perm r C) m).part a)) :
    ∃ y, data e.val.1 = some y ∧ address r C y = perm r C (direction e.val.2) a := by
  have h := bin_selected p.layout (bin r C p data) (perm r C) m e
  unfold bin at h
  cases he : data e.val.1 with
  | none => simp [he] at h
  | some y => exact ⟨y,rfl,Option.some.inj (by simpa only [he,Option.map_some] using h)⟩

variable [Fintype T] [Fintype S] (old : p.layout.Site → Q)
    (π : T → HyperbolicHost (Cube D) → Q) (nonexpanding : ∀ t u v, dist (π t u) (π t v) ≤ dist u v)

/-- A lifted description realizes both signed slots at their actual quotient sites. -/
structure Realizes : Prop where
  /-- The negative endpoint is the old source slot. -/
  src : ∀ c y, data c = some y → π y.tile (endpoint y.center y.direction (r y.kind) true) = old (p.layout.src c)
  /-- The positive endpoint is the old destination slot. -/
  dst : ∀ c y, data c = some y → π y.tile (endpoint y.center y.direction (r y.kind) false) = old (p.layout.dst c)
  /-- The short segment projects isometrically in its ball. -/
  length : ∀ c y, data c = some y → dist (old (p.layout.src c)) (old (p.layout.dst c)) = 2*r y.kind

variable (realized : Realizes r p data old π)

omit [Fintype T] [Fintype S] in
include nonexpanding realized in
/-- Build the physical placement and the fits certificate together, using
the real interval partition and both endpoint slots of each selected edge. -/
theorem exists_placement {h ν : ℝ} (hr : ∀ s, r s ∈ Icc (0:ℝ) h) (hη : η ≤ ν/4) :
    ∃ g : Placement (m := m) p (bin r C p data) (perm r C) (Cube D) Q,
      g.old = old ∧ g.chart = chart r C ∧ g.project = (fun a => π a.1) ∧
      g.fits p (bin r C p data) (perm r C) (fun _ => true) h ν := by
  let pick {a} (e : ↥((partition p.layout (bin r C p data) (perm r C) m).part a)) :=
    (selected_data r C p data e).choose
  have spec {a} (e : ↥((partition p.layout (bin r C p data) (perm r C) m).part a)) :
      data e.val.1 = some (pick e) ∧ address r C (pick e) = perm r C (direction e.val.2) a :=
    (selected_data r C p data e).choose_spec
  let lift (a : Address r C T) : (layout p.layout (bin r C p data) (perm r C) m).CutPorts
      ((partition p.layout (bin r C p data) (perm r C) m).part a) → HyperbolicHost (Cube D) :=
    Sum.elim (fun e => endpoint (pick e).center (pick e).direction (r (pick e).kind) true)
      (fun e => endpoint (pick e).center (pick e).direction (r (pick e).kind) false)
  refine ⟨{
    old := old
    chart := chart r C
    project := fun a => π a.1
    lift := lift
    nonexpanding := fun a => nonexpanding a.1
    projects := ?_
    bin_length := ?_
    invariant := ?_
  },rfl,rfl,rfl,?_⟩
  · intro a q
    cases q with
    | inl e =>
      have ht : (pick e).tile = a.1 := congrArg Prod.fst (spec e).2
      exact ht ▸ realized.src _ _ (spec e).1
    | inr e =>
      have ht : (pick e).tile = a.1 := congrArg Prod.fst (spec e).2
      exact ht ▸ realized.dst _ _ (spec e).1
  · intro e a hbin
    unfold bin at hbin
    cases he : data e with
    | none => simp [he] at hbin
    | some y =>
      have ha : address r C y = a := Option.some.inj (by simpa only [he,Option.map_some] using hbin)
      subst a
      exact realized.length _ _ he
  · intro j a; rfl
  · refine ⟨fun a => hr a.2.1,?_⟩
    intro a q
    cases q with
    | inl e =>
      exact (hook_bound r C a _ (pick e) (spec e).2 true).trans (mul_le_mul_of_nonneg_right hη (hr a.2.1).1)
    | inr e =>
      exact (hook_bound r C a _ (pick e) (spec e).2 false).trans (mul_le_mul_of_nonneg_right hη (hr a.2.1).1)

end Shortening.CanonicalPlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochSewnRecords
section
/-!
# Local physical size after joint histogram sewing

The new end of a hook is charged to the original cable end exposed there.
Every old endpoint is counted at its own position, even for an uncharged
nonlocal cable. Each nearby seed contributes the fixed cost of its public
profile and, in expanded mode, a linear cost in its matched blocks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

private theorem ite_record_mono (w : ℕ) {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then w else 0) ≤ if q then w else 0 := by by_cases hp : p <;> simp [hp,h]

private theorem tested_mono {E : Type*} [Fintype E] (w : E → ℕ) {p q : E → Prop}
    (h : ∀ x, p x → q x) : testedWidth w p ≤ testedWidth w q :=
  sum_le_sum fun x _ => ite_record_mono _ (h x)

private theorem tested_keep_le {E : Type*} [Fintype E] (w : E → ℕ) (S : Finset E)
    {p : {x : E // x ∉ S} → Prop} {q : E → Prop} (h : ∀ x, p x → q x.val) :
    testedWidth (fun x => w x.val) p ≤ testedWidth w q := by
  classical
  refine (tested_mono _ h).trans ?_
  let f (x : E) := if q x then w x else 0
  change (∑ x : {x : E // x ∉ S}, f x.val) ≤ ∑ x, f x
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => x ∉ S) f]
  exact Nat.le_add_right _ _

private theorem sew_tested_sums {U V A : Type} [Fintype U] [Fintype V] [Fintype A]
    {E : A → Type} [∀ a, Fintype (E a)] (w : U ⊕ (V ⊕ Σ a, E a) → ℕ)
    (p : U ⊕ (V ⊕ Σ a, E a) → Prop) :
    testedWidth w p =
      testedWidth (fun u => w (.inl u)) (fun u => p (.inl u)) +
      testedWidth (fun v => w (.inr (.inl v))) (fun v => p (.inr (.inl v))) +
      ∑ a, testedWidth (fun e => w (.inr (.inr ⟨a,e⟩))) (fun e => p (.inr (.inr ⟨a,e⟩))) := by
  simp only [testedWidth,Fintype.sum_sum_type,Fintype.sum_sigma,add_assoc]

variable {D m : ℕ} {K : Type*} [Field K] {P : Type*} [Fintype P] {bits : P → ℕ}
    {A : Type} [Fintype A] (e : PaidIdentity K D m) (j : A → ℕ)
    {p : Pack D P bits K} (t : AddressPartition p.layout A)
    (b : ∀ a, Bundle p.layout (t.part a) (j a*m)) (q : ProfileCounts e j)

/-- The public history at each original site remains accessible there. A new
box has its own record and no previous local history. -/
def sewnPrior (prior : p.layout.Site → ℕ) : (sewnProfile e j t b q).Site → ℕ :=
  Sum.elim prior (fun _ => 0)

/-- In a new bank site, one use is charged for each copy of the represented
term. Private data at retained sites are carried to the actual output layout. -/
def sewnPayload (payload : p.layout.Site → ℕ) : (sewnProfile e j t b q).Site → ℕ :=
  Sum.elim payload (fun z => bankUses e (j z.1) (q z.1).val z.2)

/-- Tile record cost of an actual replacement. The hypotheses specify the
locality of old sites, hook ends and inserted seed boxes. -/
theorem sewnProfile_records_le (expanded : Bool) (prior payload : p.layout.Site → ℕ)
    (region : p.layout.Site → Prop) (near : Finset A)
    (post : (sewnProfile e j t b q).Site → Prop)
    (hold : ∀ v, post (.inl v) → region v)
    (hhook : ∀ k, post (.inr ((t.parallel (seedNetwork e j t b q)).attach k)) →
      region (oldHookSite p.layout t.selected k))
    (hnew : ∀ a v, post (.inr ⟨a,v⟩) → a ∈ near) :
    localRecords (sewnProfile e j t b q) expanded (sewnPrior e j t b q prior)
      (sewnPayload e j t b q payload) post ≤
      3 * localRecords p.layout expanded prior payload region +
      ∑ a ∈ near, (profileDescriptorBound e + if expanded then profilePayloadBound e * j a else 0) := by
  classical
  let N := p.layout
  let G := seedNetwork e j t b q
  let S := sewnProfile e j t b q
  let bo (v : N.Site) := boxCost expanded (prior v) (payload v)
  let bn (a : A) (v : (G a).Site) := recordCost expanded (bankUses e (j a) (q a).val v)
  let ho (k : N.CutPorts t.selected) := recordCost expanded (N.cutWidths t.selected k)
  let eo (c : N.Edge) := recordCost expanded (N.width c)
  let en (a : A) (c : (G a).Edge) := recordCost expanded ((G a).width c)
  let ew (c : S.Edge) := recordCost expanded (S.width c)
  let pw (i : P) := recordCost expanded (bits i)
  let pin (a : A) (v : (G a).Site) := post (.inr ⟨a,v⟩)
  let new (a : A) := testedWidth (bn a) (pin a) +
    testedWidth (en a) (fun c => pin a ((G a).src c)) +
    testedWidth (en a) (fun c => pin a ((G a).dst c))
  let hout (k : N.CutPorts t.selected) := post (.inl (oldHookSite N t.selected k))
  let hin (k : N.CutPorts t.selected) := post (.inr ((t.parallel G).attach k))
  let keep (get : N.Edge → N.Site) := testedWidth (fun c : {c : N.Edge // c ∉ t.selected} => eo c.val)
    (fun c => post (.inl (get c.val)))
  have hbox : testedWidth bo (fun v => post (.inl v)) ≤ testedWidth bo region := tested_mono _ hold
  have hp : testedWidth pw (fun i => post (.inl (N.attach i))) ≤
      testedWidth pw (fun i => region (N.attach i)) := tested_mono _ (fun i => hold _)
  have hk (get : N.Edge → N.Site) : keep get ≤ testedWidth eo (fun c => region (get c)) :=
    tested_keep_le eo t.selected (fun c => hold _)
  have hook0 : testedWidth ho hout ≤ endRecords N expanded region :=
    (tested_mono _ (fun k => hold (oldHookSite N t.selected k))).trans (hook_records_le _ _ _ _)
  have hook1 : testedWidth ho hin ≤ endRecords N expanded region :=
    (tested_mono _ hhook).trans (hook_records_le _ _ _ _)
  have hh (a : A) : new a ≤ if a ∈ near then
      profileDescriptorBound e + (if expanded then profilePayloadBound e * j a else 0) else 0 := by
    by_cases ha : a ∈ near
    · rw [ite_eq_left ha]
      refine le_trans ?_ (seed_internal_records_le e expanded (j a) (q a).val (profileCounts_total e j q a))
      have full {E : Type} [Fintype E] (w : E → ℕ) (test : E → Prop) : testedWidth w test ≤ ∑ x, w x :=
        sum_le_sum fun x _ => by change (if test x then w x else 0) ≤ w x; split_ifs <;> omega
      change testedWidth _ _ + testedWidth _ _ + testedWidth _ _ ≤ (∑ v, bn a v) + 2 * ∑ c, en a c
      have h1 := full (bn a) (pin a)
      have h2 := full (en a) (fun c => pin a ((G a).src c))
      have h3 := full (en a) (fun c => pin a ((G a).dst c))
      omega
    · have hn (v) : ¬pin a v := fun h => ha (hnew a v h)
      simp [new,testedWidth,hn,ha]
  have hall : (∑ a, new a) ≤ ∑ a ∈ near,
      (profileDescriptorBound e + if expanded then profilePayloadBound e * j a else 0) :=
    (sum_le_sum (s := univ) fun a _ => hh a).trans_eq (by rw [←sum_filter,filter_mem_eq_inter,univ_inter])
  have src := sew_tested_sums ew (fun c => post (S.src c))
  have dst := sew_tested_sums ew (fun c => post (S.dst c))
  change testedWidth ew (fun c => post (S.src c)) =
    testedWidth ho hout + keep N.src + ∑ a, testedWidth (en a) (fun c => pin a ((G a).src c)) at src
  change testedWidth ew (fun c => post (S.dst c)) =
    testedWidth ho hin + keep N.dst + ∑ a, testedWidth (en a) (fun c => pin a ((G a).dst c)) at dst
  have site : testedWidth (fun v => boxCost expanded (sewnPrior e j t b q prior v)
      (sewnPayload e j t b q payload v)) post = testedWidth bo (fun v => post (.inl v)) +
      ∑ a, testedWidth (bn a) (pin a) := by
    change (∑ v : N.Site ⊕ Σ a, (G a).Site, if post v then boxCost expanded
      (sewnPrior e j t b q prior v) (sewnPayload e j t b q payload v) else 0) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp [testedWidth,bo,bn,pin,boxCost,sewnPrior,sewnPayload,Sum.elim]
    congr 1
  change testedWidth _ post + testedWidth ew _ + testedWidth ew _ + testedWidth pw _ ≤ _
  rw [site,src,dst]
  dsimp only [new] at hall
  rw [sum_add_distrib,sum_add_distrib] at hall
  change _ ≤ 3 * (testedWidth bo region + testedWidth eo (fun c => region (N.src c)) +
    testedWidth eo (fun c => region (N.dst c)) + testedWidth pw (fun i => region (N.attach i))) + _
  change testedWidth ho hout ≤ testedWidth eo (fun c => region (N.src c)) +
    testedWidth eo (fun c => region (N.dst c)) at hook0
  change testedWidth ho hin ≤ testedWidth eo (fun c => region (N.src c)) +
    testedWidth eo (fun c => region (N.dst c)) at hook1
  have hs := hk N.src
  have hd := hk N.dst
  change _ + testedWidth pw (fun i => post (.inl (N.attach i))) ≤ _
  omega

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRecordCap
section
/-!
# Uniform local size of a physical combining step

Each donor bin is counted at most once. In expanded mode its entire width
can be paid by the cable-end data of a bounded neighborhood. Public mode
pays once per nearby seed, even if no blocks were matched at that seed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch SeedIntervals Finset
open scoped Classical

variable {D m : ℕ} [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ}
variable {K : Type*} [Field K] {A : Type} [Fintype A]
variable (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

omit [Field K] [Fintype A] in
/-- Expanded costs of all matched blocks at the nearby seeds are paid by old
source-end records in the input neighborhood. -/
theorem nearby_blocks_le (hm : 0 < m) (prior payload : p.layout.Site → ℕ)
    (near : Finset A) (region : p.layout.Site → Prop)
    (hdonor : ∀ c a, a ∈ near → bin c = some (perm 0 a) → region (p.layout.src c)) :
    ∑ a ∈ near, blocks p.layout bin perm m a ≤ localRecords p.layout true prior payload region := by
  classical
  have hp (c : p.layout.Edge) : (∑ a ∈ near, if bin c = some (perm 0 a) then p.layout.width c else 0) ≤
      if region (p.layout.src c) then recordCost true (p.layout.width c) else 0 := by
    by_cases ex : ∃ a ∈ near, bin c = some (perm 0 a)
    · obtain ⟨a,ha,hc⟩ := ex
      have eq (b : A) : (bin c = some (perm 0 b)) ↔ b = a := by rw [hc]; simp [eq_comm]
      simp [eq,ha,hdonor c a ha hc,recordCost]
    · have hn (a) (ha : a ∈ near) : bin c ≠ some (perm 0 a) := fun he => ex ⟨a,ha,he⟩
      rw [sum_eq_zero (fun a ha => ite_eq_right (hn a ha))]; exact Nat.zero_le _
  have hsum : (∑ a ∈ near, count p.layout bin (perm 0 a)) ≤
      testedWidth (fun c => recordCost true (p.layout.width c)) (fun c => region (p.layout.src c)) := by
    simp_rw [count_eq_sum]
    rw [sum_comm]
    exact sum_le_sum fun c _ => hp c
  have h := (sum_le_sum (s := near) (fun a _ => blocks_le_donor p bin perm hm a)).trans hsum
  unfold localRecords
  omega

set_option maxHeartbeats 1000000 in
/-- Per-tile descriptor or expanded cost of the actual sorted, matched and sewn
pack. Both neighborhood cardinalities are independent of the old tile load,
histogram, and quotient depth. -/
theorem physical_records_le {T : Type*} (e : PaidIdentity K D m) (hm : 0 < m)
    (positive : p.layout.Edge → Bool) (q : Counts e p bin perm)
    (expanded : Bool) (prior payload : p.layout.Site → ℕ) (tile : p.layout.Site → T)
    (tiles : Finset T) (near : Finset A) (post : (physical p bin perm e positive q).Site → Prop)
    (M U V : ℕ) (hcap : ∀ o, localRecords p.layout expanded prior payload (fun v => tile v = o) ≤ M)
    (hu : tiles.card ≤ U) (hv : near.card ≤ V)
    (hold : ∀ v, post (.inl v) → tile v ∈ tiles)
    (hhook : ∀ k, post (.inr (((partition p.layout bin perm m).parallel
      (seedNetwork e _ (p := pieces (m := m) p bin perm) _ (bundle p.layout bin perm m positive) q)).attach k)) →
      tile (oldHookSite (layout p.layout bin perm m) _ k) ∈ tiles)
    (hnew : ∀ a v, post (.inr ⟨a,v⟩) → a ∈ near)
    (hdonor : ∀ c a, a ∈ near → bin c = some (perm 0 a) → tile (p.layout.src c) ∈ tiles) :
    let t := partition p.layout bin perm m
    let b := bundle p.layout bin perm m positive
    let j := blocks p.layout bin perm m
    1 + localRecords (physical p bin perm e positive q) expanded
      (sewnPrior e j (p := pieces (m := m) p bin perm) t b q prior) (sewnPayload e j (p := pieces (m := m) p bin perm) t b q payload) post ≤
      (1 + (3 * Fintype.card (Band D) + profilePayloadBound e) * U +
        V * profileDescriptorBound e) * (1 + M) := by
  classical
  let t := partition p.layout bin perm m
  let b := bundle p.layout bin perm m positive
  let j := blocks p.layout bin perm m
  let region (v : p.layout.Site) := tile v ∈ tiles
  let C := Fintype.card (Band D)
  have hreg : localRecords p.layout expanded prior payload region ≤ U * M := by
    rw [localRecords_near]
    exact (sum_le_sum (s := tiles) (fun o _ => hcap o)).trans (by simpa using Nat.mul_le_mul_right M hu)
  have hband := (bands_localRecords p.layout (label p.layout bin perm m) expanded prior payload region).trans
    (Nat.mul_le_mul_left C hreg)
  have hfixed : (∑ _a ∈ near, profileDescriptorBound e) ≤ V * profileDescriptorBound e := by
    simpa using Nat.mul_le_mul_right (profileDescriptorBound e) hv
  have huse : (∑ a ∈ near, if expanded then profilePayloadBound e * j a else 0) ≤
      profilePayloadBound e * (U * M) := by
    cases expanded with
    | false => simp
    | true =>
      have h := (nearby_blocks_le p bin perm hm prior payload near region hdonor).trans hreg
      simpa only [ite_true, ← mul_sum] using Nat.mul_le_mul_left (profilePayloadBound e) h
  have hs := sewnProfile_records_le e j (p := pieces (m := m) p bin perm) t b q expanded prior payload
    region near post hold hhook hnew
  rw [sum_add_distrib] at hs
  change localRecords (pieces (m := m) p bin perm).layout expanded prior payload region ≤ C * (U*M) at hband
  change 1 + localRecords (physical p bin perm e positive q) expanded _ _ post ≤
    (1 + (3*C + profilePayloadBound e)*U + V * profileDescriptorBound e)*(1+M)
  linarith only [hs,hband,hfixed,huse,Nat.zero_le M,Nat.zero_le ((3*C+profilePayloadBound e)*U),
    Nat.zero_le (V*profileDescriptorBound e*M)]

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankIncidenceCharges
section
/-! # Pointwise and regional charges for local wire gathering

A site can gather each selected incident cable once, including a self-loop,
and each attached external port once. These counts and widths fit in the
network's own local endpoint records. Singleton bounds can be summed for any
tested region of the same network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Finset
open scoped Classical


variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)

/-- Rows to tie selected incident cables and the site's external ports.
A cable meeting the site at both ends contributes one row. -/
noncomputable def tieRows (keep : N.Edge → Prop) (v : N.Site) : ℕ :=
  Fintype.card {c : N.Edge // keep c ∧ (N.src c = v ∨ N.dst c = v)} +
  Fintype.card {t : P // N.attach t = v}

/-- Unique incident cables and ports with bounded weights fit in the physical
site's charge. The two endpoints of a self-loop are available in that charge. -/
theorem local_incidence_le (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site)
    (keep : N.Edge → Prop) (cw : N.Edge → ℕ) (pw : P → ℕ)
    (hc : ∀ c, cw c ≤ recordCost ex (N.width c)) (hp : ∀ t, pw t ≤ recordCost ex (bits t)) :
    (∑ c : {c : N.Edge // keep c ∧ (N.src c = v ∨ N.dst c = v)}, cw c.val) +
      (∑ t : {t : P // N.attach t = v}, pw t.val) ≤
      localRecords N ex prior payload (fun u => u = v) := by
  have heq := CellAddresses.filter_sum (fun c : N.Edge => keep c ∧ (N.src c = v ∨ N.dst c = v)) cw
  have hpq := CellAddresses.filter_sum (fun t : P => N.attach t = v) pw
  have same {I : Type} (a b : Fintype I) (f : I → ℕ) :
      (∑ i ∈ @univ I a, f i) = ∑ i ∈ @univ I b, f i :=
    congrArg (fun t : Fintype I => ∑ i ∈ @univ I t, f i) (Subsingleton.elim a b)
  refine le_trans ((Nat.add_le_add ((same _ _ (fun c : {c : N.Edge // keep c ∧
      (N.src c = v ∨ N.dst c = v)} => cw c.val)).trans heq).le
      hpq.le)) ?_
  unfold localRecords testedWidth
  have he := sum_le_sum (s := (univ : Finset N.Edge)) (f := fun c =>
      if keep c ∧ (N.src c = v ∨ N.dst c = v) then cw c else 0)
    (g := fun c => (if N.src c = v then recordCost ex (N.width c) else 0) +
      (if N.dst c = v then recordCost ex (N.width c) else 0)) (fun c _ => by
      by_cases h : keep c <;> by_cases hs : N.src c = v <;> by_cases hd : N.dst c = v <;>
        simp [h,hs,hd] <;> have := hc c <;> omega)
  have hports := sum_le_sum (s := (univ : Finset P)) (f := fun t => if N.attach t = v then pw t else 0)
    (g := fun t => if N.attach t = v then recordCost ex (bits t) else 0) (fun t _ => by
      by_cases h : N.attach t = v <;> simp [h,hp t])
  rw [sum_add_distrib] at he
  have middle := Nat.add_le_add he hports
  refine le_trans ?_ ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left _ _) _) _))
  convert! middle using 1
  congr! 3

/-- The sparse tie list fits in the public or expanded count of the owning site. -/
theorem tieRows_le (ex : Bool) (prior payload : N.Site → ℕ) (keep : N.Edge → Prop) (v : N.Site) :
    tieRows N keep v ≤ localRecords N ex prior payload (fun u => u = v) := by
  have h := local_incidence_le N ex prior payload v keep (fun _ => 1) (fun _ => 1)
    (fun c => Nat.le_add_right 1 _) (fun t => Nat.le_add_right 1 _)
  simpa [tieRows] using h

/-- Every singleton of an actual network includes its own mandatory box record. -/
theorem one_le_siteRecords (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site) :
    1 ≤ localRecords N ex prior payload (fun u => u = v) := by
  simp [localRecords,testedWidth,boxCost,recordCost]
  omega

/-- Changing only the history and payload at the sites adds exactly the
corresponding local box charge. The incident records coincide pointwise. -/
theorem exchange_site_records (ex : Bool) (prior payload newPrior newPayload : N.Site → ℕ) (v : N.Site) :
    localRecords N ex newPrior newPayload (fun u => u = v) + boxCost ex (prior v) (payload v) =
      localRecords N ex prior payload (fun u => u = v) + boxCost ex (newPrior v) (newPayload v) := by
  simp [localRecords,testedWidth]
  omega

/-- Regional local records inherit any common multiplicative singleton bound. -/
theorem localRecords_of_singletons (ex : Bool) (prior payload newPrior newPayload : N.Site → ℕ)
    (C : ℕ) (h : ∀ v, localRecords N ex newPrior newPayload (fun u => u = v) ≤
      C * localRecords N ex prior payload (fun u => u = v)) (test : N.Site → Prop) :
    localRecords N ex newPrior newPayload test ≤ C * localRecords N ex prior payload test := by
  let near := univ.filter test
  have he : test = fun u => id u ∈ near := by funext u; apply propext; simp [near]
  rw [he,localRecords_near N ex newPrior newPayload id near,localRecords_near N ex prior payload id near,
    mul_sum]
  exact sum_le_sum (fun v _ => h v)

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalInitialGridCells
section
/-! # Private assignments inside the boxes of the initial grid

Fix one word on each private fine edge of a cell. The public entry then has a
single tagged term. Summing these terms recovers the actual polynomial cell
table, including all fine assignments that fail a local check.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing MvPolynomial
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Cell : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Restriction of a fine table to one fine site in one public box, with
its private wires fixed and its crossing wires read from the public boundary. -/
noncomputable def fineFactor {A : Type*} (table : N.Tables A) (c : Cell)
    (z : N.InsideAssignment cell c) (v : {v : N.Site // cell v = c}) :
    (∀ e : {e : N.CrossingEdge cell //
      cell (N.src e.val) = c ∨ cell (N.dst e.val) = c}, Fin (N.width e.val.val) → Bool) →
    (∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool) → A :=
  fun a x => table v.val (fun e =>
    if h : cell (N.src e.val) = cell (N.dst e.val) then
      z ⟨e.val, by
        rcases e.property with hs | ht
        · have hs' := (congrArg cell hs).trans v.property
          exact ⟨hs', h.symm.trans hs'⟩
        · have ht' := (congrArg cell ht).trans v.property
          exact ⟨h.trans ht', ht'⟩⟩
    else
      a ⟨⟨e.val,h⟩, e.property.imp (fun hs => (congrArg cell hs).trans v.property)
        (fun ht => (congrArg cell ht).trans v.property)⟩)
    (fun p => x ⟨p.val, (congrArg cell p.property).trans v.property⟩)

variable {Param Gadget E : Type*} [CommSemiring E] (tags : N.Tables (Entry Param Gadget))

/-- The local term before summing the hidden assignments of the fine edges. -/
noncomputable def conditionedCellTags (hidden : ∀ c, N.InsideAssignment cell c) :
    (N.cellNetwork cell position).Tables (Entry Param Gadget) :=
  fun c a x => ∏ v : {v : N.Site // cell v = c}, fineFactor cell tags c (hidden c) v a x

/-- The cell's polynomial table sums the interpreted tagged product over its
own hidden assignment once, independently of the assignments in other boxes. -/
theorem cellTables_eq_local_sum (value : Gadget → E) (c : Cell) (a x) :
    N.cellTables cell position (fun v z y => interpret value (tags v z y)) c a x =
      ∑ h : N.InsideAssignment cell c,
        interpret value (∏ v : {v : N.Site // cell v = c}, fineFactor cell tags c h v a x) := by
  simp only [map_prod]
  rfl

omit [Fintype Cell] [DecidableEq Cell] in
private theorem hidden_read (h : ∀ c, N.InsideAssignment cell c) (e : N.Edge)
    {c d : Cell} (he : c = d) (hc : cell (N.src e) = c ∧ cell (N.dst e) = c)
    (hd : cell (N.src e) = d ∧ cell (N.dst e) = d) :
    h c ⟨e,hc⟩ = h d ⟨e,hd⟩ := by subst d; rfl

/-- The fixed fine assignments give the same local product read using the
physical reassembly of the private wires and the actual crossing assignment. -/
theorem conditionedCellTags_read (z : N.CrossingAssignment cell)
    (h : ∀ c, N.InsideAssignment cell c) (x : Ports bits) (c : Cell) :
    (N.cellNetwork cell position).read (conditionedCellTags cell position tags h) z x c =
      cellEntry N cell tags z h x c := by
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg (fun a => tags v.val a (fun p => x p.val))
  funext e
  by_cases same : cell (N.src e.val) = cell (N.dst e.val)
  · have hc : cell (N.src e.val) = c := by
      rcases e.property with hsrc | hdst
      · exact (congrArg cell hsrc).trans v.property
      · exact same.trans ((congrArg cell hdst).trans v.property)
    simp only [Network.cellAssignmentEquiv, Equiv.coe_fn_symm_mk, dite_eq_left same]
    exact hidden_read cell h _ hc.symm _ _
  · simp only [Network.cellAssignmentEquiv, Equiv.coe_fn_symm_mk, dite_eq_right same]

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalInitialGrid
section
/-! # Tagged terms at the publicly addressed grid boxes

A private assignment of every fine in-cell wire gives one term on the uniform
grid. Padding of the public channels is a local zero-one test. Summing over all
private assignments gives the original fine contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing MvPolynomial
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Cell : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Q : Type} [Fintype Q] {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

section Uniform
variable {M : Network D P bits} {origin finish : Q → M.Site} {S : ℕ}
    (c : M.ChannelPacking origin finish S)

/-- Restrict a local public cable word to the private subword used by each
incident edge. The site reads only its own ends, even at a loop. -/
noncomputable def unpackFactor {A : Type*} (f : M.Tables A) :
    (M.uniformGrid origin finish S).Tables A :=
  fun v a x => f v (fun e i => a ⟨c.channel e.val,
    e.property.imp ((c.src_eq e.val).trans) ((c.dst_eq e.val).trans)⟩ (c.address ⟨e.val,i⟩).2) x

/-- The per-box padding check at its actual public channel incidences. -/
def padOK : (M.uniformGrid origin finish S).Tables Prop :=
  fun _ a _ => ∀ q, c.ZeroPad q.val (a q)

/-- A private tagged term read from the public padded words, or zero at a failed pad check. -/
noncomputable def paddedFactor {A : Type*} [Zero A] (f : M.Tables A) :
    (M.uniformGrid origin finish S).Tables A :=
  fun v a x => if padOK c v a x then unpackFactor c f v a x else 0

variable {Param Gadget E : Type*} [CommSemiring E] (values : Gadget → E)

/-- Interpreting a single padded tagged term commutes with the public channel decoder. -/
theorem interpret_paddedFactor (f : M.Tables (Entry Param Gadget)) (v a x) :
    interpret values (paddedFactor c f v a x) =
      c.tables (fun i z y => interpret values (f i z y)) v a x := by
  by_cases h : padOK c v a x
  · rw [paddedFactor, ite_eq_left h, Network.ChannelPacking.tables]
    unfold padOK at h
    rw [ite_eq_left h]
    rfl
  · rw [paddedFactor, ite_eq_right h, Network.ChannelPacking.tables]
    unfold padOK at h
    rw [ite_eq_right h, map_zero]

end Uniform

variable {Param Gadget E : Type*} [CommSemiring E] (tags : N.Tables (Entry Param Gadget))
    (values : Gadget → E)

/-- For a whole vector of fixed private assignments the retained cell table
is one tagged local term in the actual physical, uniformly padded grid. -/
noncomputable def conditionedGridTags (hidden : ∀ i, N.InsideAssignment cell i) :
    ((N.cellNetwork cell position).uniformGrid src dst H).Tables (Entry Param Gadget) :=
  paddedFactor packing (conditionedCellTags cell position tags hidden)

/-- The packed polynomial entry at one public box sums only the hidden
assignments of that box. Other boxes' private wires need no guess here. -/
theorem gridTables_eq_local_sum (v : Cell) (a x) :
    packing.tables (N.cellTables cell position (fun i z y => interpret values (tags i z y))) v a x =
    ∑ h : N.InsideAssignment cell v, interpret values (conditionedGridTags cell position packing tags
      (Function.update (fun _ _ _ => false) v h) v a x) := by
  simp only [conditionedGridTags, interpret_paddedFactor, Network.ChannelPacking.tables]
  split
  · rw [cellTables_eq_local_sum]
    apply Finset.sum_congr rfl
    intro h _
    simp only [conditionedCellTags, Function.update_self]
  · simp

/-- Sum over the independent fine assignments of each box after fixing all
crossing words. There is one fine assignment for each such vector and boundary. -/
theorem sum_conditioned_cell_value (x : Ports bits) :
    (∑ h : ∀ i, N.InsideAssignment cell i, (N.cellNetwork cell position).value
      (fun v z y => interpret values (conditionedCellTags cell position tags h v z y)) x) =
    N.value (fun v z y => interpret values (tags v z y)) x := by
  unfold Network.value
  rw [Finset.sum_comm]
  let term (q : N.CrossingAssignment cell × (∀ i, N.InsideAssignment cell i)) :=
    ∏ v, (N.cellNetwork cell position).read
      (fun u z y => interpret values (conditionedCellTags cell position tags q.2 u z y)) q.1 x v
  trans ∑ q, term q
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl
  symm
  apply Fintype.sum_equiv (N.cellAssignmentEquiv cell)
  intro a
  change (∏ v, interpret values (N.read tags a x v)) = _
  rw [← map_prod (interpret values)]
  trans interpret values (∏ c, cellEntry N cell tags ((N.cellAssignmentEquiv cell a).1)
    ((N.cellAssignmentEquiv cell a).2) x c)
  · rw [prod_cellEntry, Equiv.symm_apply_apply]
    rfl
  · rw [map_prod]
    apply Finset.prod_congr rfl
    intro c _
    exact congrArg (interpret values) (conditionedCellTags_read cell position tags _ _ x c).symm

/-- Expanding all private cell assignments gives exactly the fine polynomial
network, with every public channel read from its assigned slot and every
unused position forced to zero. -/
theorem sum_conditioned_grid_value (x : Ports bits) :
    (∑ h : ∀ i, N.InsideAssignment cell i, ((N.cellNetwork cell position).uniformGrid src dst H).value
      (fun v z y => interpret values (conditionedGridTags cell position packing tags h v z y)) x) =
    N.value (fun v z y => interpret values (tags v z y)) x := by
  simp only [conditionedGridTags, interpret_paddedFactor, Network.ChannelPacking.value_uniformGrid]
  exact sum_conditioned_cell_value cell position tags values x

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalInitialGridWords
section
/-! # Recovering the fine unary positions in a conditioned public box

The host cell map can identify any number of unary vertices. Each original
weight still reads its own fine incidence, conditional on the cell's private
assignment and on the acceptance of its local product.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerWords

open Crossing
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {tags : N.Tables (Entry Param Gadget)}
    (words : PowerWords Team Param Gadget b N tags)
    {Cell : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i)

/-- At the hosting cell read this occurrence at its original fine vertex.
At a different cell the same occurrence contributes zero. -/
noncomputable def hosted : (N.cellNetwork cell position).Tables (PowerSlot Team Param b → Bool) :=
  fun v a x w => if hw : cell (words.site w) = v then
    fineFactor cell words.selected v (hidden v) ⟨words.site w,hw⟩ a x w else false

omit [Fintype Cell] in
private theorem fine_false (v : Cell) (u : {i : N.Site // cell i = v}) (a x w)
    (hne : u.val ≠ words.site w) :
    fineFactor cell words.selected v (hidden v) u a x w = false := by
  cases hb : fineFactor cell words.selected v (hidden v) u a x w with
  | false => rfl
  | true => exact False.elim (hne (words.located u.val _ _ w hb).symm)

theorem sum_hosted (v : Cell) (a x w) :
    (∑ u : {i : N.Site // cell i = v},
      slotPower w (fineFactor cell words.selected v (hidden v) u a x w)) =
    slotPower w (words.hosted cell position hidden v a x w) := by
  by_cases hw : cell (words.site w) = v
  · rw [hosted, dite_eq_left hw]
    apply Finset.sum_eq_single (⟨words.site w,hw⟩ : {i : N.Site // cell i = v})
    · intro u _ hne
      rw [words.fine_false cell hidden v u a x w (fun h => hne (Subtype.ext h)), slotPower_false]
    · simp
  · rw [hosted, dite_eq_right hw, slotPower_false]
    apply Finset.sum_eq_zero
    intro u _
    exact (congrArg (slotPower w) (words.fine_false cell hidden v u a x w
      (fun he => hw (he ▸ u.property)))).trans (slotPower_false _)

/-- Fixing one hidden assignment per cell yields a grouped power-word table.
The current public owner is the host cell of the original fine owner. -/
noncomputable def cellWords : PowerWords Team Param Gadget b
    (N.cellNetwork cell position) (conditionedCellTags cell position tags hidden) where
  site w := cell (words.site w)
  selected v a x w := if conditionedCellTags cell position tags hidden v a x ≠ 0 then
    words.hosted cell position hidden v a x w else false
  located v a x w h := by
    by_contra hn
    simp [hn, hosted] at h
  exact v a x := by
    by_cases hp : conditionedCellTags cell position tags hidden v a x ≠ 0
    · simp only [ite_eq_left hp]
      change (counters (∏ u : {i : N.Site // cell i = v}, fineFactor cell tags v (hidden v) u a x)).1 = _
      rw [counters_prod _ (fun u => Finset.prod_ne_zero_iff.mp hp u (Finset.mem_univ _)), counters_passed]
      have each (u : {i : N.Site // cell i = v}) :
          (counters (fineFactor cell tags v (hidden v) u a x)).1 =
            ∑ w, slotPower w (fineFactor cell words.selected v (hidden v) u a x w) :=
        words.exact u.val _ _
      simp_rw [each]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => words.sum_hosted cell position hidden v a x w
    · have hz := not_ne_iff.mp hp
      simp [hz, show counters (0 : Entry Param Gadget) = 0 from rfl]

section Uniform
variable {Q : Type} [Fintype Q] {origin finish : Q → N.Site} {S : ℕ}
    (packing : N.ChannelPacking origin finish S)

/-- Public channel addressing preserves every old owner. Failed padding resets
every selected occurrence at the affected box. -/
noncomputable def paddedWords : PowerWords Team Param Gadget b
    (N.uniformGrid origin finish S) (paddedFactor packing tags) where
  site := words.site
  selected v a x := if padOK packing v a x then unpackFactor packing words.selected v a x
    else fun _ => false
  located v a x w h := by
    by_cases hp : padOK packing v a x
    · rw [ite_eq_left hp] at h
      exact words.located v _ _ w h
    · simp [hp] at h
  exact v a x := by
    by_cases hp : padOK packing v a x
    · simp only [paddedFactor, ite_eq_left hp]
      exact words.exact v _ _
    · simp [paddedFactor, hp, show counters (0 : Entry Param Gadget) = 0 from rfl]

end Uniform

variable {Q : Type} [Fintype Q] {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- The public grid of conditioned private boxes carries every original
unary position, including coincident host cells and shared padded channels. -/
noncomputable def gridWords : PowerWords Team Param Gadget b
    ((N.cellNetwork cell position).uniformGrid src dst H)
    (conditionedGridTags cell position packing tags hidden) :=
  (words.cellWords cell position hidden).paddedWords packing

end Diagonal.CellEntries.PowerWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCubeNetwork
section
/-!
# Realizing the cube identity as tagged physical bit networks

For one packet of §8.2, the two external words of an antipodal pair
are attached to their respective cube vertices. Every supplied edge
has one shared bit word, even when several incident half-edge indices
occur in the local matrix notation. The labels name individual matrix
positions and therefore retain the multiplicities required in §11.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Crossing VPVNP.WireTensor VPVNP.MotifBase VPVNP.RAMSerialization
open Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical

variable {n b h K s D : ℕ}

/-- External ends of the antipodal pairs in an individual packet. -/
abbrev Ends (n : ℕ) := Vertex n × Bool

/-- In a selected term the only internal cables are the cube edges. Width zero
still has one possible word and contributes no communication cost. -/
def packetNetwork (D b s : ℕ) (u : Selector n K h) :
    Network D (Ends n) (fun _ => h*b) where
  Site := Vertex (n+1)
  Edge := Edge (n+1)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Prod.fst
  dst := head
  width := payload (onEdge s) u.2
  attach := fun p => if p.2 then stop p.1 else start p.1
  position := fun _ => 0
  in_ball := by simp

def demandInput (x : Ports (fun _ : Ends n => h*b)) (v : Vertex (n+1)) :
    DemandBasis n b h v :=
  ⟨fun e _ => (wordBits _).symm (x (e,false)), fun e _ => (wordBits _).symm (x (e,true))⟩

/-- Read the matrix entry identified by the external antipodal words and
the local incident cube cables. -/
def packetTables {A : Type*} (label : TableEntry n b h K s → A) (D : ℕ)
    (u : Selector n K h) : (packetNetwork D b s u).Tables A := fun v y x =>
  label ⟨u, v,
    ⟨fun e hv => (wordBits _).symm (x ⟨(e,false), hv.symm⟩),
      fun e hv => (wordBits _).symm (x ⟨(e,true), hv.symm⟩)⟩,
    ⟨fun e hv => (wordBits _).symm (y ⟨e, Or.inl hv.symm⟩),
      fun e hv => (wordBits _).symm (y ⟨e, Or.inr hv.symm⟩)⟩⟩

variable {E : Type*} [CommRing E]

/-- The tensor contraction for a selected term is exactly the indicated
local linear map on the supply tensor. This reindexes the actual bit-word
assignments using the integer basis `Fin (2^width)`. -/
theorem packet_value (table : TableEntry n b h K s → E) (D : ℕ) (u : Selector n K h)
    (x : Ports (fun _ : Ends n => h*b)) :
    (packetNetwork D b s u).value (packetTables table D u) x =
      ∑ z : (e : Edge (n+1)) → Fin (2 ^ payload (onEdge s) u.2 e),
        ∏ v, table ⟨u,v,demandInput x v,edgeAssignment Prod.fst head z v⟩ := by
  let code : (packetNetwork D b s u).Assignment ≃
      (∀ e, Fin (2 ^ payload (onEdge s) u.2 e)) :=
    Equiv.piCongrRight fun _ => (wordBits _).symm
  exact Fintype.sum_equiv code _ _ fun _ => rfl

/-- A single packet, after ordinary summation over its selectors, realizes
exactly its antipodal equality checks. -/
theorem packet_sum (table : TableEntry n b h K s → E) (ht : ValidTables table) (D : ℕ)
    (x : Ports (fun _ : Ends n => h*b)) :
    (∑ u, (packetNetwork D b s u).value (packetTables table D u) x) =
      ∏ e : Vertex n, if x (e,false) = x (e,true) then 1 else 0 := by
  simp_rw [packet_value]
  refine (ht.read (demandInput x)).trans ?_
  simp only [demandInput, Equiv.apply_eq_iff_eq]

/-- Label every selected position with one gadget-count event. Interpreting
the tagged contraction yields the cube identity over the formal parameter
ring, without evaluating the parameter variables. -/
theorem packet_sum_tagged {Param Gadget : Type*} (pos : TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ValidTables (values ∘ pos)) (D : ℕ)
    (x : Ports (fun _ : Ends n => h*b)) :
    (∑ u : Selector n K h, ∑ z : (packetNetwork D b s u).Assignment,
      interpret values (assignmentEntry (packetNetwork D b s u)
        (packetTables (fun i => gadget (Param := Param) (pos i)) D u) z x)) =
      ∏ e : Vertex n, if x (e,false) = x (e,true) then 1 else 0 := by
  have h := congrArg (C : E →+* MvPolynomial Param E) (packet_sum (values ∘ pos) ht D x)
  simpa only [Network.value, Network.read, assignmentEntry, packetTables, map_sum, map_prod,
    interpret_gadget, apply_ite C, map_one, map_zero, Function.comp_apply] using h

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGlobalExpansion
section
/-! # Simultaneous replacement of antipodal packets

Each packet receives its own selector and internal cube cable words. Summing
over these choices enforces equality of its two original endpoint words.
All singleton bits and the tagged host factors are retained throughout.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Crossing Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical

variable {I Sing Param Gadget E : Type*} {n b h K s : ℕ}

abbrev EndpointWords (I : Type*) (n w : ℕ) := I → Ports (fun _ : Ends n => w)

def commonEnds (y : I → Vertex n → Fin (h*b) → Bool) : EndpointWords I n (h*b) :=
  fun i p => y i p.1

/-- The tagged global product records the host and the multiplicities of every
gadget position selected by every packet. A failed host check propagates zero. -/
noncomputable def globalEntry [Fintype I] (pos : I → TableEntry n b h K s → Gadget) (D : ℕ)
    (host : (Sing → Bool) → (I → Ports (fun _ : Ends n => h*b)) → Entry Param Gadget)
    (w : Sing → Bool) (x : I → Ports (fun _ : Ends n => h*b)) (u : I → Selector n K h)
    (z : ∀ i, (packetNetwork D b s (u i)).Assignment) : Entry Param Gadget :=
  host w x * ∏ i, assignmentEntry (packetNetwork D b s (u i))
    (packetTables (fun p => gadget (Param := Param) (pos i p)) D (u i)) (z i) (x i)

variable [Fintype I] [CommRing E]

private theorem sum_internal (pos : I → TableEntry n b h K s → Gadget) (values : Gadget → E)
    (ht : ∀ i, ValidTables (values ∘ pos i)) (D : ℕ)
    (host : (Sing → Bool) → EndpointWords I n (h*b) → Entry Param Gadget)
    (w : Sing → Bool) (x : EndpointWords I n (h*b)) :
    (∑ u : I → Selector n K h, ∑ z : ∀ i, (packetNetwork D b s (u i)).Assignment,
      interpret values (globalEntry pos D host w x u z)) =
      interpret values (host w x) * ∏ i, ∏ e : Vertex n, if x i (e,false) = x i (e,true) then 1 else 0 := by
  let f (i : I) (u : Selector n K h) (z : (packetNetwork D b s u).Assignment) :=
    interpret values (assignmentEntry (packetNetwork D b s u)
      (packetTables (fun p => gadget (Param := Param) (pos i p)) D u) z (x i))
  simp only [globalEntry, map_mul, map_prod]
  change (∑ u : I → Selector n K h, ∑ z : ∀ i, (packetNetwork D b s (u i)).Assignment,
    interpret values (host w x) * ∏ i, f i (u i) (z i)) = _
  simp_rw [← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ u : I → Selector n K h, ∏ i, ∑ z, f i (u i) z :=
      Finset.sum_congr rfl fun u _ => (Fintype.prod_sum (fun i z => f i (u i) z)).symm
    _ = ∏ i, ∑ u, ∑ z, f i u z := (Fintype.prod_sum (fun i u => ∑ z, f i u z)).symm
    _ = _ := Finset.prod_congr rfl fun i _ => packet_sum_tagged (pos i) values (ht i) D (x i)

theorem sum_ends (host : EndpointWords I n (h*b) → MvPolynomial Param E) :
    (∑ x, host x * ∏ i, ∏ e : Vertex n, if x i (e,false) = x i (e,true) then 1 else 0) =
    ∑ y : I → Vertex n → Fin (h*b) → Bool, host (commonEnds y) := by
  symm
  apply Fintype.sum_of_injective commonEnds
  · intro a b hab
    funext i e
    exact congrFun (congrFun hab i) (e, false)
  · intro x hx
    have hd : ¬∀ i e, x i (e,false) = x i (e,true) := by
      intro hh
      apply hx
      refine ⟨fun i e => x i (e,false), ?_⟩
      funext i ⟨e,j⟩
      cases j with
      | false => rfl
      | true => exact hh i e
    push Not at hd
    obtain ⟨i,e,he⟩ := hd
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    simp [he]
  · intro y
    simp [commonEnds]

variable [Fintype Sing]

/-- The full sum over all packet selectors, internal cube assignments and
independent endpoint words equals the old sum with a single word per wire. -/
theorem packet_global_expansion (pos : I → TableEntry n b h K s → Gadget) (values : Gadget → E)
    (ht : ∀ i, ValidTables (values ∘ pos i)) (D : ℕ)
    (host : (Sing → Bool) → (I → Ports (fun _ : Ends n => h*b)) → Entry Param Gadget) :
    (∑ w, ∑ x, ∑ u : I → Selector n K h, ∑ z : ∀ i, (packetNetwork D b s (u i)).Assignment,
      interpret values (globalEntry pos D host w x u z)) =
    ∑ w, ∑ y : I → Vertex n → Fin (h*b) → Bool, interpret values (host w (fun i p => y i p.1)) := by
  apply Finset.sum_congr rfl
  intro w _
  simp_rw [sum_internal pos values ht D host w]
  exact sum_ends (fun x => interpret values (host w x))

/-- Reject failing global records before interpretation. Passing records whose
scalar values happen to vanish remain in the sum with their gadget counts. -/
theorem packet_global_expansion_passing (pos : I → TableEntry n b h K s → Gadget) (values : Gadget → E)
    (ht : ∀ i, ValidTables (values ∘ pos i)) (D : ℕ)
    (host : (Sing → Bool) → (I → Ports (fun _ : Ends n => h*b)) → Entry Param Gadget) :
    (∑ w, ∑ x, ∑ u : I → Selector n K h,
      ∑ z ∈ Finset.univ.filter (fun z => globalEntry pos D host w x u z ≠ 0),
        interpret values (globalEntry pos D host w x u z)) =
    ∑ w, ∑ y : I → Vertex n → Fin (h*b) → Bool, interpret values (host w (fun i p => y i p.1)) := by
  rw [← packet_global_expansion pos values ht D host]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro z _ hz
  have h : globalEntry pos D host w x u z = 0 := by simpa using hz
  rw [h, map_zero]

end Cube

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0199
section


-- SOURCE OAI.Computability.BorderVNP.TeamProbeStage
section
/-! # Staging and appending one physical half of a team memory probe -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP BurstRAM RAMTape RAMSerialization

/-- The four words carried by a logical memory probe. -/
inductive Operand where
  | address | tick | before | after
  deriving DecidableEq

instance : Fintype Operand where
  elems := {.address, .tick, .before, .after}
  complete k := by cases k <;> decide

/-- Original inputs, widened copies, the record buffer and a scratch port. -/
inductive Port where
  | operand (k : Operand)
  | lifted (k : Operand)
  | buffer (p : RecordBuffer.Port)
  | temp
  deriving DecidableEq, Fintype

/-- A single read or write half of the probe in the sorting word format. -/
def half {W : ℕ} (z : Operand → Word W) (phase : Bool) : WordRecord W :=
  ⟨if phase then .write else .read, z .address, if phase then z .after else z .before,
   z .tick, Fin.ofNat (2^W) (2*(z .address).val+phase.toNat)⟩

/-- The staged fields have bounded widths, and the widened operands remain available. -/
structure Ready {W : ℕ} (hw : 2 ≤ W) (H : ℕ) (z : Operand → Word W)
    (rs : List (WordRecord W)) (s : Stacks Port) : Prop where
  lifted : ∀ k, s (.lifted k) = BurstRAM.wordBits (z k)
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.buffer)
  fields : ∀ j, (s (.buffer (.field j))).length ≤ W

def source (phase : Bool) : Fin 5 → Operand :=
  ![.address, .address, if phase then .after else .before, .tick, .address]

def operation (phase : Bool) : Fin 5 → TeamTapeInputEmit.Op :=
  ![.literal (if phase then 3 else 2), .copy, .copy, .copy, .double phase]

def ports (k : Operand) : TeamTapeInputEmit.Port → Port
  | .bits => .temp
  | .cursor => .lifted k
  | .buffer p => .buffer p

private theorem ports_inj (k : Operand) : Function.Injective (ports k) := by
  intro a b he
  cases a <;> cases b <;> simp_all [ports]

variable {W H : ℕ} {hw : 2 ≤ W} {z : Operand → Word W}
variable {rs : List (WordRecord W)} {s : Stacks Port} {phase : Bool}

private theorem field_value (ha : 2*(z .address).val+phase.toNat < 2^W) (j : Fin 5) :
    Fin.ofNat (2^W) ((operation phase j).eval (z (source phase j)).val) =
      (recordFormat hw).words (some (half z phase)) j := by
  have small : 4 ≤ 2^W := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have hz (k : Operand) : (z k).val < 2^W := (z k).isLt
  have haddr : (z .address).val < 2^W := by omega
  fin_cases j <;> cases phase <;> apply Fin.ext <;>
    first | rfl | (change (_ % (2^W)) = _; simp [operation, source, TeamTapeInputEmit.Op.eval,
      half, recordFormat, Nat.mod_eq_of_lt (show 2 < 2^W by omega),
      Nat.mod_eq_of_lt (show 3 < 2^W by omega)]; first | rfl | exact Nat.mod_eq_of_lt haddr | exact Nat.mod_eq_of_lt (hz _))

def load (phase : Bool) (j : Fin 5) : FiniteRoutine Port :=
  (TeamTapeInputEmit.load (.stage j) (operation phase j)).onPorts (ports (source phase j))

private theorem load_runs (ready : Ready hw H z rs s) (ha : 2*(z .address).val+phase.toNat < 2^W)
    (j : Fin 5) :
    (load phase j).Runs ((s (.buffer (.field j))).length+7*W+3) s
      (Function.update s (.buffer (.field j)) (BurstRAM.wordBits ((recordFormat hw).words (some (half z phase)) j))) := by
  let p := ports (source phase j)
  have h := TeamTapeInputEmit.load_runs (.stage j) (operation phase j) (s ∘ p)
    (z (source phase j)) (ready.lifted _) ready.buffer.scratch ready.buffer.output
  simp only [TeamTapeInputEmit.Move.dst] at h
  rw [field_value (hw := hw) ha j] at h
  apply FiniteRoutine.runs_onPorts_framed _ (ports_inj _) h (fun _ => rfl)
  · intro k
    cases k with
    | bits | cursor => simp [ports, p]
    | buffer i =>
      by_cases hi : i = .field j <;> simp [ports, p, hi]
  · intro k hk
    exact Function.update_of_ne (Ne.symm (hk (.buffer (.field j)))) ..

private theorem updateField (ready : Ready hw H z rs s) (j : Fin 5) (v : Word W) :
    Ready hw H z rs (Function.update s (.buffer (.field j)) (BurstRAM.wordBits v)) := by
  refine ⟨fun k => by simpa using ready.lifted k, ?_, ?_⟩
  · obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ready.buffer
    exact ⟨h1, by simpa using h2, by simpa using h3, by simpa using h4,
      by simpa using h5, by simpa using h6⟩
  · intro i
    by_cases hij : i = j
    · subst i; simp
    · simpa [hij] using ready.fields i

def stage (phase : Bool) : List (Fin 5) → FiniteRoutine Port
  | [] => .ret
  | j :: js => (load phase j).followedBy (stage phase js)

private theorem stage_runs (ready : Ready hw H z rs s) (ha : 2*(z .address).val+phase.toNat < 2^W)
    (js : List (Fin 5)) :
    ∃ t out, t ≤ js.length*(8*W+3)+1 ∧ (stage phase js).Runs t s out ∧
      Ready hw H z rs out ∧ (∀ k, out (.operand k) = s (.operand k)) ∧ out .temp = s .temp ∧
      ∀ j, out (.buffer (.field j)) =
        if j ∈ js then BurstRAM.wordBits ((recordFormat hw).words (some (half z phase)) j)
        else s (.buffer (.field j)) := by
  induction js generalizing s with
  | nil => exact ⟨1,s,by simp,Routine.runs_ret s,ready,fun _ => rfl,rfl,by simp⟩
  | cons j js ih =>
    let v := (recordFormat hw).words (some (half z phase)) j
    let mid := Function.update s (.buffer (.field j)) (BurstRAM.wordBits v)
    obtain ⟨t,out,ht,hr,hs,hk,htmp,hf⟩ := ih (s := mid) (updateField ready j v)
    refine ⟨_,out,?_,(load_runs ready ha j).followedBy hr, hs,
      fun k => by simpa [mid] using hk k, by simpa [mid] using htmp, ?_⟩
    · rw [List.length_cons, Nat.succ_mul js.length (8*W+3)]; have := ready.fields j; omega
    · intro i
      rw [hf]
      by_cases hi : i ∈ js <;> by_cases hj : i = j <;> simp_all [mid, v]

/-- Stage the five fields of one probe half and append their serialized slot. -/
def emitHalf (phase : Bool) : FiniteRoutine Port :=
  (stage phase (List.finRange 5)).followedBy (RecordBuffer.appendRecord.onPorts Port.buffer)

/-- Emitting a physical probe half uses one free slot and preserves the input operands
and scratch port. The tick and phase ordinal are the ones used by the physical sorter. -/
theorem emitHalf_runs (ready : Ready hw H z rs s) (ha : 2*(z .address).val+phase.toNat < 2^W)
    (free : rs.length < 4*H) :
    ∃ t out, t ≤ 65*W+28 ∧ (emitHalf phase).Runs t s out ∧
      Ready hw H z (rs ++ [half z phase]) out ∧
      (∀ k, out (.operand k) = s (.operand k)) ∧ out .temp = s .temp := by
  obtain ⟨t,mid,ht,hr,hm,hk,htmp,hfields⟩ := stage_runs ready ha (List.finRange 5)
  let r := half z phase
  have hf (j : Fin 5) : mid (.buffer (.field j)) = BurstRAM.wordBits ((recordFormat hw).words (some r) j) :=
    by simpa only [List.mem_finRange, ite_true] using hfields j
  obtain ⟨em, holds⟩ := hm.buffer.emit free r hf
  let small := RecordBuffer.emitted (mid ∘ Port.buffer) (List.replicate (4*H-(rs.length+1)) true)
    (List.ofFn ((recordFormat hw).encode (some r)))
  let out := installStacks Port.buffer mid small
  have hu (k : RecordBuffer.Port) : out (.buffer k) = small k :=
    installStacks_at (fun _ _ he => Port.buffer.inj he) ..
  have ho {k : Port} (hk' : ∀ p, Port.buffer p ≠ k) : out k = mid k := installStacks_outside _ _ hk'
  have he : (RecordBuffer.appendRecord.onPorts Port.buffer).Runs (25*W+12) mid out :=
    RecordBuffer.appendRecord.runs_onPorts_framed (fun _ _ hh => Port.buffer.inj hh) em
      (fun _ => rfl) hu (fun _ h => ho h)
  refine ⟨_,out,?_,hr.followedBy he,?_,fun k => (ho (by simp)).trans (hk k), (ho (by simp)).trans htmp⟩
  · rw [List.length_finRange] at ht; omega
  · refine ⟨fun k => (ho (by simp)).trans (hm.lifted k), ?_, ?_⟩
    · have eq : out ∘ Port.buffer = small := funext hu
      rw [eq]; exact holds
    · intro j
      rw [hu]
      simpa [small, RecordBuffer.emitted] using hm.fields j

end TeamProbeEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamProbeEmit
section
/-! # Appending an arbitrary ordinary or burst probe to the physical sorter

The four source ports contain the full logical RAM words. The fixed callback preserves
them, zero-extends them into one-bit-wider work registers, then emits the read half
and write half of the probe at the common tick. This supports every logical RAM address
and every previous and resulting word, including values at the top of the word range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP BurstRAM RAMTape RAMSerialization

variable {w H : ℕ}

/-- Companion-paper record prescribed by the four current RAM registers. -/
def probe (z : Operand → Word w) : TeamRecords.Record (Word w) :=
  ⟨(z .address).val, (z .tick).val, z .before, z .after⟩

/-- Extra width gives an unused phase bit at both ends of the whole address space. -/
theorem probeFits (z : Operand → Word w) : TeamTapeSorting.ProbeFits (widenRecord (probe z)) :=
  probeFits_widenRecord (probe z) (z .address).isLt (z .tick).isLt

/-- Both physical emissions are exactly the old read/write pair of the widened logical probe. -/
theorem halves_eq_pair (z : Operand → Word w) :
    [half (widen ∘ z) false, half (widen ∘ z) true] =
      TeamTapeSorting.wordPair (widenRecord (probe z)) (probeFits z) := by
  have hf := (probeFits z).1
  change 2*(z .address).val+1 < 2^(w+1) at hf
  simp only [TeamTapeSorting.wordPair, List.cons.injEq, and_true]
  constructor <;> apply WordRecord.record_injective <;>
    simp [half, probe, widenRecord, widen, WordRecord.record, WordRecord.ofRecord,
      TeamRecords.inputRecord, TeamRecords.outputRecord,
      Nat.mod_eq_of_lt (show 2*(z .address).val < 2^(w+1) by omega), Nat.mod_eq_of_lt hf]

private def widenedBank (ks : List Operand) (z : Operand → Word w) (s : Stacks Port) : Stacks Port
  | .lifted i => if i ∈ ks then BurstRAM.wordBits (widen (z i)) else s (.lifted i)
  | k => s k

private theorem widenAll_runs (ks : List Operand) (z : Operand → Word w) (s : Stacks Port)
    (hz : ∀ k, s (.operand k) = BurstRAM.wordBits (z k)) (ht : s .temp = [])
    (hold : ∀ k, (s (.lifted k)).length ≤ w+1) :
    ∃ t ≤ ks.length*(6*w+5)+1, (extendAll .temp Port.operand Port.lifted ks).Runs t s (widenedBank ks z s) := by
  induction ks generalizing s with
  | nil =>
    have he : widenedBank [] z s = s := by funext k; cases k <;> simp [widenedBank]
    exact ⟨1, by simp, he.symm ▸ Routine.runs_ret s⟩
  | cons k ks ih =>
    let u := Function.update s (.lifted k) (BurstRAM.wordBits (widen (z k)))
    have head := extendWord_runs (.operand k) (.lifted k) .temp (by simp) (by simp) (by simp) s ht
    rw [hz, length_wordBits, ← wordBits_widen] at head
    have hu (i) : u (.operand i) = BurstRAM.wordBits (z i) := by simpa [u] using hz i
    have hlen (i) : (u (.lifted i)).length ≤ w+1 := by
      by_cases hi : i = k
      · simp [u, hi]
      · simpa [u, hi] using hold i
    obtain ⟨t, htime, tail⟩ := ih u hu (by simpa [u] using ht) hlen
    have hbank : widenedBank ks z u = widenedBank (k::ks) z s := by
      funext p
      cases p with
      | lifted i => by_cases hi : i=k <;> simp [widenedBank, u, hi]
      | _ => simp [widenedBank, u]
    rw [hbank] at tail
    refine ⟨_, ?_, head.followedBy tail⟩
    rw [List.length_cons, Nat.succ_mul ks.length (6*w+5)]; have := hold k; omega

def operands : List Operand := [.address, .tick, .before, .after]

private theorem mem_operands (k : Operand) : k ∈ operands := by cases k <;> decide

/-- One reusable fixed stack table. Scratch copies from the last probe may still be present. -/
def program : FiniteRoutine Port :=
  (extendAll .temp Port.operand Port.lifted operands).followedBy
    ((emitHalf false).followedBy (emitHalf true))

/-- Interface at the four arbitrary word operands and the current physical sorter buffer. -/
structure Staged (hw : 2 ≤ w+1) (H : ℕ) (z : Operand → Word w)
    (rs : List (WordRecord (w+1))) (s : Stacks Port) : Prop where
  operands : ∀ k, s (.operand k) = BurstRAM.wordBits (z k)
  scratch : s .temp = []
  work : ∀ k, (s (.lifted k)).length ≤ w+1
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.buffer)
  fields : ∀ j, (s (.buffer (.field j))).length ≤ w+1

/-- Explicit deterministic bound and postcondition for appending the read of the old word
and write of the new word. The same four RAM inputs remain available on return. -/
theorem runs {hw : 2 ≤ w+1} {z : Operand → Word w} {rs : List (WordRecord (w+1))}
    {s : Stacks Port} (hs : Staged hw H z rs s) (free : rs.length+2 ≤ 4*H) :
    ∃ t out, t ≤ 154*w+207 ∧ program.Runs t s out ∧
      Staged hw H z (rs ++ TeamTapeSorting.wordPair (widenRecord (probe z)) (probeFits z)) out := by
  obtain ⟨t, htime, lift⟩ := widenAll_runs operands z s hs.operands hs.scratch hs.work
  let u := widenedBank operands z s
  have ready : Ready hw H (widen ∘ z) rs u :=
    ⟨fun k => by simp [u, widenedBank, mem_operands], hs.buffer, hs.fields⟩
  have hbound := (probeFits z).1
  change 2*(z .address).val+1 < 2^(w+1) at hbound
  obtain ⟨n, mid, hn, one, hm, preserved, htmp⟩ :=
    emitHalf_runs (phase := false) ready (by change 2*(z .address).val+0 < 2^(w+1); omega) (by omega)
  obtain ⟨m, out, hm', two, hend, hsaved, htmp'⟩ :=
    emitHalf_runs (phase := true) hm hbound (by simp; omega)
  have he : (rs ++ [half (widen ∘ z) false]) ++ [half (widen ∘ z) true] =
      rs ++ TeamTapeSorting.wordPair (widenRecord (probe z)) (probeFits z) := by
    rw [← halves_eq_pair, List.append_assoc]; rfl
  rw [he] at hend
  refine ⟨_, out, ?_, lift.followedBy (one.followedBy two), ?_⟩
  · change t ≤ 4*(6*w+5)+1 at htime; omega
  · exact ⟨fun k => (hsaved k).trans ((preserved k).trans (hs.operands k)),
      htmp'.trans (htmp.trans hs.scratch), fun k => by rw [hend.lifted k, length_wordBits],
      hend.buffer, hend.fields⟩

end TeamProbeEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalPaddingBalance
section
/-! # Translating balanced bit loads to the public interval capacities

The finite bit indicators in Lemma 8.2 count the exact live integer width
in the corresponding interval, including the bin with equal labels.
Rounding to the paper's next multiple of the fixed cube block width gives
a common capacity for every bin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

variable {E C L : Type*} {m : ℕ}

/-- Public ordered pair of labels of a numbered cable. -/
def cablePair (ord : E ≃ Fin m) (src dst : E → C) (label : C → L) (i : Fin m) : L × L :=
  (label (src (ord.symm i)), label (dst (ord.symm i)))

/-- The balancing scan counts precisely the occupied interval positions. -/
theorem load_eq_balancing [Fintype E] [Fintype C] [DecidableEq C] [DecidableEq L]
    (ord : E ≃ Fin m) (src dst : E → C) (width : E → ℕ) (label : C → L)
    (distinct : ∀ e, src e ≠ dst e) (u v : L) :
    (load (cablePair ord src dst label) (width ∘ ord.symm) (u,v) : ℝ) =
      Balancing.load (Balancing.cable (fun b : Balancing.Bits width => src b.1)
        (fun b : Balancing.Bits width => dst b.1) u v) label := by
  let f (e : E) : ℝ := if label (src e) = u ∧ label (dst e) = v then 1 else 0
  have hh (b : Balancing.Bits width) :
      Balancing.hit (Balancing.cable (fun b : Balancing.Bits width => src b.1)
        (fun b : Balancing.Bits width => dst b.1) u v b) label = f b.1 := by
    simp [Balancing.hit, Balancing.cable, f, (distinct b.1).symm]
  rw [Balancing.load]
  simp only [hh]
  rw [Balancing.sum_bits width f]
  unfold load
  rw [Nat.cast_sum]
  apply Fintype.sum_equiv ord.symm
  intro i
  by_cases h : label (src (ord.symm i)) = u ∧ label (dst (ord.symm i)) = v <;>
    simp [binWidth, cablePair, f, h]

/-- Number of consecutive blocks in each ordered pair as in §8.2. -/
noncomputable def blocksFor (W : ℝ) (bc Z : ℕ) : ℕ := ⌈4*W/(bc*Z^2 : ℕ)⌉₊

/-- Rounding the public upper bound on the count provides the exact common
physical capacity needed by the interval embedding. -/
theorem load_le_blocks [Fintype E] [Fintype C] [DecidableEq C] [DecidableEq L]
    (ord : E ≃ Fin m) (src dst : E → C) (width : E → ℕ) (label : C → L)
    (distinct : ∀ e, src e ≠ dst e) {W : ℝ} (hW : 0 ≤ W) {bc Z : ℕ}
    (hb : 0 < bc) (hZ : 0 < Z)
    (balanced : ∀ u v, Balancing.load (Balancing.cable
      (fun b : Balancing.Bits width => src b.1) (fun b : Balancing.Bits width => dst b.1) u v)
      label ≤ 4*W/(Z : ℝ)^2) (p : L × L) :
    load (cablePair ord src dst label) (width ∘ ord.symm) p ≤ blocksFor W bc Z * bc := by
  rcases p with ⟨u,v⟩
  have hcap : 4*W/(Z:ℝ)^2 ≤ (pairWidth W bc Z : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (pairWidth_bounds hW hb hZ).1
  have h := (load_eq_balancing ord src dst width label distinct u v).le.trans ((balanced u v).trans hcap)
  rw [pairWidth, Nat.mul_comm bc] at h
  exact_mod_cast h

/-- The load bound survives decoding integer label codes into their product
alphabet. Distinctness is required of the cells, not of their assigned labels. -/
theorem balanced_decode [Fintype E] [Fintype C] [DecidableEq C] [DecidableEq L]
    {A : Type*} [DecidableEq A] (decode : A ≃ L) (src dst : E → C) (width : E → ℕ)
    (code : C → A) (distinct : ∀ e, src e ≠ dst e) (bound : ℝ)
    (balanced : ∀ u v, Balancing.load (Balancing.cable
      (fun b : Balancing.Bits width => src b.1) (fun b : Balancing.Bits width => dst b.1) u v)
      code ≤ bound) (u v : L) :
    Balancing.load (Balancing.cable (fun b : Balancing.Bits width => src b.1)
      (fun b : Balancing.Bits width => dst b.1) u v) (decode ∘ code) ≤ bound := by
  have ord := Fintype.equivFin E
  rw [← load_eq_balancing ord _ _ _ _ distinct]
  have h := balanced (decode.symm u) (decode.symm v)
  rw [← load_eq_balancing ord _ _ _ _ distinct] at h
  simpa only [load, binWidth, cablePair, Function.comp_apply, Prod.mk.injEq,
    ← Equiv.eq_symm_apply] using h

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupChargeRoom
section
/-! # Room for group communication at the rounded team scales

Rounding the packet capacity costs at most one block per ordered label pair.
The alphabet absorbs the fixed per-packet expansion and the number of teams,
while the exterior width absorbs the private description and the two possible literal fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Filter TeamScales

/-- One processor on one team already supplies half the real exterior scale. -/
theorem eventually_exterior_volume_lower {ξ : ℝ} (hξ : 0 < 1 - ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r → 1 ≤ R →
      (k : ℝ) ^ (1 - ξ) / 2 ≤ (exterior ξ r k * R : ℕ) := by
  filter_upwards [eventually_rpow_gap hξ 2] with k hk
  rw [Real.rpow_zero, mul_one] at hk
  have hfloor := Nat.lt_floor_add_one ((k : ℝ) ^ (1 - ξ))
  change _ < (width k (1 - ξ) : ℝ) + 1 at hfloor
  intro r R hr hR
  have hwidth : width k (1 - ξ) ≤ exterior ξ r k * R :=
    (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_mul_of_pos_right _ hR)
  exact le_trans (by linarith only [hk, hfloor] : (k : ℝ) ^ (1 - ξ) / 2 ≤ width k (1 - ξ))
    (by exact_mod_cast hwidth)

/-- The sum of the rounded physical capacities is at most five volume budgets. -/
theorem eventually_padded_charge {α ξ : ℝ} (hα : 0 < α) (a bc : ℕ) (hbc : 0 < bc)
    (hgap : 8 * α * a < 1 - ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ W : ℝ, (k : ℝ) ^ (1 - ξ) / 2 ≤ W →
      let Z := (alphabet α k) ^ a
      ((blocksFor W bc Z * bc * Z ^ 2 : ℕ) : ℝ) ≤ 5 * W := by
  filter_upwards [eventually_labelCount_power hα a 2,
    eventually_rpow_gap hgap (2 * bc), eventually_ge_atTop 1] with k hZ hgapk hk
  intro W hW Z
  have hpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd : 0 < alphabet α k := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hpos _)
  have hZpos : 0 < Z := pow_pos hd a
  have hWpos : 0 ≤ W := (by positivity : 0 ≤ (k : ℝ) ^ (1 - ξ) / 2).trans hW
  have hZ' : (Z : ℝ) ^ 2 ≤ (k : ℝ) ^ (8 * α * a) := by
    have he : 4 * α * a * (2 : ℕ) = 8 * α * a := by push_cast; ring
    rw [he] at hZ
    exact hZ
  have hround : (bc : ℝ) * Z ^ 2 ≤ W := by
    have h := (mul_le_mul_of_nonneg_left hZ' (by positivity : 0 ≤ 2 * (bc : ℝ))).trans hgapk
    linarith only [h, hW]
  have hp := (pairWidth_bounds hWpos hbc hZpos).2
  rw [pairWidth, Nat.mul_comm bc] at hp
  change ((blocksFor W bc Z * bc : ℕ) : ℝ) * Z ^ 2 < _ at hp
  rw [Nat.cast_mul, Nat.cast_pow]
  linarith only [hp, hround]

/-- Uniform thresholds for the coordinate fraction, single-group load, padded
volume and incoming data of a physical team schedule. -/
theorem eventually_group_charge_room {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < α / 3)
    (a bc M : ℕ) (hbc : 0 < bc) (hgap : 8 * α * a < 1 - ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r → 1 ≤ R → (R : ℝ) ≤ (k : ℝ) ^ (2 * α) →
      let d := alphabet α k
      let W := exterior ξ r k * R
      (a : ℝ) / d ≤ 1 / 10 ^ 6 ∧ 1024 * (10 * (M + 1) + 4) * R ≤ d ∧
        blocksFor W bc (d ^ a) * bc * (d ^ a) ^ 2 ≤ 5 * W ∧
        ∀ width : ℕ, width ≤ 3 * R * r * literal α k → 4096 * width ≤ W := by
  have hext : 0 < 1 - ξ := lt_of_le_of_lt (by positivity) hgap
  let C : ℕ := 1024 * (10 * (M + 1) + 4)
  filter_upwards [eventually_rpow_gap (show 0 < 3 * α by positivity) (10 ^ 6 * (a : ℝ)),
    eventually_rpow_gap (show 2 * α < 3 * α by linarith) C,
    eventually_padded_charge hα a bc hbc hgap, eventually_exterior_volume_lower hext,
    eventually_literals_le hξ 12288, eventually_ge_atTop 1] with k ha hC hpad hW hdata hk
  intro r R hr hR hRmax d W
  have hceil : (k : ℝ) ^ (3 * α) ≤ d := Nat.le_ceil _
  have hd : 0 < (d : ℝ) := (Real.rpow_pos_of_pos (by exact_mod_cast hk) _).trans_le hceil
  rw [Real.rpow_zero, mul_one] at ha
  refine ⟨(div_le_iff₀ hd).mpr (by linarith only [ha, hceil]), ?_, ?_, ?_⟩
  · have h := (mul_le_mul_of_nonneg_left hRmax (Nat.cast_nonneg C)).trans (hC.trans hceil)
    exact_mod_cast h
  · exact_mod_cast hpad W (hW r R hr hR)
  · intro width hwidth
    calc
      4096 * width ≤ 4096 * (3 * R * r * literal α k) := Nat.mul_le_mul_left _ hwidth
      _ = (12288 * r * literal α k) * R := by ring
      _ ≤ W := Nat.mul_le_mul_right R (hdata r)

end Cube.Physical

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0197x1
section


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubeTerms
section
/-! # The scalar field sum of all genuine cube packet assignments

The independent selectors name one finite cube network per packet. Its internal
edge words and its two external endpoint words are separate indices before the
sum. The antipodal identity collapses them to one common word for each pair.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Cube Crossing MvPolynomial
open scoped BigOperators Classical


/-- One full cube expansion term in Section 8.3, retaining the shared singleton
bits, both endpoint words, the selector of each packet and its genuine cable words. -/
abbrev CubeTerm (I Sing : Type*) (n b h K s D : ℕ) :=
  (Sing → Bool) × (I → Ends n → Fin (h*b) → Bool) ×
    ((u : I → Selector n K h) × ∀ i, (packetNetwork D b s (u i)).Assignment)

variable {I Sing F : Type*} [Fintype I] [CommRing F] {n b h K s D : ℕ}

/-- The assigned host factor times the actual cube table entry at each packet vertex. -/
noncomputable def cubeTermWeight (table : I → TableEntry n b h K s → F)
    (host : (Sing → Bool) → (I → Ends n → Fin (h*b) → Bool) → F) (a : CubeTerm I Sing n b h K s D) : F :=
  host a.1 a.2.1 * ∏ i, ∏ v : (packetNetwork D b s (a.2.2.1 i)).Site,
    (packetNetwork D b s (a.2.2.1 i)).read (packetTables (table i) D (a.2.2.1 i))
      (a.2.2.2 i) (a.2.1 i) v

/-- Summation over the entire unfiltered scalar term type gives exactly the host
sum with each antipodal pair using a single common word. -/
theorem sum_cubeTermWeight [Fintype Sing] (table : I → TableEntry n b h K s → F)
    (valid : ∀ i, ValidTables (table i))
    (host : (Sing → Bool) → (I → Ends n → Fin (h*b) → Bool) → F) (D : ℕ) :
    (∑ a : CubeTerm I Sing n b h K s D, cubeTermWeight table host a) =
      ∑ w : Sing → Bool, ∑ y : I → Vertex n → Fin (h*b) → Bool, host w (fun i e => y i e.1) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.sum_prod_type]
  let row (x : I → Ends n → Fin (h*b) → Bool) (i : I) (u : Selector n K h)
      (z : (packetNetwork D b s u).Assignment) : F :=
    ∏ v : (packetNetwork D b s u).Site, (packetNetwork D b s u).read (packetTables (table i) D u) z (x i) v
  have contract (x : I → Ends n → Fin (h*b) → Bool) :
      (∑ q : (u : I → Selector n K h) × ∀ i, (packetNetwork D b s (u i)).Assignment,
        cubeTermWeight table host (w,x,q)) = host w x * ∏ i, ∏ e : Vertex n,
          if x i (e,false) = x i (e,true) then 1 else 0 := by
    rw [Fintype.sum_sigma]
    change (∑ u : I → Selector n K h, ∑ z : ∀ i, (packetNetwork D b s (u i)).Assignment, host w x * ∏ i, row x i (u i) (z i)) = _
    simp_rw [← Finset.mul_sum]
    congr 1
    calc
      _ = ∑ u : I → Selector n K h, ∏ i, ∑ z, row x i (u i) z :=
        Finset.sum_congr rfl fun u _ => (Fintype.prod_sum fun i z => row x i (u i) z).symm
      _ = ∏ i, ∑ u, ∑ z, row x i u z := (Fintype.prod_sum fun i u => ∑ z, row x i u z).symm
      _ = _ := Finset.prod_congr rfl fun i _ => packet_sum (table i) (valid i) D (x i)
  simp_rw [contract]
  have common := sum_ends (I := I) (n := n) (b := b) (h := h) (Param := Unit) (fun x => C (host w x))
  have result := congrArg (eval (fun _ : Unit => (0:F))) common
  simp only [map_sum,map_mul,map_prod,eval_C,apply_ite,map_one,map_zero] at result
  exact result

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeBudget
section
/-!
# Communication budget for the selected cube coordinate

Every padding slot in a full label pair appears in exactly one packet. Summing
Lemma 8.1 over the resulting packets and adding the singleton pairs gives (8.1)
for every choice of the local selectors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- A packet's subcube, orientation, and consecutive block number. -/
abbrev Packet (n d blocks : ℕ) :=
  (((Fin (n+1) → Symbols d) × Bool) × Fin blocks)

/-- The number of padded slots over all ordered pairs of product labels. -/
def padded (n d blocks b : ℕ) := (blocks*b) * (d^(n+1))^2

/-- The packet incidences occupy at most all padded slots. -/
theorem packet_count (n d blocks b : ℕ) :
    Fintype.card (Packet n d blocks) * (2^n*b) ≤ padded n d blocks b := by
  classical
  have hi := Fintype.card_congr (packetEquiv n d blocks b)
  have cardTail : Fintype.card ((Fin n → Bool) × Fin b) = 2^n*b := by simp
  change _ = Fintype.card ((Packet n d blocks) × ((Fin n → Bool) × Fin b)) at hi
  rw [Fintype.card_prod (Packet n d blocks) _] at hi
  rw [cardTail] at hi
  rw [← hi]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have h := Fintype.card_subtype_le (fun p : Label (n+1) d × Label (n+1) d ↦
    ∀ i, p.1 i ≠ p.2 i)
  change Fintype.card (FullPair (n+1) d) ≤ _ at h
  simpa only [padded, Label, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, sq, mul_comm]
    using Nat.mul_le_mul_right (blocks*b) h

/-- Total selected cube-edge width across one coordinate cut. -/
noncomputable def edgeLoad {n d blocks : ℕ} (w : Packet n d blocks → Edge (n+1) → ℝ)
    (i : Fin (n+1)) := ∑ p, ∑ x : Vertex (n+1), w p (x,i)

/-- The contribution of the singleton wires to a coordinate's crossing width. -/
def singletonLoad (n d blocks b : ℕ) (i : Fin (n+1)) : ℕ :=
  ∑ u : Label (n+1) d, (blocks*b) * ((singletons u).filter fun v ↦ u i ≠ v i).card

/-- The global cut and selector budget (8.1), for the actual enumerated packets and
singleton pairs. The two per-packet hypotheses are exactly the bounds of Lemma 8.1. -/
theorem coordinate_budget (n d blocks b : ℕ) (hd : 0 < d) {η : ℝ} (hη : 0 ≤ η)
    (w : Packet n d blocks → Edge (n+1) → ℝ) (sel : Packet n d blocks → ℝ)
    (hw : ∀ p, ∑ e, w p e ≤ 2*2^n*Real.sqrt (n+1)*b)
    (hs : ∀ p, sel p ≤ η*b) :
    ∃ i, (∀ j, edgeLoad w i + singletonLoad n d blocks b i ≤
        edgeLoad w j + singletonLoad n d blocks b j) ∧
      edgeLoad w i + singletonLoad n d blocks b i + ∑ p, sel p ≤
        padded n d blocks b * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  have packetBits : (Fintype.card (Packet n d blocks) : ℝ) * (2^n*b) ≤ padded n d blocks b :=
    by exact_mod_cast packet_count n d blocks b
  have edgeSum : (∑ i, edgeLoad w i) ≤ 2 * Real.sqrt (n+1) * padded n d blocks b := by
    unfold edgeLoad
    rw [Finset.sum_comm]
    simp_rw [← Fintype.sum_prod_type_right]
    apply (Finset.sum_le_sum fun p _ ↦ hw p).trans
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      _ = 2 * Real.sqrt (n+1) * ((Fintype.card (Packet n d blocks) : ℝ) * (2^n*b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left packetBits (by positivity)
  have single (i : Fin (n+1)) : (singletonLoad n d blocks b i : ℝ) ≤
      padded n d blocks b * ((n+1)/(d : ℝ)) := by
    unfold singletonLoad
    rw [Nat.cast_sum]
    apply (Finset.sum_le_sum (fun u _ ↦ ?_)).trans
      (by simpa only [Nat.cast_add, Nat.cast_one, padded] using singleton_fraction n d (blocks*b) hd)
    exact_mod_cast Nat.mul_le_mul_left (blocks*b) (Finset.card_filter_le _ _)
  have selectors : (∑ p, sel p) ≤ padded n d blocks b * η := by
    apply (Finset.sum_le_sum (fun p _ ↦ hs p)).trans
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hone : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    have hb : (b:ℝ) ≤ 2^n*b := le_mul_of_one_le_left (Nat.cast_nonneg b) hone
    calc
      _ = (Fintype.card (Packet n d blocks) : ℝ) * b * η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans packetBits) hη
  exact minimizing_coordinate (edgeLoad w) (fun i ↦ singletonLoad n d blocks b i)
    edgeSum single selectors

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalEnds
section
/-! # Physical packet-end slots on the padded ordered label pairs

Each scalar wire bit has a slot in an ordered pair of labels and an offset
in that pair. A pair differing in every coordinate is assigned to its
subcube, orientation, and block. The remaining pairs keep singleton wires.
At a cube end the first Boolean tag refers to its source and the second
to its destination; singleton ends refer to the same independent bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open scoped Classical

/-- An ordinal among the padded wires of a public ordered label pair. -/
abbrev Slot (n d blocks width : ℕ) :=
  (Label (n+1) d × Label (n+1) d) × Fin (blocks * width)

/-- Wires whose ordered labels share a symbol stay as singletons. -/
abbrev SingleSlot (n d blocks width : ℕ) :=
  {p : Label (n+1) d × Label (n+1) d // ¬∀ i, p.1 i ≠ p.2 i} × Fin (blocks * width)

def cornerEquiv (n : ℕ) : (Fin n → Bool) ≃ Vertex n :=
  Equiv.piCongrRight fun _ => finTwoEquiv.symm

/-- Split a bit slot into its unique full packet incidence or singleton bit,
retaining the public pair order and contiguous within-pair block numbers. -/
def splitSlot (n d blocks width : ℕ) :
    Slot n d blocks width ≃
      (Packet n d blocks × (Vertex n × Fin width)) ⊕ SingleSlot n d blocks width := by
  let differ (p : Label (n+1) d × Label (n+1) d) := ∀ i, p.1 i ≠ p.2 i
  let pieces := ((Equiv.sumCompl differ).symm.prodCongr (Equiv.refl (Fin (blocks * width)))).trans
    (Equiv.sumProdDistrib _ _ _)
  let packet := ((Equiv.refl (FullPair (n+1) d)).prodCongr finProdFinEquiv.symm).trans
    ((packetEquiv n d blocks width).trans ((Equiv.refl _).prodCongr
      ((cornerEquiv n).prodCongr (Equiv.refl _))))
  exact pieces.trans (Equiv.sumCongr packet (Equiv.refl _))

/-- Read one original end from the local bits of a cube or its retained singleton. -/
def readEnd {n d blocks width : ℕ} (single : SingleSlot n d blocks width → Bool)
    (ends : Packet n d blocks → Vertex n × Bool → Fin width → Bool)
    (dst : Bool) (slot : Slot n d blocks width) : Bool :=
  match splitSlot n d blocks width slot with
  | .inl (p, i, j) => ends p (i, dst) j
  | .inr s => single s

/-- Before expanding any packets, their two end words agree. This is a
bijection between all shared bit assignments on padded slots and the
singleton bits together with one word per antipodal pair in every packet. -/
def commonEquiv (n d blocks width : ℕ) :
    (Slot n d blocks width → Bool) ≃
      (SingleSlot n d blocks width → Bool) ×
        (Packet n d blocks → Vertex n → Fin width → Bool) :=
  ((splitSlot n d blocks width).arrowCongr (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.prodComm _ _).trans
      ((Equiv.refl _).prodCongr ((Equiv.curry _ _ _).trans
        (Equiv.piCongrRight fun _ => Equiv.curry _ _ _)))))

/-- With shared antipodal bits, reading either end is inverse to the slot
reindexing, including pairs with no live wires and empty block families. -/
theorem readEnd_common {n d blocks width : ℕ} (single : SingleSlot n d blocks width → Bool)
    (pairs : Packet n d blocks → Vertex n → Fin width → Bool) (dst : Bool)
    (slot : Slot n d blocks width) :
    readEnd single (fun p e => pairs p e.1) dst slot =
      (commonEquiv n d blocks width).symm (single, pairs) slot := by
  change _ = Sum.elim (fun s => pairs s.1 s.2.1 s.2.2) single (splitSlot n d blocks width slot)
  unfold readEnd
  cases splitSlot n d blocks width slot <;> rfl

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalHost
section
/-! # Reading original local tensors after separating the packet ends

Private cables are still guessed once in their cells. For a cable crossing
cells, the source and destination now read their own packet-end bits.
Every unused slot is pinned at both ends. When all antipodal word pairs
agree this reads exactly the original tagged contraction, on its original
external bits and every private assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial
open scoped Classical

variable {n d blocks width D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- Every individual bit of the original cross-cell cables. -/
abbrev LiveBit := (e : N.CrossingEdge cell) × Fin (N.width e.val)

/-- Read a cable word at one specified site. The two ends of a private
wire refer to the same private assignment. -/
noncomputable def siteWord (v : N.Site) (i : {e : N.Edge // N.src e = v ∨ N.dst e = v})
    (privateBits : ∀ c, N.InsideAssignment cell c)
    (publicBit : Bool → LiveBit N cell → Bool) (j : Fin (N.width i.val)) : Bool :=
  if hc : cell (N.src i.val) = cell (N.dst i.val) then
    privateBits _ ⟨i.val, rfl, hc.symm⟩ j
  else
    publicBit (decide (N.src i.val ≠ v)) ⟨⟨i.val, hc⟩, j⟩

omit [Fintype Cell] in
/-- At common public end bits, each site reads precisely the corresponding
wire in the inverse of the public/private assignment bijection. -/
theorem siteWord_common (v : N.Site) (i : {e : N.Edge // N.src e = v ∨ N.dst e = v})
    (privateBits : ∀ c, N.InsideAssignment cell c) (common : LiveBit N cell → Bool) :
    siteWord N cell v i privateBits (fun _ => common) =
      (N.cellAssignmentEquiv cell).symm ((fun e j => common ⟨e,j⟩), privateBits) i.val := by
  funext j
  by_cases h : cell (N.src i.val) = cell (N.dst i.val)
  · simp [siteWord, Network.cellAssignmentEquiv, h]
  · simp [siteWord, Network.cellAssignmentEquiv, h]

variable {Param Gadget : Type*}

/-- The local entries read in one cell, with independently supplied exterior
ends. This retains every occurrence of a tagged unary or gadget position. -/
noncomputable def cellTag (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c) (pub : Bool → LiveBit N cell → Bool)
    (c : Cell) : Entry Param Gadget :=
  ∏ v : {v : N.Site // cell v = c}, tags v.val (fun i => siteWord N cell v.val i privateBits pub)
    (fun p => x p.val)

/-- The product of local tags becomes the unexpanded tagged path when
public wires have one common bit at their two ends. -/
theorem prod_cellTag_common (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c) (common : LiveBit N cell → Bool) :
    (∏ c, cellTag N cell tags x privateBits (fun _ => common) c) =
      assignmentEntry N tags
        ((N.cellAssignmentEquiv cell).symm ((fun e j => common ⟨e,j⟩), privateBits)) x := by
  change (∏ c, ∏ v : {v : N.Site // cell v = c}, _) = _
  simp_rw [siteWord_common]
  exact Fintype.prod_fiberwise cell (N.read tags ((N.cellAssignmentEquiv cell).symm
    ((fun e j => common ⟨e,j⟩), privateBits)) x)

/-- Tag the original sites and enforce the two physical zero pins on every
padded position missing from the crossing-edge directory. -/
noncomputable def host (slot : LiveBit N cell ↪ Slot n d blocks width)
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c)
    (single : SingleSlot n d blocks width → Bool)
    (ends : Packet n d blocks → Vertex n × Bool → Fin width → Bool) : Entry Param Gadget :=
  if ∀ i ∉ Set.range slot, readEnd single ends false i = false ∧ readEnd single ends true i = false then
    ∏ c, cellTag N cell tags x privateBits (fun dir i => readEnd single ends dir (slot i)) c
  else 0

/-- Replacing separated cube ends by common words recovers the pinned
host value exactly, even when a selected scalar table entry evaluates to zero. -/
theorem host_common (slot : LiveBit N cell ↪ Slot n d blocks width)
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c)
    (single : SingleSlot n d blocks width → Bool) (pairs : Packet n d blocks → Vertex n → Fin width → Bool) :
    let a := (commonEquiv n d blocks width).symm (single, pairs)
    host N cell slot tags x privateBits single (fun p e => pairs p e.1) =
      if ∀ i ∉ Set.range slot, a i = false then
        assignmentEntry N tags
          ((N.cellAssignmentEquiv cell).symm ((fun e j => a (slot ⟨e,j⟩)), privateBits)) x
      else 0 := by
  dsimp only
  simp only [host, readEnd_common, and_self, prod_cellTag_common]

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalVertices
section
/-! # Placing each packet's vertices at its actual product-alphabet labels

Reversing a packet's public orientation flips the first cube coordinate.
The source and destination of every antipodal pair then agree with the
two labels attached to its original padded slot. A cube-edge bit changes
the chosen symbol exactly in its own coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

variable {n d blocks width : ℕ}

/-- The symbol choices of an abstract packet vertex in its concrete cube. -/
def cornerBits (p : Packet n d blocks) (v : Vertex (n+1)) : Fin (n+1) → Bool :=
  fun j => if j = 0 then xor (finTwoEquiv (v j)) p.1.2 else finTwoEquiv (v j)

/-- The product-alphabet label of an actual packet vertex. -/
def vertexLabel (p : Packet n d blocks) (v : Vertex (n+1)) : Label (n+1) d :=
  fun j => if cornerBits p v j then (p.1.1 j).val.2 else (p.1.1 j).val.1

private theorem bit_flip (x : ZMod 2) : finTwoEquiv ((x + (1 : ZMod 2)) : ZMod 2) = !(finTwoEquiv x) := by
  decide +revert

private theorem corner_start (p : Packet n d blocks) (v : Vertex n) :
    cornerBits p (start v) = Fin.cons (α := fun _ : Fin (n+1) => Bool) p.1.2 (fun j => finTwoEquiv (v j)) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · change xor false p.1.2 = p.1.2
    cases p.1.2 <;> rfl
  · simp [cornerBits, start]

private theorem corner_stop (p : Packet n d blocks) (v : Vertex n) :
    cornerBits p (stop v) = fun j => !(Fin.cons (α := fun _ : Fin (n+1) => Bool) p.1.2 (fun k => finTwoEquiv (v k)) j) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · change xor true p.1.2 = !p.1.2
    cases p.1.2 <;> rfl
  · simp [cornerBits, stop, start, bit_flip]

/-- Both labels of an original full-pair slot are the two actual antipodal
vertices used by its selected local tables. -/
theorem inverseSlot_labels (p : Packet n d blocks) (v : Vertex n) (j : Fin width) :
    ((splitSlot n d blocks width).symm (.inl (p, v, j))).1 =
      (vertexLabel p (start v), vertexLabel p (stop v)) := by
  apply Prod.ext <;> funext i
  · unfold vertexLabel
    rw [corner_start]
    rfl
  · unfold vertexLabel
    rw [corner_stop]
    change (if Fin.cons (α := fun _ : Fin (n+1) => Bool) p.1.2 (fun k => finTwoEquiv (v k)) i then _ else _) =
      (if !(Fin.cons (α := fun _ : Fin (n+1) => Bool) p.1.2 (fun k => finTwoEquiv (v k)) i) then _ else _)
    cases Fin.cons (α := fun _ : Fin (n+1) => Bool) p.1.2 (fun k => finTwoEquiv (v k)) i <;> rfl

/-- An actual internal cube edge changes its label only in its own coordinate.
That bit therefore crosses exactly one of the candidate grouping cuts. -/
theorem vertexLabel_head_eq_iff (p : Packet n d blocks) (e : Edge (n+1)) (j : Fin (n+1)) :
    vertexLabel p (head e) j = vertexLabel p e.1 j ↔ j ≠ e.2 := by
  have distinct := (p.1.1 j).property.ne
  by_cases h : j = e.2
  · subst j
    have hflip : cornerBits p (head e) e.2 = !(cornerBits p e.1 e.2) := by
      have he : head e e.2 = e.1 e.2 + (1 : ZMod 2) := by simp [head, step]
      simp only [cornerBits, he, bit_flip]
      split <;> first | rfl | (cases finTwoEquiv (e.1 e.2) <;> cases p.1.2 <;> rfl)
    simp only [vertexLabel, hflip, ne_self_iff_false, iff_false]
    cases cornerBits p e.1 e.2 <;> simp [distinct, Ne.symm distinct]
  · have he : head e j = e.1 j := by simp [head, step, Pi.single_eq_of_ne h]
    have bits : cornerBits p (head e) j = cornerBits p e.1 j := by
      simp only [cornerBits, he]
    simp [vertexLabel, bits, h]

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalDeclaration
section
/-! # Declaring the pair rows for the selected physical cube packets

A packet contributes to the row indexed by the two symbols of its subcube
at the proposed grouping coordinate. A singleton contributes to the row of
its own two endpoint symbols, which can coincide. For each candidate cut
the count uses the actual selected edge widths, independently of the
proposed grouping. Consequently the declared least minimizer and every row
entry are uniquely forced on each passing computation path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.MotifBase
open scoped Classical

variable {n d blocks K h : ℕ}

/-- Each entity to which one public declaration row is assigned. -/
abbrev Item (n d blocks width : ℕ) := Packet n d blocks ⊕ SingleSlot n d blocks width

/-- The unordered pair of groups for a packet or singleton. The diagonal
rows retain the singleton wires with co-located endpoint groups. -/
def itemRow {width : ℕ} (i : Fin (n+1)) : Item n d blocks width → Sym2 (Fin d)
  | .inl p => Sym2.mk (p.1.1 i).val.1 (p.1.1 i).val.2
  | .inr z => Sym2.mk (z.1.val.1 i) (z.1.val.2 i)

/-- The actual label of each cube vertex belongs to the packet's symbol row. -/
theorem vertex_mem_row {width : ℕ} (i : Fin (n+1)) (p : Packet n d blocks) (v : Vertex (n+1)) :
    vertexLabel p v i ∈ itemRow i (.inl p : Item n d blocks width) := by
  simp only [itemRow, Sym2.mem_iff, vertexLabel]
  split <;> simp

/-- Both original endpoint symbols of a singleton belong to its single assigned row. -/
theorem singleton_mem_row {width : ℕ} (i : Fin (n+1)) (z : SingleSlot n d blocks width) :
    z.1.val.1 i ∈ itemRow i (.inr z : Item n d blocks width) ∧
      z.1.val.2 i ∈ itemRow i (.inr z : Item n d blocks width) :=
  ⟨Sym2.mem_mk_left .., Sym2.mem_mk_right ..⟩

/-- A selected packet contributes precisely its internal edges in the cut
direction. A retained singleton contributes its one bit if its symbols differ. -/
def crossCount (b s : ℕ) (select : Packet n d blocks → Selector n K h) :
    Item n d blocks (h*b) → Fin (n+1) → ℕ
  | .inl p, j => ∑ v : Vertex (n+1), payload (onEdge s) (select p).2 (v,j)
  | .inr z, j => (decide (z.1.val.1 j ≠ z.1.val.2 j)).toNat

/-- Counting all internal cube edges whose placed labels differ gives the
packet's declared directional contribution. -/
theorem packet_crossCount (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (p : Packet n d blocks) (j : Fin (n+1)) :
    crossCount b s select (.inl p) j = ∑ e : Edge (n+1),
      if vertexLabel p (head e) j ≠ vertexLabel p e.1 j then payload (onEdge s) (select p).2 e else 0 := by
  simp [crossCount, vertexLabel_head_eq_iff, Fintype.sum_prod_type]

/-- Total actual width crossing a candidate coordinate. -/
def cutWidth (b s : ℕ) (select : Packet n d blocks → Selector n K h) (j : Fin (n+1)) : ℕ :=
  ∑ a : Item n d blocks (h*b), crossCount b s select a j

/-- The public tie-breaking choice of the first minimum directional width. -/
def chosen (b s : ℕ) (select : Packet n d blocks → Selector n K h) : Fin (n+1) :=
  firstMinimum (cutWidth b s select)

/-- Coordinate and all unordered symbol-pair row lengths advertised on the broadcast. -/
abbrev LengthDeclaration (n d : ℕ) :=
  Fin (n+1) × (Sym2 (Fin d) → Fin (n+1) → ℕ)

/-- The actual public checks for a profile's selected packet summands. -/
def passesLengths (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) : Prop :=
  passes itemRow (crossCount b s select) D

/-- The column totals of any proposed coordinate are independent of that
proposal and equal the actual number of crossing bits. -/
theorem sum_pair_lengths (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) :
    (∑ r : Sym2 (Fin d), subtotals itemRow (crossCount b s select) i r j) =
      cutWidth b s select j :=
  sum_subtotals _ _ _ _

/-- The passing declaration has exactly the first minimum and the local rows
computed from the selected summands, including all same-symbol rows. -/
theorem passesLengths_iff (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) :
    passesLengths b s select D ↔
      D = (chosen b s select, subtotals itemRow (crossCount b s select) (chosen b s select)) := by
  constructor
  · rintro ⟨hrows,hmin⟩
    have hi : D.1 = chosen b s select := by
      simpa only [hrows,sum_pair_lengths,chosen] using hmin
    exact Prod.ext hi (by ext r j; rw [hrows,hi])
  · rintro rfl
    refine ⟨fun _ _ => rfl, ?_⟩
    simp only [sum_pair_lengths, chosen]

/-- For every tuple of packet selectors there is precisely one passing row
array and grouping coordinate. This does not change the number of paths. -/
theorem existsUnique_lengths (b s : ℕ) (select : Packet n d blocks → Selector n K h) :
    ∃! D : LengthDeclaration n d, passesLengths b s select D :=
  existsUnique_declaration _ _

/-- Every packet meets two different symbols in the proposed grouping, even
when its orientation is reversed or its selected internal width is zero. -/
theorem packet_row_not_diag {width : ℕ} (i : Fin (n+1)) (p : Packet n d blocks) :
    ¬(itemRow i (.inl p : Item n d blocks width)).IsDiag := by
  rw [itemRow, Sym2.mk_isDiag_iff]
  exact (p.1.1 i).property.ne

/-- A same-symbol declaration row has no bits crossing that grouping cut.
It can still contain local singleton slots or data. -/
theorem diagonal_row_width (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (r : Sym2 (Fin d)) (hr : r.IsDiag) :
    subtotals itemRow (crossCount b s select) i r i = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  by_cases he : itemRow i a = r
  · rw [ite_eq_left he]
    rw [← he] at hr
    cases a with
    | inl p => exact (packet_row_not_diag i p hr).elim
    | inr z =>
      rw [itemRow, Sym2.mk_isDiag_iff] at hr
      simp [crossCount,hr]
  · exact ite_eq_right he

/-- The length of the selector prefix in a pair's shared list. This depends on
the grouping coordinate and packet family but not on the actual selector words. -/
def rowSelectorBits (n d blocks K h : ℕ) (i : Fin (n+1)) (r : Sym2 (Fin d)) : ℕ :=
  ∑ p : Packet n d blocks, if itemRow i (.inl p : Item n d blocks 0) = r
    then VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h else 0

/-- Selector broadcasts occur only in off-diagonal symbol rows. -/
theorem diagonal_row_selectors (n d blocks K h : ℕ) (i : Fin (n+1)) (r : Sym2 (Fin d))
    (hr : r.IsDiag) : rowSelectorBits n d blocks K h i r = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  exact ite_eq_right fun e => packet_row_not_diag i p (e ▸ hr)

/-- Summing the row selector lengths counts precisely one fixed-width selector
word per packet. -/
theorem sum_rowSelectorBits (n d blocks K h : ℕ) (i : Fin (n+1)) :
    (∑ r, rowSelectorBits n d blocks K h i r) =
      Fintype.card (Packet n d blocks) * VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h := by
  unfold rowSelectorBits
  rw [Finset.sum_comm]
  simp

/-- All local checks force every advertised row entry to fit inside its
physical column width. -/
theorem declared_entry_le (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (hp : passesLengths b s select D) (r : Sym2 (Fin d)) (j : Fin (n+1)) :
    D.2 r j ≤ cutWidth b s select j := by
  rw [hp.1 r j, ← sum_pair_lengths b s select D.1 j]
  exact Finset.single_le_sum (f := fun row => subtotals itemRow (crossCount b s select) D.1 row j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)

/-- Attach the unique passing declaration to each original path. The path's
selector tuple determines all rows and the coordinate. Forgetting the
declaration is the exact inverse, even when several paths choose equal selectors. -/
def declareEquiv {A : Type*} (b s : ℕ) (selectors : A → Packet n d blocks → Selector n K h) :
    A ≃ ((a : A) × {D : LengthDeclaration n d // passesLengths b s (selectors a) D}) where
  toFun a := ⟨a, ⟨_, (passesLengths_iff b s (selectors a) _).mpr rfl⟩⟩
  invFun := Sigma.fst
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨a,D⟩
    exact congrArg (Sigma.mk a) (Subtype.ext ((passesLengths_iff _ _ _ _).mp D.property).symm)

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalDeclarationWords
section
/-! # Fixed binary words for the physical length declaration

Before reading any selectors, all parties know a uniform upper bound on every
advertised row length. The coordinate and all row entries are encoded by
fixed-width words. Every selector tuple admits exactly one passing broadcast
bit assignment, even when the available code space exceeds the legal range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.MotifBase VPVNP.RAMSerialization
open scoped Classical

variable {n d blocks K h : ℕ}

/-- Public bound on any column, independent of the choices of summands. -/
def declarationCap (n d blocks b h s : ℕ) : ℕ :=
  Fintype.card (Packet n d blocks)*(h*s) + Fintype.card (SingleSlot n d blocks (h*b))

/-- Every directional width is bounded by the sum of all selected supply-edge
widths and all retained singleton slots. The latter upper bound is public. -/
theorem cutWidth_le_cap (b s : ℕ) (select : Packet n d blocks → Selector n K h) (j : Fin (n+1)) :
    cutWidth b s select j ≤ declarationCap n d blocks b h s := by
  have packet (p : Packet n d blocks) : crossCount b s select (.inl p) j ≤ h*s := by
    rw [packet_crossCount]
    calc
      _ ≤ ∑ e, payload (onEdge s) (select p).2 e :=
        Finset.sum_le_sum fun _ _ => by split <;> omega
      _ = h*s := by unfold payload; rw [Finset.sum_comm]; simp [onEdge]
  have single (z : SingleSlot n d blocks (h*b)) : crossCount b s select (.inr z) j ≤ 1 :=
    Bool.toNat_le _
  rw [cutWidth, Fintype.sum_sum_type]
  simpa only [declarationCap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_one] using
    Nat.add_le_add (Finset.sum_le_sum (s := (Finset.univ : Finset (Packet n d blocks))) (fun p _ => packet p))
      (Finset.sum_le_sum (s := (Finset.univ : Finset (SingleSlot n d blocks (h*b)))) (fun z _ => single z))

/-- One raw fixed-width binary word for a public range of size `limit`. -/
abbrev Code (limit : ℕ) := Fin (Nat.clog 2 limit) → Bool

/-- Decode a raw public word, including the integers outside the intended range. -/
def readCode (limit : ℕ) (a : Code limit) : ℕ := ((wordBits _).symm a).val

/-- Encode an in-range integer in the fixed number of binary places. -/
def writeCode (limit x : ℕ) (hx : x < limit) : Code limit :=
  wordBits _ ⟨x, hx.trans_le (Nat.le_pow_clog (by decide : 1 < 2) limit)⟩

theorem read_write (limit x : ℕ) (hx : x < limit) :
    readCode limit (writeCode limit x hx) = x := by simp [readCode, writeCode]

private theorem read_injective (limit : ℕ) : Function.Injective (readCode limit) :=
  Fin.val_injective.comp (wordBits (Nat.clog 2 limit)).symm.injective

/-- A broadcast of one coordinate and one word for each symbol row and each cut. -/
abbrev Broadcast (n d cap : ℕ) :=
  Code (n+1) × (Sym2 (Fin d) → Fin (n+1) → Code (cap+1))

/-- Check the coordinate's range, decode all row entries, and run the genuine
physical declaration checks. Those checks reject surplus row codes as well. -/
def passesBroadcast (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (a : Broadcast n d (declarationCap n d blocks b h s)) : Prop :=
  ∃ i : Fin (n+1), readCode _ a.1 = i.val ∧
    passesLengths b s select (i,fun r j => readCode _ (a.2 r j))

/-- The unique candidate that the local row checks and least-minimizer check
accept. The width and position of every field are fixed before the selectors. -/
def broadcast (b s : ℕ) (select : Packet n d blocks → Selector n K h) :
    Broadcast n d (declarationCap n d blocks b h s) :=
  let i := chosen b s select
  let D : LengthDeclaration n d := (i,subtotals itemRow (crossCount b s select) i)
  have hp : passesLengths b s select D := (passesLengths_iff ..).mpr rfl
  (writeCode _ i.val i.isLt, fun r j => writeCode _ (D.2 r j)
    (Nat.lt_succ_of_le ((declared_entry_le b s select D hp r j).trans (cutWidth_le_cap b s select j))))

/-- Equality of raw broadcasts follows from the values of every checked word. -/
theorem passesBroadcast_iff (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (a : Broadcast n d (declarationCap n d blocks b h s)) :
    passesBroadcast b s select a ↔ a = broadcast b s select := by
  constructor
  · rintro ⟨i,hi,hp⟩
    have he := (passesLengths_iff b s select _).mp hp
    have hrow := congrArg Prod.snd he
    have hic : i = chosen b s select := congrArg Prod.fst he
    apply Prod.ext
    · apply read_injective
      simpa only [broadcast,read_write,hic] using hi
    · funext r j
      apply read_injective
      simpa only [broadcast,read_write] using congrFun (congrFun hrow r) j
  · rintro rfl
    refine ⟨chosen b s select, ?_, ?_⟩
    · simp only [broadcast,read_write]
    · apply (passesLengths_iff ..).mpr
      simp only [broadcast,read_write]

/-- Precisely one passing raw bit assignment exists, including for singleton
or empty row ranges and non-power-of-two numbers of groups. -/
theorem unique_passing_broadcast (b s : ℕ) (select : Packet n d blocks → Selector n K h) :
    ∃! a : Broadcast n d (declarationCap n d blocks b h s), passesBroadcast b s select a :=
  ⟨broadcast b s select, (passesBroadcast_iff ..).mpr rfl,
    fun _ ha => (passesBroadcast_iff ..).mp ha⟩

/-- Guessing all physical declaration words and rejecting invalid broadcasts
preserves every original path weight exactly once. -/
theorem sum_passing_broadcast {R : Type*} [AddCommMonoid R]
    (b s : ℕ) (select : Packet n d blocks → Selector n K h) (w : R) :
    (∑ a : Broadcast n d (declarationCap n d blocks b h s),
      if passesBroadcast b s select a then w else 0) = w := by
  simp [passesBroadcast_iff]

end Cube.Physical

end BorderVNP
end Computability
end OAI
end
end
