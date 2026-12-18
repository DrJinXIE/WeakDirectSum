module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Compact.P024
public import OAI.Compact.P031
public import OAI.Grouped.G003
public import OAI.Fused.B0159x0
public import OAI.Compact.P029
public import OAI.Compact.P017
public import OAI.Grouped.G006
public import Mathlib.Data.Nat.Choose.Bounds
public import OAI.Compact.P025
public import OAI.Compact.P013
public import OAI.Fused.B0076x4
public import OAI.Grouped.G007
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Fin
public import OAI.Compact.P011
public import OAI.Grouped.G005
public import OAI.Computability.StackProofs
public import OAI.Grouped.G002
public import OAI.Compact.P007
public import Mathlib.Data.Nat.Bitwise
public import OAI.Compact.P006
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

-- CLEAN MODULE OAI.Fused.B0204
section


-- SOURCE OAI.Computability.VPVNP.RAMTapePhysicalInput
section
/-!
# Complete uniform finite-stack reader for a live site

The only initially occupied stack contains the physical input. This fixed
control measures its length, prepares the exact widths, and extracts the
literal data fields. It retains the public length, address width, and bucket
capacity in unary for the site's remaining computations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

open BurstRAM ProcessorInput RAMLayout UniversalMachine StackCompiler

/-- Retained unary length and address-width tallies of the physical site reader. -/
inductive Public where
  | length | address
  deriving DecidableEq

instance : Fintype Public := derive_fintype% _

/-- Complete reader bank combining parsing ports, parameter scratch, and the retained public
tallies. -/
abbrev Registers := InputPort ⊕ (InputParameters.Scratch ⊕ Public)

/-- Port holding the measured length of the full physical input in unary. -/
def lengthPort : Registers := .inr (.inr .length)
/-- Port holding the computed site address width in unary. -/
def addressWidthPort : Registers := .inr (.inr .address)
/-- Port holding the computed bucket capacity in unary. -/
def bucketPort : Registers := .inr (.inl .bucket)

abbrev ones (n : ℕ) := List.replicate n true

def corePort : InputPort ⊕ InputParameters.Scratch → Registers := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

private theorem core_injective : Function.Injective corePort := by
  intro x y h
  cases x <;> cases y <;> simp_all [corePort]

private def decorate (core : Stacks (InputPort ⊕ InputParameters.Scratch)) (n d : ℕ) : Stacks Registers
  | .inl i => core (.inl i)
  | .inr (.inl i) => core (.inr i)
  | .inr (.inr .length) => ones n
  | .inr (.inr .address) => ones d

private theorem decorate_core (s : Stacks (InputPort ⊕ InputParameters.Scratch)) (n d : ℕ)
    (i : InputPort ⊕ InputParameters.Scratch) : decorate s n d (corePort i) = s i := by cases i <;> rfl

def savePort (p : Public) : Registers := .inr (.inr p)
def sourcePort : Public → InputPort
  | .length => .size
  | .address => .addressCount

def copyPorts (p : Public) : CeilLog.Port → Registers
  | .src => .inl (sourcePort p)
  | .out => savePort p
  | .tmp => .inl .tmp

def retain (p : Public) : FiniteRoutine Registers :=
  (FiniteRoutine.ofRoutine (Tally.copyAdd CeilLog.Port.src .out .tmp)).onPorts (copyPorts p)

private theorem retain_run (p : Public) (s : Stacks Registers) (k : ℕ)
    (hs : s (.inl (sourcePort p)) = ones k) (ht : s (.inl .tmp) = []) (ho : s (savePort p) = []) :
    (retain p).Runs (5*k+2) s (Function.update s (savePort p) (ones k)) := by
  let vals : Tally.State CeilLog.Port := fun i => if i = .src then k else 0
  have run := Tally.copyAdd_runs CeilLog.Port.src .out .tmp (by decide) (by decide) (by decide) vals rfl
  apply FiniteRoutine.runs_onPorts_framed _ (by intro i j hij; cases p <;> cases i <;> cases j <;> simp_all [copyPorts, sourcePort, savePort]) run
  · intro i; cases i with
    | src => exact hs
    | tmp => exact ht
    | out => exact ho
  · intro i
    cases i with
    | src => simpa [copyPorts, savePort, vals, Tally.encode] using hs
    | tmp => simpa [copyPorts, savePort, vals, Tally.encode] using ht
    | out => simp [copyPorts, vals, Tally.encode, ones]
  · intro i hi
    exact Function.update_of_ne (Ne.symm (hi .out)) ..

def measure : FiniteRoutine Registers := (FiniteRoutine.ofRoutine lengthRoutine).onPorts Sum.inl
def fields : FiniteRoutine Registers := (FiniteRoutine.ofRoutine parse).onPorts Sum.inl

/-- Code independent of the length. The rational exponent of the live bucket
is `p/q` (in the paper, `1-δ`). -/
def physicalReader (B p q : ℕ) (hq : 0 < q) : FiniteRoutine Registers :=
  (((measure.followedBy (retain .length)).followedBy
    ((InputParameters.routineKeep B p q hq).onPorts corePort)).followedBy (retain .address)).followedBy fields

/-- All private scratch is empty at return. The length, address width and
bucket capacity are available alongside the actual prefix and data fields. -/
def physicalResult (n d H : ℕ) (pref addr hdr inc : List Bool) : Stacks Registers
  | .inl .prefix => pref
  | .inl .address => addr
  | .inl .header => hdr
  | .inl .incident => inc
  | .inr (.inl .bucket) => ones H
  | .inr (.inr .length) => ones n
  | .inr (.inr .address) => ones d
  | _ => []

/-- From just the original site tape, the fixed processor obtains its local
input with polynomially bounded bit-stack instructions. The public parameters
are computed on its branch path from the length. -/
theorem physicalReader_runs (B p q : ℕ) (hq : 0 < q) (hpq : p ≤ q) (prog : UniversalMachine.Program)
    (n : ℕ) (hn : 1 ≤ n) :
    let d := B * Nat.clog 2 n
    let H := 2^(roundedUp p q n)
    let w := (d+10)^4
    ∀ (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool),
      Fits prog n d H w →
      let raw := ProcessorInput.tape prog n v hdr inc
      ∃ steps ≤ (InputParameters.clockCoefficient B p q + 43)*(n+1)^7,
        (physicalReader B p q hq).Runs steps (labeledInput (.inl InputPort.input) raw)
          (physicalResult n d H (programPrefix prog) (List.ofFn (RAMSerialization.wordBits d v))
            (List.ofFn hdr) (List.ofFn inc)) := by
  intro d H w v hdr inc hf raw
  let D := width d H w
  let src := InputParameters.bank raw n 0 0 0 0
  let dest := InputParameters.bank raw 0 0 d H D
  have hlen : raw.length = n := ProcessorInput.length_tape prog v hdr inc hf
  have hsmall := lengthRoutine_runs (prepared raw 0 0 []) rfl
  change lengthRoutine.Runs (5*raw.length+2) _ (Function.update _ .size (ones raw.length ++ [])) at hsmall
  rw [hlen, List.append_nil] at hsmall
  have h₀ : measure.Runs (5*n+2) (labeledInput (.inl InputPort.input) raw) (decorate src 0 0) := by
    apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective hsmall
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i | j) hh
      · exact (hh i rfl).elim
      · cases j with
        | inl k => cases k <;> rfl
        | inr k => cases k <;> rfl
  have h₁ := retain_run .length (decorate src 0 0) n rfl rfl rfl
  have e₁ : Function.update (decorate src 0 0) (savePort .length) (ones n) = decorate src n 0 := by
    funext i; rcases i with i | (i | i) <;> first | rfl | cases i <;> rfl
  rw [e₁] at h₁
  obtain ⟨t, ht, hp⟩ := InputParameters.runs_keep B p q n hq hpq hn raw
  have h₂ : ((InputParameters.routineKeep B p q hq).onPorts corePort).Runs t (decorate src n 0)
      (decorate dest n 0) := by
    apply FiniteRoutine.runs_onPorts_framed _ core_injective hp (decorate_core src n 0) (decorate_core dest n 0)
    rintro (i | (i | i)) hh
    · exact (hh (.inl i) rfl).elim
    · exact (hh (.inr i) rfl).elim
    · cases i <;> rfl
  have h₃ := retain_run .address (decorate dest n 0) d rfl rfl rfl
  have e₃ : Function.update (decorate dest n 0) (savePort .address) (ones d) = decorate dest n d := by
    funext i; rcases i with i | (i | i) <;> first | rfl | cases i <;> rfl
  rw [e₃] at h₃
  obtain ⟨z, hz, hflds⟩ := parse_processorTape prog n v hdr inc [] hf
  let target := physicalResult n d H (programPrefix prog) (List.ofFn (RAMSerialization.wordBits d v))
    (List.ofFn hdr) (List.ofFn inc)
  have h₄ : fields.Runs z (decorate dest n d) target := by
    apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective hflds
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i | (i | i)) hh
      · exact (hh i rfl).elim
      · cases i <;> rfl
      · cases i <;> rfl
  refine ⟨_, ?_, (((h₀.followedBy h₁).followedBy h₂).followedBy h₃).followedBy h₄⟩
  have hd : d ≤ n := by change (programPrefix prog).length + (d + 4 + D) ≤ n at hf; omega
  have hb := InputParameters.budget_le B p q n hq hpq hn
  have hrest := Nat.mul_le_mul_left 43 (Nat.le_self_pow (by decide : 7 ≠ 0) (n+1))
  rw [Nat.add_mul]
  omega

end RAMTape.InputReader

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeValidatorSetup
section
/-! # Starting the local validator on its physical tape

The fixed input reader and width routines share the public address and bucket
registers. At their return the fields are in their original bit order. The record
emitter receives a writable slot counter and a zero-word template, while a
second slot count remains available for sorting and boundary checks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteSetup

open BurstRAM ProcessorInput RAMLayout StackCompiler

/-- Working registers for computing the validator dimensions, remaining slot tally, zero
template, and temporary storage. -/
inductive Work
  | shape (p : InputWidth.Port)
  | remaining | zeros | tmp
  deriving DecidableEq

noncomputable instance : Fintype Work := derive_fintype% Work

/-- Combined register bank for the physical input reader and validator setup. -/
abbrev Port := InputReader.Registers ⊕ Work

/-- Port for the input reader's raw bit stream. -/
def rawPort : Port := .inl (.inl .input)
/-- Port for the unary RAM word width computed from the input dimensions. -/
def wordPort : Port := .inr (.shape .word)
/-- Port for the retained unary count of record slots. -/
def slotsPort : Port := .inr (.shape .blocks)
/-- Writable slot counter used by the record emitter. -/
def remainingPort : Port := .inr .remaining
/-- Port for the fixed-width all-zero word template. -/
def zerosPort : Port := .inr .zeros
def tmpPort : Port := .inr .tmp

def shapePort : InputWidth.Port → Port
  | .address => .inl InputReader.addressWidthPort
  | .bucket => .inl InputReader.bucketPort
  | p => .inr (.shape p)

private theorem shape_injective : Function.Injective shapePort := by
  intro a b h
  cases a <;> cases b <;> simp_all [shapePort, InputReader.addressWidthPort, InputReader.bucketPort]

def sizes : FiniteRoutine Port :=
  (FiniteRoutine.ofRoutine InputWidth.siteSizeProgram.code).onPorts shapePort

def shaped (s : Stacks InputReader.Registers) (d H : ℕ) : Stacks Port
  | .inl i => s i
  | .inr (.shape .word) => List.replicate ((d+10)^4) true
  | .inr (.shape .blocks) => List.replicate (4*H) true
  | .inr _ => []

/-- Extend the shaped bank with four times the bucket capacity in remaining slots and a zero
word of the computed width. -/
def prepared (s : Stacks InputReader.Registers) (d H : ℕ) : Stacks Port :=
  Function.update (Function.update (shaped s d H) remainingPort (List.replicate (4*H) true))
    zerosPort (List.replicate ((d+10)^4) false)

private theorem sizes_run (s : Stacks InputReader.Registers) (d H : ℕ)
    (hd : s InputReader.addressWidthPort = List.replicate d true)
    (hH : s InputReader.bucketPort = List.replicate H true) :
    sizes.Runs (InputWidth.siteSizeProgram.work (InputWidth.initial d H))
      (Sum.elim s (fun _ => [])) (shaped s d H) := by
  apply FiniteRoutine.runs_onPorts_framed _ shape_injective (InputWidth.siteSizes_runs d H)
  · intro p; cases p <;> first | rfl | exact hd | exact hH
  · intro p; cases p <;> first | rfl | exact hd | exact hH
  · rintro (i | w) hm
    · rfl
    · cases w with
      | shape p =>
        cases p <;> first | rfl | exact (hm .word rfl).elim | exact (hm .blocks rfl).elim
      | remaining | zeros | tmp => rfl

def templates : FiniteRoutine Port :=
  (WordCopy.mapWord tmpPort remainingPort id slotsPort).followedBy
    (WordCopy.mapWord tmpPort zerosPort (fun _ => false) wordPort)

private theorem templates_run (s : Stacks InputReader.Registers) (d H : ℕ) :
    templates.Runs (5*(4*H)+2 + (5*(d+10)^4+2)) (shaped s d H) (prepared s d H) := by
  let u := shaped s d H
  let v := Function.update u remainingPort (List.replicate (4*H) true)
  have h₁ := WordCopy.mapWord_run tmpPort remainingPort id (src := slotsPort)
    (by decide) (by decide) (by decide) u rfl
  change (WordCopy.mapWord tmpPort remainingPort id slotsPort).Runs
    (5*(List.replicate (4*H) true).length+2) u
    (Function.update u remainingPort (((List.replicate (4*H) true).map id).reverse ++ [])) at h₁
  simp only [List.length_replicate, List.map_id_fun, id_eq, List.reverse_replicate, List.append_nil] at h₁
  have h₂ := WordCopy.zero_template tmpPort zerosPort (src := wordPort)
    (by decide) (by decide) (by decide) v rfl rfl
  change (WordCopy.mapWord tmpPort zerosPort (fun _ => false) wordPort).Runs
    (5*(List.replicate ((d+10)^4) true).length+2) v
    (Function.update v zerosPort (List.replicate (List.replicate ((d+10)^4) true).length false)) at h₂
  simp only [List.length_replicate] at h₂
  exact h₁.followedBy h₂

/-- Run the physical input reader, compute the dimensions, and prepare the slot counter and
zero-word template. -/
def routine (B p q : ℕ) (hq : 0 < q) : FiniteRoutine Port :=
  (((InputReader.physicalReader B p q hq).onPorts Sum.inl).followedBy sizes).followedBy templates

/-- The initialized local bank and polynomial clock depend only on the data read from
the original physical input, for every incident bit pattern. -/
theorem runs (B p q : ℕ) (hq : 0 < q) (hpq : p ≤ q) (prog : UniversalMachine.Program)
    (n : ℕ) (hn : 1 ≤ n) :
    let d := B * Nat.clog 2 n
    let H := 2 ^ roundedUp p q n
    let w := (d+10)^4
    ∀ (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool),
      Fits prog n d H w →
      ∃ steps ≤ (InputParameters.clockCoefficient B p q+43+1026*(B+13)^7)*(n+1)^7,
        (routine B p q hq).Runs steps (labeledInput rawPort (ProcessorInput.tape prog n v hdr inc))
          (prepared (InputReader.physicalResult n d H (UniversalMachine.programPrefix prog)
            (List.ofFn (RAMSerialization.wordBits d v)) (List.ofFn hdr) (List.ofFn inc)) d H) := by
  intro d H w v hdr inc hf
  let raw := ProcessorInput.tape prog n v hdr inc
  let out := InputReader.physicalResult n d H (UniversalMachine.programPrefix prog)
    (List.ofFn (RAMSerialization.wordBits d v)) (List.ofFn hdr) (List.ofFn inc)
  obtain ⟨t, ht, hr⟩ := InputReader.physicalReader_runs B p q hq hpq prog n hn v hdr inc hf
  have h₁ : ((InputReader.physicalReader B p q hq).onPorts Sum.inl).Runs t
      (labeledInput rawPort raw) (Sum.elim out (fun _ => [])) := by
    apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective hr
    · intro i; simp [labeledInput, rawPort, raw]
    · intro i; rfl
    · rintro (i | j) hi
      · exact (hi i rfl).elim
      · rfl
  have h₂ := sizes_run out d H rfl rfl
  have h₃ := templates_run out d H
  refine ⟨_, ?_, (h₁.followedBy h₂).followedBy h₃⟩
  let M := d+H+11
  have hm : 0 < M := Nat.add_pos_right _ (by decide)
  have hM : M ≤ M^7 := by simpa using Nat.pow_le_pow_right hm (by decide : 1 ≤ 7)
  have hH : H ≤ M := by dsimp [M]; omega
  have hsmall : d+10 ≤ M := Nat.add_le_add (Nat.le_add_right d H) (by decide : 10 ≤ 11)
  have hw : (d+10)^4 ≤ M^7 :=
    (Nat.pow_le_pow_left hsmall 4).trans
      (Nat.pow_le_pow_right hm (by decide))
  have hprep := InputWidth.siteSizes_work_le d H
  change _ ≤ 1000*M^7 at hprep
  have htotal : InputWidth.siteSizeProgram.work (InputWidth.initial d H) +
      (5*(4*H)+2+(5*(d+10)^4+2)) ≤ 1026*M^7 := by omega
  have hd : d ≤ B*n := Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2)).le)
  have hbucket : H ≤ 2*n := InputBucketFromSize.bucket_le hq hpq hn
  have hparam : M ≤ (B+13)*(n+1) := by
    dsimp [M]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have hscaled := (Nat.mul_le_mul_left 1026 (Nat.pow_le_pow_left hparam 7))
  rw [Nat.mul_pow, ← Nat.mul_assoc] at hscaled
  rw [Nat.add_mul]
  omega

end RAMTape.SiteSetup

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortStartup
section
/-! # Preparing the bitonic sorter from the site's public registers

The initialized site already holds its word width and its number of slots,
`4H`, in unary. Copy the latter and halve the copy until only one mark remains.
This writes the row width `h = log₂(4H)`. The phase loop receives `h+d` marks
from the row and site widths. Both original dimensions remain available to the
record reader, and the temporary stacks finish empty.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStartup

/-- Registers for the site address width, slot count, logarithm calculation, row width, and
remaining phase count. -/
inductive Port where | address | slots | copy | tmp | rowWidth | remaining
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

abbrev marks (n : ℕ) := List.replicate n true

def counts (d N copy h rem : ℕ) : Tally.State Port
  | .address => d
  | .slots => N
  | .copy => copy
  | .rowWidth => h
  | .remaining => rem
  | .tmp => 0

/-- Encode the supplied dimensions, working copy, row width, and remaining phase count as unary
stacks. -/
def bank (d N copy h rem : ℕ) : Stacks Port := Tally.encode (counts d N copy h rem)

def copyAdd (src dst : Port) : FiniteRoutine Port :=
  FiniteRoutine.ofRoutine (Tally.copyAdd src dst Port.tmp)

def logPorts : CeilLog.Port → Port
  | .src => .copy
  | .tmp => .tmp
  | .out => .rowWidth

def rowWidth : FiniteRoutine Port :=
  FiniteRoutine.ofStackCode (CeilLog.code 1) logPorts .scan (· == .done)

/-- A fixed control, with the slot count and both widths held on actual stacks. -/
def routine : FiniteRoutine Port :=
  (((copyAdd .slots .copy).followedBy rowWidth).followedBy
    (copyAdd .rowWidth .remaining)).followedBy (copyAdd .address .remaining)

/-- Number of startup steps for copying the slot count, computing its ceiling binary logarithm,
and assembling the phase count. -/
def cost (d N : ℕ) : ℕ := (5*N+2)+CeilLog.cost 1 N+(5*Nat.clog 2 N+2)+(5*d+2)

private theorem logarithm_run (d N : ℕ) :
    rowWidth.Runs (CeilLog.cost 1 N) (bank d N N 0 0) (bank d N 0 (Nat.clog 2 N) 0) := by
  apply FiniteRoutine.runs_ofStackCode_framed
    (by intro x y h; cases x <;> cases y <;> simp_all [logPorts]) rfl rfl
    (fun q h => by simp only [beq_iff_eq] at h; subst q; rfl) (CeilLog.runs 1 N [])
  · intro p; cases p <;> rfl
  · intro p; cases p <;> simp [logPorts, bank, Tally.encode, counts, CeilLog.store]
  · intro p hp; cases p <;> first | rfl | exact (hp .out rfl).elim | exact (hp .src rfl).elim

/-- Only the two new output registers change, even for a non-power-of-two slot count. -/
theorem runs (d N : ℕ) :
    routine.Runs (cost d N) (bank d N 0 0 0) (bank d N 0 (Nat.clog 2 N) (Nat.clog 2 N+d)) := by
  let h := Nat.clog 2 N
  have c₁ := Tally.copyAdd_runs Port.slots .copy .tmp (by decide) (by decide) (by decide)
    (counts d N 0 0 0) rfl
  have c₂ := Tally.copyAdd_runs Port.rowWidth .remaining .tmp (by decide) (by decide) (by decide)
    (counts d N 0 h 0) rfl
  have c₃ := Tally.copyAdd_runs Port.address .remaining .tmp (by decide) (by decide) (by decide)
    (counts d N 0 h h) rfl
  have e₁ : Function.update (counts d N 0 0 0) .copy (0+N) = counts d N N 0 0 := by
    funext p; cases p <;> simp [counts, Function.update]
  have e₂ : Function.update (counts d N 0 h 0) .remaining (0+h) = counts d N 0 h h := by
    funext p; cases p <;> simp [counts, Function.update]
  have e₃ : Function.update (counts d N 0 h h) .remaining (h+d) = counts d N 0 h (h+d) := by
    funext p; cases p <;> rfl
  change (copyAdd .slots .copy).Runs (5*N+2) _ (Tally.encode (Function.update (counts d N 0 0 0) .copy (0+N))) at c₁
  change (copyAdd .rowWidth .remaining).Runs (5*h+2) _ (Tally.encode (Function.update (counts d N 0 h 0) .remaining (0+h))) at c₂
  change (copyAdd .address .remaining).Runs (5*d+2) _ (Tally.encode (Function.update (counts d N 0 h h) .remaining (h+d))) at c₃
  rw [e₁] at c₁
  rw [e₂] at c₂
  rw [e₃] at c₃
  exact ((c₁.followedBy (logarithm_run d N)).followedBy c₂).followedBy c₃

theorem cost_le (d N : ℕ) : cost d N ≤ 43*N+5*d+39 := by
  have hc := CeilLog.cost_le 1 N
  have hw : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := N)).le
  unfold cost
  omega

/-- A caller can map the output registers directly to the stage counter and the row
enumerator. Every stack outside these two outputs is restored. -/
theorem runs_framed {K : Type} [DecidableEq K] (ports : Port → K) (hp : Function.Injective ports)
    (d N : ℕ) (s : Stacks K) (hin : ∀ p, s (ports p) = bank d N 0 0 0 p) :
    (routine.onPorts ports).Runs (cost d N) s
      (Function.update (Function.update s (ports .rowWidth) (marks (Nat.clog 2 N)))
        (ports .remaining) (marks (Nat.clog 2 N+d))) := by
  apply FiniteRoutine.runs_onPorts_framed _ hp (runs d N) hin
  · intro p; cases p <;> simp [Function.update, hp.eq_iff, hin, bank, Tally.encode, counts, marks]
  · intro k hk; simp [Function.update, Ne.symm (hk .rowWidth), Ne.symm (hk .remaining)]

/-- Two temporary sorter startup stacks for the slot-count copy and the logarithm calculation. -/
inductive Scratch where | copy | tmp
  deriving DecidableEq

instance : Fintype Scratch := derive_fintype% _

/-- Combined register bank for schedule control, site setup, startup scratch, and sorting
offsets. -/
abbrev Registers := SortSchedule.Port ((SiteSetup.Port ⊕ Scratch) ⊕ SortOffsets.Port)
set_option synthInstance.maxSize 1024

/-- Embed a site setup register into the combined sorter register bank. -/
def caller (p : SiteSetup.Port) : Registers := .inr (.inl (.inl p))

/-- Wire each startup port to its address-width, slot-count, scratch, row-width, or schedule
register. -/
def ports : Port → Registers
  | .address => caller (.inl InputReader.addressWidthPort)
  | .slots => caller SiteSetup.slotsPort
  | .rowWidth => .inr (.inr .width)
  | .remaining => .inl .remaining
  | .copy => .inr (.inl (.inr .copy))
  | .tmp => .inr (.inl (.inr .tmp))

private theorem ports_injective : Function.Injective ports := by
  intro x y he
  cases x <;> cases y <;> simp_all [ports, caller, SiteSetup.slotsPort]

/-- Install the prepared site stacks in the idle sorter with the given row width and remaining
phase count and zero phase and stride. -/
def ready (s : Stacks SiteSetup.Port) (h rem : ℕ) : Stacks Registers :=
  SortSchedule.bank (SortOffsets.idle (Sum.elim s (fun _ => [])) h) rem 0 0

/-- Preserve all bit fields, including the staged records, word width, and slot count.
Only the outer schedule and the inner row traversal receive new marks. -/
theorem startup_runs (d e : ℕ) (s : Stacks SiteSetup.Port)
    (hd : s (.inl InputReader.addressWidthPort) = marks d)
    (hs : s SiteSetup.slotsPort = marks (4*2^e)) :
    (routine.onPorts ports).Runs (cost d (4*2^e)) (ready s 0 0) (ready s (2+e) (2+e+d)) := by
  have hpow : 4*2^e = 2^(2+e) := by rw [pow_add]; rfl
  have hlog : Nat.clog 2 (4*2^e) = 2+e := hpow ▸ Nat.clog_pow 2 _ (by decide)
  apply FiniteRoutine.runs_onPorts_framed _ ports_injective (runs d (4*2^e))
  · intro p; cases p <;> first | rfl | exact hd | exact hs
  · intro p; cases p <;> first | rfl | exact hd | exact hs | simp [ready, ports, SortSchedule.bank,
      SortOffsets.idle, SortOffsets.store, SortOffsets.ones, bank, Tally.encode, counts, hlog]
  · rintro (c | (p | r)) hout
    · cases c <;> first | rfl | exact (hout .remaining rfl).elim
    · rfl
    · cases r <;> first | rfl | exact (hout .rowWidth rfl).elim

/-- On the initialized physical site, the sorter sees the same word and slot dimensions
as the record emitter, together with its own binary width and schedule length. -/
theorem from_prepared (d e : ℕ) (s : Stacks InputReader.Registers)
    (hd : s InputReader.addressWidthPort = marks d) :
    let state := SiteSetup.prepared s d (2^e)
    (routine.onPorts ports).Runs (cost d (4*2^e)) (ready state 0 0) (ready state (2+e) (2+e+d)) ∧
      ready state (2+e) (2+e+d) (caller SiteSetup.wordPort) = marks ((d+10)^4) ∧
      ready state (2+e) (2+e+d) (caller SiteSetup.slotsPort) = marks (4*2^e) :=
  ⟨startup_runs d e _ hd rfl, rfl, rfl⟩

end RAMTape.SortStartup

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortOneStage
section
/-! # Executing one sorting stage of the transcript validator

The finite routine splits the incident field when the stride crosses sites,
visits every row, then reverses the accumulated output into the current block.
The entire operation uses the live unary phase and stride of the schedule.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOneStage

open BurstRAM RAMSort RAMBoundary Boundary

/-- Prepare the stage's incident streams, visit every row under its phase and stride, then
expose the selected next block in forward order. -/
def program : FiniteRoutine Port :=
  (prepare.followedBy (SortLayerRows.program.onPorts Sum.inl)).followedBy advance

/-- A single callback for the schedule's nested phase and stride loops. -/
def layer : FiniteRoutine (SortSchedule.Port Port) := program.onPorts schedulePorts

variable {h d w : ℕ}

/-- The validator returns the selected local block, the unconsumed tail of
the incident stream, and the comparator flags in reverse row order. -/
theorem runs (hw : 2 ≤ w) (s : Stage (h+d)) (v : Word d) (left : ℕ)
    (current send recv : Wires h (RawSlot w)) (tail flags : List Bool) :
    ∃ t ≤ budget h d w, layer.Runs t
      (SortSchedule.bank (data v w h current (stream s send recv tail) flags) left s.phase s.stride)
      (SortSchedule.bank (data v w h (SortLayerRows.selected s v current recv) tail
        ((List.ofFn (SortLayerRows.checks s current send recv)).reverse.flatten ++ flags)) left s.phase s.stride) := by
  obtain ⟨t, ht, first⟩ := prepare_runs s v current send recv tail flags
  obtain ⟨u, hu, scan⟩ := SortLayerRows.runs hw s v current send recv [] [] tail flags
  simp only [List.append_nil] at scan
  have rows := rows_runs v s.phase s.stride w h scan
  let out := SortLayerRows.selected s v current recv
  let checks := (List.ofFn (SortLayerRows.checks s current send recv)).reverse.flatten ++ flags
  have move := advance_runs v s.phase s.stride w h (blockBytes (List.ofFn current))
    (blockBytes (List.ofFn out)) tail checks
  have native := (first.followedBy rows).followedBy move
  simp only [length_blockBytes, List.length_ofFn] at native
  refine ⟨_, ?_, schedule_run v s.phase s.stride w h left current out _ flags tail checks
    (native := program) native⟩
  have hu' := hu.trans (SortLayerRows.budget_le s)
  unfold budget
  omega

theorem runs_local (hw : 2 ≤ w) (s : Stage (h+d)) (hl : s.stride < h) (v : Word d) (left : ℕ)
    (current send recv : Wires h (RawSlot w)) (tail flags : List Bool) :
    ∃ t ≤ budget h d w, layer.Runs t (SortSchedule.bank (data v w h current tail flags) left s.phase s.stride)
      (SortSchedule.bank (data v w h (SortLayerRows.selected s v current recv) tail
        ((List.ofFn (SortLayerRows.checks s current send recv)).reverse.flatten ++ flags)) left s.phase s.stride) := by
  simpa only [stream, hl, ↓reduceIte] using runs hw s v left current send recv tail flags

theorem runs_cross (hw : 2 ≤ w) (s : Stage (h+d)) (hc : h ≤ s.stride) (v : Word d) (left : ℕ)
    (current send recv : Wires h (RawSlot w)) (tail flags : List Bool) :
    ∃ t ≤ budget h d w, layer.Runs t
      (SortSchedule.bank (data v w h current (blockBytes (List.ofFn send) ++ (blockBytes (List.ofFn recv) ++ tail))
        flags) left s.phase s.stride)
      (SortSchedule.bank (data v w h (SortLayerRows.selected s v current recv) tail
        ((List.ofFn (SortLayerRows.checks s current send recv)).reverse.flatten ++ flags)) left s.phase s.stride) := by
  simpa only [stream, Nat.not_lt.mpr hc, ↓reduceIte] using runs hw s v left current send recv tail flags

end RAMTape.SortOneStage

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortStages
section
/-!
# Executable local sorting of the transcript records

The nested stage and offset loops run on the literal site stacks. For every
input bit vector, they consume exactly the suffix after the two successor
fields, materialize the selected block and retain every validity flag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStages

open BurstRAM RAMSort RAMLayout RAMBoundary

/-- Registers for the phase and stride scheduler together with the registers used by each
sorting layer. -/
abbrev Port := SortSchedule.Port SortOneStage.Port

/-- Run the finite bitonic sorting schedule with the physical single-layer routine at every
stage. -/
def program : FiniteRoutine Port := SortSchedule.program SortOneStage.layer

variable {h d H w : ℕ}

/-- State between stages, with the actual remaining incident stream. -/
def data (v : Word d) (x : SortReplay.State h w) (stream : List Bool) : Stacks SortOneStage.Port :=
  SortOneStage.data v w h x.1 stream x.2

/-- Fold the site replay update over all bitonic stages on the combined row and site address
bits. -/
def result (raw : ℕ → Bool) (v : Word d) (x : SortReplay.State h w) : SortReplay.State h w :=
  (phases (h+d) (h+d) le_rfl).foldl (SortReplay.update raw v) x

private theorem flags_step (raw : ℕ → Bool) (v : Word d) (x : SortReplay.State h w) (s : Stage (h+d)) :
    (SortReplay.update raw v x s).2.length ≤ x.2.length + 2*2^h := by
  have bound (ls : List (List Bool)) (each : ∀ l ∈ ls, l.length ≤ 2) :
      ls.flatten.length ≤ 2*ls.length := by
    induction ls with
    | nil => rfl
    | cons y ys ih =>
      have hy := each y (by simp)
      have ht := ih (fun z hz => each z (List.mem_cons_of_mem _ hz))
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]
      omega
  let flags := SortLayerRows.checks s x.1 (SortReplay.fieldWords w raw s 0) (SortReplay.fieldWords w raw s 1)
  have each (i) : (flags i).length ≤ 2 := by
    simp only [flags, SortLayerRows.checks]; split <;> simp
  have hh := bound (List.ofFn flags).reverse (by
    intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hl)
    exact each i)
  simp only [List.length_reverse, List.length_ofFn] at hh
  change ((List.ofFn flags).reverse.flatten ++ x.2).length ≤ _
  rw [List.length_append]
  omega

theorem result_flags_length (raw : ℕ → Bool) (v : Word d) (x : SortReplay.State h w) :
    (result raw v x).2.length ≤ x.2.length + 2*2^h*((h+d+1).choose 2) := by
  have aux (ss : List (Stage (h+d))) (y : SortReplay.State h w) :
      (ss.foldl (SortReplay.update raw v) y).2.length ≤ y.2.length + 2*2^h*ss.length := by
    induction ss generalizing y with
    | nil => simp
    | cons s ss ih =>
      have hs := flags_step raw v y s
      have ht := ih (SortReplay.update raw v y s)
      simp only [List.foldl_cons, List.length_cons, Nat.mul_succ]
      omega
  simpa only [result, length_phases] using aux (phases (h+d) (h+d) le_rfl) x

/-- Every finite stage callback returns on every raw slot and field value.
Only the public stream lengths enter the clock. -/
theorem run_incident (hw : 2 ≤ w) (hslots : 2^h = 4*H) (incident : Fin (width d H w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ k : Fin (width d H w), raw k.val = incident k)
    (v : Word d) (x : SortReplay.State h w) :
    ∃ t ≤ ticks h d w, program.Runs t
      (SortSchedule.bank (data v x ((List.ofFn incident).drop (16*w))) (h+d) 0 0)
      (SortSchedule.bank (data v (result raw v x) []) 0 (h+d) 0) := by
  have one (y : SortReplay.State h w) (s : Stage (h+d)) (tail : List Bool) :
      ∃ t ≤ SortOneStage.budget h d w, SortOneStage.layer.Runs t
        (SortSchedule.bank (data v y (SortStream.bytes w raw s ++ tail)) (h+d-s.phase) s.phase s.stride)
        (SortSchedule.bank (data v (SortReplay.update raw v y s) tail) (h+d-s.phase) s.phase s.stride) := by
    have eq : SortOneStage.stream s (SortReplay.fieldWords w raw s 0) (SortReplay.fieldWords w raw s 1) tail =
        SortStream.bytes w raw s ++ tail := by
      by_cases hl : s.stride < h <;> simp [SortOneStage.stream, SortStream.bytes, hl, List.append_assoc]
    obtain ⟨t, ht, hr⟩ := SortOneStage.runs hw s v (h+d-s.phase) y.1
      (SortReplay.fieldWords w raw s 0) (SortReplay.fieldWords w raw s 1) tail y.2
    rw [eq] at hr
    exact ⟨t, ht, hr⟩
  have trace := SortSchedule.Visits.of_stream SortOneStage.layer (data v) (SortReplay.update raw v)
    (SortStream.bytes w raw) one (phases (h+d) (h+d) le_rfl) x []
  simp only [List.append_nil] at trace
  rw [SortStream.suffix hslots incident raw hraw]
  exact SortSchedule.runs_of_visits SortOneStage.layer trace

/-- The program returns the same decision as the word-level validator.
On every accepted input it returns the same parsed block, including the
final padded record used by the boundary pass. -/
theorem run_checked (hw : 2 ≤ w) (hslots : 2^h = 4*H) (incident : Fin (width d H w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ k : Fin (width d H w), raw k.val = incident k)
    (v : Word d) (x : SortReplay.State h w) (hcanon : SortReplay.CanonicalBlock hw x.1) :
    let ss := phases (h+d) (h+d) le_rfl
    let scan := scanStages hw raw v ss (SortReplay.decoded hw x.1)
    ∃ t ≤ ticks h d w, ∃ y : SortReplay.State h w, program.Runs t
      (SortSchedule.bank (data v x ((List.ofFn incident).drop (16*w))) (h+d) 0 0)
      (SortSchedule.bank (data v y []) 0 (h+d) 0) ∧
      y.2.all id = (x.2.all id && scan.ok) ∧
      (y.2.all id = true → SortReplay.CanonicalBlock hw y.1 ∧ SortReplay.decoded hw y.1 = scan.block) := by
  obtain ⟨t, ht, hr⟩ := run_incident hw hslots incident raw hraw v x
  exact ⟨t, ht, result raw v x, hr, SortReplay.fold_spec hw raw v _ x hcanon⟩


/-- On the actual live processor input, the final flags check every sorting
send and receive and the successful output is the typed validator's block. -/
theorem run_messages {e : ℕ} (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w)
    (b : SendArrays d (2^e) w) (v : Word d) (x : SortReplay.State (2+e) w)
    (hcanon : SortReplay.CanonicalBlock hw x.1) :
    let incident := fun j => (incidentEquiv d (2^e) w b).val (v, (offset d (2^e) w).symm j)
    let ss := phases ((2+e)+d) ((2+e)+d) le_rfl
    let mem := (unpackMessages (parseMessages hw hc b)).memory
    ∃ t ≤ ticks (2+e) d w, ∃ y : SortReplay.State (2+e) w, program.Runs t
      (SortSchedule.bank (data v x ((List.ofFn incident).drop (16*w))) ((2+e)+d) 0 0)
      (SortSchedule.bank (data v y []) 0 ((2+e)+d) 0) ∧
      y.2.length ≤ x.2.length + 2*2^(2+e)*(((2+e)+d+1).choose 2) ∧
      (y.2.all id = true ↔ x.2.all id = true ∧ SortCanonical hw hc b v ∧
        RAMSort.checks v ss (physicalFieldsEquiv.{0,0} (2+e) d _ mem.sortSends) (SortReplay.decoded hw x.1)) ∧
      (y.2.all id = true → (fun i => (parsedSlot hw (y.1 i)).record) =
        outputAt mem v (SortReplay.decoded hw x.1)) := by
  intro incident ss mem
  have hraw (k : Fin (width d (2^e) w)) : sortIncident b v k.val = incident k := readIncident_at _ k
  obtain ⟨t, ht, hr⟩ := run_incident hw (record_width e) incident (sortIncident b v) hraw v x
  exact ⟨t, ht, result (sortIncident b v) v x, hr, result_flags_length _ _ _, SortReplay.fold_messages hw hc b v x hcanon,
    SortReplay.fold_messages_output hw hc b v x hcanon⟩

end RAMTape.SortStages

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSitePostBank
section
/-! # The shared bank for sorting and checking the predecessor records -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM RAMBoundary Boundary

/-- Additional post-pass ports for the previous boundary record, sent boundary record, and
unary address width. -/
inductive Extra where | previous | sent | addressWidth deriving DecidableEq
instance : Fintype Extra := derive_fintype% _
/-- Combined bank for the sorting stages and the boundary-record checks. -/
abbrev Port := SortStages.Port ⊕ Extra

/-- Extend a sorting bank with serialized predecessor and sent records and the unary address
width. -/
def bank {w : ℕ} (d : ℕ) (prev sent : RawSlot w) (s : Stacks SortStages.Port) : Stacks Port :=
  Sum.elim s fun
    | .previous => recordBytes prev
    | .sent => recordBytes sent
    | .addressWidth => List.replicate d true

def row (p : SortRow.Port) : Port := .inl (.inr (.inl (.inl (.inl p))))

/-- Port carrying the serialized block currently being sorted or checked. -/
def blockPort := row .current
/-- Unary word-width port shared by the sorting row and boundary scanner. -/
def widthPort := row .width
/-- Port holding the unary number of slots in the local sorting block. -/
def slotsPort : Port := .inl (.inr (.inr ()))
/-- Port collecting the validity flags produced during sorting. -/
def flagPort := row .flags
/-- Port holding the site address bits for the sorting pass. -/
def addressPort : Port := .inl (.inr (.inl (.inl (.inr .site))))
/-- Port carrying the remaining incident bits to the sorting row’s receive stream. -/
def incidentPort := row .crossReceive
/-- Unary site address width retained for initializing the sorting schedule. -/
def addressWidthPort : Port := .inr .addressWidth
/-- Port containing the serialized incoming predecessor record. -/
def previousPort : Port := .inr .previous
/-- Port containing the serialized record sent at the outgoing boundary. -/
def sentPort : Port := .inr .sent

/-- Connect the final boundary scanner to the sorted block, endpoint records, word width, saved
bits, and slot count. -/
def boundaryPorts : Boundary.Port → Port
  | .block => blockPort
  | .previous => previousPort
  | .sent => sentPort
  | .width => widthPort
  | .widthBack => row .widthBack
  | .saved => row .saved
  | .slots => slotsPort

def scanTmp := row .lookup

/-- Run the final site-boundary decision and check the flags collected during sorting. -/
def terminal : FiniteRoutine Port := SiteTerminal.routine boundaryPorts addressPort scanTmp flagPort

variable {w h d : ℕ}

/-- Sorting and boundary bank at the initial schedule position, with the full incident tail
available. -/
def initialBank (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) (tail : List Bool) :=
  bank d prev sent (SortSchedule.bank (SortStages.data v x tail) (h+d) 0 0)

/-- Sorting and boundary bank at the final schedule position, with the incident tail exhausted. -/
def finalBank (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) :=
  bank d prev sent (SortSchedule.bank (SortStages.data v x []) 0 (h+d) 0)

private theorem boundaryPorts_inj : Function.Injective boundaryPorts := by decide
private theorem flags_disjoint : ∀ j, boundaryPorts j ≠ flagPort := by decide

theorem terminal_count (v : Word d) (prev sent : RawSlot w) (y : SortReplay.State h w)
    (c : ℕ → Stacks Port → ℕ) (extra : ℕ) :
    terminal.body.count c (extra+SiteTerminal.steps d w (2^h) v y.2) (finalBank v prev sent y) =
      (decision (decide (0<v.val)) (decide (v.val+1<2^d)) prev sent (List.ofFn y.1) && y.2.all id).toNat := by
  have ht := SiteTerminal.count boundaryPorts boundaryPorts_inj addressPort scanTmp flagPort
    (by decide) flags_disjoint prev sent (List.ofFn y.1) v (finalBank v prev sent y) rfl rfl
    (by intro j; cases j <;> first | rfl | simp [boundaryPorts, slotsPort, finalBank, bank,
        SortSchedule.bank, SortStages.data, SortOneStage.data, SortOneStage.bank, Boundary.store,
        SiteTerminal.inputs]) c extra
  simpa only [List.length_ofFn, show finalBank v prev sent y flagPort = y.2 from rfl, terminal] using ht

theorem terminal_total (v : Word d) (prev sent : RawSlot w) (y : SortReplay.State h w)
    (c : ℕ → Stacks Port → Prop) (extra : ℕ) :
    terminal.body.AllStops c (extra+SiteTerminal.steps d w (2^h) v y.2) (finalBank v prev sent y) := by
  have ht := SiteTerminal.total boundaryPorts boundaryPorts_inj addressPort scanTmp flagPort
    (by decide) flags_disjoint prev sent (List.ofFn y.1) v (finalBank v prev sent y) rfl rfl
    (by intro j; cases j <;> first | rfl | simp [boundaryPorts, slotsPort, finalBank, bank,
        SortSchedule.bank, SortStages.data, SortOneStage.data, SortOneStage.bank, Boundary.store,
        SiteTerminal.inputs]) c extra
  simpa only [List.length_ofFn, show finalBank v prev sent y flagPort = y.2 from rfl, terminal] using ht

end RAMTape.SitePost

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSitePostStartup
section
/-!
# Entering the sorting pass on a completed local record buffer

The site carries the public word and address widths, the unary slot count,
the completed block, the remaining incident suffix, and the two boundary
records. Two new unary counters initialize the sorting scheduler and its
row visits. All other data stay at their actual ports.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM RAMBoundary RAMSerialization RAMLayout Boundary

/-- Unary row-width counter holding the ceiling binary logarithm of the slot count. -/
def rowWidthPort : Port := .inl (.inr (.inl (.inr .width)))
/-- Unary count initialized to the sorting row width plus the site address width for the
schedule. -/
def remainingPort : Port := .inl (.inl .remaining)

/-- Connect sorting startup to the retained address width and slot count, its scratch ports,
and the two new scheduler counters. -/
def preparePorts : SortStartup.Port → Port
  | .address => addressWidthPort
  | .slots => slotsPort
  | .copy => .inl (.inl .phase)
  | .tmp => .inl (.inl .tmp)
  | .rowWidth => rowWidthPort
  | .remaining => remainingPort

/-- Initialize the local sorting scheduler and row-width counter on the physical post-pass
bank. -/
def prepare : FiniteRoutine Port := SortStartup.routine.onPorts preparePorts

variable {d h w : ℕ}

/-- Stack bank before initialization, immediately after the record block
has been closed and the two successor fields have been extracted. -/
def prestate (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) (tail : List Bool) : Stacks Port :=
  Function.update (Function.update (initialBank v prev sent x tail) rowWidthPort []) remainingPort []

theorem prepare_runs (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) (tail : List Bool) :
    prepare.Runs (SortStartup.cost d (2^h)) (prestate v prev sent x tail) (initialBank v prev sent x tail) := by
  have hlog : Nat.clog 2 (2^h) = h := Nat.clog_pow _ _ (by decide)
  apply FiniteRoutine.runs_onPorts_framed _ (by decide : Function.Injective preparePorts) (SortStartup.runs d (2^h))
  · intro p; cases p <;> rfl
  · intro p; cases p <;> first | rfl | (simp only [SortStartup.bank, Tally.encode, hlog]; rfl)
  · intro p hp
    have hr := Ne.symm (hp .remaining)
    have hw' := Ne.symm (hp .rowWidth)
    change p ≠ remainingPort at hr
    change p ≠ rowWidthPort at hw'
    simp only [prestate, Function.update_of_ne hr, Function.update_of_ne hw']

/-- The actual nonempty ports at the handoff. The initial block and two
boundary records may contain arbitrary raw words. -/
theorem prestate_ports (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) (tail : List Bool) :
    let s := prestate v prev sent x tail
    s blockPort = blockBytes (List.ofFn x.1) ∧ s flagPort = x.2 ∧
      s addressPort = BurstRAM.wordBits v ∧ s widthPort = List.replicate w true ∧
      s slotsPort = List.replicate (2^h) true ∧ s incidentPort = tail ∧
      s previousPort = recordBytes prev ∧ s sentPort = recordBytes sent ∧
      s addressWidthPort = List.replicate d true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An untyped view of the call-to-sort handoff, for installing these ports
into the surrounding processor. The other stacks start empty. -/
def rawBank (d w slots : ℕ) (address block tail flags prev sent : List Bool) : Stacks Port
  | .inl (.inr (.inl (.inl (.inl .current)))) => block
  | .inl (.inr (.inl (.inl (.inl .crossReceive)))) => tail
  | .inl (.inr (.inl (.inl (.inl .flags)))) => flags
  | .inl (.inr (.inl (.inl (.inl .width)))) => List.replicate w true
  | .inl (.inr (.inl (.inl (.inr .site)))) => address
  | .inl (.inr (.inr ())) => List.replicate slots true
  | .inr .previous => prev
  | .inr .sent => sent
  | .inr .addressWidth => List.replicate d true
  | _ => []

theorem prestate_eq_raw (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) (tail : List Bool) :
    prestate v prev sent x tail = rawBank d w (2^h) (BurstRAM.wordBits v)
      (blockBytes (List.ofFn x.1)) tail x.2 (recordBytes prev) (recordBytes sent) := by
  funext p
  rcases p with (c | (((r|e)|o)|u)) | extra
  · cases c <;> rfl
  · cases r <;> rfl
  · cases e <;> rfl
  · cases o <;> rfl
  · cases u; rfl
  · cases extra <;> rfl

/-- The sorter shares the predecessor and successor record ports with
the terminal scan through the surrounding bank. -/
def prepareSort : FiniteRoutine Port := prepare.followedBy (SortStages.program.onPorts Sum.inl)

theorem prepareSort_run {H : ℕ} (hw : 2 ≤ w) (hslots : 2^h = 4*H)
    (incident : Fin (width d H w) → Bool) (raw : ℕ → Bool) (hraw : ∀ j : Fin (width d H w), raw j.val = incident j)
    (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) :
    ∃ t ≤ SortStartup.cost d (2^h)+SortStages.ticks h d w,
      prepareSort.Runs t (prestate v prev sent x ((List.ofFn incident).drop (16*w)))
        (finalBank v prev sent (SortStages.result raw v x)) := by
  obtain ⟨t, ht, hr⟩ := SortStages.run_incident hw hslots incident raw hraw v x
  have sort : (SortStages.program.onPorts Sum.inl).Runs t
      (initialBank v prev sent x ((List.ofFn incident).drop (16*w)))
      (finalBank v prev sent (SortStages.result raw v x)) := by
    apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective hr
    · intro k; rfl
    · intro k; rfl
    · rintro (i|e) he
      · exact (he i rfl).elim
      · rfl
  exact ⟨_, Nat.add_le_add_left ht _, (prepare_runs v prev sent x _).followedBy sort⟩

/-- Use exactly the five-word encodings left by the record emitter. -/
theorem prepareSort_emitted {e : ℕ} (hw : 2 ≤ w) (incident : Fin (width d (2^e) w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ j : Fin (width d (2^e) w), raw j.val = incident j)
    (v : Word d) (prev sent : RawSlot w) (records : List (WordRecord w)) (flags : List Bool) :
    let x : SortReplay.State (2+e) w := (SortReplay.emittedBlock hw e records, flags)
    ∃ t ≤ SortStartup.cost d (4*2^e)+SortStages.ticks (2+e) d w,
      prepareSort.Runs t (prestate v prev sent x ((List.ofFn incident).drop (16*w)))
        (finalBank v prev sent (SortStages.result raw v x)) := by
  intro x
  simpa only [record_width] using prepareSort_run hw (record_width e) incident raw hraw v prev sent x


open RAMSort

/-- Starting at the call-to-sort handoff, execute the scheduler and retain
the two physical boundary records for the final predecessor check. -/
theorem prepareSort_messages {e : ℕ} (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w)
    (b : SendArrays d (2^e) w) (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State (2+e) w)
    (hcanon : SortReplay.CanonicalBlock hw x.1) :
    let incident := fun j => (incidentEquiv d (2^e) w b).val (v, (offset d (2^e) w).symm j)
    let ss := phases ((2+e)+d) ((2+e)+d) le_rfl
    let mem := (unpackMessages (parseMessages hw hc b)).memory
    ∃ t ≤ SortStartup.cost d (4*2^e) + SortStages.ticks (2+e) d w, ∃ y : SortReplay.State (2+e) w,
      prepareSort.Runs t (prestate v prev sent x ((List.ofFn incident).drop (16*w))) (finalBank v prev sent y) ∧
      y.2.length ≤ x.2.length + 2*2^(2+e)*(((2+e)+d+1).choose 2) ∧
      (y.2.all id = true ↔ x.2.all id = true ∧ SortCanonical hw hc b v ∧
        RAMSort.checks v ss (physicalFieldsEquiv.{0,0} (2+e) d _ mem.sortSends) (SortReplay.decoded hw x.1)) ∧
      (y.2.all id = true → (fun i => (parsedSlot hw (y.1 i)).record) =
        outputAt mem v (SortReplay.decoded hw x.1)) := by
  intro incident ss mem
  have hraw (k : Fin (width d (2^e) w)) : sortIncident b v k.val = incident k := readIncident_at _ k
  obtain ⟨t, ht, hr⟩ := prepareSort_run hw (record_width e) incident (sortIncident b v) hraw v prev sent x
  rw [record_width] at ht
  exact ⟨t, ht, SortStages.result (sortIncident b v) v x, hr, SortStages.result_flags_length _ _ _,
    SortReplay.fold_messages hw hc b v x hcanon, SortReplay.fold_messages_output hw hc b v x hcanon⟩

end RAMTape.SitePost

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSitePostSpec
section
/-!
# Correctness of the physical sort and boundary decisions

For the actual shared sorting fields the checked block determines the
terminal predecessor test. On a passing sorting transcript the physical
last-slot test therefore compares exactly the replayed block with the
edge records. A failed comparator contributes zero regardless of that block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM RAMLayout RAMSort RAMBoundary Boundary

variable {d e w : ℕ}

theorem boundary_decision (hw : 2 ≤ w) {B S : ℕ} (hB : 0 < B)
    (messages : RAMBoundary.Sends S (Word w)) (v : Fin S) (previous sent : RawSlot w)
    (block : Fin B → RawSlot w)
    (hp : (parsedSlot hw previous).record = RAMBoundary.receive messages v)
    (hs : v.val+1 < S → (parsedSlot hw sent).record = RAMBoundary.outgoing messages v)
    (hzero : v.val = 0 → (recordBytes previous).all (!·) = true)
    (hlast : S ≤ v.val+1 → (recordBytes sent).all (!·) = true) :
    decision (decide (0<v.val)) (decide (v.val+1<S)) previous sent (List.ofFn block) = true ↔
      RAMBoundary.checkAt hB messages v (fun i => (parsedSlot hw (block i)).record) := by
  have iff := Boundary.path_count_checkAt_iff hw hB messages v previous sent block hp hs
  dsimp only at iff
  have cnt := Boundary.path_count (decide (0<v.val)) (decide (v.val+1<S)) previous sent (List.ofFn block)
  simp only [List.length_ofFn] at cnt
  rw [cnt, Bool.toNat_eq_one] at iff
  exact ⟨fun h => (iff.mp h).2.1, fun h => iff.mpr ⟨hzero,h,hlast⟩⟩

theorem decision_iff (hw : 2 ≤ w) (hc : 2^d*2^e<2^w) (b : SendArrays d (2^e) w) (v : Word d)
    (x y : SortReplay.State (2+e) w) (prev sent : RawSlot w) :
    let ss := phases ((2+e)+d) ((2+e)+d) le_rfl
    let m := (unpackMessages (parseMessages hw hc b)).memory
    (y.2.all id = true ↔ x.2.all id = true ∧ SortCanonical hw hc b v ∧ RAMSort.checks v ss
      (physicalFieldsEquiv.{0,0} (2+e) d _ m.sortSends) (SortReplay.decoded hw x.1)) →
    (y.2.all id = true → (fun i => (parsedSlot hw (y.1 i)).record) = outputAt m v (SortReplay.decoded hw x.1)) →
    (parsedSlot hw prev).record = RAMBoundary.receive m.lastRecords v →
    (v.val+1 < 2^d → (parsedSlot hw sent).record = RAMBoundary.outgoing m.lastRecords v) →
    (v.val = 0 → (recordBytes prev).all (!·) = true) →
    (2^d ≤ v.val+1 → (recordBytes sent).all (!·) = true) →
    ((decision (decide (0<v.val)) (decide (v.val+1<2^d)) prev sent (List.ofFn y.1) && y.2.all id) = true ↔
      x.2.all id = true ∧ SortCanonical hw hc b v ∧ MemoryAt m v (SortReplay.decoded hw x.1)) := by
  intro ss m flagSort blockSort hp hs hz hl
  have hb := boundary_decision hw (Nat.two_pow_pos (2+e)) m.lastRecords v prev sent y.1 hp hs hz hl
  rw [Bool.and_eq_true, hb, MemoryAt]
  constructor
  · rintro ⟨hb, hf⟩
    obtain ⟨h₁,h₂,h₃⟩ := flagSort.mp hf
    rw [blockSort hf] at hb
    exact ⟨h₁,h₂,h₃,hb⟩
  · rintro ⟨h₁,h₂,h₃,hb⟩
    have hf := flagSort.mpr ⟨h₁,h₂,h₃⟩
    rw [blockSort hf]
    exact ⟨hb,hf⟩

end RAMTape.SitePost

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSitePost
section
/-!
# Exact path count for the finite site memory pass

The post-pass starts with the raw padded records, the two successor payloads
and the unread sorting suffix. The one fixed table computes the layout and
executes every sort and predecessor check. Both accepting and rejecting
executions halt within the same budget.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM RAMLayout RAMSort RAMBoundary Boundary

/-- Prepare and run the sorting stages, then check boundary records and all accumulated flags. -/
def complete : FiniteRoutine Port := prepareSort.followedBy terminal

/-- Step budget covering sorting initialization, all sorting stages, flag tests, and the final
boundary scan. -/
def budget (d e w nflags : ℕ) :=
  SortStartup.cost d (4*2^e) + SortStages.ticks (2+e) d w +
  (nflags + 2*2^(2+e)*(((2+e)+d+1).choose 2) + 4*d + 96*(2^(2+e)+1)*(w+1) + 7)

variable {d e w : ℕ}

/-- At every time above the explicit cutoff, every continuation sees the same
closed decision, and every computation path has halted. -/
theorem complete_spec (hw : 2 ≤ w) (hc : 2^d*2^e<2^w) (b : SendArrays d (2^e) w) (v : Word d)
    (x : SortReplay.State (2+e) w) (hcanon : SortReplay.CanonicalBlock hw x.1) (prev sent : RawSlot w) :
    let m := (unpackMessages (parseMessages hw hc b)).memory
    let start := prestate v prev sent x ((List.ofFn (RAMLayout.incidentBits b v)).drop (16*w))
    let accepts := x.2.all id = true ∧ SortCanonical hw hc b v ∧ MemoryAt m v (SortReplay.decoded hw x.1)
    ∀ (_hp : (parsedSlot hw prev).record = RAMBoundary.receive m.lastRecords v)
      (_hs : v.val+1 < 2^d → (parsedSlot hw sent).record = RAMBoundary.outgoing m.lastRecords v)
      (_hz : v.val = 0 → (recordBytes prev).all (!·) = true)
      (_hl : 2^d ≤ v.val+1 → (recordBytes sent).all (!·) = true)
      (t : ℕ), budget d e w x.2.length ≤ t →
      (∀ c, complete.body.count c t start = @ite ℕ accepts (Classical.propDecidable _) 1 0) ∧
        (∀ c, complete.body.AllStops c t start) := by
  classical
  intro m start accepts hp hs hz hl t ht
  obtain ⟨ticks, hTicks, y, run, hflags, hsort, hout⟩ := prepareSort_messages hw hc b v prev sent x hcanon
  change prepareSort.Runs ticks start (finalBank v prev sent y) at run
  let k := SiteTerminal.steps d w (2^(2+e)) v y.2
  have hterm := SiteTerminal.steps_le d w (2^(2+e)) v y.2
  change k ≤ _ at hterm
  have hcost : ticks + k ≤ t := by
    unfold budget at ht
    omega
  let extra := t - (ticks + k)
  have heq : t = (extra+k)+ticks := by dsimp [extra]; omega
  let ok := decision (decide (0<v.val)) (decide (v.val+1<2^d)) prev sent (List.ofFn y.1) && y.2.all id
  have iff : ok = true ↔ accepts := decision_iff hw hc b v x y prev sent hsort hout hp hs hz hl
  constructor
  · intro c
    change (prepareSort.body.followedBy terminal.body).count c t start = _
    rw [Routine.count_followedBy, heq, run.count_eq]
    exact (terminal_count v prev sent y c extra).trans (by
      change ok.toNat = _
      by_cases h : accepts
      · rw [ite_eq_left h, iff.mpr h]; rfl
      · have hfalse : ok = false := Bool.eq_false_iff.mpr (fun hg => h (iff.mp hg))
        rw [ite_eq_right h, hfalse]; rfl)
  · intro c
    change (prepareSort.body.followedBy terminal.body).AllStops c t start
    rw [Routine.allStops_followedBy, heq, run.allStops_iff]
    exact terminal_total v prev sent y c extra

end RAMTape.SitePost

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSitePostClock
section
/-! # Physical clock for the complete local memory verification -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

theorem budget_le {n d e w : ℕ} (hn : 4000010 ≤ n) (hH : 2^e ≤ 2*n)
    (hd : (2+e)+d ≤ n) (hw : w ≤ n) : budget d e w 0 ≤ n^7 := by
  let B := 2^(2+e)
  have hB : B = 4*2^e := by dsimp [B]; rw [pow_add]; rfl
  have hb : B ≤ 8*n := by rw [hB]; omega
  have hd' : d ≤ n := by omega
  have sort := SortStages.ticks_le hn hb hd hw
  have prep := SortStartup.cost_le d (4*2^e)
  have hprep : SortStartup.cost d (4*2^e) ≤ 388*n := by omega
  have hc : (((2+e)+d+1).choose 2) ≤ (2*n)^2 :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have hc' := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) hc
  have hflag : 2*B*(((2+e)+d+1).choose 2) ≤ 64*n^3 := by
    convert hc' using 1; ring
  have hbound := Nat.mul_le_mul (Nat.mul_le_mul_left 96 (show B+1 ≤ 9*n by omega))
    (show w+1 ≤ 2*n by omega)
  have hterm : 96*(B+1)*(w+1) ≤ 1728*n^2 := by convert hbound using 1; ring
  have hsmall (i : ℕ) (hi : i ≤ 6) : n^i ≤ n^6 := Nat.pow_le_pow_right (by omega) hi
  have h₁ : n ≤ n^6 := by simpa using hsmall 1 (by decide)
  have h₂ := hsmall 2 (by decide)
  have h₃ := hsmall 3 (by decide)
  have h₄ : 2189*n^6 ≤ n^7 := by
    rw [show n^7 = n*n^6 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  change SortStartup.cost d (4*2^e) + SortStages.ticks (2+e) d w +
    (0+2*B*(((2+e)+d+1).choose 2)+4*d+96*(B+1)*(w+1)+7) ≤ n^7
  omega

end RAMTape.SitePost

end VPVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P037
section


-- ORIGINAL MODULE OAI.Fused.B0195
section


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateCompiler
section
/-!
# The complete private subroutine on raw binary data

The loader, the signed multitape interpreter and the cleanup controls form one
fixed bit-stack program. Its three terminal labels are reusable caller continuations.
The replay theorem starts from raw bits, preserves every private branch choice and
returns with an empty workspace within a linear bound in the input length and time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCompiler

open VPVNP.RAMTape TeamPrivateTape

variable {Q Γ : Type} {m g : ℕ}

/-- The complete private control, with disjoint loader, machine and signed return states. -/
inductive Control (Q : Type) (m g : ℕ) where
  | load (q : TeamPrivateInput.State g)
  | run (q : TeamPrivateFragment.Label Q (m*g))
  | result (sign : Option Bool)

noncomputable instance [Fintype Q] : Fintype (Control Q m g) := derive_fintype% _

def launch (start : Q) (bits : Fin (m*g) → Bool) : Control Q m g :=
  .run (.inl (.ready start bits))

/-- A concrete fixed finite-control table for any private symbol-tape routine. -/
noncomputable def code (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m)
    (P : TapeTable Q Γ m) (start : Q) : StackCode (TeamPrivateInput.NativePort m g) (Control Q m g)
  | .load q => ((TeamPrivateInput.code (fun b => a.bits (digit b))) q).rename (TeamPrivateInput.ports i)
      (TeamPrivateInput.withHead a digit i Control.load (launch start))
  | .run q => TeamPrivateFragment.rows (trackTable a P) Sum.inr Control.run Control.result q
  | .result sign => .halt sign.isSome

/-- The terminal sign read by the universal signed stack processor. -/
def negative : Control Q m g → Bool
  | .result (some true) => true
  | _ => false

/-- An actual native signed path compiles all the way from a raw input stack to a
signed return label, with its exact list of binary choices consumed. -/
theorem run_input (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (start : Q) (bs : List Bool) {n choices sign u}
    (run : TeamPrivateFragment.Run (trackTable a P) n start (tracks a (input a.blank digit i bs))
      choices sign u) (suffix : List Bool) :
    StackRuns (TeamPrivateFragment.replay (code a digit i P start))
      (TeamPrivateInput.steps g bs + (n*(2*(m*g)+2)+1 + TeamPrivateCleanup.steps (bank u)))
      (Control.load .start, choices ++ suffix) (TeamPrivateInput.initial bs)
      (Control.result sign, suffix) (fun _ => []) := by
  let C := code a digit i P start
  have hload := TeamPrivateInput.native_runs a digit i bs C Control.load (launch start) (by
    intro q h
    cases q <;> first | rfl | simp [TeamPrivateInput.code] at h)
  let t := tracks a (input a.blank digit i bs)
  have hbody := TeamPrivateFragment.run_linked run Sum.inr Sum.inr_injective Control.run Control.result C
    (fun _ => rfl) (TeamPrivateInput.loaded a digit i bs) suffix
  have hbank : installStacks Sum.inr (TeamPrivateInput.loaded a digit i bs) (bank t) =
      TeamPrivateInput.loaded a digit i bs := installStacks_eq Sum.inr_injective _ _ (fun _ => rfl)
  have hclear : installStacks Sum.inr (TeamPrivateInput.loaded a digit i bs) (fun _ => []) =
      fun _ => [] := by
    funext k
    cases k with
    | inl b => rw [installStacks_outside (hl := fun _ => Sum.inr_ne_inl)]; rfl
    | inr p => rw [installStacks_at Sum.inr_injective]
  rw [hbank, hclear] at hbody
  exact (TeamPrivateFragment.replay_segment hload (choices ++ suffix)).trans hbody

/-- The exact elementary time for a compiled accepting path is linear in the binary
input length and native transition count for fixed tape count and alphabet width. -/
theorem run_input_cost_le (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (start : Q) (bs : List Bool) {n choices sign u}
    (run : TeamPrivateFragment.Run (trackTable a P) n start (tracks a (input a.blank digit i bs))
      choices sign u) :
    TeamPrivateInput.steps g bs + (n*(2*(m*g)+2)+1 + TeamPrivateCleanup.steps (bank u)) ≤
      (2*g+4)*bs.length + n*(3*(m*g)+2) + 2*(m*g) + 5 := by
  have h := TeamPrivateFragment.run_cost_le run
  have hi := input_cells_le a digit i bs
  have hh : bs.tail.length ≤ bs.length := by simp
  calc
    _ ≤ ((g+4)*bs.length+3) + (n*(3*(m*g)+2) + bs.length*g + 2*(m*g)+2) := by
      apply Nat.add_le_add
      · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) 3
      · omega
    _ = _ := by ring

end TeamPrivateCompiler

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateValue
section
/-!
# Signed path value of the complete private call

For a private routine whose branches stop within a common native clock, the fixed
stack code, including binary input loading and clearing all private stacks, stops
on every branch and returns exactly the native signed path sum. The single stack
clock is linear in the input size and native time for fixed alphabet and tape count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateValue

open TeamPrivateTape VPVNP.RAMTape

variable {Q Γ : Type} {m g d : ℕ}

/-- All branches, including rejecting ones, reach a native terminal by the given clock. -/
def Stops (P : Table Q d) : ℕ → Q → (Fin d → Track) → Prop
  | 0, _, _ => False
  | f+1, q, t => match P q (heads t) with
    | .halt .. => True
    | .one c => Stops P f c.next (c.apply t)
    | .two l r => Stops P f l.next (l.apply t) ∧ Stops P f r.next (r.apply t)

/-- The ordinary multitape stopping bound for all branches at the native symbol level. -/
def TapeStops (P : TapeTable Q Γ m) (blank : Γ) : ℕ → Q → (Fin m → SymbolTape Γ) → Prop
  | 0, _, _ => False
  | f+1, q, ts => match P q (fun i => (ts i).head) with
    | .halt .. => True
    | .one c => TapeStops P blank f c.next (c.apply blank ts)
    | .two l r => TapeStops P blank f l.next (l.apply blank ts) ∧ TapeStops P blank f r.next (r.apply blank ts)

/-- Translating the finite alphabet into synchronized tracks preserves the native branch
time bound exactly. -/
theorem track_stops_iff (a : Alphabet Γ g) (P : TapeTable Q Γ m) (f : ℕ) (q : Q)
    (ts : Fin m → SymbolTape Γ) :
    Stops (trackTable a P) f q (tracks a ts) ↔ TapeStops P a.blank f q ts := by
  induction f generalizing q ts with
  | zero => rfl
  | succ f ih =>
    have he : (fun i : Fin m => a.read (fun j => heads (tracks a ts) (finProdFinEquiv (i,j)))) =
        (fun i => (ts i).head) := by
      funext i
      simpa only [heads, tracks, Equiv.symm_apply_apply, SymbolTape.track] using a.read_bits (ts i).head
    rw [Stops, TapeStops]
    unfold trackTable
    rw [he]
    cases P q (fun i => (ts i).head) with
    | halt => rfl
    | one c =>
      change Stops (trackTable a P) f c.next ((c.tracks a).apply (tracks a ts)) ↔ _
      rw [tracks_apply, ih]
    | two l r =>
      change Stops (trackTable a P) f l.next ((l.tracks a).apply (tracks a ts)) ∧
        Stops (trackTable a P) f r.next ((r.tracks a).apply (tracks a ts)) ↔ _
      rw [tracks_apply, tracks_apply, ih, ih]

/-- The compiler can spend this many elementary stack steps from a ready control, including
terminal cleanup. There are two private bit stacks per track. -/
def budget (f : ℕ) (t : Fin d → Track) : ℕ := f*(3*d+2) + cells t + 2*d + 3

def ambient (t : Fin d → Track) : Stacks (Bool ⊕ Port d) :=
  Sum.elim (fun _ => []) (bank t)

variable (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m) (start : Q)

theorem install_eq (t u : Fin (m*g) → Track) :
    installStacks Sum.inr (ambient t) (bank u) = ambient u := by
  funext k
  cases k with
  | inl b => rw [installStacks_outside (hl := fun _ => Sum.inr_ne_inl)]; rfl
  | inr p => exact installStacks_at Sum.inr_injective _ _ _

theorem sweep (c : Command Q (m*g)) (t : Fin (m*g) → Track) :
    StackRuns (TeamPrivateCompiler.code a digit i P start) (2*(m*g)+1)
      (.run (.inl (.sweep c 0 (heads t)))) (ambient t)
      (.run (.inl (.ready c.next (heads (c.apply t))))) (ambient (c.apply t)) := by
  have r := (sweep_run (trackTable a P) c t).lift Sum.inr Sum.inr_injective
    (TeamPrivateCompiler.Control.run ∘ Sum.inl) (ambient t) (target := TeamPrivateCompiler.code a digit i P start) (by
      intro q h
      change TeamPrivateFragment.rows (trackTable a P) Sum.inr TeamPrivateCompiler.Control.run TeamPrivateCompiler.Control.result (.inl q) = _
      cases hc : TeamPrivateTape.code (trackTable a P) q <;> simp_all [TeamPrivateFragment.rows])
  simpa only [install_eq, Function.comp_apply] using r

theorem cleanup (o : Option Bool) (t : Fin (m*g) → Track) :
    StackRuns (TeamPrivateCompiler.code a digit i P start) (TeamPrivateCleanup.steps (bank t))
      (.run (.inr (o, (TeamPrivateCleanup.all (Port (m*g))).body.entry))) (ambient t)
      (.result o) (fun _ => []) := by
  have r := TeamPrivateCleanup.all_linked (TeamPrivateCompiler.code a digit i P start) Sum.inr Sum.inr_injective
    (fun z => .run (.inr (o,z))) (.result o) (ambient t) (fun _ => rfl)
  have he : installStacks Sum.inr (ambient t) (fun _ => []) = fun _ => [] := by
    funext k; cases k with
    | inl b => rw [installStacks_outside (hl := fun _ => Sum.inr_ne_inl)]; rfl
    | inr p => rw [installStacks_at Sum.inr_injective]
  rwa [he] at r

private theorem prepend_run {K R : Type*} [DecidableEq K] {C : StackCode K R} (neg : R → Bool)
    {n q s r u} (run : StackRuns C n q s r u) {fuel : ℕ} (hn : n ≤ fuel) {v : ℤ}
    (hv : StopsWithin C (fuel-n) r u ∧ TeamStack.paths C neg (fuel-n) r u = v) :
    StopsWithin C fuel q s ∧ TeamStack.paths C neg fuel q s = v := by
  obtain ⟨hs, hw⟩ := hv
  have he : fuel - n + n = fuel := Nat.sub_add_cancel hn
  exact ⟨he ▸ (run.stopsWithin_iff _).mpr hs, he ▸ (signedPaths_runs run _).trans hw⟩

/-- At a ready state, all branches stop and the returned path sum is the signed sum of
the multitape transition table. The cost includes the clearing of terminal workspace. -/
theorem ready_value (f : ℕ) (q : Q) (t : Fin (m*g) → Track)
    (stop : Stops (trackTable a P) f q t) (ticks : ℕ) (ht : budget f t ≤ ticks) :
    StopsWithin (TeamPrivateCompiler.code a digit i P start) ticks (.run (.inl (.ready q (heads t)))) (ambient t) ∧
      TeamStack.paths (TeamPrivateCompiler.code a digit i P start) TeamPrivateCompiler.negative ticks
        (.run (.inl (.ready q (heads t)))) (ambient t) = paths (trackTable a P) f q t := by
  induction f generalizing q t ticks with
  | zero => exact stop.elim
  | succ f ih =>
    let M := TeamPrivateCompiler.code a digit i P start
    have hh : 0 < ticks := by unfold budget at ht; omega
    obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    have continuation (c : Command Q (m*g)) (hs : Stops (trackTable a P) f c.next (c.apply t)) :
        StopsWithin M ticks (.run (.inl (.sweep c 0 (heads t)))) (ambient t) ∧
          TeamStack.paths M TeamPrivateCompiler.negative ticks (.run (.inl (.sweep c 0 (heads t))))
            (ambient t) = paths (trackTable a P) f c.next (c.apply t) := by
      have hg := cells_apply_le c t
      have hleft : budget f (c.apply t) + (2*(m*g)+1) ≤ ticks := by
        unfold budget at ht ⊢
        rw [Nat.succ_mul] at ht
        omega
      exact prepend_run _ (sweep a digit i P start c t) (by omega) (ih _ _ hs _ (by omega))
    change StopsWithin M (ticks+1) (.run (.inl (.ready q (heads t)))) (ambient t) ∧
      TeamStack.paths M TeamPrivateCompiler.negative (ticks+1) (.run (.inl (.ready q (heads t))))
        (ambient t) = paths (trackTable a P) (f+1) q t
    cases h : (trackTable a P) q (heads t) with
    | halt accept sign =>
      let o : Option Bool := if accept then some sign else none
      have hrow : M (.run (.inl (.ready q (heads t)))) =
          .goto (.run (.inr (o, (TeamPrivateCleanup.all (Port (m*g))).body.entry))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code,
          TeamPrivateTape.negative, h, o]
      simp only [StopsWithin, TeamStack.paths, paths, hrow, h]
      have hfit : TeamPrivateCleanup.steps (bank t) < ticks := by
        unfold budget at ht
        rw [TeamPrivateCleanup.steps, bank_cells, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        omega
      apply prepend_run _ (cleanup a digit i P start o t) hfit.le
      obtain ⟨left, hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hfit).ne'
      rw [hl]
      cases accept <;> cases sign <;>
        simp [o, StopsWithin, TeamStack.paths, TeamPrivateCompiler.code,
          TeamPrivateCompiler.negative, TeamTape.haltWeight]
    | one c =>
      have hrow : M (.run (.inl (.ready q (heads t)))) = .goto (.run (.inl (.sweep c 0 (heads t)))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code, h]
      simp only [Stops, h] at stop
      simpa only [StopsWithin, TeamStack.paths, paths, hrow, h] using continuation c stop
    | two l r =>
      have hrow : M (.run (.inl (.ready q (heads t)))) = .choose
          (.run (.inl (.sweep l 0 (heads t)))) (.run (.inl (.sweep r 0 (heads t)))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code, h]
      simp only [Stops, h] at stop
      have ⟨sl, vl⟩ := continuation l stop.1
      have ⟨sr, vr⟩ := continuation r stop.2
      simp only [StopsWithin, TeamStack.paths, paths, hrow, h]
      exact ⟨⟨sl, sr⟩, by rw [vl, vr]⟩

/-- On arbitrary binary input the concrete loader, interpreter and cleanup code return
the exact signed path sum of the ordinary finite-alphabet multitape machine. -/
theorem input_value (bs : List Bool) (f : ℕ)
    (stop : TapeStops P a.blank f start (input a.blank digit i bs)) (ticks : ℕ)
    (ht : TeamPrivateInput.steps g bs + budget f (tracks a (input a.blank digit i bs)) ≤ ticks) :
    StopsWithin (TeamPrivateCompiler.code a digit i P start) ticks (.load .start) (TeamPrivateInput.initial bs) ∧
      TeamStack.paths (TeamPrivateCompiler.code a digit i P start) TeamPrivateCompiler.negative ticks
        (.load .start) (TeamPrivateInput.initial bs) = tapePaths P a.blank f start (input a.blank digit i bs) := by
  let entry (bits : Fin (m*g) → Bool) : TeamPrivateCompiler.Control Q m g := .run (.inl (.ready start bits))
  have load := TeamPrivateInput.native_runs a digit i bs (TeamPrivateCompiler.code a digit i P start) .load entry (by
    intro q h
    cases q <;> first | rfl | simp [TeamPrivateInput.code] at h)
  rw [← track_paths]
  apply prepend_run _ load (by omega)
  exact ready_value a digit i P start _ _ _ ((track_stops_iff ..).mpr stop) _ (by omega)

end TeamPrivateValue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateClock
section
/-! # The processor clock for compiled private tape calls

Each private call starts from the bits of its actual read words. Its loader, native steps,
and final cleanup together cost a fixed multiple of the private time bound. Summing these
costs over the calls of one processor and adding the local record operations gives the
elementary time used by the two-tape compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateClock

open Filter TeamPrivateTape
open VPVNP.BurstRAM (Word)

variable {Q Γ : Type} {m g w n k : ℕ}

/-- One native path on the fixed-width words read by the team RAM. The table and its
entry may vary between calls on the same processor. -/
structure Path (Q Γ : Type) (m g w : ℕ) where
  /-- Native alphabet and its fixed bit-plane width. -/
  alphabet : Alphabet Γ g
  /-- Native symbol for each supplied binary digit. -/
  digit : Bool → Γ
  /-- Tape receiving the word interval. -/
  inputTape : Fin m
  /-- The private machine selected at this call. -/
  table : TapeTable Q Γ m
  /-- Entry state of the native call. -/
  start : Q
  /-- Words read from the burst interval in increasing address order. -/
  words : List (Word w)
  /-- Number of continuing native transitions on this path. -/
  time : ℕ
  /-- Choices taken at native nondeterministic branches. -/
  choices : List Bool
  /-- Signed terminal result. -/
  sign : Option Bool
  /-- The occupied tape cells at return, before cleanup. -/
  finalTapes : Fin (m*g) → Track
  /-- The actual path of the machine starting from these read words. -/
  run : TeamPrivateFragment.Run (trackTable alphabet table) time start
    (tracks alphabet (input alphabet.blank digit inputTape (TeamPrivateCall.inputBits words)))
    choices sign finalTapes

/-- Exact stack instructions in the compiled replay from raw input to clean signed return. -/
def Path.cost (p : Path Q Γ m g w) : ℕ :=
  TeamPrivateInput.steps g (TeamPrivateCall.inputBits p.words) +
    (p.time * (2*(m*g)+2) + 1 + TeamPrivateCleanup.steps (bank p.finalTapes))

/-- Machine-dependent constant for a private call, uniform in the binary input and clock. -/
def coefficient (m g : ℕ) : ℕ := (2*g+4) + (3*(m*g)+2) + (2*(m*g)+5)

/-- The cost counts an actual deterministic replay of the original branch choices. -/
theorem Path.replay (p : Path Q Γ m g w) (suffix : List Bool) :
    VPVNP.RAMTape.StackRuns (TeamPrivateFragment.replay
      (TeamPrivateCompiler.code p.alphabet p.digit p.inputTape p.table p.start)) p.cost
      (.load .start, p.choices ++ suffix) (TeamPrivateInput.initial (TeamPrivateCall.inputBits p.words))
      (.result p.sign, suffix) (fun _ => []) :=
  TeamPrivateCompiler.run_input p.alphabet p.digit p.inputTape p.table p.start _ p.run suffix

/-- A private call reading at most the rounded square-root burst of words and running
for at most the native time bound fits a fixed multiple of that bound in stack instructions. -/
theorem Path.cost_le (p : Path Q Γ m g w) (hn : 1 ≤ n) (hw : w ≤ n)
    (hq : p.words.length ≤ TeamScales.width n (1/2)) (ht : p.time ≤ n^25) :
    p.cost ≤ coefficient m g * n^25 := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hwidth : TeamScales.width n (1/2) ≤ n := by
    have h := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/2 : ℝ) ≤ 1))
    simpa only [TeamScales.width, Real.rpow_one, Nat.floor_natCast] using h
  have hlen : (TeamPrivateCall.inputBits p.words).length ≤ n^25 := by
    rw [TeamPrivateCall.inputBits_length]
    calc
      _ ≤ n*n := Nat.mul_le_mul (hq.trans hwidth) hw
      _ = n^2 := (sq n).symm
      _ ≤ _ := Nat.pow_le_pow_right hn (by decide)
  have hc := TeamPrivateCompiler.run_input_cost_le p.alphabet p.digit p.inputTape p.table p.start _ p.run
  have h1 : 1 ≤ n^25 := one_le_pow₀ hn
  calc
    _ ≤ (2*g+4)*(TeamPrivateCall.inputBits p.words).length + p.time*(3*(m*g)+2) + 2*(m*g)+5 := hc
    _ ≤ (2*g+4)*n^25 + n^25*(3*(m*g)+2) + (2*(m*g)+5)*n^25 := by
      have hconst := Nat.mul_le_mul_left (2*(m*g)+5) h1
      have hinput := Nat.mul_le_mul_left (2*g+4) hlen
      have htime := Nat.mul_le_mul_right (3*(m*g)+2) ht
      omega
    _ = _ := by unfold coefficient; ring

/-- The sum of the exact private-path costs of a processor with at most one call per
local step is bounded by a fixed multiple of the twenty-sixth power of its length. -/
theorem private_sum_le (paths : Fin k → Path Q Γ m g w) (hn : 1 ≤ n) (hw : w ≤ n)
    (hk : k ≤ n) (hq : ∀ j, (paths j).words.length ≤ TeamScales.width n (1/2))
    (ht : ∀ j, (paths j).time ≤ n^25) :
    ∑ j, (paths j).cost ≤ coefficient m g * n^26 := by
  calc
    _ ≤ ∑ _ : Fin k, coefficient m g * n^25 := Finset.sum_le_sum fun j _ =>
      (paths j).cost_le hn hw (hq j) (ht j)
    _ = k * (coefficient m g * n^25) := by simp
    _ ≤ n * (coefficient m g * n^25) := Nat.mul_le_mul_right _ hk
    _ = _ := by ring

/-- Uniform physical clock for all processors of a fixed tape count and alphabet width.
The additional local work consists of at most a quadratic number of operations, each
using at most a fixed multiple of the fourth power of the processor length. -/
theorem eventually_processor_clock (m g ports c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {w k records : ℕ} (paths : Fin k → Path Q Γ m g w)
      (other : Fin records → ℕ), w ≤ n → k ≤ n →
      (∀ j, (paths j).words.length ≤ TeamScales.width n (1/2)) →
      (∀ j, (paths j).time ≤ n^25) → records ≤ n^2 → (∀ j, other j ≤ c*n^4) →
      let T := (∑ j, (paths j).cost) + ∑ j, other j
      T * (6*(n+ports+T)+4) ≤ n^100 := by
  filter_upwards [eventually_ge_atTop 1, TeamStack.eventually_physical_clock
    (max (coefficient m g) c) ports] with n hn clock
  intro w k records paths other hw hk hq ht hr ho
  have hprivate := private_sum_le paths hn hw hk hq ht
  have hother : ∑ j, other j ≤ n^2*(c*n^4) := calc
    _ ≤ ∑ _ : Fin records, c*n^4 := Finset.sum_le_sum fun j _ => ho j
    _ = records*(c*n^4) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hr
  apply clock
  rw [Nat.mul_add]
  apply Nat.add_le_add
  · exact hprivate.trans (by
      rw [← Nat.pow_succ']
      exact Nat.mul_le_mul_right _ (le_max_left ..))
  · exact hother.trans (by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_right _ (le_max_right ..))

end TeamPrivateClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteChoices
section
/-! # Choice prefixes for complete physical processor paths

The source RAM and the validator take binary choices at different clock ticks. An
infinite supply of bits lets both machines consume exactly their own finite prefix.
A bounded private machine determines that prefix on every supply, including the
branches whose contribution is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteChoices

open TeamPrivateTape TeamPrivateFragment TeamPrivateValue

/-- An unlimited branch supply. Only a finite prefix contributes to a path. -/
abbrev Supply := ℕ → Bool

/-- First `n` choices, in consumption order. -/
def takeBits (s : Supply) (n : ℕ) := List.ofFn fun i : Fin n => s i.val

/-- Supply left to the continuation after a finite segment. -/
def drop (s : Supply) (n : ℕ) : Supply := fun i => s (n+i)

@[simp] theorem prefix_zero (s : Supply) : takeBits s 0 = [] := rfl

@[simp] theorem prefix_length (s : Supply) (n : ℕ) : (takeBits s n).length = n := List.length_ofFn

/-- Consume the first bit before running a continuation on the remaining stream. -/
theorem prefix_succ (s : Supply) (n : ℕ) : takeBits s (n+1) = s 0 :: takeBits (drop s 1) n := by
  rw [takeBits, List.ofFn_succ]
  congr 1
  simp only [takeBits, drop, Fin.val_succ, Nat.add_comm]

@[simp] theorem drop_zero (s : Supply) : drop s 0 = s := by funext i; simp [drop]

/-- Successive shifts of the choice stream add their offsets. -/
theorem drop_drop (s : Supply) (a b : ℕ) : drop (drop s a) b = drop s (a+b) := by
  funext i; simp only [drop, Nat.add_assoc]

/-- Consecutive portions of one stream concatenate in the order used by the processor. -/
theorem prefix_add (s : Supply) (a b : ℕ) : takeBits s (a+b) = takeBits s a ++ takeBits (drop s a) b := by
  induction a generalizing s with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, prefix_succ, prefix_succ, ih]
    simp only [List.cons_append, drop_drop, Nat.one_add]

variable {Q : Type} {d : ℕ}

/-- All bounded private tape paths, including rejecting halts, arise with their exact
finite choice prefix from an arbitrary supplied stream. -/
theorem private_prefix {P : Table Q d} {f q t} (halt : Stops P f q t) (s : Supply) :
    ∃ a n, a ≤ n ∧ n < f ∧ ∃ out u, Run P n q t (takeBits s a) out u := by
  induction f generalizing q t s with
  | zero => exact False.elim halt
  | succ f ih =>
    cases h : P q (heads t) with
    | halt accept neg =>
      exact ⟨0, 0, le_rfl, Nat.zero_lt_succ _, _, _, .stop h⟩
    | one c =>
      obtain ⟨a, n, ha, hn, out, u, run⟩ := ih (q := c.next) (t := c.apply t) (by simpa [Stops, h] using halt) s
      exact ⟨a, n+1, by omega, by omega, out, u, .one h run⟩
    | two l r =>
      let b := s 0
      let c := if b then r else l
      have both : Stops P f l.next (l.apply t) ∧ Stops P f r.next (r.apply t) := by simpa [Stops, h] using halt
      have hs : Stops P f c.next (c.apply t) := by cases hb : b <;> simp only [c, hb, Bool.false_eq_true, ↓reduceIte]; exacts [both.1, both.2]
      obtain ⟨a, n, ha, hn, out, u, run⟩ := ih hs (drop s 1)
      exact ⟨a+1, n+1, by omega, by omega, out, u, prefix_succ s a ▸ Run.two b h run⟩

/-- Extend any finite replay witness to a supply without changing its consumed bits. -/
def extend (bs : List Bool) : Supply := fun i => bs[i]?.getD false

/-- Reading the full original prefix from its extension returns exactly that witness. -/
theorem prefix_extend (bs : List Bool) : takeBits (extend bs) bs.length = bs := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [takeBits, extend]

end TeamSiteChoices

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateTimeout
section
/-! # A fixed native timer for every private branch

One extra two-sided tape stores a unary budget. Each continuing native
transition consumes one mark in parallel with the original tape moves. At
the boundary an original halt keeps its sign and an attempted continuation
returns zero. The table is independent of the budget and of all private data.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTimeout

open TeamPrivateTape TeamPrivateValue
open scoped Classical

variable {Q Γ : Type} {m : ℕ} (blank mark : Γ)

/-- Initial timer with its next mark under the head. The left stack records
visited positions and can have any contents. -/
def meter (left : List Γ) : ℕ → SymbolTape Γ
  | 0 => ⟨left,blank,[]⟩
  | n+1 => ⟨left,mark,List.replicate n mark⟩

/-- Add the separate clock tape to an arbitrary native configuration. -/
def timedTapes (left : List Γ) (n : ℕ) (ts : Fin m → SymbolTape Γ) : Fin (m+1) → SymbolTape Γ :=
  Fin.cons (meter blank mark left n) ts

/-- Consume one clock mark in the very step that applies the old command. -/
def command (c : TapeCommand Q Γ m) : TapeCommand Q Γ (m+1) :=
  ⟨c.next, Fin.cons blank c.write, Fin.cons (some true) c.direction⟩

private theorem command_next (c : TapeCommand Q Γ m) : (command blank c).next = c.next := rfl

private theorem step_meter (left : List Γ) (n : ℕ) :
    (meter blank mark left (n+1)).move blank blank (some true) =
      meter blank mark (blank :: left) n := by
  cases n <;> simp [meter,SymbolTape.move,List.replicate_succ]

/-- Simultaneous tape motion consumes exactly one mark and performs exactly
the prescribed operation on every original tape. -/
theorem command_apply (left : List Γ) (n : ℕ) (ts : Fin m → SymbolTape Γ) (c : TapeCommand Q Γ m) :
    (command blank c).apply blank (timedTapes blank mark left (n+1) ts) =
      timedTapes blank mark (blank :: left) n (c.apply blank ts) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [command,TapeCommand.apply,timedTapes] using step_meter blank mark left n
  · simp [command,TapeCommand.apply,timedTapes]

/-- Fixed finite native table. A halted computation can use its last clock
check even when all marks have been consumed. -/
noncomputable def table (P : TapeTable Q Γ m) : TapeTable Q Γ (m+1) := fun q h =>
  match P q (fun i => h i.succ) with
  | .halt a s => .halt a s
  | .one c => if h 0 = mark then .one (command blank c) else .halt false false
  | .two l r => if h 0 = mark then .two (command blank l) (command blank r) else .halt false false

variable (P : TapeTable Q Γ m) (hmark : blank ≠ mark)

private theorem old_heads (left : List Γ) (n : ℕ) (ts : Fin m → SymbolTape Γ) :
    (fun i => (timedTapes blank mark left n ts i.succ).head) = fun i => (ts i).head := by
  funext i
  simp [timedTapes]

include hmark in
/-- Uniform timeout on every branch, including malformed contents of the
original tapes and arbitrarily chosen fresh branch bits. -/
theorem stops (n : ℕ) (q : Q) (left : List Γ) (ts : Fin m → SymbolTape Γ) :
    TapeStops (table blank mark P) blank (n+1) q (timedTapes blank mark left n ts) := by
  induction n generalizing q left ts with
  | zero =>
    cases h : P q (fun i => (ts i).head) <;>
      simp [TapeStops,table,h,timedTapes,meter,hmark]
  | succ n ih =>
    have hm : (timedTapes blank mark left (n+1) ts 0).head = mark := by simp [timedTapes,meter]
    rw [TapeStops]
    cases h : P q (fun i => (ts i).head) with
    | halt a s => simp [table,old_heads,h]
    | one c =>
      simpa only [table,old_heads,h,hm,↓reduceIte,command_apply,command_next]
        using (show TapeStops (table blank mark P) blank (n+1) c.next
          (timedTapes blank mark (blank::left) n (c.apply blank ts)) from
          ih c.next (blank::left) (c.apply blank ts))
    | two l r =>
      simp only [table,old_heads,h,hm,↓reduceIte,command_apply,command_next]
      exact ⟨ih l.next (blank::left) (l.apply blank ts),ih r.next (blank::left) (r.apply blank ts)⟩

include hmark in
/-- A clocked table implements exactly the original truncated integer signed
path sum on any supplied data. A timeout contributes zero. -/
theorem value (n : ℕ) (q : Q) (left : List Γ) (ts : Fin m → SymbolTape Γ) :
    tapePaths (table blank mark P) blank (n+1) q (timedTapes blank mark left n ts) =
      tapePaths P blank (n+1) q ts := by
  induction n generalizing q left ts with
  | zero =>
    cases h : P q (fun i => (ts i).head) <;>
      simp [tapePaths,table,h,timedTapes,meter,hmark,TeamTape.haltWeight]
  | succ n ih =>
    have hm : (timedTapes blank mark left (n+1) ts 0).head = mark := by simp [timedTapes,meter]
    rw [tapePaths.eq_2,tapePaths.eq_2]
    cases h : P q (fun i => (ts i).head) <;>
      simp only [table,old_heads,h,hm,↓reduceIte,command_apply,command_next,ih]

end TeamPrivateTimeout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateTimeoutReplay
section
/-! # Exact branch choices of the native timeout

The timer uses no choice bits. On bounded data it preserves each separate
signed or zero return and the exact spelling of the private path. On other
data its extra terminal represents a zero at the clock boundary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTimeout

open TeamPrivateTape TeamPrivateValue TeamPrivateCall
open scoped Classical

variable {Q Γ : Type} {m g : ℕ}

/-- Replay on symbol tapes, retaining the precise sign (including zero) and
rejecting a noncanonical surplus or shortage of private choice bits. -/
def symbolEval (P : TapeTable Q Γ m) (blank : Γ) :
    ℕ → Q → (Fin m → SymbolTape Γ) → List Bool → Option (Option Bool)
  | 0, _, _, _ => none
  | f+1, q, ts, bits =>
    match P q (fun i => (ts i).head) with
    | .halt a s => if bits = [] then some (if a then some s else none) else none
    | .one c => symbolEval P blank f c.next (c.apply blank ts) bits
    | .two l r => match bits with
      | [] => none
      | b :: tail => let c := if b then r else l
                     symbolEval P blank f c.next (c.apply blank ts) tail

/-- The bit-track interpreter and the symbol interpreter recognize exactly
the same path spellings and signed returns. -/
theorem symbolEval_tracks (a : Alphabet Γ g) (P : TapeTable Q Γ m) (f : ℕ)
    (q : Q) (ts : Fin m → SymbolTape Γ) (bits : List Bool) :
    (evaluate (trackTable a P) f q (tracks a ts) bits).map Prod.fst = symbolEval P a.blank f q ts bits := by
  induction f generalizing q ts bits with
  | zero => rfl
  | succ f ih =>
    have he : (fun i : Fin m => a.read (fun j => heads (tracks a ts) (finProdFinEquiv (i,j)))) =
        fun i => (ts i).head := by
      funext i
      simpa only [heads,tracks,Equiv.symm_apply_apply,SymbolTape.track] using a.read_bits (ts i).head
    rw [evaluate,symbolEval]
    unfold trackTable
    rw [he]
    cases h : P q (fun i => (ts i).head) with
    | halt accept sign => by_cases hb : bits = [] <;> simp [hb]
    | one c =>
      change (evaluate (trackTable a P) f c.next ((c.tracks a).apply (tracks a ts)) bits).map Prod.fst = _
      rw [tracks_apply,ih]
    | two l r =>
      cases bits with
      | nil => rfl
      | cons b tail =>
        cases b with
        | false =>
          change (evaluate (trackTable a P) f l.next ((l.tracks a).apply (tracks a ts)) tail).map Prod.fst =
            symbolEval P a.blank f l.next (l.apply a.blank ts) tail
          rw [tracks_apply,ih]
        | true =>
          change (evaluate (trackTable a P) f r.next ((r.tracks a).apply (tracks a ts)) tail).map Prod.fst =
            symbolEval P a.blank f r.next (r.apply a.blank ts) tail
          rw [tracks_apply,ih]

variable (blank mark : Γ) (P : TapeTable Q Γ m)

/-- No timeout occurs along a bounded original call. All zero returns, signed
returns and exact private bit strings coincide path by path. -/
theorem symbolEval_at_stops (n : ℕ) (q : Q) (left : List Γ) (ts : Fin m → SymbolTape Γ)
    (bits : List Bool) (bounded : TapeStops P blank (n+1) q ts) :
    symbolEval (table blank mark P) blank (n+1) q (timedTapes blank mark left n ts) bits =
      symbolEval P blank (n+1) q ts bits := by
  induction n generalizing q left ts bits with
  | zero =>
    rw [TapeStops] at bounded
    cases h : P q (fun i => (ts i).head) with
    | halt a s => simp [symbolEval,table,timedTapes,h]
    | one c => simp [h,TapeStops] at bounded
    | two l r => simp [h,TapeStops] at bounded
  | succ n ih =>
    have head_eq : (fun i => (timedTapes blank mark left (n+1) ts i.succ).head) =
        fun i => (ts i).head := by funext i; simp [timedTapes]
    have hm : (timedTapes blank mark left (n+1) ts 0).head = mark := by simp [timedTapes,meter]
    rw [TapeStops] at bounded
    rw [symbolEval.eq_2,symbolEval.eq_2]
    simp only [table,head_eq,hm]
    cases h : P q (fun i => (ts i).head) with
    | halt a s => rfl
    | one c =>
      simp only [h] at bounded
      simp only [↓reduceIte,command_apply]
      exact ih c.next _ _ bits bounded
    | two l r =>
      simp only [h] at bounded
      cases bits with
      | nil => rfl
      | cons b bs =>
        cases b <;> simp only [Bool.false_eq_true,↓reduceIte,command_apply]
        · exact ih l.next _ _ bs bounded.1
        · exact ih r.next _ _ bs bounded.2

/-- Even on malformed inputs, the finite timer introduces no new positive
or negative returns. A newly reached timeout returns zero. -/
theorem symbolEval_signed (hmark : blank ≠ mark) (n : ℕ) (q : Q) (left : List Γ)
    (ts : Fin m → SymbolTape Γ) (bits : List Bool) :
    (symbolEval (table blank mark P) blank (n+1) q (timedTapes blank mark left n ts) bits).join =
      (symbolEval P blank (n+1) q ts bits).join := by
  induction n generalizing q left ts bits with
  | zero =>
    cases h : P q (fun i => (ts i).head) <;>
      cases bits <;> simp [symbolEval,table,timedTapes,meter,h,hmark]
  | succ n ih =>
    have heads_eq : (fun i => (timedTapes blank mark left (n+1) ts i.succ).head) =
      fun i => (ts i).head := by funext i; simp [timedTapes]
    have hm : (timedTapes blank mark left (n+1) ts 0).head = mark := by simp [timedTapes,meter]
    rw [symbolEval.eq_2,symbolEval.eq_2]
    simp only [table,heads_eq,hm]
    cases h : P q (fun i => (ts i).head) with
    | halt a s => rfl
    | one c =>
      simp only [↓reduceIte,command_apply]
      exact ih c.next _ _ bits
    | two l r =>
      cases bits with
      | nil => rfl
      | cons b bs =>
        cases b <;> simp only [Bool.false_eq_true,↓reduceIte,command_apply]
        · exact ih l.next _ _ bs
        · exact ih r.next _ _ bs

end TeamPrivateTimeout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellStackTape
section
/-! # Calling a named-stack cell validator as a private multitape routine

The head of each tape scans the top of one named stack. A blank terminates that stack.
Push moves to the left, then writes. Pop erases the scanned digit and moves right.
Each instruction takes two native steps, with just one binary choice for a guess.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.StackTape

open VPVNP.RAMTape TeamPrivateTape TeamPrivateValue

variable {K Q : Type} {m : ℕ} [DecidableEq K]

/-- Read the occupied portion of a stack tape, stopping at its first blank. -/
def digits : List (Option Bool) → List Bool
  | [] | none :: _ => []
  | some b :: xs => b :: digits xs

/-- Abstract stack bank seen at an instruction boundary. -/
def values (e : K ≃ Fin m) (t : Fin m → SymbolTape (Option Bool)) : Stacks K :=
  fun k => digits ((t (e k)).head :: (t (e k)).right)

/-- Two native transitions per continuing stack instruction. -/
inductive Control (Q : Type) (m : ℕ) where
  | ready (q : Q)
  | idle (q : Q)
  | write (i : Fin m) (bit : Bool) (q : Q)
  deriving Fintype

abbrev Head (m : ℕ) := Fin m → Option Bool
abbrev Tapes (m : ℕ) := Fin m → SymbolTape (Option Bool)

def stay (q : Control Q m) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨q, h, fun _ => none⟩

def seek (q : Q) (i : Fin m) (b : Bool) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨.write i b q, h, Function.update (fun _ => none) i (some false)⟩

def write (q : Q) (i : Fin m) (b : Bool) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨.ready q, Function.update h i (some b), fun _ => none⟩

def pop (f : Option Bool → Q) (i : Fin m) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨.idle (f (h i)), Function.update h i none, Function.update (fun _ => none) i ((h i).map fun _ => true)⟩

/-- A fixed native private tape table for any signed validator on finitely many named stacks. -/
def table (e : K ≃ Fin m) (program : StackCode K Q) (neg : Q → Bool) :
    TapeTable (Control Q m) (Option Bool) m
  | .idle q, h => .one (stay (.ready q) h)
  | .write i b q, h => .one (write q i b h)
  | .ready q, h => match program q with
    | .halt ok => .halt ok (neg q)
    | .goto q' => .one (stay (.idle q') h)
    | .choose l r => .two (stay (.idle l) h) (stay (.idle r) h)
    | .push k b q' => .one (seek q' (e k) b h)
    | .pop k f => .one (pop f (e k) h)

def head (t : Tapes m) : Head m := fun i => (t i).head

theorem stay_eq (t : Tapes m) (q : Control Q m) :
    (stay q (head t)).apply none t = t := by funext i; rfl

theorem push_eq (e : K ≃ Fin m) (k : K) (b : Bool) (q : Q) (t : Tapes m) :
    let u := (seek q (e k) b (head t)).apply none t
    values e ((write q (e k) b (head u)).apply none u) =
      Function.update (values e t) k (b :: values e t k) := by
  dsimp only
  funext j
  by_cases hj : j = k
  · subst j
    simp [values, seek, write, TapeCommand.apply, head, SymbolTape.move, digits]
  · have hn : e j ≠ e k := fun he => hj (e.injective he)
    simp [values, seek, write, TapeCommand.apply, head, SymbolTape.move, hj, hn]

private theorem tail_digits (xs : List (Option Bool)) :
    digits (xs.head?.getD none :: xs.tail) = digits xs := by
  cases xs <;> rfl

theorem pop_eq (e : K ≃ Fin m) (k : K) (f : Option Bool → Q) (t : Tapes m) :
    values e ((pop f (e k) (head t)).apply none t) =
      Function.update (values e t) k (values e t k).tail := by
  funext j
  by_cases hj : j = k
  · subst j
    cases h : (t (e k)).head <;>
      simp [values, pop, TapeCommand.apply, head, SymbolTape.move, digits, h, tail_digits]
  · have hn : e j ≠ e k := fun he => hj (e.injective he)
    simp [values, pop, TapeCommand.apply, head, SymbolTape.move, hj, hn]

omit [DecidableEq K] in
theorem head_eq (e : K ≃ Fin m) (k : K) (t : Tapes m) :
    (values e t k).head? = (t (e k)).head := by cases h : (t (e k)).head <;> simp [values, h, digits]

/-- At twice the stack clock the native machine has precisely the same signed count and
stops on every branch exactly when the stack machine does. -/
theorem simulation (e : K ≃ Fin m) (program : StackCode K Q) (neg : Q → Bool)
    (fuel : ℕ) (q : Q) (t : Tapes m) :
    (TapeStops (table e program neg) none (2*fuel) (.ready q) t ↔
      StopsWithin program fuel q (values e t)) ∧
    tapePaths (table e program neg) none (2*fuel) (.ready q) t =
      TeamStack.paths program neg fuel q (values e t) := by
  induction fuel generalizing q t with
  | zero => exact ⟨Iff.rfl,rfl⟩
  | succ fuel ih =>
    rw [Nat.mul_succ]
    cases h : program q with
    | halt ok => simp [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h]
    | goto r =>
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, stay]
      exact ih r t
    | choose l r =>
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, stay]
      exact ⟨and_congr (ih l t).1 (ih r t).1, congrArg₂ (· + ·) (ih l t).2 (ih r t).2⟩
    | pop k f =>
      let u := (pop f (e k) (head t)).apply none t
      have hp := ih (f (head t (e k))) u
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, pop, stay]
      rw [← pop_eq e k f t, head_eq]
      exact hp
    | push k b r =>
      let u := (seek r (e k) b (head t)).apply none t
      have hp := ih r ((write r (e k) b (head u)).apply none u)
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, seek, write]
      rw [← push_eq e k b r t]
      exact hp

private theorem digits_map (xs : List Bool) : digits (xs.map some) = xs := by
  induction xs with | nil => rfl | cons b xs ih => simp [digits, ih]

/-- Loading the ordinary private input tape places exactly the incoming bit string on its
named port, with all the other stacks empty. -/
theorem values_input (e : K ≃ Fin m) (i : K) (xs : List Bool) :
    values e (input none some (e i) xs) = Function.update (fun _ => []) i xs := by
  funext k
  by_cases h : k = i
  · subst k
    cases xs with
    | nil => simp [values, input, digits]
    | cons b xs => simp [values, input, digits, digits_map]
  · have he : e k ≠ e i := fun eq => h (e.injective eq)
    simp [values, input, h, he, digits]

end CellMacro.StackTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellFieldDecoder
section
/-! # Reading binary integers from sparse private descriptors

A field is self-delimiting and most-significant digit first. The two stack sweeps double the
current unary magnitude, then add the new digit. Unary scan offsets occur only on the private
tapes. The routine retains the unconsumed descriptor suffix verbatim.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.FieldDecoder

open VPVNP.RAMTape

/-- Self-delimiting binary digits; a zero tag ends the field. -/
def frame : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: frame bs

/-- Accumulated magnitude while reading a big-endian field. -/
def magnitude : ℕ → List Bool → ℕ
  | a, [] => a
  | a, b :: bs => magnitude (2*a + b.toNat) bs

/-- Data stack, running unary integer, and doubling scratch. -/
inductive Port where
  | input | count | scratch
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Private parser labels. No input-dependent natural number is carried in the control. -/
inductive Phase where
  | tag | digit | double (b : Bool) | first (b : Bool) | second (b : Bool)
  | restore (b : Bool) | put (b : Bool) | low (b : Bool) | done | reject
  deriving DecidableEq, Fintype

/-- Complete finite stack table of the field reader. -/
def code : StackCode Port Phase
  | .tag => .pop .input fun b => b.elim .reject fun present => if present then .digit else .done
  | .digit => .pop .input fun b => b.elim .reject Phase.double
  | .double b => .pop .count fun v => if v.isSome then .first b else .restore b
  | .first b => .push .scratch true (.second b)
  | .second b => .push .scratch true (.double b)
  | .restore b => .pop .scratch fun v => if v.isSome then .put b else .low b
  | .put b => .push .count true (.restore b)
  | .low b => if b then .push .count true .tag else .goto .tag
  | .done => .halt true
  | .reject => .halt false

/-- Bank at a sweep boundary, with both integer stacks in unary. -/
def bank (bits : List Bool) (count scratch : ℕ) : Stacks Port
  | .input => bits
  | .count => List.replicate count true
  | .scratch => List.replicate scratch true

private theorem pop_input (bits bits' : List Bool) (a s : ℕ) :
    Function.update (bank bits a s) .input bits' = bank bits' a s := by
  funext k; cases k <;> simp [bank]

private theorem pop_count (bits : List Bool) (a s a' : ℕ) :
    Function.update (bank bits a s) .count (List.replicate a' true) = bank bits a' s := by
  funext k; cases k <;> simp [bank]

private theorem pop_scratch (bits : List Bool) (a s s' : ℕ) :
    Function.update (bank bits a s) .scratch (List.replicate s' true) = bank bits a s' := by
  funext k; cases k <;> simp [bank]

private theorem push_count (bits : List Bool) (a s : ℕ) :
    Function.update (bank bits a s) .count (true :: List.replicate a true) = bank bits (a+1) s := by
  funext k; cases k <;> simp [bank, List.replicate_succ]

private theorem push_scratch (bits : List Bool) (a s : ℕ) :
    Function.update (bank bits a s) .scratch (true :: List.replicate s true) = bank bits a (s+1) := by
  funext k; cases k <;> simp [bank, List.replicate_succ]

local macro "decoder_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_
         | refine StackRuns.cons (.goto rfl) ?_)
  <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch,
    push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none,
    List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte,
    Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])

private theorem double_run (bits : List Bool) (b : Bool) (a s : ℕ) :
    StackRuns code (3*a+1) (.double b) (bank bits a s)
      (.restore b) (bank bits 0 (2*a+s)) := by
  induction a generalizing s with
  | zero =>
    simp only [mul_zero, zero_add]
    decoder_step
    exact .nil ..
  | succ a ih =>
    rw [Nat.mul_succ, show 3*a+3+1 = (3*a+1)+1+1+1 by omega, Nat.mul_succ]
    decoder_step
    decoder_step
    decoder_step
    rw [show 2*a+2+s = 2*a+(s+1+1) by omega]; exact ih _

private theorem restore_run (bits : List Bool) (b : Bool) (a s : ℕ) :
    StackRuns code (2*s+1) (.restore b) (bank bits a s) (.low b) (bank bits (s+a) 0) := by
  induction s generalizing a with
  | zero =>
    simp only [mul_zero, zero_add]
    decoder_step
    exact .nil ..
  | succ s ih =>
    rw [Nat.mul_succ, show 2*s+2+1 = (2*s+1)+1+1 by omega]
    decoder_step
    decoder_step
    rw [show s+1+a = s+(a+1) by omega]; exact ih _

/-- Exact number of elementary steps for all the binary digits and the terminator. -/
def steps : ℕ → List Bool → ℕ
  | _, [] => 1
  | a, b :: bs => 7*a + 5 + steps (2*a + b.toNat) bs

/-- The finite-control parser expands the compact binary field privately and preserves
the following fields, including for a zero-length digit string and leading zeroes. -/
theorem run (bs suffix : List Bool) (a : ℕ) :
    StackRuns code (steps a bs) .tag (bank (frame bs ++ suffix) a 0) .done
      (bank suffix (magnitude a bs) 0) := by
  induction bs generalizing a with
  | nil =>
    simp only [frame, steps, magnitude, List.cons_append, List.nil_append]
    decoder_step
    exact .nil ..
  | cons b bs ih =>
    let s := frame bs ++ suffix
    have d := double_run s b a 0
    rw [Nat.add_zero] at d
    have r := restore_run s b 0 (2*a)
    rw [Nat.add_zero] at r
    have lo : StackRuns code 1 (.low b) (bank s (2*a) 0) .tag (bank s (2*a+b.toNat) 0) := by
      cases b <;> decoder_step <;> exact .nil ..
    have next := (((d.trans r).trans lo).trans (ih (2*a+b.toNat)))
    rw [steps, show 7*a+5+steps (2*a+b.toNat) bs =
      ((3*a+1 + (2*(2*a)+1) + 1) + steps (2*a+b.toNat) bs)+1+1 by omega]
    simp only [frame, List.cons_append, magnitude]
    decoder_step
    decoder_step
    exact next

private theorem magnitude_ge (a : ℕ) (bs : List Bool) : a ≤ magnitude a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => exact le_trans (by omega : a ≤ 2*a+b.toNat) (ih _)

/-- The tape cost is linear in the number of digits times the magnitude actually used.
This permits small local offsets to be supplied in a common padded word format. -/
theorem steps_le (a : ℕ) (bs : List Bool) :
    steps a bs ≤ (7*magnitude a bs+5)*bs.length+1 := by
  induction bs generalizing a with
  | nil => simp [steps, magnitude]
  | cons b bs ih =>
    have hg := magnitude_ge (2*a+b.toNat) bs
    have hr := ih (2*a+b.toNat)
    simp only [steps, magnitude, List.length_cons, Nat.mul_succ]
    omega

end CellMacro.FieldDecoder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactOutcomes
section
/-!
# Exact finite outcomes of a clocked private tape call

Each terminating choice sequence occurs once, including a rejecting halt with
weight zero. The two slots of a binary instruction have different first bits
even when they run the same command.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCall

open TeamPrivateTape
open scoped BigOperators

variable {Q : Type*} {d : ℕ}

def prepend (b : Bool) :
    (List Bool × TeamRAM.Sign) ↪ List Bool × TeamRAM.Sign where
  toFun x := (b :: x.1, x.2)
  inj' := by rintro ⟨xs, s⟩ ⟨ys, t⟩ h; simpa using h

private theorem prefix_disjoint (s t : Finset (List Bool × TeamRAM.Sign)) :
    Disjoint (s.map (prepend false)) (t.map (prepend true)) := by
  apply Finset.disjoint_left.mpr
  rintro _ hs ht
  obtain ⟨⟨xs, a⟩, _, rfl⟩ := Finset.mem_map.mp hs
  obtain ⟨⟨ys, b⟩, _, he⟩ := Finset.mem_map.mp ht
  change (true :: ys, b) = (false :: xs, a) at he
  simp at he

private theorem mem_prefix (b c : Bool) (xs : List Bool) (v : TeamRAM.Sign)
    (s : Finset (List Bool × TeamRAM.Sign)) :
    (c :: xs, v) ∈ s.map (prepend b) ↔ b = c ∧ (xs, v) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨ys, u⟩, hm, he⟩ := Finset.mem_map.mp h
    change (b :: ys, u) = (c :: xs, v) at he
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (b = c ∧ ys = xs) ∧ u = v := by simpa using he
    exact ⟨rfl, hm⟩
  · rintro ⟨rfl, hm⟩
    exact Finset.mem_map.mpr ⟨(xs, v), hm, rfl⟩

private theorem nil_not_mem_prefix (b : Bool) (v : TeamRAM.Sign)
    (s : Finset (List Bool × TeamRAM.Sign)) : ([], v) ∉ s.map (prepend b) := by
  intro h
  obtain ⟨⟨xs, u⟩, _, he⟩ := Finset.mem_map.mp h
  change (b :: xs, u) = ([], v) at he
  simp at he

/-- The consumed choice strings and their terminal signs within the native clock. -/
def outcomes (P : Table Q d) : ℕ → Q → (Fin d → Track) → Finset (List Bool × TeamRAM.Sign)
  | 0, _, _ => ∅
  | f + 1, q, t => match P q (heads t) with
    | .halt accept neg => {([], sign (if accept then some neg else none))}
    | .one c => outcomes P f c.next (c.apply t)
    | .two l r => (outcomes P f l.next (l.apply t)).map (prepend false) ∪
        (outcomes P f r.next (r.apply t)).map (prepend true)

/-- A choice string and sign occur precisely when replay consumes that string and
returns the indicated sign. -/
theorem mem_outcomes_iff (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track)
    (bits : List Bool) (v : TeamRAM.Sign) :
    (bits, v) ∈ outcomes P fuel q t ↔
      (evaluate P fuel q t bits).map (fun x => sign x.1) = some v := by
  induction fuel generalizing q t bits with
  | zero => simp [outcomes, evaluate]
  | succ f ih =>
    cases op : P q (heads t) with
    | halt a s => cases bits <;> simp [outcomes, evaluate, op, eq_comm]
    | one c => simpa [outcomes, evaluate, op] using ih c.next (c.apply t) bits
    | two l r =>
      cases bits with
      | nil =>
        simp only [outcomes, evaluate, op, Finset.mem_union, nil_not_mem_prefix]
        simp
      | cons b bits =>
        simp only [outcomes, evaluate, op, Finset.mem_union, mem_prefix]
        cases b <;> simp [ih]

/-- The finite sum of the signed terminal weights is the native tape's path sum. -/
theorem sum_outcomes (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track) :
    ∑ x ∈ outcomes P fuel q t, x.2.value = TeamPrivateTape.paths P fuel q t := by
  induction fuel generalizing q t with
  | zero => simp [outcomes, TeamPrivateTape.paths]
  | succ f ih =>
    cases op : P q (heads t) with
    | halt a s =>
      cases a <;> cases s <;>
        simp [outcomes, TeamPrivateTape.paths, op, sign, TeamRAM.Sign.value, TeamTape.haltWeight]
    | one c => simpa [outcomes, TeamPrivateTape.paths, op] using ih c.next (c.apply t)
    | two l r =>
      simp only [outcomes, TeamPrivateTape.paths, op]
      rw [Finset.sum_union (prefix_disjoint _ _), Finset.sum_map, Finset.sum_map]
      exact congrArg₂ Int.add (ih _ _) (ih _ _)

end TeamPrivateCall

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamLink
section
/-! # Installing deterministic and choice-tracked stack fragments in the team validator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLink

open VPVNP.RAMTape TeamPrivateFragment

variable {K L Q R : Type} [DecidableEq K] [DecidableEq L]

/-- A normal return from an installed finite routine enters the caller's continuation at
the same clock tick. Ports outside the embedding retain their contents. -/
theorem routine {rt : FiniteRoutine K} {t : ℕ} {s out : Stacks K} (run : rt.Runs t s out)
    (target : StackCode L R) (ports : K → L) (hp : Function.Injective ports) (label : rt.State → R)
    (resume : R) (base : Stacks L)
    (rows : ∀ q, target (label q) = (rt.body.code q).rename ports (fun next => next.elim resume label)) :
    StackRuns target t (label rt.body.entry) (installStacks ports base s) resume (installStacks ports base out) := by
  have h := run.lift ports hp (fun q => q.elim resume label) base (by
    rintro (_ | q) hc
    · contradiction
    · exact rows q)
  exact h

/-- Link a same-port routine without changing its stack representation. -/
theorem routine_id {rt : FiniteRoutine K} {t : ℕ} {s out : Stacks K} (run : rt.Runs t s out)
    (target : StackCode K R) (label : rt.State → R) (resume : R)
    (rows : ∀ q, target (label q) = (rt.body.code q).rename id (fun next => next.elim resume label)) :
    StackRuns target t (label rt.body.entry) s resume out := by
  have e (z : Stacks K) : installStacks id s z = z := funext fun i => installStacks_at Function.injective_id s z i
  simpa only [e] using routine run target id Function.injective_id label resume s rows

/-- A fragment replay can be embedded in a larger nondeterministic machine with precisely
the same consumed choice prefix, including when its normal halt becomes a continuation. -/
theorem replay_lift {src : StackCode K Q} {t q bs s q' rest out}
    (run : StackRuns (replay src) t (q,bs) s (q',rest) out)
    (target : StackCode L R) (ports : K → L) (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (rows : ∀ q, (src q).returns = false → target (labels q) = (src q).rename ports labels) :
    StackRuns (replay target) t (labels q,bs) (installStacks ports base s) (labels q',rest) (installStacks ports base out) := by
  let rename (p : Q × List Bool) := (labels p.1, p.2)
  apply run.lift ports hp rename base
  rintro ⟨q, bs⟩ h
  have hc : (src q).returns = false := by
    cases hs : src q <;> first | rfl | simp [replay, hs] at h
  rw [show rename (q,bs) = (labels q,bs) from rfl, replay, rows q hc, replay]
  cases hs : src q <;> simp only [StackOp.rename, Function.comp_def, rename, id_eq]
  cases bs <;> simp; split <;> rfl

end TeamLink

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamGuessReplay
section
/-! # Exact choice-bit consumption of a team word guess

A guessed previous word has one binary spelling. The spelling is consumed by the actual
named-stack rows, with all continuation choices left untouched. Its reverse is the order
in which bits were pushed on the result stack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamGuessWord

open VPVNP.RAMTape TeamPrivateFragment

variable {K Q : Type} [DecidableEq K]

private theorem set_bank (w s out bits : List Bool) (p : Port) :
    Function.update (bank w s out) p bits = match p with
      | .width => bank bits s out | .saved => bank w bits out | .out => bank w s bits := by
  funext j; cases p <;> cases j <;> rfl

private theorem collect (target : StackCode K Q) (ports : Port → K) (hp : Function.Injective ports)
    (labels : State → Q) (base : Stacks K) (rows : ∀ q, q ≠ .done → target (labels q) = (code q).rename ports labels)
    (w data saved out suffix : List Bool) (len : data.length = w.length) :
    StackRuns (replay target) (4*w.length+1) (labels .scan, data++suffix) (installStacks ports base (bank w saved out))
      (labels .restore, suffix) (installStacks ports base (bank [] (w.reverse++saved) (data.reverse++out))) := by
  induction w generalizing data saved out with
  | nil =>
    have he : data = [] := List.length_eq_zero_iff.mp len
    subst data
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.nil_append, List.reverse_nil]
    refine .cons (.pop (k := ports .width) (f := fun b => (labels (b.elim .restore .save), suffix)) ?_) ?_
    · simp [replay, rows .scan (by decide), code, Function.comp_def]
    · simp only [installStacks_at hp, bank, List.head?_nil, List.tail_nil, Option.elim_none, installStacks_update hp, set_bank]
      exact .nil ..
  | cons a w ih =>
    cases data with
    | nil => simp at len
    | cons b data =>
      have step := ih data (a::saved) (b::out) (by simpa using len)
      rw [List.length_cons, show 4*(w.length+1)+1 = ((((4*w.length+1)+1)+1)+1)+1 by omega]
      let rest := data++suffix
      change StackRuns (replay target) _ (labels .scan, b::rest) _ _ _
      refine .cons (.pop (k := ports .width) (f := fun z => (labels (z.elim .restore .save), b::rest)) ?_) ?_
      · simp [replay, rows .scan (by decide), code, Function.comp_def]
      simp only [installStacks_at hp, bank, List.head?_cons, List.tail_cons, Option.elim_some,
        installStacks_update hp, set_bank]
      refine .cons (.push (k := ports .saved) (b := a) (q' := (labels .choose, b::rest)) ?_) ?_
      · simp [replay, rows (.save a) (by simp), code]
      simp only [installStacks_at hp, bank, installStacks_update hp, set_bank]
      refine .cons (.goto (q' := (labels (.write b), rest)) ?_) ?_
      · cases b <;> simp [replay, rows .choose (by decide), code]
      refine .cons (.push (k := ports .out) (b := b) (q' := (labels .scan, rest)) ?_) ?_
      · simp [replay, rows (.write b) (by simp), code]
      simp only [installStacks_at hp, bank, installStacks_update hp, set_bank, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact step

/-- The real choice tape spells the old word in reverse push order. The template word is
restored and exactly those bits are consumed before the caller regains control. -/
theorem replay_runs (target : StackCode K Q) (ports : Port → K) (hp : Function.Injective ports)
    (labels : State → Q) (base : Stacks K) (rows : ∀ q, q ≠ .done → target (labels q) = (code q).rename ports labels)
    (w value suffix : List Bool) (len : value.length = w.length) :
    StackRuns (replay target) (6*w.length+2) (labels .scan, value.reverse++suffix)
      (installStacks ports base (bank w [] [])) (labels .done, suffix)
      (installStacks ports base (bank w [] value)) := by
  have start := collect target ports hp labels base rows w value.reverse [] [] suffix (by simpa using len)
  have restore := (restore_run [] w.reverse value).lift ports hp labels base
    (fun q h => rows q (fun e => by subst q; contradiction))
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at start restore
  have h := start.trans (replay_segment restore suffix)
  simpa only [show 4*w.length+1+(2*w.length+1) = 6*w.length+2 by omega] using h

end TeamGuessWord

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamContractionReplayRun
section
/-! # Exact terminal witnesses for a deterministic replay table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Replay

open VPVNP.RAMTape

variable {K Q : Type*} [DecidableEq K]

theorem step_unique {C : StackCode K Q} {q s q₁ s₁ q₂ s₂}
    (h₁ : StackStep C q s q₁ s₁) (h₂ : StackStep C q s q₂ s₂) : q₁ = q₂ ∧ s₁ = s₂ := by
  cases h₁ <;> cases h₂ <;> simp_all

/-- Two replay runs from the same tape contents to actual halting instructions have
identical elapsed time, terminal control (including the unread choice suffix), and stacks. -/
theorem terminal_unique {C : StackCode K Q} {q s q₁ s₁ q₂ s₂ m n a b}
    (r₁ : StackRuns C m q s q₁ s₁) (r₂ : StackRuns C n q s q₂ s₂)
    (h₁ : C q₁ = .halt a) (h₂ : C q₂ = .halt b) : m = n ∧ q₁ = q₂ ∧ s₁ = s₂ := by
  induction r₁ generalizing n with
  | nil =>
    cases r₂ with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons step _ => cases step <;> simp_all
  | cons step _ ih =>
    cases r₂ with
    | nil => cases step <;> simp_all
    | cons other tail =>
      obtain ⟨rfl,rfl⟩ := step_unique step other
      obtain ⟨he,hl,hs⟩ := ih tail h₁
      exact ⟨congrArg Nat.succ he,hl,hs⟩

/-- Read an accepting terminal label of a deterministic table within its physical clock.
An unresolved choice has no deterministic witness. -/
def observe (C : StackCode K Q) (label : Q → Option Bool) : ℕ → Q → Stacks K → Option Bool
  | 0, _, _ => none
  | n+1, q, s => match C q with
    | .push k b next => observe C label n next (Function.update s k (b :: s k))
    | .pop k f => observe C label n (f (s k).head?) (Function.update s k (s k).tail)
    | .goto next => observe C label n next s
    | .choose .. => none
    | .halt a => if a then label q else none

private theorem observe_runs {C : StackCode K Q} {m q s q' s'} (r : StackRuns C m q s q' s')
    (label : Q → Option Bool) (t : ℕ) : observe C label (t+m) q s = observe C label t q' s' := by
  induction r with
  | nil => rfl
  | cons step _ ih => cases step <;> simp_all [observe]

/-- A nonzero observation requires an actual deterministic run to an accepting halt.
The halt itself consumes one clock tick. -/
theorem observe_iff (C : StackCode K Q) (label : Q → Option Bool) (t : ℕ) (q : Q) (s : Stacks K) (z : Bool) :
    observe C label t q s = some z ↔
      ∃ k < t, ∃ u out, StackRuns C k q s u out ∧ C u = .halt true ∧ label u = some z := by
  constructor
  · induction t generalizing q s with
    | zero => simp [observe]
    | succ t ih =>
      intro h
      have extend {u next} (step : StackStep C q s u next) (val : observe C label t u next = some z) :
          ∃ k < t+1, ∃ v out, StackRuns C k q s v out ∧ C v = .halt true ∧ label v = some z := by
        obtain ⟨k,hk,v,out,run,halt,hlabel⟩ := ih u next val
        exact ⟨k+1,by omega,v,out,.cons step run,halt,hlabel⟩
      cases hc : C q with
      | push i b u => exact extend (.push hc) (by simpa [observe,hc] using h)
      | pop i f => exact extend (.pop hc) (by simpa [observe,hc] using h)
      | goto u => exact extend (.goto hc) (by simpa [observe,hc] using h)
      | choose low high => simp [observe,hc] at h
      | halt a =>
        cases a
        · simp [observe,hc] at h
        · exact ⟨0,Nat.zero_lt_succ _,q,s,.nil ..,hc,by simpa [observe,hc] using h⟩
  · rintro ⟨k,hk,u,out,run,halt,hlabel⟩
    have he : t = (t-(k+1)+1)+k := by omega
    rw [he,observe_runs run,observe,halt]
    exact hlabel

end TeamContraction.Replay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputLayout
section
/-! # Staging a full processor literal and its routing fields

Both cut lengths fit in `⌈log₂(n+1)⌉` bits at processor length `n`. The parser recovers
the complete prescribed memory segment, including its own program prefix and both length
fields. A following finite table emits exactly two canonical physical slots for each input
bit. Its named-port embedding retains all private parser state and the independent interior
routing bytes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput

open VPVNP BurstRAM RAMTape RAMSerialization

/-- Public lengths occupy a fixed compact binary width determined by the processor input length. -/
def digits (n m : ℕ) : List Bool :=
  BurstRAM.wordBits (Fin.ofNat (2^(Nat.clog 2 (n+1))) m)

theorem digits_value {n m : ℕ} (hm : m ≤ n) : TapeWord.value (digits n m) = m := by
  simp only [digits, TapeWord.value_wordBits, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt ((Nat.lt_succ_of_le hm).trans_le (Nat.le_pow_clog (by decide) _))

/-- Bit count including both delimiters in the pinned compact length fields. -/
theorem length_parameters (n m i : ℕ) :
    (parameters (digits n m) (digits n i)).length = 4*Nat.clog 2 (n+1)+2 := by
  simp [parameters, digits, Evaluator.InputBank.length_fieldBits]
  omega

/-- The complete length-`n` tape, with a literal of length `t₀`, free residual literal
bits, exterior and pin data, routing input and canonical trailing zeros. -/
theorem run_layout (p : UniversalMachine.Program) (n t₀ : ℕ)
    (free pins routing : List Bool) (exterior : List (List Bool))
    (hf : (UniversalMachine.programPrefix p).length + 4*Nat.clog 2 (n+1)+2+free.length = t₀)
    (hsize : t₀+exterior.flatten.length+pins.length+routing.length ≤ n) :
    let m := t₀+exterior.flatten.length+pins.length
    let publicBits := parameters (digits n m) (digits n routing.length)
    let literal := UniversalMachine.programPrefix p ++ publicBits ++ free
    let data := inputData literal exterior pins
    let padding := List.replicate (n-(m+routing.length)) false
    let raw := data ++ routing ++ padding
    raw.length = n ∧ literal.length = t₀ ∧ ∃ t ≤ 46*n+19,
      program.Runs t (initial raw)
        (loaded (UniversalMachine.programPrefix p) (free ++ exterior.flatten ++ pins ++ routing ++ padding) data routing) := by
  intro m publicBits literal data pad raw
  have hl : literal.length = t₀ := by simpa [literal, publicBits, length_parameters, Nat.add_assoc] using hf
  have hd : data.length = m := by simp [data, inputData, hl, m, Nat.add_assoc]
  have hr : raw.length = n := by simp only [raw, List.length_append, hd, pad, List.length_replicate]; omega
  have hm : TapeWord.value (digits n m) = data.length := (digits_value (by dsimp [m]; omega)).trans hd.symm
  have hi := digits_value (show routing.length ≤ n by omega)
  obtain ⟨t, ht, htape⟩ := runs (UniversalMachine.tableBits p) (digits n m) (digits n routing.length)
    free pins routing exterior (n-(m+routing.length)) hm hi
  have htab : (UniversalMachine.tableBits p).length ≤ n := by
    have hh : (UniversalMachine.tableBits p).length ≤ (UniversalMachine.programPrefix p).length := by
      simp [UniversalMachine.programPrefix]
    omega
  have hbits : Nat.clog 2 (n+1) ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n))
  change t ≤ 5*raw.length + 10*(UniversalMachine.tableBits p).length + 12*(data.length+routing.length) +
    9*((digits n m).length+(digits n routing.length).length) + 2*(n-(m+routing.length)) + 19 at ht
  simp only [digits, length_wordBits, hr, hd] at ht
  exact ⟨hr, hl, t, by dsimp [m] at *; omega, htape⟩

/-- Processor ports for the input parser and the physical record emitter. -/
abbrev InitPort := Port ⊕ TeamTapeInputEmit.Port

/-- The emitter consumes the actual extracted header. Its other ports hold the staged
address cursor and the growing physical sorting buffer. -/
def emitPort : TeamTapeInputEmit.Port → InitPort
  | .bits => .inl (.cut .header)
  | k => .inr k

theorem emitPort_inj : Function.Injective emitPort := by
  intro i j h
  cases i <;> cases j <;> simp_all [emitPort]

/-- The joined fixed input splitter and initialization-pair emitter. -/
def parserAndEmitter : FiniteRoutine InitPort :=
  (program.onPorts Sum.inl).followedBy (TeamTapeInputEmit.program.onPorts emitPort)

/-- A staged record buffer and cursor suffice on entry; the emitter's bit port is wired
directly to the output of the parser. Each initialization record is then appended and
the interior routing stack is kept bit for bit. -/
theorem initialize_runs {w H a : ℕ} (hw : 2 ≤ w) (p : UniversalMachine.Program) (n t₀ : ℕ)
    (free pins routing : List Bool) (exterior : List (List Bool))
    (hf : (UniversalMachine.programPrefix p).length + 4*Nat.clog 2 (n+1)+2+free.length = t₀)
    (hsize : t₀+exterior.flatten.length+pins.length+routing.length ≤ n)
    (s : Stacks TeamTapeInputEmit.Port) (rs : List (WordRecord w))
    (ready : TeamTapeInputEmit.Ready hw H a [] rs s) :
    let m := t₀+exterior.flatten.length+pins.length
    let publicBits := parameters (digits n m) (digits n routing.length)
    let literal := UniversalMachine.programPrefix p ++ publicBits ++ free
    let data := inputData literal exterior pins
    let padding := List.replicate (n-(m+routing.length)) false
    let raw := data ++ routing ++ padding
    2*(a+data.length) ≤ 2^w → rs.length+2*data.length ≤ 4*H →
      ∃ t out, t ≤ 46*n+19 + TeamTapeInputEmit.budget w data.length ∧
        parserAndEmitter.Runs t (Sum.elim (initial raw) s) out ∧
        TeamTapeInputEmit.Ready hw H (a+data.length) []
          (rs ++ TeamTapeInputEmit.records w a data) (out ∘ emitPort) ∧
        out (.inl (.cut .incident)) = routing := by
  intro m publicBits literal data pad raw fits cap
  obtain ⟨_, _, t, ht, hr⟩ := run_layout p n t₀ free pins routing exterior hf hsize
  let u := loaded (UniversalMachine.programPrefix p) (free ++ exterior.flatten ++ pins ++ routing ++ pad) data routing
  let mid : Stacks InitPort := Sum.elim u s
  have parse : (program.onPorts Sum.inl).Runs t (Sum.elim (initial raw) s) mid := by
    apply program.runs_onPorts_framed Sum.inl_injective hr
    · exact fun _ => rfl
    · exact fun _ => rfl
    · rintro (k | k) hk
      · exact (hk k rfl).elim
      · rfl
  have r : TeamTapeInputEmit.Ready hw H a data rs (mid ∘ emitPort) :=
    ⟨rfl, ready.cursor, ready.buffer, ready.fields⟩
  obtain ⟨k, v, hk, hrun, hout⟩ := TeamTapeInputEmit.runs r fits cap
  let out := installStacks emitPort mid v
  have hstart : installStacks emitPort mid (mid ∘ emitPort) = mid :=
    installStacks_eq emitPort_inj mid _ (fun _ => rfl)
  have emit := TeamTapeInputEmit.program.runs_onPorts emitPort_inj mid hrun
  rw [hstart] at emit
  have he : out ∘ emitPort = v := funext fun k => installStacks_at emitPort_inj mid v k
  exact ⟨_, out, Nat.add_le_add ht hk, parse.followedBy emit, he ▸ hout,
    installStacks_outside mid v (fun k => by cases k <;> simp [emitPort])⟩

end TeamTapeInput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputEntry
section
/-! # From the processor tape alone to its initialized record buffer

In the pinned literal, the public starting address follows the two cut lengths. It is
a padded binary word of width `w`. The public buffer capacity follows as a compact
binary field. This single instruction table starts on the raw tape with empty workspace,
decodes the four public fields, prepares the cursor and buffer, and emits the physical
pairs from the entire RAM initialization segment. The interior routing bytes survive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput.Entry

open VPVNP BurstRAM RAMTape RAMSerialization TeamTapeInputEmit.Setup

/-- Parser workspace, public staging parameters and physical record buffer. -/
abbrev Port := TeamTapeInput.Port ⊕ TeamTapeInputEmit.Setup.Port

abbrev peekPort : Port := .inl (.peek .input)
abbrev dataPort : Port := .inl (.cut .header)
abbrev incidentPort : Port := .inl (.cut .incident)

/-- The emitter consumes the extracted initialization segment directly from the parser. -/
def setupPort : TeamTapeInputEmit.Setup.Port → Port
  | .emit .bits => dataPort
  | p => .inr p

private theorem setup_injective : Function.Injective setupPort := by
  intro i j h
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
    first | cases i <;> cases j <;> simp_all [setupPort] | cases i <;> simp_all [setupPort] |
      cases j <;> simp_all [setupPort] | simp_all [setupPort]

def taggedPorts (dst : Port) : Option Unit → Port
  | none => peekPort
  | some _ => dst

def tagged (dst : Port) : FiniteRoutine Port :=
  (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).onPorts (taggedPorts dst)

private theorem tagged_runs (dst : Port) (hd : dst ≠ peekPort) (s : Stacks Port) (bs tail : List Bool)
    (hin : s peekPort = Evaluator.InputBank.fieldBits bs ++ tail) (hs : s dst = []) :
    (tagged dst).Runs (3*bs.length+1) s (Function.update (Function.update s peekPort tail) dst bs) := by
  have inj : Function.Injective (taggedPorts dst) := by
    rintro (_ | ⟨⟩) (_ | ⟨⟩) h <;> simp_all [taggedPorts]
  apply (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).runs_onPorts_framed inj
    (Evaluator.InputBank.readField_runs () bs tail (fun _ => []))
  · rintro (_ | ⟨⟩) <;> assumption
  · rintro (_ | ⟨⟩) <;> simp [taggedPorts, Evaluator.InputBank.frame, hd.symm]
  · intro p hp
    have h₁ : p ≠ peekPort := fun e => hp none e.symm
    have h₂ : p ≠ dst := fun e => hp (some ()) e.symm
    simp [h₁, h₂]

def decodePorts : AffinePin.Index.Port → Port
  | .bits => .inl .bits
  | .high => .inl .high
  | .index => .inr .bucket
  | .tmp => .inl .scratch

/-- Parse both public staging fields, expanding the bucket capacity to a unary tally. -/
def readSetup : FiniteRoutine Port :=
  ((tagged (.inr .start)).followedBy (tagged (.inl .bits))).followedBy
    (AffinePin.Index.decode.onPorts decodePorts)

/-- Public staging fields as they appear in the literal, before any variable literal bits. -/
def setupBits (w n a H : ℕ) : List Bool :=
  Evaluator.InputBank.fieldBits (BurstRAM.wordBits (TeamTapeInputEmit.word w a)) ++
    Evaluator.InputBank.fieldBits (TeamTapeInput.digits n H)

/-- The full deterministic public-input and initialization procedure. -/
def program : FiniteRoutine Port :=
  ((TeamTapeInput.program.onPorts Sum.inl).followedBy readSetup).followedBy
    ((TeamTapeInputEmit.Setup.setup.onPorts setupPort).followedBy
      (TeamTapeInputEmit.program.onPorts (setupPort ∘ TeamTapeInputEmit.Setup.Port.emit)))

private theorem readSetup_runs (w n a H : ℕ) (hH : H ≤ n)
    (tail : List Bool) (s : Stacks Port) (hin : s peekPort = setupBits w n a H ++ tail)
    (hs : s (.inr .start) = []) (hb : s (.inl .bits) = []) (hh : s (.inl .high) = [])
    (ht : s (.inl .scratch) = []) (hc : s (.inr .bucket) = []) :
    let u := Function.update (Function.update (Function.update s peekPort tail)
      (.inr .start) (BurstRAM.wordBits (TeamTapeInputEmit.word w a))) (.inr .bucket) (List.replicate H true)
    ∃ t ≤ 3*w + 9*Nat.clog 2 (n+1) + 7*H+4, readSetup.Runs t s u := by
  intro u
  let addr := BurstRAM.wordBits (TeamTapeInputEmit.word w a)
  let bs := TeamTapeInput.digits n H
  let m := Function.update (Function.update s peekPort (Evaluator.InputBank.fieldBits bs ++ tail)) (.inr .start) addr
  let z := Function.update (Function.update m peekPort tail) (.inl .bits) bs
  have first := tagged_runs (.inr .start) (by decide) s addr (Evaluator.InputBank.fieldBits bs ++ tail)
    (by simpa [setupBits, addr, bs, List.append_assoc] using hin) hs
  have second := tagged_runs (.inl .bits) (by decide) m bs tail rfl (by simpa [m] using hb)
  obtain ⟨t, htime, dec⟩ := AffinePin.Index.decode_runs bs
  have hv : TapeWord.value bs = H := TeamTapeInput.digits_value hH
  rw [hv] at dec htime
  have run : (AffinePin.Index.decode.onPorts decodePorts).Runs t z u := by
    apply AffinePin.Index.decode.runs_onPorts_framed (by decide : Function.Injective decodePorts) dec
    · intro i; cases i <;> simp [z, m, decodePorts, AffinePin.Index.bank, hh, hc, ht]
    · intro i; cases i <;> simp [u, decodePorts, AffinePin.Index.bank, hb, hh, ht]
    · intro k hk
      have kb : k ≠ .inl .bits := fun e => hk .bits e.symm
      have kc : k ≠ .inr .bucket := fun e => hk .index e.symm
      by_cases kp : k = peekPort <;> by_cases ka : k = .inr .start <;>
        simp_all [z, m, u, addr]
  refine ⟨_, ?_, (first.followedBy second).followedBy run⟩
  simp only [addr, bs, TeamTapeInput.digits, length_wordBits] at htime ⊢
  omega

/-- Exact physical startup from the raw tape, with no preloaded cursor, buffer or width.
The caller can now append its ordinary/burst probe records and subsequently close and sort
the same buffer. The retained routing bits are independently available to that caller. -/
theorem runs {w : ℕ} (hw : 2 ≤ w) (p : UniversalMachine.Program) (n t₀ a H : ℕ)
    (free pins routing : List Bool) (exterior : List (List Bool)) (hH : H ≤ n)
    (hf : (UniversalMachine.programPrefix p).length + 4*Nat.clog 2 (n+1)+2 +
      (setupBits w n a H ++ free).length = t₀)
    (hsize : t₀+exterior.flatten.length+pins.length+routing.length ≤ n) :
    let m := t₀+exterior.flatten.length+pins.length
    let pub := TeamTapeInput.parameters (TeamTapeInput.digits n m) (TeamTapeInput.digits n routing.length)
    let literal := UniversalMachine.programPrefix p ++ pub ++ (setupBits w n a H ++ free)
    let data := TeamTapeInput.inputData literal exterior pins
    let pad := List.replicate (n-(m+routing.length)) false
    let raw := data ++ routing ++ pad
    2*(a+data.length) ≤ 2^w → 2*data.length ≤ 4*H →
    ∃ t out, t ≤ 46*n+19 + (3*w + 9*Nat.clog 2 (n+1) + 7*H+4) +
        (10*w+20*H+13 + TeamTapeInputEmit.budget w data.length) ∧
      program.Runs t (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) out ∧
      TeamTapeInputEmit.Ready hw H (a+data.length) [] (TeamTapeInputEmit.records w a data)
        (out ∘ setupPort ∘ TeamTapeInputEmit.Setup.Port.emit) ∧ out incidentPort = routing ∧
      out (.inr .start) = BurstRAM.wordBits (TeamTapeInputEmit.word w a) ∧
      out peekPort = free ++ exterior.flatten ++ pins ++ routing ++ pad ∧
      out (.inl .bits) = [] ∧ out (.inl .high) = [] ∧ out (.inl .scratch) = [] ∧
      out (.inr .bucket) = List.replicate H true := by
  intro m pub lit data pad raw fits cap
  let tail := free ++ exterior.flatten ++ pins ++ routing ++ pad
  let parsed := TeamTapeInput.loaded (UniversalMachine.programPrefix p) (setupBits w n a H ++ tail) data routing
  let s : Stacks Port := Sum.elim parsed (fun _ => [])
  obtain ⟨_, _, t, htime, run⟩ := TeamTapeInput.run_layout p n t₀ (setupBits w n a H ++ free)
    pins routing exterior hf hsize
  have parse : (TeamTapeInput.program.onPorts Sum.inl).Runs t
      (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) s := by
    apply TeamTapeInput.program.runs_onPorts_framed Sum.inl_injective run
    · exact fun _ => rfl
    · intro k; cases k <;> first | rfl | (rename_i p'; cases p' <;> simp [s, parsed, TeamTapeInput.loaded, tail, data, lit, pub, m, pad, List.append_assoc])
    · rintro (k | k) hk
      · exact (hk k rfl).elim
      · rfl
  obtain ⟨t', ht', read⟩ := readSetup_runs w n a H hH tail s rfl rfl rfl rfl rfl rfl
  let u := Function.update (Function.update (Function.update s peekPort tail) (.inr .start)
    (BurstRAM.wordBits (TeamTapeInputEmit.word w a))) (.inr .bucket) (List.replicate H true)
  have su : u ∘ setupPort = TeamTapeInputEmit.Setup.input w H a data := by
    funext i
    rcases i with _ | _ | k <;> first | rfl | (cases k <;> rfl)
  let v := installStacks setupPort u (TeamTapeInputEmit.Setup.prepared w H a data)
  have setup := TeamTapeInputEmit.Setup.setup.runs_onPorts setup_injective u (TeamTapeInputEmit.Setup.setup_runs w H a data)
  rw [← su, installStacks_eq setup_injective u (u ∘ setupPort) (fun _ => rfl)] at setup
  let small := setupPort ∘ TeamTapeInputEmit.Setup.Port.emit
  have sv : v ∘ small = TeamTapeInputEmit.Setup.prepared w H a data ∘ TeamTapeInputEmit.Setup.Port.emit :=
    funext fun i => installStacks_at setup_injective u _ _
  have ready : TeamTapeInputEmit.Ready hw H a data [] (v ∘ small) := sv.symm ▸ TeamTapeInputEmit.Setup.ready hw H a data
  obtain ⟨k, smallOut, hk, hr, hfinal⟩ := TeamTapeInputEmit.runs ready fits (by simpa using cap)
  let out := installStacks small v smallOut
  have inj : Function.Injective small := setup_injective.comp (fun _ _ => TeamTapeInputEmit.Setup.Port.emit.inj)
  have emit := TeamTapeInputEmit.program.runs_onPorts inj v hr
  rw [installStacks_eq inj v (v ∘ small) (fun _ => rfl)] at emit
  have he : out ∘ small = smallOut := funext fun i => installStacks_at inj v smallOut i
  have outside : ∀ i, setupPort i ≠ incidentPort := by
    rintro (_ | _ | k)
    · simp [setupPort]
    · simp [setupPort]
    · cases k <;> simp [setupPort, incidentPort, dataPort]
  have hx : out incidentPort = routing := (installStacks_outside v smallOut (fun i => outside (.emit i))).trans
    (installStacks_outside u _ outside)
  have preserved (i : TeamTapeInput.Port) (hi : i ≠ .cut .header) : out (.inl i) = u (.inl i) := by
    have h : ∀ j, setupPort j ≠ .inl i := by
      rintro (_ | _ | j)
      · simp [setupPort]
      · simp [setupPort]
      · cases j <;> simp [setupPort, dataPort, hi.symm]
    exact (installStacks_outside v smallOut (fun j => h (.emit j))).trans (installStacks_outside u _ h)
  have hs : out (.inr .start) = BurstRAM.wordBits (TeamTapeInputEmit.word w a) :=
    (installStacks_outside v smallOut (fun j => by cases j <;> simp [small, setupPort])).trans
      (installStacks_at setup_injective u _ .start)
  have hb : out (.inr .bucket) = List.replicate H true :=
    (installStacks_outside v smallOut (fun j => by cases j <;> simp [small, setupPort])).trans
      (installStacks_at setup_injective u _ .bucket)
  exact ⟨_, out, Nat.add_le_add (Nat.add_le_add htime ht') (Nat.add_le_add_left hk _),
    (parse.followedBy read).followedBy (setup.followedBy emit), by change TeamTapeInputEmit.Ready _ _ _ _ _ (out ∘ small); rw [he]; simpa only [List.nil_append] using hfinal, hx, hs,
    preserved (.peek .input) (by decide), preserved .bits (by decide),
    preserved .high (by decide), preserved .scratch (by decide), hb⟩

end TeamTapeInput.Entry

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0273
section


-- SOURCE OAI.Computability.VPVNP.OracleTallyCircuit
section
/-!
# Boolean circuit checking row counts

The coefficient oracle of §8.1 counts the selected terminal and production events.
Each event flag may increment the counts of any fixed set of rows. At each stage this
circuit maintains one bit for every row and every count from zero through the number
of flags. Its final layer compares those bits with the supplied one-hot target table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace OracleTally

open VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

/-- Flag wires followed by the row and count coordinates of the one-hot table. -/
abbrev Input (Rows : Type*) (k : ℕ) := Fin k ⊕ Rows × Fin (k + 1)

variable {Rows : Type*} {k : ℕ}

/-- Number of selected flags that are set in this row. -/
def rowCount (selected : Rows → Fin k → Bool) (x : Fin k → Bool) (r : Rows) : ℕ :=
  ∑ i, if selected r i && x i then 1 else 0

/-- The target marks exactly the attained count in each row. -/
def RowCountsOK (selected : Rows → Fin k → Bool) (x : Fin k → Bool)
    (target : Rows → Fin (k+1) → Bool) : Prop :=
  ∀ r j, target r j = decide (rowCount selected x r = j.val)

theorem rowCount_le (selected : Rows → Fin k → Bool) (x : Fin k → Bool) (r : Rows) :
    rowCount selected x r ≤ k := by
  calc
    rowCount selected x r ≤ ∑ _ : Fin k, 1 := by
      unfold rowCount
      apply Finset.sum_le_sum
      intro i _
      split <;> decide
    _ = k := by simp

/-- An all-zero target row for a count greater than `k` is rejected as well. -/
theorem rowCountsOK_oneHot_iff (selected : Rows → Fin k → Bool) (x : Fin k → Bool)
    (wanted : Rows → ℕ) :
    RowCountsOK selected x (fun r j ↦ decide (wanted r = j.val)) ↔
      ∀ r, rowCount selected x r = wanted r := by
  constructor
  · intro h r
    let j : Fin (k+1) := ⟨rowCount selected x r, Nat.lt_succ_of_le (rowCount_le _ _ _)⟩
    have hj := h r j
    simpa [j, eq_comm] using hj
  · intro h r j
    rw [h]

private def prefixCount (selected : Rows → Fin k → Bool) (x : Fin k → Bool)
    (r : Rows) (t : ℕ) : ℕ :=
  ∑ a ∈ Finset.range t, if h : a < k then
    (if selected r ⟨a,h⟩ && x ⟨a,h⟩ then 1 else 0) else 0

private theorem prefixCount_full (selected : Rows → Fin k → Bool) (x : Fin k → Bool)
    (r : Rows) : prefixCount selected x r k = rowCount selected x r :=
  (Finset.sum_fin_eq_sum_range (fun i ↦ if selected r i && x i then 1 else 0)).symm

def initialExpr : Input Rows k → Expr (Input Rows k)
  | .inl i => .input (.inl i)
  | .inr (_, j) => .const (decide (0 = j.val))

def previousExpr (r : Rows) (j : Fin (k+1)) : Expr (Input Rows k) :=
  if j.val = 0 then .const false
  else .input (.inr (r, ⟨j.val - 1, by have := j.isLt; omega⟩))

def layerExpr (selected : Rows → Fin k → Bool) (t : ℕ) :
    Input Rows k → Expr (Input Rows k)
  | .inl i => .input (.inl i)
  | .inr (r, j) =>
    if ht : t < k then
      if selected r ⟨t, ht⟩ then
        Expr.mux (.input (.inl ⟨t, ht⟩)) (previousExpr r j) (.input (.inr (r, j)))
      else .input (.inr (r, j))
    else .input (.inr (r, j))

variable [Fintype Rows]

noncomputable def scan (selected : Rows → Fin k → Bool) (t : ℕ) :
    Frame (Input Rows k) (Input Rows k) :=
  ((Frame.initial id).step initialExpr).steps (layerExpr selected) t

private theorem scan_eval (selected : Rows → Fin k → Bool) (x : Input Rows k → Bool) (t : ℕ) :
    (∀ i, (scan selected t).eval x (.inl i) = x (.inl i)) ∧
    (∀ r j, (scan selected t).eval x (.inr (r,j)) =
      decide (prefixCount selected (x ∘ Sum.inl) r t = j.val)) := by
  induction t with
  | zero =>
    constructor <;> intros <;> simp [scan, initialExpr, Expr.eval, prefixCount]
  | succ t ih =>
    have hs : scan selected (t+1) = (scan selected t).step (layerExpr selected t) := rfl
    constructor
    · intro i
      simpa [hs, layerExpr, Expr.eval] using ih.1 i
    · intro r j
      rw [hs, Frame.step_eval]
      have hc : prefixCount selected (x ∘ Sum.inl) r (t+1) =
          prefixCount selected (x ∘ Sum.inl) r t +
          (if ht : t < k then (if selected r ⟨t,ht⟩ && x (.inl ⟨t,ht⟩) then 1 else 0)
            else 0) := Finset.sum_range_succ _ _
      rw [hc]
      by_cases ht : t < k
      · cases hr : selected r ⟨t, ht⟩ <;> cases hx : x (.inl ⟨t,ht⟩) <;>
          simp [layerExpr, ht, hr, hx, ih.1, ih.2, Expr.eval]
        by_cases hj : j.val = 0
        · simp [previousExpr, hj, Expr.eval]
        · simp only [previousExpr, ite_eq_right hj, Expr.eval, ih.2]
          apply Bool.eq_iff_iff.mpr
          simp
          omega
      · simp [layerExpr, ht, Expr.eval, ih.2]

/-- The completed table of attained counts, before checking the supplied target. -/
noncomputable def counters (selected : Rows → Fin k → Bool) :
    Frame (Input Rows k) (Rows × Fin (k+1)) :=
  (scan selected k).select Sum.inr

theorem counters_eval (selected : Rows → Fin k → Bool) (input : Input Rows k → Bool)
    (r : Rows) (j : Fin (k+1)) :
    (counters selected).eval input (r,j) = decide (rowCount selected (input ∘ Sum.inl) r = j.val) := by
  simp only [counters, Frame.select_eval, (scan_eval selected input k).2, prefixCount_full]

def mismatch (a : Rows × Fin (k+1)) : Expr (Input Rows k ⊕ Input Rows k) :=
  let target := Expr.input (.inl (.inr a))
  let attained := Expr.input (.inr (.inr a))
  Expr.mux target (.not attained) attained

omit [Fintype Rows] in
private theorem mismatch_eval (v : Input Rows k ⊕ Input Rows k → Bool) (a : Rows × Fin (k+1)) :
    (mismatch a).eval v = true ↔ v (.inl (.inr a)) ≠ v (.inr (.inr a)) := by
  cases ht : v (.inl (.inr a)) <;> cases hc : v (.inr (.inr a)) <;>
    simp [mismatch, Expr.eval, ht, hc]

noncomputable def outputExpr (_ : Unit) : Expr (Input Rows k ⊕ Input Rows k) :=
  .not (Expr.disjoin (Finset.univ.toList.map mismatch))

/-- Finished network over both the flag bits and the queried target table. -/
noncomputable def frame (selected : Rows → Fin k → Bool) : Frame (Input Rows k) Unit :=
  (scan selected k).withInput.step outputExpr

/-- The output rejects every differing entry, including extra marks in a target row. -/
theorem frame_eval_iff (selected : Rows → Fin k → Bool) (x : Fin k → Bool)
    (target : Rows → Fin (k+1) → Bool) :
    (frame selected).eval (Sum.elim x (Function.uncurry target)) () = true ↔
      RowCountsOK selected x target := by
  simp only [frame, Frame.step_eval, outputExpr, Expr.eval, Bool.not_eq_true']
  rw [Bool.eq_false_iff]
  simp only [ne_eq, Expr.eval_disjoin_true,  List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    exists_exists_eq_and, mismatch_eval, not_exists, not_not, Frame.withInput_eval_inl,
    Frame.withInput_eval_inr, Sum.elim_inr]
  simp only [Prod.forall, (scan_eval selected _ k).2, prefixCount_full]
  rfl

/-- Deterministic transcript verifier for the row counts. -/
noncomputable def verifier (selected : Rows → Fin k → Bool) :=
  (frame selected).circuit ()

theorem verifier_eval_iff (selected : Rows → Fin k → Bool) (x : Fin k → Bool)
    (target : Rows → Fin (k+1) → Bool) :
    (verifier selected).eval (Sum.elim x (Function.uncurry target)) = true ↔
      RowCountsOK selected x target := by
  rw [verifier, Frame.circuit_eval, frame_eval_iff]

omit [Fintype Rows] in
private theorem layerExpr_size (selected : Rows → Fin k → Bool) (t : ℕ) (i : Input Rows k) :
    (layerExpr selected t i).size ≤ 8 := by
  rcases i with i | ⟨r,j⟩
  · change 1 ≤ 8
    decide
  · by_cases ht : t < k
    · cases hr : selected r ⟨t,ht⟩ <;> by_cases hj : j.val = 0 <;>
        simp [layerExpr, ht, hr, hj, Expr.mux, Expr.size, previousExpr]
    · simp [layerExpr, ht, Expr.size]

private theorem outputExpr_size (u : Unit) :
    (outputExpr (Rows := Rows) (k := k) u).size ≤ Fintype.card Rows * (k+1) * 10 + 2 := by
  have hs := Expr.size_disjoin_le (Finset.univ.toList.map (mismatch (Rows := Rows) (k := k))) 9
    (fun e he ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.mp he; rfl)
  simp only [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] at hs
  exact Nat.add_le_add_right hs 1

/-- One constant-size local expression per live wire at every clock tick, followed by
one constant-size mismatch check per table entry and a disjunction. -/
theorem frame_size_le (selected : Rows → Fin k → Bool) :
    (frame selected).size ≤
      (k + Fintype.card Rows * (k+1)) + k * ((k + Fintype.card Rows * (k+1)) * 8) +
        (Fintype.card Rows * (k+1) * 10 + 2) := by
  let first : Frame (Input Rows k) (Input Rows k) := (Frame.initial id).step initialExpr
  have hi : first.size ≤ Fintype.card (Input Rows k) := by
    have h := Frame.step_size_le (Frame.initial id) (initialExpr (Rows := Rows) (k := k)) 1
      (by rintro (i | ⟨r,j⟩) <;> rfl)
    simpa [first] using h
  have hs := Frame.steps_size_le first (layerExpr selected) k 8 (fun t _ i ↦ layerExpr_size _ t i)
  have hf := Frame.step_size_le (scan selected k).withInput outputExpr
    (Fintype.card Rows * (k+1) * 10 + 2) outputExpr_size
  simp only [Frame.withInput_size, Fintype.card_unit, one_mul] at hf
  change (frame selected).size ≤ (first.steps (layerExpr selected) k).size + _ at hf
  simp only [Input, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hi hs
  omega

/-- Size bound in the AND/NOT gate model used by the transcript verifier. -/
theorem verifier_size_le (selected : Rows → Fin k → Bool) :
    (frame selected).circuitSize () ≤ 4 *
      ((k + Fintype.card Rows * (k+1)) + k * ((k + Fintype.card Rows * (k+1)) * 8) +
        (Fintype.card Rows * (k+1) * 10 + 2)) :=
  ((frame selected).circuitSize_le ()).trans (Nat.mul_le_mul_left _ (frame_size_le selected))

end OracleTally

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseOracleCircuit
section
/-!
# A polynomial-size Boolean checker for coefficient queries

The query contains the input word and a fixed-width binary exponent at each
label address. Guess bits select events. Static advice supplies the incidence
clauses and the terminal and label tags of each event. The circuit accepts
exactly those flags whose leaf and production tallies match the query.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseOracle

open ParseGrammar VerifierNetwork HardnessCNF
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size)
open scoped Classical

variable {m D k L W : ℕ} {H : Type} [Fintype H]
/-- A paired input variable indexed by a word position and one of its two Boolean values. -/
abbrev Var (m : ℕ) := Fin m × Bool
/-- A terminal or binary production label for the grammar on the paired input variables through
degree `D`. -/
abbrev Label (m D : ℕ) (H : Type) := GrammarLabel (Var m) H D
/-- A tally row indexed by either a paired input variable or a grammar production label. -/
abbrev Row (m D : ℕ) (H : Type) := Var m ⊕ Label m D H
/-- The checker input addresses for the public word and packed label exponents, followed by a
separate address space for the guessed event flags. -/
abbrev Input (m L W k : ℕ) := Fin (m + L * W) ⊕ Fin k

/-- Public query layout, with the word first and little-endian label exponents next. -/
def query (x : Fin m → Bool) (z : Fin L → ℕ) (W : ℕ) : Fin (m + L * W) → Bool :=
  Fin.append x fun j ↦ let ij := finProdFinEquiv.symm j; (z ij.1).testBit ij.2.val

/-- Test whether the candidate event at a flag address carries the terminal or production tag
counted by the given row. -/
noncomputable def mask (M : ParseOracleMetadata (Var m) H D k) :
    Row m D H → Fin k → Bool
  | .inl v, i => decide (M.terminal i = some v)
  | .inr l, i => decide (M.label i = some l)

/-- The queried count at each terminal and production. -/
noncomputable def wanted (addr : Label m D H → Fin L) (x : Fin m → Bool)
    (z : Fin L → ℕ) : Row m D H → ℕ :=
  Sum.elim (pairedExponent x) (z ∘ addr)

def targetExpr (addr : Label m D H → Fin L) (r : Row m D H) (j : Fin (k+1)) :
    Expr (Input m L W k) :=
  match r with
  | .inl (i, b) =>
    let x : Expr (Input m L W k) := .input (.inl (Fin.castAdd (L*W) i))
    let matchingBit := if b then x else .not x
    if j.val = 0 then .not matchingBit else if j.val = 1 then matchingBit else .const false
  | .inr l =>
    OracleBinaryTarget.expr (fun t : Fin W ↦ .inl (Fin.natAdd m (finProdFinEquiv (addr l, t)))) j.val

omit [Fintype H] in
private theorem target_eval (addr : Label m D H → Fin L) (x : Fin m → Bool) (z : Fin L → ℕ)
    (hz : ∀ l, z (addr l) < 2^W) (flags : Fin k → Bool) (r : Row m D H) (j : Fin (k+1)) :
    (targetExpr addr r j).eval (Sum.elim (query x z W) flags) = decide (wanted addr x z r = j.val) := by
  rcases r with ⟨i,b⟩ | l
  · cases b <;> cases hx : x i <;> by_cases h₀ : j.val = 0 <;> by_cases h₁ : j.val = 1 <;>
      simp [targetExpr, wanted, pairedExponent_apply, query, Expr.eval, hx, h₀, h₁] <;> omega
  · apply OracleBinaryTarget.expr_eval _ _ _ (hz l)
    intro i
    simp only [Sum.elim_inl, query, Fin.append_right, Equiv.symm_apply_apply]

def initExpr (addr : Label m D H → Fin L) :
    OracleTally.Input (Row m D H) k → Expr (Input m L W k)
  | .inl i => .input (.inr i)
  | .inr (r,j) => targetExpr addr r j

noncomputable def tallyInput (addr : Label m D H → Fin L) (W k : ℕ) :
    Frame (Input m L W k) (OracleTally.Input (Row m D H) k) :=
  (Frame.initial id).step (initExpr addr)

noncomputable def tallyFrame (M : ParseOracleMetadata (Var m) H D k)
    (addr : Label m D H → Fin L) (W : ℕ) : Frame (Input m L W k) Unit :=
  (OracleTally.frame (mask M)).subst (tallyInput addr W k)

def finish (M : ParseOracleMetadata (Var m) H D k) (_ : Unit) :
    Expr (Input m L W k ⊕ Unit) :=
  .and (.input (.inr ())) (OracleCNFExpr.formula (fun i ↦ .inl (.inr i)) M.clauses)

/-- The query evaluator is independent of all actual queried exponent and word values. -/
noncomputable def frame (M : ParseOracleMetadata (Var m) H D k)
    (addr : Label m D H → Fin L) (W : ℕ) : Frame (Input m L W k) Unit :=
  (tallyFrame M addr W).withInput.step (finish M)

omit [Fintype H] in
private theorem rowCount_mask (M : ParseOracleMetadata (Var m) H D k)
    (flags : Fin k → Bool) (r : Row m D H) :
    OracleTally.rowCount (mask M) flags r =
      Sum.elim (tallyFlags M.terminal flags) (tallyFlags M.label flags) r := by
  cases r <;> simp only [OracleTally.rowCount, mask, Sum.elim_inl, Sum.elim_inr,
    tallyFlags_apply, Finset.card_filter, Bool.and_eq_true, decide_eq_true_eq, and_comm]

theorem frame_eval_iff (M : ParseOracleMetadata (Var m) H D k)
    (addr : Label m D H → Fin L) (x : Fin m → Bool) (z : Fin L → ℕ) (hz : ∀ l, z (addr l) < 2^W)
    (e : Label m D H →₀ ℕ) (he : ∀ l, z (addr l) = e l) (flags : Fin k → Bool) :
    (frame M addr W).eval (Sum.elim (query x z W) flags) () = true ↔
      M.Accepts (pairedExponent x) e flags := by
  let bits := Sum.elim (query x z W) flags
  have hi : (tallyInput addr W k).eval bits =
      Sum.elim flags (Function.uncurry fun r j ↦ decide (wanted addr x z r = j.val)) := by
    funext i
    cases i with
    | inl i => simp [tallyInput, initExpr, Expr.eval, bits]
    | inr ij =>
      have hi0 : (Frame.initial (id : Input m L W k → _)).eval bits = bits :=
        funext fun _ ↦ Frame.initial_eval ..
      rw [tallyInput, Frame.step_eval, hi0]
      exact target_eval addr x z hz flags ij.1 ij.2
  change (frame M addr W).eval bits () = true ↔ _
  rw [frame, Frame.step_eval]
  simp only [finish, Expr.eval, Bool.and_eq_true, Frame.withInput_eval_inr, OracleCNFExpr.formula_eval_iff]
  have hflags : (tallyFrame M addr W).withInput.eval bits ∘ (fun i : Fin k ↦ .inl (.inr i)) = flags := by
    funext i
    simp [bits]
  rw [hflags, tallyFrame, Frame.subst_eval, hi, OracleTally.frame_eval_iff,
    OracleTally.rowCountsOK_oneHot_iff]
  simp only [rowCount_mask, wanted, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, he, ParseOracleMetadata.Accepts, DFunLike.ext_iff]
  tauto

omit [Fintype H] in
private theorem init_size_le (addr : Label m D H → Fin L) (u : OracleTally.Input (Row m D H) k) :
    (initExpr (W := W) addr u).size ≤ W*3 + 3 := by
  rcases u with i | ⟨r,j⟩
  · change 1 ≤ _; omega
  · cases r with
    | inl v =>
      rcases v with ⟨i,b⟩
      cases b <;> by_cases h₀ : j.val = 0 <;> by_cases h₁ : j.val = 1 <;>
        simp [initExpr, targetExpr, h₀, h₁, Expr.size]
    | inr l => exact (OracleBinaryTarget.expr_size_le _ _).trans (by omega)

/-- The frame size is polynomial in the static flag count, row count, exponent
word width, and length of the incidence formula. -/
theorem frame_size_le (M : ParseOracleMetadata (Var m) H D k)
    (addr : Label m D H → Fin L) (W : ℕ) :
    let r := Fintype.card (Row m D H)
    (frame M addr W).size ≤
      ((k + r*(k+1))*(W*3+3) + (k + r*(k+1)) + k*((k+r*(k+1))*8) +
        (r*(k+1)*10+2) + (3*literalCount M.clauses + 3*M.clauses.length+4)) := by
  have hinit := Frame.step_size_le (Frame.initial (id : Input m L W k → _)) (initExpr addr)
    (W*3+3) (fun u ↦ init_size_le addr u)
  have hin : Fintype.card (OracleTally.Input (Row m D H) k) =
      k + Fintype.card (Row m D H)*(k+1) := by
    change Fintype.card (Fin k ⊕ Row m D H × Fin (k+1)) = _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [Frame.initial_size, zero_add, hin] at hinit
  change (tallyInput addr W k).size ≤ _ at hinit
  have hscan := OracleTally.frame_size_le (mask M)
  have hfinish := Frame.step_size_le (tallyFrame M addr W).withInput (finish M)
    (3*literalCount M.clauses+3*M.clauses.length+4) (by
      intro i
      have h := OracleCNFExpr.formula_size_le (W := Input m L W k ⊕ Unit) (fun j ↦ .inl (.inr j)) M.clauses
      change 1 + _ + 1 ≤ _
      omega)
  simp only [Frame.withInput_size, tallyFrame, Frame.subst_size,
    Fintype.card_unit, one_mul] at hfinish
  change (frame M addr W).size ≤ _ at hfinish
  omega

/-- The circuit size is polynomial in the static flag count, row count, exponent
word width, and length of the incidence formula. -/
theorem circuitSize_le (M : ParseOracleMetadata (Var m) H D k)
    (addr : Label m D H → Fin L) (W : ℕ) :
    let r := Fintype.card (Row m D H)
    (frame M addr W).circuitSize () ≤ 4 *
      ((k + r*(k+1))*(W*3+3) + (k + r*(k+1)) + k*((k+r*(k+1))*8) +
        (r*(k+1)*10+2) + (3*literalCount M.clauses + 3*M.clauses.length+4)) :=
  ((frame M addr W).circuitSize_le ()).trans (Nat.mul_le_mul_left _ (frame_size_le M addr W))

end ParseOracle

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseOracleRun
section
/-!
# Deterministic stack execution of the grammar coefficient query

One fixed bit-stack control enumerates event flags and evaluates the advised circuit
on the word and binary histogram coordinates. The output stack contains the full
integer coefficient in little-endian binary. The supplied advice depends on the
table dimensions, root and coordinate ordering, independently of the queried values.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseOracle

open ParseGrammar UniversalCountStack RAMTape

variable {m D L W : ℕ} {H : Type} [Fintype H]
open scoped Classical

/-- The number of candidate event flags, one for each bounded event code on the paired
variables and grammar states. -/
abbrev Flags (m D : ℕ) (H : Type) [Fintype H] := Fintype.card (EventCode (Var m) H D)

/-- Circuit supplied as advice. Its ordered gate stream is independent of both
the input word and the queried monomial. -/
noncomputable def checker (d : Fin D) (h : H) (addr : Label m D H → Fin L) (W : ℕ) :=
  (frame (parseOracleMetadata (Var m) H D d h) addr W).circuit ()

theorem count_checker (d : Fin D) (h : H) (addr : Label m D H → Fin L)
    (x : Fin m → Bool) (z : Fin L → ℕ) (hz : ∀ l, z (addr l) < 2^W)
    (e : Label m D H →₀ ℕ) (he : ∀ l, z (addr l) = e l) :
    (∑ flags, ((checker d h addr W).eval (Sum.elim (query x z W) flags)).toNat) =
      ((labelQuery d h x).coeff e).toNat := by
  let M := parseOracleMetadata (Var m) H D d h
  rw [coeff_labelQuery_eq_flagCount, Int.toNat_natCast, Finset.card_filter]
  refine Finset.sum_congr rfl fun flags _ ↦ ?_
  have ok : (checker d h addr W).eval (Sum.elim (query x z W) flags) = true ↔
      M.Accepts (pairedExponent x) e flags := by
    rw [checker, VerifierNetwork.Frame.circuit_eval]
    exact frame_eval_iff M addr x z hz e he flags
  cases hb : (checker d h addr W).eval (Sum.elim (query x z W) flags) <;> simp [hb] at ok
  · simp only [M] at ok; simp [ok]
  · simp only [M] at ok; simp [ok]

/-- Space and per-candidate time hold along every intermediate machine step.
The accepting flags are counted once each, including when several have the
same histogram. -/
theorem coefficient_query_runs (d : Fin D) (h : H) (addr : Label m D H → Fin L)
    (x : Fin m → Bool) (z : Fin L → ℕ) (hz : ∀ l, z (addr l) < 2^W)
    (e : Label m D H →₀ ℕ) (he : ∀ l, z (addr l) = e l) :
    let c := checker d h addr W
    let k := Flags m D H
    let aux := scalarInputs c (query x z W)
    ∃ t ≤ 2^k * perChoice c,
      SpaceRun countCircuit.standalone (stackLimit c) t (some countCircuit.entry)
        (bank aux (digits k 0) (digits (k+1) 0) [] []) none
        (bank aux (digits k 0) (digits (k+1) ((labelQuery d h x).coeff e).toNat) [] []) := by
  simpa only [count_checker d h addr x z hz e he] using
    countCircuit_runs (checker d h addr W) (query x z W)

/-- The result bits represent the full integer, since the number of satisfying flag
words is at most two to the width of the enumeration. -/
theorem coefficient_query_value (d : Fin D) (h : H) (x : Fin m → Bool) (e : Label m D H →₀ ℕ) :
    (TapeWord.value (digits (Flags m D H+1) ((labelQuery d h x).coeff e).toNat) : ℤ) =
      (labelQuery d h x).coeff e := by
  classical
  rw [coeff_labelQuery_eq_flagCount, Int.toNat_natCast, value_digits, Nat.mod_eq_of_lt]
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin (Flags m D H) → Bool))
    ((parseOracleMetadata (Var m) H D d h).Accepts (pairedExponent x) e)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  exact h.trans_lt (by rw [pow_succ]; have := Nat.pow_pos (n := Flags m D H) (by decide : 0 < 2); omega)

end ParseOracle

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseOracleResources
section
/-!
# Resource bounds for the grammar coefficient checker

At length `n` the grammar of §8.1 has `n^(C+5)` states at each positive degree.
The bounds below are uniform over the root state and layer and over the placement
of grammar labels in the joint parameter list. The word and exponent values are
runtime inputs. They do not contribute to the advice length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseOracle

open ParseGrammar UniversalCountStack

/-- The `n^(C+5)` states available at each positive degree of the length-`n` parse grammar. -/
abbrev States (C n : ℕ) := Fin (n ^ (C + 5))

/-- Number of independently enumerated event flags, including invalid events that
the fixed incidence clauses force to zero. -/
def flagCount (C n : ℕ) : ℕ :=
  let S := n ^ (C + 5)
  n * n * S * (n * 2 + n * S * S)

theorem flags_eq_flagCount (C n : ℕ) : Flags n n (States C n) = flagCount C n := by
  simpa only [States, Var, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, flagCount] using
    EventCode.card (Var n) (States C n) n

/-- There is one tally row for each terminal variable and each grammar label. -/
def rowBound (C n : ℕ) : ℕ :=
  let S := n ^ (C + 5)
  n * 2 + (S * (n * 2) + n ^ 2 * S ^ 3)

theorem card_row_le (C n : ℕ) : Fintype.card (Row n n (States C n)) ≤ rowBound C n := by
  change Fintype.card (Var n ⊕ Label n n (States C n)) ≤ _
  rw [Fintype.card_sum]
  apply Nat.add_le_add
  · simp [Var]
  · simpa only [States, Var, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using
      card_grammarLabel_le (Var n) (States C n) n

/-- Bound on the AND/NOT circuit gates for the queried exponent width. -/
def gateBound (C n W : ℕ) : ℕ :=
  let k := flagCount C n
  let r := rowBound C n
  let wires := k + r * (k+1)
  4 * (wires * (W*3+3) + wires + k*(wires*8) + (r*(k+1)*10+2) +
    (3*(k+k*(5*k+4)) + 3*(1+k*(k+4)) + 4))

/-- Length of the compiled gate stream, including its unary addresses. -/
def adviceBound (C n L W : ℕ) : ℕ :=
  let g := gateBound C n W
  (g+2) * (2*(g+(n+L*W)+flagCount C n+2)+3)

/-- Uniform instruction budget for one choice of the event flags. -/
def choiceBound (C n L W : ℕ) : ℕ :=
  let k := flagCount C n
  32 * (adviceBound C n L W + (gateBound C n W+2) + (n+L*W) + k + 1) + 8*k + 9

/-- Bounds the height of every stack throughout enumeration. -/
def stackBound (C n L W : ℕ) : ℕ :=
  (n+L*W) + adviceBound C n L W + (flagCount C n+1) + choiceBound C n L W

/-- A polynomial exponent bounding the time to enumerate all flags. -/
def timeExponent (C n L W : ℕ) : ℕ := flagCount C n + choiceBound C n L W

variable {C n L : ℕ} (d : Fin n) (h : States C n)
  (addr : Label n n (States C n) → Fin L) (W : ℕ)

theorem checker_frame_size_le :
    4 * (frame (parseOracleMetadata (Var n) (States C n) n d h) addr W).size ≤
      gateBound C n W := by
  let M := parseOracleMetadata (Var n) (States C n) n d h
  apply (Nat.mul_le_mul_left 4 (frame_size_le M addr W)).trans
  have hl : HardnessCNF.literalCount M.clauses ≤
      flagCount C n + flagCount C n * (5 * flagCount C n + 4) := by
    rw [← flags_eq_flagCount]
    exact literalCount_incidenceCNF_le _ _ _ _
  have hc : M.clauses.length ≤ 1 + flagCount C n * (flagCount C n + 4) := by
    rw [← flags_eq_flagCount]
    exact length_incidenceCNF_le _ _ _ _
  dsimp only [gateBound]
  have hk : Fintype.card (EventCode (Var n) (States C n) n) ≤ flagCount C n := (flags_eq_flagCount ..).le
  gcongr <;> exact card_row_le ..

theorem checker_gates_le :
    (frame (parseOracleMetadata (Var n) (States C n) n d h) addr W).circuitSize () ≤
      gateBound C n W :=
  ((frame (parseOracleMetadata (Var n) (States C n) n d h) addr W).circuitSize_le ()).trans
    (checker_frame_size_le d h addr W)

theorem checker_advice_le : (AdviceCircuit.encode (AdviceCircuit.compile (checker d h addr W))).length ≤
    adviceBound C n L W := by
  apply (AdviceCircuit.compile_size _).trans
  dsimp only [adviceBound]
  change (_+2) * (2*(_+(n+L*W)+Flags n n (States C n)+2)+3) ≤ _
  rw [flags_eq_flagCount]
  gcongr <;> exact checker_gates_le d h addr W

theorem checker_perChoice_le : perChoice (checker d h addr W) ≤ choiceBound C n L W := by
  dsimp only [perChoice, choiceBound]
  rw [AdviceCircuit.compile_length]
  have hk : Fintype.card (EventCode (Var n) (States C n) n) ≤ flagCount C n := (flags_eq_flagCount ..).le
  have ha := checker_advice_le d h addr W
  have hg := checker_gates_le d h addr W
  omega

theorem checker_stackLimit_le : stackLimit (checker d h addr W) ≤ stackBound C n L W := by
  have ha := checker_advice_le d h addr W
  have hc := checker_perChoice_le d h addr W
  dsimp only [stackLimit, stackBound]
  have hk : Fintype.card (EventCode (Var n) (States C n) n) ≤ flagCount C n := (flags_eq_flagCount ..).le
  omega

theorem checker_time_le :
    2^(Flags n n (States C n)) * perChoice (checker d h addr W) ≤ 2^(timeExponent C n L W) := by
  conv_rhs => rw [timeExponent, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (flags_eq_flagCount C n).le)
    ((checker_perChoice_le d h addr W).trans Nat.lt_two_pow_self.le)

/-- Run the actual checker on the joint query, with bounds independent of the
choice of layer, root state, address map, and queried values. -/
theorem coefficient_query_runs_bounded (x : Fin n → Bool) (z : Fin L → ℕ)
    (hz : ∀ l, z (addr l) < 2^W) (e : Label n n (States C n) →₀ ℕ)
    (he : ∀ l, z (addr l) = e l) :
    let c := checker d h addr W
    let k := Flags n n (States C n)
    let aux := scalarInputs c (query x z W)
    ∃ t ≤ 2^(timeExponent C n L W),
      SpaceRun countCircuit.standalone (stackBound C n L W) t (some countCircuit.entry)
        (bank aux (digits k 0) (digits (k+1) 0) [] []) none
        (bank aux (digits k 0) (digits (k+1) ((labelQuery d h x).coeff e).toNat) [] []) := by
  obtain ⟨t, ht, hr⟩ := coefficient_query_runs d h addr x z hz e he
  exact ⟨t, ht.trans (checker_time_le d h addr W), hr.mono_cap (checker_stackLimit_le d h addr W)⟩

theorem flagCount_polynomial (C : ℕ) : PolynomiallyBounded (flagCount C) := by
  let hn := PolynomiallyBounded.id
  let hS := hn.pow (C+5)
  exact ((hn.mul hn).mul hS).mul ((hn.mul (.const 2)).add ((hn.mul hS).mul hS))

theorem rowBound_polynomial (C : ℕ) : PolynomiallyBounded (rowBound C) := by
  let hn := PolynomiallyBounded.id
  let hS := hn.pow (C+5)
  let hV := hn.mul (.const 2)
  exact hV.add ((hS.mul hV).add ((hn.pow 2).mul (hS.pow 3)))

variable {width labels : ℕ → ℕ}

theorem gateBound_polynomial (C : ℕ) (hW : PolynomiallyBounded width) :
    PolynomiallyBounded (fun n ↦ gateBound C n (width n)) := by
  let hk := flagCount_polynomial C
  let hr := rowBound_polynomial C
  let cells := hr.mul (hk.add (.const 1))
  let wires := hk.add cells
  let hLit := hk.add (hk.mul (((PolynomiallyBounded.const 5).mul hk).add (.const 4)))
  let hLen := (PolynomiallyBounded.const 1).add (hk.mul (hk.add (.const 4)))
  let hCNF := (((PolynomiallyBounded.const 3).mul hLit).add
    ((PolynomiallyBounded.const 3).mul hLen)).add (.const 4)
  exact (PolynomiallyBounded.const 4).mul
    (((((wires.mul ((hW.mul (.const 3)).add (.const 3))).add wires).add
      (hk.mul (wires.mul (.const 8)))).add ((cells.mul (.const 10)).add (.const 2))).add hCNF)

theorem adviceBound_polynomial (C : ℕ) (hL : PolynomiallyBounded labels)
    (hW : PolynomiallyBounded width) :
    PolynomiallyBounded (fun n ↦ adviceBound C n (labels n) (width n)) := by
  let hg := gateBound_polynomial C hW
  let hu := PolynomiallyBounded.id.add (hL.mul hW)
  let total := ((hg.add hu).add (flagCount_polynomial C)).add (.const 2)
  exact (hg.add (.const 2)).mul (((PolynomiallyBounded.const 2).mul total).add (.const 3))

theorem choiceBound_polynomial (C : ℕ) (hL : PolynomiallyBounded labels)
    (hW : PolynomiallyBounded width) :
    PolynomiallyBounded (fun n ↦ choiceBound C n (labels n) (width n)) := by
  let hk := flagCount_polynomial C
  let hu := PolynomiallyBounded.id.add (hL.mul hW)
  let ha := adviceBound_polynomial C hL hW
  let hg := (gateBound_polynomial C hW).add (.const 2)
  exact (((PolynomiallyBounded.const 32).mul ((((ha.add hg).add hu).add hk).add (.const 1))).add
    ((PolynomiallyBounded.const 8).mul hk)).add (.const 9)

theorem stackBound_polynomial (C : ℕ) (hL : PolynomiallyBounded labels)
    (hW : PolynomiallyBounded width) :
    PolynomiallyBounded (fun n ↦ stackBound C n (labels n) (width n)) :=
  (((PolynomiallyBounded.id.add (hL.mul hW)).add (adviceBound_polynomial C hL hW)).add
    ((flagCount_polynomial C).add (.const 1))).add (choiceBound_polynomial C hL hW)

theorem timeExponent_polynomial (C : ℕ) (hL : PolynomiallyBounded labels)
    (hW : PolynomiallyBounded width) :
    PolynomiallyBounded (fun n ↦ timeExponent C n (labels n) (width n)) :=
  (flagCount_polynomial C).add (choiceBound_polynomial C hL hW)

end ParseOracle

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.JointScalarCore
section
/-!
# Gates and bit addresses of the joint scalar query

The input contains the sign selector, the unsigned equation address, and one
fixed-width exponent per formal coordinate. Witnesses for the parse, the
clocked computation, and the fixed motif comparison occupy separate banks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace JointScalar

open VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size Expr.disjoin Expr.eval_disjoin_true Expr.size_disjoin_le Expr.input)

/-- Evaluate two verifier frames on a shared input and expose both sets of outputs, indexed by
their disjoint union. -/
noncomputable def parallel {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (p : Frame X A) (q : Frame X B) : Frame X (A ⊕ B) :=
  let retained := (q.subst (Frame.initial (Sum.inl : X → X ⊕ A))).withInput.subst p.withInput
  retained.select (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)

@[simp] theorem parallel_eval {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (p : Frame X A) (q : Frame X B) (x : X → Bool) (i : A ⊕ B) :
    (parallel p q).eval x i = Sum.elim (p.eval x) (q.eval x) i := by
  cases i with
  | inl i => simp [parallel]
  | inr i =>
    simp only [parallel, Frame.select_eval, Sum.elim_inr, Frame.subst_eval, Frame.withInput_eval_inr]
    congr 1
    funext j
    simp

@[simp] theorem parallel_size {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (p : Frame X A) (q : Frame X B) : (parallel p q).size = p.size + q.size := by simp [parallel]

/-- A linear-size conjunction checking that every specified bit is zero. -/
def allZero {X : Type*} {k : ℕ} (wire : Fin k → X) : Expr X :=
  .not (Expr.disjoin (List.ofFn fun j => .input (wire j)))

theorem allZero_eval {X : Type*} {k : ℕ} (wire : Fin k → X) (x : X → Bool) :
    (allZero wire).eval x = decide (∀ j, x (wire j) = false) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  rw [allZero, Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬(_ = true) ↔ _
  rw [Expr.eval_disjoin_true]
  simp only [List.mem_ofFn, exists_exists_eq_and, Expr.eval, not_exists, Bool.not_eq_true]

theorem allZero_size {X : Type*} {k : ℕ} (wire : Fin k → X) :
    (allZero wire).size ≤ 2*k + 2 := by
  have h := Expr.size_disjoin_le (List.ofFn fun j => Expr.input (wire j)) 1 (by
    intro e he
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
    rfl)
  simp only [List.length_ofFn] at h
  change _ + 1 ≤ _
  omega

/-- Number of bits for the sign selector, equation address and fixed-width array of formal
exponents. -/
abbrev queryWidth (n high t W : ℕ) := 1 + ((n + high) + t * W)
/-- Combined width of the parse flags, clocked computation choices and motif coefficient
witness. -/
abbrev witnessWidth (flags clock motif : ℕ) := flags + (clock + motif)
/-- Input addresses of the signed coefficient checker, divided between the coefficient query
and its witness. -/
abbrev Input (n high t W flags clock motif : ℕ) :=
  Fin (queryWidth n high t W) ⊕ Fin (witnessWidth flags clock motif)

section

variable {n high t W flags clock motif : ℕ}

/-- First query wire, which selects the positive or negative part of the requested coefficient. -/
def polarity : Input n high t W flags clock motif := .inl 0

/-- Query wire carrying a specified little-endian bit of the joint equation address. -/
def rowWire (j : Fin (n + high)) : Input n high t W flags clock motif :=
  .inl ((j.castAdd (t*W)).natAdd 1)

/-- Query wire carrying bit `b` of the fixed-width exponent of formal label `j`. -/
def exponentWire (j : Fin t) (b : Fin W) : Input n high t W flags clock motif :=
  .inl (((finProdFinEquiv (j,b)).natAdd (n+high)).natAdd 1)

/-- Witness wire carrying one parse-event flag at the start of the witness array. -/
def flagWire (j : Fin flags) : Input n high t W flags clock motif := .inr (j.castAdd (clock+motif))
/-- Witness wire carrying one clocked machine choice after the parse-event flags. -/
def choiceWire (j : Fin clock) : Input n high t W flags clock motif := .inr ((j.castAdd motif).natAdd flags)
/-- Witness wire carrying one bit of the motif coefficient witness after the parse and
clocked-choice fields. -/
def motifWire (j : Fin motif) : Input n high t W flags clock motif := .inr ((j.natAdd clock).natAdd flags)

/-- Physical little-endian row and exponent words. The sign bit is the head. -/
def query (negative : Bool) (row : ℕ) (a : Fin t → ℕ) : Fin (queryWidth n high t W) → Bool :=
  Fin.append (fun _ : Fin 1 => negative)
    (Fin.append (fun j : Fin (n + high) => row.testBit j.val)
      (fun j : Fin (t*W) => (a (finProdFinEquiv.symm j).1).testBit (finProdFinEquiv.symm j).2.val))

/-- The physical witness bit string has the three banks in this order. -/
def witnesses (f : Fin flags → Bool) (u : Fin clock → Bool) (m : Fin motif → Bool) :
    Fin (witnessWidth flags clock motif) → Bool := Fin.append f (Fin.append u m)

/-- Supply the signed row and exponent query together with the parse, clock and motif witness
bits to the checker. -/
def assignment (negative : Bool) (row : ℕ) (a : Fin t → ℕ) (f : Fin flags → Bool)
    (u : Fin clock → Bool) (m : Fin motif → Bool) : Input n high t W flags clock motif → Bool :=
  Sum.elim (query negative row a) (witnesses f u m)

variable (negative : Bool) (row : ℕ) (a : Fin t → ℕ) (f : Fin flags → Bool)
  (u : Fin clock → Bool) (m : Fin motif → Bool)

@[simp] theorem assignment_polarity :
    assignment (n := n) (high := high) (W := W) negative row a f u m polarity = negative := rfl

@[simp] theorem assignment_rowWire (j : Fin (n+high)) :
    assignment (W := W) negative row a f u m (rowWire j) = row.testBit j.val := by
  simp [assignment, query, rowWire]

@[simp] theorem assignment_exponentWire (j : Fin t) (b : Fin W) :
    assignment (n := n) (high := high) negative row a f u m (exponentWire j b) = (a j).testBit b.val := by
  simp only [assignment, exponentWire, query, Sum.elim_inl, Fin.append_right, Equiv.symm_apply_apply]

@[simp] theorem assignment_flagWire (j : Fin flags) :
    assignment (n := n) (high := high) (W := W) negative row a f u m (flagWire j) = f j := by
  simp [assignment, witnesses, flagWire]

@[simp] theorem assignment_choiceWire (j : Fin clock) :
    assignment (n := n) (high := high) (W := W) negative row a f u m (choiceWire j) = u j := by
  simp [assignment, witnesses, choiceWire]

@[simp] theorem assignment_motifWire (j : Fin motif) :
    assignment (n := n) (high := high) (W := W) negative row a f u m (motifWire j) = m j := by
  simp [assignment, witnesses, motifWire]

end

/-- Split a sum over joint witnesses into three independent sums in physical
bit order. This permits zero padding on every inactive bank without changing
the number of accepted witnesses. -/
theorem sum_witnesses {a b c : ℕ} (p : (Fin (witnessWidth a b c) → Bool) → ℕ) :
    (∑ w, p w) = ∑ f : Fin a → Bool, ∑ u : Fin b → Bool, ∑ m : Fin c → Bool, p (witnesses f u m) := by
  let join (a b : ℕ) : ((Fin a → Bool) × (Fin b → Bool)) ≃ (Fin (a+b) → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) Bool).symm.trans (finSumFinEquiv.arrowCongr (Equiv.refl _))
  have h (a b : ℕ) (f : Fin a → Bool) (u : Fin b → Bool) : join a b (f,u) = Fin.append f u := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [join]
  rw [← (join a (b+c)).sum_comp p, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f _
  rw [← (join b c).sum_comp (fun w => p (join a (b+c) (f,w))), Fintype.sum_prod_type]
  simp only [h, witnesses]

end JointScalar

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CellStructured
section


/-! # Lowering binary stack procedures to the signed cell machine

The descriptor reader can use the project's structured list and binary arithmetic programs.
This translation implements their nondestructive tests with a pop followed by a push and
preserves ordinary successful returns. Its constant overhead is independent of the syntax.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Structured

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

def push (k : K) (b : Bool) : FiniteRoutine K := .ofRoutine (.push k b)
def pop (k : K) : FiniteRoutine K := .ofRoutine (Q := Unit) ⟨(), fun _ => .pop k fun _ => none⟩

def test (k : K) (empty low high : FiniteRoutine K) : FiniteRoutine K :=
  .ofRoutine (Routine.popCase k empty.body ((push k false).followedBy low).body
    ((push k true).followedBy high).body)

def loop (k : K) (body : FiniteRoutine K) : FiniteRoutine K :=
  .ofRoutine (Routine.popLoop k (fun _ => true)
    ((push k false).followedBy body).body ((push k true).followedBy body).body)

/-- Compile any structured deterministic stack procedure into finite named controls. -/
def lower : Program K → FiniteRoutine K
  | .skip => .ret
  | .push k b => push k b
  | .drop k => pop k
  | .transfer a b => .ofRoutine (Routine.popCase a .ret (.push b false) (.push b true))
  | .seq p q => (lower p).followedBy (lower q)
  | .branch k p q r => test k (lower p) (lower q) (lower r)
  | .loop k p => loop k (lower p)

private theorem restore_head (s : Stacks K) (k : K) (b : Bool) (l : List Bool)
    (hs : s k = b :: l) :
    (push k b).Runs 1 (Function.update s k l) s := by
  have h := Routine.runs_push k b (Function.update s k l)
  simpa only [push, FiniteRoutine.ofRoutine, Function.update_self, Function.update_idem, ← hs, Function.update_eq_self] using h

theorem test_empty {p q r : FiniteRoutine K} {k : K} {s v : Stacks K} {t : ℕ}
    (hs : s k = []) (h : p.Runs t s v) : (test k p q r).Runs (t+1) s v :=
  Routine.runs_popCase_empty _ _ _ _ hs h

theorem test_false {p q r : FiniteRoutine K} {k : K} {s v : Stacks K} {t : ℕ}
    {l : List Bool} (hs : s k = false :: l) (h : q.Runs t s v) : (test k p q r).Runs (1+t+1) s v :=
  Routine.runs_popCase_false _ _ _ _ hs ((restore_head _ _ _ _ hs).followedBy h)

theorem test_true {p q r : FiniteRoutine K} {k : K} {s v : Stacks K} {t : ℕ}
    {l : List Bool} (hs : s k = true :: l) (h : r.Runs t s v) : (test k p q r).Runs (1+t+1) s v :=
  Routine.runs_popCase_true _ _ _ _ hs ((restore_head _ _ _ _ hs).followedBy h)

private theorem loop_empty (k : K) (p : FiniteRoutine K) (s : Stacks K) (hs : s k = []) :
    (loop k p).Runs 1 s s := by
  refine StackRuns.cons (.pop rfl) ?_
  have hu : Function.update s k [] = s := by rw [← hs, Function.update_eq_self]
  simp only [hs, List.head?_nil, List.tail_nil, hu]
  exact .nil ..

private theorem loop_cons (k : K) (p : FiniteRoutine K) {s u v : Stacks K} {a d : ℕ}
    {b : Bool} {xs : List Bool} (hs : s k = b :: xs)
    (hp : p.Runs a s u) (hl : (loop k p).Runs d u v) :
    (loop k p).Runs ((1+a)+d+1) s v := by
  let r := (loop k p).body
  have h := (restore_head _ _ _ _ hs).followedBy hp
  cases b with
  | false =>
    have entered := h.link r (Sum.inr ∘ Sum.inl) (some r.entry) (fun _ => rfl)
    refine .cons (.pop rfl) ?_
    simp only [hs, List.head?_cons, List.tail_cons]
    exact entered.trans hl
  | true =>
    have entered := h.link r (Sum.inr ∘ Sum.inr) (some r.entry) (fun _ => rfl)
    refine .cons (.pop rfl) ?_
    simp only [hs, List.head?_cons, List.tail_cons]
    exact entered.trans hl

/-- Every checked structured program evaluation executes as actual elementary stack steps,
with at most two elementary instructions per structured step. -/
theorem run {p : Program K} {s v : Stacks K} {t : ℕ} (h : Eval p s v t) :
    ∃ d ≤ 2*t, (lower p).Runs d s v := by
  induction h with
  | skip => exact ⟨1, by decide, Routine.runs_ret _⟩
  | push => exact ⟨1, by decide, Routine.runs_push ..⟩
  | drop => exact ⟨1, by decide, .cons (.pop rfl) (.nil ..)⟩
  | transfer a b s =>
    cases hs : s a with
    | nil =>
      exact ⟨2, le_rfl, Routine.runs_popCase_empty _ _ _ _ hs
        (by simpa [transfer, hs] using Routine.runs_ret s)⟩
    | cons x xs =>
      cases x
      · exact ⟨2, le_rfl, Routine.runs_popCase_false _ _ _ _ hs
          (by simpa [transfer, hs] using Routine.runs_push b false (Function.update s a xs))⟩
      · exact ⟨2, le_rfl, Routine.runs_popCase_true _ _ _ _ hs
          (by simpa [transfer, hs] using Routine.runs_push b true (Function.update s a xs))⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, hr⟩ := ih₁
    obtain ⟨b, hb, hs⟩ := ih₂
    exact ⟨a+b, by omega, hr.followedBy hs⟩
  | branchNone hs _ ih =>
    obtain ⟨d, hd, hr⟩ := ih
    exact ⟨d+1, by omega, test_empty hs hr⟩
  | branchFalse hs _ ih =>
    obtain ⟨d, hd, hr⟩ := ih
    exact ⟨1+d+1, by omega, test_false hs hr⟩
  | branchTrue hs _ ih =>
    obtain ⟨d, hd, hr⟩ := ih
    exact ⟨1+d+1, by omega, test_true hs hr⟩
  | whileNil hs => exact ⟨1, by decide, loop_empty _ _ _ hs⟩
  | whileCons hs _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, hr⟩ := ih₁
    obtain ⟨b, hb, ht⟩ := ih₂
    obtain ⟨bit, xs, he⟩ := List.exists_cons_of_ne_nil hs
    exact ⟨(1+a)+b+1, by omega, loop_cons _ _ he hr ht⟩

end CellMacro.Structured

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0216
section


-- SOURCE OAI.Computability.BorderVNP.TeamTapeSortingFields
section
/-! # Raw exchange assignments for the team memory sort

One five-word message crosses each list boundary. On every sorting layer one binary
block travels from each source to its XOR partner. The old parser's three auxiliary
control words are filled with a fixed bit pattern and are absent from the assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMLayout RAMMemory RAMSerialization RAMSort RAMTape RAMBoundary

/-- Raw shared link assignments. A raw slot is five fixed-width words, equivalently
`5*w` independently supplied bits via `RAMSerialization.arrayBits`. -/
abbrev Fields (d e w : ℕ) :=
  (Fin (2^d - 1) → RawSlot w) × (Layer d → Word d → Fin (blockBits (2^e) w) → Bool)

variable {d e w : ℕ}

/-- Fixed-width input array read by the existing named-stack post-pass. -/
def embedFields (a : Fields d e w) : SendArrays d (2^e) w :=
  (fun i => arrayBits 8 w (Fin.append (fun _ : Fin 3 => 0) (a.1 i)), a.2)

/-- Predecessor payload, clamped to zero before the first block. -/
def incoming (a : Fields d e w) (v : Word d) : RawSlot w :=
  if h : 0 < v.val then a.1 ⟨v.val-1, by have := v.isLt; omega⟩ else fun _ => 0

/-- Outgoing last-slot payload, clamped to zero after the last block. -/
def outgoing (a : Fields d e w) (v : Word d) : RawSlot w :=
  if h : v.val+1 < 2^d then a.1 ⟨v.val, by omega⟩ else fun _ => 0

/-- Parsed memory links at the physical sorting and boundary positions. -/
def memory (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : Fields d e w) :=
  (unpackMessages (parseMessages hw hc (embedFields a))).memory

private theorem parseBoundary (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : Fields d e w)
    (i : Fin (2^d-1)) :
    (memory hw hc a).lastRecords i = (parsedSlot hw (a.1 i)).record := by
  change ((successorFormat hw hc).parse ((arrayBits 8 w).symm ((embedFields a).1 i))).lastRecord.map _ = _
  simp [embedFields, successorFormat, parsedSlot]

/-- Raw boundary positions decode to the successor and predecessor in the shared assignment. -/
theorem parsed_edges (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : Fields d e w) (v : Word d) :
    (parsedSlot hw (incoming a v)).record = RAMBoundary.receive (memory hw hc a).lastRecords v ∧
    (parsedSlot hw (outgoing a v)).record = RAMBoundary.outgoing (memory hw hc a).lastRecords v := by
  constructor
  · rcases v with ⟨i, hi⟩
    cases i with
    | zero => rfl
    | succ i =>
      change _ = (memory hw hc a).lastRecords ⟨i, by omega⟩
      rw [parseBoundary]
      simp [incoming]
  · by_cases hv : v.val+1 < 2^d
    · simp [outgoing, RAMBoundary.outgoing, hv, parseBoundary]
    · simp [outgoing, RAMBoundary.outgoing, hv]; rfl

/-- A raw assignment passes all format checks at this site. The two endpoint checks
include empty records with nonzero payload or unrecognized tags. -/
def FormatAt (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : Fields d e w) (v : Word d) : Prop :=
  SortReplay.Canonical hw (incoming a v) ∧ SortReplay.Canonical hw (outgoing a v) ∧
    SortCanonical hw hc (embedFields a) v

/-- Encode all typed messages, using the exact format of a boundary record and of a
sorting block, with every empty slot canonically zero. -/
def encodeFields (hw : 2 ≤ w) (m : MemoryMessages (2+e) d w) (hf : m.FitsWord) : Fields d e w :=
  (fun i => (recordFormat hw).words (narrowSlot (m.lastRecords i) (hf.2 i)),
   fun l v => (blockFormat (2^e) hw).encode (fun i =>
     narrowSlot (m.sortSends l v ((recordPosition e).symm i)).record (hf.1 l v _)))

/-- Packing and parsing recover both families of messages exactly. -/
theorem memory_encode (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (m : MemoryMessages (2+e) d w) (hf : m.FitsWord) :
    memory hw hc (encodeFields hw m hf) = m := by
  apply MemoryMessages.ext
  · funext l v i
    apply congrArg OrderedSlot.mk
    change (((blockFormat (2^e) hw).parse ((arrayBits _ w).symm
      ((encodeFields hw m hf).2 l v))) (recordPosition e i)).map _ = _
    simp only [encodeFields, Format.encode, Equiv.symm_apply_apply, Format.parse_words,
      Equiv.symm_apply_apply, widen_narrowSlot]
  · funext i
    rw [parseBoundary]
    simp only [parsedSlot, encodeFields, Format.parse_words, widen_narrowSlot]

/-- Every true typed exchange has a well-formed encoding at every owner and peer. -/
theorem format_encode (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (m : MemoryMessages (2+e) d w) (hf : m.FitsWord) (v : Word d) :
    FormatAt hw hc (encodeFields hw m hf) v := by
  constructor
  · by_cases hv : 0 < v.val
    · simp [SortReplay.Canonical, incoming, hv, encodeFields, Format.parse_words]
    · simp only [incoming, dite_eq_right hv]; rfl
  constructor
  · by_cases hv : v.val+1 < 2^d
    · simp [SortReplay.Canonical, outgoing, hv, encodeFields, Format.parse_words]
    · simp only [outgoing, dite_eq_right hv]; rfl
  · intro l
    simp only [messageBits, parseMessages, embedFields, encodeFields, Format.encode,
      Equiv.symm_apply_apply, Format.parse_words]
    exact ⟨rfl, rfl⟩

/-- Sender canonicality and equality of the parsed data determine every individual link
bit. In particular a malformed last-slot message cannot create a second transcript. -/
theorem fields_eq_encode (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (a : Fields d e w) (m : MemoryMessages (2+e) d w) (hf : m.FitsWord)
    (ha : ∀ v, FormatAt hw hc a v) (hm : memory hw hc a = m) : a = encodeFields hw m hf := by
  subst m
  apply Prod.ext
  · funext i
    have hi := i.isLt
    let v : Word d := ⟨i.val, by omega⟩
    have ho : outgoing a v = a.1 i := by simp [outgoing, v, show i.val+1 < 2^d by omega]
    have hcan := (ha v).2.1
    rw [ho] at hcan
    have hword := parseBoundary hw hc a i
    let parsed := (recordFormat hw).parse (a.1 i)
    have hparsed : narrowSlot ((memory hw hc a).lastRecords i) (hf.2 i) = parsed := by
      have he := widen_narrowSlot ((memory hw hc a).lastRecords i) (hf.2 i)
      exact (Option.map_injective WordRecord.record_injective) (he.trans hword)
    change a.1 i = (recordFormat hw).words _
    exact hcan.symm.trans (congrArg (recordFormat hw).words hparsed.symm)
  · funext l v
    have hcan := ((ha v).2.2 l).1
    change a.2 l v = (blockFormat (2^e) hw).encode _ at hcan ⊢
    rw [hcan]
    apply congrArg (blockFormat (2^e) hw).encode
    funext i
    apply Option.map_injective WordRecord.record_injective
    rw [widen_narrowSlot]
    simp [memory, unpackMessages]

end TeamTapeSorting

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeSortingGuard
section
/-! # Named-stack canonicality checks on the two boundary records

Before running the existing complete sort/scan, the processor copies each five-word
boundary payload to the physical comparator's two operand stacks. Its equality verifier
then checks every word against the canonical record format, retaining the verdict on the
same flag stack inspected by the terminal pass. Every copy and scan is timed on arbitrary
input bits, including malformed tags and nonzero padding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMTape RAMBoundary SuccessorFields

/-- Physical named ports for the boundary guards and the sorting/terminal routine. -/
abbrev Port := Sorter.Port ⊕ SitePost.Port

/-- Decidable equality on the two sets of named ports. -/
@[implicit_reducible] def portDecidableEq : DecidableEq Port :=
  @instDecidableEqSum Sorter.Port SitePost.Port inferInstance inferInstance

attribute [local instance] portDecidableEq

def guardPort : Sorter.Port → Port
  | .valid => .inr SitePost.flagPort
  | k => .inl k

private theorem guardPort_inj : Function.Injective guardPort := by
  intro i j he
  cases i <;> cases j <;> simp_all [guardPort]

/-- Copy one five-word field to both operand stacks, then use the fixed raw equality verifier. -/
def checkBoundary (src : SitePost.Port) : FiniteRoutine Port :=
  (prependCopy (.inr src) (.inl .left) (.inl .tmp)).followedBy
    ((prependCopy (.inr src) (.inl .right) (.inl .tmp)).followedBy (Sorter.verify.onPorts guardPort))

/-- Stage the unary word width and check both physical boundary fields. -/
def guard : FiniteRoutine Port :=
  (prependCopy (.inr SitePost.widthPort) (.inl .width) (.inl .tmp)).followedBy
    ((checkBoundary SitePost.previousPort).followedBy (checkBoundary SitePost.sentPort))

/-- Complete named-stack checker. The post-pass consumes the canonicality flags. -/
def program : FiniteRoutine Port :=
  guard.followedBy (SitePost.complete.onPorts Sum.inr)

/-- At entry the original data occupies the post-pass ports and all auxiliary ports are empty. -/
def inputBank (p : Stacks SitePost.Port) : Stacks Port := Sum.elim (fun _ => []) p

private def bank (p : Stacks SitePost.Port) (w : ℕ) (left right : List Bool) : Stacks Port
  | .inr k => p k
  | .inl .left => left
  | .inl .right => right
  | .inl .width => List.replicate w true
  | .inl _ => []

private theorem checkBoundary_runs {w : ℕ} (src : SitePost.Port) (a : RawSlot w)
    (p : Stacks SitePost.Port) (ha : p src = Boundary.recordBytes a) :
    (checkBoundary src).Runs (100*w+22) (bank p w [] [])
      (bank (Function.update p SitePost.flagPort (Sorter.verifyOK a a :: p SitePost.flagPort)) w [] []) := by
  let bs := Boundary.recordBytes a
  have copyLeft : (prependCopy (.inr src) (.inl .left) (.inl .tmp)).Runs (25*w+2)
      (bank p w [] []) (bank p w bs []) := by
    have h := prependCopy_runs (K := Port) (.inr src) (.inl .left) (.inl .tmp)
      (by simp) (by simp) (by decide) (bank p w [] []) rfl
    rw [show bank p w [] [] (.inr src) = bs from ha, Boundary.length_recordBytes] at h
    convert h using 1
    · omega
    · funext k
      rcases k with k | k
      · cases k <;> simp [bank, Function.update]
      · simp [bank, Function.update]
  have copyRight : (prependCopy (.inr src) (.inl .right) (.inl .tmp)).Runs (25*w+2)
      (bank p w bs []) (bank p w bs bs) := by
    have h := prependCopy_runs (.inr src : Port) (.inl .right) (.inl .tmp)
      (by simp) (by simp) (by decide) (bank p w bs []) rfl
    rw [show bank p w bs [] (.inr src) = bs from ha, Boundary.length_recordBytes] at h
    convert h using 1
    · omega
    · funext k
      rcases k with k | k
      · cases k <;> simp [bank, Function.update]
      · simp [bank, Function.update]
  let z : Sorter.Bank := ⟨[],[],[],[],[],[],[],[],p SitePost.flagPort⟩
  let q := Function.update p SitePost.flagPort (Sorter.verifyOK a a :: p SitePost.flagPort)
  have verify : (Sorter.verify.onPorts guardPort).Runs (50*w+18) (bank p w bs bs) (bank q w [] []) := by
    apply Sorter.verify.runs_onPorts_framed guardPort_inj (Sorter.verify_runs a a z)
    · intro k; cases k <;> first | rfl | simp [bank, guardPort, Sorter.ready, Sorter.Bank.stacks, bs, z]
    · intro k; cases k <;> rfl
    · intro k hk
      rcases k with k | k
      · cases k <;> first | rfl | exact (hk .left rfl).elim | exact (hk .right rfl).elim
      · exact Function.update_of_ne (fun e => hk .valid (congrArg Sum.inr e.symm)) ..
  simpa only [checkBoundary, show 25*w+2+(25*w+2+(50*w+18)) = 100*w+22 by omega]
    using copyLeft.followedBy (copyRight.followedBy verify)

private theorem initWidth_runs (p : Stacks SitePost.Port) (w : ℕ)
    (hw : p SitePost.widthPort = List.replicate w true) :
    (prependCopy (.inr SitePost.widthPort) (.inl .width) (.inl .tmp)).Runs (5*w+2)
      (inputBank p) (bank p w [] []) := by
  have h := prependCopy_runs (.inr SitePost.widthPort : Port) (.inl .width) (.inl .tmp)
    (by decide) (by decide) (by decide) (inputBank p) rfl
  rw [show inputBank p (.inr SitePost.widthPort) = List.replicate w true from hw, List.length_replicate] at h
  convert h using 1
  funext k
  rcases k with k | k
  · cases k <;> simp [bank, inputBank, Function.update]
  · simp [bank, inputBank, Function.update]

private theorem replaceFlags {h d w : ℕ} (v : Word d) (prev sent : RawSlot w)
    (x : SortReplay.State h w) (tail flags : List Bool) :
    Function.update (SitePost.prestate v prev sent x tail) SitePost.flagPort flags =
      SitePost.prestate v prev sent (x.1, flags) tail := by
  simp only [SitePost.prestate_eq_raw]
  funext p
  rcases p with (c | (((r|e)|o)|u)) | extra
  · cases c <;> rfl
  · cases r <;> rfl
  · cases e <;> rfl
  · cases o <;> rfl
  · cases u; rfl
  · cases extra <;> rfl

/-- Both checks read the actual retained edge records and return before sorting,
contributing a verdict bit each. No well-formedness premise is needed. -/
theorem guard_runs {h d w : ℕ} (v : Word d) (prev sent : RawSlot w)
    (x : SortReplay.State h w) (tail : List Bool) :
    let flags := Sorter.verifyOK sent sent :: Sorter.verifyOK prev prev :: x.2
    ∃ out, guard.Runs (205*w+46) (inputBank (SitePost.prestate v prev sent x tail)) out ∧
      out ∘ Sum.inr = SitePost.prestate v prev sent (x.1, flags) tail := by
  let p := SitePost.prestate v prev sent x tail
  let q := Function.update p SitePost.flagPort (Sorter.verifyOK prev prev :: p SitePost.flagPort)
  let z := Function.update q SitePost.flagPort (Sorter.verifyOK sent sent :: q SitePost.flagPort)
  have a := initWidth_runs p w rfl
  have b := checkBoundary_runs SitePost.previousPort prev p rfl
  have c := checkBoundary_runs SitePost.sentPort sent q rfl
  refine ⟨bank z w [] [], ?_, ?_⟩
  · simpa only [guard, show 5*w+2+(100*w+22+(100*w+22)) = 205*w+46 by omega]
      using a.followedBy (b.followedBy c)
  · change Function.update q SitePost.flagPort _ = _
    simp only [q, Function.update_self, Function.update_idem]
    exact replaceFlags ..

end TeamTapeSorting

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeSorting
section
/-! # Physical team sorter and boundary verifier

Each companion-paper probe contributes two old memory records, a read and a write.
The fixed named-stack table consumes their canonical five-word encodings, checks the
two boundary payloads, runs every Batcher layer, and scans its sorted block.
For any arrangement of the pairs among the processors and any arbitrary link bits,
it terminates within the same polynomial clock. A correct chronological memory trace
has a unique accepted exchange assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMTape RAMLayout RAMMemory RAMSerialization RAMSort RAMBoundary

attribute [local instance] portDecidableEq

variable {d e w : ℕ}

/-- Local block of canonical pairs after the emitter closes its buffer with empty slots. -/
def rawBlock (hw : 2 ≤ w) (e : ℕ) (v : Word d) (x : ℕ → Option (WordRecord w)) :
    Wires (2+e) (RawSlot w) :=
  fun i => (recordFormat hw).words (block (2+e) v.val x i)

private theorem decoded_rawBlock (hw : 2 ≤ w) (e : ℕ) (v : Word d)
    (x : ℕ → Option (WordRecord w)) :
    SortReplay.decoded hw (rawBlock hw e v x) = block (2+e) v.val (wire x) := by
  funext i
  simp [rawBlock, SortReplay.decoded, parsedSlot, Format.parse_words, block, wire]

/-- Initial physical bank for one virtual block. Each shared endpoint is supplied once. -/
def siteInput (hw : 2 ≤ w) (a : Fields d e w) (v : Word d) (x : ℕ → Option (WordRecord w)) :
    Stacks Port :=
  inputBank (SitePost.prestate v (incoming a v) (outgoing a v) (rawBlock hw e v x, [])
    ((List.ofFn (incidentBits (embedFields a) v)).drop (16*w)))

/-- Number of steps covering the boundary canonicality guard and the complete physical
memory post-pass with its two accumulated verdict bits. -/
def siteBudget (d e w : ℕ) := 205*w+46 + SitePost.budget d e w 2

/-- The actual finite table counts exactly one path on local success and zero otherwise.
All paths halt at the stated time, for arbitrary messages and malformed field contents. -/
theorem program_spec (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (a : Fields d e w)
    (v : Word d) (x : ℕ → Option (WordRecord w)) (t : ℕ) (ht : siteBudget d e w ≤ t) :
    let ok := FormatAt hw hc a v ∧ MemoryAt (memory hw hc a) v (block (2+e) v.val (wire x))
    (∀ c, program.body.count c t (siteInput hw a v x) = @ite ℕ ok (Classical.propDecidable _) 1 0) ∧
      (∀ c, program.body.AllStops c t (siteInput hw a v x)) := by
  classical
  intro ok
  let prev := incoming a v
  let sent := outgoing a v
  let flags := [Sorter.verifyOK sent sent, Sorter.verifyOK prev prev]
  let raw := rawBlock hw e v x
  let tail := (List.ofFn (incidentBits (embedFields a) v)).drop (16*w)
  obtain ⟨out, run, hout⟩ := guard_runs v prev sent (raw, []) tail
  change guard.Runs (205*w+46) (siteInput hw a v x) out at run
  change out ∘ Sum.inr = SitePost.prestate v prev sent (raw, flags) tail at hout
  have hcan : SortReplay.CanonicalBlock hw raw := fun i =>
    (SortReplay.canonical_iff hw _).mpr ⟨_, rfl⟩
  have zeroBytes : (Boundary.recordBytes (fun _ : Fin 5 => (0 : Word w))).all (!·) = true := by
    change (Boundary.recordBytes ((recordFormat hw).words none)).all (!·) = true
    rw [SortReplay.recordBytes_words, recordFormat_empty]
    simp
  obtain ⟨hp, hs⟩ := parsed_edges hw hc a v
  let remaining := t - (205*w+46)
  have htime : t = remaining + (205*w+46) := by unfold siteBudget at ht; dsimp [remaining]; omega
  have hbudget : SitePost.budget d e w flags.length ≤ remaining := by
    change SitePost.budget d e w 2 ≤ _
    unfold siteBudget at ht; dsimp [remaining]; omega
  have post := SitePost.complete_spec hw hc (embedFields a) v (raw, flags) hcan prev sent hp
    (fun _ => hs) (fun hv => by simpa [prev, incoming, hv] using zeroBytes)
    (fun hv => by simpa [sent, outgoing, Nat.not_lt.mpr hv] using zeroBytes) remaining hbudget
  have hok : (flags.all id = true ∧ SortCanonical hw hc (embedFields a) v ∧
      MemoryAt (memory hw hc a) v (SortReplay.decoded hw raw)) ↔ ok := by
    simp only [flags, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, id_eq,
      Sorter.verifyOK_iff hw, and_true, ← SortReplay.canonical_iff, raw, decoded_rawBlock,
      ok, FormatAt, prev, sent]
    tauto
  constructor
  · intro c
    change (guard.body.followedBy (SitePost.complete.onPorts Sum.inr).body).count _ _ _ = _
    rw [Routine.count_followedBy, htime, run.count_eq, FiniteRoutine.count_onPorts _ _ Sum.inr_injective, hout]
    apply (post.1 _).trans
    split <;> split <;> first | rfl | (rename_i hy hn; exact (hn (hok.mp hy)).elim) | (rename_i hn hy; exact (hn (hok.mpr hy)).elim)
  · intro c
    change (guard.body.followedBy (SitePost.complete.onPorts Sum.inr).body).AllStops _ _ _
    rw [Routine.allStops_followedBy, htime, run.allStops_iff, FiniteRoutine.allStops_onPorts _ _ Sum.inr_injective, hout]
    exact post.2 _

/-- The local stack clock, including the two canonicality checks, is eventually at most
`n^8` on every input. The first parameter is the padded block capacity and the second is
the total index width for the XOR comparators. -/
theorem siteBudget_le {n d e w : ℕ} (hn : 4000010 ≤ n) (hH : 2^e ≤ 2*n)
    (hd : 2+e+d ≤ n) (hw : w ≤ n) : siteBudget d e w ≤ n^8 := by
  have hp := SitePost.budget_le hn hH hd hw
  have add : SitePost.budget d e w 2 = SitePost.budget d e w 0 + 2 := by
    unfold SitePost.budget; omega
  have hn7 : n ≤ n^7 := by simpa only [pow_one] using
    (Nat.pow_le_pow_right (show 0 < n by omega) (show 1 ≤ 7 by decide))
  have scale : 254*n^7 ≤ n^8 := by
    rw [show n^8 = n*n^7 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold siteBudget
  rw [add]
  omega

/-- For the companion's four-word records and arbitrarily interleaved padded input wires,
one and only one raw assignment makes every physical named-stack table accept exactly
when the chronological record list agrees with execution of the fixed path. -/
theorem existsUnique_bits_iff_transcript (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w)
    (x : ℕ → Option (WordRecord w)) {es : List (TeamRecords.Access (Word w))}
    {rs : List (TeamRecords.Record (Word w))}
    (he : TeamRecords.Matches es rs) (ht : TeamRecords.Timed es)
    (hp : (rs.flatMap TeamRecords.pair).Perm (occupied ((2+e)+d) x)) (t : ℕ)
    (hclock : siteBudget d e w ≤ t) :
    (∃! a : Fields d e w, ∀ v, program.body.count (fun _ _ => 0) t (siteInput hw a v x) = 1) ↔
      rs = TeamRecords.transcript (fun _ => 0) es := by
  classical
  let m := actualMemoryMessages (2+e) d (wire x)
  have hf : m.FitsWord := actualFits x
  have iff (a : Fields d e w) :
      (∀ v, program.body.count (fun _ _ => 0) t (siteInput hw a v x) = 1) ↔
        (∀ v, FormatAt hw hc a v) ∧ memory hw hc a = m ∧ rs = TeamRecords.transcript (fun _ => 0) es := by
    have hi (v : Word d) := (program_spec hw hc a v x t hclock).1 (fun _ _ => 0)
    simp_rw [hi]
    simp only [ite_eq_left_iff, Nat.zero_ne_one, imp_false, not_not, forall_and]
    rw [pairedMemory_iff_transcript x (memory hw hc a) he ht hp]
  constructor
  · rintro ⟨a, ha, _⟩
    exact ((iff a).mp ha).2.2
  · intro hs
    exact ⟨encodeFields hw m hf, (iff _).mpr ⟨format_encode hw hc m hf, memory_encode hw hc m hf, hs⟩,
      fun a ha => fields_eq_encode hw hc a m hf ((iff a).mp ha).1 ((iff a).mp ha).2.1⟩

end TeamTapeSorting

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeSortingLayout
section
/-! # Per-processor layout of the physical team sorter

Each processor stages its own bounded probe records as successive read/write pairs, then
pads its block with the canonical empty slot. The global input address is the ordinary
row-major index. Extra power-of-two blocks start empty. These definitions identify the
block emitted by the physical buffer with the one consumed by the named-stack post-pass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMTape RAMMemory RAMSerialization RAMSort

attribute [local instance] portDecidableEq

variable {w e d : ℕ}

/-- Pack all probes in one local row into their bounded physical read/write slots. -/
def packRow : (rs : List (TeamRecords.Record (Word w))) →
    (∀ r ∈ rs, ProbeFits r) → List (WordRecord w)
  | [], _ => []
  | r :: rs, hf => wordPair r (hf r (by simp)) ++ packRow rs (fun z hz => hf z (List.mem_cons_of_mem _ hz))

/-- Doubling the number of slots accounts for every old-word check, including writes. -/
theorem length_packRow (rs : List (TeamRecords.Record (Word w))) (hf) :
    (packRow rs hf).length = 2*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [packRow, wordPair, ih]; omega

/-- Widening the serialized slots gives the exact chronology-preserving expansion. -/
theorem packRow_decode (rs : List (TeamRecords.Record (Word w))) (hf) :
    (packRow rs hf).map WordRecord.record = rs.flatMap TeamRecords.pair := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [packRow, wordPair_decode, ih]

/-- Row-major packed record array. Missing positions within a block, and addresses past
the last virtual block, have the unique empty slot. -/
def rowInput (e : ℕ) (rows : Word d → List (WordRecord w)) (i : ℕ) : Option (WordRecord w) :=
  if hv : i / 2^(2+e) < 2^d then (rows ⟨i / 2^(2+e), hv⟩)[i % 2^(2+e)]? else none

private theorem rowInput_at (rows : Word d → List (WordRecord w)) (v : Word d)
    (i : Word (2+e)) : block (2+e) v.val (rowInput e rows) i = (rows v)[i.val]? := by
  simp [block, rowInput, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt i.isLt,
    Nat.mul_comm v.val, Nat.mod_eq_of_lt i.isLt, v.isLt]

/-- After closing the local pair buffer the physical post-pass reads its bytes verbatim. -/
theorem rawBlock_eq_emitted (hw : 2 ≤ w) (rows : Word d → List (WordRecord w)) (v : Word d) :
    rawBlock hw e v (rowInput e rows) = SortReplay.emittedBlock hw e (rows v) := by
  funext i
  rw [rawBlock, rowInput_at]
  rfl

private theorem row_occupied (rows : Word d → List (WordRecord w)) (v : Word d)
    (hfit : (rows v).length ≤ 4*2^e) :
    (List.ofFn (block (2+e) v.val (wire (rowInput e rows)))).filterMap OrderedSlot.record =
      (rows v).map WordRecord.record := by
  have eq : block (2+e) v.val (wire (rowInput e rows)) = fun i =>
      OrderedSlot.mk (((RecordBuffer.slots (2^e) (rows v)) (recordPosition e i)).map WordRecord.record) := by
    funext i
    apply congrArg OrderedSlot.mk
    apply congrArg (Option.map WordRecord.record)
    exact rowInput_at rows v i
  rw [eq, List.ofFn_congr (record_width e)]
  have hl : (List.ofFn fun i : Fin (4*2^e) =>
      OrderedSlot.mk (((RecordBuffer.slots (2^e) (rows v)) i).map WordRecord.record)) =
      (List.ofFn (RecordBuffer.slots (2^e) (rows v))).map
        (fun r => OrderedSlot.mk (r.map WordRecord.record)) := by rw [List.map_ofFn]; rfl
  change (List.ofFn fun i : Fin (4*2^e) =>
    OrderedSlot.mk (((RecordBuffer.slots (2^e) (rows v)) i).map WordRecord.record)).filterMap _ = _
  rw [hl, RecordBuffer.slots_list _ _ hfit, List.filterMap_map]
  simp [List.filterMap_append, List.filterMap_map]

/-- Recover every active slot exactly once and erase all padding in the global input. -/
theorem occupied_rowInput (rows : Word d → List (WordRecord w)) (hfit : ∀ v, (rows v).length ≤ 4*2^e) :
    occupied ((2+e)+d) (rowInput e rows) = (List.ofFn rows).flatten.map WordRecord.record := by
  rw [occupied, ← flatten_ofFn_blocks, List.filterMap_flatten, List.map_flatten]
  simp only [List.map_ofFn, Function.comp_def, row_occupied rows _ (hfit _)]

/-- The layout assigns each real processor its own original row and every virtual padding
processor an empty row. -/
def padRows {r : ℕ} {α : Type*} (rows : Fin r → List α) (v : Word (Nat.clog 2 r)) : List α :=
  if hv : v.val < r then rows ⟨v.val, hv⟩ else []

/-- Power-of-two padding adds no occupied records to the chronological concatenation. -/
theorem flatten_padRows {r : ℕ} {α : Type*} (rows : Fin r → List α) :
    (List.ofFn (padRows rows)).flatten = (List.ofFn rows).flatten := by
  let extra := 2 ^ Nat.clog 2 r - r
  have heq : 2 ^ Nat.clog 2 r = r+extra := by have := Nat.le_pow_clog (b := 2) (by decide) r; dsimp [extra]; omega
  rw [List.ofFn_congr heq, List.ofFn_add, List.flatten_append]
  have lhs : (fun i : Fin r => padRows rows (Fin.cast heq.symm (Fin.castAdd extra i))) = rows := by
    funext i; simp [padRows, i.isLt]
  have rhs : (fun i : Fin extra => padRows rows (Fin.cast heq.symm (Fin.natAdd r i))) =
      fun _ => [] := by funext i; simp [padRows]
  have he : ∀ k : ℕ, (List.replicate k ([] : List α)).flatten = [] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  simp only [rhs, List.ofFn_const, he, List.append_nil]
  exact congrArg (fun f : Fin r → List α => (List.ofFn f).flatten) lhs

/-- Per-processor raw memory sort, for any positive number of real processors. No
permutation of packed physical slots is required as a premise. Only the chronology
of the locally emitted probes is compared with the original RAM path. -/
theorem existsUnique_rowBits {r : ℕ} (hw : 2 ≤ w) (hc : 2^(Nat.clog 2 r)*2^e < 2^w)
    (rows : Fin r → List (TeamRecords.Record (Word w))) (hf : ∀ v, ∀ z ∈ rows v, ProbeFits z)
    (hfit : ∀ v, 2*(rows v).length ≤ 4*2^e)
    {es : List (TeamRecords.Access (Word w))} {rs : List (TeamRecords.Record (Word w))}
    (he : TeamRecords.Matches es rs) (ht : TeamRecords.Timed es)
    (hp : rs.Perm (List.ofFn rows).flatten) (t : ℕ) (hclock : siteBudget (Nat.clog 2 r) e w ≤ t) :
    let bytes := rowInput e (padRows (fun v => packRow (rows v) (hf v)))
    (∃! a : Fields (Nat.clog 2 r) e w, ∀ v,
      program.body.count (fun _ _ => 0) t (siteInput hw a v bytes) = 1) ↔
      rs = TeamRecords.transcript (fun _ => 0) es := by
  let packed := fun v => packRow (rows v) (hf v)
  let virtual := padRows packed
  have cap (v) : (virtual v).length ≤ 4*2^e := by
    by_cases hv : v.val < r
    · simpa [virtual, padRows, hv, packed, length_packRow] using hfit ⟨v.val,hv⟩
    · simp [virtual, padRows, hv]
  have hp' : (rs.flatMap TeamRecords.pair).Perm (occupied ((2+e)+Nat.clog 2 r) (rowInput e virtual)) := by
    rw [occupied_rowInput virtual cap, flatten_padRows, List.map_flatten]
    have eq : ((List.ofFn rows).flatten.flatMap TeamRecords.pair) =
        ((List.ofFn packed).map (List.map WordRecord.record)).flatten := by
      simp only [List.flatMap_def, List.map_flatten, List.map_ofFn, Function.comp_def, packed,
        packRow_decode, List.flatten_flatten]
    rw [← eq]
    exact hp.flatMap (fun _ _ => .refl _)
  exact existsUnique_bits_iff_transcript hw hc (rowInput e virtual) he ht hp' t hclock

end TeamTapeSorting

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeSortingLanes
section
/-! # Checking two virtual sorting blocks on one processor

The primary block always runs. On processors assigned a second, initially empty block,
an accepting halt of the first checker transfers to the second. A rejection terminates
immediately. The two sets of stacks are disjoint, so both terminal decisions are checked
on the same raw physical assignment, and the two clocks add.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting.Lanes

open VPVNP RAMTape

def onAccept {K Q : Type} (r : Routine K Q) : Routine K Q where
  entry := r.entry
  code q := match r.code q with
    | .halt true => .goto none
    | op => op

private theorem return_count {K Q : Type} [DecidableEq K] (r : Routine K Q)
    (n m weight : ℕ) (q : Option Q) (s : Stacks K) (hc : r.AllStopsFrom (fun _ _ => False) n q s)
    (c : ℕ → Stacks K → ℕ) (hnext : ∀ t ≥ m, ∀ z, c t z = weight) :
    (onAccept r).countFrom c (n+m) q s = r.countFrom (fun _ _ => 0) n q s * weight := by
  induction n generalizing q s with
  | zero => cases q <;> exact hc.elim
  | succ n ih =>
    cases q with
    | none => exact hc.elim
    | some q =>
      rw [Nat.succ_add, Routine.countFrom, Routine.countFrom]
      simp only [Routine.AllStopsFrom] at hc
      cases op : r.code q with
      | halt b => cases b <;> simp [onAccept, op, hnext _ (Nat.le_add_left ..)]
      | choose l u =>
        simp only [onAccept, op] at hc ⊢
        exact (congrArg₂ (·+·) (ih _ _ hc.1) (ih _ _ hc.2)).trans (Nat.add_mul ..).symm
      | _ => simp only [onAccept, op] at hc ⊢; exact ih _ _ hc

private theorem return_stops {K Q : Type} [DecidableEq K] (r : Routine K Q)
    (n m : ℕ) (q : Option Q) (s : Stacks K) (hc : r.AllStopsFrom (fun _ _ => False) n q s)
    (c : ℕ → Stacks K → Prop) (hnext : ∀ t ≥ m, ∀ z, c t z) :
    (onAccept r).AllStopsFrom c (n+m) q s := by
  induction n generalizing q s with
  | zero => cases q <;> exact hc.elim
  | succ n ih =>
    cases q with
    | none => exact hc.elim
    | some q =>
      rw [Nat.succ_add, Routine.AllStopsFrom]
      simp only [Routine.AllStopsFrom] at hc
      cases op : r.code q with
      | halt b => cases b <;> simp [onAccept, op, hnext _ (Nat.le_add_left ..)]
      | choose l u => simp only [onAccept, op] at hc ⊢; exact ⟨ih _ _ hc.1, ih _ _ hc.2⟩
      | _ => simp only [onAccept, op] at hc ⊢; exact ih _ _ hc

variable {K : Type} [DecidableEq K]

/-- Sequential conjunction of two closed finite checkers on distinct banks, with the
accepting first checker handing off normally to the second. -/
def both (r : FiniteRoutine K) : FiniteRoutine (Bool × K) :=
  ((FiniteRoutine.ofRoutine (onAccept r.body)).onPorts (Prod.mk false)).followedBy
    (r.onPorts (Prod.mk true))

/-- On an owner of two virtual blocks the two observed path counts multiply, and all
branches finish within the sum of the clocks. Counts are uniform over caller continuations. -/
theorem both_spec (r : FiniteRoutine K) (s : Stacks (Bool × K)) (n m a b : ℕ)
    (hfirst : (∀ c, r.body.count c n (s ∘ Prod.mk false) = a) ∧
      (∀ c, r.body.AllStops c n (s ∘ Prod.mk false)))
    (hsecond : ∀ t ≥ m, (∀ c, r.body.count c t (s ∘ Prod.mk true) = b) ∧
      (∀ c, r.body.AllStops c t (s ∘ Prod.mk true))) :
    (∀ c, (both r).body.count c (n+m) s = a*b) ∧ (∀ c, (both r).body.AllStops c (n+m) s) := by
  have inj (flag : Bool) : Function.Injective (Prod.mk flag : K → Bool × K) := fun _ _ h => (Prod.mk.inj h).2
  have rest (z : Stacks K) : installStacks (Prod.mk false) s z ∘ Prod.mk true = s ∘ Prod.mk true := by
    funext k
    exact installStacks_outside _ _ (by simp)
  constructor
  · intro c
    change (((FiniteRoutine.ofRoutine (onAccept r.body)).onPorts (Prod.mk false)).body.followedBy
      (r.onPorts (Prod.mk true)).body).count c (n+m) s = _
    rw [Routine.count_followedBy, FiniteRoutine.count_onPorts _ _ (inj false)]
    exact (return_count r.body n m b _ _ (hfirst.2 _) _ (fun t ht z => by
      rw [FiniteRoutine.count_onPorts _ _ (inj true), rest]
      exact (hsecond t ht).1 _)).trans (congrArg (· * b) (hfirst.1 _))
  · intro c
    change (((FiniteRoutine.ofRoutine (onAccept r.body)).onPorts (Prod.mk false)).body.followedBy
      (r.onPorts (Prod.mk true)).body).AllStops c (n+m) s
    rw [Routine.allStops_followedBy, FiniteRoutine.allStops_onPorts _ _ (inj false)]
    apply return_stops r.body n m _ _ (hfirst.2 _)
    intro t ht z
    rw [FiniteRoutine.allStops_onPorts _ _ (inj true), rest]
    exact (hsecond t ht).2 _

attribute [local instance] TeamTapeSorting.portDecidableEq

/-- In particular the paired read/write checker validates both sorted blocks, including
the extra block at a non-power-of-two team size, in twice the single-block time. -/
theorem pairedSites {d e w : ℕ} (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w)
    (fields : TeamTapeSorting.Fields d e w) (v₀ v₁ : BurstRAM.Word d)
    (x : ℕ → Option (RAMSerialization.WordRecord w)) (t : ℕ) (ht : siteBudget d e w ≤ t) :
    let s : Stacks (Bool × TeamTapeSorting.Port) := fun p => siteInput hw fields (if p.1 then v₁ else v₀) x p.2
    let ok (v : BurstRAM.Word d) := FormatAt hw hc fields v ∧
      BurstRAM.MemoryAt (memory hw hc fields) v (RAMSort.block (2+e) v.val (wire x))
    (∀ c, (both TeamTapeSorting.program).body.count c (t+t) s =
        @ite ℕ (ok v₀ ∧ ok v₁) (Classical.propDecidable _) 1 0) ∧
      (∀ c, (both TeamTapeSorting.program).body.AllStops c (t+t) s) := by
  classical
  intro s ok
  have h₀ := program_spec hw hc fields v₀ x t ht
  have h₁ (u) (hu : t ≤ u) := program_spec hw hc fields v₁ x u (ht.trans hu)
  obtain ⟨h, stops⟩ := both_spec TeamTapeSorting.program s t t _ _ h₀ h₁
  refine ⟨fun c => (h c).trans ?_, stops⟩
  change (@ite ℕ (ok v₀) (Classical.propDecidable _) 1 0) *
    (@ite ℕ (ok v₁) (Classical.propDecidable _) 1 0) = _
  by_cases h₀ : ok v₀ <;> by_cases h₁ : ok v₁ <;> simp [h₀, h₁]

end TeamTapeSorting.Lanes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRouteCut
section
/-! # Routing a processor's interior bits to its physical sort registers

A real owner handles at most two virtual blocks. For each block the routing stream
contains its previous record, sent record, and the Batcher send/receive bits in schedule
order. The cutter stages these disjoint fields while retaining the rest of the stream and
all registers of the processor's initialization and instruction verifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape

/-- Input parser and initialized record buffer, public comparison-bit count, input-cutter
workspaces, and two post-pass banks for the virtual blocks of a single owner. -/
inductive Port where
  | entry (p : TeamTapeInput.Entry.Port)
  | suffixSize
  | work (p : InputPort)
  | post (lane : Bool) (p : SitePost.Port)
  deriving DecidableEq, Fintype

/-- The actual interior link stream retained by the input splitter. -/
abbrev source : Port := .entry (.inl (.cut .incident))

/-- The preserved padded address word also supplies the sorter-word width. -/
abbrev widthSource : Port := .entry (.inr .start)

abbrev count := Port.work .count
abbrev scratch := Port.work .tmp

/-- Three serialized fields of one virtual post-pass. -/
inductive Field where
  | previous | sent | comparisons
  deriving DecidableEq

/-- The exact post-pass destination used by the boundary and sorting checks. -/
def Field.sink : Field → SitePost.Port
  | .previous => SitePost.previousPort
  | .sent => SitePost.sentPort
  | .comparisons => SitePost.incidentPort

/-- Width source for a boundary field or comparison payload. -/
def template : Field → Port
  | .previous | .sent => widthSource
  | .comparisons => .suffixSize

/-- A boundary field has five words; a comparison payload uses one bit tally. -/
def copies : Field → ℕ
  | .previous | .sent => 5
  | .comparisons => 1

def marks (f : Field) : ℕ → FiniteRoutine Port
  | 0 => .ret
  | k+1 => (WordCopy.mapWord scratch count (fun _ => true) (template f)).followedBy (marks f k)

private theorem marks_runs (f : Field) (k : ℕ) (s : Stacks Port) (hs : s scratch = []) :
    (marks f k).Runs (k*(5*(s (template f)).length+2)+1) s
      (Function.update s count (List.replicate (k*(s (template f)).length) true ++ s count)) := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, List.nil_append, Function.update_eq_self]
    exact Routine.runs_ret s
  | succ k ih =>
    let L := (s (template f)).length
    let mid := Function.update s count (List.replicate L true ++ s count)
    have h₁ : (WordCopy.mapWord scratch count (fun _ => true) (template f)).Runs (5*L+2) s mid := by
      simpa [mid,L,List.map_const'] using WordCopy.mapWord_run scratch count (fun _ => true)
        (by cases f <;> decide : template f ≠ scratch) (by cases f <;> decide) (by decide) s hs
    have h₂ := ih mid (by simpa [mid] using hs)
    have eq : mid (template f) = s (template f) := by cases f <;> rfl
    rw [eq] at h₂
    change (marks f k).Runs (k*(5*L+2)+1) mid
      (Function.update mid count (List.replicate (k*L) true ++ mid count)) at h₂
    change (marks f (k+1)).Runs ((k+1)*(5*L+2)+1) s
      (Function.update s count (List.replicate ((k+1)*L) true ++ s count))
    rw [show (k+1)*(5*L+2)+1 = (5*L+2)+(k*(5*L+2)+1) by ring, Nat.succ_mul k L, List.replicate_add]
    simpa only [marks, mid, Function.update_self, Function.update_idem, List.append_assoc]
      using h₁.followedBy h₂

def readerPorts (lane : Bool) (f : Field) : InputPort → Port
  | .input => source
  | .header => .post lane f.sink
  | p => .work p

private theorem reader_inj (lane : Bool) (f : Field) : Function.Injective (readerPorts lane f) := by
  intro i j h; cases i <;> cases j <;> simp_all [readerPorts]

/-- Extract one raw field in its original bit order; the sizes of endpoint records are five
times the physical word width. -/
def take (lane : Bool) (f : Field) : FiniteRoutine Port :=
  (marks f (copies f)).followedBy
    ((FiniteRoutine.ofRoutine (InputReader.readField .header)).onPorts (readerPorts lane f))

/-- Full poststate after one extraction. This specifies exactly which two stacks change. -/
def putField (s : Stacks Port) (lane : Bool) (f : Field) (data suffix : List Bool) : Stacks Port :=
  Function.update (Function.update s source suffix) (.post lane f.sink)
    (data ++ s (.post lane f.sink))

/-- Bound-independent run on arbitrary raw bits, including malformed record tags. -/
theorem take_runs (lane : Bool) (f : Field) (s : Stacks Port) (data suffix : List Bool)
    (hin : s source = data ++ suffix) (hlen : data.length = copies f * (s (template f)).length)
    (hc : s count = []) (ht : s scratch = []) :
    (take lane f).Runs (10*data.length+2*copies f+3) s (putField s lane f data suffix) := by
  let mid := Function.update s count (List.replicate data.length true)
  have hm := marks_runs f (copies f) s ht
  rw [← hlen, hc, List.append_nil] at hm
  have hd := InputReader.readField_runs (mid ∘ readerPorts lane f) .header data suffix hin
    (by change mid count = _; exact Function.update_self ..) ht
  have hr : ((FiniteRoutine.ofRoutine (InputReader.readField .header)).onPorts (readerPorts lane f)).Runs
      (5*data.length+2) mid (putField s lane f data suffix) := by
    apply (FiniteRoutine.ofRoutine (InputReader.readField .header)).runs_onPorts_framed (reader_inj lane f) hd
    · intro p; rfl
    · intro p
      cases p <;> simp [putField, InputReader.fieldResult, InputReader.Field.counter, InputReader.Field.output,
        readerPorts, mid, hc]
    · intro p hp
      have h₁ : p ≠ source := fun e => hp .input e.symm
      have h₂ : p ≠ .post lane f.sink := fun e => hp .header e.symm
      have h₃ : p ≠ count := fun e => hp .count e.symm
      simp [putField,mid,h₁,h₂,h₃]
  have he : copies f*(5*(s (template f)).length+2)+1+(5*data.length+2) =
      10*data.length+2*copies f+3 := by rw [hlen]; ring
  simpa only [take, he] using hm.followedBy hr

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRoute
section
/-! # Extracting the Batcher and boundary fields of the virtual blocks at a real owner

The comparison suffix has exactly forty bits per bucket unit, word bit, and cross-site
sorting layer. The two boundary records each have five words. Absent boundaries use the
canonical zero clamp. All supplied link bits are data for the actual post-pass, including
malformed encodings. A real owner with two virtual blocks uses the same cutter twice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape RAMLayout RAMBoundary TeamTapeSorting
open RAMTape.Boundary (recordBytes)

variable {d e w : ℕ}

/-- Comparator suffix in the exact layer/direction/record/bit order inspected by SitePost. -/
def comparisonBits (a : Fields d e w) (v : Word d) : List Bool :=
  (List.ofFn (incidentBits (embedFields a) v)).drop (16*w)

/-- Public size of the comparison payload, in bits. -/
def comparisonSize (d e w : ℕ) : ℕ := 40*2^e*w*(d+1).choose 2

@[simp] theorem comparisonBits_length (a : Fields d e w) (v : Word d) :
    (comparisonBits a v).length = comparisonSize d e w := by
  simp [comparisonBits, width_eq, comparisonSize]

/-- Serialized virtual-block link segment cut from the owner's interior stream. -/
def rowBits (a : Fields d e w) (v : Word d) : List Bool :=
  recordBytes (incoming a v) ++ (recordBytes (outgoing a v) ++ comparisonBits a v)

@[simp] theorem rowBits_length (a : Fields d e w) (v : Word d) :
    (rowBits a v).length = 10*w + comparisonSize d e w := by simp [rowBits]; omega

/-- Consume precisely one virtual block's routing segment. -/
def row (lane : Bool) : FiniteRoutine Port :=
  ((take lane .previous).followedBy (take lane .sent)).followedBy (take lane .comparisons)

/-- All time for the physical field cutters, including formation of their unary counters. -/
def rowTime (w L : ℕ) := 100*w+10*L+31

/-- The source advances, the three post-pass ports receive their bit streams, and all
other stacks keep their exact contents. -/
def routed (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool) (s : Stacks Port) : Stacks Port :=
  let prev := recordBytes (incoming a v)
  let sent := recordBytes (outgoing a v)
  let cmp := comparisonBits a v
  let x := putField s lane .previous prev (sent ++ (cmp ++ rest))
  let y := putField x lane .sent sent (cmp ++ rest)
  putField y lane .comparisons cmp rest

/-- Starting from any raw assignment, this virtual site receives exactly its predecessor,
successor and comparator payloads. A trailing second virtual block or any other fields
remain available to the owner's continuation. -/
theorem row_runs (lane : Bool) (a : Fields d e w) (v : Word d) (s : Stacks Port) (rest : List Bool)
    (hin : s source = rowBits a v ++ rest) (hw : (s widthSource).length = w)
    (hc : (s .suffixSize).length = comparisonSize d e w) (hmarks : s (.work .count) = [])
    (ht : s (.work .tmp) = []) :
    (row lane).Runs (rowTime w (comparisonSize d e w)) s (routed lane a v rest s) := by
  let prev := recordBytes (incoming a v)
  let sent := recordBytes (outgoing a v)
  let cmp := comparisonBits a v
  let x := putField s lane .previous prev (sent ++ (cmp ++ rest))
  let y := putField x lane .sent sent (cmp ++ rest)
  have h₁ := take_runs lane .previous s prev (sent ++ (cmp ++ rest))
    (by simpa [rowBits,prev,sent,cmp,List.append_assoc] using hin)
    (by simp [copies,template,prev,hw]) hmarks ht
  have h₂ := take_runs lane .sent x sent (cmp ++ rest)
    (by simp [x,putField]) (by simp [copies,template,x,putField,sent,hw])
    (by simpa [x,putField] using hmarks) (by simpa [x,putField] using ht)
  have h₃ := take_runs lane .comparisons y cmp rest
    (by simp [y,putField]) (by simp [copies,template,y,x,putField,cmp,hc])
    (by simpa [y,x,putField] using hmarks) (by simpa [y,x,putField] using ht)
  have h := (h₁.followedBy h₂).followedBy h₃
  simp only [prev,sent,cmp, Boundary.length_recordBytes,comparisonBits_length,copies] at h
  convert h using 1 <;> first | rfl | (unfold rowTime; omega)

/-- The source and public layout after routing. -/
theorem routed_frame (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool) (s : Stacks Port) :
    routed lane a v rest s source = rest ∧ routed lane a v rest s widthSource = s widthSource ∧
    routed lane a v rest s .suffixSize = s .suffixSize ∧
    ∀ p, routed lane a v rest s (.work p) = s (.work p) := by simp [routed, putField]

/-- Each named sorting port receives exactly its field. These equations allow the verifier
to identify its initial bank after a raw extraction, even when boundary tags are malformed. -/
theorem routed_fields (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool) (s : Stacks Port) :
    let r := routed lane a v rest s
    r (.post lane SitePost.previousPort) = recordBytes (incoming a v) ++ s (.post lane SitePost.previousPort) ∧
    r (.post lane SitePost.sentPort) = recordBytes (outgoing a v) ++ s (.post lane SitePost.sentPort) ∧
    r (.post lane SitePost.incidentPort) = comparisonBits a v ++ s (.post lane SitePost.incidentPort) := by
  have h₁ : SitePost.incidentPort ≠ SitePost.previousPort := by decide
  have h₂ : SitePost.incidentPort ≠ SitePost.sentPort := by decide
  have h₃ : SitePost.sentPort ≠ SitePost.previousPort := by decide
  simp [routed, putField, Field.sink, h₁, h₂, h₃, h₁.symm, h₂.symm, h₃.symm]

/-- If two virtual blocks share an owner, one table dispatches their separate field banks
in succession. -/
def twoRows : FiniteRoutine Port := (row false).followedBy (row true)

/-- The two fields of each boundary and all Batcher records reach the correct virtual banks
with the same uniform clock, leaving any unrelated routing suffix in place. -/
theorem twoRows_runs (a : Fields d e w) (first second : Word d) (s : Stacks Port) (rest : List Bool)
    (hin : s source = rowBits a first ++ (rowBits a second ++ rest)) (hw : (s widthSource).length = w)
    (hc : (s .suffixSize).length = comparisonSize d e w) (hmarks : s (.work .count) = [])
    (ht : s (.work .tmp) = []) :
    twoRows.Runs (2*rowTime w (comparisonSize d e w)) s
      (routed true a second rest (routed false a first (rowBits a second ++ rest) s)) := by
  have h₁ := row_runs false a first s _ hin hw hc hmarks ht
  obtain ⟨hsource,hwidth,hsize,hwork⟩ := routed_frame false a first (rowBits a second ++ rest) s
  have h₂ := row_runs true a second _ rest hsource (hwidth ▸ hw) (hsize ▸ hc)
    ((hwork .count).trans hmarks) ((hwork .tmp).trans ht)
  simpa only [twoRows, two_mul] using h₁.followedBy h₂

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRouteSize
section
/-! # Decoding the public comparator suffix size on the saved literal

The row cutter obtains its sole extra numerical parameter from a tagged binary field
immediately following the public buffer parameters. Its unary working tally is constructed
by the same finite binary-to-tally table used by the physical input splitter. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape TeamTapeSorting

/-- Install the existing public-length reader in the parser's scratch bank, directing its
decoded unary output to the comparator size register. -/
def sizePort : TeamTapeInput.Port → Port
  | .cut .incidentCount => .suffixSize
  | p => .entry (.inl p)

private theorem sizePort_inj : Function.Injective sizePort := by
  intro i j h
  rcases i with i | i | _ | _ | _ <;> rcases j with j | j | _ | _ | _ <;>
    first | cases i <;> cases j <;> simp_all [sizePort] | cases i <;> simp_all [sizePort] |
      cases j <;> simp_all [sizePort] | simp_all [sizePort]

/-- Read the next tagged parameter from the still-retained literal prefix. -/
def readSize : FiniteRoutine Port := (TeamTapeInput.readLength .routing).onPorts sizePort

/-- Public binary parameter as it is written on the processor's literal tape. -/
def sizeBits (n d e w : ℕ) : List Bool :=
  Evaluator.InputBank.fieldBits (TeamTapeInput.digits n (comparisonSize d e w))

/-- After reading the tagged length, the literal remainder is preserved, the unary count
matches the actual Batcher suffix, and all other parser registers remain in place. -/
theorem readSize_runs (n d e w : ℕ) (hsize : comparisonSize d e w ≤ n)
    (s : Stacks Port) (rest : List Bool)
    (hin : s (.entry (.inl (.peek .input))) = sizeBits n d e w ++ rest)
    (hb : s (.entry (.inl .bits)) = []) (hh : s (.entry (.inl .high)) = [])
    (hs : s (.entry (.inl .scratch)) = []) (hc : s .suffixSize = []) :
    ∃ t ≤ 7*comparisonSize d e w + 9*Nat.clog 2 (n+1)+3,
      readSize.Runs t s (Function.update (Function.update s (.entry (.inl (.peek .input))) rest)
        .suffixSize (List.replicate (comparisonSize d e w) true)) := by
  let L := comparisonSize d e w
  let bs := TeamTapeInput.digits n L
  let out := Function.update (Function.update s (.entry (.inl (.peek .input))) rest) .suffixSize (List.replicate L true)
  obtain ⟨t,ht,run⟩ := TeamTapeInput.readLength_runs .routing (s ∘ sizePort) bs rest hin hb hh hs hc
  have eq : TapeWord.value bs = L := TeamTapeInput.digits_value hsize
  rw [eq] at ht run
  have hl : bs.length = Nat.clog 2 (n+1) := length_wordBits _
  rw [hl] at ht
  refine ⟨t,ht,?_⟩
  apply (TeamTapeInput.readLength .routing).runs_onPorts_framed sizePort_inj run
  · intro i; rfl
  · intro i; rcases i with i | i | _ | _ | _ <;> first | cases i <;> rfl | rfl
  · intro i hi
    have h₁ : i ≠ .entry (.inl (.peek .input)) := fun e => hi (.peek .input) e.symm
    have h₂ : i ≠ .suffixSize := fun e => hi (.cut .incidentCount) e.symm
    simp [h₁,h₂]

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamContractionWiresSort
section
/-! # Exact wire positions of the virtual sorting exchanges

There is one variable per internal boundary-record bit and one per source/layer/block bit.
The opposite endpoint names the same XOR-partner send. Missing boundary ports are physical
zero fields and introduce no summation variable. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Wires

open VPVNP BurstRAM RAMLayout RAMTape RAMSerialization RAMBoundary
open TeamTapeSorting (Fields embedFields incoming outgoing)
open TeamTapeInputRoute (comparisonSize comparisonBits rowBits)
open RAMTape.Boundary (recordBytes)

/-- One actual sender for each physical sorting or interblock boundary bit. -/
abbrev SortEdge (d e W : ℕ) :=
  (Fin (2^d-1) × Fin (5*W)) ⊕ (Layer d × (Word d × Fin (blockBits (2^e) W)))

variable {d e W : ℕ}

/-- Unrestricted assignments to precisely the real sorting wires are in bijection with
the two typed families of raw fields, including invalid record tags. -/
def sortEquiv : (SortEdge d e W → Bool) ≃ Fields d e W where
  toFun f := (fun u => (arrayBits 5 W).symm (fun i => f (.inl (u,i))),
    fun l v j => f (.inr (l,v,j)))
  invFun a
    | .inl (u,j) => arrayBits 5 W (a.1 u) j
    | .inr (l,v,j) => a.2 l v j
  left_inv f := by
    funext i; rcases i with ⟨u,j⟩ | ⟨l,v,j⟩
    · change arrayBits 5 W ((arrayBits 5 W).symm _) j = _
      rw [Equiv.apply_symm_apply]
    · rfl
  right_inv a := by
    apply Prod.ext
    · funext u; exact (arrayBits 5 W).symm_apply_apply _
    · rfl

/-- Incoming predecessor and outgoing successor boundary slots, including their zero clamps. -/
def boundarySlot (before : Bool) (v : Word d) (j : Fin (5*W)) : Option (SortEdge d e W) :=
  if before then
    if h : 0 < v.val then some (.inl (⟨v.val-1,by have := v.isLt; omega⟩,j)) else none
  else if h : v.val+1 < 2^d then some (.inl (⟨v.val,by omega⟩,j)) else none

private theorem recordBytes_raw (s : Fin 5 → Word W) :
    recordBytes s = List.ofFn (arrayBits 5 W s) := by
  have h := (SuccessorFields.raw_eq_flatten_words (arrayBits 5 W s)).symm
  simpa only [Boundary.recordBytes,Boundary.recordWords,Equiv.symm_apply_apply] using h

private theorem zeros_at (i : Fin (5*W)) : arrayBits 5 W (fun _ => 0) i = false := by
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [arrayBits_at,wordBits_zero]

private theorem boundary_read (f : SortEdge d e W → Bool) (before : Bool) (v : Word d) :
    List.ofFn (fun j => (boundarySlot before v j).elim false f) =
      recordBytes (if before then incoming (sortEquiv f) v else outgoing (sortEquiv f) v) := by
  rw [recordBytes_raw]
  apply congrArg List.ofFn
  funext i
  cases before
  · by_cases h : v.val+1 < 2^d
    · simp [boundarySlot,TeamTapeSorting.outgoing,h,sortEquiv]
    · simp [boundarySlot,TeamTapeSorting.outgoing,h,zeros_at]
  · by_cases h : 0 < v.val
    · simp [boundarySlot,incoming,h,sortEquiv]
    · simp [boundarySlot,incoming,h,zeros_at]

def incidentIndex (i : Fin (comparisonSize d e W)) : Fin (width d (2^e) W) :=
  ⟨16*W+i.val, by rw [width_eq]; exact Nat.add_lt_add_left i.isLt _⟩

/-- Each retained comparator bit refers to the sending site in its physical XOR exchange. -/
def comparisonSlot (v : Word d) (i : Fin (comparisonSize d e W)) : Option (SortEdge d e W) :=
  match (offset d (2^e) W).symm (incidentIndex i) with
  | .inl _ => none
  | .inr (l,dir,j) => some (.inr (l,if dir = 0 then v else l.partner v,j))

private theorem comparison_at (f : SortEdge d e W → Bool) (v : Word d) (i : Fin (comparisonSize d e W)) :
    (comparisonSlot v i).elim false f = incidentBits (embedFields (sortEquiv f)) v (incidentIndex i) := by
  generalize hk : (offset d (2^e) W).symm (incidentIndex i) = k
  have he : offset d (2^e) W k = incidentIndex i := by rw [← hk,Equiv.apply_symm_apply]
  unfold comparisonSlot
  rw [hk,← he,incidentBits_offset]
  rcases k with ⟨dir,j⟩ | ⟨l,dir,j⟩
  · have hval := congrArg Fin.val he
    rw [offset_successor] at hval
    change 8*W*dir.val+j.val = 16*W+i.val at hval
    have hj := j.isLt
    fin_cases dir <;> simp only [Nat.mul_zero,Nat.mul_one] at hval <;> omega
  · fin_cases dir
    · exact (incident_send (embedFields (sortEquiv f)) (.inr (l,v,j))).symm
    · exact (incident_receive_sort (embedFields (sortEquiv f)) l v j).symm

private theorem comparisons_read (f : SortEdge d e W → Bool) (v : Word d) :
    List.ofFn (fun i => (comparisonSlot v i).elim false f) = comparisonBits (sortEquiv f) v := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi' : i < comparisonSize d e W := by simpa using hi
    simp only [List.getElem_ofFn,comparisonBits,List.getElem_drop]
    exact comparison_at f v ⟨i,hi'⟩

/-- Literal slot names for one virtual bank in exactly the order read by the physical
sorter, including the predecessor and successor record fields. -/
def sortSlots (v : Word d) : List (Option (SortEdge d e W)) :=
  List.ofFn (boundarySlot true v) ++ (List.ofFn (boundarySlot false v) ++ List.ofFn (comparisonSlot v))

/-- Real boundary fields and raw comparator messages are recovered from one assignment
of the actual physical wires. -/
theorem sortSlots_read (f : SortEdge d e W → Bool) (v : Word d) :
    (sortSlots v).map (fun k => k.elim false f) = rowBits (sortEquiv f) v := by
  simp only [sortSlots,List.map_append,List.map_ofFn,Function.comp_def,rowBits]
  rw [boundary_read f true v,boundary_read f false v,comparisons_read]
  rfl

@[simp] theorem sortSlots_length (v : Word d) :
    (sortSlots v : List (Option (SortEdge d e W))).length = 10*W+comparisonSize d e W := by
  simp [sortSlots]; omega

end TeamContraction.Wires

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRouteBank
section
/-! # Identification of the extracted bit fields with the physical sorting bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape RAMLayout RAMBoundary TeamTapeSorting
open RAMTape.Boundary (recordBytes blockBytes)

variable {d e w : ℕ}

/-- Only the parser's retained incident source and the three specified post-pass ports
can change. This also frames the complete ordinary RAM and private-call verification. -/
theorem routed_other (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool) (s : Stacks Port)
    (k : Port) (hi : k ≠ source) (hp : k ≠ .post lane SitePost.previousPort)
    (hs : k ≠ .post lane SitePost.sentPort) (hc : k ≠ .post lane SitePost.incidentPort) :
    routed lane a v rest s k = s k := by simp [routed,putField,Field.sink,hi,hp,hs,hc]

/-- A complete sorting bank with its three routed fields initially vacant becomes the
bank of the original post-pass, bit for bit. -/
theorem routed_post_bank (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool)
    (s : Stacks Port) (slots : ℕ) (addr block flags : List Bool)
    (hbank : s ∘ Port.post lane = SitePost.rawBank d w slots addr block [] flags [] []) :
    routed lane a v rest s ∘ Port.post lane = SitePost.rawBank d w slots addr block
      (comparisonBits a v) flags (recordBytes (incoming a v)) (recordBytes (outgoing a v)) := by
  have he (i : SitePost.Port) : s (.post lane i) = SitePost.rawBank d w slots addr block [] flags [] [] i :=
    congrFun hbank i
  obtain ⟨hprev,hsent,hcmp⟩ := routed_fields lane a v rest s
  funext i
  by_cases hp : i = SitePost.previousPort
  · subst i; rw [he, show SitePost.rawBank d w slots addr block [] flags [] [] SitePost.previousPort = [] from rfl, List.append_nil] at hprev; exact hprev
  by_cases ho : i = SitePost.sentPort
  · subst i; rw [he, show SitePost.rawBank d w slots addr block [] flags [] [] SitePost.sentPort = [] from rfl, List.append_nil] at hsent; exact hsent
  by_cases hc : i = SitePost.incidentPort
  · subst i; rw [he, show SitePost.rawBank d w slots addr block [] flags [] [] SitePost.incidentPort = [] from rfl, List.append_nil] at hcmp; exact hcmp
  rw [Function.comp_apply, routed_other _ _ _ _ _ _ (by simp) (by simpa) (by simpa) (by simpa), he]
  rcases i with (c | (((r|z)|o)|u)) | extra
  · cases c <;> rfl
  · cases r <;> first | rfl | exact (hc rfl).elim
  · cases z <;> rfl
  · cases o <;> rfl
  · cases u; rfl
  · cases extra <;> first | rfl | exact (hp rfl).elim | exact (ho rfl).elim

/-- After routing, the concrete post-pass bank is precisely the typed prestate used in
the correctness theorem of the sort and boundary checker. -/
theorem routed_prestate {h : ℕ} (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool)
    (s : Stacks Port) (x : SortReplay.State h w)
    (hb : s ∘ Port.post lane = SitePost.rawBank d w (2^h) (wordBits v)
      (blockBytes (List.ofFn x.1)) [] x.2 [] []) :
    routed lane a v rest s ∘ Port.post lane = SitePost.prestate v (incoming a v)
      (outgoing a v) x (comparisonBits a v) := by
  rw [SitePost.prestate_eq_raw]
  exact routed_post_bank lane a v rest s _ _ _ _ hb

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0224x0
section


-- SOURCE OAI.Computability.BorderVNP.CellAddressEvaluator
section
/-! # A fixed private machine for arithmetic addresses of bounded syntactic depth

A bounded expression is serialized as a binary tree of fixed depth, with ordinary binary
literals and lexical loop indices. All leaves and operators are data. One program handles
every expression of that depth, including data-dependent literals and nested-loop values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Address

open CellSparse RationalHitting.StackLanguage

/-- First three bits distinguish literal, index, sum, product and difference. -/
abbrev Header := Bool × Bool × Bool × ℕ × Unary

/-- Fixed-depth layout. The literal field is binary; the lexical variable index is unary. -/
def Layout : ℕ → Type
  | 0 => Header
  | d+1 => Header × (Layout d × Layout d)

instance layoutCoding (d : ℕ) : Coding (Layout d) := by
  induction d with
  | zero => exact inferInstanceAs (Coding Header)
  | succ d ih => exact inferInstanceAs (Coding (Header × (Layout d × Layout d)))

/-- Actual syntactic depth needed for an expression. -/
def depth : NatExpr → ℕ
  | .lit _ | .index _ => 0
  | .add a b | .mul a b | .sub a b => max (depth a) (depth b) + 1

def fields : NatExpr → Header
  | .lit n => (false, false, false, n, ⟨0⟩)
  | .index k => (false, true, false, 0, ⟨k⟩)
  | .add .. => (true, false, false, 0, ⟨0⟩)
  | .mul .. => (true, true, false, 0, ⟨0⟩)
  | .sub .. => (true, true, true, 0, ⟨0⟩)

def children : NatExpr → NatExpr × NatExpr
  | .add a b | .mul a b | .sub a b => (a,b)
  | _ => (.lit 0,.lit 0)

/-- Serialization uses padding only at the fixed syntactic depth of the arithmetic template. -/
def pack : (d : ℕ) → NatExpr → Layout d
  | 0, e => fields e
  | d+1, e => (fields e, pack d (children e).1, pack d (children e).2)

/-- Inputs from a sparse cell fragment and its current loop counters. -/
abbrev Input (d : ℕ) := Layout d × List ℕ

def leaf (h : Header) (env : List ℕ) : ℕ :=
  if h.2.1 then (env.drop h.2.2.2.2.val).headD 0 else h.2.2.2.1

/-- Numeric value read from a padded descriptor and its current lexical counter bank. -/
def eval : (d : ℕ) → Input d → ℕ
  | 0, (h, env) => leaf h env
  | d+1, ((h,l,r), env) =>
    if h.1 then
      let x := eval d (l, env)
      let y := eval d (r, env)
      if h.2.1 then if h.2.2.1 then x-y else x*y else x+y
    else leaf h env

/-- The expression evaluator reads the actual literals and lexical counters at every node. -/
theorem eval_pack {d : ℕ} (e : NatExpr) (env : List ℕ) (hd : depth e ≤ d) :
    eval d (pack d e, env) = e.eval env := by
  induction d generalizing e with
  | zero =>
    cases e <;> simp_all [depth, eval, pack, fields, leaf, NatExpr.eval]
  | succ d ih =>
    cases e <;> simp_all [depth, eval, pack, fields, children, leaf, NatExpr.eval]

theorem nat_sub : Poly (fun a : ℕ × ℕ => a.1-a.2) := by
  apply (Poly.positivePart_poly.comp Poly.natDifference).of_eq
  intro ⟨a,b⟩
  by_cases hab : a < b
  · simp [positivePart, show (a:ℤ)-b < 0 by omega, Nat.sub_eq_zero_of_le hab.le]
  · simp [positivePart, show ¬(a:ℤ)-b < 0 by omega]
    omega

private theorem leaf_poly : Poly (fun x : Header × List ℕ => leaf x.1 x.2) := by
  unfold leaf
  apply Poly.cond (by fun_prop) _ (by fun_prop)
  exact (Poly.listGetD (0:ℕ)).comp (show Poly (fun x : Header × List ℕ => (x.1.2.2.2.2,x.2)) by fun_prop)

/-- Concrete stack procedures built from the checked binary arithmetic, list and conditional
programs. The syntactic depth fixes the procedure before the private input is supplied. -/
theorem feasible (d : ℕ) : Poly (eval d) := by
  induction d with
  | zero => exact leaf_poly
  | succ d ih =>
    change Poly (fun x : (Header × (Layout d × Layout d)) × List ℕ =>
      if x.1.1.1 then
        if x.1.1.2.1 then
          if x.1.1.2.2.1 then eval d (x.1.2.1,x.2)-eval d (x.1.2.2,x.2)
          else eval d (x.1.2.1,x.2)*eval d (x.1.2.2,x.2)
        else eval d (x.1.2.1,x.2)+eval d (x.1.2.2,x.2)
      else leaf x.1.1 x.2)
    have hl : Poly (fun x : (Header × (Layout d × Layout d)) × List ℕ => eval d (x.1.2.1,x.2)) :=
      ih.comp (by fun_prop)
    have hr : Poly (fun x : (Header × (Layout d × Layout d)) × List ℕ => eval d (x.1.2.2,x.2)) :=
      ih.comp (by fun_prop)
    exact Poly.cond (by fun_prop)
      (Poly.cond (by fun_prop) (Poly.cond (by fun_prop) (nat_sub.comp (hl.pair hr))
        (Poly.natMul.comp (hl.pair hr))) (Poly.natAdd.comp (hl.pair hr)))
      (leaf_poly.comp (show Poly (fun x : (Header × (Layout d × Layout d)) × List ℕ => (x.1.1,x.2)) by fun_prop))

/-- The same finite private program runs on all sparse expression/loop environments at this
depth. Its input and output registers are clean, and its cost is polynomial in the binary
description length. -/
theorem machine (d : ℕ) :
    ∃ (p : Procedure (Coding.code : Input d → List Bool) Nat.bits (eval d)),
    ∀ (e : NatExpr) (env : List ℕ), depth e ≤ d →
      ∃ t ≤ 2*p.bound.eval ((Coding.code (pack d e,env)).length+1),
        (Structured.lower p.program).Runs t (single p.input (Coding.code (pack d e,env)))
          (single p.output (e.eval env).bits) := by
  obtain ⟨p⟩ := feasible d
  refine ⟨p, fun e env hd => ?_⟩
  obtain ⟨t, ht, h⟩ := p.correct (pack d e, env)
  obtain ⟨k, hk, hr⟩ := Structured.run h
  rw [eval_pack e env hd] at hr
  exact ⟨k, hk.trans (Nat.mul_le_mul_left _ ht), hr⟩

end CellMacro.Address

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellFragments
section
/-! # Private scratch banks for the sparse generator's returning routines -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape

/-- Caller-visible input, enclosing loop environment and reversed output bitstream. -/
inductive IO where
  | row | env | out
  deriving DecidableEq

instance : Fintype IO := derive_fintype% _

/-- Values at the three public call-boundary ports. -/
def io (row env out : List Bool) : Stacks IO
  | .row => row
  | .env => env
  | .out => out

/-- A returning finite routine with private work registers beyond its call-boundary ports. -/
structure Fragment (K : Type) where
  /-- Scratch names local to this routine, fixed independently of the input. -/
  Scratch : Type
  /-- Only finitely many work stacks are allocated. -/
  [finite : Fintype Scratch]
  /-- Work stack names can be compared. -/
  [decEq : DecidableEq Scratch]
  /-- Actual elementary instruction table of the routine. -/
  body : FiniteRoutine (K ⊕ Scratch)

attribute [instance] Fragment.finite Fragment.decEq

namespace Fragment

variable {K L : Type} [DecidableEq K] [DecidableEq L]

/-- At entry and normal return every private scratch stack is empty. -/
abbrev bank (r : Fragment K) (s : Stacks K) : Stacks (K ⊕ r.Scratch) := Sum.elim s (fun _ => [])

/-- Actual deterministic instruction sequence of one call, preserving scratch cleanliness. -/
abbrev Runs (r : Fragment K) (n : ℕ) (s u : Stacks K) := r.body.Runs n (r.bank s) (r.bank u)

/-- Expose an ordinary returning routine on all its existing ports. -/
def plain (f : FiniteRoutine K) : Fragment K where
  Scratch := Empty
  body := f.onPorts Sum.inl

/-- Exposing all ports incurs no instructions. -/
theorem runs_plain {f : FiniteRoutine K} {t : ℕ} {s u : Stacks K} (h : f.Runs t s u) :
    (plain f).Runs t s u := by
  apply f.runs_onPorts_framed Sum.inl_injective h (fun _ => rfl) (fun _ => rfl)
  intro p hp
  cases p with
  | inl k => exact (hp k rfl).elim
  | inr e => exact e.elim

/-- Rename public ports to selected registers of a larger caller. -/
def mount (r : Fragment K) (ports : K → L) : Fragment L where
  Scratch := r.Scratch
  body := r.body.onPorts (Sum.map ports id)

/-- Running a mounted fragment leaves every caller port outside its image unchanged. -/
theorem runs_mount (r : Fragment K) {ports : K → L} (hp : Function.Injective ports)
    {t : ℕ} {s u : Stacks K} {a b : Stacks L} (h : r.Runs t s u)
    (hin : ∀ k, a (ports k) = s k) (hout : ∀ k, b (ports k) = u k)
    (hother : ∀ l, (∀ k, ports k ≠ l) → b l = a l) : (r.mount ports).Runs t a b := by
  apply r.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨hp, Function.injective_id⟩) h
  · intro p; cases p with | inl k => exact hin k | inr j => rfl
  · intro p; cases p with | inl k => exact hout k | inr j => rfl
  · intro p hn
    cases p with
    | inl l => exact hother l (fun k hk => hn (.inl k) (congrArg Sum.inl hk))
    | inr j => rfl

/-- Sequence two fragments with disjoint scratch spaces and common call-boundary ports. -/
def seq (a b : Fragment K) : Fragment K where
  Scratch := a.Scratch ⊕ b.Scratch
  body := (a.body.onPorts (Sum.map id Sum.inl)).followedBy (b.body.onPorts (Sum.map id Sum.inr))

/-- Calls can be linked without moving or copying their common registers. -/
theorem runs_seq (a b : Fragment K) {s u v : Stacks K} {t₁ t₂ : ℕ}
    (ha : a.Runs t₁ s u) (hb : b.Runs t₂ u v) : (seq a b).Runs (t₁+t₂) s v := by
  apply FiniteRoutine.Runs.followedBy (t := (seq a b).bank u)
  · apply a.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩) ha
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro i hn; cases i with | inl k => exact (hn (.inl k) rfl).elim | inr j => rfl
  · apply b.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩) hb
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro i hn; cases i with | inl k => exact (hn (.inl k) rfl).elim | inr j => rfl

end Fragment

end CellMacro.Generator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellGeneratorDepth
section
/-! # Fixed address and control depths for private sparse generators -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)

/-- Actual limits for the finite generator dispatcher. Sequences do not consume
control depth. A comparison costs two extra arithmetic levels for its compiled
difference `(a-b)+(b-a)`. -/
def Stmt.FitsDepth (d h : ℕ) : Stmt → Prop
  | .nil | .fixed _ => True
  | .read a => depth a ≤ d
  | .bit a b => depth a ≤ d ∧ depth b ≤ d
  | .seq a b => a.FitsDepth d h ∧ b.FitsDepth d h
  | .loop a s => 0 < h ∧ depth a ≤ d ∧ s.FitsDepth d (h-1)
  | .ifEq a b s t => 0 < h ∧ max (depth a) (depth b) + 2 ≤ d ∧ s.FitsDepth d (h-1) ∧ t.FitsDepth d (h-1)

/-- Boolean tests include an addition of the temporary-stack depth at each read. -/
def Term.FitsAddr (d : ℕ) : Term → Prop
  | .lit _ => True
  | .wire a => depth a + 1 ≤ d
  | .paramBit a b => depth a ≤ d ∧ depth b ≤ d
  | .not a => a.FitsAddr d
  | .and a b | .or a b => a.FitsAddr d ∧ b.FitsAddr d

/-- Arbitrarily long sequences of individually fitting records require the same
lexical-control bound. -/
theorem sequence_fitsDepth (l : List Stmt) {d h : ℕ} (hl : ∀ x ∈ l, x.FitsDepth d h) :
    (sequence l).FitsDepth d h := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨hl _ List.mem_cons_self, ih (fun i hi => hl _ (.tail _ hi))⟩

/-- Compiling a local Boolean expression adds no loop or conditional nesting. -/
theorem Term.emit_fitsDepth (a : Term) {d : ℕ} (ha : a.FitsAddr d) (h temp : ℕ) :
    (a.emit temp).FitsDepth d h := by
  induction a generalizing temp with
  | lit _ => trivial
  | wire v => simpa only [emit,Stmt.FitsDepth,FitsAddr,depth,zero_max] using ha
  | paramBit _ _ => exact ha
  | not a ih => exact ⟨ih ha temp,trivial,trivial⟩
  | and a b iha ihb | or a b iha ihb =>
    obtain ⟨h₁,h₂⟩ := ha
    simp only [emit,sequence,List.foldr_cons,List.foldr_nil,Stmt.FitsDepth,flip]
    simp [iha h₁, ihb h₂]

/-- Emitting a Boolean guard preserves its address bound and uses no lexical branching. -/
theorem Term.guard_fitsDepth (a : Term) {d : ℕ} (ha : a.FitsAddr d) (h : ℕ) :
    a.guard.FitsDepth d h := ⟨a.emit_fitsDepth ha h 0,trivial⟩

@[simp] theorem depth_weaken (a : NatExpr) : depth a.weaken = depth a := by
  induction a <;> simp [NatExpr.weaken,depth, *]

@[simp] theorem Term.weaken_fitsAddr (a : Term) (d : ℕ) : a.weaken.FitsAddr d ↔ a.FitsAddr d := by
  induction a <;> simp [weaken,FitsAddr, *]

@[simp] theorem Term.equal_fitsAddr (a b : Term) (d : ℕ) :
    (a.equal b).FitsAddr d ↔ a.FitsAddr d ∧ b.FitsAddr d := by simp [equal,FitsAddr]

/-- A static list of matches is compiled at the same bounded address depth. -/
theorem Term.any_fitsAddr (l : List Term) (d : ℕ) (h : ∀ a ∈ l, a.FitsAddr d) : (Term.any l).FitsAddr d := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨h _ List.mem_cons_self,ih (fun x hx => h _ (.tail _ hx))⟩

namespace Prefix

/-- Prefix initialization uses one loop and one index comparison. -/
theorem initGen_fitsDepth (base cap d h : ℕ) (hd : 5 ≤ d) (hh : 2 ≤ h) : (initGen base cap).FitsDepth d h := by
  dsimp only [initGen, Stmt.FitsDepth]
  refine ⟨by omega,by simp [depth],by omega,by simp [depth]; omega,?_,?_⟩ <;>
    apply Term.guard_fitsDepth <;> simp [flagTerm,Term.FitsAddr,depth] <;> omega

/-- The per-row generator adds only a constant to the caller's symbolic address
depth, even when the row index comes from an enclosing box-copy loop. -/
theorem stepGen_fitsDepth (base cap : ℕ) (i : NatExpr) (m : Term) {d h : ℕ}
    (hi : depth i + 5 ≤ d) (hm : m.FitsAddr d) (hh : 2 ≤ h) : (stepGen base cap i m).FitsDepth d h := by
  dsimp only [stepGen, Stmt.FitsDepth]
  refine ⟨by omega,by simp [depth],by omega,by simp [depth]; omega,?_,?_⟩ <;>
    apply Term.guard_fitsDepth <;> simp [rowTest,Term.FitsAddr,flagTerm,depth,hm] <;> omega

/-- Three levels of lexical control suffice for a complete prefix table. -/
theorem generator_fitsDepth (base copies cap : ℕ) (m : NatExpr → Term) {d h : ℕ}
    (hd : 5 ≤ d) (hm : (m (.index 0)).FitsAddr d) (hh : 3 ≤ h) :
    (generator base copies cap m).FitsDepth d h :=
  ⟨initGen_fitsDepth _ _ _ _ hd (by omega),by omega,by simp [depth],
    stepGen_fitsDepth _ _ _ _ (by simpa [depth] using hd) hm (by omega)⟩

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0224x1
section


-- SOURCE OAI.Computability.BorderVNP.CellBitFeasible
section
/-! # Reading an indexed bit from a binary word in polynomial time

The index itself is binary. The bounded scan runs at most once per digit of the word,
including when the numerical index lies far beyond the end.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting RationalHitting.StackLanguage Function

private def tailProcedure : Procedure BitWord.val BitWord.val (fun w => ⟨w.val.tail⟩) where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .drop ()
  bound := TimeBound.variable
  correct w := by
    refine ⟨1, by simp, ?_⟩
    simpa [single] using Eval.drop () (single () w.val)
  size w := by simp; omega

private def headProcedure : Procedure BitWord.val boolCode (fun w => w.val.headD false) where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .branch () (.push () false) (.seq (clear ()) (.push () false))
    (.seq (clear ()) (.push () true))
  bound := 2*TimeBound.variable + 4
  correct w := by
    rcases w with ⟨_ | ⟨b,l⟩⟩
    · refine ⟨2, by simp, ?_⟩
      have h : Eval (.push () false) (single () []) (single () [false]) 1 := by
        simpa [single] using Eval.push () false (single () [])
      exact Eval.branchNone (by simp) h
    · have h := Eval.seq (eval_clear_single () (b::l)) (Eval.push () b (fun _ : Unit => []))
      have e : Eval (.seq (clear ()) (.push () b)) (single () (b::l)) (single () [b])
          (2*(b::l).length + 3) := by convert h using 1 <;> simp [single]; omega
      refine ⟨1 + (2*(b::l).length + 3), by simp; omega, ?_⟩
      cases b
      · exact Eval.branchFalse (ls := l) (by simp) e
      · exact Eval.branchTrue (ls := l) (by simp) e
  size w := by simp

abbrev BitState := BitWord × ℕ

def step (s : BitState) : BitState :=
  if s.2 = 0 then s else (⟨s.1.val.tail⟩,s.2-1)

open Address


private theorem step_poly : Poly step := by
  have hp : Poly (fun s : BitState => s.2-1) := nat_sub.comp (show Poly (fun s : BitState => (s.2,1)) by fun_prop)
  have ht : Poly (fun s : BitState => BitWord.mk s.1.val.tail) :=
    (show Poly (fun w : BitWord => BitWord.mk w.val.tail) from ⟨tailProcedure⟩).comp Poly.fst
  exact (Poly.cond (Poly.natZero.comp Poly.snd) Poly.id (ht.pair hp)).of_eq (by simp [step])

private theorem step_size (s : BitState) : (Coding.code (step s)).length ≤ (Coding.code s).length := by
  by_cases h : s.2 = 0
  · simp [step, h]
  · change (pairCode BitWord.val Nat.bits (step s)).length ≤ (pairCode BitWord.val Nat.bits s).length
    simp only [step, h, ↓reduceIte]
    simp only [pairCode_length, Nat.size_eq_bits_len, List.length_tail]
    have := Nat.size_le_size (Nat.sub_le s.2 1)
    omega

private theorem iterate_size (s : BitState) (k : ℕ) :
    (Coding.code (step^[k] s)).length ≤ (Coding.code s).length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [iterate_succ_apply']; exact (step_size _).trans ih

private theorem scan_correct (l : List Bool) (i : ℕ) :
    ((step^[l.length] (⟨l⟩,i)).1.val.headD false) = l.getD i false := by
  induction l generalizing i with
  | nil => simp
  | cons b l ih =>
    cases i with
    | zero =>
      have fixed : step (⟨b::l⟩,0) = (⟨b::l⟩,0) := rfl
      rw [iterate_fixed fixed]; rfl
    | succ i =>
      rw [List.length_cons, iterate_succ_apply]
      exact ih i

/-- A concrete binary stack procedure for arbitrary bit positions. Its clock is polynomial
in the binary input length even when the requested bit is beyond the word. -/
theorem testBit_poly : Poly (fun a : ℕ × ℕ => a.1.testBit a.2) := by
  have hi := step_poly.iterate TimeBound.variable (by
    intro n s i _
    have h := iterate_size s i
    simp only [TimeBound.eval_variable, pairCode_length]
    omega)
  have hw : Poly (fun n : ℕ => BitWord.mk n.bits) :=
    (Feasible.id Nat.bits).recode _ _ _ id (by intro n; rfl) (by intro n; rfl)
  have hs : Poly (fun a : ℕ × ℕ => (Unary.mk a.1.bits.length, (BitWord.mk a.1.bits,a.2))) :=
    (Poly.natBitLength.comp Poly.fst).pair ((hw.comp Poly.fst).pair Poly.snd)
  have hh : Poly (fun w : BitWord => w.val.headD false) := ⟨headProcedure⟩
  apply (hh.comp (Poly.fst.comp (hi.comp hs))).of_eq
  intro a
  rw [scan_correct, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]
  rfl

end CellMacro.Generator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellFragmentControl
section
/-! # Branching, private allocation, and record loops for sparse generator programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape

variable {K T : Type} [DecidableEq K] [DecidableEq T] [Fintype T]

/-- Hide a set of named work registers at a fragment boundary. -/
def hide (r : Fragment (K ⊕ T)) : Fragment K where
  Scratch := T ⊕ r.Scratch
  body := r.body.onPorts (Equiv.sumAssoc ..)

/-- Clean auxiliary registers on both ends of a call permit hiding them from its caller. -/
theorem runs_hide {r : Fragment (K ⊕ T)} {t : ℕ} {s u : Stacks K}
    (h : r.Runs t (Sum.elim s (fun _ => [])) (Sum.elim u (fun _ => []))) :
    r.hide.Runs t s u := by
  apply r.body.runs_onPorts_framed (Equiv.sumAssoc ..).injective h
  · rintro ((k|j)|z) <;> rfl
  · rintro ((k|j)|z) <;> rfl
  · intro p hp; exact (hp ((Equiv.sumAssoc ..).symm p) ((Equiv.sumAssoc ..).apply_symm_apply p)).elim

/-- Pop a row tag and dispatch to the selected fragment. Missing tags reject. -/
def select (k : K) (lo hi : Fragment K) : Fragment K where
  Scratch := lo.Scratch ⊕ hi.Scratch
  body := .ofRoutine (Routine.popCase (.inl k) (Routine.halt false)
    (lo.body.onPorts (Sum.map id Sum.inl)).body (hi.body.onPorts (Sum.map id Sum.inr)).body)

private theorem bank_pop (r : Fragment K) (s : Stacks K) (k : K) (v : List Bool) :
    Function.update (r.bank s) (.inl k) v = r.bank (Function.update s k v) := by
  funext i
  rcases i with l | z
  · by_cases h : l = k <;> simp [bank, h]
  · simp [bank]

/-- A zero tag selects only the low branch, preserving the caller's other registers. -/
theorem runs_select_false {k : K} {lo hi : Fragment K} {s u : Stacks K} {v : List Bool} {t : ℕ}
    (hs : s k = false :: v) (h : lo.Runs t (Function.update s k v) u) :
    (select k lo hi).Runs (t+1) s u := by
  apply Routine.runs_popCase_false (s := (select k lo hi).bank s) (tail := v) (Sum.inl k : K ⊕ (lo.Scratch ⊕ hi.Scratch)) _ _ _
    (show (select k lo hi).bank s (Sum.inl k) = _ from hs)
  erw [bank_pop (select k lo hi) s k v]
  apply lo.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩) h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl

/-- A one tag selects only the high branch. -/
theorem runs_select_true {k : K} {lo hi : Fragment K} {s u : Stacks K} {v : List Bool} {t : ℕ}
    (hs : s k = true :: v) (h : hi.Runs t (Function.update s k v) u) :
    (select k lo hi).Runs (t+1) s u := by
  apply Routine.runs_popCase_true (s := (select k lo hi).bank s) (tail := v) (Sum.inl k : K ⊕ (lo.Scratch ⊕ hi.Scratch)) _ _ _
    (show (select k lo hi).bank s (Sum.inl k) = _ from hs)
  erw [bank_pop (select k lo hi) s k v]
  apply hi.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩) h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl

/-- Consume a one marker before each body invocation, ending on an empty stream. -/
def each (k : K) (r : Fragment K) : Fragment K where
  Scratch := r.Scratch
  body := .ofRoutine (Routine.popLoop (.inl k) (fun _ => true) (.halt false) r.body.body)

/-- An exhausted input has one terminating pop. -/
theorem each_empty (k : K) (r : Fragment K) (s : Stacks K) (hs : s k = []) :
    (each k r).Runs 1 s s :=
  Routine.Runs.popLoop_empty (s := r.bank s) (Sum.inl k : K ⊕ r.Scratch) (fun _ => true) (Routine.halt false) r.body.body
    (show r.bank s (Sum.inl k) = _ from hs)

/-- The next marked iteration costs exactly one additional pop. -/
theorem each_cons {k : K} {r : Fragment K} {s u v : Stacks K} {rest : List Bool} {t d : ℕ}
    (hs : s k = true :: rest) (hr : r.Runs t (Function.update s k rest) u)
    (hnext : (each k r).Runs d u v) : (each k r).Runs (1+t+d) s v := by
  apply Routine.Runs.popLoop_true_continue (s := r.bank s) (mid := r.bank u) (Sum.inl k : K ⊕ r.Scratch) (fun _ => true) (Routine.halt false) r.body.body
    (show r.bank s (Sum.inl k) = true :: rest from hs) rfl _ hnext
  erw [bank_pop r s k rest]
  exact hr

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactDecode
section
/-!
# Decoding a word-padded private bitstream

Each payload bit is preceded by a one tag. A zero tag terminates the payload,
after which every remaining bit must be zero. The decoder reverses the payload
onto one private stack while it reads, then restores the original order on the
destination. A truncated tag or a nonzero padding bit leads to a rejecting halt.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactFrame

open VPVNP.RAMTape CellMacro.Generator

/-- Tagged data bits with a mandatory zero terminator. -/
abbrev frameBits := CellMacro.FieldDecoder.frame

/-- A fixed set of parser and output labels. -/
inductive Phase where
  | tag | digit | save (b : Bool) | padding | restore | emit (b : Bool) | reject
  deriving DecidableEq, Fintype

variable {K : Type} [DecidableEq K]

def routine (src dst : K) : Routine (K ⊕ Unit) Phase where
  entry := .tag
  code
    | .tag => .pop (.inl src) fun
      | none => some .reject
      | some true => some .digit
      | some false => some .padding
    | .digit => .pop (.inl src) fun b => some (b.elim .reject Phase.save)
    | .save b => .push (.inr ()) b (some .tag)
    | .padding => .pop (.inl src) fun
      | none => some .restore
      | some false => some .padding
      | some true => some .reject
    | .restore => .pop (.inr ()) fun b => b.map Phase.emit
    | .emit b => .push (.inl dst) b (some .restore)
    | .reject => .halt false

/-- A returning fixed-control decoder with one private bit stack. -/
def decode (src dst : K) : Fragment K where
  Scratch := Unit
  body := .ofRoutine (routine src dst)

def bank (s : Stacks K) (src dst : K) (input output back : List Bool) : Stacks (K ⊕ Unit) :=
  Sum.elim (Function.update (Function.update s src input) dst output) (fun _ => back)

private theorem at_src (s : Stacks K) {src dst : K} (hd : src ≠ dst) (i o b : List Bool) :
    bank s src dst i o b (.inl src) = i := by simp [bank, hd]

private theorem at_dst (s : Stacks K) (src dst : K) (i o b : List Bool) :
    bank s src dst i o b (.inl dst) = o := by simp [bank, -Sum.elim_update_left]

private theorem at_back (s : Stacks K) (src dst : K) (i o b : List Bool) :
    bank s src dst i o b (.inr ()) = b := rfl

private theorem set_src (s : Stacks K) {src dst : K} (hd : src ≠ dst) (i o b x : List Bool) :
    Function.update (bank s src dst i o b) (.inl src) x = bank s src dst x o b := by
  funext p
  rcases p with k | u
  · by_cases h : k = src <;> by_cases j : k = dst <;> simp_all [bank, -Sum.elim_update_left]
  · simp [bank, -Sum.elim_update_left]

private theorem set_dst (s : Stacks K) (src dst : K) (i o b x : List Bool) :
    Function.update (bank s src dst i o b) (.inl dst) x = bank s src dst i x b := by
  funext p
  rcases p with k | u
  · by_cases h : k = dst <;> simp [bank, h, -Sum.elim_update_left]
  · simp [bank, -Sum.elim_update_left]

private theorem set_back (s : Stacks K) (src dst : K) (i o b x : List Bool) :
    Function.update (bank s src dst i o b) (.inr ()) x = bank s src dst i o x := by
  funext p
  rcases p with k | ⟨⟩ <;> simp [bank, -Sum.elim_update_left]

section

variable (s : Stacks K) {src dst : K} (hd : src ≠ dst)

local notation "M" => Routine.standalone (routine src dst)
local notation "B" => bank s src dst

local macro "decode_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp (disch := assumption) only [at_src, at_dst, at_back, set_src, set_dst, set_back,
    List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons,
    Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])

include hd in
theorem scan (payload suffix out back : List Bool) :
    StackRuns M (3*payload.length) (some .tag) (B (frameBits payload ++ suffix) out back)
      (some .tag) (B (false :: suffix) out (payload.reverse ++ back)) := by
  induction payload generalizing back with
  | nil => exact .nil ..
  | cons bit rest ih =>
    rw [List.length_cons, Nat.mul_succ, show 3*rest.length + 3 = 3*rest.length+1+1+1 by omega]
    simp only [frameBits, CellMacro.FieldDecoder.frame, List.cons_append, List.reverse_cons,
      List.append_assoc]
    decode_step
    decode_step
    decode_step
    exact ih _

include hd in
private theorem zeros (pad : ℕ) (suffix out back : List Bool) :
    StackRuns M pad (some .padding) (B (List.replicate pad false ++ suffix) out back)
      (some .padding) (B suffix out back) := by
  induction pad with
  | zero => exact .nil ..
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    decode_step
    exact ih

theorem restore (back out : List Bool) :
    StackRuns M (2*back.length+1) (some .restore) (B [] out back) none
      (B [] (back.reverse ++ out) []) := by
  induction back generalizing out with
  | nil =>
    simp only [List.length_nil, mul_zero, zero_add, List.reverse_nil, List.nil_append]
    decode_step
    exact .nil ..
  | cons b bs ih =>
    rw [List.length_cons, Nat.mul_succ, show 2*bs.length+2+1 = (2*bs.length+1)+1+1 by omega]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    decode_step
    decode_step
    exact ih _

private theorem startBank (s : Stacks K) (src dst : K) :
    (decode src dst).bank s = bank s src dst (s src) (s dst) [] := by
  simp [decode, bank, Fragment.bank]

/-- The decoder consumes the entire source, writes the payload in original order
and empties its scratch. All public stacks outside the two indicated ports retain
their original contents. The clock is exact, including the two empty-stack checks. -/
theorem decode_run {src dst : K} (different : src ≠ dst) (payload : List Bool) (pad : ℕ)
    (s : Stacks K) (input : s src = frameBits payload ++ List.replicate pad false)
    (empty : s dst = []) :
    (decode src dst).Runs (5*payload.length + pad + 3) s
      (Function.update (Function.update s src []) dst payload) := by
  have read := scan s different payload (List.replicate pad false) [] []
  rw [List.append_nil] at read
  have stop : StackRuns (routine src dst).standalone 1 (some .tag)
      (bank s src dst (false :: List.replicate pad false) [] payload.reverse) (some .padding)
      (bank s src dst (List.replicate pad false) [] payload.reverse) := by
    decode_step
    exact .nil ..
  have padding := zeros s different pad [] [] payload.reverse
  rw [List.append_nil] at padding
  have done : StackRuns (routine src dst).standalone 1 (some .padding)
      (bank s src dst [] [] payload.reverse) (some .restore) (bank s src dst [] [] payload.reverse) := by
    decode_step
    exact .nil ..
  have copy := restore s (src := src) (dst := dst) payload.reverse []
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at copy
  have all := (((read.trans stop).trans padding).trans done).trans copy
  rw [show 5*payload.length+pad+3 = 3*payload.length+1+pad+1+(2*payload.length+1) by omega]
  change StackRuns (routine src dst).standalone _ _ ((decode src dst).bank s) _ _
  rw [startBank, input, empty]
  exact all


include hd in
private theorem bad_padding (bits out back : List Bool)
    (bad : ¬ ∃ pad, bits = List.replicate pad false) :
    ∃ t ≤ bits.length, ∃ u, StackRuns M t (some .padding) (B bits out back) (some .reject) u := by
  induction bits with
  | nil => exact (bad ⟨0, rfl⟩).elim
  | cons bit bits ih =>
    cases bit with
    | false =>
      obtain ⟨t, ht, u, run⟩ := ih (by
        rintro ⟨n, rfl⟩
        exact bad ⟨n+1, List.replicate_succ.symm⟩)
      refine ⟨t+1, by simpa using ht, u, ?_⟩
      decode_step
      exact run
    | true =>
      refine ⟨1, by simp, B bits out back, ?_⟩
      decode_step
      exact .nil ..

include hd in
private theorem bad_tags (bits out back : List Bool)
    (bad : ¬ ∃ payload pad, bits = frameBits payload ++ List.replicate pad false) :
    ∃ t ≤ 2*bits.length+1, ∃ u, StackRuns M t (some .tag) (B bits out back) (some .reject) u := by
  match bits with
  | [] =>
    refine ⟨1, by simp, B [] out back, ?_⟩
    decode_step
    exact .nil ..
  | false :: tail =>
    obtain ⟨t, ht, u, run⟩ := bad_padding s hd tail out back (by
      rintro ⟨n, rfl⟩
      exact bad ⟨[], n, rfl⟩)
    refine ⟨t+1, by simp only [List.length_cons]; omega, u, ?_⟩
    decode_step
    exact run
  | [true] =>
    refine ⟨2, by decide, B [] out back, ?_⟩
    decode_step
    decode_step
    exact .nil ..
  | true :: b :: tail =>
    obtain ⟨t, ht, u, run⟩ := bad_tags tail out (b :: back) (by
      rintro ⟨payload, n, rfl⟩
      exact bad ⟨b :: payload, n, rfl⟩)
    refine ⟨t+1+1+1, by simp only [List.length_cons]; omega, u, ?_⟩
    decode_step
    decode_step
    decode_step
    exact run

/-- Every malformed source reaches an actual rejecting instruction in linear time.
The destination and other caller stacks may contain arbitrary data at entry. -/
theorem decode_rejects {src dst : K} (different : src ≠ dst) (s : Stacks K)
    (bad : ¬ ∃ payload pad, s src = frameBits payload ++ List.replicate pad false) :
    ∃ t ≤ 2*(s src).length+1, ∃ q u,
      StackRuns (decode src dst).body.body.standalone t (some (decode src dst).body.body.entry)
        ((decode src dst).bank s) (some q) u ∧ (decode src dst).body.body.code q = .halt false := by
  obtain ⟨t, ht, u, run⟩ := bad_tags s different (s src) (s dst) [] bad
  exact ⟨t, ht, .reject, u, startBank s src dst ▸ run, rfl⟩

end

private theorem step_eq {K Q : Type*} [DecidableEq K] {C : StackCode K Q} {q s q₁ s₁ q₂ s₂}
    (a : StackStep C q s q₁ s₁) (b : StackStep C q s q₂ s₂) : q₁ = q₂ ∧ s₁ = s₂ := by
  cases a <;> cases b <;> simp_all

private theorem halt_eq {K Q : Type*} [DecidableEq K] {C : StackCode K Q} {n k q s q₁ s₁ q₂ s₂ x y}
    (a : StackRuns C n q s q₁ s₁) (b : StackRuns C k q s q₂ s₂)
    (hx : C q₁ = .halt x) (hy : C q₂ = .halt y) : q₁ = q₂ := by
  induction a generalizing k with
  | nil =>
    cases b with
    | nil => rfl
    | cons hs _ => cases hs <;> simp_all
  | cons step _ ih =>
    cases b with
    | nil => cases step <;> simp_all
    | cons step' tail =>
      obtain ⟨rfl, rfl⟩ := step_eq step step'
      exact ih tail hx


/-- The decoder returns normally on precisely the tagged strings with a terminator
and all-zero padding. -/
theorem decode_returns_iff {src dst : K} (different : src ≠ dst) (s : Stacks K) (empty : s dst = []) :
    (∃ t u, (decode src dst).Runs t s u) ↔
      ∃ payload pad, s src = frameBits payload ++ List.replicate pad false := by
  constructor
  · rintro ⟨k, u, ret⟩
    by_contra bad
    obtain ⟨_, _, q, _, run, halted⟩ := decode_rejects different s bad
    have impossible : some q = none := halt_eq run ret halted rfl
    contradiction
  · rintro ⟨payload, pad, input⟩
    exact ⟨_, _, decode_run different payload pad s input empty⟩

end RoutingISA.CompactFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactMachine
section
/-!
# Executing the sparse cell generator and its emitted signed instructions

The compact input starts on one named stack. A finite deterministic preparation routine
decodes it and generates bytecode privately. The generated bits are reversed onto the
stream port before the fixed interpreter starts. No expanded bytecode is fetched in the
outer RAM burst.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator VPVNP.RAMTape

/-- Move the generator's reverse-order output onto the emptied row stack. -/
def reverseStream : Fragment IO :=
  Fragment.plain (VPVNP.EvaluatorRadixDivision.reverseOnto IO.out IO.row)

/-- Reversing the completed private stream consumes two stack steps per bit and one exit. -/
theorem reverseStream_run (bits : List Bool) :
    reverseStream.Runs (2*bits.length + 1) (io [] [] bits.reverse) (io bits [] []) := by
  apply Fragment.runs_plain
  simpa [io] using VPVNP.EvaluatorRadixDivision.reverseOnto_runs (src := IO.out) (dst := IO.row)
    (by decide) (io [] [] bits.reverse) (io bits [] []) rfl (by simp [io]) (by
      intro k ho hr
      cases k <;> simp_all [io])

/-- All three deterministic stages share the same row, environment and output stacks. -/
def prepare (decode generate : Fragment IO) : Fragment IO := decode.seq (generate.seq reverseStream)

/-- The exact preparation cost adds decoder and generator steps to the private reverse sweep. -/
theorem prefix_run (decode generate : Fragment IO) {wire payload bits : List Bool} {a b : ℕ}
    (parse : decode.Runs a (io [] wire []) (io payload [] []))
    (expand : generate.Runs b (io payload [] []) (io [] [] bits.reverse)) :
    (prepare decode generate).Runs (a + (b + (2*bits.length+1))) (io [] wire []) (io bits [] []) :=
  Fragment.runs_seq _ _ parse (Fragment.runs_seq _ _ expand (reverseStream_run bits))

/-- Ports of the evaluator after the private generator has returned. -/
def bytePort (prep : Fragment IO) : CellMacro.Port → IO ⊕ prep.Scratch
  | .stream => .inl .row
  | .values => .inl .env
  | .scratch => .inl .out

theorem bytePort_injective (prep : Fragment IO) : Function.Injective (bytePort prep) := by
  intro x y h; cases x <;> cases y <;> simp_all [bytePort]

/-- Finite controls of the deterministic preparation and the signed evaluator. -/
abbrev Label (prep : Fragment IO) := prep.body.State ⊕ CellMacro.State

/-- Initial Boolean flags and fetch instruction of the signed cell interpreter. -/
def byteStart : CellMacro.State := (⟨true,false⟩,.fetch)

/-- Returning from preparation enters bytecode fetch in the same instruction step. -/
def program (prep : Fragment IO) : StackCode (IO ⊕ prep.Scratch) (Label prep)
  | .inl q => (prep.body.body.code q).rename id (fun r => r.elim (.inr byteStart) Sum.inl)
  | .inr q => (CellMacro.code q).rename (bytePort prep) Sum.inr

/-- Sign at terminal instructions of the actual combined finite table. -/
def negative (prep : Fragment IO) : Label prep → Bool :=
  Sum.elim (fun _ => false) CellMacro.negative

theorem installed (prep : Fragment IO) (bits : List Bool) :
    installStacks (bytePort prep) (prep.bank (io bits [] [])) (CellMacro.bank bits [] []) =
      prep.bank (io bits [] []) := by
  apply installStacks_eq (bytePort_injective prep)
  intro k; cases k <;> rfl

/-- One complete finite signed table, with a deterministic front end and genuine fresh
choices in its bytecode. Its signed sum on a compact description is the cell value. -/
theorem stack_value (prep : Fragment IO) (wire : List Bool) (ops : List CellMacro.Op)
    {cost clock : ℕ} (compiled : prep.Runs cost (io [] wire []) (io (CellMacro.stream ops) [] []))
    (time : cost + CellMacro.budget ops ≤ clock) :
    StopsWithin (program prep) clock (.inl prep.body.body.entry) (prep.bank (io [] wire [])) ∧
      TeamStack.paths (program prep) (negative prep) clock (.inl prep.body.body.entry)
        (prep.bank (io [] wire [])) = CellMacro.value ops ⟨true,false⟩ [] := by
  let available := clock-cost
  have clockEq : clock = available + cost := by dsimp [available]; omega
  have room : CellMacro.budget ops ≤ available := by dsimp [available]; omega
  have prepRun := TeamLink.routine_id compiled (program prep) Sum.inl (.inr byteStart) (fun _ => rfl)
  have vm := CellMacro.execute ops ⟨true,false⟩ [] available room
  have stop := (stopsWithin_lift (target := program prep) (bytePort prep) (bytePort_injective prep)
    Sum.inr (prep.bank (io (CellMacro.stream ops) [] [])) (fun _ => rfl)
    available byteStart (CellMacro.bank (CellMacro.stream ops) [] [])).2 vm.1
  have count := TeamGuard.paths_lift (target := program prep) (neg := CellMacro.negative)
    (neg' := negative prep) (bytePort prep) (bytePort_injective prep) Sum.inr
    (prep.bank (io (CellMacro.stream ops) [] [])) (fun _ => rfl) (fun _ => rfl) available
    byteStart (CellMacro.bank (CellMacro.stream ops) [] [])
  rw [installed] at stop count
  rw [clockEq, prepRun.stopsWithin_iff, TeamGuard.runs_paths prepRun]
  exact ⟨stop, count.trans vm.2⟩

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactFrame
section
/-! # Word packing for the compact private cell input

The outer team stores the generator descriptor as little-endian machine words.
A presence bit precedes each payload digit. A zero terminator ends the descriptor,
and the last word is padded with zeros up to the machine width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactFrame

open VPVNP.BurstRAM ExactQuantumFactoring

theorem frame_length (bs : List Bool) :
    (frameBits bs).length = 2 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [frameBits, CellMacro.FieldDecoder.frame] at ih ⊢; omega

/-- Number of physical words occupied by the terminated, padded input descriptor. -/
def wordCount (w : ℕ) (payload : List Bool) := (2*payload.length+1+w-1)/w

/-- Unused bits in the final word of the packed descriptor. -/
def padding (w : ℕ) (payload : List Bool) := wordCount w payload * w - (2*payload.length+1)

private theorem room {w : ℕ} (hw : 0 < w) (payload : List Bool) :
    2*payload.length+1 ≤ wordCount w payload * w ∧
      wordCount w payload * w < 2*payload.length+1+w := by
  let l := 2*payload.length+1
  have h := Nat.div_add_mod (l+w-1) w
  rw [Nat.mul_comm] at h
  have hmod := Nat.mod_lt (l+w-1) hw
  change l ≤ (l+w-1)/w*w ∧ (l+w-1)/w*w < l+w
  omega

/-- The canonical packing uses fewer than one word of zero padding. -/
theorem padding_lt {w : ℕ} (hw : 0 < w) (payload : List Bool) : padding w payload < w := by
  have h := room hw payload
  unfold padding
  omega

def firstWord (w : ℕ) (bs : List Bool) : Word w :=
  (bitsValue (fun j : Fin w => bs[j.val]?.getD false)).toFin

def blocks (w : ℕ) : ℕ → List Bool → List (Word w)
  | 0, _ => []
  | n+1, bs => firstWord w bs :: blocks w n (bs.drop w)

theorem length_blocks (w n : ℕ) (bs : List Bool) : (blocks w n bs).length = n := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => simp [blocks,ih]

private theorem firstWord_bits (w : ℕ) (bs : List Bool) (hw : w ≤ bs.length) :
    List.ofFn (fun j : Fin w => (firstWord w bs).val.testBit j.val) = bs.take w := by
  have val (j : Fin w) : (firstWord w bs).val.testBit j.val = bs[j.val]?.getD false := bitsValue_bit _ j
  apply List.ext_getElem
  · simp [Nat.min_eq_left hw]
  · intro j h₁ _
    have hj : j < w := by simpa using h₁
    simp [val, List.getElem?_eq_getElem (hj.trans_le hw)]

theorem unpack_blocks (w n : ℕ) (bs : List Bool) (fit : bs.length = n*w) :
    TeamPrivateCall.inputBits (blocks w n bs) = bs := by
  induction n generalizing bs with
  | zero =>
    have h : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using fit)
    subst bs
    rfl
  | succ n ih =>
    rw [Nat.succ_mul] at fit
    change List.ofFn (fun j : Fin w => (firstWord w bs).val.testBit j.val) ++
      TeamPrivateCall.inputBits (blocks w n (bs.drop w)) = bs
    rw [firstWord_bits w bs (by omega), ih _ (by simp [fit]), List.take_append_drop]

/-- Store the framed payload in consecutive words with the least significant bit first. -/
def pack (w : ℕ) (payload : List Bool) : List (Word w) :=
  blocks w (wordCount w payload) (frameBits payload ++ List.replicate (padding w payload) false)

/-- The physical read interval uses exactly the ceiling of the framed bit length divided by width. -/
theorem length_pack (w : ℕ) (payload : List Bool) :
    (pack w payload).length = (2*payload.length+1+w-1)/w := length_blocks ..

/-- The genuine private input operation recovers every prefix marker, digit and padding bit. -/
theorem inputBits_pack {w : ℕ} (hw : 0 < w) (payload : List Bool) :
    TeamPrivateCall.inputBits (pack w payload) =
      frameBits payload ++ List.replicate (padding w payload) false := by
  apply unpack_blocks
  simp only [List.length_append, List.length_replicate, frame_length, padding]
  have h := (room hw payload).1
  omega

/-- On the actual word burst the fixed parser consumes the input, leaves the ordered
payload in the destination, and takes at most three steps per input bit. -/
theorem decode_packed {K : Type} [DecidableEq K] {src dst : K} (different : src ≠ dst)
    {w : ℕ} (hw : 0 < w) (payload : List Bool) (s : VPVNP.RAMTape.Stacks K)
    (input : s src = TeamPrivateCall.inputBits (pack w payload)) (empty : s dst = []) :
    ∃ t ≤ 3*((pack w payload).length*w), (decode src dst).Runs t s
      (Function.update (Function.update s src []) dst payload) := by
  refine ⟨_,?_,decode_run different payload (padding w payload) s (input.trans (inputBits_pack hw payload)) empty⟩
  have n := TeamPrivateCall.inputBits_length (pack w payload)
  rw [inputBits_pack hw, List.length_append, frame_length, List.length_replicate] at n
  omega

end RoutingISA.CompactFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactWriteBits
section
/-! # Individual bits of the packed cell descriptor

Even positions before the terminator contain one tags, and odd positions hold
the payload bits. At and beyond the terminator the stream is all zero. Reading
a bit by its word quotient and little-endian remainder gives this same stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactFrame

open VPVNP.BurstRAM

/-- The infinite zero extension of the terminated bit frame. -/
def letter (xs : List Bool) (j : ℕ) : Bool := (frameBits xs)[j]?.getD false

/-- The word containing bit address `j`, with zero beyond the packed array. -/
def atWord (w : ℕ) (xs : List Bool) (j : ℕ) : Word w := ((pack w xs)[j/w]?).getD 0

private theorem letter_cons (b : Bool) (xs : List Bool) (j : ℕ) :
    letter (b :: xs) (j+2) = letter xs j := rfl

/-- Each payload digit starts with a one tag. -/
theorem letter_tag (xs : List Bool) {i : ℕ} (hi : i < xs.length) : letter xs (2*i) = true := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons b xs ih =>
    cases i with
    | zero => rfl
    | succ i => rw [Nat.mul_succ, letter_cons, ih (by simpa using hi)]

/-- Immediately after its tag comes the original payload digit. -/
theorem letter_data (xs : List Bool) {i : ℕ} (hi : i < xs.length) : letter xs (2*i+1) = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons b xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [show 2*(i+1)+1 = (2*i+1)+2 by omega, letter_cons]
      exact ih (by simpa using hi)

/-- The terminator and all remaining positions are zero. -/
theorem letter_end (xs : List Bool) {j : ℕ} (hj : 2*xs.length ≤ j) : letter xs j = false := by
  induction xs generalizing j with
  | nil => cases j <;> rfl
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ] at hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
    exact (letter_cons b xs k).trans (ih (by omega))

private theorem input_bit {w : ℕ} (words : List (Word w)) (row col : ℕ) (hc : col < w) :
    (TeamPrivateCall.inputBits words)[row*w+col]?.getD false = (words[row]?.getD 0).val.testBit col := by
  induction words generalizing row with
  | nil => simp [TeamPrivateCall.inputBits]
  | cons x xs ih =>
    change ((List.ofFn (fun i : Fin w => x.val.testBit i.val)) ++ TeamPrivateCall.inputBits xs)[row*w+col]?.getD false = _
    cases row with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem?_cons_zero, Option.getD_some]
      rw [List.getElem?_append_left (by simpa using hc)]
      simp [hc]
    | succ row =>
      rw [Nat.succ_mul, List.getElem?_append_right (by simp; omega), List.length_ofFn,
        show row*w+w+col-w = row*w+col by omega]
      exact ih row

private theorem padded_letter (xs : List Bool) (pad j : ℕ) :
    (frameBits xs ++ List.replicate pad false)[j]?.getD false = letter xs j := by
  by_cases h : j < (frameBits xs).length
  · exact congrArg (fun o => o.getD false) (List.getElem?_append_left h)
  · have hz : (frameBits xs)[j]? = none := List.getElem?_eq_none (by omega)
    rw [List.getElem?_append_right (by omega), letter, hz, List.getElem?_replicate]
    split <;> rfl

/-- Row and lane addressing reads the corresponding position of the original frame. -/
theorem packed_word_bit {w : ℕ} (hw : 0 < w) (xs : List Bool) (row col : ℕ) (hc : col < w) :
    (((pack w xs)[row]?).getD 0).val.testBit col = letter xs (row*w+col) := by
  rw [← input_bit _ row col hc, inputBits_pack hw, padded_letter]

/-- Quotient and remainder select the actual word and the little-endian lane. -/
theorem atWord_bit {w : ℕ} (hw : 0 < w) (xs : List Bool) (j : ℕ) :
    (atWord w xs j).val.testBit (j%w) = letter xs j := by
  rw [atWord, packed_word_bit hw xs (j/w) (j%w) (Nat.mod_lt j hw),
    Nat.mul_comm (j/w), Nat.div_add_mod]

/-- The packed interval includes the word holding the terminator, even at a word boundary. -/
theorem wordCount_terminator {w : ℕ} (hw : 0 < w) (xs : List Bool) :
    wordCount w xs = (2*xs.length)/w + 1 := by
  unfold wordCount
  rw [show 2*xs.length+1+w-1 = 2*xs.length+w by omega, Nat.add_div_right _ hw]

/-- Every data and tag position, as well as the terminator, has a word in the array. -/
theorem word_in_range {w : ℕ} (hw : 0 < w) (xs : List Bool) (j : ℕ) (hj : j ≤ 2*xs.length) :
    j/w < (pack w xs).length := by
  rw [length_pack, ← wordCount, wordCount_terminator hw]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right hj)

/-- No high bits of the final word need writing. At a word boundary this says
the entire last word, containing the terminator and padding, is zero. -/
theorem last_partial {w : ℕ} (hw : 0 < w) (xs : List Bool) :
    (atWord w xs (2*xs.length)).val % 2^(2*xs.length%w) = (atWord w xs (2*xs.length)).val := by
  apply Nat.mod_eq_of_lt
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases lane : i < w
  · rw [atWord, packed_word_bit hw xs _ _ lane]
    apply letter_end
    have h := Nat.div_add_mod (2*xs.length) w
    rw [Nat.mul_comm] at h
    omega
  · apply Nat.testBit_lt_two_pow
    exact (atWord w xs (2*xs.length)).isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

end RoutingISA.CompactFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPrivateBudget
section
/-! # Private cell input and execution bounds at the physical word interface

The expanded incidence weight and the delivered input bits have different exponents in
Proposition 7.2. A quadratic contribution in the incidence weight still fits the private
input allowance. Fixed polynomial costs in binary index lengths are absorbed by the choice
of the batch exponent.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open Filter TeamScales RoutingISA

/-- A nonempty word width uses at most one physical word per framed input bit. -/
theorem packed_words_le_framed {w : ℕ} (hw : 0 < w) (payload : List Bool) :
    (CompactFrame.pack w payload).length ≤ 2*payload.length+1 := by
  rw [CompactFrame.length_pack, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hw]
  let l := 2*payload.length+1
  change l+w-1 < l.succ*w
  have := Nat.mul_le_mul_left l (show 1 ≤ w from hw)
  rw [Nat.mul_one] at this
  rw [Nat.succ_mul]
  omega

theorem logWidth_pos {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) : 1 ≤ logWidth r n := by
  have h : 2 ≤ 2*(n:ℝ)*r := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    nlinarith
  have : (1:ℝ) ≤ Real.logb 2 (2*(n:ℝ)*r) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    exact (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr h
  have hceil : (1:ℝ) ≤ logWidth r n := this.trans (Nat.le_ceil _)
  exact_mod_cast hceil

private theorem compact_scale {M E n : ℕ} (hn : 1 ≤ n) (hM : M ≤ width n (1/5))
    (hE : E ≤ width n (1/4)) :
    ((M:ℝ)+1)^2+E+1 ≤ 6*(n:ℝ)^(2/5:ℝ) ∧
      ((M:ℝ)+E+1)^96 ≤ 3^96*(n:ℝ)^(24:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hm : (M:ℝ) ≤ (n:ℝ)^(1/5:ℝ) :=
    (Nat.cast_le.mpr hM).trans (Nat.floor_le (Real.rpow_nonneg hnpos.le _))
  have he : (E:ℝ) ≤ (n:ℝ)^(1/4:ℝ) :=
    (Nat.cast_le.mpr hE).trans (Nat.floor_le (Real.rpow_nonneg hnpos.le _))
  have h1 := Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/5)
  have h25 := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/5:ℝ) ≤ 1/4)
  have h40 := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/4:ℝ) ≤ 2/5)
  constructor
  · have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ M+1)
      (show (M:ℝ)+1 ≤ 2*(n:ℝ)^(1/5:ℝ) by linarith) 2
    rw [mul_pow, ← Real.rpow_natCast ((n:ℝ)^(1/5:ℝ)) 2, ← Real.rpow_mul hnpos.le] at h
    norm_num at h
    linarith
  · have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ M+E+1)
      (show (M:ℝ)+E+1 ≤ 3*(n:ℝ)^(1/4:ℝ) by linarith) 96
    rwa [mul_pow, ← Real.rpow_natCast ((n:ℝ)^(1/4:ℝ)) 96, ← Real.rpow_mul hnpos.le,
      show (1/4:ℝ)*(96:ℕ) = 24 by norm_num] at h

/-- One batch exponent works for every fixed coefficient. The work input includes generation,
the final reversal of the bytecode, and the interpreter. The conclusion accounts for the
framed word decoder and the factor of two for native tape steps as well. -/
theorem eventually_private_budget (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r M E w : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) →
      0 < w → w ≤ n → ∀ (payload : List Bool) (work : ℕ),
      payload.length ≤ A*((M+1)^2+E+1)*(logWidth r n+1)^D →
      work ≤ A*(M+E+1)^96*(logWidth r n+1)^D →
      (CompactFrame.pack w payload).length ≤ width n (1/2) ∧
      2*(3*((CompactFrame.pack w payload).length*w)+work) ≤ n^25 := by
  obtain ⟨ω,hω,hp⟩ := exists_polylog_budget D (by norm_num : (0:ℝ) < 1/100)
  refine ⟨ω,hω,fun A => ?_⟩
  let c : ℝ := A*2^D
  have hs := eventually_rpow_gap (by norm_num : (2/5:ℝ)+1/100 < 1/2) (12*c+1)
  have ht := eventually_rpow_gap (by norm_num : (24:ℝ)+1/100 < 25) (6+2*c*3^96)
  filter_upwards [hp,hs,ht,eventually_ge_atTop 1] with n hp hs ht hn
  intro r M E w hr hrω hM hE hw hwn payload work hpayload hwork
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hl : (1:ℝ) ≤ logWidth r n := by exact_mod_cast logWidth_pos hn hr
  have hlog : ((logWidth r n:ℝ)+1)^D ≤ 2^D*(n:ℝ)^(1/100:ℝ) := by
    calc _ ≤ (2*(logWidth r n:ℝ))^D := pow_le_pow_left₀ (by positivity) (by linarith) _
         _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hp r hr hrω) (by positivity)
  obtain ⟨hcompact,hrun⟩ := compact_scale hn hM hE
  have hpl : (payload.length:ℝ) ≤ (A:ℝ)*(((M:ℝ)+1)^2+E+1)*((logWidth r n:ℝ)+1)^D := by
    exact_mod_cast hpayload
  have hc : (payload.length:ℝ) ≤ 6*c*(n:ℝ)^((2/5:ℝ)+1/100) := by
    calc _ ≤ (A:ℝ)*(6*(n:ℝ)^(2/5:ℝ))*(2^D*(n:ℝ)^(1/100:ℝ)) := hpl.trans (by gcongr)
         _ = _ := by rw [Real.rpow_add hnpos]; dsimp [c]; ring
  have hwds : (CompactFrame.pack w payload).length ≤ width n (1/2) := by
    apply (packed_words_le_framed hw payload).trans (Nat.le_floor ?_)
    push_cast
    have h1 := Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 2/5+1/100)
    linarith only [hc,hs,h1]
  refine ⟨hwds,?_⟩
  have hwds' : (CompactFrame.pack w payload).length ≤ n := by
    apply hwds.trans
    have := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/2:ℝ) ≤ 1))
    simpa only [width, Real.rpow_one, Nat.floor_natCast] using this
  have hwl : (work:ℝ) ≤ (A:ℝ)*((M:ℝ)+E+1)^96*((logWidth r n:ℝ)+1)^D := by exact_mod_cast hwork
  have hc' : (work:ℝ) ≤ c*3^96*(n:ℝ)^((24:ℝ)+1/100) := by
    calc _ ≤ (A:ℝ)*(3^96*(n:ℝ)^(24:ℝ))*(2^D*(n:ℝ)^(1/100:ℝ)) := hwl.trans (by gcongr)
         _ = _ := by rw [Real.rpow_add hnpos]; dsimp [c]; ring
  have hwords : ((CompactFrame.pack w payload).length:ℝ)*w ≤ (n:ℝ)^((24:ℝ)+1/100) := by
    calc _ ≤ (n:ℝ)^2 := by rw [pow_two]; exact mul_le_mul (Nat.cast_le.mpr hwds')
                                                (Nat.cast_le.mpr hwn) (by positivity) (by positivity)
         _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  rw [show (25:ℝ) = (25:ℕ) by norm_num, Real.rpow_natCast] at ht
  exact_mod_cast (show (2:ℝ)*(3*(((CompactFrame.pack w payload).length:ℝ)*w)+work) ≤ (n:ℝ)^25 by
    linarith only [ht,hwords,hc'])

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellFragmentWords
section
/-! # Word records inside the sparse generator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

private theorem bank_set (r : Fragment K) (s : Stacks K) (k : K) (xs : List Bool) :
    Function.update (r.bank s) (.inl k) xs = r.bank (Function.update s k xs) := by
  funext i
  cases i with
  | inl j => by_cases h : j = k <;> simp [bank, h]
  | inr j => simp [bank]

private theorem bank_temp (r : Fragment K) (s : Stacks K) (k : r.Scratch) :
    Function.update (r.bank s) (.inr k) [] = r.bank s := Function.update_eq_self (.inr k) (r.bank s)

/-- Copy a stack verbatim, overwriting the destination. -/
def copyWord (src dst : K) : Fragment K where
  Scratch := Unit
  body := Structured.lower (copy (.inl src) (.inl dst) (.inr ()))

/-- A copy reads the source once and clears any preceding destination value. -/
theorem copyWord_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) :
    ∃ t ≤ 2*(7*(s src).length+2*(s dst).length+7),
      (copyWord src dst).Runs t s (Function.update s dst (s src)) := by
  let r := copyWord src dst
  have h := eval_copy (a := Sum.inl src) (b := Sum.inl dst) (tmp := Sum.inr ())
    (by simpa) (by simp) (by simp) (r.bank s)
  obtain ⟨t,ht,hr⟩ := Structured.run h
  erw [bank_set r s dst (s src), bank_temp r _ ()] at hr
  exact ⟨t, ht, hr⟩

/-- Add a framed copy of the source to the front of the destination, consuming the source. -/
def prepend (src dst : K) : Fragment K where
  Scratch := Unit
  body := Structured.lower (prependRecord (.inl src) (.inl dst) (.inr ()))

/-- Framing one input field uses six source scans plus fixed control overhead. -/
theorem prepend_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) :
    ∃ t ≤ 2*(6*(s src).length+5), (prepend src dst).Runs t s
      (Function.update (Function.update s src []) dst (codeWord (s src) ++ s dst)) := by
  let r := prepend src dst
  have h := eval_prependRecord (a := Sum.inl src) (b := Sum.inl dst) (tmp := Sum.inr ())
    (by simpa) (by simp) (by simp) (r.bank s) rfl
  obtain ⟨t,ht,hr⟩ := Structured.run h
  erw [bank_set r s src [], bank_set r _ dst (codeWord (s src) ++ s dst)] at hr
  exact ⟨t,ht,hr⟩

def splitPorts (src dst : K) : Fin 3 → K ⊕ Unit := threeRegs (.inl src) (.inl dst) (.inr ())

/-- Remove one self-delimiting word from the source, putting its digits in order on the
empty destination and retaining the unconsumed suffix on the source. -/
def split (src dst : K) : Fragment K where
  Scratch := Unit
  body := (Structured.lower (splitPair (K := Fin 3) 1 0 2)).onPorts (splitPorts src dst)

/-- Extraction costs depend on the extracted word; subsequent records are never scanned. -/
theorem split_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) (x rest : List Bool)
    (hs : s src = codeWord x ++ rest) (he : s dst = []) :
    ∃ t ≤ 2*(7*x.length+10), (split src dst).Runs t s
      (Function.update (Function.update s src rest) dst x) := by
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_splitPair (K := Fin 3) (a := 1) (b := 0) (tmp := 2)
    (by decide) (by decide) (by decide) x rest)
  refine ⟨t, ht, ?_⟩
  apply (Structured.lower (splitPair (K := Fin 3) 1 0 2)).runs_onPorts_framed (ports := splitPorts src dst) (threeRegs_inj (a := (Sum.inl src : K ⊕ Unit)) (b := .inl dst) (c := .inr ()) (by simpa : Sum.inl src ≠ (Sum.inl dst : K ⊕ Unit))
    (by simp) (by simp)) hr
  · intro i
    fin_cases i
    · change s src = single (0 : Fin 3) (codeWord x ++ rest) 0
      simpa using hs
    · change s dst = single (0 : Fin 3) (codeWord x ++ rest) 1
      simpa [single] using he
    · change [] = single (0 : Fin 3) (codeWord x ++ rest) 2
      simp [single]
  · intro i
    fin_cases i
    · change Function.update (Function.update s src rest) dst x src = both (1 : Fin 3) 0 x rest 0
      simp [both, hd]
    · change Function.update (Function.update s src rest) dst x dst = both (1 : Fin 3) 0 x rest 1
      simp [both, single]
    · change [] = both (1 : Fin 3) 0 x rest 2
      simp [both, single]
  · intro j hn
    cases j with
    | inr j => rfl
    | inl j =>
      have h₁ : src ≠ j := by intro h; exact hn 0 (by simp [splitPorts, threeRegs, h])
      have h₂ : dst ≠ j := by intro h; exact hn 1 (by simp [splitPorts, threeRegs, h])
      change Function.update (Function.update s src rest) dst x j = s j
      rw [Function.update_of_ne h₂.symm, Function.update_of_ne h₁.symm]

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLoopBound
section
/-! # Decoding the loop trip count on private tapes

The number of copies comes in binary. Reversing its little-endian digits onto a framed
stack permits the existing doubling parser to prepare the unary iteration counter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

def prepBody (b : Bool) : Routine (Fin 2) (Unit ⊕ Unit) :=
  (Routine.push 1 b).followedBy (Routine.push 1 true)

def prepLoop :=
  Routine.popLoop 0 (fun _ => true) (prepBody false) (prepBody true)

def prep : FiniteRoutine (Fin 2) :=
  .ofRoutine ((Routine.push 1 false).followedBy prepLoop)

def two (x y : List Bool) : Stacks (Fin 2) := ![x,y]

private theorem two_right (x y : List Bool) : two x y 1 = y := rfl

private theorem setFirst (x y z : List Bool) : Function.update (two x y) 0 z = two z y := by
  funext i; fin_cases i <;> simp [two]

private theorem setSecond (x y z : List Bool) : Function.update (two x y) 1 z = two x z := by
  funext i; fin_cases i <;> simp [two]

private theorem prepBody_run (b : Bool) (x y : List Bool) :
    (prepBody b).Runs 2 (two x y) (two x (true :: b :: y)) := by
  apply Routine.Runs.followedBy (u := two x (b :: y)) (n := 1) (m := 1)
  · simpa only [setSecond,two_right] using Routine.runs_push 1 b (two x y)
  · simpa only [setSecond,two_right] using Routine.runs_push 1 true (two x (b :: y))

private def tags : List Bool → List Bool
  | [] => []
  | b :: xs => true :: b :: tags xs

private theorem tags_append (x y : List Bool) : tags (x++y) = tags x ++ tags y := by
  induction x with | nil => rfl | cons b x ih => simp [tags, ih]

private theorem frame_eq (x : List Bool) : FieldDecoder.frame x = tags x ++ [false] := by
  induction x with | nil => rfl | cons b x ih => simp [FieldDecoder.frame, tags, ih]

private theorem prepLoop_run (x y : List Bool) :
    prepLoop.Runs (3*x.length+1) (two x y) (two [] (tags x.reverse ++ y)) := by
  induction x generalizing y with
  | nil => exact Routine.Runs.popLoop_empty _ _ _ _ (show two [] y 0 = [] from rfl)
  | cons b x ih =>
    rw [List.length_cons, Nat.mul_succ, show 3*x.length+3+1 = 1+2+(3*x.length+1) by omega,
      List.reverse_cons, tags_append, List.append_assoc]
    have body := prepBody_run b x y
    have pop : Function.update (two (b::x) y) 0 x = two x y := setFirst ..
    cases b
    · exact Routine.Runs.popLoop_false_continue (s := two (false::x) y) 0 _ _ _ rfl rfl
        (pop ▸ body) (ih _)
    · exact Routine.Runs.popLoop_true_continue (s := two (true::x) y) 0 _ _ _ rfl rfl
        (pop ▸ body) (ih _)

private theorem prep_run (xs : List Bool) : prep.Runs (1+(3*xs.length+1)) (two xs [])
    (two [] (FieldDecoder.frame xs.reverse)) := by
  rw [frame_eq]
  apply Routine.Runs.followedBy (u := two xs [false])
  · simpa only [setSecond,two_right] using Routine.runs_push 1 false (two xs [])
  · exact prepLoop_run xs [false]

private theorem magnitude_append (xs ys : List Bool) (a : ℕ) :
    FieldDecoder.magnitude a (xs++ys) = FieldDecoder.magnitude (FieldDecoder.magnitude a xs) ys := by
  induction xs generalizing a with | nil => rfl | cons b xs ih => exact ih (2*a+b.toNat)

private theorem magnitude_reverse (xs : List Bool) :
    FieldDecoder.magnitude 0 xs.reverse = wordValue xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.reverse_cons, magnitude_append, ih]
    cases b <;> simp [FieldDecoder.magnitude, wordValue, Nat.add_comm]

variable {K : Type} [DecidableEq K]

def ports (src : K) : Fin 2 → K ⊕ Bool := ![.inl src,.inr false]
def fieldPorts (dst : K) : FieldDecoder.Port → K ⊕ Bool
  | .input => .inr false
  | .count => .inl dst
  | .scratch => .inr true

def finished (q : FieldDecoder.Phase) := q == .done

/-- Binary source is consumed, destination receives one marker per iteration. -/
def loopBound (src dst : K) : Fragment K where
  Scratch := Bool
  body := (prep.onPorts (ports src)).followedBy
    (.ofStackCode FieldDecoder.code (fieldPorts dst) .tag finished)

private def middle (s : Stacks K) (src : K) (xs : List Bool) : Stacks (K ⊕ Bool) :=
  Sum.elim (Function.update s src []) (fun b => if b then [] else FieldDecoder.frame xs.reverse)

/-- The true number of loop iterations is decoded privately at cost proportional to the
digit length times the local trip count, including a zero bound. -/
theorem loopBound_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) (a : ℕ)
    (hs : s src = a.bits) (ht : s dst = []) :
    ∃ d ≤ (7*a+8)*a.bits.length+3, (loopBound src dst).Runs d s
      (Function.update (Function.update s src []) dst (List.replicate a true)) := by
  let xs := a.bits
  have hm : FieldDecoder.magnitude 0 xs.reverse = a := (magnitude_reverse xs).trans (wordValue_bits a)
  have clock := FieldDecoder.steps_le 0 xs.reverse
  rw [hm, List.length_reverse] at clock
  refine ⟨(1+(3*xs.length+1))+FieldDecoder.steps 0 xs.reverse, ?_, ?_⟩
  · dsimp only [xs] at *
    rw [show 7*a+8 = 3+(7*a+5) by omega, Nat.add_mul]; omega
  apply FiniteRoutine.Runs.followedBy (t := middle s src xs)
  · have hp : Function.Injective (ports src) := by
      intro i j h; fin_cases i <;> fin_cases j <;> simp_all [ports]
    apply prep.runs_onPorts_framed hp (prep_run xs)
    · intro i; fin_cases i
      · exact hs
      · rfl
    · intro i; fin_cases i
      · exact Function.update_self ..
      · rfl
    · intro j hj
      rcases j with (k | b)
      · have hn : k ≠ src := fun he => hj 0 (congrArg Sum.inl he.symm)
        exact Function.update_of_ne hn ..
      · cases b with | true => rfl | false => exact (hj 1 rfl).elim
  · have r := FieldDecoder.run xs.reverse [] 0
    rw [List.append_nil, hm] at r
    have hp : Function.Injective (fieldPorts dst) := by
      intro i j h; cases i <;> cases j <;> simp_all [fieldPorts]
    have hn : ∀ q, finished q = true → (FieldDecoder.code q).returns = true := by
      intro q h; cases q <;> simp_all [finished, FieldDecoder.code, StackOp.returns]
    apply FiniteRoutine.runs_ofStackCode_framed (ports := fieldPorts dst) (normal := finished)
      hp rfl rfl hn r
    · intro i; cases i with
      | input | scratch => rfl
      | count => exact (Function.update_of_ne hd.symm ..).trans ht
    · intro i; cases i with
      | input | scratch => rfl
      | count => exact Function.update_self ..
    · intro j hj
      rcases j with (k|b)
      · have hn : k ≠ dst := fun he => hj .count (congrArg Sum.inl he.symm)
        exact Function.update_of_ne hn ..
      · cases b
        · exact (hj .input rfl).elim
        · exact (hj .scratch rfl).elim

end CellMacro.Generator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLoopCounter
section
/-! # Binary loop index for repeated sparse private blocks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

/-- Release a port's contents before returning to the caller. -/
def erase (k : K) : Fragment K := plain (Structured.lower (clear k))

/-- Erasing costs at most twice the checked time of the binary stack clear program. -/
theorem erase_run (k : K) (s : Stacks K) :
    ∃ t ≤ 2*(2*(s k).length+1), (erase k).Runs t s (Function.update s k []) := by
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_clear k s)
  exact ⟨t,ht,runs_plain hr⟩

/-- Increment and normalize the canonical little-endian counter held on a caller port. -/
def advance (k : K) : Fragment K where
  Scratch := Bool
  body := Structured.lower <| .seq (increment (.inl k) (.inr false) (.inr true))
    (normalize (.inl k) (.inr false) (.inr true))

private theorem stepEval (k : K) (s : Stacks K) (a : ℕ) (hs : s k = a.bits) :
    ∃ t ≤ 14*a.bits.length+42, Eval
      (.seq (increment (.inl k) (.inr false) (.inr true))
        (normalize (.inl k) (.inr false) (.inr true)))
      (Sum.elim s (fun _ : Bool => []))
      (Sum.elim (Function.update s k (a+1).bits) (fun _ : Bool => [])) t := by
  let v : Stacks (K ⊕ Bool) := Sum.elim s (fun _ => [])
  let mid := Function.update v (.inl k) (incrementWord a.bits)
  have clean {u : Stacks (K ⊕ Bool)} (h0 : u (.inr false) = []) (h1 : u (.inr true) = []) :
      Function.update (Function.update u (.inr false) []) (.inr true) [] = u := by
    have hc : Function.update u (.inr false) [] = u := Function.update_eq_self_iff.mpr h0.symm
    rw [hc]
    exact Function.update_eq_self_iff.mpr h1.symm
  obtain ⟨t,ht,hr⟩ := eval_increment (a := Sum.inl k) (tmp := Sum.inr false) (flag := Sum.inr true)
    (by simp) (by simp) (by simp) v
  have hu : v (.inl k) = a.bits := hs
  rw [hu, clean (by rfl) (by rfl)] at hr
  obtain ⟨d,hd,hn⟩ := eval_normalize (a := Sum.inl k) (tmp := Sum.inr false) (flag := Sum.inr true)
    (by simp) (by simp) (by simp) mid
  have hm : mid (.inl k) = incrementWord a.bits := Function.update_self ..
  rw [hm, clean (by rfl) (by rfl)] at hn
  have hnrm : normalizeWord (incrementWord a.bits) = (a+1).bits := by
    rw [normalizeWord_eq_bits, incrementWord_value, wordValue_bits]
  rw [hnrm] at hn
  have he : Function.update mid (.inl k) (a+1).bits = Sum.elim (Function.update s k (a+1).bits) (fun _ => []) := by
    dsimp only [mid]
    rw [Function.update_idem]
    funext i
    rcases i with (j|b)
    · change Function.update v (.inl k) (a+1).bits (.inl j) = Function.update s k (a+1).bits j
      by_cases h : j = k
      · subst j; simp
      · rw [Function.update_of_ne (fun he => h (Sum.inl.inj he)), Function.update_of_ne h]
        rfl
    · change Function.update v (.inl k) (a+1).bits (.inr b) = []
      rw [Function.update_of_ne (by simp)]
      rfl
  rw [he] at hn
  refine ⟨1+t+d, ?_, Eval.seq hr hn⟩
  rw [hu] at ht
  rw [hm] at hd
  have hg := incrementWord_length a.bits
  change t ≤ 7*a.bits.length+2*0+2*0+18 at ht
  change d ≤ 7*(incrementWord a.bits).length+2*0+2*0+16 at hd
  omega

/-- Increment works through arbitrarily many carry bits and canonicalizes the result. -/
theorem advance_run (k : K) (s : Stacks K) (a : ℕ) (hs : s k = a.bits) :
    ∃ t ≤ 2*(14*a.bits.length+42), (advance k).Runs t s (Function.update s k (a+1).bits) := by
  obtain ⟨t,ht,hr⟩ := stepEval k s a hs
  obtain ⟨d,hd,h⟩ := Structured.run hr
  exact ⟨d,hd.trans (Nat.mul_le_mul_left _ ht),h⟩

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellRecordScan
section
/-! # Reading sparse generator records once, in order

The reader extracts only the current command into private scratch. Its extent is recorded in
the bit framing. A nested body can be replayed by retaining its framed description locally.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

/-- Record stream with an iteration marker in front of each self-delimiting command. -/
def records : List (List Bool) → List Bool
  | [] => []
  | row :: rest => true :: (codeWord row ++ records rest)

def rowPorts : IO → IO ⊕ Unit
  | .row => .inr ()
  | .env => .inl .env
  | .out => .inl .out

private theorem rowPorts_inj : Function.Injective rowPorts := by
  intro a b h; cases a <;> cases b <;> simp_all [rowPorts]

def iteration (handler : Fragment IO) : Fragment (IO ⊕ Unit) :=
  (Fragment.split (.inl .row) (.inr ())).seq (handler.mount rowPorts)

/-- A finite driver for every sparse command list handled by the given fixed dispatcher. -/
def scan (handler : Fragment IO) : Fragment IO :=
  (Fragment.each (.inl .row) (iteration handler)).hide

private def work (rest env out row : List Bool) : Stacks (IO ⊕ Unit) :=
  Sum.elim (io rest env out) fun _ => row

private theorem setDir (a e o r v : List Bool) :
    Function.update (work a e o r) (.inl .row) v = work v e o r := by
  funext i; cases i with
  | inl k => cases k <;> simp [work,io]
  | inr u => simp [work]

private theorem setRow (a e o r v : List Bool) :
    Function.update (work a e o r) (.inr ()) v = work a e o v := by
  funext i
  cases i with
  | inl k => simp [work]
  | inr u => cases u; simp [work]

private theorem iteration_run (handler : Fragment IO) (row rest env out emitted : List Bool)
    {t : ℕ} (h : handler.Runs t (io row env out) (io [] env (emitted.reverse ++ out))) :
    ∃ u ≤ 2*(7*row.length+10)+t, (iteration handler).Runs u
      (work (codeWord row ++ rest) env out []) (work rest env (emitted.reverse ++ out) []) := by
  obtain ⟨u, hu, split⟩ := Fragment.split_run (src := (Sum.inl IO.row : IO ⊕ Unit))
    (dst := Sum.inr ()) (by simp) (work (codeWord row ++ rest) env out []) row rest rfl rfl
  rw [setDir, setRow] at split
  refine ⟨u+t, by omega, Fragment.runs_seq _ _ split ?_⟩
  apply handler.runs_mount rowPorts_inj h
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro k hk
    rcases k with (k|u)
    · cases k with
      | row => rfl
      | env => exact (hk .env rfl).elim
      | out => exact (hk .out rfl).elim
    · cases u; exact (hk .row rfl).elim

private theorem scan_steps {α : Type} (handler : Fragment IO) (payload emitted : α → List Bool)
    (cost : α → ℕ) (env : List Bool) (rows : List α) (out : List Bool)
    (h : ∀ a ∈ rows, ∀ acc, ∃ t ≤ cost a, handler.Runs t (io (payload a) env acc)
      (io [] env ((emitted a).reverse ++ acc))) :
    ∃ d ≤ (rows.map (fun a => 2*(7*(payload a).length+10)+cost a+1)).sum+1,
      (Fragment.each (.inl .row) (iteration handler)).Runs d
        (work (records (rows.map payload)) env out [])
        (work [] env ((rows.flatMap emitted).reverse ++ out) []) := by
  induction rows generalizing out with
  | nil =>
    exact ⟨1, le_rfl, Fragment.each_empty _ _ _ rfl⟩
  | cons a rows ih =>
    obtain ⟨t, ht, hr⟩ := h a List.mem_cons_self out
    obtain ⟨u, hu, run⟩ := iteration_run handler (payload a) (records (rows.map payload))
      env out (emitted a) hr
    obtain ⟨d, hd, next⟩ := ih ((emitted a).reverse ++ out) (fun i hi => h i (List.mem_cons_of_mem _ hi))
    refine ⟨1+u+d, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [List.map_cons, records, List.flatMap_cons, List.reverse_append, List.append_assoc]
      apply Fragment.each_cons (u := work (records (rows.map payload)) env ((emitted a).reverse ++ out) [])
        (s := work (true :: (codeWord (payload a) ++ records (rows.map payload))) env out []) rfl _ next
      rwa [setDir]

/-- All sparse commands are passed to the dispatcher exactly once. The stream-processing
overhead is linear in the total encoded length, including for empty command lists. -/
theorem scan_run {α : Type} (handler : Fragment IO) (payload emitted : α → List Bool)
    (cost : α → ℕ) (env : List Bool) (rows : List α) (out : List Bool)
    (h : ∀ a ∈ rows, ∀ acc, ∃ t ≤ cost a, handler.Runs t (io (payload a) env acc)
      (io [] env ((emitted a).reverse ++ acc))) :
    ∃ d ≤ (rows.map (fun a => 2*(7*(payload a).length+10)+cost a+1)).sum+1,
      (scan handler).Runs d (io (records (rows.map payload)) env out)
        (io [] env ((rows.flatMap emitted).reverse ++ out)) := by
  obtain ⟨d, hd, run⟩ := scan_steps handler payload emitted cost env rows out h
  exact ⟨d,hd,Fragment.runs_hide run⟩

end CellMacro.Generator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellMoveWord
section
/-! # Order-preserving transfer of a generator word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

/-- Updating one public register does not affect the private bank. -/
theorem update_left {J : Type} [DecidableEq J] (s : Stacks K) (z : Stacks J) (k : K) (w : List Bool) :
    Function.update (Sum.elim s z) (.inl k) w = Sum.elim (Function.update s k w) z := by
  funext i
  cases i with
  | inl i => by_cases hi : i = k <;> simp [hi]
  | inr i => simp

/-- Updating one private register does not affect the public bank. -/
theorem update_right {J : Type} [DecidableEq J] (s : Stacks K) (z : Stacks J) (j : J) (w : List Bool) :
    Function.update (Sum.elim s z) (.inr j) w = Sum.elim s (Function.update z j w) := by
  funext i
  cases i with
  | inl i => simp
  | inr i => by_cases hi : i = j <;> simp [hi]

/-- Move a word to an empty destination, using two reversals through a private register. -/
def moveWord (src dst : K) : Fragment K where
  Scratch := Unit
  body := Structured.lower (move (.inl src) (.inl dst) (.inr ()))

/-- Both the source and the temporary register are empty on return. -/
theorem moveWord_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) (hdst : s dst = []) :
    ∃ t ≤ 2*(4*(s src).length+3), (moveWord src dst).Runs t s
      (Function.update (Function.update s src []) dst (s src)) := by
  let r := moveWord src dst
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_move (a := Sum.inl src) (b := Sum.inl dst)
    (tmp := Sum.inr ()) (by simpa) (by simp) (by simp) (r.bank s) hdst rfl)
  refine ⟨t, ht, ?_⟩
  erw [update_left, update_left] at hr
  exact hr

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Fused.B0221
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISAHeader
section
/-!
# Reading the common branch and checking physical relay bits

Each team checks its incident prefix words, each occupied relay position,
and every padding bit directly in its own input segment. The reference
partner is team zero except at team zero, which uses team one. The canonical
unit branch is encoded by zero and the evaluation branch by one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Load the common physical sizes and verify the positive divisor, available
reference partner, and nonempty prefix. -/
def headerSetup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 14 2,
  readFrame 2 62 63 0, readFrame 3 62 63 1, readFrame 4 62 63 4,
  readFrame 5 62 63 2, readFrame 6 62 63 5, readFrame 9 62 63 25,
  requireLt 14 3, requireLt 2 3, requireLt 0 4, requireLt 0 5, requireLt 0 6,
  .binary .mul 7 4 5, .ifLt 7 6 .reject .nop,
  .ifEq 2 0 (.copy 8 1) (.copy 8 0)]

/-- Read one physical block word using the partner and flat position registers. -/
def readPhysical (partner position dst : Reg) : Code :=
  .block [.copy 30 partner, .copy 31 position, physicalAddress, .load dst 48]

/-- Range-check and save a reference bit, then increment the bit cursor. -/
def saveHeaderBit : Code := .block [
  requireLt 12 14, .binary .add 13 9 10, .store 13 12, .binary .add 10 10 1]

/-- One iteration copying the common header, including its bit-range check. -/
def copyHeaderBit : Code := .seq (readPhysical 8 10 12) saveHeaderBit
/-- Copy the reference block's common header bit by bit into contiguous memory.
The live word is checked to encode a bit at every position. -/
def copyHeader : Code := .block [
  .copy 10 0, .whileLt 10 6 copyHeaderBit]

/-- Load the reference copy, compare the two bits, and advance the cursor. -/
def compareSavedBit : Code := .block [
  .binary .add 13 9 10, .load 15 13, requireEq 12 15, .binary .add 10 10 1]

/-- One equality test against a previously stored reference bit. -/
def compareHeaderBit : Code := .seq (readPhysical 11 10 12) compareSavedBit
/-- Process a complete incident prefix, skipping the absent self block. -/
def compareHeaderPartner : Code := .block [
  .ifEq 11 2 .nop (.block [.copy 10 0, .whileLt 10 6 compareHeaderBit]),
  .binary .add 11 11 1]

/-- Compare every other incident prefix against the reference copy. A
disagreement rejects before any evaluation instruction runs. -/
def compareHeaders : Code := .block [
  .copy 11 0, .whileLt 11 3 compareHeaderPartner]

/-- Obtain one common header before branching. -/
def readBroadcast : Code := .block [headerSetup, copyHeader, compareHeaders]

/-- Check all positions of the team's physical input blocks against zero on
the unit branch. There are no branch guesses or private macro calls. -/
def unitLinks : Code := .block [
  headerSetup, .copy 11 0, .whileLt 11 3 (.block [
    .ifEq 11 2 .nop (.block [.copy 10 0, .whileLt 10 7 (.block [
      .copy 30 11, .copy 31 10, physicalAddress, .load 12 48, requireEq 12 0, .binary .add 10 10 1])]),
    .binary .add 11 11 1])]

/-- At a relay, compare the endpoint legs using their two actual addresses,
one check per occupied local quotient. Registers 21 and 23 are the endpoints,
22 is the current team (relay), and 28 is the count for this ordered list. -/
def compareRelayPositions : Code := .block [
  .copy 16 0, .whileLt 16 28 (.block [
    .copy 32 21, .copy 33 22, .copy 34 23, .copy 35 16, legAddress, .load 17 48,
    .copy 32 23, .copy 33 22, .copy 34 21, .copy 35 16, legAddress, .load 14 48,
    requireEq 17 14, requireLt 17 2, .binary .add 16 16 1])]

/-- Scan the sparse endpoint-pair table and expand only local relay positions.
A pair in which this team is an endpoint has scheduled length zero. -/
def checkRelays : Code := .block [
  tableSetup, readFrame 22 62 63 0, .copy 21 0,
  .whileLt 21 3 (.block [
    .binary .add 23 21 1, .whileLt 23 3 (.block [
      scheduledLengthWord, compareRelayPositions, .binary .add 23 23 1]),
    .binary .add 21 21 1])]

/-- Validate the sum of the header and both direction widths, then check all
unused physical positions to the end of each incident block. -/
def checkPadding : Code := .block [
  headerSetup, readFrame 19 62 63 18, .copy 11 0, .whileLt 11 3 (.block [
    .ifEq 11 2 .nop (.block [
      pairAddress 13 2 11 3 19, .load 16 13, pairAddress 13 11 2 3 19, .load 17 13,
      .binary .add 10 6 16, .ifLt 10 6 .reject .nop,
      .binary .add 18 10 17, .ifLt 18 10 .reject .nop, .copy 10 18, .ifLt 7 10 .reject .nop,
      .whileLt 10 7 (.block [
        .copy 30 11, .copy 31 10, physicalAddress, .load 12 48, requireEq 12 0,
        .binary .add 10 10 1])]),
    .binary .add 11 11 1])]

namespace CellDispatch

/-- Load the team number and the base and length of the cell directory. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 3, readFrame 3 62 63 0,
  readFrame 4 62 63 14, readFrame 5 62 63 15, .copy 6 0]

/-- Compute the next row address and read its owner. -/
def readOwner : Code := .block [.binary .mul 7 6 2, .binary .add 7 7 4, .load 8 7]

/-- Read the base and the length of the argument interval. -/
def readArgs : Code := .block [.binary .add 7 7 1, .load 9 7, .binary .add 7 7 1, .load 10 7]

/-- Advance one directory row. -/
def increment : Code := .binary .add 6 6 1

/-- Conditional private call for the row followed by the common cursor advance. -/
def body : Code := .seq readOwner (.seq
  (.ifEq 3 8 (.seq readArgs (.call 0 9 10)) .nop) increment)

end CellDispatch

/-- Visit the word-level public cell-call directory. Each row is (owner,
argument address, argument length), and only its assigned owner calls
private routine zero on that contiguous word interval. -/
def callOwnedCells : Code := .seq CellDispatch.setup (.whileLt 6 5 CellDispatch.body)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACallModel
section
/-!
# Cell-call directory and signed call records

Three words describe each cell. Only its owner reads the argument address and length
and supplies the contiguous argument to private routine zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

/-- The team number and bounds of the directory scan. -/
structure Frame where
  /-- Number identifying the current team. -/
  team : ℕ
  /-- First word of the three-word directory. -/
  base : ℕ
  /-- Number of directory rows. -/
  count : ℕ

/-- The three fields come from the live shared memory named by public operand zero. -/
def Frame.ofMemory {w : ℕ} (pub : Arg → Word w) (m : Memory w) : Frame :=
  ⟨(m (pub 0).val).val, (m ((pub 0).val + 14)).val, (m ((pub 0).val + 15)).val⟩

/-- The register invariant at row boundaries. -/
def Frame.Ready {w : ℕ} (f : Frame) (i : ℕ) (s : Bank w) : Prop :=
  (s 0).val = 0 ∧ (s 1).val = 1 ∧ (s 2).val = 3 ∧ (s 3).val = f.team ∧
    (s 4).val = f.base ∧ (s 5).val = f.count ∧ (s 6).val = i

/-- Address of the owner column of the indexed row. -/
def Frame.address (f : Frame) (i : ℕ) := i * 3 + f.base

/-- Chronological record of a genuine read from a directory word. -/
def loadEvent {w : ℕ} (m : Memory w) (a : ℕ) : TeamRAM.Event w :=
  ⟨.ordinary (some (a, none)), [m a], [], .plus⟩

/-- The fixed sixteen-instruction setup visits the three frame words in order. -/
def setupTrace {w : ℕ} (pub : Arg → Word w) (m : Memory w) : List (TeamRAM.Event w) :=
  [tick w, tick w, tick w, tick w, tick w, tick w, loadEvent m (pub 0).val,
   tick w, tick w, tick w, loadEvent m ((pub 0).val + 14),
   tick w, tick w, tick w, loadEvent m ((pub 0).val + 15), tick w]

/-- The two argument columns of row `i` determine the precise burst that is charged. -/
def Frame.burst {w : ℕ} (f : Frame) (m : Memory w) (i : ℕ) : TeamTranscript.Action (Word w) :=
  .burst (m (f.address i + 1)).val (m (f.address i + 2)).val

/-- A private path carries its complete choice string and its integer sign. -/
abbrev Outcome := List Bool × TeamRAM.Sign

/-- The native event carries the actual arguments as well as the choice string and sign. -/
def Frame.callEvent {w : ℕ} (f : Frame) (m : Memory w) (i : ℕ) (o : Outcome) : TeamRAM.Event w :=
  ⟨f.burst m i, TeamRAM.previous m (f.burst m i), o.1, o.2⟩

/-- The row has either its owner's exact private path or the unique skipped outcome. -/
def Frame.Valid {w : ℕ} (f : Frame) (m : Memory w) (macros : TeamOpcode.Macros w 8)
    (i : ℕ) (result : Option Outcome) : Prop :=
  if (m (f.address i)).val = f.team then
    ∃ o, result = some o ∧ (m (f.address i + 1)).val + (m (f.address i + 2)).val ≤ 2^w ∧
      macros 0 (TeamRAM.previous m (f.burst m i)) o.1 = some o.2
  else result = none

/-- The exact directory history of one loop iteration, including its true guard. -/
def Frame.rowTrace {w : ℕ} (f : Frame) (m : Memory w) (i : ℕ)
    (result : Option Outcome) : List (TeamRAM.Event w) :=
  [tick w, tick w, tick w, loadEvent m (f.address i), tick w] ++
    (match result with
    | none => [tick w]
    | some o => [tick w, loadEvent m (f.address i + 1), tick w, loadEvent m (f.address i + 2),
        f.callEvent m i o]) ++ [tick w]

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISABroadcastModel
section
/-!
# Fitted data for the common-prefix reader

All fields below are read from the actual initialized scratch frame. The
processor input comes before that frame; the header copy comes after it.
Consequently copying even the last prefix bit preserves both the frame and
the original physical slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Seven natural parameters consumed by the finite common-prefix reader. -/
structure BroadcastFrame where
  /-- Number of the team running the evaluator. -/
  team : ℕ
  /-- Total number of teams. -/
  teams : ℕ
  /-- Processor count per team. -/
  processors : ℕ
  /-- Length of each literal and each extra pin field. -/
  literal : ℕ
  /-- Exterior field width per processor and other team. -/
  link : ℕ
  /-- Number of common prefix bits per unordered physical block. -/
  header : ℕ
  /-- Address of the private copy of the common header. -/
  dst : ℕ

/-- Number of input words belonging to one processor. -/
def BroadcastFrame.stride (f : BroadcastFrame) : ℕ := 2*f.literal + (f.teams-1)*f.link

/-- Capacity of one whole physical link block. -/
def BroadcastFrame.capacity (f : BroadcastFrame) : ℕ := f.link*f.processors

/-- Public reference partner for this team. -/
def BroadcastFrame.partner (f : BroadcastFrame) : ℕ := if f.team = 0 then 1 else 0

/-- The seven fields have the declared values in the addressed memory image. -/
def BroadcastFrame.At (f : BroadcastFrame) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop :=
  frameField pub mem 0 = f.team ∧ frameField pub mem 1 = f.teams ∧
  frameField pub mem 2 = f.processors ∧ frameField pub mem 3 = f.literal ∧
  frameField pub mem 4 = f.link ∧ frameField pub mem 5 = f.header ∧ frameField pub mem 25 = f.dst

/-- Numeric word, input, and allocation bounds used at startup. -/
structure BroadcastFrame.Fits (f : BroadcastFrame) (w frameBase : ℕ) : Prop where
  /-- The relay pool is nonempty. -/
  three : 2 < f.teams
  /-- The caller is a live team. -/
  own : f.team < f.teams
  /-- At least one physical processor. -/
  procs : 0 < f.processors
  /-- Positive exterior link width. -/
  width : 0 < f.link
  /-- A branch bit occurs in the common prefix. -/
  branch : 0 < f.header
  /-- The entire common prefix occurs in every block. -/
  cap : f.header ≤ f.capacity
  /-- The packed frame follows all processor input words. -/
  input : f.processors*f.stride ≤ frameBase
  /-- The broadcast copy does not overlap the frame. -/
  frame : frameBase+31 ≤ f.dst
  /-- All addresses, including the end sentinel, fit at the physical word width. -/
  out : f.dst+f.header < 2^w

/-- Registers initialized by `headerSetup` and retained throughout the scan. -/
def BroadcastFrame.Stable (f : BroadcastFrame) (s : Reg → ℕ) : Prop :=
  s 0 = 0 ∧ s 1 = 1 ∧ s 2 = f.team ∧ s 3 = f.teams ∧ s 4 = f.link ∧
  s 5 = f.processors ∧ s 6 = f.header ∧ s 7 = f.capacity ∧ s 8 = f.partner ∧
  s 9 = f.dst ∧ s 14 = 2

/-- Flat physical input address in this team's processor segment. -/
def BroadcastFrame.addr (f : BroadcastFrame) (partner bit : ℕ) : ℕ :=
  physicalBitAddress f.team f.teams f.literal f.link partner bit

/-- The reference partner differs from the caller and is a real team. -/
theorem BroadcastFrame.partner_spec (f : BroadcastFrame) (h : 2 < f.teams) :
    f.partner ≠ f.team ∧ f.partner < f.teams := by
  unfold partner
  split <;> omega

/-- Every allocated physical block bit precedes the scratch frame. -/
theorem BroadcastFrame.addr_lt_input (f : BroadcastFrame) {w b : ℕ} (fit : f.Fits w b)
    {v j : ℕ} (hv : v < f.teams) (hd : v ≠ f.team) (hj : j < f.capacity) :
    f.addr v j < f.processors*f.stride := by
  have hj' : j < f.processors * f.link := by simpa only [capacity, Nat.mul_comm] using hj
  obtain ⟨hdiv,_,hu⟩ := physicalBitAddress_bounds fit.own hv hd fit.width hj'
  have hh := Nat.mul_le_mul_right f.stride (Nat.succ_le_of_lt hdiv)
  rw [Nat.succ_mul] at hh
  change physicalBitAddress f.team f.teams f.literal f.link v j < _
  change _ < j/f.link*f.stride + f.literal + (f.teams-1)*f.link at hu
  have hls : f.literal + (f.teams-1)*f.link ≤ f.stride := by dsimp [stride]; omega
  omega

private theorem readFrameSafeFixed {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0+f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

/-- The fixed header setup computes the capacity and the reference partner on
the true shared memory and satisfies all guards. -/
theorem headerSetup_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) :
    ∃ es t, Runs pub macros headerSetup s m es t m ∧ traceCost es ≤ headerSetup.slots ∧
      f.Stable (readings t) := by
  obtain ⟨h0,h1,h2,_,h4,h5,h25⟩ := image
  have hframe : (pub 0).val+25 < 2^w := by have := fit.frame; have := fit.out; omega
  have hframe' : readings pub 0+25 < 2^w := hframe
  have hpair : f.link ≤ f.stride := by
    have h := Nat.le_mul_of_pos_left f.link (by have := fit.three; omega : 0 < f.teams-1)
    exact h.trans (Nat.le_add_left ..)
  have hcap : f.link*f.processors < 2^w := by
    calc
      _ = f.processors*f.link := Nat.mul_comm ..
      _ ≤ f.processors*f.stride := Nat.mul_le_mul_left _ hpair
      _ ≤ (pub 0).val := fit.input
      _ < 2^w := by omega
  have hraw := fit.cap
  change f.header ≤ f.link*f.processors at hraw
  have hteamPos : 0 < f.teams := by have := fit.three; omega
  have hw : w ≠ 0 := by rintro rfl; simp at hframe
  have hs : headerSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    by_cases ht : f.team = 0 <;>
      simp (config := {decide := true}) [headerSetup, Code.block, Code.safeReadOnly, Code.evalNat,
        readFrameSafeFixed, readFrameFixed, requireLt, addressOpFits, addressOp, h0,h1,h2,h4,h5,h25,
        ht, fit.three, fit.own, hteamPos, fit.procs, fit.width, fit.branch, not_lt.mpr hraw, hcap, hw] <;> omega
  obtain ⟨es,t,run,cost,hr⟩ := headerSetup.runReadOnly pub macros m s hs
  refine ⟨es,t,run,cost,?_⟩
  rw [hr]
  by_cases ht : f.team = 0 <;>
    simp (config := {decide := true}) [headerSetup, Code.block, Code.evalNat, readFrameFixed, requireLt,
      addressOp, BroadcastFrame.Stable, BroadcastFrame.capacity, BroadcastFrame.partner, h0,h1,h2,h4,h5,
      h25, ht, fit.three, fit.own, fit.procs, fit.width, fit.branch, not_lt.mpr hraw]

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAPaddingOffsets
section
/-! # The first unused position of an incident routing block

The padding scan begins after the broadcast header and the two directed legs.
Its initialization reads the occupied lengths from two row-major table entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- The ten statements preceding the inner padding scan in the non-self branch. -/
def paddingStartSteps : List Code := [
  pairAddress 13 2 11 3 19, .load 16 13, pairAddress 13 11 2 3 19, .load 17 13,
  .binary .add 10 6 16, .ifLt 10 6 .reject .nop,
  .binary .add 18 10 17, .ifLt 18 10 .reject .nop, .copy 10 18, .ifLt 7 10 .reject .nop]

/-- Execute the two table reads and all three capacity checks. -/
def paddingStartBlock : Code := .block paddingStartSteps

/-- Header length followed by the forward and reverse leg lengths at this partner. -/
def paddingOffset (mem : ℕ → ℕ) (s : Reg → ℕ) : ℕ :=
  s 6 + mem (pairIndex (s 19) (s 3) (s 2) (s 11)) +
    mem (pairIndex (s 19) (s 3) (s 11) (s 2))

/-- The table lookups and arithmetic all fit in the word, and every rejection
test falls through, when the two legs fit in the incident block. -/
theorem paddingStart_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (forwardRoom : pairIndex (s 19) (s 3) (s 2) (s 11) < 2^w)
    (reverseRoom : pairIndex (s 19) (s 3) (s 11) (s 2) < 2^w)
    (fits : paddingOffset mem s ≤ s 7) (blockRoom : s 7 < 2^w) :
    paddingStartBlock.safeReadOnly w pub mem s := by
  simp only [paddingOffset, pairIndex] at forwardRoom reverseRoom fits
  simp (config := { decide := true }) [paddingStartBlock, paddingStartSteps, Code.block, pairAddress,
    Code.safeReadOnly, Code.evalNat, addressOp, addressOpFits]
  omega

private theorem guard_eval (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) (a b : Reg) :
    (Code.ifLt a b .reject .nop).evalNat pub mem s = s := by
  by_cases h : s a < s b <;> simp [Code.evalNat, h]

/-- The resulting cursor points to the first position outside the header and both legs. -/
theorem paddingStart_cursor (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    paddingStartBlock.evalNat pub mem s 10 = paddingOffset mem s := by
  simp only [paddingStartBlock, paddingStartSteps, Code.block, pairAddress, Code.evalNat.eq_7, guard_eval]
  simp (config := { decide := true }) [Code.evalNat, addressOp, paddingOffset, pairIndex]

/-- Every register other than the address, two loaded widths, cursor, and temporary
sum retains its incoming value. -/
theorem paddingStart_preserves (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) (i : Reg)
    (h10 : i ≠ 10) (h13 : i ≠ 13) (h16 : i ≠ 16) (h17 : i ≠ 17) (h18 : i ≠ 18) :
    paddingStartBlock.evalNat pub mem s i = s i := by
  simp only [paddingStartBlock, paddingStartSteps, Code.block, pairAddress, Code.evalNat.eq_7, guard_eval]
  simp (config := { decide := true }) [Code.evalNat, h10, h13, h16, h17, h18]

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPins
section
/-!
# Preparing the live and substituted indices in §11

Frame fields 21 and 22 locate the substituted bit array and the live-column copy.
Field 23 gives the index width and field 24 locates the selected nonzero residue
coordinate. The second literal-sized field of each processor follows all its exterior
bits. The program never writes to these physical inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Address of bit `x` in the actual secondary pin fields, flattened in processor order. -/
def livePinAddress (teams literal link x : ℕ) : ℕ :=
  (x/literal)*(2*literal+(teams-1)*link) + (literal+(teams-1)*link) + x%literal

/-- Register initialization shared by the two branches. Registers 3, 4 and 5 contain
the literal width, the processor stride and the extra-field offset. Registers 6, 7
and 8 hold the flat cursor, its full limit, and the real index width. -/
def pinSetup : Code := .block [
  readFrame 0 62 63 0, .constant 1 1, .constant 2 0,
  readFrame 3 62 63 3, readFrame 17 62 63 1, readFrame 18 62 63 4,
  .binary .sub 17 17 1, .binary .mul 17 17 18,
  .binary .add 5 3 17, .binary .add 4 5 3,
  .copy 6 2, readFrame 7 62 63 2, .binary .mul 7 7 3,
  readFrame 8 62 63 23, readFrame 9 62 63 21, readFrame 10 62 63 22, readFrame 11 62 63 24]

/-- Read the live bit from the second field of its processor. -/
def fetchLivePin : Code := .block [
  .binary .div 12 6 3, .binary .mul 12 12 4, .binary .add 12 12 5,
  .binary .mod 13 6 3, .binary .add 12 12 13, .load 14 12]

/-- Copy a real live bit to H, then choose the independently substituted bit for I. -/
def chooseRealPin : Code := .block [
  fetchLivePin, .binary .add 16 10 6, .store 16 14,
  .choose (.copy 15 1) (.copy 15 2)]

/-- The loop writes each substituted position once. Only team zero may choose a bit,
and it does so only before the index width. -/
def preparePinStep : Code := .block [
  .ifEq 0 2 (.ifLt 6 8 chooseRealPin (.copy 15 2)) (.copy 15 2),
  .binary .add 16 9 6, .store 16 15, .binary .add 6 6 1]

/-- The evaluation branch's preparation of the entire substituted pin array. -/
def preparePins : Code := .seq pinSetup (.whileLt 6 7 preparePinStep)

/-- Compare one physical input bit with the corresponding bit of the advised H*. -/
def identityPinStep : Code := .block [
  fetchLivePin, .binary .add 16 11 6, .load 15 16, requireEq 14 15, .binary .add 6 6 1]

/-- Unit-branch check after `unitLinks`. The other teams skip the index comparison.
The team holding the index checks H=H* directly against the true input, without guesses. -/
def checkIdentityPins : Code := .seq pinSetup
  (.ifEq 0 2 (.whileLt 6 8 identityPinStep) .nop)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinsLayout
section
/-! # The public layout and register invariant for §11's secondary pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

/-- Physical dimensions and addresses used in the pin loops. -/
structure Layout where
  /-- Calling team number. -/
  team : ℕ
  /-- Number of teams in the layout. -/
  teams : ℕ
  /-- Number of processors per team. -/
  processors : ℕ
  /-- Bit width of a literal field. -/
  literal : ℕ
  /-- Bit width of a link field. -/
  link : ℕ
  /-- Number of genuine index bits. -/
  width : ℕ
  /-- Base of the substituted array. -/
  ibase : ℕ
  /-- Base of the copied live index. -/
  hbase : ℕ
  /-- Base of the public reference index. -/
  starbase : ℕ

/-- Distance to the second literal field within a processor. -/
def Layout.offset (L : Layout) : ℕ := L.literal + (L.teams - 1) * L.link

/-- Physical distance between successive processors. -/
def Layout.stride (L : Layout) : ℕ := L.offset + L.literal

/-- Total number of flat secondary pin positions. -/
def Layout.count (L : Layout) : ℕ := L.processors * L.literal

/-- Positions at which an independent substitution bit is chosen. -/
def Layout.active (L : Layout) (x : ℕ) : Prop := L.team = 0 ∧ x < L.width

/-- The ordinary public frame fields read by the initialization code. -/
structure Frame (L : Layout) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Field zero holds the caller's team number. -/
  team : frameField pub mem 0 = L.team
  /-- Field one holds the number of teams. -/
  teams : frameField pub mem 1 = L.teams
  /-- Field two holds the processor count. -/
  processors : frameField pub mem 2 = L.processors
  /-- Field three holds the literal width. -/
  literal : frameField pub mem 3 = L.literal
  /-- Field four holds the link width. -/
  link : frameField pub mem 4 = L.link
  /-- Field 21 holds the substitution array base. -/
  ibase : frameField pub mem 21 = L.ibase
  /-- Field 22 holds the live-copy base. -/
  hbase : frameField pub mem 22 = L.hbase
  /-- Field 23 holds the true index width. -/
  width : frameField pub mem 23 = L.width
  /-- Field 24 holds the reference index base. -/
  starbase : frameField pub mem 24 = L.starbase

/-- Numeric values of the persistent registers at flat position `x`. -/
structure Ready {w : ℕ} (L : Layout) (x : ℕ) (s : Bank w) : Prop where
  /-- Caller team in register zero. -/
  team : readings s 0 = L.team
  /-- Literal one in register one. -/
  one : readings s 1 = 1
  /-- Literal zero in register two. -/
  zero : readings s 2 = 0
  /-- Literal width in register three. -/
  literal : readings s 3 = L.literal
  /-- Processor stride in register four. -/
  stride : readings s 4 = L.stride
  /-- Second-field offset in register five. -/
  offset : readings s 5 = L.offset
  /-- Current flat cursor in register six. -/
  cursor : readings s 6 = x
  /-- Total flat position count in register seven. -/
  count : readings s 7 = L.count
  /-- Genuine index width in register eight. -/
  width : readings s 8 = L.width
  /-- Substituted-array base in register nine. -/
  ibase : readings s 9 = L.ibase
  /-- Live-copy base in register ten. -/
  hbase : readings s 10 = L.hbase
  /-- Public reference base in register eleven. -/
  starbase : readings s 11 = L.starbase

/-- Preservation of the twelve persistent registers preserves the invariant. -/
theorem Ready.congr {w : ℕ} {L : Layout} {x : ℕ} {s t : Bank w} (h : Ready L x s)
    (agree : ∀ i : Reg, i.val < 12 → readings t i = readings s i) : Ready L x t :=
  ⟨(agree 0 (by decide)).trans h.team, (agree 1 (by decide)).trans h.one,
   (agree 2 (by decide)).trans h.zero, (agree 3 (by decide)).trans h.literal,
   (agree 4 (by decide)).trans h.stride, (agree 5 (by decide)).trans h.offset,
   (agree 6 (by decide)).trans h.cursor, (agree 7 (by decide)).trans h.count,
   (agree 8 (by decide)).trans h.width, (agree 9 (by decide)).trans h.ibase,
   (agree 10 (by decide)).trans h.hbase, (agree 11 (by decide)).trans h.starbase⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinsPositive
section
/-! # Signs of the physical pin-handling branches -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Assembly whose returning instructions always contribute sign plus, even along private bit choices. -/
def Code.positive : Code → Bool
  | .call .. | .sign true => false
  | .seq a b | .choose a b | .ifEq _ _ a b | .ifLt _ _ a b => a.positive && b.positive
  | .whileLt _ _ a => a.positive
  | _ => true

private theorem positive_atom {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t : Bank w} {c : Code} {sgn : TeamRAM.Sign} {bs : List Bool} {old : List (Word w)}
    (hn : c.positive = true) (hc : c.isAtom = true)
    (ha : (c.atom pub macros s).advance bs old = some (t,sgn)) : sgn = .plus := by
  cases c <;> simp only [Code.positive, Code.isAtom, Bool.false_eq_true] at hc hn
  all_goals simp only [Code.atom] at ha
  case' binary => split at ha
  case' sign b => cases b <;> simp only [Code.positive, Bool.false_eq_true] at hn
  all_goals
    cases bs <;> cases old with
    | nil => simp_all [TeamRAM.Instr.advance]
    | cons a as => cases as <;> simp_all [TeamRAM.Instr.advance]

/-- Every recorded event of positive assembly contributes the multiplicative unit to its path weight. -/
theorem Runs.positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt c} (r : Runs pub macros c s m es t mt) (hn : c.positive = true) :
    ∀ e ∈ es, e.sign = .plus := by
  induction r with
  | atom hc _ ha => simpa using positive_atom hn hc ha
  | seq _ _ a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hn
    exact fun e he => (List.mem_append.mp he).elim (a ha e) (b hb e)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hn
    have h := ih (by split <;> assumption)
    simp_all [tick, choiceTick]
  | whileDone => simp [tick]
  | whileStep _ _ _ a b =>
    have h := a hn
    have j := b hn
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact (List.mem_append.mp he).elim (h e) (j e)

namespace Pins

/-- All chronological events in the preparation branch have positive sign. The fresh
guess for each index bit contributes unit weight. -/
theorem preparePins_positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} (r : Runs pub macros preparePins s m es t mt) : ∀ e ∈ es, e.sign = .plus :=
  r.positive (by decide)

/-- All chronological events in the live-index equality test contribute unit weight. -/
theorem identityPins_positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} (r : Runs pub macros checkIdentityPins s m es t mt) : ∀ e ∈ es, e.sign = .plus :=
  r.positive (by decide)

end Pins

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACallSetup
section
/-! # Exact ordinary executions for the cell-call directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
  {s : Bank w} {m : Memory w} {f : Frame} {i : ℕ}

private theorem ready_update {d : Reg} (hd : 6 < d.val) (v : Word w) (h : f.Ready i s) :
    f.Ready i (Function.update s d v) := by
  have ne (j : Reg) (hj : j.val ≤ 6) : j ≠ d := by rintro rfl; omega
  simpa only [Frame.Ready, Function.update_of_ne (ne 0 (by decide)),
    Function.update_of_ne (ne 1 (by decide)), Function.update_of_ne (ne 2 (by decide)),
    Function.update_of_ne (ne 3 (by decide)), Function.update_of_ne (ne 4 (by decide)),
    Function.update_of_ne (ne 5 (by decide)), Function.update_of_ne (ne 6 (by decide))] using h

private def frameBank (s : Bank w) (m : Memory w) (pub : Arg → Word w) (d : Reg)
    (field : Word 8) : Bank w :=
  let u := Function.update (Function.update s 62 (pub 0)) 63 (Fin.ofNat _ field.val)
  Function.update (Function.update u 62 (BinaryOp.add.eval (u 62) (u 63))) d
    (m ((pub 0).val + field.val))

private theorem frame_run (d : Reg) (field : Word 8) (fit : (pub 0).val + field.val < 2^w) :
    Runs pub macros (readFrame d 62 63 field) s m
      [tick w, tick w, tick w, loadEvent m ((pub 0).val + field.val)] (frameBank s m pub d field) m := by
  let u := Function.update s 62 (pub 0)
  let v := Function.update u 63 (Fin.ofNat _ field.val : Word w)
  let z := Function.update v 62 (BinaryOp.add.eval (v 62) (v 63))
  have a : Runs pub macros (.publicWord 62 0) s m [tick w] u m := Runs.localStep m rfl rfl
  have b : Runs pub macros (.constant 63 field) u m [tick w] v m := Runs.localStep m rfl rfl
  have c : Runs pub macros (.binary .add 62 62 63) v m [tick w] z m := Runs.localStep m rfl rfl
  have addr : (z 62).val = (pub 0).val + field.val := by
    simp only [z, v, u, Function.update_self, Function.update_of_ne (by decide : (62 : Reg) ≠ 63),
      BinaryOp.eval, Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : field.val < 2^w),
      Nat.mod_eq_of_lt fit]
  have h := Runs.load pub macros d 62 z m
  rw [addr] at h
  exact a.seq (b.seq (c.seq h))

/-- Reading the three physical frame words initializes the entire live register invariant. -/
theorem setup_run (fit : (pub 0).val + 15 < 2^w) :
    ∃ t, Runs pub macros setup s m (setupTrace pub m) t m ∧ (Frame.ofMemory pub m).Ready 0 t := by
  let u₀ := Function.update s 0 (0 : Word w)
  let u₁ := Function.update u₀ 1 (1 : Word w)
  let u₂ := Function.update u₁ 2 (3 : Word w)
  let u₃ := frameBank u₂ m pub 3 0
  let u₄ := frameBank u₃ m pub 4 14
  let u₅ := frameBank u₄ m pub 5 15
  let u₆ := Function.update u₅ 6 (u₅ 0)
  have a : Runs pub macros (.constant 0 0) s m [tick w] u₀ m := Runs.localStep m rfl rfl
  have b : Runs pub macros (.constant 1 1) u₀ m [tick w] u₁ m := Runs.localStep m rfl rfl
  have c : Runs pub macros (.constant 2 3) u₁ m [tick w] u₂ m := Runs.localStep m rfl rfl
  have d := frame_run (s := u₂) (m := m) (macros := macros) 3 0
    (show (pub 0).val + (0 : Word 8).val < 2^w from by change (pub 0).val + 0 < 2^w; omega)
  have e := frame_run (s := u₃) (m := m) (macros := macros) 4 14
    (show (pub 0).val + (14 : Word 8).val < 2^w from by change (pub 0).val + 14 < 2^w; omega)
  have f := frame_run (s := u₄) (m := m) (macros := macros) 5 15 fit
  have g : Runs pub macros (.copy 6 0) u₅ m [tick w] u₆ m := Runs.localStep m rfl rfl
  refine ⟨u₆, a.seq (b.seq (c.seq (d.seq (e.seq (f.seq g))))), ?_⟩
  simp (config := { decide := true }) [Frame.Ready, Frame.ofMemory, u₆, u₅, u₄, u₃, u₂, u₁,
    u₀, frameBank, Nat.mod_eq_of_lt (by omega : 3 < 2^w),
    Nat.mod_eq_of_lt (by omega : 1 < 2^w)]

/-- Multiplication and addition compute the true owner address before the physical load. -/
theorem owner_run (ready : f.Ready i s) (fit : f.address i + 2 < 2 ^ w) :
    ∃ t, Runs pub macros readOwner s m [tick w, tick w, loadEvent m (f.address i)] t m ∧
      f.Ready i t ∧ (t 7).val = f.address i ∧ t 8 = m (f.address i) := by
  let r₁ := Function.update s 7 (BinaryOp.mul.eval (s 6) (s 2))
  let r₂ := Function.update r₁ 7 (BinaryOp.add.eval (r₁ 7) (r₁ 4))
  have a : Runs pub macros (.binary .mul 7 6 2) s m [tick w] r₁ m := Runs.localStep m rfl rfl
  have b : Runs pub macros (.binary .add 7 7 4) r₁ m [tick w] r₂ m := Runs.localStep m rfl rfl
  have hx := ready.2.2.2.2.2.2
  have hy := ready.2.2.1
  have hb := ready.2.2.2.2.1
  have hmul : i * 3 < 2 ^ w := by unfold Frame.address at fit; omega
  have haddr : (r₂ 7).val = f.address i := by
    simp (config := { decide := true }) only [r₂, r₁, BinaryOp.eval, Function.update_self,
      Function.update_of_ne (by decide : (4 : Reg) ≠ 7), Fin.val_add, Fin.val_mul,
      hx, hy, hb, Nat.mod_eq_of_lt hmul]
    exact Nat.mod_eq_of_lt (show f.address i < 2^w by omega)
  have c := Runs.load pub macros 8 7 r₂ m
  rw [haddr] at c
  refine ⟨_, a.seq (b.seq c), ready_update (by decide) _ (ready_update (by decide) _
    (ready_update (by decide) _ ready)), ?_, Function.update_self ..⟩
  simpa (config := { decide := true }) using haddr

/-- The two loads fetch the actual pointer and length in the adjacent columns. -/
theorem args_run (ready : f.Ready i s) (addr : (s 7).val = f.address i)
    (fit : f.address i + 2 < 2 ^ w) :
    ∃ t, Runs pub macros readArgs s m
        [tick w, loadEvent m (f.address i + 1), tick w, loadEvent m (f.address i + 2)] t m ∧
      f.Ready i t ∧ t 9 = m (f.address i + 1) ∧ t 10 = m (f.address i + 2) := by
  let r₁ := Function.update s 7 (BinaryOp.add.eval (s 7) (s 1))
  have h₁ : (r₁ 7).val = f.address i + 1 := by
    simp only [r₁, Function.update_self, BinaryOp.eval, Fin.val_add, addr, ready.2.1,
      Nat.mod_eq_of_lt (by omega : f.address i + 1 < 2^w)]
  let r₂ := Function.update r₁ 9 (m (f.address i + 1))
  let r₃ := Function.update r₂ 7 (BinaryOp.add.eval (r₂ 7) (r₂ 1))
  have hone : (r₁ 1).val = 1 := by simpa (config := { decide := true }) [r₁] using ready.2.1
  have h₃ : (r₃ 7).val = f.address i + 2 := by
    simp (config := { decide := true }) only [r₃, r₂, Function.update_self, BinaryOp.eval, Fin.val_add,
      Function.update_of_ne (by decide : (7 : Reg) ≠ 9), Function.update_of_ne (by decide : (1 : Reg) ≠ 9),
      h₁, hone]
    exact Nat.mod_eq_of_lt fit
  have a : Runs pub macros (.binary .add 7 7 1) s m [tick w] r₁ m := Runs.localStep m rfl rfl
  have b := Runs.load pub macros 9 7 r₁ m
  rw [h₁] at b
  have c : Runs pub macros (.binary .add 7 7 1) r₂ m [tick w] r₃ m := Runs.localStep m rfl rfl
  have d := Runs.load pub macros 10 7 r₃ m
  rw [h₃] at d
  refine ⟨_, a.seq (b.seq (c.seq d)), ready_update (by decide) _
    (ready_update (by decide) _ (ready_update (by decide) _ (ready_update (by decide) _ ready))),
    ?_, Function.update_self ..⟩
  simp (config := { decide := true }) [r₃, r₂]

/-- Incrementing the directory index on a live row does not wrap the machine word. -/
theorem increment_run (ready : f.Ready i s) (lt : i < f.count) :
    ∃ t, Runs pub macros increment s m [tick w] t m ∧ f.Ready (i + 1) t := by
  let t := Function.update s 6 (BinaryOp.add.eval (s 6) (s 1))
  refine ⟨t, Runs.localStep m rfl rfl, ?_⟩
  have fit : i + 1 < 2 ^ w := by
    have h := (s 5).isLt
    rw [ready.2.2.2.2.2.1] at h
    omega
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := ready
  simp (config := { decide := true }) [Frame.Ready, t, BinaryOp.eval, h₀, h₁, h₂, h₃, h₄,
    h₅, Fin.val_add, h₆, Nat.mod_eq_of_lt fit]

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACallInversion
section
/-! # Inverting private call instructions and directory tests -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- A successful structured sequence has a split into its exact component histories. -/
theorem seq_split {a b : Code} {s m es t mt}
    (h : Runs pub macros (.seq a b) s m es t mt) :
    ∃ gs u mu hs, es = gs ++ hs ∧ Runs pub macros a s m gs u mu ∧ Runs pub macros b u mu hs t mt := by
  cases h with
  | atom ha _ _ => cases ha
  | seq first second => exact ⟨_,_,_,_,rfl,first,second⟩

/-- The equality test consumes exactly one tick and runs its actual branch. -/
theorem eq_split {x y : Reg} {a b : Code} {s m es t mt}
    (h : Runs pub macros (.ifEq x y a b) s m es t mt) :
    ∃ gs, es = tick w :: gs ∧ Runs pub macros (if s x = s y then a else b) s m gs t mt := by
  cases h with
  | atom ha _ _ => cases ha
  | ifEq hr => exact ⟨_,rfl,hr⟩

/-- Running the private-call opcode neither writes memory nor alters its bank.
It records exactly one accepting path of the addressed private computation. -/
theorem private_iff {j : Macro} {a l : Reg} {s m es t mt} :
    Runs pub macros (.call j a l) s m es t mt ↔
      let act : TeamTranscript.Action (Word w) := .burst (s a).val (s l).val
      (s a).val + (s l).val ≤ 2^w ∧ t = s ∧ mt = m ∧ ∃ o : Outcome,
        macros j (TeamRAM.previous m act) o.1 = some o.2 ∧
        es = [⟨act, TeamRAM.previous m act, o.1, o.2⟩] := by
  dsimp only
  constructor
  · intro run
    cases run with
    | @atom _ _ _ act t sign bits _ ha hs =>
      simp only [Code.atom, TeamRAM.Instr.action] at ha
      split at ha
      next fits =>
        cases Option.some.inj ha
        simp only [TeamRAM.Instr.advance, Code.atom, TeamRAM.previous, List.length_ofFn,
          ite_true, Option.map_eq_some_iff] at hs
        obtain ⟨o,ho,h⟩ := hs
        cases h
        exact ⟨fits,rfl,rfl,⟨bits,_⟩,ho,rfl⟩
      next => contradiction
  · rintro ⟨fits,rfl,rfl,⟨bits,sign⟩,ho,rfl⟩
    apply Runs.atom rfl
    · simp [Code.atom, TeamRAM.Instr.action, fits]
    · simp [Code.atom, TeamRAM.Instr.advance, TeamRAM.previous] at ho ⊢
      exact ho

/-- For a true guard a returned loop trace splits into one body and its tail. -/
theorem while_next {x y : Reg} {body : Code} {s m es t mt}
    (run : Runs pub macros (.whileLt x y body) s m es t mt) (guard : s x < s y) :
    ∃ gs u mu hs, es = tick w :: (gs ++ hs) ∧ Runs pub macros body s m gs u mu ∧
      Runs pub macros (.whileLt x y body) u mu hs t mt := by
  cases run with
  | atom ha _ _ => cases ha
  | whileDone => contradiction
  | whileStep _ first tail => exact ⟨_,_,_,_,rfl,first,tail⟩

/-- A false guard ends the loop immediately with a single unsigned tick. -/
theorem while_last {x y : Reg} {body : Code} {s m es t mt}
    (run : Runs pub macros (.whileLt x y body) s m es t mt) (guard : ¬ s x < s y) :
    es = [tick w] ∧ t = s ∧ mt = m := by
  cases run with
  | atom ha _ _ => cases ha
  | whileDone => exact ⟨rfl,rfl,rfl⟩
  | whileStep => contradiction

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACallTrace
section
/-!
# Directory traces, multiplicity and cost

One optional path outcome is stored per row. The rows without an owner match
have the unique skipped outcome. The ordinary prefix and the final loop guard
have fixed cost, and only an owned row adds a burst charge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ}

/-- A complete choice of outcomes accepted by the indicated consecutive directory rows. -/
def Frame.Admitted (f : Frame) (m : Memory w) (macros : TeamOpcode.Macros w 8) :
    ℕ → List (Option Outcome) → Prop
  | _, [] => True
  | i, x :: xs => f.Valid m macros i x ∧ f.Admitted m macros (i+1) xs

/-- The complete loop history consists of row traces followed by a final false guard. -/
def Frame.scanTrace (f : Frame) (m : Memory w) :
    ℕ → List (Option Outcome) → List (TeamRAM.Event w)
  | _, [] => [tick w]
  | i, x :: xs => f.rowTrace m i x ++ f.scanTrace m (i+1) xs

/-- Exact cost of one iteration. The owner pays for two address additions, two
directory reads and the native burst call in place of the other teams' no-op. -/
def Frame.rowCost (f : Frame) (m : Memory w) (i : ℕ) : Option Outcome → ℕ
  | none => 7
  | some _ => 11 + (m (f.address i + 2)).val

/-- Sum of the row charges, including the final failed loop test. -/
def Frame.scanCost (f : Frame) (m : Memory w) : ℕ → List (Option Outcome) → ℕ
  | _, [] => 1
  | i, x :: xs => f.rowCost m i x + f.scanCost m (i+1) xs

private theorem trace_append (xs ys : List (TeamRAM.Event w)) :
    traceCost (xs++ys) = traceCost xs + traceCost ys := VPVNP.RAMBuckets.cost_append ..

/-- The native chronological trace incurs the sum of the actual burst and ordinary costs. -/
theorem Frame.traceCost_scan (f : Frame) (m : Memory w) (i : ℕ) (xs : List (Option Outcome)) :
    traceCost (f.scanTrace m i xs) = f.scanCost m i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [scanTrace, scanCost, trace_append, ih]
    congr 1
    cases x <;> simp [rowTrace,rowCost,callEvent,burst,traceCost,VPVNP.RAMBuckets.cost,
      TeamTranscript.Action.extra,tick,loadEvent]
    omega

/-- Exactly sixteen ordinary instructions initialize the scan. -/
theorem traceCost_setup (pub : Arg → Word w) (m : Memory w) : traceCost (setupTrace pub m) = 16 := by
  simp [traceCost, setupTrace, VPVNP.RAMBuckets.cost, TeamTranscript.Action.extra,tick,loadEvent]

/-- Setup followed by the full directory costs sixteen fixed ticks plus the charged scan. -/
theorem Frame.traceCost_directory (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (xs : List (Option Outcome)) :
    traceCost (setupTrace pub m ++ f.scanTrace m 0 xs) = 16 + f.scanCost m 0 xs := by
  rw [trace_append, traceCost_setup, f.traceCost_scan]

/-- Every admitted array of private choices gives a distinct chronological trace.
The ownership comparison fixes the skip/call status at every row. -/
theorem Frame.scanTrace_inj (f : Frame) (m : Memory w) (macros : TeamOpcode.Macros w 8)
    {i : ℕ} {xs ys : List (Option Outcome)}
    (hx : f.Admitted m macros i xs) (hy : f.Admitted m macros i ys)
    (len : xs.length = ys.length) (eq : f.scanTrace m i xs = f.scanTrace m i ys) : xs = ys := by
  induction xs generalizing i ys with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨hx,tx⟩ := hx
      obtain ⟨hy,ty⟩ := hy
      have tailLen : xs.length = ys.length := by simpa using len
      by_cases own : (m (f.address i)).val = f.team
      · rw [Valid, ite_eq_left own] at hx hy
        obtain ⟨u,rfl,_⟩ := hx
        obtain ⟨v,rfl,_⟩ := hy
        simp only [scanTrace, rowTrace, List.cons_append, List.nil_append, List.cons.injEq,
          true_and] at eq
        have h₁ := congrArg TeamRAM.Event.choices eq.1
        have h₂ := congrArg TeamRAM.Event.sign eq.1
        have uv : u = v := Prod.ext h₁ h₂
        exact congrArg₂ List.cons (congrArg some uv) (ih tx ty tailLen eq.2)
      · rw [Valid, ite_eq_right own] at hx hy
        subst x y
        apply congrArg (List.cons none)
        apply ih tx ty tailLen
        exact List.append_cancel_left eq

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACallRow
section
/-!
# Exact private paths at one assigned cell

The owner comparison is made on the actual directory word. Only the selected team
loads the two argument fields. The returned event has exactly the words, choice bits
and sign accepted by private routine zero, and all paths preserve shared memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem owner_guard {f : Frame} {i : ℕ} {s : Bank w} {m : Memory w}
    (ready : f.Ready i s) (owner : s 8 = m (f.address i)) :
    s 3 = s 8 ↔ (m (f.address i)).val = f.team := by
  rw [owner]
  exact ⟨fun e => (congrArg Fin.val e.symm).trans ready.2.2.2.1,
    fun e => Fin.ext (ready.2.2.2.1.trans e.symm)⟩

/-- Each admitted private path at this directory row realizes exactly the indicated
signed burst. A skipped row has a unique ordinary bookkeeping history. -/
theorem row_run {f : Frame} {i : ℕ} {s : Bank w} {m : Memory w}
    (ready : f.Ready i s) (fit : f.address i + 2 < 2^w) (more : i < f.count)
    {result : Option Outcome} (valid : f.Valid m macros i result) :
    ∃ es t, Runs pub macros body s m es t m ∧ f.Ready (i+1) t ∧
      tick w :: es = f.rowTrace m i result := by
  obtain ⟨u,ru,hu,ptr,owner⟩ := owner_run (pub := pub) (macros := macros) (m := m) ready fit
  by_cases own : (m (f.address i)).val = f.team
  · rw [Frame.Valid, ite_eq_left own] at valid
    obtain ⟨o,rfl,span,path⟩ := valid
    obtain ⟨v,rv,hv,base,len⟩ := args_run (pub := pub) (macros := macros) (m := m) hu ptr fit
    have call : Runs pub macros (.call 0 9 10) v m [f.callEvent m i o] v m := by
      apply private_iff.mpr
      rw [base, len]
      exact ⟨span,rfl,rfl,o,path,rfl⟩
    have br := Runs.ifEq (s := u) (m := m) (pub := pub) (macros := macros) (x := 3) (y := 8) (a := .seq readArgs (.call 0 9 10)) (b := .nop)
      (by simpa only [(owner_guard hu owner).2 own, ite_true] using rv.seq call)
    obtain ⟨z,rz,hz⟩ := increment_run (pub := pub) (macros := macros) (m := m) hv more
    exact ⟨_,z,ru.seq (br.seq rz),hz,rfl⟩
  · have hn : u 3 ≠ u 8 := mt (owner_guard hu owner).1 own
    have : result = none := by simpa only [Frame.Valid, own, ite_false] using valid
    subst result
    have nop : Runs pub macros .nop u m [tick w] u m := Runs.localStep m rfl rfl
    have br := Runs.ifEq (s := u) (m := m) (pub := pub) (macros := macros) (x := 3) (y := 8) (a := .seq readArgs (.call 0 9 10)) (b := .nop)
      (by simpa only [hn, ite_false] using nop)
    obtain ⟨z,rz,hz⟩ := increment_run (pub := pub) (macros := macros) (m := m) hu more
    exact ⟨_,z,ru.seq (br.seq rz),hz,rfl⟩

/-- Conversely, every normal return at this row is the history of an admitted private
outcome on the owner's actual interval, or the skip history of a different team. -/
theorem row_decode {f : Frame} {i : ℕ} {s : Bank w} {m : Memory w}
    (ready : f.Ready i s) (fit : f.address i + 2 < 2^w) (more : i < f.count)
    {es t mt} (run : Runs pub macros body s m es t mt) :
    ∃ result, f.Valid m macros i result ∧ f.Ready (i+1) t ∧ mt = m ∧
      tick w :: es = f.rowTrace m i result := by
  obtain ⟨_,_,_,_,rfl,ownerActual,rest⟩ := seq_split run
  obtain ⟨u,ownerRun,hu,ptr,owner⟩ := owner_run (pub := pub) (macros := macros) (m := m) ready fit
  obtain ⟨rfl,rfl,rfl⟩ := ownerRun.unique_of_deterministic (by decide) ownerActual
  obtain ⟨_,after,afterMem,_,rfl,test,inc⟩ := seq_split rest
  obtain ⟨_,rfl,branch⟩ := eq_split test
  by_cases own : (m (f.address i)).val = f.team
  · simp only [(owner_guard hu owner).2 own, ite_true] at branch
    obtain ⟨_,_,_,_,rfl,argsActual,called⟩ := seq_split branch
    obtain ⟨v,argsRun,hv,base,len⟩ := args_run (pub := pub) (macros := macros) (m := m) hu ptr fit
    obtain ⟨rfl,rfl,rfl⟩ := argsRun.unique_of_deterministic (by decide) argsActual
    obtain ⟨span, hAfter, hMem, o,path,rfl⟩ := private_iff.mp called
    subst after afterMem
    obtain ⟨z,incRun,hz⟩ := increment_run (pub := pub) (macros := macros) (m := m) hv more
    obtain ⟨rfl,rfl,rfl⟩ := incRun.unique_of_deterministic (by decide) inc
    refine ⟨some o,?_,hz,rfl,?_⟩
    · rw [Frame.Valid, ite_eq_left own]
      exact ⟨o,rfl,by simpa only [base,len] using span,by simpa only [Frame.burst,base,len] using path⟩
    · simp only [base,len]; rfl
  · have hn : u 3 ≠ u 8 := fun h => own ((owner_guard hu owner).1 h)
    simp only [hn, ite_false] at branch
    have nop : Runs pub macros .nop u m [tick w] u m := Runs.localStep m rfl rfl
    obtain ⟨rfl,rfl,rfl⟩ := nop.unique_of_deterministic (by decide) branch
    obtain ⟨z,incRun,hz⟩ := increment_run (pub := pub) (macros := macros) (m := m) hu more
    obtain ⟨rfl,rfl,rfl⟩ := incRun.unique_of_deterministic (by decide) inc
    exact ⟨none,by simp [Frame.Valid,own],hz,rfl,rfl⟩

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACallProof
section
/-!
# Complete native execution of the owned-cell directory

The fixed assembly loop realizes each accepted private path at each owned cell once.
Its directory and argument words are fetched from live shared memory. Conversely,
a returned loop determines one array of admitted private outcomes and leaves memory
unchanged. Burst interval overflow and private routine rejection are both enforced
by the physical call instruction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem fitRow {f : Frame} (space : f.base + 3*f.count ≤ 2^w) {i : ℕ} (hi : i < f.count) :
    f.address i + 2 < 2^w := by unfold Frame.address; omega

private theorem guard_iff {f : Frame} {i : ℕ} {s : Bank w} (ready : f.Ready i s) :
    s 6 < s 5 ↔ i < f.count := by
  change (s 6).val < (s 5).val ↔ _
  rw [ready.2.2.2.2.2.2, ready.2.2.2.2.2.1]

private theorem loop_run {f : Frame} {i : ℕ} {s : Bank w} {m : Memory w}
    (space : f.base + 3*f.count ≤ 2^w) (ready : f.Ready i s) {xs : List (Option Outcome)}
    (len : i + xs.length = f.count) (valid : f.Admitted m macros i xs) :
    ∃ t, Runs pub macros (.whileLt 6 5 body) s m (f.scanTrace m i xs) t m ∧
      f.Ready f.count t := by
  induction xs generalizing i s with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at len
    exact ⟨s,.whileDone (fun h => (guard_iff ready).1 h |>.ne len),len ▸ ready⟩
  | cons x xs ih =>
    simp only [List.length_cons] at len
    have more : i < f.count := by omega
    obtain ⟨rowValid,tailValid⟩ := valid
    obtain ⟨gs,u,r,hu,he⟩ := row_run (pub := pub) ready (fitRow space more) more rowValid
    obtain ⟨t,tail,ht⟩ := ih hu (by omega) tailValid
    refine ⟨t,?_,ht⟩
    rw [Frame.scanTrace, ← he, List.cons_append]
    exact .whileStep ((guard_iff ready).2 more) r tail

private theorem loop_decode {f : Frame} {i n : ℕ} {s : Bank w} {m : Memory w}
    (space : f.base + 3*f.count ≤ 2^w) (ready : f.Ready i s) (len : i+n=f.count)
    {es t mt} (run : Runs pub macros (.whileLt 6 5 body) s m es t mt) :
    ∃ xs : List (Option Outcome), xs.length = n ∧ f.Admitted m macros i xs ∧
      es = f.scanTrace m i xs ∧ f.Ready f.count t ∧ mt = m := by
  induction n generalizing i s es with
  | zero =>
    simp only [Nat.add_zero] at len
    obtain ⟨he,ht,hm⟩ := while_last run (fun h => (guard_iff ready).1 h |>.ne len)
    exact ⟨[],rfl,trivial,he,ht ▸ len ▸ ready,hm⟩
  | succ n ih =>
    have more : i < f.count := by omega
    obtain ⟨gs,u,mu,hs,rfl,r,tail⟩ := while_next run ((guard_iff ready).2 more)
    obtain ⟨x,hx,hu,hmu,he⟩ := row_decode ready (fitRow space more) more r
    subst mu
    obtain ⟨xs,hlen,hvalid,htail,ht,hm⟩ := ih hu (by omega) tail
    refine ⟨x::xs,by simp [hlen],⟨hx,hvalid⟩,?_,ht,hm⟩
    rw [Frame.scanTrace, ← he, ← htail, List.cons_append]

/-- The physical loop executes any admissible choice of cell macro paths, preserving
memory, and stops with its cursor at the true row count. -/
theorem directory_run {s : Bank w} {m : Memory w}
    (frameFit : (pub 0).val + 15 < 2^w)
    (space : (Frame.ofMemory pub m).base + 3*(Frame.ofMemory pub m).count ≤ 2^w)
    {xs : List (Option Outcome)} (len : xs.length = (Frame.ofMemory pub m).count)
    (valid : (Frame.ofMemory pub m).Admitted m macros 0 xs) :
    ∃ t, Runs pub macros callOwnedCells s m
        (setupTrace pub m ++ (Frame.ofMemory pub m).scanTrace m 0 xs) t m ∧
      (Frame.ofMemory pub m).Ready (Frame.ofMemory pub m).count t := by
  obtain ⟨u,start,hu⟩ := setup_run (s := s) (macros := macros) (m := m) frameFit
  obtain ⟨t,tail,ht⟩ := loop_run (pub := pub) space hu (by simpa only [Nat.zero_add] using len) valid
  exact ⟨t,start.seq tail,ht⟩

/-- Every successful native directory history decodes into one outcome per row.
A different team cannot call an unowned cell or supply guesses on its behalf. -/
theorem directory_decode {s : Bank w} {m : Memory w}
    (frameFit : (pub 0).val + 15 < 2^w)
    (space : (Frame.ofMemory pub m).base + 3*(Frame.ofMemory pub m).count ≤ 2^w)
    {es t mt} (run : Runs pub macros callOwnedCells s m es t mt) :
    ∃ xs : List (Option Outcome), xs.length = (Frame.ofMemory pub m).count ∧
      (Frame.ofMemory pub m).Admitted m macros 0 xs ∧
      es = setupTrace pub m ++ (Frame.ofMemory pub m).scanTrace m 0 xs ∧
      (Frame.ofMemory pub m).Ready (Frame.ofMemory pub m).count t ∧ mt = m := by
  obtain ⟨_,_,_,_,rfl,first,next⟩ := seq_split run
  obtain ⟨u,start,hu⟩ := setup_run (s := s) (macros := macros) (m := m) frameFit
  obtain ⟨rfl,rfl,rfl⟩ := start.unique_of_deterministic (by decide) first
  obtain ⟨xs,len,valid,rfl,ht,hm⟩ := loop_decode space hu (Nat.zero_add _) next
  exact ⟨xs,len,valid,rfl,ht,hm⟩

/-- Native accepting traces of the compiled table correspond one-to-one to the exact
private path outcomes at its owned cells. The input choice tape, fetched addresses,
old words, signs, and chronological order are all retained by the correspondence. -/
theorem execute_directory_iff {s : Bank w} {m : Memory w}
    (frameFit : (pub 0).val + 15 < 2^w)
    (space : (Frame.ofMemory pub m).base + 3*(Frame.ofMemory pub m).count ≤ 2^w)
    {bits es} :
    TeamRAM.execute (callOwnedCells.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      es.map TeamRAM.Event.choices = bits ∧ ∃! xs : List (Option Outcome),
        xs.length = (Frame.ofMemory pub m).count ∧
        (Frame.ofMemory pub m).Admitted m macros 0 xs ∧
        es = setupTrace pub m ++ (Frame.ofMemory pub m).scanTrace m 0 xs := by
  rw [Code.execute_iff_runs (by decide : callOwnedCells.withoutAccept = true)]
  constructor
  · rintro ⟨⟨t,mt,run⟩,hb⟩
    obtain ⟨xs,len,valid,he,_,_⟩ := directory_decode frameFit space run
    refine ⟨hb,xs,⟨len,valid,he⟩,?_⟩
    rintro ys ⟨ly,vy,hy⟩
    exact Frame.scanTrace_inj _ _ _ vy valid (ly.trans len.symm)
      (List.append_cancel_left (hy.symm.trans he))
  · rintro ⟨hb,xs,⟨len,valid,rfl⟩,_⟩
    obtain ⟨t,run,_⟩ := directory_run (s := s) frameFit space len valid
    exact ⟨⟨t,m,run⟩,hb⟩

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACallAccounting
section
/-! # Private path identities, weights and aggregate charges in a cell directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Consecutive directory indices whose recorded owner is the team running the scan. -/
def Frame.ownedRows (f : Frame) (m : Memory w) (i n : ℕ) : List ℕ :=
  (List.range' i n).filter fun j => (m (f.address j)).val = f.team

private theorem scan_charge (f : Frame) (m : Memory w) (macros : TeamOpcode.Macros w 8)
    (i : ℕ) (xs : List (Option Outcome)) (ad : f.Admitted m macros i xs) :
    f.scanCost m i xs = 1 + 7 * xs.length + 4 * (f.ownedRows m i xs.length).length +
      ((f.ownedRows m i xs.length).map (fun j => (m (f.address j + 2)).val)).sum := by
  induction xs generalizing i with
  | nil => simp [Frame.scanCost, Frame.ownedRows]
  | cons x xs ih =>
    obtain ⟨valid, rest⟩ := ad
    rw [Frame.scanCost, ih (i+1) rest]
    by_cases own : (m (f.address i)).val = f.team
    · rw [Frame.Valid, ite_eq_left own] at valid
      obtain ⟨o, rfl, _⟩ := valid
      simp [Frame.rowCost, Frame.ownedRows, List.range'_succ, own]
      omega
    · rw [Frame.Valid, ite_eq_right own] at valid
      subst x
      simp [Frame.rowCost, Frame.ownedRows, List.range'_succ, own]
      omega

/-- All rows cost seven ordinary ticks, with four extra ticks and the argument length
charged at each actual owned row. The setup and the final false guard cost seventeen. -/
theorem Frame.directory_charge (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (macros : TeamOpcode.Macros w 8) (xs : List (Option Outcome)) (ad : f.Admitted m macros 0 xs) :
    traceCost (setupTrace pub m ++ f.scanTrace m 0 xs) =
      17 + 7 * xs.length + 4 * (f.ownedRows m 0 xs.length).length +
        ((f.ownedRows m 0 xs.length).map (fun j => (m (f.address j + 2)).val)).sum := by
  rw [f.traceCost_directory, scan_charge f m macros 0 xs ad]
  omega

/-- The burst instructions recover the complete signed private choice strings,
including zero-bit private paths. -/
def burstOutcome (e : TeamRAM.Event w) : Option Outcome :=
  match e.action with
  | .burst .. => some (e.choices, e.sign)
  | .ordinary .. => none

private theorem scan_bursts (f : Frame) (m : Memory w) (i : ℕ) (xs : List (Option Outcome)) :
    (f.scanTrace m i xs).filterMap burstOutcome = xs.filterMap id := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [Frame.scanTrace, List.filterMap_append, ih]
    cases x <;> rfl

/-- Extracting the native burst records gives exactly the ordered private path outcomes. -/
theorem Frame.directory_bursts (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (xs : List (Option Outcome)) :
    (setupTrace pub m ++ f.scanTrace m 0 xs).filterMap burstOutcome = xs.filterMap id := by
  rw [List.filterMap_append, scan_bursts]
  rfl

private theorem scan_weight (f : Frame) (m : Memory w) (i : ℕ) (xs : List (Option Outcome)) :
    ((f.scanTrace m i xs).map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((xs.filterMap id).map (TeamRAM.Sign.value ∘ Prod.snd)).prod := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [Frame.scanTrace, List.map_append, List.prod_append, ih]
    cases x <;> simp [Frame.rowTrace, tick, loadEvent, Frame.callEvent, TeamRAM.Sign.value]

/-- The entire native history has the product of the private path signs, with multiplicities. -/
theorem Frame.directory_weight (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (xs : List (Option Outcome)) :
    ((setupTrace pub m ++ f.scanTrace m 0 xs).map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((xs.filterMap id).map (TeamRAM.Sign.value ∘ Prod.snd)).prod := by
  rw [List.map_append, List.prod_append, scan_weight]
  change 1 * _ = _
  exact one_mul _

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACallPrivate
section
/-!
# Private cell bytecode at directory call sites

Slot zero runs the three-stack bytecode interpreter on the little-endian bits of
the words fetched at the owned row. Its finite multitape table uses two native
transitions per continuing stack instruction. A directory return retains a
bounded path of this table for every owned row, including zero-weight halts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM TeamPrivateTape TeamPrivateFragment

namespace PrivateCell

/-- One symbol tape per stack of the cell bytecode interpreter. -/
abbrev tapeCount := Fintype.card CellMacro.Port

/-- One bit plane for each of blank, zero and one in the one-hot encoding. -/
abbrev symbolWidth := Fintype.card (Option Bool)

/-- The physical tape numbers of the three stack ports. -/
noncomputable def ports := Fintype.equivFin CellMacro.Port

/-- Blank is distinct from both input digits. -/
noncomputable def alphabet : Alphabet (Option Bool) symbolWidth := Alphabet.ofFintype none

/-- The fixed native table decoding the signed bytecode. -/
noncomputable def table := CellMacro.StackTape.table ports CellMacro.code CellMacro.negative

/-- The interpreter starts at fetch with all guards passing and positive sign. -/
def start : CellMacro.StackTape.Control CellMacro.State tapeCount :=
  .ready (⟨true, false⟩, .fetch)

/-- The native clock pays twice the stack budget bound on the serialized word interval. -/
def fuel (w len : ℕ) := 2 * (5 * (len * w) + 2)

/-- A path accepted by the private compiler with these fixed tape dimensions. -/
abbrev CompilerPath (w : ℕ) :=
  TeamPrivateClock.Path (CellMacro.StackTape.Control CellMacro.State tapeCount)
    (Option Bool) tapeCount symbolWidth w

/-- The bit planes installed at native entry for a given RAM burst. -/
noncomputable def initial {w : ℕ} (words : List (Word w)) :=
  tracks alphabet (input alphabet.blank some (ports .stream) (TeamPrivateCall.inputBits words))

/-- Signed replay of the private routine on the words delivered by the call opcode. -/
noncomputable def interpret {w : ℕ} (words : List (Word w)) (bits : List Bool) : Option TeamRAM.Sign :=
  (TeamPrivateCall.evaluate (trackTable alphabet table) (fuel w words.length) start
    (initial words) bits).map fun result => TeamPrivateCall.sign result.1

/-- Install the cell validator in slot zero of the RAM's private routines. -/
noncomputable def install {w : ℕ} (routines : TeamOpcode.Macros w 8) : TeamOpcode.Macros w 8 :=
  Function.update routines 0 interpret

/-- On a burst of its declared length, the installed opcode is precisely the
finite-alphabet call with the clock computed from the actual width and length. -/
theorem advance {w : ℕ} {S : Type*} (a : Word w) (len : ℕ) (next : S)
    (words : List (Word w)) (bits : List Bool) :
    (TeamRAM.Instr.call a len interpret next).advance bits words =
      (TeamPrivateCall.call alphabet some (ports .stream) table start (fuel w len)
        a len next).advance bits words := by
  by_cases h : words.length = len <;>
    simp [TeamRAM.Instr.advance, TeamPrivateCall.call, interpret, initial, h]

/-- Slot zero returns exactly the sign of a native path on the supplied words. -/
theorem interpret_iff {w : ℕ} (words : List (Word w)) (bits : List Bool) (s : TeamRAM.Sign) :
    interpret words bits = some s ↔ ∃ t < fuel w words.length, ∃ o u,
      TeamPrivateFragment.Run (trackTable alphabet table) t start (initial words) bits o u ∧
        TeamPrivateCall.sign o = s := by
  have spec := TeamPrivateCall.call_advance_iff alphabet some (ports .stream) table start
    (fuel w words.length) (0 : Word w) words.length () words bits s
  rw [← advance] at spec
  simpa [TeamRAM.Instr.advance, initial] using spec

/-- On a burst containing a complete bytecode stream the native clock suffices
for all branches and the native signed multiplicity is the bytecode value. -/
theorem bytecode_value {w : ℕ} (words : List (Word w)) (ops : List CellMacro.Op)
    (encoding : TeamPrivateCall.inputBits words = CellMacro.stream ops) :
    TeamPrivateValue.Stops (trackTable alphabet table) (fuel w words.length) start (initial words) ∧
      paths (trackTable alphabet table) (fuel w words.length) start (initial words) =
        CellMacro.value ops ⟨true, false⟩ [] := by
  let clock := 5 * (words.length * w) + 2
  have budget : CellMacro.budget ops ≤ clock := by
    simpa only [← encoding, TeamPrivateCall.inputBits_length] using CellMacro.budget_le ops
  have vm := CellMacro.execute ops ⟨true, false⟩ [] clock budget
  let ts := input (none : Option Bool) some (ports .stream) (TeamPrivateCall.inputBits words)
  have stack : CellMacro.StackTape.values ports ts = CellMacro.bank (CellMacro.stream ops) [] [] := by
    rw [CellMacro.StackTape.values_input, encoding]
    funext k
    cases k <;> simp [CellMacro.bank]
  have sim := CellMacro.StackTape.simulation ports CellMacro.code CellMacro.negative clock
    (⟨true, false⟩, .fetch) ts
  rw [stack] at sim
  exact ⟨(TeamPrivateValue.track_stops_iff ..).2 (sim.1.2 vm.1),
    (track_paths alphabet table _ start ts).trans (sim.2.trans vm.2)⟩

end PrivateCell

variable {w : ℕ}

/-- A path starts on the increasing-address burst of its own directory row. -/
structure Frame.PrivatePath (f : Frame) (m : Memory w) (i : ℕ) where
  /-- Native transitions before the final halt check. -/
  time : ℕ
  /-- Time must leave one clock tick for that check. -/
  within : time < PrivateCell.fuel w (m (f.address i + 2)).val
  /-- Exact choices of this path, including guesses with equal successor states. -/
  choices : List Bool
  /-- Rejection or a signed accepting halt. -/
  sign : Option Bool
  /-- The binary tracks at the halt. -/
  finalTapes : Fin (PrivateCell.tapeCount * PrivateCell.symbolWidth) → Track
  /-- Execution of the fixed cell table on this row's live argument words. -/
  run : TeamPrivateFragment.Run (trackTable PrivateCell.alphabet PrivateCell.table) time
    PrivateCell.start (PrivateCell.initial (TeamRAM.previous m (f.burst m i))) choices sign finalTapes

/-- A native choice string fixes the running time, return sign and final tape state. -/
theorem unique_run {Q : Type*} {d : ℕ} {P : Table Q d} {t n q bs o u}
    (a : Run P n q t bs o u) {n' o' u'} (b : Run P n' q t bs o' u') :
    n = n' ∧ o = o' ∧ u = u' := by
  induction a generalizing n' o' u' with
  | stop h =>
    cases b <;> rename_i h' <;> simp_all
  | one h _ ih =>
    cases b with
    | stop h' => simp_all
    | one h' b =>
      rw [h] at h'
      cases h'
      exact (ih b).imp_left (congrArg Nat.succ)
    | two _ h' _ => simp_all
  | two bit h _ ih =>
    cases b with
    | one h' _ => simp_all
    | two _ h' b =>
      rw [h] at h'
      cases h'
      exact (ih b).imp_left (congrArg Nat.succ)

/-- Fixing the private choice string fixes the native time, signed halt and final tapes. -/
theorem Frame.PrivatePath.eq_of_choices {w : ℕ} {f : Frame} {m : Memory w} {i : ℕ}
    (a b : f.PrivatePath m i) (h : a.choices = b.choices) : a = b := by
  obtain ⟨n, hn, bs, o, u, ha⟩ := a
  obtain ⟨n', hn', bs', o', u', hb⟩ := b
  change bs = bs' at h
  subst bs'
  obtain ⟨rfl, rfl, rfl⟩ := unique_run ha hb
  rfl

/-- The exact private event payload recorded by the outer RAM. -/
def Frame.PrivatePath.outcome {f : Frame} {m : Memory w} {i : ℕ} (p : f.PrivatePath m i) : Outcome :=
  (p.choices, TeamPrivateCall.sign p.sign)

/-- The native path, with its read words, is also a replayable path of the
private two-tape compiler and carries its elementary replay cost. -/
noncomputable def Frame.PrivatePath.toPath {f : Frame} {m : Memory w} {i : ℕ}
    (p : f.PrivatePath m i) : PrivateCell.CompilerPath w :=
  ⟨PrivateCell.alphabet, some, PrivateCell.ports .stream, PrivateCell.table, PrivateCell.start,
    TeamRAM.previous m (f.burst m i), p.time, p.choices, p.sign, p.finalTapes, p.run⟩

/-- An owned row needs a fitting interval and a typed private execution on precisely
that interval. A nonowner skips the row. -/
theorem Frame.valid_private_iff (f : Frame) (m : Memory w) (routines : TeamOpcode.Macros w 8)
    (i : ℕ) (x : Option Outcome) :
    f.Valid m (PrivateCell.install routines) i x ↔
      if (m (f.address i)).val = f.team then
        (m (f.address i + 1)).val + (m (f.address i + 2)).val ≤ 2^w ∧
          ∃ p : f.PrivatePath m i, x = some p.outcome
      else x = none := by
  unfold Valid
  split
  · have len : (TeamRAM.previous m (f.burst m i)).length = (m (f.address i + 2)).val := by
      simp [burst, TeamRAM.previous]
    simp only [PrivateCell.install, Function.update_self, PrivateCell.interpret_iff, len]
    constructor
    · rintro ⟨⟨bits, s⟩, rfl, fits, t, ht, o, u, hr, hs⟩
      exact ⟨fits, ⟨t, ht, bits, o, u, hr⟩, congrArg (fun z => some (bits, z)) hs.symm⟩
    · rintro ⟨fits, p, rfl⟩
      exact ⟨p.outcome, rfl, fits, p.time, p.within, p.sign, p.finalTapes, p.run, rfl⟩
  · rfl

/-- Consecutive rows carry their own path types. Only the owning team can
construct a call, and a skipped row carries no private choices. -/
inductive Frame.PrivatePaths (f : Frame) (m : Memory w) : ℕ → List (Option Outcome) → Type
  | nil (i : ℕ) : f.PrivatePaths m i []
  | skip {i xs} (other : (m (f.address i)).val ≠ f.team) (tail : f.PrivatePaths m (i+1) xs) :
      f.PrivatePaths m i (none :: xs)
  | call {i xs} (owner : (m (f.address i)).val = f.team)
      (fits : (m (f.address i + 1)).val + (m (f.address i + 2)).val ≤ 2^w)
      (path : f.PrivatePath m i) (tail : f.PrivatePaths m (i+1) xs) :
      f.PrivatePaths m i (some path.outcome :: xs)

theorem privatePaths_heq {w : ℕ} {f : Frame} {m : Memory w} {i : ℕ} {xs ys}
    (p : f.PrivatePaths m i xs) (q : f.PrivatePaths m i ys) (h : xs = ys) : HEq p q := by
  induction p generalizing ys with
  | nil =>
    cases q with
    | nil => rfl
    | skip | call => cases h
  | skip other tail ih =>
    cases q with
    | nil | call => cases h
    | skip _ tail' =>
      obtain ⟨_, he⟩ := List.cons.inj h
      cases he
      cases eq_of_heq (ih tail' rfl)
      rfl
  | call owner fits p tail ih =>
    cases q with
    | nil | skip => cases h
    | call _ _ p' tail' =>
      obtain ⟨he, htail⟩ := List.cons.inj h
      have hp := p.eq_of_choices p' (congrArg Prod.fst (Option.some.inj he))
      subst p'
      cases htail
      cases eq_of_heq (ih tail' rfl)
      rfl

/-- An outcome list fixes every private path, so typed replay introduces no multiplicity. -/
instance {w : ℕ} {f : Frame} {m : Memory w} {i : ℕ} {xs} : Subsingleton (f.PrivatePaths m i xs) :=
  ⟨fun p q => eq_of_heq (privatePaths_heq p q rfl)⟩

/-- The owned rows yield the list of private compiler paths in call order. -/
noncomputable def Frame.PrivatePaths.calls {f : Frame} {m : Memory w} {i : ℕ} {xs} :
    f.PrivatePaths m i xs → List (PrivateCell.CompilerPath w)
  | .nil _ => []
  | .skip _ tail => tail.calls
  | .call _ _ p tail => p.toPath :: tail.calls

/-- The replayable paths have exactly the payloads of the owned rows. -/
theorem Frame.PrivatePaths.calls_outcomes {f : Frame} {m : Memory w} {i : ℕ} {xs}
    (ps : f.PrivatePaths m i xs) :
    ps.calls.map (fun p => (p.choices, TeamPrivateCall.sign p.sign)) = xs.filterMap id := by
  induction ps with
  | nil => rfl
  | skip _ _ ih => exact ih
  | call _ _ p _ ih => exact congrArg (List.cons p.outcome) ih

/-- Directory admission at any starting index is equivalent to a row-indexed
list of paths of the actual native table. -/
theorem Frame.admitted_private_iff (f : Frame) (m : Memory w) (routines : TeamOpcode.Macros w 8)
    (i : ℕ) (xs : List (Option Outcome)) :
    f.Admitted m (PrivateCell.install routines) i xs ↔ Nonempty (f.PrivatePaths m i xs) := by
  induction xs generalizing i with
  | nil => exact ⟨fun _ => ⟨.nil i⟩, fun _ => trivial⟩
  | cons x xs ih =>
    rw [Admitted, f.valid_private_iff, ih]
    constructor
    · rintro ⟨valid, ⟨tail⟩⟩
      split at valid
      · rename_i owner
        obtain ⟨fits, p, rfl⟩ := valid
        exact ⟨.call owner fits p tail⟩
      · rename_i other
        subst x
        exact ⟨.skip other tail⟩
    · rintro ⟨ps⟩
      cases ps with
      | skip other tail => exact ⟨by simp [other], ⟨tail⟩⟩
      | call owner fits p tail => exact ⟨by simpa only [owner, ite_true] using And.intro fits ⟨p, rfl⟩, ⟨tail⟩⟩

/-- The native directory executable returns exactly the event histories of these
row-indexed paths on the live argument words. -/
theorem execute_private_directory_iff {pub : Arg → Word w} (routines : TeamOpcode.Macros w 8)
    {s : Bank w} {m : Memory w} (frameFit : (pub 0).val + 15 < 2^w)
    (space : (Frame.ofMemory pub m).base + 3*(Frame.ofMemory pub m).count ≤ 2^w) {bits es} :
    TeamRAM.execute (callOwnedCells.program.fetch pub (PrivateCell.install routines)) ⟨0,s⟩ m bits = some es ↔
      es.map TeamRAM.Event.choices = bits ∧ ∃! xs : List (Option Outcome),
        xs.length = (Frame.ofMemory pub m).count ∧ Nonempty ((Frame.ofMemory pub m).PrivatePaths m 0 xs) ∧
        es = setupTrace pub m ++ (Frame.ofMemory pub m).scanTrace m 0 xs := by
  simpa only [Frame.admitted_private_iff] using
    (execute_directory_iff (s := s) (macros := PrivateCell.install routines) (bits := bits) (es := es) frameFit space)

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACallProduct
section
/-! # Summing the actual signed paths at owned cells

The finite choice set of a private routine supplies one factor per owned row.
The full instruction trace is injective in those choices. Thus the sum of the
products of the signs over distinct complete RAM histories is the product of
the individual private path sums.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ}

/-- An optional row outcome contributes one for a skipped cell, and its returned sign otherwise. -/
def outcomeValue : Option Outcome → ℤ
  | none => 1
  | some o => o.2.value

/-- Give a list a head element while keeping both factors recoverable. -/
def prependEmb {α : Type*} : α × List α ↪ List α :=
  ⟨fun (x,xs) => x :: xs, fun ⟨_,_⟩ ⟨_,_⟩ e => Prod.ext (List.cons.inj e).1 (List.cons.inj e).2⟩

private theorem prepend_apply {α : Type*} (x : α) (xs : List α) : prependEmb (x,xs) = x::xs := rfl

/-- Cartesian products of the independent, row-indexed choices. -/
def rowProducts (rows : ℕ → Finset (Option Outcome)) : ℕ → ℕ → Finset (List (Option Outcome))
  | _, 0 => {[]}
  | i, n+1 => (rows i ×ˢ rowProducts rows (i+1) n).map prependEmb

/-- Choices for this row come from the installed macro on its actual arguments. -/
def Frame.rowOptions (f : Frame) (m : Memory w) (choices : List (Word w) → Finset Outcome)
    (i : ℕ) : Finset (Option Outcome) :=
  if (m (f.address i)).val = f.team then
    if (m (f.address i+1)).val + (m (f.address i+2)).val ≤ 2^w then
      (choices (TeamRAM.previous m (f.burst m i))).map ⟨some, Option.some_injective _⟩
    else ∅
  else {none}

private theorem row_mem {f : Frame} {m : Memory w} {choices : List (Word w) → Finset Outcome}
    {macros : TeamOpcode.Macros w 8} (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (i : ℕ) (x : Option Outcome) : x ∈ f.rowOptions m choices i ↔ f.Valid m macros i x := by
  unfold Frame.rowOptions Frame.Valid
  split
  · split
    · rename_i fits
      cases x <;> simp [spec,fits,eq_comm]
    · simp_all
  · simp

/-- The product enumeration gives all and only the native row outcomes for the chosen interval. -/
theorem Frame.mem_rowProducts {f : Frame} {m : Memory w} {choices : List (Word w) → Finset Outcome}
    {macros : TeamOpcode.Macros w 8} (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (i n : ℕ) (xs : List (Option Outcome)) :
    xs ∈ rowProducts (f.rowOptions m choices) i n ↔ xs.length = n ∧ f.Admitted m macros i xs := by
  induction n generalizing i xs with
  | zero =>
    cases xs <;> simp [rowProducts,Admitted]
  | succ n ih =>
    cases xs <;> simp [rowProducts, prepend_apply, Finset.mem_product, row_mem spec, ih,
      Admitted, and_left_comm, and_assoc, and_comm]

/-- The sum of the products factors as the product of the row sums. -/
theorem sum_rowProducts (rows : ℕ → Finset (Option Outcome)) (i n : ℕ) :
    ∑ xs ∈ rowProducts rows i n, (xs.map outcomeValue).prod =
      ((List.range' i n).map fun j => ∑ x ∈ rows j, outcomeValue x).prod := by
  induction n generalizing i with
  | zero => simp [rowProducts]
  | succ n ih =>
    simp only [rowProducts, Finset.sum_map, prepend_apply,
      Finset.sum_product, List.map_cons, List.prod_cons, ← Finset.mul_sum, ih,
      ← Finset.sum_mul, List.range'_succ]

/-- Enumerate the actual chronological directory traces as a finite set. -/
noncomputable def Frame.histories (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (choices : List (Word w) → Finset Outcome) : Finset (List (TeamRAM.Event w)) := by
  classical
  exact (rowProducts (f.rowOptions m choices) 0 f.count).image
    (fun xs => setupTrace pub m ++ f.scanTrace m 0 xs)

/-- These finite histories are precisely the accepting executions of the actual directory,
including the exact input choice tape. -/
theorem Frame.mem_histories {pub : Arg → Word w} {m : Memory w} {s : Bank w}
    {choices : List (Word w) → Finset Outcome} {macros : TeamOpcode.Macros w 8}
    (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w)
    (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (es : List (TeamRAM.Event w)) :
    es ∈ (Frame.ofMemory pub m).histories pub m choices ↔
      TeamRAM.execute (callOwnedCells.program.fetch pub macros) ⟨0,s⟩ m
        (es.map TeamRAM.Event.choices) = some es := by
  classical
  rw [histories, Finset.mem_image, execute_directory_iff frameFit room, and_iff_right rfl]
  constructor
  · rintro ⟨xs,hx,rfl⟩
    obtain ⟨len,ad⟩ := (mem_rowProducts spec ..).1 hx
    refine ⟨xs,⟨len,ad,rfl⟩,?_⟩
    rintro ys ⟨ly,ay,eq⟩
    exact scanTrace_inj _ _ _ ay ad (ly.trans len.symm) (List.append_cancel_left eq.symm)
  · rintro ⟨xs,⟨len,ad,he⟩,_⟩
    exact ⟨xs,(mem_rowProducts spec ..).2 ⟨len,ad⟩,he.symm⟩

private theorem opt_prod (xs : List (Option Outcome)) :
    ((xs.filterMap id).map (TeamRAM.Sign.value ∘ Prod.snd)).prod = (xs.map outcomeValue).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [outcomeValue] at ih ⊢ <;> first | exact ih | exact Or.inl ih

/-- The sum of actual native history weights is exactly the product of the per-row
path sums, with the canonical unit value on skipped cells. -/
theorem Frame.sum_histories {pub : Arg → Word w} {f : Frame} {m : Memory w}
    {choices : List (Word w) → Finset Outcome} {macros : TeamOpcode.Macros w 8}
    (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2) :
    ∑ es ∈ f.histories pub m choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((List.range' 0 f.count).map fun i => ∑ x ∈ f.rowOptions m choices i, outcomeValue x).prod := by
  classical
  rw [histories, Finset.sum_image]
  · simp_rw [directory_weight, opt_prod]
    exact sum_rowProducts ..
  · intro x hx y hy e
    have a := (mem_rowProducts spec ..).1 hx
    have b := (mem_rowProducts spec ..).1 hy
    exact scanTrace_inj _ _ _ a.2 b.2 (a.1.trans b.1.symm) (List.append_cancel_left e)

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end
end
