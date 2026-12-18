module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G014
public import OAI.Grouped.G006
public import OAI.Compact.P027
public import OAI.Fused.B0234
public import OAI.Grouped.G009
public import OAI.Grouped.G010
public import Mathlib.Algebra.BigOperators.Intervals
public import OAI.Compact.P019
public import OAI.Fused.B0023
public import OAI.Compact.P032
public import OAI.Grouped.G011
public import OAI.Fused.B0076x4
public import Mathlib.Data.List.DropRight

@[expose] public section

-- CLEAN MODULE OAI.Compact.P061
section


-- ORIGINAL MODULE OAI.Fused.B0263x0
section


-- SOURCE OAI.Computability.BorderVNP.CellPacketEncode
section
/-! # End-to-end native serialization of the sparse generator input

The complete counted word loop accepts any contiguous source interval. It preserves
all surrounding memory and protected registers and returns the exact encoded bit
length in its destination cursor. Its cost is linear in the source word count
times the physical word width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open VPVNP.BurstRAM RationalHitting.StackLanguage Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Physical source words, in the order in which the sparse generator parses them. -/
def Source (m : Memory w) (src : ℕ) (xs : List ℕ) : Prop :=
  ∀ i (hi : i < xs.length), readings m (src+i) = xs[i]

private theorem encoder_exact (e : Bool) (xs : List ℕ) (s : Bank w) (m : Memory w)
    (c : Constants (readings s)) (endReg : readings s 15 = readings s 14 + xs.length)
    (input : Source m (readings s 14) xs)
    (separate : CompactWrite.Disjoint (readings s 14) xs.length (readings s 20) (tags e (packet xs)).length)
    (fit : readings s 20 + (tags e (packet xs)).length < 2^w) :
    BoundedRun pub macros (encoder e) s m ((11*w+12)*xs.length+1)
      (Effect (.ofWords s m) xs.length (tags e (packet xs))) := by
  induction xs generalizing s m with
  | nil =>
    have guard : ¬ s 14 < s 15 := show ¬ readings s 14 < readings s 15 by simp [endReg]
    rw [show packet [] = [] by rfl, tags_nil]
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    apply loop_done guard
    exact ⟨fun _ _ _ _ _ => rfl, (Nat.add_zero _).symm,
      (Nat.add_zero _).symm,rfl⟩
  | cons a xs ih =>
    let src := readings s 14
    let dst := readings s 20
    let part := recordBits e a
    let suffix := tags e (packet xs)
    have total := packet_chunk e a xs
    rw [total,List.length_append] at fit separate
    change dst+(part.length+suffix.length) < 2^w at fit
    have read : readings m src = a := by
      have h := input 0 (by simp)
      change readings m (src+0) = a at h
      simpa only [Nat.add_zero] using h
    have fitSrc : src+xs.length+1 < 2^w := by
      have h := (endReg.symm.trans_lt (s 15).isLt)
      simpa [src,List.length_cons,Nat.add_assoc] using h
    have hguard : s 14 < s 15 := show readings s 14 < readings s 15 by rw [endReg]; simp
    have word := record_run (pub := pub) (macros := macros) e s m a read c
      (by change src+1 < 2^w; omega) (by change dst+part.length < 2^w; omega)
    have ha : a.bits.length ≤ w := by
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le.mpr (read ▸ (m src).isLt)
    apply (loop_step (f := (11*w+12)*xs.length+1) hguard word
      (Q := Effect (.ofWords s m) (1+xs.length) (part++suffix)) ?_).mono
    · rw [List.length_cons,Nat.mul_add,Nat.mul_one]; omega
    · intro z h
      simpa only [total,List.length_cons,Nat.add_comm 1,part,suffix] using h
    · intro t mt h
      have src' : readings t 14 = src+1 := h.source
      have dst' : readings t 20 = dst+part.length := h.destination
      have mem : readings mt = putDigits (readings m) dst part := h.memory
      have sep : src+(xs.length+1) ≤ dst ∨ dst+(part.length+suffix.length) ≤ src := separate
      have sep' : CompactWrite.Disjoint (readings t 14) xs.length (readings t 20) suffix.length := by
        unfold CompactWrite.Disjoint
        omega
      have input' : Source mt (readings t 14) xs := by
        intro i hi
        have bound : readings t 14+i < dst ∨ dst+part.length ≤ readings t 14+i := by omega
        have a' := input (i+1) (by simpa using hi)
        rw [mem,putDigits_outside _ _ _ _ bound,src']
        simpa [src,Nat.add_assoc,Nat.add_comm 1] using a'
      have end' : readings t 15 = readings t 14+xs.length := by
        have h15 := h.fixed 15 (by decide) (by decide) (by decide) (by decide)
        change readings t 15 = readings s 15 at h15
        rw [h15,endReg,src']
        simp [src,Nat.add_assoc,Nat.add_comm 1]
      apply (ih t mt (h.fixed.constants c) end' input' sep' (by change readings t 20+suffix.length < 2^w; omega)).mono le_rfl
      intro z g
      exact h.append g

/-- The physical RAM encodes every scalar once with one bit iteration per canonical
binary digit. The enclosing form can be concatenated across chunks before emitting
the enclosing terminator and external-wire suffix. -/
theorem encoder_run (e : Bool) (xs : List ℕ) (src dst : ℕ) (s : Bank w) (m : Memory w)
    (c : Constants (readings s)) (source : readings s 14 = src)
    (endReg : readings s 15 = src+xs.length) (destination : readings s 20 = dst)
    (input : Source m src xs)
    (separate : CompactWrite.Disjoint src xs.length dst (tags e (packet xs)).length)
    (fit : dst + (tags e (packet xs)).length < 2^w) :
    BoundedRun pub macros (encoder e) s m (40*(xs.length+1)*(w+1))
      (Effect (.ofWords s m) xs.length (tags e (packet xs))) := by
  subst src dst
  exact (encoder_exact e xs s m c endReg input separate fit).mono (by nlinarith) fun _ h => h

/-- The natural memory effect is the physical writer's consecutive word image,
using one machine word of value zero or one per scratch digit. -/
theorem putDigits_eq_putWords (m : Memory w) (dst : ℕ) (bs : List Bool) (hw : 0 < w) :
    putDigits (readings m) dst bs =
      readings (putWords m dst (bs.map fun b => DiagonalResidueRAM.word w b.toNat)) := by
  induction bs generalizing m dst with
  | nil => rfl
  | cons b bs ih =>
    simp only [putDigits,List.map_cons,putWords]
    have hb : b.toNat < 2^w := by
      have h := Nat.one_lt_two_pow hw.ne'
      cases b <;> simp_all
    have update : Function.update (readings m) dst b.toNat =
        readings (Function.update m dst (DiagonalResidueRAM.word w b.toNat)) := by
      funext i
      by_cases h : i = dst
      · subst i; simp [readings, DiagonalResidueRAM.word_val w _ hb]
      · simp [readings,h]
    rw [update,ih]

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketFinishSuffix
section
/-! # Terminating the sparse descriptor and appending the external input bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- After the final field marker, copy the separately addressed external bits verbatim. -/
def writeSuffix : Code := .seq CellPacketCopy.appendOne
  (.seq (.block [.copy 14 4, .binary .add 15 4 5]) (CellPacketCopy.copy false))

/-- Registers used by the enclosing cell dispatcher survive preparation of the external suffix. -/
def Controls (s t : Reg → ℕ) := ∀ i : Reg, i.val ≤ 9 → t i = s i

private theorem controls_of_fixed {s t : Reg → ℕ} (h : Fixed s t) : Controls s t := by
  intro i hi
  apply h <;> intro e <;> subst i <;> norm_num at hi

private theorem copy_setup (s : Bank w) (m : Memory w) (fit : readings s 4+readings s 5 < 2^w) :
    BoundedRun pub macros (.block [.copy 14 4, .binary .add 15 4 5]) s m 2 (fun z =>
      z.reg 14 = readings s 4 ∧ z.reg 15 = readings s 4+readings s 5 ∧
      (∀ j, j ≠ 14 → j ≠ 15 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let setup := Code.block [.copy 14 4, .binary .add 15 4 5]
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, NatState.ofWords, fit]
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat,
    addressOp, NatState.ofWords]
  intro j h14 h15
  simp [h14,h15]

/-- The source read is preserved across the terminator store. The native bit-copy loop
then leaves the enclosing marker and every external bit consecutively in shared memory. -/
theorem writeSuffix_run (s : Bank w) (m : Memory w) (ext : List Bool) (base cursor : ℕ)
    (c : Constants (readings s)) (sourceReg : readings s 4 = base)
    (lengthReg : readings s 5 = ext.length) (destReg : readings s 20 = cursor)
    (input : CompactWrite.Source m base ext)
    (apart : CompactWrite.Disjoint base ext.length cursor ([true]++ext).length)
    (srcFit : base+ext.length < 2^w) (dstFit : cursor+([true]++ext).length < 2^w) :
    BoundedRun pub macros writeSuffix s m (7*ext.length+5) (fun z =>
      Controls (readings s) z.reg ∧ z.reg 20 = cursor+([true]++ext).length ∧
      z.mem = putDigits (readings m) cursor ([true]++ext)) := by
  have length : ([true]++ext).length = 1+ext.length := by simp [Nat.add_comm]
  rw [length] at apart dstFit
  have init := CellPacketCopy.appendOne_run (pub := pub) (macros := macros) s m c (by omega)
  have run := init.seq (b := .seq (.block [.copy 14 4,.binary .add 15 4 5]) (CellPacketCopy.copy false))
    (t := 2+(7*ext.length+1)) (Q := fun z => Controls (readings s) z.reg ∧
      z.reg 20 = cursor+([true]++ext).length ∧ z.mem = putDigits (readings m) cursor ([true]++ext)) (by
      intro t mt h
      have base' : readings t 4 = base := (h.regs 4 (by decide)).trans sourceReg
      have len' : readings t 5 = ext.length := (h.regs 5 (by decide)).trans lengthReg
      have cur' : readings t 20 = cursor+1 := h.cursor.trans (congrArg (· + 1) destReg)
      have mem' : readings mt = putDigits (readings m) cursor [true] := by
        rw [← destReg]; exact h.mem
      have c' := h.effect.fixed.constants c
      apply (copy_setup (pub := pub) (macros := macros) t mt (by omega)).seq
        (b := CellPacketCopy.copy false) (t := 7*ext.length+1)
      rintro u mu ⟨h14,h15,regs,mem⟩
      have src : readings u 14 = base := h14.trans base'
      have cursor' : readings u 20 = cursor+1 := (regs 20 (by decide) (by decide)).trans cur'
      have stop : readings u 15 = readings u 14+ext.length := by
        change readings u 15 = readings t 4+readings t 5 at h15; omega
      have cu : Constants (readings u) :=
        ⟨(regs 0 (by decide) (by decide)).trans c'.1, (regs 1 (by decide) (by decide)).trans c'.2.1,
         (regs 18 (by decide) (by decide)).trans c'.2.2⟩
      have input' (i : Fin ext.length) : readings mu (readings u 14+i.val) = ext[i].toNat := by
        change readings mu = readings mt at mem
        rw [mem,mem',src,putDigits_outside]
        · exact input i i.isLt
        · have hi := i.isLt
          rcases apart with ha | ha <;> change _ < _ ∨ _ + 1 ≤ _ <;> omega
      have disj : readings u 14+ext.length ≤ readings u 20 ∨ readings u 20+ext.length ≤ readings u 14 := by
        rcases apart with ha | ha <;> omega
      apply (CellPacketCopy.copy_run (pub := pub) (macros := macros) false u mu ext cu stop input' disj
        (by change readings u 20+ext.length < 2^w; omega)).mono le_rfl
      rintro z ⟨fixed,_,dest,mz⟩
      constructor
      · intro i hi
        have n14 : i ≠ 14 := by intro eq; subst i; norm_num at hi
        have n15 : i ≠ 15 := by intro eq; subst i; norm_num at hi
        exact ((controls_of_fixed fixed i hi).trans (regs i n14 n15)).trans
          (controls_of_fixed h.effect.fixed i hi)
      constructor
      · change z.reg 20 = readings u 20+ext.length at dest
        rw [length]; omega
      · change z.mem = putDigits (readings mu) (readings u 20) ext at mz
        change readings mu = readings mt at mem
        rw [putDigits_append, ← mem', ← mem, show [true].length = 1 by rfl, ← cursor', mz])
  exact run.mono (by omega) fun _ h => h

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExterior
section
/-! # Sparse external inputs for a private call on the dense sewn cell layout

A fragment names its logical position, physical RAM source and the contiguous
bits received there. The private decoder inserts zeros between fragments. The
report tail follows the supplied bank and is transported verbatim, so its last
count words remain available to the independent finite-field scalar read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open RationalHitting.StackLanguage VPVNP.BurstRAM

/-- A true interval of a cell's supplied bank. The native descriptor is exactly
the triple consisting of the relative logical start, physical source and width. -/
structure Span where
  /-- Relative index of the first logical bit. -/
  start : ℕ
  /-- Absolute RAM address at which the received interval begins. -/
  source : ℕ
  /-- The contiguous bit values at the source address. -/
  bits : List Bool
  deriving DecidableEq

/-- Exclusive dense logical endpoint. -/
def Span.stop (s : Span) := s.start+s.bits.length

/-- Three physical scalar words in the chronological source table. -/
def Span.words (s : Span) := [s.start,s.source,s.bits.length]

/-- The dense bank and its physical source agree on every listed bit. -/
def Span.Reads {w : ℕ} (s : Span) (m : Memory w) := CompactWrite.Source m s.source s.bits

/-- All intervals are ordered and disjoint and lie within the logical extent. -/
def Ordered (width : ℕ) : ℕ → List Span → Prop
  | pos,[] => pos ≤ width
  | pos,s::ss => pos ≤ s.start ∧ Ordered width s.stop ss

/-- The compact field uses one marker and two prefix-free words per live
interval. The final marker introduces the trailing zero length and raw report bits. -/
def encode (width : ℕ) (tail : List Bool) : ℕ → List Span → List Bool
  | pos,[] => false :: (codeWord (width-pos).bits ++ tail)
  | pos,s::ss => true :: (codeWord (s.start-pos).bits ++ codeWord s.bits ++ encode width tail s.stop ss)

/-- Private restoration of the supplied slots, in the unchanged logical slot order. -/
def expand (width : ℕ) (tail : List Bool) : ℕ → List Span → List Bool
  | pos,[] => List.replicate (width-pos) false ++ tail
  | pos,s::ss => List.replicate (s.start-pos) false ++ s.bits ++ expand width tail s.stop ss

/-- The zero-filled supplied interval has exactly the declared logical length. -/
theorem expand_length {width pos : ℕ} (tail : List Bool) (ss : List Span) (ordered : Ordered width pos ss) :
    pos+(expand width tail pos ss).length=width+tail.length := by
  induction ss generalizing pos with
  | nil => simp only [expand,List.length_append,List.length_replicate]; change pos ≤ width at ordered; omega
  | cons s ss ih =>
    have h := ih ordered.2
    simp only [expand,List.length_append,List.length_replicate,Span.stop] at h ⊢
    have := ordered.1
    omega

/-- Only addressed live bits, the true report tail and the word-sized interval
boundaries are read or written by the exterior serialization pass. -/
theorem encode_length {w width pos : ℕ} (tail : List Bool) (ss : List Span)
    (ordered : Ordered width pos ss) (fit : width < 2^w) :
    (encode width tail pos ss).length ≤ (2*w+4)*(ss.length+1)+2*(ss.map (fun s => s.bits.length)).sum+tail.length := by
  have finish (p : ℕ) (rows : List Span) (h : Ordered width p rows) : p ≤ width := by
    induction rows generalizing p with
    | nil => exact h
    | cons s ss ih => exact h.1.trans ((Nat.le_add_right ..).trans (ih _ h.2))
  have bitWidth (x : ℕ) (hx : x ≤ width) : x.bits.length ≤ w :=
    Nat.size_eq_bits_len x ▸ Nat.size_le.mpr (hx.trans_lt fit)
  induction ss generalizing pos with
  | nil =>
    have gap := bitWidth (width-pos) (Nat.sub_le ..)
    simp only [encode,List.length_cons,List.length_append,codeWord_length,List.length_nil,List.map_nil,List.sum_nil]
    omega
  | cons s ss ih =>
    have more := ih ordered.2
    have gap := bitWidth (s.start-pos) ((Nat.sub_le ..).trans ((Nat.le_add_right ..).trans (finish _ _ ordered.2)))
    simp only [encode,List.length_cons,List.length_append,codeWord_length,List.map_cons,List.sum_cons]
    rw [Nat.mul_succ]
    omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorNative
section
/-! # Native serialization of a cell's sorted live exterior intervals

Registers 21 and 22 delimit the consecutive three-word descriptors. Register
23 holds the logical supplied width, registers 24 and 25 delimit the report
tail by base and length, and register 20 addresses the next output bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode

/-- The quotient loop writes a prefix-free gap count in little-endian order. -/
def gap : Code := .seq (.whileLt 0 16 (digit false)) CellPacketCopy.appendOne

/-- The live data is a prefix-free word even when it is empty. -/
def value : Code := .seq (CellPacketCopy.copy true) CellPacketCopy.appendOne

/-- Read one actual descriptor, determine the gap since the previous interval,
advance the descriptor address, and remember the new exclusive logical end. -/
def loadSpan : Code := .block [.load 27 21,.binary .add 21 21 1,.load 14 21,
  .binary .add 21 21 1,.load 28 21,.binary .add 21 21 1,.binary .add 15 14 28,
  .binary .sub 16 27 26,.binary .add 26 27 28]

/-- Emit one continuation marker, one gap and one actual live interval. -/
def span : Code := .seq loadSpan (.seq (emit false 1) (.seq gap value))

/-- Address the raw report tail and compute the final gap count. -/
def loadTail : Code := .block [.copy 14 24,.binary .add 15 24 25,.binary .sub 16 23 26]

/-- Terminate the interval list and transport the report bits in their original order. -/
def finish : Code := .seq loadTail (.seq (emit false 0) (.seq gap (CellPacketCopy.copy false)))

/-- Initialize the constants and empty logical prefix. -/
def initRegs : Code := .block [.constant 0 0,.constant 1 1,.constant 18 2,.constant 26 0]

/-- The complete exterior pass for one owned cell. -/
def write : Code := .seq initRegs (.seq (.whileLt 21 22 span) finish)

/-- The writer returns to its caller and performs ordinary unsigned steps only. -/
theorem ordinary : write.deterministic=true ∧ write.withoutAccept=true := by decide

/-- The outer scan can retain all of its state in the upper registers. -/
theorem keeps_high : ∀ j : Reg, 40 ≤ j.val → write.keeps j=true := by decide

/-- Exact effect of appending an uncompressed list of encoded output bits. -/
structure Output (input : NatState) (bits : List Bool) (z : NatState) : Prop where
  /-- Exclusive write position. -/
  cursor : z.reg 20 = input.reg 20 + bits.length
  /-- All of shared memory, including preservation outside the output interval. -/
  memory : z.mem = putDigits input.mem (input.reg 20) bits

theorem Output.append {u v z : NatState} {bs cs : List Bool} (hu : Output u bs v)
    (hv : Output v cs z) : Output u (bs++cs) z :=
  ⟨by rw [hv.cursor,hu.cursor,List.length_append,Nat.add_assoc],
   by rw [hv.memory,hu.memory,hu.cursor,putDigits_append]⟩

/-- The output interval remains disjoint from a later source interval when it
is split into a prefix and a suffix. -/
theorem split_apart {a n b k l : ℕ} (h : CompactWrite.Disjoint a n b (k+l)) :
    CompactWrite.Disjoint a n b k ∧ CompactWrite.Disjoint a n (b+k) l := by
  rcases h with h | h
  · exact ⟨Or.inl h,Or.inl (by omega)⟩
  · exact ⟨Or.inr (by omega),Or.inr (by omega)⟩

/-- Source words in a disjoint interval survive every emitted prefix. -/
theorem Output.unchanged {u z : NatState} {bs : List Bool} (effect : Output u bs z)
    {a n i : ℕ} (apart : CompactWrite.Disjoint a n (u.reg 20) bs.length) (hi : i<n) :
    z.mem (a+i)=u.mem (a+i) := by
  rw [effect.memory,putDigits_outside _ _ _ _ (by rcases apart with h | h <;> omega)]

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorPrivate
section
/-! # Fixed private stack instructions for restoring omitted external zeros -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Private

open CellSparse.Packet.Native ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)


def emptyCounters : Fin 3 → List Bool := fun _ => []

abbrev ready (src out : List Bool) := bank src out emptyCounters

private theorem replaceInput (src out xs : List Bool) (ct : Fin 3 → List Bool) :
    Function.update (bank src out ct) .input xs = bank xs out ct := by
  funext r; cases r <;> rfl

private theorem replaceOutput (src out xs : List Bool) (ct : Fin 3 → List Bool) :
    Function.update (bank src out ct) .output xs = bank src xs ct := by
  funext r; cases r <;> rfl

def readWord (dst : Register) : Program Register :=
  .seq (.push .input true) (readScalarCode dst (fun b => [b]))

private theorem readWord_run (dst : Register) (hi : dst ≠ .input) (hc : dst ≠ .control)
    (word rest acc : List Bool) (ct : Fin 3 → List Bool) :
    ∃ c ≤ 7*(word.length+1)+1, ExactQuantumFactoring.BitStackProgram.Runs (readWord dst) (bank (codeWord word++rest) acc ct)
      (Function.update (bank rest acc ct) dst (word.reverse++bank rest acc ct dst)) c := by
  let start := bank (codeWord word++rest) acc ct
  have first := ExactQuantumFactoring.BitStackProgram.Runs.push start Register.input true
  change ExactQuantumFactoring.BitStackProgram.Runs _ _ (Function.update start .input (true::(codeWord word++rest))) 1 at first
  rw [replaceInput] at first
  obtain ⟨t,ht,run⟩ := readScalarCode_runs (bank (true::(codeWord word++rest)) acc ct) dst hi hc
    (fun b => [b]) word rest rfl rfl
  rw [replaceInput] at run
  have same : bank (true::(codeWord word++rest)) acc ct dst = bank rest acc ct dst := by
    cases dst <;> simp_all [bank]
  have singleton (xs : List Bool) : (xs.flatMap (fun b => [b])) = xs := by
    induction xs with | nil => rfl | cons b xs ih => simp [ih]
  rw [singleton,same] at run
  exact ⟨t+1,by simpa using Nat.add_le_add_right ht 1,ExactQuantumFactoring.BitStackProgram.Runs.seq first run⟩

def zeros : Program Register := .loop (.counter 0) (.push .output false) (.push .output false)

private theorem zeros_run (n : ℕ) (src acc : List Bool) :
    ExactQuantumFactoring.BitStackProgram.Runs zeros (bank src acc (Function.update emptyCounters 0 (List.replicate n true)))
      (ready src (List.replicate n false++acc)) (2*n+1) := by
  induction n generalizing acc with
  | zero =>
    simpa only [zeros,Nat.mul_zero,Nat.zero_add,List.replicate_zero,List.nil_append,show Function.update emptyCounters 0 []=emptyCounters from
      Function.update_eq_self ..] using (ExactQuantumFactoring.BitStackProgram.Runs.loop_nil (p:=.push Register.output false) (q:=.push Register.output false)
      (show ready src acc (.counter 0)=[] from rfl))
  | succ n ih =>
    let ct := Function.update emptyCounters 0 (List.replicate n true)
    let start := bank src acc (Function.update emptyCounters 0 (List.replicate (n+1) true))
    have hs : start (.counter 0)=true::List.replicate n true := by simp [start,bank,List.replicate_succ]
    have ht : Function.update start (.counter 0) (List.replicate n true) = bank src acc ct := by
      funext r
      cases r <;> simp [start,bank,ct,Function.update]
      split <;> simp_all
    have pushed := ExactQuantumFactoring.BitStackProgram.Runs.push (bank src acc ct) Register.output false
    rw [show false::bank src acc ct .output=false::acc from rfl,replaceOutput] at pushed
    have next := ih (false::acc)
    have loop := ExactQuantumFactoring.BitStackProgram.Runs.loop_true (p:=.push Register.output false) hs (ht.symm ▸ pushed) next
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega]
    simpa only [zeros,start,List.replicate_succ',List.append_assoc,List.singleton_append] using loop

/-- Consume the framed binary gap and append that many zero bits to the private
reversed dense bank. Its work may depend on the restored size. -/
def gap : Program Register := .seq (readWord .digits) (.seq (countCode 0) zeros)

theorem gap_run (n : ℕ) (rest acc : List Bool) :
    ∃ t ≤ 32*(n+1)^2, ExactQuantumFactoring.BitStackProgram.Runs gap (ready (codeWord n.bits++rest) acc)
      (ready rest (List.replicate n false++acc)) t := by
  obtain ⟨c,hc,read⟩ := readWord_run .digits (by decide) (by decide) n.bits rest acc emptyCounters
  simp only [bank,List.append_nil] at read
  obtain ⟨t,ht,ct⟩ := countCode_runs 0 n rest acc emptyCounters rfl
  have run := ExactQuantumFactoring.BitStackProgram.Runs.seq read (ExactQuantumFactoring.BitStackProgram.Runs.seq ct (zeros_run n rest acc))
  have size : n.bits.length ≤ n := (value_bits n).2
  exact ⟨_,by nlinarith only [hc,ht,size,Nat.zero_le (n^2)],run⟩

def live : Program Register := .seq gap (readWord .output)
def last : Program Register := .seq gap (reverseMove .input .output)

/-- Consume live fragments until the final trailing-zero marker. The remaining
raw report suffix is moved verbatim, and all temporary counters are cleared. -/
def scan : Program Register := .loop .input last live

/-- Actual private cost allowance, including the final raw-report move. -/
def cost (width : ℕ) (tail : List Bool) : ℕ → List Span → ℕ
  | pos,[] => 32*((width-pos)+1)^2+2*tail.length+3
  | pos,s::ss => 32*((s.start-pos)+1)^2+7*(s.bits.length+1)+2+cost width tail s.stop ss

/-- Exact returned stack for every legitimate sparse input. Each code word is
parsed in sequence. No private data or checked multiplicity is guessed here. -/
theorem scan_run (width : ℕ) (tail : List Bool) (ss : List Span) (pos : ℕ) (acc : List Bool) :
    ∃ t ≤ cost width tail pos ss, ExactQuantumFactoring.BitStackProgram.Runs scan (ready (encode width tail pos ss) acc)
      (ready [] ((expand width tail pos ss).reverse++acc)) t := by
  induction ss generalizing pos acc with
  | nil =>
    obtain ⟨c,hc,r⟩ := gap_run (width-pos) tail acc
    let acc' := List.replicate (width-pos) false++acc
    have rev := reverseMove_runs Register.input Register.output (by decide) (ready tail acc')
    change ExactQuantumFactoring.BitStackProgram.Runs _ _ (Function.update (Function.update (ready tail acc') .input []) .output (tail.reverse++acc'))
      (2*tail.length+1) at rev
    rw [replaceInput,replaceOutput] at rev
    have rlast := ExactQuantumFactoring.BitStackProgram.Runs.seq r rev
    let rest := codeWord (width-pos).bits++tail
    have popped : Function.update (ready (encode width tail pos []) acc) .input rest = ready rest acc := replaceInput ..
    have body : ExactQuantumFactoring.BitStackProgram.Runs last
        (Function.update (ready (encode width tail pos []) acc) .input rest) (ready [] (tail.reverse++acc')) (2*tail.length+1+c) := by
      rw [popped]; exact rlast
    have loop := ExactQuantumFactoring.BitStackProgram.Runs.loop_false (q:=live)
      (show ready (encode width tail pos []) acc .input=false::rest from rfl)
      body (ExactQuantumFactoring.BitStackProgram.Runs.loop_nil (show ready [] (tail.reverse++acc') .input=[] from rfl))
    refine ⟨1+(2*tail.length+1+c)+1,by dsimp only [cost]; omega,?_⟩
    simpa only [scan,last,expand,List.reverse_append,List.reverse_replicate,List.append_assoc,acc'] using loop
  | cons s ss ih =>
    let rem := encode width tail s.stop ss
    let a' := List.replicate (s.start-pos) false++acc
    obtain ⟨c,hc,r⟩ := gap_run (s.start-pos) (codeWord s.bits++rem) acc
    obtain ⟨u,hu,copy⟩ := readWord_run .output (by decide) (by decide) s.bits rem a' emptyCounters
    change ExactQuantumFactoring.BitStackProgram.Runs _ _ (Function.update (ready rem a') .output (s.bits.reverse++a')) u at copy
    rw [replaceOutput] at copy
    obtain ⟨v,hv,again⟩ := ih s.stop (s.bits.reverse++a')
    let rest := codeWord (s.start-pos).bits++(codeWord s.bits++rem)
    have popped : Function.update (ready (encode width tail pos (s::ss)) acc) .input rest = ready rest acc :=
      replaceInput ..
    have begin : ready (encode width tail pos (s::ss)) acc .input = true::rest := by simp [encode,rem,rest,List.append_assoc,ready,bank]
    have loop := ExactQuantumFactoring.BitStackProgram.Runs.loop_true (p:=last) begin (popped.symm ▸ ExactQuantumFactoring.BitStackProgram.Runs.seq r copy) again
    refine ⟨v+(u+c)+1,by dsimp only [cost]; omega,?_⟩
    simpa only [scan,live,expand,List.reverse_append,List.reverse_replicate,List.append_assoc,a'] using loop

end RoutingISA.SparseExterior.Private

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketFinishPack
section
/-! # Packing the completed sparse envelope on the physical RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- The unframed external suffix follows the self-delimiting command packet. -/
def envelope (p ext : List Bool) := codeWord p ++ ext

/-- Splitting the scratch interval at the cursor reached by the chunk loop. -/
theorem envelope_eq (p ext : List Bool) : envelope p ext = pairWord p ++ ([true]++ext) := by
  simp only [envelope,codeWord_pair,List.append_assoc]

/-- Scratch cells occupied by the marker and external assignments after the chunk loop. -/
def suffixMemory (m : Memory w) (cursor : ℕ) (ext : List Bool) : Memory w :=
  putWords m cursor (([true]++ext).map fun b => DiagonalResidueRAM.word w b.toNat)

/-- Join an already initialized bit interval to the chronological suffix stores. -/
theorem source_append_stores {m m' : Memory w} (src : ℕ) (xs ys : List Bool)
    (left : CompactWrite.Source m src xs)
    (right : readings m' = putDigits (readings m) (src+xs.length) ys) :
    CompactWrite.Source m' src (xs++ys) := by
  intro i hi
  change readings m' (src+i) = _
  rw [right]
  by_cases h : i < xs.length
  · rw [putDigits_outside _ _ _ _ (Or.inl (by omega)),List.getElem_append_left h]
    exact left i h
  · have hi' : i-xs.length < ys.length := by simp only [List.length_append] at hi; omega
    rw [show src+i = src+xs.length+(i-xs.length) by omega, List.getElem_append_right (by omega)]
    exact putDigits_read _ _ _ ⟨i-xs.length,hi'⟩

/-- Fill the four compact-writer input registers from the enclosing packet controls. -/
def packSetup : Code := .block [.copy 2 8, .copy 3 6, .binary .sub 4 20 6, .copy 5 7]

private theorem packSetup_run (s : Bank w) (m : Memory w) (src dst n : ℕ)
    (width : readings s 8 = w) (source : readings s 6 = src) (destination : readings s 7 = dst)
    (cursor : readings s 20 = src+n) :
    BoundedRun pub macros packSetup s m 4 (fun z =>
      z.reg 2 = w ∧ z.reg 3 = src ∧ z.reg 4 = n ∧ z.reg 5 = dst ∧ z.mem = readings m) := by
  have safe : packSetup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [packSetup, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.evalNat, Code.safeReadOnly, addressOpFits, NatState.ofWords, source, cursor]
  apply (packSetup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [packSetup, Code.block, Code.fixedEval, Code.evalNat,
    addressOp, NatState.ofWords, width,source,destination,cursor]

/-- The native packed-word writer retains the width, payload size and final burst base. -/
theorem pack_run (s : Bank w) (m : Memory w) (src dst : ℕ) (bs : List Bool) (hw : 0 < w)
    (width : readings s 8 = w) (source : readings s 6 = src) (destination : readings s 7 = dst)
    (cursor : readings s 20 = src+bs.length) (digits : CompactWrite.Source m src bs)
    (apart : CompactWrite.Disjoint src bs.length dst (CompactFrame.pack w bs).length)
    (srcFit : src+bs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w bs).length ≤ 2^w) :
    BoundedRun pub macros (.seq packSetup CompactWrite.writer) s m
      (4+(CompactWrite.setup.slots+(CompactWrite.step.slots+1)*bs.length+2)) (fun z =>
        z.reg 2 = w ∧ z.reg 4 = bs.length ∧ z.reg 5 = dst ∧
        z.mem = readings (putWords m dst (CompactFrame.pack w bs))) := by
  apply (packSetup_run (pub := pub) (macros := macros) s m src dst bs.length width source destination cursor).seq
  rintro t mt ⟨h2,h3,h4,h5,hm⟩
  have memory : mt = m := funext fun i => Fin.ext (congrFun hm i)
  subst mt
  obtain ⟨es,v,r,cost⟩ := CompactWrite.writer_runs (pub := pub) (macros := macros) t m bs hw
    h2 h3 h4 h5 digits apart srcFit dstFit
  exact ⟨es,v,_,r,cost,(congrArg Fin.val (r.keepsReg (k := 2) (by decide))).trans h2,
    (congrArg Fin.val (r.keepsReg (k := 4) (by decide))).trans h4,
    (congrArg Fin.val (r.keepsReg (k := 5) (by decide))).trans h5,rfl⟩

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketFinish
section
/-! # Exact packed argument and length for a native private-cell call

The chunk loop has written the tagged packet bits up to its cursor. This final
code appends the field terminator and external input, packs the complete payload,
and returns its actual word address and count in registers 5 and 15.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Final native instructions for a packed private call. -/
def finish : Code := .seq writeSuffix (.seq (.seq packSetup CompactWrite.writer) countBurst)

/-- Registers above the two source and destination workspaces survive the complete
finishing pass, so the enclosing cell traversal may keep its counters there. -/
theorem finish_keeps_upper : ∀ i : Reg, 21 ≤ i.val → finish.keeps i = true := by decide

/-- Tick allowance for suffix stores, packing, and returning the word count. -/
def finishCost (p ext : List Bool) : ℕ :=
  7*ext.length+5 + ((4+(CompactWrite.setup.slots+(CompactWrite.step.slots+1)*(envelope p ext).length+2))+9)

/-- The complete finishing pass is linear in the true packet and external-bit lengths. -/
theorem finishCost_le (p ext : List Bool) : finishCost p ext ≤ 100*(p.length+ext.length+1) := by
  have s : CompactWrite.setup.slots = 7 := by decide
  have t : CompactWrite.step.slots ≤ 45 := by decide
  unfold finishCost
  simp only [s,envelope,List.length_append,codeWord_length]
  nlinarith only [Nat.mul_le_mul_left (2*p.length+1+ext.length) t]

/-- Memory and returned burst registers after completing the scratch payload. -/
theorem finish_run (s : Bank w) (m : Memory w) (p ext : List Bool) (extBase scratch burst : ℕ)
    (hw : 0 < w) (c : Constants (readings s))
    (h4 : readings s 4 = extBase) (h5 : readings s 5 = ext.length) (h6 : readings s 6 = scratch)
    (h7 : readings s 7 = burst) (h8 : readings s 8 = w)
    (h20 : readings s 20 = scratch+(pairWord p).length)
    (prefixBits : CompactWrite.Source m scratch (pairWord p))
    (extBits : CompactWrite.Source m extBase ext)
    (suffixApart : CompactWrite.Disjoint extBase ext.length (scratch+(pairWord p).length) ([true]++ext).length)
    (burstApart : CompactWrite.Disjoint scratch (envelope p ext).length burst (CompactFrame.pack w (envelope p ext)).length)
    (srcFit : extBase+ext.length < 2^w) (scratchFit : scratch+(envelope p ext).length < 2^w)
    (burstFit : burst+(CompactFrame.pack w (envelope p ext)).length ≤ 2^w)
    (countFit : (CompactFrame.pack w (envelope p ext)).length < 2^w) :
    BoundedRun pub macros finish s m (finishCost p ext) (fun z =>
      z.reg 5 = burst ∧ z.reg 15 = (CompactFrame.pack w (envelope p ext)).length ∧
      z.mem = readings (putWords (suffixMemory m (scratch+(pairWord p).length) ext)
        burst (CompactFrame.pack w (envelope p ext)))) := by
  let cursor := scratch+(pairWord p).length
  have length : cursor+([true]++ext).length = scratch+(envelope p ext).length := by
    simp only [cursor,envelope_eq,List.length_append,Nat.add_assoc]
  have suffix := writeSuffix_run (pub := pub) (macros := macros) s m ext extBase cursor c h4 h5 h20 extBits
    suffixApart srcFit (length ▸ scratchFit)
  apply suffix.seq
  rintro t mt ⟨regs,cur,hm⟩
  have filled : mt = suffixMemory m cursor ext := by
    apply funext
    intro i
    apply Fin.ext
    exact congrFun (hm.trans (putDigits_eq_putWords m cursor ([true]++ext) hw)) i
  have src : CompactWrite.Source mt scratch (envelope p ext) := by
    rw [envelope_eq]
    exact source_append_stores scratch (pairWord p) ([true]++ext) prefixBits hm
  have packed := pack_run (pub := pub) (macros := macros) t mt scratch burst (envelope p ext) hw
    ((regs 8 (by decide)).trans h8) ((regs 6 (by decide)).trans h6) ((regs 7 (by decide)).trans h7)
    (cur.trans length) src burstApart scratchFit.le burstFit
  apply packed.seq
  rintro u mu ⟨width,len,base,mem⟩
  apply (countBurst_run (pub := pub) (macros := macros) u mu (envelope p ext) hw width len countFit).mono le_rfl
  rintro z ⟨n,b,memory⟩
  exact ⟨b.trans base,n,memory.trans (filled ▸ mem)⟩

/-- A private call through the returned registers reads exactly the canonical packed payload. -/
theorem finish_burst {s : Bank w} {mt m : Memory w} (p ext : List Bool) (scratch burst : ℕ)
    (base : readings s 5 = burst) (count : readings s 15 = (CompactFrame.pack w (envelope p ext)).length)
    (mem : readings mt = readings (putWords (suffixMemory m (scratch+(pairWord p).length) ext)
      burst (CompactFrame.pack w (envelope p ext)))) :
    TeamRAM.previous mt (.burst (s 5).val (s 15).val) = CompactFrame.pack w (envelope p ext) := by
  have h : mt = _ := funext fun i => Fin.ext (congrFun mem i)
  change TeamRAM.previous mt (.burst (readings s 5) (readings s 15)) = _
  rw [base,count,h,CompactWrite.previous_putWords]

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0263x1
section


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorRestore
section
/-! # Private restoration at the original typed translator's input port -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Private

open CellSparse.Packet.Native CellMacro.Generator VPVNP.RAMTape ExactQuantumFactoring.BitStackProgram


def port : Register → IO ⊕ Register
  | .input => .inl .env
  | k => .inr k

private theorem port_inj : Function.Injective port := by
  intro i j eq
  cases i <;> cases j <;> simp_all [port]

/-- The original `env` port holds the compact external suffix at entry and the
dense logical input at return. All other ports and private registers are framed. -/
def restore : Fragment IO where
  Scratch := Register
  body := (PrivateProcedure.lower (.seq scan (reverseMove .output .input))).onPorts port

/-- The physical native stack routine restores all true input bits, inserting zeros
only inside omitted gaps. All temporary stacks are empty when the ordinary typed
compiler starts reading the retained original directory. -/
theorem restore_run (width pos : ℕ) (tail : List Bool) (spans : List Span) (metadata old : List Bool) :
    ∃ t ≤ cost width tail pos spans+2*(expand width tail pos spans).length+1,
      restore.Runs t (io metadata (encode width tail pos spans) old) (io metadata (expand width tail pos spans) old) := by
  let dense := expand width tail pos spans
  obtain ⟨t,ht,scanRun⟩ := scan_run width tail spans pos []
  simp only [List.append_nil] at scanRun
  have rev := reverseMove_runs Register.output Register.input (by decide) (ready [] dense.reverse)
  change ExactQuantumFactoring.BitStackProgram.Runs _ _
    (Function.update (Function.update (ready [] dense.reverse) .output []) .input (dense.reverse.reverse++[])) (2*dense.reverse.length+1) at rev
  have state : Function.update (Function.update (ready [] dense.reverse) .output []) .input dense = ready dense [] := by
    funext i; cases i <;> rfl
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,state] at rev
  have h := PrivateProcedure.lower_runs (ExactQuantumFactoring.BitStackProgram.Runs.seq scanRun rev)
  refine ⟨(2*dense.length+1)+t,by dsimp only [dense]; omega,?_⟩
  apply (PrivateProcedure.lower _).runs_onPorts_framed port_inj h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i|i) hi
    · cases i with
      | row | out => rfl
      | env => exact (hi .input rfl).elim
    · rfl

/-- The private clock is polynomial in the expanded local size. Positive-width
fragments ensure even a list of many tiny pieces fits the same local bound. -/
theorem restore_cost_le (width pos : ℕ) (tail : List Bool) (spans : List Span)
    (ordered : Ordered width pos spans) (positive : ∀ s ∈ spans, 0<s.bits.length) :
    cost width tail pos spans+2*(expand width tail pos spans).length+1 ≤ 100*(width+tail.length+1)^3 := by
  have calcCost {p : ℕ} (ss : List Span) (h : Ordered width p ss) (posBits : ∀ s ∈ ss, 0<s.bits.length) :
      cost width tail p ss ≤ 45*(width+1)^2*(width-p+1)+2*tail.length+3 := by
    induction ss generalizing p with
    | nil =>
      have le := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.sub_le width p) 1) 2
      have hi : 45*(width+1)^2 ≤ 45*(width+1)^2*(width-p+1) := Nat.le_mul_of_pos_right _ (by omega)
      dsimp [cost]; omega
    | cons s ss ih =>
      have start := h.1
      have stop := expand_length [] ss h.2
      simp only [List.length_nil,Nat.add_zero] at stop
      have used : s.stop ≤ width := by omega
      have t := ih h.2 (fun a ha => posBits a (List.mem_cons_of_mem _ ha))
      have length : s.bits.length ≤ width := by unfold Span.stop at used; omega
      have next : p < s.stop := by
        have := posBits s List.mem_cons_self
        unfold Span.stop; omega
      have step : width-s.stop+1+1 ≤ width-p+1 := by omega
      have slot := Nat.mul_le_mul_left (45*(width+1)^2) step
      rw [Nat.mul_succ] at slot
      have startWidth : s.start ≤ width := (Nat.le_add_right s.start s.bits.length).trans used
      have gap := Nat.pow_le_pow_left (Nat.add_le_add_right ((Nat.sub_le s.start p).trans startWidth) 1) 2
      have widthSq : width+1 ≤ (width+1)^2 := Nat.le_self_pow (by decide) _
      dsimp only [cost]
      omega
  have bound := calcCost spans ordered positive
  have len := expand_length tail spans ordered
  have cub := Nat.mul_le_mul_left (45*(width+1)^2) (Nat.add_le_add_right (Nat.sub_le width pos) 1)
  have mono := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right width tail.length) 1) 3
  have size : width+tail.length+1 ≤ (width+tail.length+1)^3 := Nat.le_self_pow (by decide) _
  rw [show 45*(width+1)^2*(width+1)=45*(width+1)^3 from by ring] at cub
  omega

end RoutingISA.SparseExterior.Private

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorNativeFields
section
/-! # Genuine gap and live-field emissions of the sparse exterior writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM CellPacketEncode RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Compose two physical writes while retaining their exact memory images
and the instruction trace of the first pass. -/
theorem append_run {a b : Code} {s : Bank w} {m : Memory w} {d f : ℕ} {bs cs : List Bool}
    (first : BoundedRun pub mac a s m d (Output (.ofWords s m) bs))
    (rest : ∀ t mt es, Runs pub mac a s m es t mt → Output (.ofWords s m) bs (.ofWords t mt) →
      BoundedRun pub mac b t mt f (Output (.ofWords t mt) cs)) :
    BoundedRun pub mac (.seq a b) s m (d+f) (Output (.ofWords s m) (bs++cs)) := by
  obtain ⟨es,t,mt,r,hr,eff⟩ := first
  obtain ⟨fs,z,mz,g,hg,out⟩ := rest t mt es r eff
  exact ⟨_,z,mz,r.seq g,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hr hg),eff.append out⟩

/-- Physical preservation of the constants consumed by all field encoders. -/
theorem keeps_constants {c : Code} {s m t mt es} (r : Runs pub mac c s m es t mt)
    (h₀ : c.keeps 0=true) (h₁ : c.keeps 1=true) (h₂ : c.keeps 18=true)
    (h : Constants (readings s)) : Constants (readings t) :=
  ⟨(congrArg Fin.val (r.keepsReg h₀)).trans h.1,(congrArg Fin.val (r.keepsReg h₁)).trans h.2.1,
    (congrArg Fin.val (r.keepsReg h₂)).trans h.2.2⟩

/-- Write one list marker directly to shared memory. -/
theorem marker_run (v : Reg) (b : Bool) (s : Bank w) (m : Memory w) (const : Constants (readings s))
    (sep : v ≠ 20) (val : readings s v = b.toNat) (room : readings s 20+1<2^w) :
    BoundedRun pub mac (emit false v) s m 4 (Output (.ofWords s m) [b]) :=
  (emit_run false s m v sep b val const room).mono le_rfl fun _ h => ⟨h.cursor,h.mem⟩

/-- Encode an arbitrary fitting gap in time linear in its binary width. -/
theorem gap_run (s : Bank w) (m : Memory w) (a : ℕ) (const : Constants (readings s))
    (reg : readings s 16=a) (room : readings s 20+(codeWord a.bits).length<2^w) :
    BoundedRun pub mac gap s m (11*a.bits.length+3) (Output (.ofWords s m) (codeWord a.bits)) := by
  rw [codeWord_pair] at room ⊢
  simp only [List.length_append,List.length_singleton] at room
  have core := inner_run (pub:=pub) (macros:=mac) false a s m const reg
    (by change readings s 20+(pairWord a.bits).length<2^w; omega)
  apply (append_run (first := core.mono le_rfl fun z h => (⟨h.2.1,h.2.2⟩ : Output _ (pairWord a.bits) z))
    (f:=2) ?_).mono (by omega) fun _ h => h
  intro t mt es r eff
  have cursor : readings t 20=readings s 20+(pairWord a.bits).length := eff.cursor
  exact (CellPacketCopy.appendOne_run t mt (keeps_constants r (by decide) (by decide) (by decide) const)
    (by omega)).mono le_rfl fun _ h => ⟨h.cursor,h.mem⟩

/-- Read every true live bit once, quoting its value, then emit the delimiter. -/
theorem value_run (s : Bank w) (m : Memory w) (bs : List Bool) (const : Constants (readings s))
    (stop : readings s 15=readings s 14+bs.length) (input : CompactWrite.Source m (readings s 14) bs)
    (apart : CompactWrite.Disjoint (readings s 14) bs.length (readings s 20) (codeWord bs).length)
    (room : readings s 20+(codeWord bs).length<2^w) :
    BoundedRun pub mac value s m (7*bs.length+3) (Output (.ofWords s m) (codeWord bs)) := by
  rw [codeWord_pair] at apart room ⊢
  simp only [List.length_append,List.length_singleton] at apart room
  have core := CellPacketCopy.copy_run (pub:=pub) (macros:=mac) true s m bs const stop
    (fun i => input i i.isLt) (split_apart apart).1
    (by change readings s 20+(pairWord bs).length<2^w; omega)
  apply (append_run (first := core.mono le_rfl fun z h => (⟨h.2.2.1,h.2.2.2⟩ : Output _ (pairWord bs) z))
    (f:=2) ?_).mono (by omega) fun _ h => h
  intro t mt es r eff
  have cursor : readings t 20=readings s 20+(pairWord bs).length := eff.cursor
  exact (CellPacketCopy.appendOne_run t mt (keeps_constants r (by decide) (by decide) (by decide) const)
    (by omega)).mono le_rfl fun _ h => ⟨h.cursor,h.mem⟩

/-- An arbitrary disjoint raw source retains its bits after an encoded prefix. -/
theorem Output.source {s t : Bank w} {m mt : Memory w} {bs cs : List Bool}
    (effect : Output (.ofWords s m) bs (.ofWords t mt)) {addr : ℕ}
    (apart : CompactWrite.Disjoint addr cs.length (readings s 20) bs.length)
    (input : CompactWrite.Source m addr cs) : CompactWrite.Source mt addr cs := by
  intro i hi
  exact (effect.unchanged apart hi).trans (input i hi)

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorNativeSpan
section
/-! # The native reads and writes for one live sparse exterior interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM CellPacketEncode RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- A list marker and canonical binary gap precede an arbitrary next output
field. The caller has both the real prefix execution and its bit image. -/
theorem prefix_then {next : Code} {suffix : List Bool} {f : ℕ} (s : Bank w) (m : Memory w)
    (v : Reg) (b : Bool) (a : ℕ) (const : Constants (readings s)) (distinct : v ≠ 20)
    (bit : readings s v=b.toNat) (count : readings s 16=a)
    (room : readings s 20+1+(codeWord a.bits).length<2^w)
    (more : ∀ t mt es, Runs pub mac (.seq (emit false v) gap) s m es t mt →
      Output (.ofWords s m) ([b]++codeWord a.bits) (.ofWords t mt) →
      BoundedRun pub mac next t mt f (Output (.ofWords t mt) suffix)) :
    BoundedRun pub mac (.seq (emit false v) (.seq gap next)) s m (4+(11*a.bits.length+3+f))
      (Output (.ofWords s m) (b::(codeWord a.bits++suffix))) := by
  obtain ⟨es,t,mt,r,hr,first⟩ := marker_run (pub:=pub) (mac:=mac) v b s m const distinct bit (by omega)
  have cursor : readings t 20=readings s 20+1 := first.cursor
  obtain ⟨fs,z,mz,g,hg,second⟩ := gap_run (pub:=pub) (mac:=mac) t mt a
    (keeps_constants r (by rfl) (by rfl) (by rfl) const)
    ((congrArg Fin.val (r.keepsReg (by rfl : (emit false v).keeps 16=true))).trans count) (by omega)
  obtain ⟨gs,u,mu,q,hq,third⟩ := more z mz _ (r.seq g) (first.append second)
  refine ⟨_,_,_,r.seq (g.seq q),?_,first.append (second.append third)⟩
  rw [show traceCost (es++(fs++gs))=traceCost es+traceCost (fs++gs) from VPVNP.RAMBuckets.cost_append ..,
    show traceCost (fs++gs)=traceCost fs+traceCost gs from VPVNP.RAMBuckets.cost_append ..]
  omega

/-- All three addresses and their values are the true physical descriptor. -/
structure Row {w : ℕ} (m : Memory w) (atWord : ℕ) (s : Span) : Prop where
  logical : readings m atWord=s.start
  physical : readings m (atWord+1)=s.source
  length : readings m (atWord+2)=s.bits.length

/-- Native execution for one complete span. The descriptor cursor advances
three words and the logical cursor advances directly to the end of the live
bits. The trace bound depends on the binary width of the gap. -/
theorem span_run (s : Bank w) (m : Memory w) (r : Span) (p pos : ℕ)
    (const : Constants (readings s)) (atRow : readings s 21=p) (logical : readings s 26=pos)
    (row : Row m p r) (ordered : pos ≤ r.start)
    (input : r.Reads m)
    (tableFit : p+3<2^w) (srcFit : r.source+r.bits.length<2^w) (logicalFit : r.stop<2^w)
    (apart : CompactWrite.Disjoint r.source r.bits.length (readings s 20)
      (1+(codeWord (r.start-pos).bits).length+(codeWord r.bits).length))
    (dstFit : readings s 20+1+(codeWord (r.start-pos).bits).length+(codeWord r.bits).length<2^w) :
    BoundedRun pub mac span s m (19+11*(r.start-pos).bits.length+7*r.bits.length) (fun z =>
      z.reg 21=p+3 ∧ z.reg 26=r.stop ∧
      Output (.ofWords s m) (true::(codeWord (r.start-pos).bits++codeWord r.bits)) z) := by
  have fit : loadSpan.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config:={decide:=true}) [loadSpan,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,
      addressOpFits,const.2.1,atRow,logical,row.logical,row.physical,Nat.add_assoc,row.length]
    change r.start+r.bits.length<2^w at logicalFit
    omega
  obtain ⟨es,t,q,hq,eq⟩ := loadSpan.runReadOnly pub mac m s fit
  have regs : readings t 14=r.source ∧ readings t 15=r.source+r.bits.length ∧
      readings t 16=r.start-pos ∧ readings t 21=p+3 ∧ readings t 26=r.stop := by
    simp (config:={decide:=true}) [eq,loadSpan,Code.block,Code.evalNat,addressOp,const.2.1,
      atRow,logical,row.logical,row.physical,Nat.add_assoc,row.length,Span.stop]
  obtain ⟨src,past,num,ptr,logical'⟩ := regs
  have constants := keeps_constants q (by decide) (by decide) (by decide) const
  have dst : readings t 20=readings s 20 := congrArg Fin.val (q.keepsReg (by decide))
  have pref := prefix_then (pub:=pub) (mac:=mac) (next:=value) (suffix:=codeWord r.bits)
    (f:=7*r.bits.length+3) t m 1 true (r.start-pos) constants (by decide) constants.2.1 num
    (by omega) (fun u mu fs qr eff => by
      have offset : readings u 20=readings t 20+(1+(codeWord (r.start-pos).bits).length) := by
        simpa [NatState.ofWords,Nat.add_comm 1] using eff.cursor
      have source : readings u 14=r.source := (congrArg Fin.val (qr.keepsReg (by decide))).trans src
      have last : readings u 15=r.source+r.bits.length := (congrArg Fin.val (qr.keepsReg (by decide))).trans past
      have disj := split_apart apart
      apply value_run u mu r.bits (keeps_constants qr (by decide) (by decide) (by decide) constants)
        (by omega)
      · rw [source]
        apply eff.source _ input
        simpa [dst,Nat.add_comm 1] using disj.1
      · simpa [source,offset,dst] using disj.2
      · omega)
  obtain ⟨fs,u,mu,g,hg,effect⟩ := pref
  refine ⟨_,u,mu,q.seq g,?_,(congrArg Fin.val (g.keepsReg (by decide))).trans ptr,
    (congrArg Fin.val (g.keepsReg (by decide))).trans logical',?_⟩
  · change traceCost es ≤ 9 at hq
    rw [show traceCost (es++fs)=traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · exact ⟨effect.cursor.trans (congrArg (·+_) dst),effect.memory.trans (congrArg (fun d => putDigits _ d _) dst)⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorNativeTail
section
/-! # The terminal zero run and the unquoted private report suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM CellPacketEncode RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The raw report tail is read at its actual address, after encoding the
last omitted run in a number of instructions linear in its binary size. -/
theorem finish_run (s : Bank w) (m : Memory w) (width pos tailBase : ℕ) (tail : List Bool)
    (const : Constants (readings s)) (hWidth : readings s 23=width) (hPos : readings s 26=pos)
    (hBase : readings s 24=tailBase) (hLen : readings s 25=tail.length)
    (ordered : pos ≤ width) (tailFit : tailBase+tail.length<2^w)
    (input : CompactWrite.Source m tailBase tail)
    (apart : CompactWrite.Disjoint tailBase tail.length (readings s 20)
      (1+(codeWord (width-pos).bits).length+tail.length))
    (dstFit : readings s 20+1+(codeWord (width-pos).bits).length+tail.length<2^w) :
    BoundedRun pub mac finish s m (11+11*(width-pos).bits.length+7*tail.length)
      (Output (.ofWords s m) (encode width tail pos [])) := by
  have fit : loadTail.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config:={decide:=true}) [loadTail,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,
      hBase,hLen,hWidth,hPos,tailFit,ordered]
  obtain ⟨es,t,q,hq,eq⟩ := loadTail.runReadOnly pub mac m s fit
  have regs : readings t 14=tailBase ∧ readings t 15=tailBase+tail.length ∧ readings t 16=width-pos := by
    simp (config:={decide:=true}) [eq,loadTail,Code.block,Code.evalNat,addressOp,hBase,hLen,hWidth,hPos]
  obtain ⟨src,past,num⟩ := regs
  have constants := keeps_constants q (by decide) (by decide) (by decide) const
  have dst : readings t 20=readings s 20 := congrArg Fin.val (q.keepsReg (by decide))
  have pref := prefix_then (pub:=pub) (mac:=mac) (next:=CellPacketCopy.copy false) (suffix:=tail)
    (f:=7*tail.length+1) t m 0 false (width-pos) constants (by decide) constants.1 num
    (by omega) (fun u mu fs qr eff => by
      have offset : readings u 20=readings t 20+(1+(codeWord (width-pos).bits).length) := by
        simpa [NatState.ofWords,Nat.add_comm 1] using eff.cursor
      have source : readings u 14=tailBase := (congrArg Fin.val (qr.keepsReg (by decide))).trans src
      have last : readings u 15=tailBase+tail.length := (congrArg Fin.val (qr.keepsReg (by decide))).trans past
      have disj := split_apart apart
      have bits := eff.source (by simpa [dst,Nat.add_comm 1] using disj.1) input
      apply (CellPacketCopy.copy_run (pub:=pub) (macros:=mac) false u mu tail
        (keeps_constants qr (by decide) (by decide) (by decide) constants) (by omega)
        (fun i => by rw [source]; exact bits i i.isLt) ?_ ?_).mono le_rfl
        (fun z h => ⟨h.2.2.1,h.2.2.2⟩)
      · change CompactWrite.Disjoint (readings u 14) tail.length (readings u 20) tail.length
        simpa [source,offset,dst] using disj.2
      · change readings u 20+tail.length<2^w
        omega)
  obtain ⟨fs,u,mu,g,hg,effect⟩ := pref
  refine ⟨_,u,mu,q.seq g,?_,?_⟩
  · change traceCost es ≤ 3 at hq
    rw [show traceCost (es++fs)=traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · exact ⟨effect.cursor.trans (congrArg (·+_) dst),effect.memory.trans (congrArg (fun d => putDigits _ d _) dst)⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorNativeLayout
section
/-! # Physical descriptor and source invariants for the exterior pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM RationalHitting.StackLanguage

/-- True initial source rows and bits, checked at their absolute addresses. -/
structure Stored {w : ℕ} (m : Memory w) (table tailBase : ℕ) (ss : List Span) (tail : List Bool) : Prop where
  rows : ∀ i : Fin ss.length, Row m (table+3*i.val) ss[i]
  sources : ∀ r ∈ ss, r.Reads m
  reports : CompactWrite.Source m tailBase tail

/-- All real source addresses and exclusive output cursors fit. Each input
interval is disjoint from the complete compact destination. -/
structure Room (w table tailBase dst outLen : ℕ) (ss : List Span) (tail : List Bool) : Prop where
  tableFits : table+3*ss.length<2^w
  sourcesFit : ∀ r ∈ ss, r.source+r.bits.length<2^w
  reportFits : tailBase+tail.length<2^w
  outputFits : dst+outLen<2^w
  tableApart : CompactWrite.Disjoint table (3*ss.length) dst outLen
  sourcesApart : ∀ r ∈ ss, CompactWrite.Disjoint r.source r.bits.length dst outLen
  reportApart : CompactWrite.Disjoint tailBase tail.length dst outLen

/-- The serialized contribution of one interval before the remaining list. -/
def recordBits (pos : ℕ) (r : Span) : List Bool :=
  true :: (codeWord (r.start-pos).bits ++ codeWord r.bits)

theorem record_length (pos : ℕ) (r : Span) :
    (recordBits pos r).length=1+(codeWord (r.start-pos).bits).length+(codeWord r.bits).length := by
  simp only [recordBits,List.length_cons,List.length_append]; omega

theorem encode_cons (width pos : ℕ) (tail : List Bool) (r : Span) (ss : List Span) :
    encode width tail pos (r::ss)=recordBits pos r++encode width tail r.stop ss := by
  simp only [encode,recordBits,List.cons_append,List.append_assoc]

/-- Removing the first descriptor and its serialized prefix preserves all address bounds. -/
theorem Room.next {w table tb dst k l : ℕ} {r : Span} {ss : List Span} {tail : List Bool}
    (room : Room w table tb dst (k+l) (r::ss) tail) : Room w (table+3) tb (dst+k) l ss tail := by
  have ht := room.tableFits
  simp only [List.length_cons,Nat.mul_succ] at ht
  refine ⟨by omega,fun x hx => room.sourcesFit x (.tail _ hx),room.reportFits,?_,?_,
    fun x hx => (split_apart (room.sourcesApart x (.tail _ hx))).2,(split_apart room.reportApart).2⟩
  · have := room.outputFits
    omega
  · have sep := (split_apart room.tableApart).2
    simp only [List.length_cons,Nat.mul_succ,CompactWrite.Disjoint] at sep ⊢
    omega

theorem Output.unchanged_at {u z : NatState} {bs : List Bool} (effect : Output u bs z)
    {a n j : ℕ} (apart : CompactWrite.Disjoint a n (u.reg 20) bs.length) (lo : a ≤ j) (hi : j<a+n) :
    z.mem j=u.mem j := by
  rw [effect.memory,CellPacketEncode.putDigits_outside _ _ _ _ (by rcases apart with h | h <;> omega)]

/-- Every remaining triple, its original live source, and the raw suffix
survive the exact physical prefix writes. -/
theorem Stored.next {w table tb k : ℕ} {s t : Bank w} {m mt : Memory w} {r : Span} {ss : List Span}
    {tail prefixBits : List Bool} (stored : Stored m table tb (r::ss) tail)
    (room : Room w table tb (readings s 20) (prefixBits.length+k) (r::ss) tail)
    (effect : Output (.ofWords s m) prefixBits (.ofWords t mt)) : Stored mt (table+3) tb ss tail := by
  refine ⟨?_,fun x hx => effect.source (split_apart (room.sourcesApart x (.tail _ hx))).1
    (stored.sources x (.tail _ hx)),effect.source (split_apart room.reportApart).1 stored.reports⟩
  intro i
  have head : Row m (table+3+3*i.val) ss[i] := by
    simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm 3] using stored.rows i.succ
  have saved (j : ℕ) (hj : j<3) : readings mt (table+3+3*i.val+j)=readings m (table+3+3*i.val+j) := by
    apply effect.unchanged_at (split_apart room.tableApart).1
    · omega
    · have bound := i.isLt
      simp only [List.length_cons,Nat.mul_succ]
      omega
  exact ⟨(saved 0 (by decide)).trans head.logical,(saved 1 (by decide)).trans head.physical,
    (saved 2 (by decide)).trans head.length⟩

/-- The exclusive end of every ordered prefix stays in the declared logical bank. -/
theorem ordered_bound {width pos : ℕ} {ss : List Span} (ordered : Ordered width pos ss) : pos ≤ width := by
  induction ss generalizing pos with
  | nil => exact ordered
  | cons r rs ih => exact ordered.1.trans ((Nat.le_add_right ..).trans (ih ordered.2))

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorNativeRun
section
/-! # Complete execution of the sparse exterior writer on a real cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM CellPacketEncode RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Cost for the loop and its terminal case. No term is proportional to the
logical width of an omitted interval. -/
def ticks (w : ℕ) (ss : List Span) (tail : List Bool) :=
  (20+11*w)*(ss.length+1)+7*(ss.map fun r => r.bits.length).sum+7*tail.length

private theorem scan_run (s : Bank w) (m : Memory w) (table width pos tb : ℕ) (ss : List Span) (tail : List Bool)
    (const : Constants (readings s)) (ptr : readings s 21=table) (past : readings s 22=table+3*ss.length)
    (logical : readings s 26=pos) (dense : readings s 23=width)
    (base : readings s 24=tb) (len : readings s 25=tail.length) (ordered : Ordered width pos ss)
    (stored : Stored m table tb ss tail)
    (room : Room w table tb (readings s 20) (encode width tail pos ss).length ss tail) :
    BoundedRun pub mac (.seq (.whileLt 21 22 span) finish) s m (ticks w ss tail)
      (Output (.ofWords s m) (encode width tail pos ss)) := by
  have bound : width<2^w := dense ▸ (s 23).isLt
  induction ss generalizing s m table pos with
  | nil =>
    have sep : CompactWrite.Disjoint tb tail.length (readings s 20)
        (1+(codeWord (width-pos).bits).length+tail.length) := by
      simpa [encode,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using room.reportApart
    have fit := room.outputFits
    simp only [encode,List.length_cons,List.length_append] at fit
    obtain ⟨es,t,mt,g,hg,effect⟩ := finish_run (pub:=pub) (mac:=mac) s m width pos tb tail
      const dense logical base len ordered room.reportFits stored.reports sep (by omega)
    have guard : ¬s 21 < s 22 := by change ¬readings s 21 < readings s 22; simp [ptr,past]
    refine ⟨_,t,mt,(Runs.whileDone guard).seq g,?_,effect⟩
    change 1+traceCost es ≤ ticks w [] tail
    have bits : (width-pos).bits.length ≤ w := Nat.size_eq_bits_len _ ▸
      Nat.size_le.mpr ((Nat.sub_le width pos).trans_lt bound)
    simp only [ticks,List.length_nil,Nat.zero_add,Nat.mul_one,List.map_nil,List.sum_nil,Nat.mul_zero,Nat.add_zero]
    omega
  | cons r rs ih =>
    let first := recordBits pos r
    let rest := encode width tail r.stop rs
    have split : encode width tail pos (r::rs)=first++rest := encode_cons ..
    rw [split,List.length_append] at room
    have tab := room.tableFits
    have source := stored.sources r List.mem_cons_self
    have after := ordered_bound ordered.2
    have row : Row m table r := by simpa using stored.rows ⟨0,by simp⟩
    have sep := (split_apart (room.sourcesApart r List.mem_cons_self)).1
    have fit := room.outputFits
    have hfirst : first.length=1+(codeWord (r.start-pos).bits).length+(codeWord r.bits).length := record_length ..
    rw [hfirst] at sep fit
    simp only [List.length_cons,Nat.mul_succ] at tab past
    obtain ⟨es,t,mt,g,hg,pointer,position,effect⟩ := span_run (pub:=pub) (mac:=mac) s m r table pos
      const ptr logical row ordered.1 source (by omega) (room.sourcesFit r List.mem_cons_self)
      (after.trans_lt bound) sep (by omega)
    have output : Output (.ofWords s m) first (.ofWords t mt) := effect
    have cursor : readings t 20=readings s 20+first.length := output.cursor
    have carry (j : Reg) (hj : span.keeps j=true) : readings t j=readings s j := congrArg Fin.val (g.keepsReg hj)
    have room' : Room w (table+3) tb (readings t 20) rest.length rs tail := cursor ▸ room.next
    have past' : readings t 22=table+3+3*rs.length := by rw [carry 22 (by decide),past]; omega
    obtain ⟨fs,u,mu,remaining,hr,more⟩ := ih t mt (table+3) r.stop
      (keeps_constants g (by decide) (by decide) (by decide) const) pointer past' position
      ((carry 23 (by decide)).trans dense) ((carry 24 (by decide)).trans base)
      ((carry 25 (by decide)).trans len) ordered.2 (stored.next room output) room'
    have bits : (r.start-pos).bits.length ≤ w := Nat.size_eq_bits_len _ ▸ Nat.size_le.mpr
      ((Nat.sub_le ..).trans_lt ((Nat.le_add_right r.start r.bits.length).trans_lt (after.trans_lt bound)))
    have guard : s 21<s 22 := show readings s 21<readings s 22 by omega
    cases remaining with
    | atom hc _ _ => contradiction
    | @seq _ _ _ _ vs _ _ ws _ _ before last =>
      refine ⟨_,_,_,(Runs.whileStep guard g before).seq last,?_,split ▸ output.append more⟩
      rw [show traceCost (_++ws)=traceCost _+traceCost ws from VPVNP.RAMBuckets.cost_append ..]
      change 1+traceCost (es++vs)+traceCost ws ≤ _
      rw [show traceCost (es++vs)=traceCost es+traceCost vs from VPVNP.RAMBuckets.cost_append ..]
      rw [show traceCost (vs++ws)=traceCost vs+traceCost ws from VPVNP.RAMBuckets.cost_append ..] at hr
      simp only [ticks,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ,Nat.mul_add] at hr ⊢
      omega

/-- The full program reads the actual sorted three-word table, serializes only
its live bits, and appends the raw report suffix. The output cursor is exactly
the exclusive end of the encoded exterior. -/
theorem write_run (s : Bank w) (m : Memory w) (table width tb : ℕ) (ss : List Span) (tail : List Bool)
    (wide : 2<2^w) (ptr : readings s 21=table) (past : readings s 22=table+3*ss.length)
    (dense : readings s 23=width) (base : readings s 24=tb) (len : readings s 25=tail.length)
    (ordered : Ordered width 0 ss) (stored : Stored m table tb ss tail)
    (room : Room w table tb (readings s 20) (encode width tail 0 ss).length ss tail) :
    BoundedRun pub mac write s m (4+ticks w ss tail)
      (Output (.ofWords s m) (encode width tail 0 ss)) := by
  have safe : initRegs.safeReadOnly w (readings pub) (readings m) (readings s) := by
    change (0 < 2^w ∧ 1 < 2^w ∧ 2 < 2^w ∧ 0 < 2^w)
    omega
  obtain ⟨es,t,g,hg,regs⟩ := initRegs.runReadOnly pub mac m s safe
  have carry (j : Reg) (hj : initRegs.keeps j=true) : readings t j=readings s j := congrArg Fin.val (g.keepsReg hj)
  have state : Constants (readings t) ∧ readings t 26=0 := by
    simp (config:={decide:=true}) [Constants,regs,initRegs,Code.block,Code.evalNat]
  have dst := carry 20 (by decide)
  obtain ⟨fs,z,mz,q,hq,out⟩ := scan_run (pub:=pub) (mac:=mac) t m table width 0 tb ss tail state.1
    ((carry 21 (by decide)).trans ptr) ((carry 22 (by decide)).trans past) state.2
    ((carry 23 (by decide)).trans dense) ((carry 24 (by decide)).trans base)
    ((carry 25 (by decide)).trans len) ordered stored (dst ▸ room)
  exact ⟨_,z,mz,g.seq q,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hg hq),
    ⟨out.cursor.trans (congrArg (·+_) dst),out.memory.trans (congrArg (fun d => putDigits _ d _) dst)⟩⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketCopyHeaderLoop
section
/-! # Reading a little-endian length field on the physical team machine

The descending source cursor addresses the most significant unread digit. The
accumulator at that cursor is the length divided by the corresponding power of two.
Thus every intermediate integer is at most the final payload length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketCopy

open VPVNP.BurstRAM CellPacketEncode

/-- One backwards step reads the next bit and appends it to the accumulator. -/
def headerStep : Code := .block [.binary .sub 21 21 1, .load 16 21,
  .binary .add 22 22 22, .binary .add 22 22 16]

/-- A length scan writes only the data temporary, backwards cursor and accumulator. -/
def HeaderFixed (s t : Reg → ℕ) : Prop := ∀ j, j ≠ 16 → j ≠ 21 → j ≠ 22 → t j = s j

private theorem next_digit (n k : ℕ) :
    n / 2^(k+1) + n / 2^(k+1) + (n.testBit k).toNat = n / 2^k := by
  have bit : (n.testBit k).toNat = n / 2^k % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : n / 2^k % 2 = 1 <;> simp [h]
    omega
  rw [bit, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem headerStep_run (s : Bank w) (m : Memory w) (n k : ℕ)
    (c : readings s 1 = 1) (cursor : readings s 21 = readings s 14 + (k+1))
    (acc : readings s 22 = n / 2^(k+1))
    (source : readings m (readings s 14 + k) = (n.testBit k).toNat) (fit : n < 2^w) :
    BoundedRun pub macros headerStep s m 4 (fun z => HeaderFixed (readings s) z.reg ∧
      z.reg 21 = readings s 14 + k ∧ z.reg 22 = n / 2^k ∧ z.mem = readings m) := by
  have cur : readings s 21 - readings s 1 = readings s 14 + k := by omega
  have subfit : readings s 1 ≤ readings s 21 := by omega
  have add := next_digit n k
  have small := (Nat.div_le_self n (2^k)).trans_lt fit
  have safe : headerStep.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [headerStep, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, NatState.ofWords,
      cur, subfit, acc, source, add, small]
    omega
  apply (headerStep.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨fun j h16 h21 h22 => ?_, ?_, ?_, rfl⟩ <;>
    simp (config := {decide := true}) [headerStep, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, addressOp, *]

/-- Starting at offset `k` with the upper digits already read, the loop loads precisely
those `k` remaining digits and returns the full length without modifying memory. -/
theorem headerLoop_run (s : Bank w) (m : Memory w) (n k : ℕ)
    (one : readings s 1 = 1) (cursor : readings s 21 = readings s 14 + k)
    (acc : readings s 22 = n / 2^k) (fit : n < 2^w)
    (source : ∀ i : Fin k, readings m (readings s 14 + i.val) = (n.testBit i.val).toNat) :
    BoundedRun pub macros (.whileLt 14 21 headerStep) s m (5*k+1) (fun z =>
      HeaderFixed (readings s) z.reg ∧ z.reg 22 = n ∧ z.mem = readings m) := by
  induction k generalizing s m with
  | zero =>
    have same : readings s 21 = readings s 14 := by simpa using cursor
    apply loop_done (show ¬ s 14 < s 21 from not_lt_of_ge same.le)
    exact ⟨fun _ _ _ _ => rfl, by simpa [NatState.ofWords] using acc, rfl⟩
  | succ k ih =>
    obtain ⟨es,t,mt,body,cost,regs,cur,acc',hm⟩ := headerStep_run (pub := pub) (macros := macros)
      s m n k one cursor acc (source ⟨k, by omega⟩) fit
    have hs : readings t 14 = readings s 14 := regs 14 (by decide) (by decide) (by decide)
    change readings t 21 = readings s 14 + k at cur
    change readings mt = readings m at hm
    obtain ⟨fs,z,mz,loop,cost',regs',total,mem⟩ := ih t mt
      ((regs 1 (by decide) (by decide) (by decide)).trans one) (by rw [hs,cur]) acc'
      (fun i => by rw [hm,hs]; exact source i.castSucc)
    refine ⟨_,z,mz,.whileStep (show readings s 14 < readings s 21 by omega) body loop, ?_,
      fun j a b c => (regs' j a b c).trans (regs j a b c), total, mem.trans hm⟩
    change 1 + traceCost (es ++ fs) ≤ _
    rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega

end RoutingISA.CellPacketCopy

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketCopyHeader
section
/-! # Native opaque-payload header decoder

The two output registers delimit precisely the payload whose length was encoded
in the preceding field. They can be passed directly to the bit-slice copier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketCopy

open VPVNP.BurstRAM CellPacketEncode

def headerInit : Code := .seq (.copy 21 15) (.copy 22 0)
def headerFinish : Code := .seq (.copy 14 15) (.binary .add 15 15 22)

/-- Parse a little-endian length field and replace its address pair by the payload address pair. -/
def header : Code := .seq headerInit (.seq (.whileLt 14 21 headerStep) headerFinish)

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Every address in the header is a physical Boolean-valued word. With the exclusive
payload end fitting the bank width, this fragment reads the length and installs both
payload cursors. It leaves the destination, protected frame registers and memory intact. -/
theorem headerRun (s : Bank w) (m : Memory w) (H n : ℕ) (c : Constants (readings s))
    (stop : readings s 15 = readings s 14 + H)
    (source : ∀ i : Fin H, readings m (readings s 14 + i.val) = (n.testBit i.val).toNat)
    (fitsHeader : n < 2^H) (fit : readings s 15 + n < 2^w) :
    BoundedRun pub macros header s m (10*H+6) (fun z =>
      (∀ j, j ≠ 14 → j ≠ 15 → j ≠ 16 → j ≠ 21 → j ≠ 22 → z.reg j = readings s j) ∧
      z.reg 14 = readings s 15 ∧ z.reg 15 = readings s 15 + n ∧ z.mem = readings m) := by
  obtain ⟨es,t,mt,init,cost,he⟩ := headerInit.runFixed pub macros s m ⟨trivial,trivial⟩
  have ht := congrArg NatState.reg he
  have hm := congrArg NatState.mem he
  change readings mt = readings m at hm
  have fixed (j : Reg) (a : j ≠ 21) (b : j ≠ 22) : readings t j = readings s j := by
    simpa [headerInit, Code.fixedEval, Code.evalNat, NatState.ofWords, a,b] using congrFun ht j
  have hsrc := fixed 14 (by decide) (by decide)
  have h21 : readings t 21 = readings s 15 := by
    simpa (config := {decide := true}) [headerInit, Code.fixedEval, Code.evalNat, NatState.ofWords] using congrFun ht 21
  have h22 : readings t 22 = 0 := by
    simpa (config := {decide := true}) [headerInit, Code.fixedEval, Code.evalNat, NatState.ofWords, c.1] using congrFun ht 22
  obtain ⟨fs,u,mu,loop,cost',regs,hu,mem⟩ := headerLoop_run (pub := pub) (macros := macros) t mt n H
    ((fixed 1 (by decide) (by decide)).trans c.2.1) (by rw [hsrc,h21,stop])
    (by rw [Nat.div_eq_of_lt fitsHeader,h22]) (by omega)
    (fun i => by rw [hm,hsrc]; exact source i)
  change readings u 22 = n at hu
  have hu15 : readings u 15 = readings s 15 := (regs 15 (by decide) (by decide) (by decide)).trans
    (fixed 15 (by decide) (by decide))
  have safe : headerFinish.fixedSafe w (readings pub) (.ofWords u mu) := by
    simpa (config := {decide := true}) [headerFinish, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly,
      Code.evalNat, addressOpFits, NatState.ofWords, hu15,hu] using fit
  obtain ⟨gs,z,mz,finish,cost'',hz⟩ := headerFinish.runFixed pub macros u mu safe
  have rz := congrArg NatState.reg hz
  refine ⟨_,z,mz,init.seq (loop.seq finish), ?_, fun j a b d e f => ?_, ?_, ?_, ?_⟩
  · rw [show traceCost (es ++ (fs ++ gs)) = traceCost es + traceCost (fs ++ gs) from VPVNP.RAMBuckets.cost_append ..,
      show traceCost (fs ++ gs) = traceCost fs + traceCost gs from VPVNP.RAMBuckets.cost_append ..]
    change traceCost es ≤ 2 at cost
    change traceCost gs ≤ 2 at cost''
    omega
  · have r : readings z j = readings u j := by
      simpa [headerFinish, Code.fixedEval, Code.evalNat, NatState.ofWords, a,b] using congrFun rz j
    exact (r.trans (regs j d e f)).trans (fixed j e f)
  · simpa (config := {decide := true}) [headerFinish, Code.fixedEval, Code.evalNat,
      NatState.ofWords, hu15] using congrFun rz 14
  · simpa (config := {decide := true}) [headerFinish, Code.fixedEval, Code.evalNat,
      NatState.ofWords, addressOp, hu15,hu] using congrFun rz 15
  · exact (congrArg NatState.mem hz).trans (mem.trans hm)

end RoutingISA.CellPacketCopy

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketLoad
section
/-! # Native reading of a three-word sparse cell descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

/-- The table opcode distinguishing natural-word and opaque-site ranges. -/
def Chunk.kind : Chunk → ℕ | .words .. => 0 | .box .. => 1

/-- Physical base of this range in the team memory. -/
def Chunk.base : Chunk → ℕ | .words a _ | .box a _ _ => a

/-- The public count field denotes words or length-header bits. -/
def Chunk.count : Chunk → ℕ | .words _ xs => xs.length | .box _ h _ => h

/-- The scalar descriptor's exclusive input end is within the declared total input extent. -/
theorem Chunk.count_end_le (c : Chunk) : c.base+c.count ≤ c.endSource := by
  cases c <;> simp [Chunk.base, Chunk.count, Chunk.endSource]

/-- The packet loop retains the stop register, external input range, scratch and burst bases,
and the fixed arithmetic constants. Register 2 is the advancing directory cursor. -/
def Persistent (a b : Reg → ℕ) : Prop :=
  ∀ i : Reg, (i.val ≤ 9 ∧ i ≠ 2) ∨ i = 18 → b i = a i

theorem Persistent.trans {a b c : Reg → ℕ} (f : Persistent a b) (g : Persistent b c) :
    Persistent a c := fun i hi => (g i hi).trans (f i hi)

/-- The integer zero, one and two are invariant under a persistent-register update. -/
theorem Persistent.constants {a b : Reg → ℕ} (h : Persistent a b) (hc : Constants a) : Constants b :=
  ⟨(h 0 (by decide)).trans hc.1, (h 1 (by decide)).trans hc.2.1, (h 18 (by decide)).trans hc.2.2⟩

/-- The word and bit emitters retain all persistent packet controls. -/
theorem persistent_of_fixed {a b : Reg → ℕ} (h : Fixed a b) : Persistent a b := by
  intro i hi
  have small : i.val ≤ 9 ∨ i = 18 := hi.imp And.left id
  apply h <;> intro he <;> subst i <;> norm_num at small

/-- Read kind, source and length from consecutive table cells. The source end in register
15 is computed from the count; for a private box this is the end of the length header. -/
def loadChunk : Code := .block [
  .load 10 2, .binary .add 2 2 1, .load 14 2, .binary .add 2 2 1,
  .load 15 2, .binary .add 2 2 1, .binary .add 15 14 15]

/-- Execute the descriptor reads with the actual initialized shared memory and preserve
the packet writer's destination cursor. -/
theorem loadChunk_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (c : Chunk) (a : ℕ) (hs : readings s 2 = a)
    (const : Constants (readings s)) (row : WordsAt (readings m) a c.descriptor)
    (hdesc : a+3 < 2^w) (hsrc : c.endSource < 2^w) :
    BoundedRun pub macros loadChunk s m 7 (fun z =>
      Persistent (readings s) z.reg ∧ z.reg 2 = a+3 ∧ z.reg 10 = c.kind ∧
      z.reg 14 = c.base ∧ z.reg 15 = c.base+c.count ∧ z.reg 20 = readings s 20 ∧ z.mem = readings m) := by
  have len : c.descriptor.length = 3 := by cases c <;> rfl
  have h0 : readings m a = c.kind := by
    have h := row ⟨0,by omega⟩
    cases c <;> exact h
  have h1 : readings m (a+1) = c.base := by
    have h := row ⟨1,by omega⟩
    cases c <;> exact h
  have h2 : readings m (a+2) = c.count := by
    have h := row ⟨2,by omega⟩
    cases c <;> exact h
  have hsum := c.count_end_le.trans_lt hsrc
  have hsafe : loadChunk.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [loadChunk, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOpFits, addressOp, NatState.ofWords,
      hs, const.2.1, h1, h2]
    omega
  apply (loadChunk.runFixed pub macros s m hsafe).mono (by decide)
  rintro z rfl
  constructor
  · intro i hi
    have n2 : i ≠ 2 := by rcases hi with h | rfl; exact h.2; decide
    have n10 : i ≠ 10 := by rcases hi with h | rfl; intro e; subst i; norm_num at h; decide
    have n14 : i ≠ 14 := by rcases hi with h | rfl; intro e; subst i; norm_num at h; decide
    have n15 : i ≠ 15 := by rcases hi with h | rfl; intro e; subst i; norm_num at h; decide
    simp [loadChunk, Code.block, Code.fixedEval, Code.evalNat, NatState.ofWords, n2, n10, n14, n15]
  · simp (config := {decide := true}) [loadChunk, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, hs, const.2.1, h0, h1, h2]

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CellPacketSupplementalNative
section


/-! # Inserting records whose count is decoded from the private site sidecars -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement

open VPVNP.BurstRAM DiagonalResidueRAM Packing.Directory.ISA

/-- Public pointers for the post-sidecar cell prepass. The original geometry tail
and two sidecar-produced counters are fetched from team RAM. -/
structure Layout where
  /-- First of the four reserved tail descriptors. -/
  tail : ℕ
  /-- First natural word of the sidecar-derived supplemental record stream. -/
  supplement : ℕ
  /-- Consecutive record-count and word-count cells written by the sidecar reader. -/
  counters : ℕ
  /-- Scratch cell containing the merged public and private row count. -/
  merged : ℕ
  /-- Number of words of the public report section, including its count. -/
  reportWords : ℕ

/-- Concrete runtime record and word counts. These are measurements of stored
arrays, rather than public advice about the original site tables. -/
structure Data where
  /-- Geometry address of the count before its row and report arrays. -/
  geomBase : ℕ
  /-- Number of public geometry records. -/
  geomCount : ℕ
  /-- Public record words following the count, excluding report words. -/
  geomWords : ℕ
  /-- Actual private supplemental record count. -/
  suppCount : ℕ
  /-- Actual private supplemental natural word count. -/
  suppWords : ℕ

/-- The prepass reads six concrete scalar words in the two producer arrays. -/
structure Input (l : Layout) (d : Data) {w : ℕ} (s : Bank w) (m : Memory w) : Prop where
  tail : readings s 2 = l.tail
  source : readings s 3 = l.supplement
  counters : readings s 4 = l.counters
  merged : readings s 5 = l.merged
  report : readings s 6 = l.reportWords
  base : readings m (l.tail+1) = d.geomBase
  tailLen : readings m (l.tail+2) = 1+d.geomWords+l.reportWords
  geomCount : readings m d.geomBase = d.geomCount
  suppCount : readings m l.counters = d.suppCount
  suppWords : readings m (l.counters+1) = d.suppWords

/-- Four actual natural-word source triples replacing the reserved static tail. -/
def descriptors (l : Layout) (d : Data) : List ℕ :=
  [0,l.merged,1,0,d.geomBase+1,d.geomWords,0,l.supplement,d.suppWords,
    0,d.geomBase+1+d.geomWords,l.reportWords]

/-- Compute the row-count sum, the start of the public reports and both stream
lengths. All sidecar-dependent words come from the physical counter bank. -/
def prepare : Code := .block [.constant 0 0,.constant 1 1,
  .binary .add 7 2 1,.load 8 7,.binary .add 7 7 1,.load 9 7,
  .load 10 8,.load 11 4,.binary .add 7 4 1,.load 12 7,
  .binary .add 13 10 11,.binary .add 14 8 1,.binary .sub 15 9 1,
  .binary .sub 15 15 6,.binary .add 16 14 15,.store 5 13,.copy 20 2]

/-- Register sequence for the four triples written by the fixed descriptor emitter. -/
def fields : List Reg := [0,5,1,0,14,15,0,3,12,0,16,6]

/-- Fixed public machine instructions for changing the record count and the
four source intervals. No public instruction varies with the private site data. -/
def code : Code := .seq prepare (pushWords fields)

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Actual memory effect of the record-count prepass. -/
def image (l : Layout) (d : Data) (m : Memory w) : Memory w :=
  putWords (Function.update m l.merged (word w (d.geomCount+d.suppCount))) l.tail
    ((descriptors l d).map (word w))

set_option maxRecDepth 3000 in
/-- Execute the native count merge and four descriptor writes. It reads only the
two counters and the existing geometry-tail header, so its cost is constant even
when the supplemental stream contains many sparse records. -/
theorem run (l : Layout) (d : Data) (s : Bank w) (m : Memory w) (input : Input l d s m)
    (tailFit : l.tail+12 < 2^w) (counterFit : l.counters+1 < 2^w)
    (baseFit : d.geomBase+1+d.geomWords < 2^w) (countFit : d.geomCount+d.suppCount < 2^w) :
    BoundedRun pub mac code s m 42 (fun z => z.mem = readings (image l d m)) := by
  have nonzero : w ≠ 0 := by rintro rfl; simp at tailFit
  have oneFit : 1 < 2^w := by omega
  have one : (Fin.ofNat (2^w) 1).val = 1 := Nat.mod_eq_of_lt oneFit
  have safe : prepare.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [prepare,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,addressOpFits,addressOp,NatState.ofWords,input.tail,input.counters,input.report,
      input.base,input.tailLen,input.geomCount,input.suppCount]
    omega
  obtain ⟨es,t,mt,first,cost,he⟩ := prepare.runFixed pub mac s m safe
  have reg := congrArg NatState.reg he
  have memory := congrArg NatState.mem he
  have computed (j : Reg) := congrFun reg j
  have cur : readings t 20 = l.tail := by
    simpa (config := {decide := true}) [prepare,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,input.tail] using computed 20
  have unit : readings t 1 = 1 := by
    simpa (config := {decide := true}) [prepare,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,one] using computed 1
  have vs : fields.map (readings t) = descriptors l d := by
    have equal := congrArg (fun f => fields.map f) reg
    simpa (config := {decide := true}) [fields,descriptors,prepare,Code.block,Code.fixedEval,Code.evalNat,
      NatState.ofWords,addressOp,one,input.tail,input.source,input.merged,input.counters,input.report,
      input.base,input.tailLen,input.geomCount,input.suppCount,input.suppWords,Nat.add_assoc,Nat.add_comm 1] using equal
  have exactMem : mt = Function.update m l.merged (word w (d.geomCount+d.suppCount)) := by
    funext j
    have atJ := congrFun memory j
    apply Fin.ext
    by_cases eq : j=l.merged
    · subst j
      rw [Function.update_self,word_val _ _ countFit]
      change readings mt l.merged = _
      simpa (config := {decide := true}) [prepare,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,
        addressOp,one,input.tail,input.merged,input.counters,input.base,input.geomCount,input.suppCount] using atJ
    · rw [Function.update_of_ne eq]
      change readings mt j = readings m j
      simpa (config := {decide := true}) [prepare,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,
        input.merged,Function.update_of_ne eq] using atJ
  have physical : fields.map t = (descriptors l d).map (word w) := by
    rw [←vs,List.map_map]
    exact List.map_congr_left fun i _ => Fin.ext (Nat.mod_eq_of_lt (t i).isLt).symm
  obtain ⟨fs,write,budget⟩ := pushWords_runs pub mac fields t mt l.tail
    (Fin.ext (cur.trans (word_val _ _ (by omega)).symm)) (Fin.ext (unit.trans one.symm))
    (by simpa [fields] using tailFit) (by decide)
  refine ⟨_,_,_,first.seq write,?_,?_⟩
  · rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..,budget]
    have steps : prepare.slots = 17 := by decide
    rw [steps] at cost
    change traceCost es+(2*12+1) ≤ 42
    omega
  · change readings (putWords mt l.tail (fields.map t)) = readings (image l d m)
    rw [physical,exactMem]; rfl

end RoutingISA.CellPacket.Supplement

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Fused.B0278x0
section


-- SOURCE OAI.Computability.BorderVNP.CellPacketDispatch
section
/-! # Dispatch of sparse cell sources in the physical word machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- A public word range is encoded in place. A private box length is decoded from
the actual received header before copying the opaque payload. -/
def dispatch : Code := .ifEq 10 0 (encoder true) (.seq CellPacketCopy.header (CellPacketCopy.copy true))

/-- The full native iteration first obtains its three-word descriptor. -/
def oneChunk : Code := .seq loadChunk dispatch

/-- Shared postcondition of the public encoder and private box reader. -/
def emitted (s : Bank w) (m : Memory w) (bits : List Bool) (z : NatState) : Prop :=
  Persistent (readings s) z.reg ∧ z.reg 2 = readings s 2 ∧
  z.reg 20 = readings s 20 + bits.length ∧ z.mem = putDigits (readings m) (readings s 20) bits

private theorem branch_run {s : Bank w} {m : Memory w} {x y : Reg} {a b : Code}
    {d : ℕ} {P : NatState → Prop}
    (run : BoundedRun pub macros (if s x = s y then a else b) s m d P) :
    BoundedRun pub macros (.ifEq x y a b) s m (1+d) P := by
  obtain ⟨es,t,mt,h,hr,hp⟩ := run
  exact ⟨_,t,mt,.ifEq h,Nat.add_le_add_left hr 1,hp⟩

private theorem header_persistent {r t : Reg → ℕ}
    (h : ∀ j, j≠14 → j≠15 → j≠16 → j≠21 → j≠22 → t j = r j) :
    Persistent r t := by
  intro i hi
  have small : i.val ≤ 9 ∨ i=18 := hi.imp And.left id
  apply h <;> intro he <;> subst i <;> norm_num at small

/-- Execute one selected encoder, deriving the source length of a private range
entirely from its RAM contents. -/
theorem dispatch_run (c : Chunk) (s : Bank w) (m : Memory w) (hc : Constants (readings s))
    (kind : readings s 10 = c.kind) (base : readings s 14 = c.base)
    (stop : readings s 15 = c.base + c.count) (input : c.Stored (readings m))
    (apart : c.endSource ≤ readings s 20) (fit : readings s 20 + (tags true c.bits).length < 2^w) :
    BoundedRun pub macros dispatch s m (c.work w) (emitted s m (tags true c.bits)) := by
  cases c with
  | words a xs =>
    have eq : s 10 = s 0 := Fin.ext (kind.trans hc.1.symm)
    have run := encoder_run (pub := pub) (macros := macros) true xs a (readings s 20) s m hc base stop rfl
      (fun i hi => input ⟨i,hi⟩) (.inl apart) fit
    unfold dispatch
    apply (branch_run (x := 10) (y := 0) (b := .seq CellPacketCopy.header (CellPacketCopy.copy true))
      (by simpa [eq] using run)).mono
    · simp only [Chunk.work]; nlinarith
    · intro z h
      exact ⟨persistent_of_fixed h.fixed, h.fixed 2 (by decide) (by decide) (by decide) (by decide),
        h.destination,h.memory⟩
  | box a H bs =>
    have neq : s 10 ≠ s 0 := fun he => Nat.one_ne_zero (kind.symm.trans ((congrArg Fin.val he).trans hc.1))
    have s14 : readings s 14 = a := base
    have s15 : readings s 15 = a+H := stop
    change readings s 20 + (tags true bs).length < 2^w at fit
    have endLe : a+H+bs.length ≤ readings s 20 := apart
    obtain ⟨fitHeader,head,body⟩ := input
    have run := CellPacketCopy.headerRun (pub := pub) (macros := macros) s m H bs.length hc
      (by rw [s14,s15]) (by simpa only [s14] using head) fitHeader
      (by have h := (s 20).isLt; change readings s 20 < 2^w at h; omega)
    have both := run.seq (Q := emitted s m (tags true bs)) (t := 7*bs.length+1) (b := CellPacketCopy.copy true)
      (fun t mt ⟨fix,t14,t15,mem⟩ => by
        change readings mt = readings m at mem
        change readings t 14 = readings s 15 at t14
        change readings t 15 = readings s 15 + bs.length at t15
        have per := header_persistent fix
        have t20 : readings t 20 = readings s 20 := fix 20 (by decide) (by decide) (by decide) (by decide) (by decide)
        have copy := CellPacketCopy.copy_run (pub := pub) (macros := macros) true t mt bs (per.constants hc)
          (by rw [t15,t14]) (by simpa only [mem,t14,s15] using body)
          (.inl (by simpa only [t14,s15,t20] using endLe)) (by simpa only [t20] using fit)
        apply copy.mono le_rfl
        rintro z ⟨fixed,_,dst,out⟩
        refine ⟨per.trans (persistent_of_fixed fixed),?_,?_,?_⟩
        · exact (fixed 2 (by decide) (by decide) (by decide) (by decide)).trans
            (fix 2 (by decide) (by decide) (by decide) (by decide) (by decide))
        · simpa only [t20] using dst
        · simpa only [mem,t20] using out)
    unfold dispatch
    apply (branch_run (x := 10) (y := 0) (a := encoder true) (by simpa [neq] using both)).mono
    · simp only [Chunk.work]; omega
    · exact fun _ h => h

/-- Actual RAM descriptor load and both data-source cases under one cost bound. -/
theorem oneChunk_run (c : Chunk) (s : Bank w) (m : Memory w) (a : ℕ)
    (cursor : readings s 2 = a) (hc : Constants (readings s)) (row : WordsAt (readings m) a c.descriptor)
    (input : c.Stored (readings m)) (endDesc : a+3 < 2^w) (apart : c.endSource ≤ readings s 20)
    (fit : readings s 20 + (tags true c.bits).length < 2^w) :
    BoundedRun pub macros oneChunk s m (7+c.work w) (fun z =>
      Persistent (readings s) z.reg ∧ z.reg 2 = a+3 ∧ z.reg 20 = readings s 20 + (tags true c.bits).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags true c.bits)) := by
  apply (loadChunk_run pub macros s m c a cursor hc row endDesc (apart.trans_lt (s 20).isLt)).seq
  rintro t mt ⟨per,cur,kind,src,stop,dst,mem⟩
  change readings t 20 = readings s 20 at dst
  change readings mt = readings m at mem
  apply (dispatch_run (pub := pub) (macros := macros) c t mt (per.constants hc) kind src stop
    (mem ▸ input) (dst ▸ apart) (dst ▸ fit)).mono le_rfl
  rintro z ⟨hp,hc,hd,hm⟩
  exact ⟨per.trans hp,hc.trans cur,by simpa only [dst] using hd,by simpa only [mem,dst] using hm⟩

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketLoop
section
/-! # The native scan of a cell's sparse source descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Scan exactly the half-open interval of descriptors for the selected cell. -/
def chunksLoop : Code := .whileLt 2 3 oneChunk

/-- Runtime for the descriptor loop, with one terminal guard and eight non-encoding
ticks per range for reading the descriptor and testing the guard. -/
def chunksCost (w : ℕ) : List Chunk → ℕ
  | [] => 1
  | c::cs => 1+(7+c.work w)+chunksCost w cs

/-- Exact memory effect of the chunk scan. -/
def chunkResult (s : Bank w) (m : Memory w) (cs : List Chunk) (a dst : ℕ) (z : NatState) : Prop :=
  Persistent (readings s) z.reg ∧ z.reg 2 = a+3*cs.length ∧
  z.reg 20 = dst+(tags true (cs.flatMap Chunk.bits)).length ∧
  z.mem = putDigits (readings m) dst (tags true (cs.flatMap Chunk.bits))

/-- Scratch writes preserve a physical descriptor array that ends before the scratch. -/
theorem WordsAt.putDigits {mem : ℕ → ℕ} {a dst : ℕ} {xs : List ℕ} (h : WordsAt mem a xs)
    (bound : a+xs.length ≤ dst) (bs : List Bool) : WordsAt (putDigits mem dst bs) a xs := by
  intro i
  rw [putDigits_outside _ _ _ _ (.inl (by have := i.isLt; omega))]
  exact h i

/-- The physical word machine reads only the descriptors in this cell. Each chunk's
source is taken from memory, with the true length of each private box parsed from its
opaque header. The resulting scratch interval is the concatenated pair-tagged stream. -/
theorem chunks_run (cs : List Chunk) (s : Bank w) (m : Memory w) (a dst : ℕ)
    (hc : Constants (readings s)) (cursor : readings s 2 = a)
    (limit : readings s 3 = a+3*cs.length) (write : readings s 20 = dst)
    (table : WordsAt (readings m) a (descriptors cs))
    (source : ∀ c ∈ cs, c.Stored (readings m))
    (apart : ∀ c ∈ cs, c.endSource ≤ dst) (tableEnd : a+3*cs.length ≤ dst)
    (fit : dst+(tags true (cs.flatMap Chunk.bits)).length < 2^w) :
    BoundedRun pub macros chunksLoop s m (chunksCost w cs) (chunkResult s m cs a dst) := by
  induction cs generalizing s m a dst with
  | nil =>
    have guard : ¬ s 2 < s 3 := show ¬ readings s 2 < readings s 3 by simp [cursor,limit]
    apply loop_done guard
    simpa only [chunkResult,List.length_nil,Nat.mul_zero,Nat.add_zero,List.flatMap_nil,tags_nil,
      putDigits,NatState.ofWords] using
      (show Persistent (readings s) (readings s) ∧ readings s 2 = a ∧ readings s 20 = dst ∧ readings m = readings m
        from ⟨fun _ _ => rfl,cursor,write,rfl⟩)
  | cons c cs ih =>
    let part := tags true c.bits
    let rest := tags true (cs.flatMap Chunk.bits)
    have split : tags true ((c::cs).flatMap Chunk.bits) = part++rest := by
      simp [part,rest]
    have len : c.descriptor.length = 3 := by cases c <;> rfl
    change WordsAt (readings m) a (c.descriptor++descriptors cs) at table
    rw [split,List.length_append] at fit
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at limit tableEnd
    have guard : s 2 < s 3 := show readings s 2 < readings s 3 by omega
    have first := oneChunk_run (pub := pub) (macros := macros) c s m a cursor hc table.left
      (source c (by simp)) (by omega) (write ▸ apart c (by simp)) (by change readings s 20+part.length<2^w; omega)
    apply loop_step guard first
    rintro t mt ⟨per,cur,advance,mem⟩
    change readings t 2 = a+3 at cur
    change readings t 20 = readings s 20 + part.length at advance
    change readings mt = putDigits (readings m) (readings s 20) part at mem
    rw [write] at advance mem
    have end' : readings t 3 = a+3+3*cs.length := by
      change (NatState.ofWords t mt).reg 3 = _
      rw [per 3 (by decide)]; omega
    have table' : WordsAt (readings mt) (a+3) (descriptors cs) := by
      rw [mem]
      apply WordsAt.putDigits
      · simpa only [len] using table.right
      · rw [descriptors_length]; omega
    have source' : ∀ b ∈ cs, b.Stored (readings mt) := by
      intro b hb
      rw [mem]
      exact (source b (List.mem_cons_of_mem _ hb)).putDigits (apart b (List.mem_cons_of_mem _ hb)) part
    have run := ih t mt (a+3) (dst+part.length) (per.constants hc) cur end' advance table' source'
      (fun b hb => (apart b (List.mem_cons_of_mem _ hb)).trans (Nat.le_add_right _ _)) (by omega)
      (by change dst+part.length+rest.length < 2^w; omega)
    apply run.mono le_rfl
    rintro z ⟨fixed,pos,dest,out⟩
    refine ⟨per.trans fixed,?_,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_add,Nat.mul_one]; omega
    · rw [split,List.length_append]
      change z.reg 20 = dst+part.length+rest.length at dest
      omega
    · rw [split,putDigits_append,←mem]
      exact out

/-- The loop charge is additive in the compact descriptors, even when their encoded
box records specify arbitrary copy multiplicities. -/
theorem chunksCost_eq (w : ℕ) (cs : List Chunk) :
    chunksCost w cs = 1+8*cs.length+(cs.map (Chunk.work w)).sum := by
  induction cs with
  | nil => simp [chunksCost]
  | cons c cs ih =>
    simp only [chunksCost,ih,List.length_cons,Nat.mul_add,Nat.mul_one,List.map_cons,List.sum_cons]
    omega

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketInitializer
section
/-! # A native sparse private-cell packet initializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode Packing.Directory.ISA

/-- Physical intervals of a single scheduled call together with the source interpretation. -/
structure Task where
  /-- First word of the three-word source descriptor array. -/
  descriptorBase : ℕ
  /-- First word of the external assignment bit array. -/
  externalBase : ℕ
  /-- First word of the Boolean scratch interval. -/
  scratchBase : ℕ
  /-- First packed word of the private call argument. -/
  burstBase : ℕ
  /-- Sparse input ranges in private generator order. -/
  chunks : List Chunk
  /-- External input assignment in physical stack order. -/
  external : List Bool

/-- Encoded sparse directory before the private input envelope is added. -/
def Task.packet (t : Task) : List Bool := t.chunks.flatMap Chunk.bits

/-- Complete argument of the sparse private cell, including its input assignment. -/
def Task.payload (t : Task) : List Bool := envelope t.packet t.external

/-- The exact physical packed argument returned by the writer. -/
def Task.burst (t : Task) (w : ℕ) : List (Word w) := CompactFrame.pack w t.payload

/-- Exact chronological memory effect, with scratch digits and actual burst words. -/
def Task.image {w : ℕ} (t : Task) (m : Memory w) : Memory w :=
  putWords (putWords m t.scratchBase (t.payload.map fun b => DiagonalResidueRAM.word w b.toNat))
    t.burstBase (t.burst w)

/-- Initial values of the packet initializer's nine live controls. -/
structure Task.Registers (t : Task) {w : ℕ} (s : Bank w) : Prop where
  constants : Constants (readings s)
  cursor : readings s 2 = t.descriptorBase
  stop : readings s 3 = t.descriptorBase+3*t.chunks.length
  externalBase : readings s 4 = t.externalBase
  externalLength : readings s 5 = t.external.length
  scratch : readings s 6 = t.scratchBase
  burst : readings s 7 = t.burstBase
  width : readings s 8 = w
  write : readings s 20 = t.scratchBase

/-- Source data in the scheduled team's memory before packet construction. -/
structure Task.Stored (t : Task) {w : ℕ} (m : Memory w) : Prop where
  descriptors : WordsAt (readings m) t.descriptorBase (CellPacket.descriptors t.chunks)
  chunks : ∀ c ∈ t.chunks, c.Stored (readings m)
  external : CompactWrite.Source m t.externalBase t.external

/-- Non-overlap and representability of physical machine addresses. -/
structure Task.Room (t : Task) (w : ℕ) : Prop where
  positive : 0 < w
  chunkEnd : ∀ c ∈ t.chunks, c.endSource ≤ t.scratchBase
  tableEnd : t.descriptorBase+3*t.chunks.length ≤ t.scratchBase
  externalApart : CompactWrite.Disjoint t.externalBase t.external.length t.scratchBase t.payload.length
  burstApart : CompactWrite.Disjoint t.scratchBase t.payload.length t.burstBase (t.burst w).length
  sourceFit : t.externalBase+t.external.length < 2^w
  scratchFit : t.scratchBase+t.payload.length < 2^w
  burstFit : t.burstBase+(t.burst w).length ≤ 2^w
  countFit : (t.burst w).length < 2^w

/-- Public code for a complete private-cell argument, independent of all directory data. -/
def initializer : Code := .seq chunksLoop finish

/-- Bound in source-word encoding, private one-copy descriptions, and transmitted bits. -/
def Task.cost (t : Task) (w : ℕ) : ℕ := chunksCost w t.chunks + finishCost t.packet t.external

/-- Execute the complete initializer against actual word-addressed sources. The returned
base and count are exactly the register arguments of the native private call. -/
theorem initializer_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (t : Task) (s : Bank w) (m : Memory w) (regs : t.Registers s) (src : t.Stored m) (room : t.Room w) :
    BoundedRun pub macros initializer s m (t.cost w) (fun z =>
      z.reg 5 = t.burstBase ∧ z.reg 15 = (t.burst w).length ∧ z.mem = readings (t.image m)) := by
  let pre := pairWord t.packet
  let post := [true] ++ t.external
  have eq : t.payload = pre++post := envelope_eq t.packet t.external
  have plen : t.payload.length = pre.length+post.length := by rw [eq,List.length_append]
  have fit := room.scratchFit
  rw [plen] at fit
  apply (chunks_run (pub := pub) (macros := macros) t.chunks s m t.descriptorBase t.scratchBase
    regs.constants regs.cursor regs.stop regs.write src.descriptors src.chunks room.chunkEnd room.tableEnd
    (by change t.scratchBase+pre.length<2^w; omega)).seq
  rintro s' m' ⟨per,_,cur,mem⟩
  change readings s' 20 = t.scratchBase + pre.length at cur
  change readings m' = putDigits (readings m) t.scratchBase pre at mem
  have prefixSource : CompactWrite.Source m' t.scratchBase pre := by
    intro i hi
    change readings m' (t.scratchBase+i) = _
    rw [mem]
    exact putDigits_read _ _ _ ⟨i,hi⟩
  have sep : t.externalBase + t.external.length ≤ t.scratchBase ∨
      t.scratchBase+t.payload.length ≤ t.externalBase := room.externalApart
  have ext : CompactWrite.Source m' t.externalBase t.external := by
    intro i hi
    change readings m' (t.externalBase+i) = _
    rw [mem,putDigits_outside _ _ _ _ (by omega)]
    exact src.external i hi
  have suffix : CompactWrite.Disjoint t.externalBase t.external.length (t.scratchBase+pre.length) post.length := by
    unfold CompactWrite.Disjoint; omega
  have stage : m' = putWords m t.scratchBase (pre.map fun b => DiagonalResidueRAM.word w b.toNat) :=
    funext fun i => Fin.ext (congrFun (mem.trans (putDigits_eq_putWords m t.scratchBase pre room.positive)) i)
  have run := finish_run (pub := pub) (macros := macros) s' m' t.packet t.external t.externalBase t.scratchBase
    t.burstBase room.positive (per.constants regs.constants) ((per 4 (by decide)).trans regs.externalBase)
    ((per 5 (by decide)).trans regs.externalLength) ((per 6 (by decide)).trans regs.scratch)
    ((per 7 (by decide)).trans regs.burst) ((per 8 (by decide)).trans regs.width) cur prefixSource ext
    suffix room.burstApart room.sourceFit room.scratchFit room.burstFit room.countFit
  apply run.mono le_rfl
  rintro z ⟨base,count,memory⟩
  refine ⟨base,count,?_⟩
  have join : suffixMemory m' (t.scratchBase+pre.length) t.external =
      putWords m t.scratchBase (t.payload.map fun b => DiagonalResidueRAM.word w b.toNat) := by
    rw [eq,List.map_append,putWords_append,List.length_map,←stage]
    rfl
  change z.mem = readings (putWords (suffixMemory m' (t.scratchBase+pre.length) t.external) t.burstBase (t.burst w)) at memory
  rw [join] at memory
  exact memory

/-- The burst read at the actual returned registers obtains exactly the sparse private input. -/
theorem initializer_burst {w : ℕ} {s : Bank w} {m m' : Memory w} (t : Task)
    (base : readings s 5 = t.burstBase) (count : readings s 15 = (t.burst w).length)
    (mem : readings m' = readings (t.image m)) :
    TeamRAM.previous m' (.burst (s 5).val (s 15).val) = t.burst w := by
  have eq : m' = t.image m := funext fun i => Fin.ext (congrFun mem i)
  change TeamRAM.previous m' (.burst (readings s 5) (readings s 15)) = _
  rw [base,count,eq,Task.image,CompactWrite.previous_putWords]

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedBatchModel
section
/-!
# A public task directory for preparing privately typed cell arguments

Each row names the chunk range, the live boundary range, the temporary bit region,
the compact output and the owner word of the final three-word call row. The caller
stores the *returned* pointer and word count into the two argument columns.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM Packing.Directory.ISA
open RationalHitting.StackLanguage

/-- Addresses and decoded contents of one task of the current team. -/
structure Task where
  /-- The actual public/private chunk initializer and its live memory interpretation. -/
  cell : CellPacket.Task
  /-- Address of the owner column in the outer call directory. -/
  callRow : ℕ

/-- Publish the returned start and word count to the directory read by the dispatch loop. -/
def Task.publish {w : ℕ} (t : Task) (m : Memory w) : Memory w :=
  Function.update (Function.update m (t.callRow+1) (DiagonalResidueRAM.word w t.cell.burstBase))
    (t.callRow+2) (DiagonalResidueRAM.word w (t.cell.burst w).length)

/-- Cumulative stores after the first tasks of this team. -/
def written {w : ℕ} (original : Memory w) (tasks : ℕ → Task) : ℕ → Memory w
  | 0 => original
  | j+1 => (tasks j).publish ((tasks j).cell.image (written original tasks j))

/-- Exact contents of the seven words consumed by a row of the task scan. -/
def Task.Stored {w : ℕ} (t : Task) (m : Memory w) (base i : ℕ) : Prop :=
  let a := base+7*i
  (m a).val=t.cell.descriptorBase ∧ (m (a+1)).val=(t.cell.descriptorBase+3*t.cell.chunks.length) ∧ (m (a+2)).val=t.cell.externalBase ∧
    (m (a+3)).val=t.cell.external.length ∧ (m (a+4)).val=t.cell.scratchBase ∧ (m (a+5)).val=t.cell.burstBase ∧
    (m (a+6)).val=t.callRow

/-- Set the independent outer cursor and constants for scanning seven-word tasks. -/
def setup : Code := .block [.constant 43 0, .constant 44 7, .constant 47 1]

/-- Fetch the seven actual parameters, then install the one-cell initializer's constants. -/
def fetch : Code := .block [
  .binary .mul 45 43 44, .binary .add 45 41 45, .load 2 45,
  .binary .add 45 45 47, .load 3 45,
  .binary .add 45 45 47, .load 4 45,
  .binary .add 45 45 47, .load 5 45,
  .binary .add 45 45 47, .load 6 45,
  .binary .add 45 45 47, .load 7 45,
  .binary .add 45 45 47, .load 46 45,
  .constant 0 0, .constant 1 1, .constant 18 2, .copy 8 40, .copy 20 6]

/-- Store the actual initializer outputs and advance the task cursor. -/
def publish : Code := .block [.binary .add 45 46 47, .store 45 5, .binary .add 45 45 47,
  .store 45 15, .binary .add 43 43 47]

/-- One physical task; the initializer is a fixed subprogram independent of the row. -/
def body : Code := .seq fetch (.seq CellPacket.initializer publish)

/-- The complete fixed scan of the current team's preparation tasks. -/
def scan : Code := .seq setup (.whileLt 43 42 body)

/-- High registers that survive each cell initializer and remain live between tasks. -/
def Ready {w : ℕ} (base count i : ℕ) (s : Bank w) : Prop :=
  (s 40).val=w ∧ (s 41).val=base ∧ (s 42).val=count ∧ (s 43).val=i ∧
    (s 44).val=7 ∧ (s 47).val=1

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedBatchRow
section
/-! # Fetch, initialize and publish one typed cell in the native team RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem keepReady {base count i : ℕ} {s m es t mt c}
    (r : Runs pub macros c s m es t mt) (ready : Ready base count i s)
    (keep : c.keeps 40=true ∧ c.keeps 41=true ∧ c.keeps 42=true ∧ c.keeps 43=true ∧ c.keeps 44=true ∧ c.keeps 47=true) :
    Ready base count i t := by
  obtain ⟨h40,h41,h42,h43,h44,h47⟩ := keep
  simpa only [Ready,r.keepsReg h40,r.keepsReg h41,r.keepsReg h42,r.keepsReg h43,r.keepsReg h44,
    r.keepsReg h47] using ready

/-- Load the seven real initializer parameters from this local task row. -/
theorem fetch_run {base count i : ℕ} (a : Task) (s : Bank w) (m : Memory w)
    (ready : Ready base count i s) (row : a.Stored m base i) (hi : i < count)
    (space : base+7*count ≤ 2^w) :
    ∃ es t, Runs pub macros fetch s m es t m ∧ traceCost es ≤ fetch.slots ∧
      Ready base count i t ∧ a.cell.Registers t ∧ (t 46).val = a.callRow := by
  have ⟨width,b0,_,ix,stride,one⟩ := ready
  have two : 2 < 2^w := by have h := (s 44).isLt; rw [stride] at h; omega
  have positive : w ≠ 0 := by rintro rfl; simp at two
  change readings s 40 = w at width
  change readings s 41 = base at b0
  change readings s 43 = i at ix
  change readings s 44 = 7 at stride
  change readings s 47 = 1 at one
  have safe : fetch.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [fetch,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,
      b0,ix,stride,one]
    omega
  obtain ⟨es,t,r,c,hr⟩ := fetch.runReadOnly pub macros m s safe
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := row
  refine ⟨es,t,r,c,keepReady r ready (by decide),?_⟩
  have fields : readings t 0=0 ∧ readings t 1=1 ∧ readings t 18=2 ∧
      readings t 2=a.cell.descriptorBase ∧ readings t 3=a.cell.descriptorBase+3*a.cell.chunks.length ∧
      readings t 4=a.cell.externalBase ∧ readings t 5=a.cell.external.length ∧
      readings t 6=a.cell.scratchBase ∧ readings t 7=a.cell.burstBase ∧ readings t 8=w ∧
      readings t 20=a.cell.scratchBase ∧ readings t 46=a.callRow := by
    rw [hr]
    simp (config := {decide := true}) [fetch,Code.block,Code.evalNat,addressOp,
      b0,ix,stride,one,width,Nat.add_assoc,Nat.mul_comm] at a0 a1 a2 a3 a4 a5 a6 ⊢
    exact ⟨a0,a1,a2,a3,a4,a5,a4,a6⟩
  obtain ⟨h0,h1,h18,h2,h3,h4,h5,h6,h7,h8,h20,h46⟩ := fields
  exact ⟨⟨⟨h0,h1,h18⟩,h2,h3,h4,h5,h6,h7,h8,h20⟩,h46⟩

private theorem publish_run {base count i : ℕ} (a : Task) (s : Bank w) (m : Memory w)
    (ready : Ready base count i s) (hi : i < count) (fit : a.callRow+2 < 2^w)
    (row : (s 46).val=a.callRow) (dst : (s 5).val=a.cell.burstBase)
    (num : (s 15).val=(a.cell.burst w).length) :
    ∃ es t, Runs pub macros publish s m es t (a.publish m) ∧ traceCost es ≤ publish.slots ∧
      Ready base count (i+1) t := by
  obtain ⟨width,bas,ct,ix,stride,one⟩ := ready
  let u := Function.update s (45 : Reg) (BinaryOp.add.eval (s 46) (s 47))
  let z := Function.update u (45 : Reg) (BinaryOp.add.eval (u 45) (u 47))
  let last := Function.update z (43 : Reg) (BinaryOp.add.eval (z 43) (z 47))
  have a1 : (u 45).val = a.callRow+1 := by
    simp only [u,Function.update_self,BinaryOp.eval,Fin.val_add,row,one,Nat.mod_eq_of_lt (by omega : a.callRow+1 < 2^w)]
  have a2 : (z 45).val = a.callRow+2 := by
    have oneU : (u 47).val = 1 := (congrArg Fin.val (Function.update_of_ne (by decide : (47:Reg) ≠ 45) ..)).trans one
    simp only [z,Function.update_self,BinaryOp.eval,Fin.val_add,a1,oneU,Nat.mod_eq_of_lt fit]
  have v1 : u 5 = DiagonalResidueRAM.word w a.cell.burstBase := by
    rw [← dst]
    apply Fin.ext
    simp (config := {decide := true}) [u,DiagonalResidueRAM.word]
  have v2 : z 15 = DiagonalResidueRAM.word w (a.cell.burst w).length := by
    rw [← num]
    apply Fin.ext
    simp (config := {decide := true}) [u,z,DiagonalResidueRAM.word]
  have add₁ : Runs pub macros (.binary .add 45 46 47) s m [tick w] u m := .localStep m rfl rfl
  have store₁ := Runs.store pub macros 45 5 u m
  rw [a1,v1] at store₁
  let m₁ := Function.update m (a.callRow+1) (DiagonalResidueRAM.word w a.cell.burstBase)
  have add₂ : Runs pub macros (.binary .add 45 45 47) u m₁ [tick w] z m₁ := .localStep m₁ rfl rfl
  have store₂ := Runs.store pub macros 45 15 z m₁
  rw [a2,v2] at store₂
  have advance : Runs pub macros (.binary .add 43 43 47) z (a.publish m) [tick w] last (a.publish m) :=
    .localStep _ rfl rfl
  refine ⟨_,last,add₁.seq (store₁.seq (add₂.seq (store₂.seq advance))),le_rfl,?_⟩
  have room := ct ▸ (s 42).isLt
  simp (config := {decide := true}) [Ready,last,z,u,BinaryOp.eval,Fin.val_add,width,bas,ct,ix,stride,one,
    Nat.mod_eq_of_lt (by omega : i+1 < 2^w)]

/-- Execute a real directory read, a genuine fixed private-packet initializer and the
stores publishing its actual output registers. No argument pointer or count is guessed. -/
theorem body_run {base count i : ℕ} (a : Task) (s : Bank w) (m : Memory w)
    (ready : Ready base count i s) (stored : a.Stored m base i) (hi : i < count)
    (space : base+7*count ≤ 2^w) (fit : a.callRow+2 < 2^w) (data : a.cell.Stored m)
    (room : a.cell.Room w) :
    ∃ es t, Runs pub macros body s m es t (a.publish (a.cell.image m)) ∧
      traceCost es ≤ fetch.slots+a.cell.cost w+publish.slots ∧ Ready base count (i+1) t := by
  obtain ⟨gs,x,rx,cx,hx,entry,row⟩ := fetch_run (pub := pub) (macros := macros) a s m ready stored hi space
  obtain ⟨hs,y,mt,ry,cy,dst,num,mem⟩ := CellPacket.initializer_run pub macros a.cell x m entry data room
  have he : mt = a.cell.image m := funext fun k => Fin.ext (congrFun mem k)
  subst mt
  obtain ⟨fs,z,rz,cz,hz⟩ := publish_run (pub := pub) (macros := macros) a y (a.cell.image m)
    (keepReady ry hx (by decide)) hi fit
    ((congrArg Fin.val (ry.keepsReg (by decide : CellPacket.initializer.keeps 46=true))).trans row) dst num
  refine ⟨_,z,rx.seq (ry.seq rz),?_,hz⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at *
  omega

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedBatchScan
section
/-! # Running every prepared typed cell of the current team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {base count : ℕ}

theorem start (s : Bank w) (m : Memory w) (seven : 7 < 2^w)
    (width : (s 40).val=w) (table : (s 41).val=base) (length : (s 42).val=count) :
    ∃ es t, Runs pub macros setup s m es t m ∧ traceCost es ≤ setup.slots ∧ Ready base count 0 t := by
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    have hw : w ≠ 0 := by rintro rfl; simp at seven
    simp [setup,Code.block,Code.safeReadOnly]
    omega
  obtain ⟨es,t,r,h,hr⟩ := setup.runReadOnly pub macros m s safe
  refine ⟨es,t,r,h,?_⟩
  change readings t 40 = _ ∧ readings t 41 = _ ∧ readings t 42 = _ ∧ readings t 43 = _ ∧
    readings t 44 = _ ∧ readings t 47 = _
  rw [hr]
  simp (config := {decide := true}) [setup,Code.block,Code.evalNat,readings,width,table,length]

/-- Sum of fetch, private input assembly, public pointer publication and loop guard ticks. -/
def rowCharge (cost : ℕ → ℕ) (i : ℕ) := fetch.slots + cost i + publish.slots + 1

private theorem loop_run (m : Memory w) (tasks : ℕ → Task)
    (space : base+7*count ≤ 2^w)
    (rows : ∀ i < count, (tasks i).Stored (written m tasks i) base i ∧ (tasks i).callRow+2 < 2^w ∧
      (tasks i).cell.Stored (written m tasks i) ∧ (tasks i).cell.Room w)
    (i : ℕ) (le : i ≤ count) (s : Bank w) (ready : Ready base count i s) :
    ∃ es t, Runs pub macros (.whileLt 43 42 body) s (written m tasks i) es t (written m tasks count) ∧
      traceCost es ≤ (∑ j ∈ Ico i count, rowCharge (fun k => (tasks k).cell.cost w) j)+1 ∧ Ready base count count t := by
  by_cases last : i = count
  · subst i
    have guard : ¬ s 43 < s 42 := show ¬ (s 43).val < (s 42).val by rw [ready.2.2.1,ready.2.2.2.1]; omega
    exact ⟨_,s,.whileDone guard,by change 1 ≤ _; omega,ready⟩
  · have lt : i < count := by omega
    have guard : s 43 < s 42 := show (s 43).val < (s 42).val by rwa [ready.2.2.1,ready.2.2.2.1]
    obtain ⟨row,fit,data,room⟩ := rows i lt
    obtain ⟨es,u,r,h,hu⟩ := body_run (pub := pub) (macros := macros) (tasks i) s (written m tasks i) ready row lt space fit data room
    obtain ⟨fs,z,next,hn,hz⟩ := loop_run m tasks space rows (i+1) lt u hu
    refine ⟨_,z,.whileStep guard r next,?_,hz⟩
    change 1+traceCost (es++fs) ≤ _
    rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..,
      sum_eq_sum_Ico_succ_bot lt]
    dsimp only [rowCharge] at hn ⊢
    omega
termination_by count-i

/-- The exact row-by-row native execution writes the true compact argument pointer
and length into each indicated call directory row at its own chronological step. -/
theorem scan_run (s : Bank w) (m : Memory w) (tasks : ℕ → Task)
    (seven : 7 < 2^w) (width : (s 40).val=w) (table : (s 41).val=base) (length : (s 42).val=count)
    (space : base+7*count ≤ 2^w)
    (rows : ∀ i < count, (tasks i).Stored (written m tasks i) base i ∧ (tasks i).callRow+2 < 2^w ∧
      (tasks i).cell.Stored (written m tasks i) ∧ (tasks i).cell.Room w) :
    ∃ es t, Runs pub macros scan s m es t (written m tasks count) ∧
      traceCost es ≤ setup.slots + (∑ j ∈ range count, rowCharge (fun k => (tasks k).cell.cost w) j) + 1 ∧ Ready base count count t := by
  obtain ⟨es,u,r,h,hu⟩ := start (pub := pub) (macros := macros) s m seven width table length
  obtain ⟨fs,z,next,hn,hz⟩ := loop_run (pub := pub) (macros := macros) m tasks space rows 0 (Nat.zero_le _) u hu
  refine ⟨_,z,r.seq next,?_,hz⟩
  rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
  simp only [Nat.Ico_zero_eq_range] at hn
  omega

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAFiniteScalarRow
section
/-! # Recovering the true finite-field subtotal suffix from a prepared task

The seven-word task identifies its cell by the stored call-row address. The team
loads this cell's actual report width and packs the last bits of the external bank
into its reusable scratch region.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM Packing.Directory.ISA CellDispatch

/-- Address computation after loading the existing seven-word task. Registers 50,
51, and 52 contain the call-directory base, the actual-tail table base, and three. -/
def suffix : Code := .block [.binary .sub 15 46 50,.binary .div 15 15 52,.binary .add 15 51 15,
  .load 12 15,.binary .sub 13 5 12,.binary .add 3 4 13,.copy 4 12,.copy 5 6,.copy 2 40]

/-- The row preparation is a deterministic native read of the compact directory and
the actual tail-length column. -/
def locate : Code := .seq TypedBatch.fetch suffix

/-- Counted cursor advance after returning from fixed field macro one. -/
def advance : Code := .binary .add 43 43 47

/-- Complete instructions of one scalar row of the team. -/
def body : Code := .seq locate (.seq FiniteScalarCall.code advance)

/-- Retained task-table and tail-table registers at each row. -/
def Ready {w : ℕ} (table count calls tails i : ℕ) (s : Bank w) : Prop :=
  TypedBatch.Ready table count i s ∧ (s 50).val=calls ∧ (s 51).val=tails ∧ (s 52).val=3

/-- The source task has this global cell number and these bit-major claim values.
The preceding bits in the exterior bank are the canonical supplied ports. -/
structure Row where
  /-- Decoded seven-word task specifying the cell buffers and its call-directory address. -/
  task : TypedBatch.Task
  /-- Global cell index recovered from the call-row address to look up the report length. -/
  cell : ℕ
  /-- Supplied port bits that precede the report in the external bank. -/
  supplied : List Bool
  /-- Bit-major subtotal claims packed into scratch words for the scalar routine. -/
  claims : List Bool

/-- The actual report-bit source address. -/
def Row.src (r : Row) := r.task.cell.externalBase+r.supplied.length

/-- The packed report words delivered to the scalar routine. -/
def Row.words (r : Row) (w : ℕ) := CompactFrame.pack w r.claims

/-- The new memory consists of the original bank with the packed claims stored
in the task's existing reusable scratch interval. -/
def Row.image {w : ℕ} (r : Row) (m : Memory w) := putWords m r.task.cell.scratchBase (r.words w)

/-- Exact addressing and contents in the shared bank on entry to this scalar row. -/
structure Stored {w : ℕ} (r : Row) (m : Memory w) (table calls tails i : ℕ) : Prop where
  task : r.task.Stored m table i
  call : r.task.callRow=calls+3*r.cell
  tail : (m (tails+r.cell)).val=r.claims.length
  bank : r.task.cell.external=r.supplied++r.claims
  bits : CompactWrite.Source m r.src r.claims

/-- Word-range and disjointness conditions for the public tail read and packed scratch output. -/
structure Fits (r : Row) (w tails : ℕ) : Prop where
  index : tails+r.cell < 2^w
  start : r.src < 2^w
  source : r.src+r.claims.length ≤ 2^w
  dest : r.task.cell.scratchBase+(r.words w).length ≤ 2^w
  count : (r.words w).length < 2^w
  apart : CompactWrite.Disjoint r.src r.claims.length r.task.cell.scratchBase (r.words w).length

variable {w table count calls tails i : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem locate_run (r : Row) (s : Bank w) (m : Memory w) (ready : Ready table count calls tails i s)
    (stored : Stored r m table calls tails i) (fit : Fits r w tails) (hi : i < count) (space : table+7*count ≤ 2^w) :
    ∃ es t, Runs pub mac locate s m es t m ∧ traceCost es ≤ locate.slots ∧
      readings t 2=w ∧ readings t 3=r.src ∧ readings t 4=r.claims.length ∧ readings t 5=r.task.cell.scratchBase := by
  obtain ⟨fs,u,fetch,hf,kept,reg,cr⟩ := TypedBatch.fetch_run (pub:=pub) (macros:=mac) r.task s m ready.1 stored.task hi space
  have c0 : readings u 50 = calls := (congrArg Fin.val (fetch.keepsReg (by decide : TypedBatch.fetch.keeps 50=true))).trans ready.2.1
  have t0 : readings u 51 = tails := (congrArg Fin.val (fetch.keepsReg (by decide : TypedBatch.fetch.keeps 51=true))).trans ready.2.2.1
  have three : readings u 52 = 3 := (congrArg Fin.val (fetch.keepsReg (by decide : TypedBatch.fetch.keeps 52=true))).trans ready.2.2.2
  have addr : readings u 46 = calls+3*r.cell := cr.trans stored.call
  have width : readings u 40=w := kept.1
  have ext : readings u 5 = r.supplied.length+r.claims.length := reg.externalLength.trans (by rw [stored.bank,List.length_append])
  have tail : readings m (tails+r.cell) = r.claims.length := stored.tail
  have safe : suffix.safeReadOnly w (readings pub) (readings m) (readings u) := by
    simp (config := {decide := true}) [suffix,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,
      c0,t0,three,addr,ext,reg.externalBase,tail]
    exact ⟨fit.index,fit.start⟩
  obtain ⟨gs,t,run,hg,hreg⟩ := suffix.runReadOnly pub mac m u safe
  refine ⟨_,t,fetch.seq run,?_,?_⟩
  · rw [show traceCost (fs++gs) = traceCost fs + traceCost gs from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add hf hg
  · rw [hreg]
    simp (config := {decide := true}) [suffix,Code.block,Code.evalNat,addressOp,
      c0,t0,three,addr,ext,reg.externalBase,reg.scratch,tail,width,Row.src]

/-- Native tick allowance for this one local task, including its scalar burst read.
The outer loop guard is charged separately. -/
def Row.cost (r : Row) (w : ℕ) := locate.slots + CompactWrite.setup.slots + (CompactWrite.step.slots+1)*r.claims.length +
  2+FiniteScalarCall.count.slots+1+(r.words w).length+1

/-- Every returning path of this row has the same positive outer trace and scalar
burst. The exposed deterministic prefix and exact event support field reweighting. -/
theorem body_run (r : Row) (s : Bank w) (m : Memory w) (hw : 0 < w) (ready : Ready table count calls tails i s)
    (stored : Stored r m table calls tails i) (fit : Fits r w tails) (hi : i < count) (space : table+7*count ≤ 2^w)
    (scalar : ∀ bs, mac 1 (r.words w) bs = if bs.isEmpty then some .plus else none) :
    ∃ pre u t, Runs pub mac (.seq locate FiniteScalarCall.prepare) s m pre u (r.image m) ∧
      let es := pre ++ [FiniteScalarCall.event r.task.cell.scratchBase (r.words w),tick w]
      Runs pub mac body s m es t (r.image m) ∧ traceCost es ≤ r.cost w ∧ Ready table count calls tails (i+1) t ∧
      ∀ gs v mv, Runs pub mac body s m gs v mv → gs=es ∧ v=t ∧ mv=r.image m := by
  obtain ⟨fs,a,loc,hf,width,src,num,dest⟩ := locate_run (pub:=pub) (mac:=mac) r s m ready stored fit hi space
  obtain ⟨gs,u,prep,call,cost,unique⟩ := FiniteScalarCall.run (pub:=pub) (macros:=mac) a m r.claims hw
    width src num dest stored.bits fit.apart fit.source fit.dest fit.count scalar
  have prior := loc.seq call
  have live : Ready table count calls tails i u := by
    simp only [Ready,TypedBatch.Ready,prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 40=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 41=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 42=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 43=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 44=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 47=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 50=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 51=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 52=true)]
    exact ready
  let v := Function.update u (43 : Reg) (VPVNP.BurstRAM.PrivateRAM.BinaryOp.add.eval (u 43) (u 47))
  have incr : Runs pub mac advance u (r.image m) [tick w] v (r.image m) := .localStep _ rfl rfl
  have eq : (fs++gs)++[FiniteScalarCall.event r.task.cell.scratchBase (r.words w),tick w] =
      fs++((gs++[FiniteScalarCall.event r.task.cell.scratchBase (r.words w)])++[tick w]) := by simp
  refine ⟨_,u,v,loc.seq prep,?_,?_,?_,?_⟩
  · rw [eq]; exact loc.seq (call.seq incr)
  · rw [eq]
    rw [show traceCost (fs++((gs++[_])++[_])) = traceCost fs+(traceCost (gs++[FiniteScalarCall.event r.task.cell.scratchBase (r.words w)])+1) by
      rw [traceCost,VPVNP.RAMBuckets.cost_append,VPVNP.RAMBuckets.cost_append]; rfl]
    dsimp only [Row.cost,Row.words]
    omega
  · obtain ⟨⟨hw0,hb,hn,hix,hs,h1⟩,hc,ht,h3⟩ := live
    have hlim := hn ▸ (u 42).isLt
    simp (config := {decide := true}) [Ready,TypedBatch.Ready,v,VPVNP.BurstRAM.PrivateRAM.BinaryOp.eval,
      Fin.val_add,hw0,hb,hn,hix,hs,h1,hc,ht,h3,Nat.mod_eq_of_lt (by omega : i+1 < 2^w)]
  · intro es z mz hr
    obtain ⟨a',m',ts,ys,rfl,first,rest⟩ := Runs.seq_iff.mp hr
    obtain ⟨rfl,rfl,rfl⟩ := loc.unique_of_deterministic (by decide) first
    obtain ⟨b',mb,hs,ks,rfl,second,last⟩ := Runs.seq_iff.mp rest
    obtain ⟨rfl,rfl,rfl⟩ := unique _ _ _ second
    obtain ⟨rfl,rfl,rfl⟩ := incr.unique_of_deterministic (by decide) last
    exact ⟨eq.symm,rfl,rfl⟩

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedBatchMemory
section
/-! # Chronological live memory in the typed packet task scan

Each task reads the declared public ranges and the delivered opaque box words before
writing its scratch string, compact burst and two call-row columns. Protection of
later reads and earlier results suffices even when read-only inputs overlap.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM Packing.Directory.ISA CellDispatch

/-- The four writes of a task leave this particular shared address untouched. -/
def Task.Outside (t : Task) (w a : ℕ) : Prop :=
  (a < t.cell.scratchBase ∨ t.cell.scratchBase+t.cell.payload.length ≤ a) ∧
  (a < t.cell.burstBase ∨ t.cell.burstBase+(t.cell.burst w).length ≤ a) ∧
  a ≠ t.callRow+1 ∧ a ≠ t.callRow+2

/-- Addresses needed before the two writes of the cell argument and the publication stores. -/
def Task.SourceAt (t : Task) (table i a : ℕ) : Prop :=
  (table+7*i ≤ a ∧ a < table+7*i+7) ∨
  (t.cell.descriptorBase ≤ a ∧ a < t.cell.descriptorBase+3*t.cell.chunks.length) ∨
  (t.cell.externalBase ≤ a ∧ a < t.cell.externalBase+t.cell.external.length) ∨
  ∃ c ∈ t.cell.chunks, c.base ≤ a ∧ a < c.endSource

/-- Memory separation needed by the actual chronology of a team batch. -/
structure Allocated (w table count : ℕ) (tasks : ℕ → Task) : Prop where
  /-- Any future source remains available until the reading task starts. -/
  reads : ∀ i j, i < j → j < count → ∀ a, (tasks j).SourceAt table j a → (tasks i).Outside w a
  /-- Publishing the two columns cannot overwrite this task's own output words. -/
  self : ∀ i < count, ∀ k < ((tasks i).cell.burst w).length,
    (tasks i).cell.burstBase+k ≠ (tasks i).callRow+1 ∧ (tasks i).cell.burstBase+k ≠ (tasks i).callRow+2
  /-- Later tasks preserve the actual packed output and the two published argument fields. -/
  output : ∀ i j, i < j → j < count → ∀ a,
    ((tasks i).cell.burstBase ≤ a ∧ a < (tasks i).cell.burstBase+((tasks i).cell.burst w).length) ∨
      a = (tasks i).callRow+1 ∨ a = (tasks i).callRow+2 → (tasks j).Outside w a

private theorem write_other {w : ℕ} (t : Task) (m : Memory w) (a : ℕ) (h : t.Outside w a) :
    t.publish (t.cell.image m) a = m a := by
  obtain ⟨scratch,burst,first,last⟩ := h
  rw [Task.publish,Function.update_of_ne last,Function.update_of_ne first,CellPacket.Task.image,
    putWords_outside _ _ _ _ burst,putWords_outside _ _ _ _ (by simpa only [List.length_map] using scratch)]

/-- A word is preserved through any number of intervening tasks that do not write its address. -/
theorem preserve {w : ℕ} (m : Memory w) (tasks : ℕ → Task) {i j : ℕ} (ij : i ≤ j) (a : ℕ)
    (h : ∀ k, i ≤ k → k < j → (tasks k).Outside w a) :
    written m tasks j a = written m tasks i a := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero ij; subst i; rfl
  | succ j ih =>
    by_cases last : i = j+1
    · rw [last]
    · rw [written,write_other _ _ _ (h _ (by omega) (by omega))]
      exact ih (by omega) (fun k hk hj => h k hk (by omega))

/-- Originally supplied public task rows, chunk descriptors, private box data and
external assignment bits are still present on entry to each task of an allocated scan. -/
theorem Allocated.live {w table count : ℕ} {tasks : ℕ → Task} (layout : Allocated w table count tasks)
    (m : Memory w) (init : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (i : ℕ) (hi : i < count) :
    (tasks i).Stored (written m tasks i) table i ∧ (tasks i).cell.Stored (written m tasks i) := by
  obtain ⟨row,src⟩ := init i hi
  have keep (a : ℕ) (h : (tasks i).SourceAt table i a) : written m tasks i a = m a :=
    preserve m tasks (i := 0) (Nat.zero_le _) a (fun k _ hk => layout.reads k i hk hi a h)
  have field (k : ℕ) (hk : k < 7) : written m tasks i (table+7*i+k) = m (table+7*i+k) :=
    keep _ (.inl ⟨by omega,by omega⟩)
  constructor
  · unfold Task.Stored
    simp only [show written m tasks i (table+7*i)=m (table+7*i) from field 0 (by decide),
      field 1 (by decide),field 2 (by decide),field 3 (by decide),field 4 (by decide),
      field 5 (by decide),field 6 (by decide)]
    exact row
  · constructor
    · intro j
      have hj := j.isLt.trans_eq (CellPacket.descriptors_length _)
      change (written m tasks i ((tasks i).cell.descriptorBase+j.val)).val = _
      rw [keep _ (.inr (.inl ⟨by omega,by omega⟩))]
      exact src.descriptors j
    · intro c hc
      have k (a : ℕ) (lo : c.base ≤ a) (high : a < c.endSource) :
          readings (written m tasks i) a = readings m a :=
        congrArg Fin.val (keep a (.inr (.inr (.inr ⟨c,hc,lo,high⟩))))
      have input := src.chunks c hc
      cases c with
      | words base xs =>
        intro j
        rw [k (base+j.val) (Nat.le_add_right ..) (by simp [CellPacket.Chunk.endSource])]
        exact input j
      | box base h bs =>
        obtain ⟨size,head,body⟩ := input
        refine ⟨size,fun j => ?_,fun j => ?_⟩
        · rw [k (base+j.val) (Nat.le_add_right ..) (by dsimp [CellPacket.Chunk.endSource]; have := j.isLt; omega)]
          exact head j
        · rw [k (base+h+j.val) (by dsimp [CellPacket.Chunk.base]; omega)
            (by dsimp [CellPacket.Chunk.endSource]; have := j.isLt; omega)]
          exact body j
    · intro j hj
      rw [keep _ (.inr (.inr (.inl ⟨by omega,by omega⟩)))]
      exact src.external j hj

/-- At the end of the whole scan the true published registers and all words they name
still equal the output of the corresponding physical task. -/
theorem Allocated.output_words {w table count : ℕ} {tasks : ℕ → Task}
    (layout : Allocated w table count tasks) (m : Memory w) (i : ℕ) (hi : i < count)
    (room : (tasks i).cell.Room w) :
    let t := tasks i
    let mt := written m tasks count
    (mt (t.callRow+1)).val = t.cell.burstBase ∧ (mt (t.callRow+2)).val = (t.cell.burst w).length ∧
      TeamRAM.previous mt (.burst (mt (t.callRow+1)).val (mt (t.callRow+2)).val) = t.cell.burst w := by
  let t := tasks i
  let xs := t.cell.burst w
  let mt := written m tasks count
  have saved (a : ℕ) (ha : (t.cell.burstBase ≤ a ∧ a < t.cell.burstBase+xs.length) ∨
        a = t.callRow+1 ∨ a = t.callRow+2) : mt a = t.publish (t.cell.image (written m tasks i)) a :=
    preserve m tasks (i := i+1) hi a (fun j hj hk => layout.output i j (by omega) hk a ha)
  have baseFit : t.cell.burstBase < 2^w := by
    have size := room.burstFit
    have h : 0 < xs.length := by
      change 0 < (CompactFrame.pack w t.cell.payload).length
      rw [CompactFrame.length_pack,Nat.div_pos_iff]
      have := room.positive; omega
    change t.cell.burstBase + xs.length ≤ 2^w at size
    omega
  have ptr : (mt (t.callRow+1)).val=t.cell.burstBase := by
    rw [saved _ (.inr (.inl rfl)),Task.publish,Function.update_of_ne (by omega),Function.update_self]
    exact DiagonalResidueRAM.word_val _ _ baseFit
  have cnt : (mt (t.callRow+2)).val=xs.length := by
    rw [saved _ (.inr (.inr rfl)),Task.publish,Function.update_self]
    exact DiagonalResidueRAM.word_val _ _ room.countFit
  refine ⟨ptr,cnt,?_⟩
  change TeamRAM.previous mt (.burst (mt (t.callRow+1)).val (mt (t.callRow+2)).val) = xs
  rw [ptr,cnt]
  change List.ofFn (fun k : Fin xs.length => mt (t.cell.burstBase+k.val)) = xs
  have val (k : Fin xs.length) : mt (t.cell.burstBase+k.val) = xs[k] := by
    rw [saved _ (.inl ⟨by omega,by have := k.isLt; omega⟩)]
    have h := layout.self i hi k k.isLt
    rw [Task.publish,Function.update_of_ne h.2,Function.update_of_ne h.1,CellPacket.Task.image]
    exact putWords_read ..
  simp_rw [val]
  exact List.ofFn_getElem ..

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedBatchEntry
section
/-! # Loading the typed argument directory from the live evaluator frame

Slot 30 gives the word width. Slots 89 and 90 hold this team's task array and
its current row count. A zero count falls through without calling a cell writer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM

/-- Fetch the three physical frame operands before any task-array access. -/
def loadDirectory : Code := .block [
  readFrame 40 62 63 30, readFrame 41 62 63 89, readFrame 42 62 63 90]

/-- The native argument-preparation stage on the common evaluator ABI. -/
def entry : Code := .seq loadDirectory scan

/-- The ABI loader visits the actual shared frame and leaves every other word intact. -/
theorem loadDirectory_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (fits : (pub 0).val+90 < 2^w) :
    ∃ es t, Runs pub macros loadDirectory s m es t m ∧ traceCost es ≤ loadDirectory.slots ∧
      (t 40).val=(m ((pub 0).val+30)).val ∧ (t 41).val=(m ((pub 0).val+89)).val ∧
      (t 42).val=(m ((pub 0).val+90)).val := by
  have safe : loadDirectory.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [loadDirectory,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      addressOp,addressOpFits,readings]
    omega
  obtain ⟨es,t,run,cost,h⟩ := loadDirectory.runReadOnly pub macros m s safe
  refine ⟨es,t,run,cost,?_⟩
  change readings t 40=_ ∧ readings t 41=_ ∧ readings t 42=_
  rw [h]
  simp (config := {decide := true}) [loadDirectory,Code.block,readFrame,Code.evalNat,addressOp,readings]

/-- On a populated, allocated task table, the real ABI entry writes every packed
argument and publishes its start and length to the associated owner row. -/
theorem entry_run {w table count : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (tasks : ℕ → Task) (frame : (pub 0).val+90 < 2^w)
    (width : (m ((pub 0).val+30)).val=w) (base : (m ((pub 0).val+89)).val=table)
    (len : (m ((pub 0).val+90)).val=count) (space : table+7*count ≤ 2^w)
    (layout : Allocated w table count tasks)
    (source : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (room : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w) :
    ∃ es t, Runs pub macros entry s m es t (written m tasks count) ∧
      traceCost es ≤ loadDirectory.slots+setup.slots+(∑ j ∈ Finset.range count, rowCharge (fun k => (tasks k).cell.cost w) j)+1 ∧
      Ready table count count t := by
  obtain ⟨gs,u,r,h,hw,hb,hl⟩ := loadDirectory_run pub macros s m frame
  have rows := layout.live m source
  obtain ⟨fs,z,next,hn,hz⟩ := scan_run (pub := pub) (macros := macros) u m tasks (by omega)
    (hw.trans width) (hb.trans base) (hl.trans len) space (fun i hi =>
      ⟨(rows i hi).1,(room i hi).1,(rows i hi).2,(room i hi).2⟩)
  refine ⟨_,z,r.seq next,?_,hz⟩
  rw [show traceCost (gs++fs) = traceCost gs+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
  omega

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskBuilder
section
/-! # Native producer of the compact owned-cell task table

All teams reconstruct the same sparse cell order. A team writes each call's
public owner column, but emits the seven initializer words only for its own
cells. The descriptor bases and ends are two actual inverse-sort lookups.
The live external buffer and its bit length come from the cell-bank directory
and the compiled compact assignment allocation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM Packing.Directory.ISA

/-- Public bases for one execution of the cell-task producer. -/
structure Layout where
  /-- Start of the extended shared frame. -/
  frame : ℕ
  /-- Identity of the executing team. -/
  team : ℕ
  /-- Number of public cell rows. -/
  cells : ℕ
  /-- Number of public cable slots preceding the supplied-width section. -/
  cables : ℕ
  /-- Start of the global three-word owner/call directory. -/
  calls : ℕ
  /-- Start of the two-word owner and supplied-bank rows. -/
  banks : ℕ
  /-- Start of the combined endpoint-offset and supplied-width output. -/
  offsets : ℕ
  /-- Start of this team's compact seven-word initializer task directory. -/
  tasks : ℕ
  /-- Pointer in frame word 92 to the eight fixed allocation parameters. -/
  control : ℕ
  /-- Start of the sorted descriptor word output. -/
  sorted : ℕ
  /-- Padded number of descriptor words, preceding their inverse row ordinals. -/
  padded : ℕ
  /-- Raw ordinal of the first stop marker, after cell starts and all chunk words. -/
  stops : ℕ
  /-- Temporary bit arena for the packet builder. -/
  scratch : ℕ
  /-- Arena of compact bursts retained until the dispatch pass. -/
  bursts : ℕ
  /-- Reserved address span between two scratch starts. -/
  scratchStride : ℕ
  /-- Reserved address span between two burst starts. -/
  burstStride : ℕ
  /-- Array of actual compact report/use tail lengths produced for these cells. -/
  tails : ℕ

/-- Current owner selected by the physical two-word placement table. -/
def Layout.owner (l : Layout) (mem : ℕ → ℕ) (c : ℕ) := mem (l.banks+2*c)

/-- Start of the output owner, argument-address and word-length triple. -/
def Layout.call (l : Layout) (c : ℕ) := l.calls+3*c

/-- The seven task words consumed by the private packet initializer. -/
def Layout.row (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : List ℕ :=
  let inv := l.sorted+l.padded
  [l.sorted+mem (inv+c)+1, l.sorted+mem (inv+(l.stops+c)), mem (l.banks+2*c+1),
    mem (l.offsets+2*l.cables+c)+mem (l.tails+c), l.scratch+l.scratchStride*c,
    l.bursts+l.burstStride*c, l.call c]

/-- Number of owned tasks strictly before the named global cell. -/
def Layout.before (l : Layout) (mem : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | c+1 => l.before mem c + if l.owner mem c = l.team then 1 else 0

/-- Each of the first cells contributes at most one task. -/
theorem Layout.before_le (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : l.before mem c ≤ c := by
  induction c with
  | zero => rfl
  | succ i ih => simp only [before]; split <;> omega

/-- Addresses used to read current ownership, supplied bit length and the two sorted markers. -/
def Layout.inputAt (l : Layout) (c a : ℕ) : Prop :=
  a = l.banks+2*c ∨ a = l.banks+2*c+1 ∨ a = l.offsets+2*l.cables+c ∨
  a = l.sorted+l.padded+c ∨ a = l.sorted+l.padded+(l.stops+c) ∨ a = l.tails+c

/-- Every store of the task directory, owner columns, or final task count. -/
def Layout.outputAt (l : Layout) (a : ℕ) : Prop :=
  (l.tasks ≤ a ∧ a < l.tasks+7*l.cells) ∨ (∃ c < l.cells, a = l.call c) ∨ a = l.frame+90

/-- The actual frame words and the fixed task-builder allocation header. -/
structure Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Frame entries supplied by the placement, bank and call stages. -/
  outer : mem l.frame=l.team ∧ mem (l.frame+7)=l.cables ∧ mem (l.frame+14)=l.calls ∧
    mem (l.frame+15)=l.cells ∧ mem (l.frame+72)=l.banks ∧ mem (l.frame+87)=l.offsets ∧
    mem (l.frame+89)=l.tasks ∧ mem (l.frame+92)=l.control
  /-- The eight allocation words at the indirect control base. -/
  header : mem l.control=l.sorted ∧ mem (l.control+1)=l.padded ∧ mem (l.control+2)=l.stops ∧
    mem (l.control+3)=l.scratch ∧ mem (l.control+4)=l.bursts ∧
    mem (l.control+5)=l.scratchStride ∧ mem (l.control+6)=l.burstStride ∧ mem (l.control+7)=l.tails

/-- Numerical room for all native address arithmetic and separation of task rows from sources. -/
structure Layout.Room (l : Layout) (mem : ℕ → ℕ) (w : ℕ) : Prop where
  /-- Header addresses and constants fit the machine word. -/
  frame : l.frame+112 < 2^w
  /-- The indirect header is readable. -/
  control : l.control+8 < 2^w
  /-- End of the owner/call triples. -/
  calls : l.calls+3*l.cells < 2^w
  /-- End of the two-word owner/bank table. -/
  banks : l.banks+2*l.cells < 2^w
  /-- End of the supplied bit count array. -/
  offsets : l.offsets+2*l.cables+l.cells < 2^w
  /-- All per-cell tail extent words are addressable. -/
  tails : l.tails+l.cells < 2^w
  /-- The supplied width and measured report tail fit on each owned cell. -/
  external : ∀ c < l.cells, l.owner mem c = l.team → mem (l.offsets+2*l.cables+c)+mem (l.tails+c) < 2^w
  /-- One-past-the-end of the compact task table even if every cell belongs to this team. -/
  tasks : l.tasks+7*l.cells < 2^w
  /-- Both descriptor arrays fit the machine word. -/
  sorted : l.sorted+2*l.padded < 2^w
  /-- Start and stop markers are actual rows in the inverse descriptor array. -/
  markers : l.cells ≤ l.stops ∧ l.stops+l.cells ≤ l.padded
  /-- Returned descriptor marker ranks lie in the padded array. -/
  ranks : ∀ c < l.cells, mem (l.sorted+l.padded+c) < l.padded ∧
    mem (l.sorted+l.padded+(l.stops+c)) < l.padded
  /-- Allocated scratch starts fit for all cells. -/
  scratch : l.scratch+l.scratchStride*l.cells < 2^w
  /-- Allocated burst starts fit for all cells. -/
  bursts : l.bursts+l.burstStride*l.cells < 2^w
  /-- Every future read of the cell scan is disjoint from the task producer's stores. -/
  input : ∀ c < l.cells, ∀ a, l.inputAt c a → ¬l.outputAt a
  /-- Owner columns and the frame stay outside the compact task table. -/
  ownerTasks : l.calls+3*l.cells ≤ l.tasks ∨ l.tasks+7*l.cells ≤ l.calls
  /-- The frame stays outside both populated output arrays. -/
  outputs : l.frame+112 ≤ l.calls ∧ l.frame+112 ≤ l.tasks

/-- Fixed small indirect header loads, using register 61 as the control pointer. -/
def controlWord (r : Reg) (f : Word 8) : Code :=
  .block [.constant 63 f, .binary .add 62 61 63, .load r 62]

/-- Fetch the immutable shared frame and header, and initialize both row cursors. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,
  readFrame 4 62 63 0,readFrame 5 62 63 15,readFrame 6 62 63 14,
  readFrame 7 62 63 72,readFrame 8 62 63 87,readFrame 60 62 63 7,
  .binary .mul 60 2 60,.binary .add 8 8 60,
  readFrame 61 62 63 92,controlWord 9 0,controlWord 10 1,.binary .add 10 9 10,
  controlWord 11 2,controlWord 12 3,controlWord 13 4,controlWord 14 5,controlWord 15 6,
  readFrame 16 62 63 89,.publicWord 17 0,.constant 63 90,.binary .add 17 17 63,
  .copy 18 0,.copy 19 0,controlWord 0 7]

/-- Resolve all word fields from the original sparse placement and sorted output.
Only an owned cell combines its supplied width and report tail. The owner is register 21, the task write pointer is 20, and the task words are 24 through 30. -/
def gather : Code := .block [
  .constant 20 7,.binary .mul 20 20 19,.binary .add 20 16 20,
  .binary .mul 31 2 18,.binary .add 31 7 31,.load 21 31,.binary .add 31 31 1,.load 26 31,
  .binary .add 31 10 18,.load 24 31,.binary .add 24 9 24,.binary .add 24 24 1,
  .binary .add 31 11 18,.binary .add 31 10 31,.load 25 31,.binary .add 25 9 25,
  .binary .add 31 8 18,.load 27 31,.binary .add 31 0 18,.load 32 31,
  .ifEq 21 4 (.binary .add 27 27 32) .nop,
  .binary .mul 28 14 18,.binary .add 28 12 28,.binary .mul 29 15 18,.binary .add 29 13 29,
  .binary .mul 30 3 18,.binary .add 30 6 30]

/-- Write a populated seven-word row, then advance the owned-row cursor. -/
def emit : Code := .seq (pushWords [24,25,26,27,28,29,30]) (.binary .add 19 19 1)

/-- Store the selected words and advance the global cell counter. -/
def commitRow : Code := .seq (.store 30 21) (.seq (.ifEq 21 4 emit .nop) (.binary .add 18 18 1))

/-- Publish the global owner and emit the local task exactly for its designated team. -/
def body : Code := .seq gather commitRow

/-- The owner-filtered task producer, including publication of frame word 90. -/
def program : Code := .seq setup (.seq (.whileLt 18 5 body) (.store 17 19))

/-- The first twenty register readings at the boundary of a loop iteration. -/
def Layout.regValue (l : Layout) (i j : ℕ) (r : Reg) : ℕ :=
  [l.tails,1,2,3,l.team,l.cells,l.calls,l.banks,l.offsets+2*l.cables,l.sorted,
    l.sorted+l.padded,l.stops,l.scratch,l.bursts,l.scratchStride,l.burstStride,
    l.tasks,l.frame+90,i,j].getD r.val 0

/-- Values surviving until the next row and the two current row counters. -/
def Layout.Ready (l : Layout) (i j : ℕ) (z : NatState) : Prop :=
  ∀ r : Reg, r.val < 20 → z.reg r = l.regValue i j r

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskMemory
section
/-! # Memory image and ownership of the native task builder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

/-- Natural-word image of a run of consecutive scalar stores. -/
def putNat (mem : ℕ → ℕ) (base : ℕ) : List ℕ → ℕ → ℕ
  | [] => mem
  | v::vs => putNat (Function.update mem base v) (base+1) vs

/-- Stores preserve addresses on either side of their half-open interval. -/
theorem putNat_outside (mem : ℕ → ℕ) (base a : ℕ) (values : List ℕ)
    (h : a < base ∨ base+values.length ≤ a) : putNat mem base values a = mem a := by
  induction values generalizing mem base with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.length_cons] at h
    rw [putNat,ih (Function.update mem base v) (base+1) (by omega),Function.update_of_ne (by omega : a ≠ base)]

/-- Read back a word of the exact emitted row. -/
theorem putNat_read (mem : ℕ → ℕ) (base : ℕ) (values : List ℕ) (i : Fin values.length) :
    putNat mem base values (base+i.val) = values[i] := by
  induction values generalizing mem base with
  | nil => exact i.elim0
  | cons v vs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero,Nat.add_zero,putNat]
      rw [putNat_outside _ _ _ _ (Or.inl (by omega)),Function.update_self]
      rfl
    · simpa [putNat,Nat.add_assoc,Nat.add_comm 1] using ih (Function.update mem base v) (base+1) j

/-- Chronological shared-memory image through all cells before the given cursor. -/
def Layout.image (l : Layout) (original : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => original
  | c+1 =>
    let m := Function.update (l.image original c) (l.call c) (l.owner original c)
    if l.owner original c = l.team then putNat m (l.tasks+7*l.before original c) (l.row original c) else m

/-- Exact native image after publishing the populated task count. -/
def Layout.published (l : Layout) (mem : ℕ → ℕ) : ℕ → ℕ :=
  Function.update (l.image mem l.cells) (l.frame+90) (l.before mem l.cells)

private theorem row_len (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : (l.row mem c).length = 7 := rfl

/-- Any address not reserved for this stage is still present at every iteration. -/
theorem Layout.image_outside (l : Layout) (mem : ℕ → ℕ) (i : ℕ) (hi : i ≤ l.cells)
    (a : ℕ) (h : ¬l.outputAt a) : l.image mem i a = mem a := by
  induction i with
  | zero => rfl
  | succ c ih =>
    have hc : c < l.cells := by omega
    have old : a ≠ l.call c := fun hh => h (Or.inr (Or.inl ⟨c,hc,hh⟩))
    have region : a < l.tasks ∨ l.tasks+7*l.cells ≤ a := by
      by_contra! hn
      exact h (Or.inl hn)
    have hj := l.before_le mem c
    rw [image]
    split
    · rw [putNat_outside _ _ _ _ (by rw [row_len]; omega),Function.update_of_ne old,ih (by omega)]
    · rw [Function.update_of_ne old,ih (by omega)]

/-- The actual addresses consulted by a cell gather still have their original values. -/
theorem Layout.image_input {w : ℕ} (l : Layout) (mem : ℕ → ℕ) (room : l.Room mem w)
    {i c a : ℕ} (hi : i ≤ l.cells) (hc : c < l.cells) (ha : l.inputAt c a) :
    l.image mem i a = mem a := l.image_outside mem i hi a (room.input c hc a ha)

/-- A previously emitted task remains strictly before all subsequent task starts. -/
theorem Layout.before_strict (l : Layout) (mem : ℕ → ℕ) {i j : ℕ} (h : i < j) (ho : l.owner mem i = l.team) :
    l.before mem i < l.before mem j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i = j
    · subst j; simp [before,ho]
    · exact (ih (by omega)).trans_le (by rw [before]; omega)

private theorem ownerOutside {w : ℕ} (l : Layout) {mem : ℕ → ℕ} (room : l.Room mem w)
    {c i : ℕ} (hc : c < l.cells) (hi : i < l.cells) :
    l.call c < l.tasks+7*l.before mem i ∨ l.tasks+7*l.before mem i+7 ≤ l.call c := by
  have := l.before_le mem i
  rcases room.ownerTasks with h|h <;> unfold Layout.call <;> omega

/-- All global call rows receive the actual owner, including rows owned by another team. -/
theorem Layout.image_owner {w : ℕ} (l : Layout) (mem : ℕ → ℕ) (room : l.Room mem w)
    {c i : ℕ} (hc : c < i) (hi : i ≤ l.cells) : l.image mem i (l.call c) = l.owner mem c := by
  induction i with
  | zero => omega
  | succ i ih =>
    have stable := ownerOutside l room (c := c) (i := i) (by omega) (by omega)
    rw [image]
    split
    · rw [putNat_outside _ _ _ _ (by rwa [row_len])]
      by_cases eq : c=i
      · subst c; exact Function.update_self ..
      · rw [Function.update_of_ne (by unfold Layout.call; omega : l.call c ≠ l.call i),ih (by omega) (by omega)]
    · by_cases eq : c=i
      · subst c; exact Function.update_self ..
      · rw [Function.update_of_ne (by unfold Layout.call; omega : l.call c ≠ l.call i),ih (by omega) (by omega)]

/-- Read any word of a previously emitted seven-word row in the compact local table. -/
theorem Layout.image_word {w : ℕ} (l : Layout) (mem : ℕ → ℕ) (room : l.Room mem w)
    {c i : ℕ} (hc : c < i) (hi : i ≤ l.cells) (ho : l.owner mem c=l.team) (b : Fin 7) :
    l.image mem i (l.tasks+7*l.before mem c+b.val) = (l.row mem c)[b.val]'(by rw [row_len]; exact b.isLt) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have size := l.before_le mem c
    have idx := b.isLt
    have apart : l.tasks+7*l.before mem c+b.val ≠ l.call i := by
      rcases room.ownerTasks with ha|ha <;> unfold Layout.call <;> omega
    by_cases eq : c = i
    · subst i
      rw [image,ite_eq_left ho]
      exact putNat_read _ _ (l.row mem c) ⟨b.val,by rw [row_len]; exact b.isLt⟩
    · have lt := l.before_strict mem (show c < i by omega) ho
      rw [image]
      split
      · rw [putNat_outside _ _ _ _ (Or.inl (by omega)),Function.update_of_ne apart,ih (by omega) (by omega)]
      · rw [Function.update_of_ne apart,ih (by omega) (by omega)]

/-- Every populated local task index is produced by an owned global cell. -/
theorem Layout.before_surjective (l : Layout) (mem : ℕ → ℕ) {i j : ℕ} (hj : j < l.before mem i) :
    ∃ c < i, l.owner mem c=l.team ∧ l.before mem c=j := by
  induction i with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ i ih =>
    by_cases prev : j < l.before mem i
    · obtain ⟨c,hc,hh⟩ := ih prev
      exact ⟨c,by omega,hh⟩
    · have own : l.owner mem i=l.team := by by_contra hn; simp [before,hn,prev] at hj
      have := by simpa [before,own] using hj
      exact ⟨i,by omega,own,by omega⟩

/-- Unique owned global cell at every emitted task ordinal. -/
theorem Layout.before_unique (l : Layout) (mem : ℕ → ℕ) {i j : ℕ} (hj : j < l.before mem i) :
    ∃! c, c < i ∧ l.owner mem c=l.team ∧ l.before mem c=j := by
  obtain ⟨c,hc,ho,he⟩ := l.before_surjective mem hj
  refine ⟨c,⟨hc,ho,he⟩,?_⟩
  rintro d ⟨_,hd,hj'⟩
  rcases lt_trichotomy d c with h|h|h
  · have := l.before_strict mem h hd; omega
  · exact h
  · have := l.before_strict mem h ho; omega

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskGather
section
/-! # Reading a typed initializer row from the actual sorted descriptor return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM

/-- The part of shared memory observed by one row gather. -/
def Layout.Reads (l : Layout) (original mem : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ a, l.inputAt i a → mem a = original a

/-- Computed output fields of a gather, retaining the immutable low register bank. -/
structure Layout.Gathered (l : Layout) (original : ℕ → ℕ) (i j : ℕ) (z : NatState) : Prop where
  /-- The row cursors and base registers. -/
  ready : l.Ready i j z
  /-- Next compact seven-word start. -/
  next : z.reg 20 = l.tasks+7*j
  /-- Public owner used for the native comparison. -/
  owner : z.reg 21 = l.owner original i
  /-- Exact seven words consumed by the packet initializer. -/
  fields : l.owner original i=l.team → [24,25,26,27,28,29,30].map z.reg = l.row original i
  /-- Address of the global owner column. -/
  call : z.reg 30 = l.call i

private theorem observed (l : Layout) (mem : ℕ → ℕ) (i : ℕ) (z : NatState) (hs : l.Reads mem z.mem i) :
    z.mem (l.banks+2*i) = mem (l.banks+2*i) ∧
    z.mem (l.banks+2*i+1) = mem (l.banks+2*i+1) ∧
    z.mem (l.offsets+2*l.cables+i) = mem (l.offsets+2*l.cables+i) ∧
    z.mem (l.sorted+l.padded+i) = mem (l.sorted+l.padded+i) ∧
    z.mem (l.sorted+l.padded+(l.stops+i)) = mem (l.sorted+l.padded+(l.stops+i)) ∧ z.mem (l.tails+i) = mem (l.tails+i) :=
  ⟨hs _ (.inl rfl),hs _ (.inr (.inl rfl)),hs _ (.inr (.inr (.inl rfl))),
    hs _ (.inr (.inr (.inr (.inl rfl)))),hs _ (.inr (.inr (.inr (.inr (.inl rfl))))),hs _ (.inr (.inr (.inr (.inr (.inr rfl)))))⟩

set_option maxHeartbeats 1600000 in
/-- All seven output columns are arithmetic and addressed loads of the current input rows. -/
theorem gather_eval (l : Layout) (mem : ℕ → ℕ) (pub : Arg → ℕ) (i j : ℕ) (z : NatState)
    (hr : l.Ready i j z) (hs : l.Reads mem z.mem i) :
    l.Gathered mem i j (gather.fixedEval pub z) ∧ (gather.fixedEval pub z).mem = z.mem := by
  have hv := hr
  unfold Layout.Ready at hv
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := observed l mem i z hs
  refine ⟨⟨fun r h => (Code.fixedEval_protected gather pub z (by decide) r h).trans (hr r h),?_,?_,?_,?_⟩,?_⟩
  all_goals by_cases own : mem (l.banks+2*i)=l.team <;> simp (config := {decide:=true}) [gather,Code.block,Code.fixedEval,Code.evalNat,own,
    addressOp,hv,Layout.regValue,Layout.owner,Layout.call,Layout.row,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
/-- Every actual pointer and intermediate product is within the machine word. -/
theorem gather_safe {w : ℕ} (l : Layout) (mem : ℕ → ℕ) (room : l.Room mem w)
    (pub : Arg → ℕ) (i j : ℕ) (z : NatState) (hi : i < l.cells) (hj : j ≤ i)
    (hr : l.Ready i j z) (hs : l.Reads mem z.mem i) :
    gather.fixedSafe w pub z := by
  unfold Layout.Ready at hr
  obtain ⟨h1,_,h3,h4,h5,h6⟩ := observed l mem i z hs
  obtain ⟨rank0,rank1⟩ := room.ranks i hi
  have := room.frame
  have := room.calls
  have := room.banks
  have := room.tails
  have := room.offsets
  have := room.tasks
  have := room.sorted
  have := room.markers
  have ss := Nat.mul_le_mul_left l.scratchStride hi.le
  have sb := Nat.mul_le_mul_left l.burstStride hi.le
  have := room.scratch
  have := room.bursts
  by_cases own : mem (l.banks+2*i)=l.team
  · have extent := room.external i hi own
    simp (config := {decide:=true}) [gather,Code.block,Code.fixedEval,Code.fixedSafe,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,hr,Layout.regValue,h1,h3,h4,h5,h6,own]
    omega
  · simp (config := {decide:=true}) [gather,Code.block,Code.fixedEval,Code.fixedSafe,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,hr,Layout.regValue,h1,h3,h4,h5,h6,own]
    omega

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Fused.B0267
section


-- SOURCE OAI.Computability.BorderVNP.CellGeneratorWire
section
/-! # Compact private serialization and dynamic charges of sparse command generators

Sequences concatenate records. A loop contains its bound and one stored body. Branch records
store both alternatives while the execution charge visits only the chosen one. Fixed reads
are encoded as binary literal addresses and converted to unary only inside the private call.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting.StackLanguage

/-- An encoded address node in a compact private record. -/
def exprBits (d : ℕ) (e : NatExpr) := Coding.code (Address.pack d e)

/-- A compact command record sequence, prior to record framing. -/
def wire (d : ℕ) : Stmt → List (List Bool)
  | .nil => []
  | .seq a b => wire d a ++ wire d b
  | .fixed (.read k) => [[false,false,true] ++ exprBits d (.lit k)]
  | .fixed o => [[false,false,false] ++ o.bits]
  | .read e => [[false,false,true] ++ exprBits d e]
  | .bit v i => [[false,true] ++ Coding.code (Address.pack d v,Address.pack d i)]
  | .loop e b => [[true,false] ++ Loop.payload (exprBits d e) (records (wire d b))]
  | .ifEq a b y n => [[true,true] ++ branchPayload (exprBits d (difference a b))
      (records (wire d y)) (records (wire d n))]

/-- The actual compact generator argument at the outer RAM/private-tape boundary. -/
def serialized (d : ℕ) (s : Stmt) : List Bool := records (wire d s)

/-- A command's compact input, its actual generated instruction bits, and an upper bound
on the native stack work of this invocation of the installed command handler. -/
structure Job where
  /-- One compact command payload. -/
  input : List Bool
  /-- The chronological elementary instruction bits generated by this invocation. -/
  output : List Bool
  /-- Time of the command handler before including the outer record scan. -/
  ticks : ℕ

/-- Charge of a sparse list of command invocations, including input record framing. -/
def scanCost (js : List Job) : ℕ :=
  (js.map (fun j => 2*(7*j.input.length+10)+j.ticks+1)).sum+1

/-- Dynamic time bounds of the two fixed binary expression procedures. -/
structure Clocks where
  /-- Evaluate one expression on the lexical environment. -/
  expr : NatExpr → List ℕ → ℕ
  /-- Extract one binary digit at an expression-specified offset. -/
  bit : NatExpr → NatExpr → List ℕ → ℕ

def fixedJob (o : Op) : Job :=
  ⟨[false,false,false] ++ o.bits, o.bits, 3+4*o.bits.length+2⟩

def readJob (cl : Clocks) (d : ℕ) (e : NatExpr) (env : List ℕ) : Job :=
  let n := e.eval env
  ⟨[false,false,true] ++ exprBits d e, (Op.read n).bits,
    3+cl.expr e env + (7*n+8)*n.bits.length+4*n+9⟩

/-- Dynamic account of the private visits to a sparse program. It is a cost specification;
the tape input is always the compact `serialized` representation. -/
def jobs (cl : Clocks) (d : ℕ) : Stmt → List ℕ → List Job
  | .nil, _ => []
  | .seq a b, env => jobs cl d a env ++ jobs cl d b env
  | .fixed (.read k), env => [readJob cl d (.lit k) env]
  | .fixed o, _ => [fixedJob o]
  | .read a, env => [readJob cl d a env]
  | .bit v i, env => [⟨[false,true] ++ Coding.code (Address.pack d v, Address.pack d i),
      (Op.literal ((v.eval env).testBit (i.eval env))).bits, 2 + cl.bit v i env⟩]
  | .loop a b, env =>
    let e := exprBits d a
    let body := serialized d b
    let n := a.eval env
    [⟨[true,false] ++ Loop.payload e body, stream ((Stmt.loop a b).expand env),
      2+Loop.overheadDispatch e body n+cl.expr a env+
        Loop.sweepCost body (Coding.code env) (fun i => scanCost (jobs cl d b (i::env))) 0 n⟩]
  | .ifEq a b y n, env =>
    let e := difference a b
    let yes := serialized d y
    let no := serialized d n
    let c := if a.eval env = b.eval env then scanCost (jobs cl d y env) else scanCost (jobs cl d n env)
    [⟨[true,true] ++ branchPayload (exprBits d e) yes no, stream ((Stmt.ifEq a b y n).expand env),
      2+cl.expr e env+c+Branch.overhead (exprBits d e) yes no (e.eval env).bits⟩]

/-- Runtime counters change the expansion and costs, while the sparse description depends
only on the input generator. -/
theorem job_inputs (cl : Clocks) (d : ℕ) (s : Stmt) (env : List ℕ) :
    (jobs cl d s env).map Job.input = wire d s := by
  induction s generalizing env with
  | fixed o => cases o <;> rfl
  | seq a b iha ihb => simp [jobs,wire,iha,ihb]
  | _ => rfl

/-- The chronological concatenation of dynamic command outputs is the full emitted bytecode. -/
theorem job_outputs (cl : Clocks) (d : ℕ) (s : Stmt) (env : List ℕ) :
    (jobs cl d s env).flatMap Job.output = stream (s.expand env) := by
  induction s generalizing env with
  | fixed o => cases o <;> simp [jobs,readJob,fixedJob,stream,Stmt.expand,NatExpr.eval]
  | seq a b iha ihb => simp [jobs,Stmt.expand,iha,ihb,stream]
  | loop | ifEq => simp [jobs]
  | nil | read | bit => simp [jobs,readJob,Stmt.expand,stream]

end CellMacro.Generator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellGeneratorMachine
section
/-! # The private sparse command generator on finite named stacks

Its finite control depends on the permitted address and block nesting depths. Input fields,
copy counts, site metadata and profile descriptors stay on the tapes. Only a selected
conditional child runs. Repetition calls its stored body in ascending occurrence order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape CellSparse RationalHitting.StackLanguage

/-- Actual binary arithmetic clocks of the installed address and bit procedures. -/
noncomputable def clocks (d : ℕ) : Clocks where
  expr a env := (evalClock d).eval ((Coding.code (Address.pack d a,env)).length+1)
  bit v i env := (bitClock d).eval ((Coding.code ((Address.pack d v,Address.pack d i),env)).length+1)

def reject : Fragment IO := .plain (.ofRoutine (.halt false))

noncomputable def leaves (d : ℕ) : Fragment IO :=
  Fragment.select .row (Fragment.select .row fixedLeaf (readLeaf (eval d))) (bitLeaf d)

/-- Finite command dispatcher. The two nested constructs can call only the next smaller
nesting depth, while a sequence has no effect on that depth. -/
noncomputable def handler (d : ℕ) : ℕ → Fragment IO
  | 0 => Fragment.select .row (leaves d) reject
  | h+1 => let child := scan (handler d h)
           Fragment.select .row (leaves d) (Fragment.select .row
             (Loop.dispatch (eval d) child) (Branch.dispatch (eval d) child))

/-- Executable fixed private generator on compact framed input. -/
noncomputable def generate (d h : ℕ) : Fragment IO := scan (handler d h)

private theorem set_input (r e o z : List Bool) :
    Function.update (io r e o) .row z = io z e o := by funext i; cases i <;> simp [io]

private theorem zeroTag {lo hi : Fragment IO} {r env out emitted : List Bool} {t : ℕ}
    (h : lo.Runs t (io r env out) (io [] env emitted)) :
    (Fragment.select .row lo hi).Runs (t+1) (io (false::r) env out) (io [] env emitted) := by
  apply Fragment.runs_select_false (s := io (false::r) env out) rfl
  rwa [set_input]

private theorem oneTag {lo hi : Fragment IO} {r env out emitted : List Bool} {t : ℕ}
    (h : hi.Runs t (io r env out) (io [] env emitted)) :
    (Fragment.select .row lo hi).Runs (t+1) (io (true::r) env out) (io [] env emitted) := by
  apply Fragment.runs_select_true (s := io (true::r) env out) rfl
  rwa [set_input]

private theorem low {d h t : ℕ} {r env out emitted : List Bool}
    (hr : (leaves d).Runs t (io r env out) (io [] env emitted)) :
    (handler d h).Runs (t+1) (io (false::r) env out) (io [] env emitted) := by
  cases h <;> exact zeroTag hr

def checked (d h : ℕ) (env : List ℕ) (j : Job) : Prop :=
  ∀ acc, ∃ t ≤ j.ticks, (handler d h).Runs t (io j.input (Coding.code env) acc)
    (io [] (Coding.code env) (j.output.reverse ++ acc))

private theorem scan_checked {d h : ℕ} {s : Stmt} {env : List ℕ} (acc : List Bool)
    (ok : ∀ j ∈ jobs (clocks d) d s env, checked d h env j) :
    ∃ t ≤ scanCost (jobs (clocks d) d s env),
      (generate d h).Runs t (io (serialized d s) (Coding.code env) acc)
        (io [] (Coding.code env) ((stream (s.expand env)).reverse ++ acc)) := by
  obtain ⟨t, ht, hr⟩ := scan_run (handler d h) Job.input Job.output Job.ticks (Coding.code env)
    (jobs (clocks d) d s env) acc ok
  rw [job_inputs, job_outputs] at hr
  exact ⟨t,ht,hr⟩

private theorem fixed_ok (d h : ℕ) (env : List ℕ) (o : Op) :
    checked d h env ⟨[false,false,false] ++ o.bits,o.bits,3+4*o.bits.length+2⟩ := by
  intro out
  obtain ⟨t,ht,hr⟩ := fixedLeaf_run o.bits (Coding.code env) out
  exact ⟨t+1+1+1, show t+1+1+1 ≤ 3+4*o.bits.length+2 by omega, low (zeroTag (zeroTag hr))⟩

private theorem read_ok (d h : ℕ) (a : NatExpr) (env : List ℕ) (ha : Address.depth a ≤ d) :
    ∀ j ∈ jobs (clocks d) d (.read a) env, checked d h env j := by
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  intro out
  obtain ⟨e,he,run⟩ := eval_run d a env out ha
  obtain ⟨t,ht,hr⟩ := readLeaf_run (eval d) (exprBits d a) (Coding.code env) out (a.eval env) run
  refine ⟨t+1+1+1, ?_, low (zeroTag (oneTag hr))⟩
  change t+1+1+1 ≤ 3+_+(7*(a.eval env)+8)*(a.eval env).bits.length+4*(a.eval env)+9
  change e ≤ (clocks d).expr a env at he
  omega

private theorem all_checked (d h : ℕ) (s : Stmt) (env : List ℕ) (hs : s.FitsDepth d h) :
    ∀ j ∈ jobs (clocks d) d s env, checked d h env j := by
  induction s generalizing h env with
  | nil => simp [jobs]
  | fixed o =>
    cases o with
    | read k => exact read_ok d h (.lit k) env (Nat.zero_le _)
    | literal b | guess | nand | guard | sign =>
      intro j hj; obtain rfl := List.mem_singleton.mp hj; exact fixed_ok d h env _
  | read a => exact read_ok d h a env hs
  | bit v i =>
    intro j hj; obtain rfl := List.mem_singleton.mp hj
    intro acc
    obtain ⟨t,ht,hr⟩ := bitLeaf_run d v i env acc hs.1 hs.2
    refine ⟨t+1+1, ?_, low (oneTag hr)⟩
    change t+1+1 ≤ 2+(clocks d).bit v i env
    change t ≤ (clocks d).bit v i env at ht
    omega
  | seq a b iha ihb =>
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact iha _ env hs.1 j h
    · exact ihb _ env hs.2 j h
  | loop a b ih =>
    obtain ⟨hh, ha, hb⟩ := hs
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    intro j hj; obtain rfl := List.mem_singleton.mp hj
    intro acc
    obtain ⟨e,he,evalRun⟩ := eval_run d a env acc ha
    let emit (i : ℕ) := stream (b.expand (i::env))
    let cost (i : ℕ) := scanCost (jobs (clocks d) d b (i::env))
    have child (i : ℕ) (_hi : i < a.eval env) (out : List Bool) :
        ∃ t ≤ cost i, (generate d h).Runs t (io (serialized d b) (codeWord i.bits ++ Coding.code env) out)
          (io [] (codeWord i.bits ++ Coding.code env) ((emit i).reverse ++ out)) :=
      scan_checked out (ih h (i::env) hb)
    obtain ⟨t,ht,hr⟩ := Loop.dispatch_run (eval d) (generate d h) (exprBits d a) (serialized d b)
      (Coding.code env) acc (a.eval env) emit cost evalRun child
    have hemit : (List.range (a.eval env)).flatMap emit = stream ((Stmt.loop a b).expand env) := by
      simp [Stmt.expand,emit,stream,List.flatMap_assoc]
    rw [hemit] at hr
    refine ⟨t+1+1, ?_, oneTag (zeroTag hr)⟩
    change t+1+1 ≤ 2+Loop.overheadDispatch (exprBits d a) (serialized d b) (a.eval env)+
      (clocks d).expr a env+Loop.sweepCost (serialized d b) (Coding.code env) cost 0 (a.eval env)
    change e ≤ (clocks d).expr a env at he
    omega
  | ifEq a b y n ihy ihn =>
    obtain ⟨hh, hd, hy, hn⟩ := hs
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    intro j hj; obtain rfl := List.mem_singleton.mp hj
    intro acc
    let branch := Stmt.ifEq a b y n
    let answer := (stream (branch.expand env)).reverse ++ acc
    let c := if a.eval env = b.eval env then scanCost (jobs (clocks d) d y env)
      else scanCost (jobs (clocks d) d n env)
    have choice : ∃ t ≤ c, (generate d h).Runs t
        (io (if a.eval env = b.eval env then serialized d y else serialized d n) (Coding.code env) acc)
        (io [] (Coding.code env) answer) := by
      by_cases eq : a.eval env = b.eval env
      · simpa only [c,answer,branch,Stmt.expand,eq,ite_true] using
          scan_checked acc (ihy h env hy)
      · simpa only [c,answer,branch,Stmt.expand,eq,ite_false] using
          scan_checked acc (ihn h env hn)
    obtain ⟨tc,htc,hc⟩ := choice
    obtain ⟨t,ht,hr⟩ := Branch.eval_dispatch d (generate d h) a b env (serialized d y)
      (serialized d n) acc answer hd hc
    refine ⟨t+1+1, ?_, oneTag (oneTag hr)⟩
    change t+1+1 ≤ 2+(clocks d).expr (difference a b) env+c+Branch.overhead _ _ _ _
    change t ≤ (clocks d).expr (difference a b) env+tc+Branch.overhead _ _ _ _ at ht
    dsimp only [exprBits]
    omega

/-- The actual fixed finite private generator expands every compact input satisfying its
declared syntax depths into exactly the required chronological instruction stream, within
the sum of the individual field, iteration, and command scan bounds. -/
theorem generate_run (d h : ℕ) (s : Stmt) (env : List ℕ) (out : List Bool) (hs : s.FitsDepth d h) :
    ∃ t ≤ scanCost (jobs (clocks d) d s env), (generate d h).Runs t
      (io (serialized d s) (Coding.code env) out)
      (io [] (Coding.code env) ((stream (s.expand env)).reverse ++ out)) :=
  scan_checked out (all_checked d h s env hs)

end CellMacro.Generator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSerializedLength
section
/-! # Length of the sparse program actually consumed by the private machine

The serialized record stream keeps one copy of each loop body, and one copy of each
branch. Framing multiplies length only when a program crosses a control level.
Sequences are simply concatenated, independent of their nesting.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting.StackLanguage

/-- Concatenating two command directories concatenates their framed streams. -/
theorem records_append (s t : List (List Bool)) : records (s++t) = records s ++ records t := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [records, ih]

private theorem single_length (w : List Bool) : (records [w]).length = 2*w.length+2 := by
  simp [records, codeWord_length, Nat.add_assoc]

private theorem bounded_expr (d M J : ℕ) (e : NatExpr) (hm : e.field ≤ M) (hj : e.lexical ≤ J) :
    (exprBits d e).length ≤ 64^(d+1)*(1+M.size+J) :=
  (Address.pack_length d e).trans (Nat.mul_le_mul_left _ (by have := Nat.size_le_size hm; omega))

private theorem bounded_stream (d M J : ℕ) (s : Stmt) (h : ℕ)
    (fit : s.FitsDepth d h) (hf : s.field ≤ M) (hj : s.lexical ≤ J) :
    (serialized d s).length ≤ (16^(h+1)*(64^(d+1)*(1+M.size+J)))*s.mass := by
  let B := 64^(d+1)*(1+M.size+J)
  have hB : 2 ≤ B := by
    have hpow : 64^1 ≤ 64^(d+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul (show 2 ≤ 64^(d+1) by norm_num at hpow; omega) (show 1 ≤ 1+M.size+J by omega)
    simpa [B] using this
  have hframe (k : ℕ) : 16*B ≤ 16^(k+1)*B := by
    have hh : 16^1 ≤ 16^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mul_le_mul_right B (by simpa using hh)
  have addr (e : NatExpr) (hm : e.field ≤ M) (he : e.lexical ≤ J) : (exprBits d e).length ≤ B :=
    bounded_expr d M J e hm he
  change (serialized d s).length ≤ (16^(h+1)*B)*s.mass
  induction s generalizing h with
  | nil => simp [serialized,wire,records,Stmt.mass]
  | fixed op =>
    cases op <;> simp only [serialized, wire, Stmt.mass, single_length, List.length_append,
      List.length_cons, List.length_nil, Op.bits, Nat.mul_one] at *
    case read k =>
      have := addr (.lit k) hf (Nat.zero_le _)
      have := hframe h
      omega
    all_goals have := hframe h; omega
  | read e =>
    have := addr e hf hj
    have := hframe h
    simp only [serialized, wire, single_length, List.length_append, List.length_cons,
      List.length_nil, Stmt.mass, Nat.mul_add, Nat.mul_one]
    omega
  | bit a b =>
    have ha := addr a (max_le_iff.mp hf).1 (max_le_iff.mp hj).1
    have hb := addr b (max_le_iff.mp hf).2 (max_le_iff.mp hj).2
    have := hframe h
    simp only [serialized, wire, single_length, List.length_append, List.length_cons,
      List.length_nil, Stmt.mass, Nat.mul_add, Nat.mul_one, prod_code_length]
    unfold exprBits at ha hb
    omega
  | seq a b ia ib =>
    have ha := ia h fit.1 (max_le_iff.mp hf).1 (max_le_iff.mp hj).1
    have hb := ib h fit.2 (max_le_iff.mp hf).2 (max_le_iff.mp hj).2
    simp only [serialized, wire, records_append, List.length_append, Stmt.mass, Nat.mul_add, Nat.mul_one] at *
    omega
  | loop e s ih =>
    cases h with
    | zero => exact (Nat.lt_irrefl 0 fit.1).elim
    | succ h =>
      have ha := addr e (max_le_iff.mp hf).1 (max_le_iff.mp hj).1
      have hs := ih h fit.2.2 (max_le_iff.mp hf).2 (max_le_iff.mp hj).2
      have := hframe h
      simp only [serialized, wire, single_length, List.length_append, List.length_cons,
        List.length_nil, Loop.payload, codeWord_length, Stmt.mass, Nat.mul_add, Nat.mul_one] at *
      rw [pow_succ (16 : ℕ) (h+1), Nat.mul_right_comm (16^(h+1)) 16 B,
        Nat.mul_comm (16^(h+1)*B) 16]
      simp only [Nat.mul_assoc] at hs ⊢
      omega
  | ifEq a b s t ihs iht =>
    cases h with
    | zero => exact (Nat.lt_irrefl 0 fit.1).elim
    | succ h =>
      have hab := addr (difference a b) (by rw [difference_field]; exact (max_le_iff.mp hf).1)
        (by rw [difference_lexical]; exact (max_le_iff.mp hj).1)
      have hs := ihs h fit.2.2.1 (max_le_iff.mp (max_le_iff.mp hf).2).1
        (max_le_iff.mp (max_le_iff.mp hj).2).1
      have ht := iht h fit.2.2.2 (max_le_iff.mp (max_le_iff.mp hf).2).2
        (max_le_iff.mp (max_le_iff.mp hj).2).2
      have := hframe h
      simp only [serialized, wire, single_length, List.length_append, List.length_cons,
        List.length_nil, branchPayload, codeWord_length, Stmt.mass, Nat.mul_add, Nat.mul_one] at *
      rw [pow_succ (16 : ℕ) (h+1), Nat.mul_right_comm (16^(h+1)) 16 B,
        Nat.mul_comm (16^(h+1)*B) 16]
      simp only [Nat.mul_assoc] at hs ht ⊢
      omega

/-- Binary size of the entire compact record stream used by the actual finite dispatcher. -/
theorem serialized_length (d h : ℕ) (s : Stmt) (fit : s.FitsDepth d h) :
    (serialized d s).length ≤ (16^(h+1)*64^(d+1))*s.mass*(1+s.field.size+s.lexical) := by
  have H := bounded_stream d s.field s.lexical s h fit le_rfl le_rfl
  convert H using 1
  ring

end CellMacro.Generator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellVisitClock
section
/-! # Uniform binary cost of arithmetic during private command expansion

All occurrences use the same expression and bit procedures at fixed arithmetic depth.
A bounded lexical environment contributes only its framed binary digits to their input.
A single polynomial clock bounds both procedures, their argument lengths, and the digits
of every intermediate address returned to the branch or loop dispatcher.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting RationalHitting.StackLanguage

/-- Binary width available to one visit. Lexical variable indices use unary fields. -/
def visitWidth (M U J : ℕ) := 1+M.size+U.size+J

/-- Size multiplier for a two-expression record and its lexical environment. -/
def visitScale (d h : ℕ) := 6*64^(d+1)+3*h+4

/-- A common time polynomial in the binary width, fixed before any actual command is read. -/
noncomputable def visitClock (d h : ℕ) : TimeBound :=
  (.variable + evalClock d + bitClock d).comp (.const (visitScale d h) * .variable)

/-- Every lexical word is framed separately, including a zero loop counter. -/
theorem env_length (env : List ℕ) (h U : ℕ) (he : env.length ≤ h) (hu : ∀ i ∈ env, i ≤ U) :
    (Coding.code env).length ≤ h*(2*U.size+1) := by
  apply (listCode_length_le Nat.bits env U.size ?_).trans (Nat.mul_le_mul_right _ he)
  intro i hi
  simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (hu i hi)

private theorem argument_bounds {d h M U J : ℕ} {env : List ℕ} (he : env.length ≤ h)
    (hu : ∀ i ∈ env, i ≤ U) (a b : NatExpr) (ha : a.field ≤ M) (hb : b.field ≤ M)
    (ja : a.lexical ≤ J) (jb : b.lexical ≤ J) :
    (Coding.code (Address.pack d a,env)).length+1 ≤ visitScale d h * visitWidth M U J ∧
      (Coding.code ((Address.pack d a,Address.pack d b),env)).length+1 ≤ visitScale d h * visitWidth M U J := by
  let W := visitWidth M U J
  have aB (e : NatExpr) (hf : e.field ≤ M) (hj : e.lexical ≤ J) :
      (Coding.code (Address.pack d e)).length ≤ 64^(d+1)*W :=
    (Address.pack_length d e).trans (Nat.mul_le_mul_left _ (by
      have := Nat.size_le_size hf; dsimp [W,visitWidth]; omega))
  have h₁ := aB a ha ja
  have h₂ := aB b hb jb
  have hs := (env_length env h U he hu).trans (Nat.mul_le_mul_left h (show 2*U.size+1 ≤ 3*W by
    dsimp [W,visitWidth]; omega))
  have Wpos : 1 ≤ W := by dsimp [W,visitWidth]; omega
  rw [← Nat.mul_assoc, Nat.mul_comm h 3, Nat.mul_assoc] at hs
  change _ ≤ (6*64^(d+1)+3*h+4)*W ∧ _ ≤ (6*64^(d+1)+3*h+4)*W
  simp only [prod_code_length,Nat.add_mul,Nat.mul_assoc]
  omega

private theorem expr_value_le (d : ℕ) (e : NatExpr) (env : List ℕ) (hd : Address.depth e ≤ d) :
    (e.eval env).bits.length ≤ (clocks d).expr e env := by
  let p := (Address.machine d).choose
  have bound := p.size (Address.pack d e,env)
  rw [Address.eval_pack e env hd] at bound
  apply bound.trans
  change p.bound.eval _ ≤ (pairClock p).eval _
  simp only [pairClock,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_variable,TimeBound.eval_numeral]
  omega

/-- One visited expression has bounded input length, bounded clock, and a bounded binary result. -/
theorem expression_visit {d h M U J : ℕ} {env : List ℕ} (he : env.length ≤ h)
    (hu : ∀ i ∈ env, i ≤ U) (e : NatExpr) (hd : Address.depth e ≤ d) (hf : e.field ≤ M)
    (hj : e.lexical ≤ J) :
    (Coding.code (Address.pack d e,env)).length+1 ≤ (visitClock d h).eval (visitWidth M U J) ∧
    (clocks d).expr e env ≤ (visitClock d h).eval (visitWidth M U J) ∧
    (e.eval env).bits.length ≤ (visitClock d h).eval (visitWidth M U J) := by
  have input := (argument_bounds (d := d) he hu e e hf hf hj hj).1
  have cost := (evalClock d).monotone input
  have value := expr_value_le d e env hd
  change _ ≤ (evalClock d).eval _ at value
  simp only [visitClock,TimeBound.eval_comp,TimeBound.eval_add,TimeBound.eval_variable,
    TimeBound.eval_mul,TimeBound.eval_const,clocks]
  omega

/-- Extracting a bit pays for the packed pair of addresses and the shared lexical environment. -/
theorem bit_visit {d h M U J : ℕ} {env : List ℕ} (he : env.length ≤ h)
    (hu : ∀ i ∈ env, i ≤ U) (v i : NatExpr) (hv : v.field ≤ M) (hi : i.field ≤ M)
    (jv : v.lexical ≤ J) (ji : i.lexical ≤ J) :
    (Coding.code ((Address.pack d v,Address.pack d i),env)).length+1 ≤ (visitClock d h).eval (visitWidth M U J) ∧
    (clocks d).bit v i env ≤ (visitClock d h).eval (visitWidth M U J) := by
  have input := (argument_bounds (d := d) he hu v i hv hi jv ji).2
  have cost := (bitClock d).monotone input
  simp only [visitClock,TimeBound.eval_comp,TimeBound.eval_add,TimeBound.eval_variable,
    TimeBound.eval_mul,TimeBound.eval_const,clocks]
  omega

end CellMacro.Generator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellEmitWord
section
/-! # Physical emitters for compact generator words

These procedures operate on actual finite Boolean stacks. The outer packet
transport and the specialized generator use the zero-tag framing of
`StackLanguage.codeWord`. It differs from the internal tuple framing used by
`BitStackProgram.Procedure`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord pairWord)

/-- A deterministic finite program printing an actual bit string. -/
abbrev Word {α : Type} (ea : α → List Bool) (f : α → List Bool) := Procedure ea id f

/-- Print a sparse statement with the native generator's fixed address depth. -/
abbrev Statement {α : Type} (ea : α → List Bool) (s : α → Stmt) :=
  Word ea (fun x => CellMacro.Generator.serialized 8 (s x))

/-- Print the padded address representation for every compile-time depth. -/
abbrev Address {α : Type} (ea : α → List Bool) (a : α → NatExpr) :=
  ∀ d, Word ea (fun x => CellMacro.Generator.exprBits d (a x))

/-- A Boolean expression can be printed at any supplied temporary stack depth. -/
abbrev Boolean {α : Type} (ea : α → List Bool) (a : α → Term) :=
  Statement (prodCode ea Nat.bits) (fun x => (a x.1).emit x.2)

variable {α : Type} {ea : α → List Bool} {a b : α → List Bool}

/-- Print two dynamically produced strings in order. -/
noncomputable def wordAppend (p : Word ea a) (q : Word ea b) : Word ea (fun x => a x ++ b x) :=
  Procedure.append.comp (p.pair q)

/-- Prepend a fixed command tag to the computed payload. -/
noncomputable def wordPrepend (tag : List Bool) (p : Word ea a) : Word ea (fun x => tag ++ a x) :=
  ((Procedure.prepend id tag).comp p).result (fun _ => rfl)

/-- A constant bit-string field. -/
noncomputable def constWord (w : List Bool) : Word ea (fun _ => w) := Procedure.constant _ _ w

def frameLoop : Program (Fin 3) := .loop 0
  (.seq (.push 2 false) (.push 2 false)) (.seq (.push 2 false) (.push 2 true))

theorem frameLoop_runs (s : Store (Fin 3)) :
    Runs frameLoop s (Function.update (Function.update s 0 []) 2 ((pairWord (s 0)).reverse ++ s 2))
      (3*(s 0).length+1) := by
  generalize hs : s 0 = xs at *
  induction xs generalizing s with
  | nil =>
    have h : Function.update (Function.update s 0 []) 2 ((pairWord []).reverse ++ s 2) = s := by
      simp only [RationalHitting.StackLanguage.pairWord_nil,List.reverse_nil,List.nil_append]
      rw [← hs,Function.update_eq_self,Function.update_eq_self]
    rw [h]
    exact Runs.loop_nil hs
  | cons x xs ih =>
    let u := Function.update s 0 xs
    let v := Function.update u 2 (x::false::u 2)
    have hv : v 0 = xs := by simp [v,u]
    have hb : Runs (.seq (.push 2 false) (.push 2 x)) u v 2 := by
      simpa only [Function.update_self,Function.update_idem] using
        Runs.seq (Runs.push u 2 false) (Runs.push (Function.update u 2 (false::u 2)) 2 x)
    have hh : Runs frameLoop s (Function.update (Function.update v 0 []) 2 ((pairWord xs).reverse ++ v 2))
        (3*xs.length+1+2+1) := by
      cases x
      · exact Runs.loop_false (a:=2) (b:=3*xs.length+1) hs hb (ih v hv)
      · exact Runs.loop_true (a:=2) (b:=3*xs.length+1) hs hb (ih v hv)
    convert hh using 1
    · funext k
      fin_cases k <;> simp [v,u,Function.update, List.append_assoc]

/-- A finite linear-time procedure for the exact native generator field framing. -/
noncomputable def codeWordP : Word id codeWord where
  K := Fin 3
  finiteK := inferInstance
  decideK := inferInstance
  input := 0
  output := 1
  program := .seq frameLoop (.seq (.push 2 true) (reverseMove 2 1))
  bound := Polynomial.C 7*Polynomial.X+Polynomial.C 5
  runs x := by
    let s := singletonStore (0 : Fin 3) x
    let u := Function.update (Function.update s 0 []) 2 ((pairWord x).reverse)
    let v := Function.update u 2 (true :: u 2)
    have h₀ : Runs frameLoop s u (3*x.length+1) := by
      simpa [s,u,singletonStore] using frameLoop_runs s
    have h := Runs.seq h₀ (Runs.seq (Runs.push u 2 true) (reverseMove_runs 2 1 (by decide) v))
    have hout : Function.update (Function.update v 2 []) 1 ((v 2).reverse ++ v 1) =
        singletonStore 1 (codeWord x) := by
      funext k
      fin_cases k <;> simp [s,u,v,singletonStore,Function.update,RationalHitting.StackLanguage.codeWord_pair]
    have hlen : (pairWord x).length = 2*x.length := by
      have hl := RationalHitting.StackLanguage.codeWord_length x
      rw [RationalHitting.StackLanguage.codeWord_pair,List.length_append] at hl
      simp only [List.length_singleton] at hl
      omega
    have ht : 2*(v 2).length+1+1+(3*x.length+1) = 7*x.length+5 := by
      simp only [v,u,Function.update_self,List.length_cons,List.length_reverse,hlen]
      omega
    rw [hout,ht] at h
    exact ⟨7*x.length+5,by simp,h⟩

/-- Frame one dynamically printed payload. -/
noncomputable def framed (p : Word ea a) : Word ea (fun x => codeWord (a x)) := codeWordP.comp p

/-- Record of one dynamic generator instruction. -/
noncomputable def singleRecord (p : Word ea a) :
    Word ea (fun x => CellMacro.Generator.records [a x]) :=
  (wordPrepend [true] (framed p)).congrFun (by intro x; simp [CellMacro.Generator.records])

/-- Framing commutes with concatenation of sparse instruction lists. -/
theorem records_append (xs ys : List (List Bool)) :
    CellMacro.Generator.records (xs ++ ys) = CellMacro.Generator.records xs ++ CellMacro.Generator.records ys := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [CellMacro.Generator.records, ih, List.append_assoc]

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAExternalBank
section
/-!
# Seeding a cell's actual external assignment bank

The incoming boundary, delivery and subtotal bits occur in address order in the cell's
external bank. A fixed literal command for each bit, emitted in reverse order, places
that bank in precisely the state expected by the private assignment checker. This
initialization makes no nondeterministic choices and contributes positive sign.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellSparse CellMacro CellMacro.Generator

/-- Emit literal pushes in the specified chronological order, then enter the body. -/
def pushLiterals : List Bool → Stmt → Stmt
  | [], s => s
  | b :: bs, s => .seq (.fixed (.literal b)) (pushLiterals bs s)

/-- Install an address-ordered external stack before the private-cell body starts. -/
def withExternal (external : List Bool) (body : Stmt) : Stmt := pushLiterals external.reverse body

/-- The physical command encoding of one fixed literal. Its only varying digit is at offset ten. -/
def literalRecord (b : Bool) : List Bool :=
  [true,false,false,false,false,false,false,false,false,false,b,true]

/-- Chronological compact literal records supplied to the private generator by the outer team. -/
def externalRecords (external : List Bool) : List Bool := external.reverse.flatMap literalRecord

private theorem serialized_push (d : ℕ) (bits : List Bool) (s : Stmt) :
    serialized d (pushLiterals bits s) = bits.flatMap literalRecord ++ serialized d s := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    change literalRecord b ++ serialized d (pushLiterals bits s) = _
    rw [ih, List.flatMap_cons, List.append_assoc]

/-- Serialization stores the private directory body once after the ordered external records. -/
theorem serialized_withExternal (d : ℕ) (external : List Bool) (s : Stmt) :
    serialized d (withExternal external s) = externalRecords external ++ serialized d s :=
  serialized_push ..

private theorem length_literalRecords (bits : List Bool) :
    (bits.flatMap literalRecord).length = 12*bits.length := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ]
    exact Nat.add_comm 12 _

/-- Adding one external assignment bit costs twelve bits in the compact descriptor. -/
theorem length_externalRecords (external : List Bool) : (externalRecords external).length = 12*external.length := by
  rw [externalRecords, length_literalRecords, List.length_reverse]

/-- The actual expansion emits one chronological literal instruction per specified bit. -/
theorem expand_push (bits : List Bool) (s : Stmt) (env : List ℕ) :
    (pushLiterals bits s).expand env = bits.map Op.literal ++ s.expand env := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp [pushLiterals,Stmt.expand,ih]

private theorem value_literal_stack (bits : List Bool) (ops : List Op) (f : Flags) (bank : List Bool) :
    value (bits.map Op.literal ++ ops) f bank = value ops f (bits.reverse ++ bank) := by
  induction bits generalizing bank with
  | nil => rfl
  | cons b bits ih => simp [value, Op.effect, ih]

/-- The literal records reconstruct the specified bank without changing either Boolean flag. -/
theorem value_withExternal (external : List Bool) (s : Stmt) (env : List ℕ) (f : Flags) :
    value ((withExternal external s).expand env) f [] = value (s.expand env) f external := by
  rw [withExternal,expand_push,value_literal_stack,List.reverse_reverse,List.append_nil]

/-- The actual seeded sparse cell computes the sum over its private assignments, retaining
the exact supplied boundary values at their original offsets. -/
theorem value_external_directory (D : Directory) (privateWires : ℕ) (external : List Bool) (env : List ℕ) :
    value ((withExternal external (D.program privateWires)).expand env) ⟨true,false⟩ [] =
      ∑ x : Fin privateWires → Bool, D.weight (lookup (List.ofFn x ++ external)) := by
  rw [value_withExternal, D.value_program]

private theorem fits_push (bits : List Bool) (s : Stmt) (d h : ℕ) :
    (pushLiterals bits s).FitsDepth d h ↔ s.FitsDepth d h := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp [pushLiterals,Stmt.FitsDepth,ih]

/-- Literal commands consume no address or lexical depth of the fixed interpreter. -/
theorem fits_withExternal (external : List Bool) (s : Stmt) (d h : ℕ) :
    (withExternal external s).FitsDepth d h ↔ s.FitsDepth d h := fits_push ..

private theorem ticks_push (bits : List Bool) (s : Stmt) (cl : Clocks) (d : ℕ) (env : List ℕ) :
    scanCost (jobs cl d (pushLiterals bits s) env) = 104*bits.length + scanCost (jobs cl d s env) := by
  induction bits with
  | nil => simp [pushLiterals]
  | cons b bits ih =>
    change 104 + ((jobs cl d (pushLiterals bits s) env).map _).sum + 1 = _
    change _ = 104*(bits.length+1) + _
    rw [Nat.mul_succ]
    change ((jobs cl d (pushLiterals bits s) env).map _).sum + 1 = _ at ih
    omega

/-- A literal row costs exactly 104 elementary steps in the generator's scan allowance. -/
theorem scanCost_withExternal (external : List Bool) (s : Stmt) (cl : Clocks) (d : ℕ) (env : List ℕ) :
    scanCost (jobs cl d (withExternal external s) env) = 104*external.length + scanCost (jobs cl d s env) := by
  rw [withExternal,ticks_push,List.length_reverse]

private theorem byte_push (bits : List Bool) (s : Stmt) (env : List ℕ) :
    (stream ((pushLiterals bits s).expand env)).length =
        2*bits.length + (stream (s.expand env)).length ∧
      budget ((pushLiterals bits s).expand env) = 3*bits.length + budget (s.expand env) := by
  induction bits with
  | nil => simp [pushLiterals]
  | cons b bits ih =>
    obtain ⟨x,y⟩ := ih
    change ((Op.literal b).bits ++ stream ((pushLiterals bits s).expand env)).length = _ ∧
      (3+(((pushLiterals bits s).expand env).map Op.ticks).sum)+2 = _
    rw [List.length_append, show (Op.literal b).bits.length = 2 from rfl, List.length_cons]
    change (((pushLiterals bits s).expand env).map Op.ticks).sum+2 = _ at y
    omega

/-- Two emitted bits and three interpreter ticks suffice for each supplied external bit. -/
theorem byteCosts_withExternal (external : List Bool) (s : Stmt) (env : List ℕ) :
    (stream ((withExternal external s).expand env)).length =
        2*external.length + (stream (s.expand env)).length ∧
      budget ((withExternal external s).expand env) = 3*external.length + budget (s.expand env) := by
  simpa only [withExternal, List.length_reverse] using byte_push external.reverse s env

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASparseCells
section
/-!
# Exact private contractions from compact cell descriptions

The installed generator is fixed at its syntactic depth. The descriptor stores
the sparse cell program and the true boundary data. The sums over finite native
RAM histories and over internal cell assignments agree over the integers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro CellMacro.Generator CellSparse CellDispatch VPVNP.BurstRAM

/-- Information specific to one call of the fixed sparse generator. -/
structure CellInput where
  /-- Sparse wiring, local table and subtotal declarations. -/
  directory : Directory
  /-- Number of freely chosen internal wire bits. -/
  privateWires : ℕ
  /-- Actual supplied bits in the order of their external wire addresses. -/
  external : List Bool

/-- Fixed literal pushes followed by one guess per private wire and all sparse checks. -/
def CellInput.stmt (c : CellInput) : Stmt := withExternal c.external (c.directory.program c.privateWires)

/-- Complete signed weight of this cell on the supplied external assignment. -/
noncomputable def CellInput.weight (c : CellInput) : ℤ :=
  ∑ x : Fin c.privateWires → Bool, c.directory.weight (lookup (List.ofFn x ++ c.external))

/-- The elementary clock before the private stack-to-multitape simulation. -/
noncomputable def CellInput.allowance (w d : ℕ) (c : CellInput) : ℕ :=
  3*((CompactFrame.pack w (serialized d c.stmt)).length*w) + scanCost (jobs (clocks d) d c.stmt []) +
    (2*(stream (c.stmt.expand [])).length+1) + budget (c.stmt.expand [])

/-- Each supplied bit adds at most 183 elementary ticks to the whole allowance, including
word loading, literal generation, reverse copying and interpretation. The extra word in
this estimate covers the final partial word of the packed input. -/
theorem CellInput.allowance_le (w d : ℕ) (c : CellInput) :
    let s := c.directory.program c.privateWires
    c.allowance w d ≤ 3*(2*(serialized d s).length+1+w) + scanCost (jobs (clocks d) d s []) +
      (2*(stream (s.expand [])).length+1) + budget (s.expand []) + 183*c.external.length := by
  let s := c.directory.program c.privateWires
  have size : (CompactFrame.pack w (serialized d c.stmt)).length*w ≤
      2*(12*c.external.length+(serialized d s).length)+1+w := by
    rw [CompactFrame.length_pack, CellInput.stmt, serialized_withExternal,
      List.length_append, length_externalRecords]
    apply (Nat.div_mul_le_self ..).trans
    dsimp [s]
    omega
  obtain ⟨streamLen,byteBudget⟩ := byteCosts_withExternal c.external s []
  have cost := scanCost_withExternal c.external s (clocks d) d []
  change (stream (c.stmt.expand [])).length = _ at streamLen
  change budget (c.stmt.expand []) = _ at byteBudget
  change scanCost (jobs (clocks d) d c.stmt []) = _ at cost
  dsimp only [allowance]
  change 3*_ + _ + _ + _ ≤ 3*(2*(serialized d s).length+1+w)+scanCost (jobs (clocks d) d s [])+
    (2*(stream (s.expand [])).length+1) + budget (s.expand []) + 183*c.external.length
  omega

/-- At the checked syntax depth the compact frontend generates the required private
stream from the real initially empty bank; this statement includes the external bits. -/
theorem CellInput.compiles (c : CellInput) {d h : ℕ} (hs : (c.directory.program c.privateWires).FitsDepth d h) :
    ∃ t ≤ scanCost (jobs (clocks d) d c.stmt []), (generate d h).Runs t (io (serialized d c.stmt) [] [])
      (io [] [] (stream (c.stmt.expand [])).reverse) := by
  have fits : c.stmt.FitsDepth d h := (fits_withExternal ..).2 hs
  simpa only [List.append_nil, show RationalHitting.StackLanguage.Coding.code ([] : List ℕ) = [] from rfl] using generate_run d h c.stmt [] [] fits

/-- The signed sum over the actual private tape paths on the canonical burst is precisely
the sum over all internal assignments to this sparse cell. -/
theorem CellInput.native_sum (c : CellInput) {w d h n : ℕ} (hw : 0 < w)
    (hs : (c.directory.program c.privateWires).FitsDepth d h) (room : 2*c.allowance w d ≤ n^25) :
    ∑ o ∈ choices (generate d h) n (CompactFrame.pack w (serialized d c.stmt)), o.2.value = c.weight := by
  obtain ⟨t, ht, run⟩ := c.compiles hs
  have bound : 2*(3*((CompactFrame.pack w (serialized d c.stmt)).length*w) + t +
      (2*(stream (c.stmt.expand [])).length+1) + budget (c.stmt.expand [])) ≤ n^25 := by
    unfold allowance at room
    omega
  exact (sum_choices_packed _ n hw _ _ run bound).trans (value_external_directory ..)

/-- The exact signed product of all cells assigned to this team, using the finite
native histories of the sparse compiler and the actual directory arguments. -/
theorem sparse_directory_sum {w d h n : ℕ} {f : Frame} {m : Memory w} (pub : Arg → Word w)
    (cells : ℕ → CellInput) (hw : 0 < w)
    (span : ∀ i < f.count, (m (f.address i)).val = f.team →
      (m (f.address i+1)).val + (m (f.address i+2)).val ≤ 2^w)
    (cap : ∀ i < f.count, (m (f.address i)).val = f.team →
      (m (f.address i+2)).val ≤ TeamScales.width n (1/2))
    (words : ∀ i < f.count, (m (f.address i)).val = f.team →
      TeamRAM.previous m (f.burst m i) = CompactFrame.pack w (serialized d (cells i).stmt))
    (depth : ∀ i < f.count, (m (f.address i)).val = f.team →
      ((cells i).directory.program (cells i).privateWires).FitsDepth d h)
    (clock : ∀ i < f.count, (m (f.address i)).val = f.team → 2*(cells i).allowance w d ≤ n^25) :
    ∑ es ∈ f.histories pub m (choices (generate d h) n), (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod := by
  let payload (i : ℕ) := serialized d (cells i).stmt
  let ops (i : ℕ) := (cells i).stmt.expand []
  have ok : PackedRows f m (generate d h) n payload ops := by
    refine ⟨hw,span,cap,words,?_⟩
    intro i hi own
    obtain ⟨t, ht, run⟩ := (cells i).compiles (depth i hi own)
    have tm := clock i hi own
    unfold CellInput.allowance at tm
    refine ⟨t,run,?_⟩
    dsimp [payload,ops]
    omega
  rw [sum_directory pub _ n ok]
  congr 1
  apply List.map_congr_left
  intro i _
  exact value_external_directory ..

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAExternalSeedModel
section
/-!
# Seeding the sparse cell descriptor from live boundary words

Registers three, four, and five name the source base, bit count, and destination base.
The source index decreases as the output address advances. The ordinary contiguous
store routine uses register twenty as its cursor, so the program saves and restores
the caller's value of that register.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ExternalSeed

open VPVNP.BurstRAM Packing.Directory.ISA CompactMachine DiagonalResidueRAM

/-- Save the caller's cursor and initialize the bounded scan. -/
def setup : Code := .block [.copy 7 20, .constant 0 0, .constant 1 1, .copy 6 0, .copy 20 5]

/-- Read the next source in reverse address order, check its binary value, and advance the count. -/
def read : Code := .block [.binary .sub 8 4 6, .binary .sub 8 8 1, .binary .add 8 3 8,
  .load 9 8, .ifEq 9 0 .nop (requireEq 9 1), .binary .add 6 6 1]

/-- Source registers of the fixed twelve sparse record digits. -/
def recordRegs : List Reg := [1,0,0,0,0,0,0,0,0,0,9,1]

/-- One checked boundary read followed by its twelve actual RAM writes. -/
def step : Code := .seq read (pushWords recordRegs)

/-- Native seed prefix, ending at the caller's original register twenty. -/
def writer : Code := .seq setup (.seq (.whileLt 6 4 step) (.copy 20 7))

/-- Boundary record prefix after processing the first `i` chronological inputs. -/
def recordPrefix (w : ℕ) (xs : List Bool) (i : ℕ) : List (Word w) :=
  ((xs.reverse.take i).flatMap literalRecord).map (fun b => word w b.toNat)

/-- Each processed bit occupies exactly twelve consecutive word addresses. -/
theorem length_prefix {w : ℕ} (xs : List Bool) {i : ℕ} (hi : i ≤ xs.length) :
    (recordPrefix w xs i).length = 12*i := by
  let ys := xs.reverse.take i
  have h := length_externalRecords ys.reverse
  simpa [recordPrefix, externalRecords, ys, Nat.min_eq_left hi] using h

/-- Advancing the scan appends precisely one literal record for the reverse-addressed bit. -/
theorem prefix_succ {w : ℕ} (xs : List Bool) {i : ℕ} (hi : i < xs.length) :
    recordPrefix w xs (i+1) = recordPrefix w xs i ++
      (literalRecord xs[xs.length-i-1]).map (fun b => word w b.toNat) := by
  have hr : i < xs.reverse.length := by simpa using hi
  simp only [recordPrefix, ← List.take_concat_get' xs.reverse i hr, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.getElem_reverse]
  simp only [show xs.length-1-i = xs.length-i-1 by omega]

/-- The register value assigned to each emitted bit equals the prescribed literal record word. -/
theorem recordRegs_map {w : ℕ} (s : Bank w) (b : Bool) (hz : s 0 = word w 0)
    (ho : s 1 = word w 1) (hb : s 9 = word w b.toNat) :
    recordRegs.map s = (literalRecord b).map (fun v => word w v.toNat) := by
  simp [recordRegs, literalRecord, hz, ho, hb]

end RoutingISA.ExternalSeed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAExternalSeedRead
section
/-! # Checked reverse-addressed boundary word reads -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ExternalSeed

open VPVNP.BurstRAM DiagonalResidueRAM Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Caller registers preserved across the complete prefix preparation. -/
def Preserved (r : Reg) : Prop := (2 ≤ r.val ∧ r.val ≤ 5) ∨ 10 ≤ r.val

/-- Persistent frame, including the caller's saved store cursor and all untouched registers. -/
structure Frame (initial : Bank w) (src n : ℕ) (z : NatState) : Prop where
  /-- Zero word. -/
  zero : z.reg 0 = 0
  /-- Unit word. -/
  one : z.reg 1 = 1
  /-- Address-ordered external bank. -/
  source : z.reg 3 = src
  /-- Number of external bits. -/
  length : z.reg 4 = n
  /-- Saved caller store cursor. -/
  saved : z.reg 7 = (initial 20).val
  /-- Other stable registers retain their original values. -/
  keep : ∀ r, Preserved r → r ≠ 20 → z.reg r = (initial r).val

/-- These registers are untouched by the checked read. -/
private theorem Frame.transport {initial : Bank w} {src n : ℕ} {z y : NatState}
    (f : Frame initial src n z)
    (keep : ∀ r : Reg, r ≠ 6 → r ≠ 8 → r ≠ 9 → y.reg r = z.reg r) :
    Frame initial src n y := by
  constructor
  · exact (keep 0 (by decide) (by decide) (by decide)).trans f.zero
  · exact (keep 1 (by decide) (by decide) (by decide)).trans f.one
  · exact (keep 3 (by decide) (by decide) (by decide)).trans f.source
  · exact (keep 4 (by decide) (by decide) (by decide)).trans f.length
  · exact (keep 7 (by decide) (by decide) (by decide)).trans f.saved
  · intro r hr h20
    have diff (k : Reg) (hk : ¬ Preserved k) : r ≠ k := fun e => hk (e ▸ hr)
    exact (keep r (diff 6 (by unfold Preserved; decide)) (diff 8 (by unfold Preserved; decide))
      (diff 9 (by unfold Preserved; decide))).trans (f.keep r hr h20)

/-- Read one actual boundary bit, with the checked address and increment evaluated without wrap. -/
theorem read_run {initial s : Bank w} {m : Memory w} {src n i : ℕ} (b : Bool)
    (h : Frame initial src n (.ofWords s m)) (hi : i < n) (index : (s 6).val = i)
    (room : src+n ≤ 2^w) (value : (m (src+(n-i-1))).val = b.toNat) :
    ∃ es t, Runs pub macros read s m es t m ∧ traceCost es ≤ read.slots ∧
      Frame initial src n (.ofWords t m) ∧ (t 6).val = i+1 ∧ t 9 = word w b.toNat ∧ t 20 = s 20 := by
  have hz : readings s 0 = 0 := h.zero
  have ho : readings s 1 = 1 := h.one
  have hs : readings s 3 = src := h.source
  have hn : readings s 4 = n := h.length
  have hi' : readings s 6 = i := index
  have hb : readings m (src+(n-i-1)) = b.toNat := value
  have fit : n < 2^w := hn.symm.trans_lt (s 4).isLt
  let reg := Function.update (Function.update (Function.update (readings s) 8 (src+(n-i-1)))
    9 b.toNat) 6 (i+1)
  have eval : read.evalNat (readings pub) (readings m) (readings s) = reg := by
    cases b <;> simp (config := {decide := true}) [read, requireEq, Code.block, Code.evalNat, addressOp,
      hz, ho, hs, hn, hi', hb, reg]
  have safe : read.safeReadOnly w (readings pub) (readings m) (readings s) := by
    cases b <;> simp (config := {decide := true}) [read, requireEq, Code.block, Code.evalNat, addressOp,
      Code.safeReadOnly, addressOpFits, hz, ho, hs, hn, hi', hb] <;> omega
  obtain ⟨es,t,r,ct,eq⟩ := read.runReadOnly pub macros m s safe
  rw [eval] at eq
  have atReg (j : Reg) : (t j).val = reg j := congrFun eq j
  have keep (j : Reg) (j6 : j ≠ 6) (j8 : j ≠ 8) (j9 : j ≠ 9) : (t j).val = (s j).val := by
    simpa [reg, Function.update_of_ne, j6, j8, j9, readings] using atReg j
  refine ⟨es,t,r,ct,h.transport keep,?_,?_,Fin.ext (keep 20 (by decide) (by decide) (by decide))⟩
  · simpa [reg] using atReg 6
  · apply Fin.ext
    rw [word_val _ _ (value ▸ (m (src+(n-i-1))).isLt)]
    simpa (config := {decide := true}) [reg] using atReg 9

/-- The rejecting guard is enforced by the real word machine: successful reads require
zero or one at the addressed source position. -/
theorem read_binary {initial s : Bank w} {m : Memory w} {src n i : ℕ}
    (h : Frame initial src n (.ofWords s m)) (hi : i < n) (index : (s 6).val = i)
    (room : src+n ≤ 2^w) {es t mt} (r : Runs pub macros read s m es t mt) :
    (m (src+(n-i-1))).val ≤ 1 := by
  have hz : readings s 0 = 0 := h.zero
  have ho : readings s 1 = 1 := h.one
  have hs : readings s 3 = src := h.source
  have hn : readings s 4 = n := h.length
  have hi' : readings s 6 = i := index
  have fit : n < 2^w := hn.symm.trans_lt (s 4).isLt
  by_contra! bad
  have bad' : 1 < readings m (src+(n-i-1)) := bad
  have h0 : readings m (src+(n-i-1)) ≠ 0 := by omega
  have h1 : readings m (src+(n-i-1)) ≠ 1 := by omega
  have safe : read.relaxReject.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [read, requireEq, Code.block, Code.evalNat, addressOp,
      Code.relaxReject, Code.safeReadOnly, addressOpFits, hz, ho, hs, hn, hi', h0, h1]
    omega
  have checked := r.checked (by decide) safe
  simp (config := {decide := true}) [read, requireEq, Code.block, Code.evalNat, addressOp,
    Code.safeReadOnly, addressOpFits, hz, ho, hs, hn, hi', show readings m (src+(n-i-1)) ≠ 0 by omega,
    show readings m (src+(n-i-1)) ≠ 1 by omega] at checked

end RoutingISA.ExternalSeed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactBatchModel
section
/-! # Batch preparation of signed private cell arguments

Each five-word task descriptor names the live boundary inputs, the scratch region with its
private program suffix, and the output word interval. The fixed loop reads those fields,
materializes the boundary literal records, then packs the complete descriptor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactBatch

open VPVNP.BurstRAM Packing.Directory.ISA

/-- One cell's live external wires, serialized suffix, and placement addresses. -/
structure Task where
  /-- Address of the first live external wire. -/
  extBase : ℕ
  /-- Base of the one-bit-per-word temporary payload. -/
  scratch : ℕ
  /-- Address of the compact word burst. -/
  dest : ℕ
  /-- Boundary wire bits in their stack order. -/
  external : List Bool
  /-- The generator's previously placed serialized body. -/
  suffix : List Bool

/-- Complete compact-generator payload. -/
def Task.payload (t : Task) := CompactMachine.externalRecords t.external ++ t.suffix

/-- Result of the native boundary prefix stores. -/
def Task.seed {w : ℕ} (t : Task) (m : Memory w) : Memory w :=
  putWords m t.scratch ((CompactMachine.externalRecords t.external).map (fun b => DiagonalResidueRAM.word w b.toNat))

/-- Result of the two actual consecutive output stages for this cell. -/
def Task.write {w : ℕ} (t : Task) (m : Memory w) : Memory w :=
  putWords (t.seed m) t.dest (CompactFrame.pack w t.payload)

/-- Physical memory after the prefix of the cell task table. -/
def written {w : ℕ} (original : Memory w) (tasks : ℕ → Task) : ℕ → Memory w
  | 0 => original
  | i+1 => (tasks i).write (written original tasks i)

/-- Live public pointer and length fields of one fixed-format task. -/
def Task.Stored {w : ℕ} (t : Task) (m : Memory w) (table i : ℕ) : Prop :=
  (m (table+5*i)).val = t.extBase ∧ (m (table+5*i+1)).val = t.external.length ∧
    (m (table+5*i+2)).val = t.scratch ∧ (m (table+5*i+3)).val = t.payload.length ∧
    (m (table+5*i+4)).val = t.dest

/-- Both the actual external bits and the serialized body suffix are present at row entry. -/
def Task.Input {w : ℕ} (t : Task) (m : Memory w) : Prop :=
  CompactWrite.Source m t.extBase t.external ∧
    CompactWrite.Source m (t.scratch + 12*t.external.length) t.suffix

/-- Numeric and separation bounds for the two single-cell native writers. -/
structure Task.Fits (t : Task) (w : ℕ) : Prop where
  /-- All external wire addresses fit. -/
  ext : t.extBase + t.external.length ≤ 2^w
  /-- The prefix writer's final address increment fits. -/
  prefixFit : t.scratch + 12*t.external.length < 2^w
  /-- The complete source payload fits in the address space. -/
  scratch : t.scratch + t.payload.length ≤ 2^w
  /-- The compact output words fit. -/
  dest : t.dest + (CompactFrame.pack w t.payload).length ≤ 2^w
  /-- Source wires survive all prefix writes. -/
  extSeparate : CompactWrite.Disjoint t.extBase t.external.length t.scratch (12*t.external.length)
  /-- The serializer's input survives its packed output stores. -/
  packSeparate : CompactWrite.Disjoint t.scratch t.payload.length t.dest (CompactFrame.pack w t.payload).length

/-- Initialize the scan cursor and the constant row stride. -/
def setup : Code := .block [.constant 39 1, .constant 34 0, .constant 35 5]

/-- Fetch the five words of the live task descriptor. -/
def fetch : Code := .block [.binary .mul 36 35 34, .binary .add 36 32 36, .load 3 36,
  .binary .add 36 36 39, .load 4 36, .binary .add 36 36 39, .load 5 36,
  .binary .add 36 36 39, .load 37 36, .binary .add 36 36 39, .load 38 36]

/-- After seed writes, prepare the source, full length and destination of the packer. -/
def move : Code := .block [.copy 3 5, .copy 4 37, .copy 5 38]

/-- One native row, from fetch to completed packed burst. -/
def body : Code := .block [fetch, ExternalSeed.writer, move, CompactWrite.writer, .binary .add 34 34 39]

/-- The fixed batch table, returning after the last descriptor. -/
def scan : Code := .seq setup (.whileLt 34 33 body)

/-- Per-row instruction allowance excluding its loop guard. -/
def Task.cost (t : Task) := fetch.slots + ExternalSeed.setup.slots +
  (ExternalSeed.step.slots+1)*t.external.length+2 + move.slots + CompactWrite.setup.slots +
  (CompactWrite.step.slots+1)*t.payload.length+2 + 1

/-- Width, table base, row count, cursor and stride maintained across the two writers. -/
def Ready {w : ℕ} (table count i : ℕ) (s : Bank w) : Prop :=
  (s 39).val = 1 ∧ (s 2).val = w ∧ (s 32).val = table ∧ (s 33).val = count ∧
  (s 34).val = i ∧ (s 35).val = 5

end RoutingISA.CompactBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactBatchMemory
section
/-!
# Preservation of live data across a batch of compact cell writers

Earlier tasks can share read-only source words. They may reuse scratch storage once
a row is complete. Only future inputs, directory fields, and previously delivered
burst words must survive the writes that can still reach them.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactBatch

open VPVNP.BurstRAM Packing.Directory.ISA CellDispatch

/-- Both write intervals of the task are disjoint from the indicated protected span. -/
def Task.Apart (t : Task) (w start len : ℕ) : Prop :=
  CompactWrite.Disjoint start len t.scratch (12*t.external.length) ∧
    CompactWrite.Disjoint start len t.dest (CompactFrame.pack w t.payload).length

/-- A physical address inside a protected interval retains its previous word through both stores. -/
theorem Task.write_keeps {w start len : ℕ} (t : Task) (m : Memory w) (apart : t.Apart w start len)
    (a : ℕ) (lo : start ≤ a) (hi : a < start+len) : t.write m a = m a := by
  obtain ⟨pre,pack⟩ := apart
  unfold CompactWrite.Disjoint at pre pack
  rw [Task.write, putWords_outside _ _ _ _ (by omega), Task.seed, putWords_outside]
  simp only [List.length_map, CompactMachine.length_externalRecords]
  omega

/-- After any contiguous sequence of task executions disjoint from a given read address,
the value is exactly the word at the start of the sequence. -/
private theorem preserve {w : ℕ} (m : Memory w) (tasks : ℕ → Task) {start finish base len : ℕ}
    (range : start ≤ finish) (apart : ∀ j, start ≤ j → j < finish → (tasks j).Apart w base len)
    (a : ℕ) (lo : base ≤ a) (hi : a < base+len) :
    written m tasks finish a = written m tasks start a := by
  induction finish with
  | zero => have := Nat.eq_zero_of_le_zero range; subst start; rfl
  | succ k ih =>
    by_cases h : start = k+1
    · rw [h]
    · rw [written, (tasks k).write_keeps _ (apart k (by omega) (by omega)) a lo hi]
      exact ih (by omega) (fun j hj hk => apart j hj (by omega))

/-- The physically allocated batch table stays intact, future input words are retained
until their task starts, and completed compact bursts are preserved through later rows. -/
structure Allocation (w table count : ℕ) (tasks : ℕ → Task) : Prop where
  /-- The task pointer table is read-only during the scan. -/
  tableWords : ∀ i < count, (tasks i).Apart w table (5*count)
  /-- Future external bit arrays survive both write intervals of any earlier task. -/
  external : ∀ i j, i < j → j < count → (tasks i).Apart w (tasks j).extBase (tasks j).external.length
  /-- Future serialized program suffixes survive earlier writes. -/
  suffix : ∀ i j, i < j → j < count → (tasks i).Apart w
    ((tasks j).scratch+12*(tasks j).external.length) (tasks j).suffix.length
  /-- An earlier packed word burst cannot be overwritten by a later task. -/
  outputs : ∀ i j, i < j → j < count → (tasks j).Apart w (tasks i).dest
    (CompactFrame.pack w (tasks i).payload).length

/-- A statically stored, fitted batch layout supplies its live register and input
preconditions throughout the native scan. -/
theorem Allocation.ready {w table count : ℕ} {tasks : ℕ → Task} (a : Allocation w table count tasks)
    (m : Memory w) (init : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).Input m ∧ (tasks i).Fits w) :
    ∀ i < count, (tasks i).Stored (written m tasks i) table i ∧
      (tasks i).Input (written m tasks i) ∧ (tasks i).Fits w := by
  intro i hi
  obtain ⟨row,⟨input,body⟩,fit⟩ := init i hi
  have field (k : ℕ) (hk : k < 5) : written m tasks i (table+5*i+k) = m (table+5*i+k) :=
    preserve m tasks (start := 0) (Nat.zero_le i) (fun j _ hj => a.tableWords j (hj.trans hi)) _
      (by omega) (by omega)
  refine ⟨?_,⟨?_,?_⟩,fit⟩
  · unfold Task.Stored
    simp only [show written m tasks i (table+5*i) = m (table+5*i) from field 0 (by decide),
      field 1 (by decide), field 2 (by decide), field 3 (by decide), field 4 (by decide)]
    exact row
  · intro k hk
    rw [preserve m tasks (start := 0) (Nat.zero_le i) (fun j _ hj => a.external j i hj hi) _ (by omega) (by omega)]
    exact input k hk
  · intro k hk
    rw [preserve m tasks (start := 0) (Nat.zero_le i) (fun j _ hj => a.suffix j i hj hi) _ (by omega) (by omega)]
    exact body k hk

/-- The output burst of any completed task has exactly its canonical descriptor words,
even after all other tasks have finished. -/
theorem Allocation.result {w table count : ℕ} {tasks : ℕ → Task} (a : Allocation w table count tasks)
    (m : Memory w) (i : ℕ) (hi : i < count) :
    TeamRAM.previous (written m tasks count) (.burst (tasks i).dest (CompactFrame.pack w (tasks i).payload).length) =
      CompactFrame.pack w (tasks i).payload := by
  let xs := CompactFrame.pack w (tasks i).payload
  change List.ofFn (fun k : Fin xs.length => written m tasks count ((tasks i).dest+k.val)) = xs
  have val (k : Fin xs.length) : written m tasks count ((tasks i).dest+k.val) = xs[k] := by
    rw [preserve m tasks (start := i+1) hi (fun j hj hk => a.outputs i j (by omega) hk) _
      (Nat.le_add_right ..) (Nat.add_lt_add_left k.isLt _), written, Task.write]
    exact putWords_read ..
  simp_rw [val]
  exact List.ofFn_getElem ..

/-- Stores in the batch preserve the common frame and all three words of each public cell row. -/
theorem preserve_directory {w count : ℕ} {tasks : ℕ → Task} (m : Memory w) (pub : Arg → Word w)
    (frame : ∀ j < count, (tasks j).Apart w (pub 0).val 16)
    (rows : ∀ j < count, (tasks j).Apart w (Frame.ofMemory pub m).base (3*(Frame.ofMemory pub m).count)) :
    Frame.ofMemory pub (written m tasks count) = Frame.ofMemory pub m ∧
      ∀ i < (Frame.ofMemory pub m).count, ∀ k < 3,
        written m tasks count ((Frame.ofMemory pub m).address i+k) = m ((Frame.ofMemory pub m).address i+k) := by
  have field (k : ℕ) (hk : k < 16) : written m tasks count ((pub 0).val+k) = m ((pub 0).val+k) :=
    preserve m tasks (start := 0) (Nat.zero_le _) (fun j _ hj => frame j hj) _ (by omega) (by omega)
  constructor
  · simp only [Frame.ofMemory, show written m tasks count (pub 0).val = m (pub 0).val from field 0 (by decide),
      field 14 (by decide), field 15 (by decide)]
  · intro i hi k hk
    apply preserve m tasks (start := 0) (Nat.zero_le _) (fun j _ hj => rows j hj)
    all_goals unfold Frame.address; omega

/-- A physical row may refer to any task of its owner. After the batch its actual
call interval supplies exactly the external literal prefix followed by the compact suffix. -/
theorem Allocation.row_result {w table count : ℕ} {tasks : ℕ → Task} (a : Allocation w table count tasks)
    (m : Memory w) (pub : Arg → Word w)
    (frame : ∀ j < count, (tasks j).Apart w (pub 0).val 16)
    (rows : ∀ j < count, (tasks j).Apart w (Frame.ofMemory pub m).base (3*(Frame.ofMemory pub m).count))
    {i j : ℕ} (hi : i < (Frame.ofMemory pub m).count) (hj : j < count)
    (ptr : (m ((Frame.ofMemory pub m).address i+1)).val = (tasks j).dest)
    (len : (m ((Frame.ofMemory pub m).address i+2)).val = (CompactFrame.pack w (tasks j).payload).length) :
    TeamRAM.previous (written m tasks count) ((Frame.ofMemory pub (written m tasks count)).burst (written m tasks count) i) =
      CompactFrame.pack w (tasks j).payload := by
  obtain ⟨hf,hr⟩ := preserve_directory m pub frame rows
  rw [hf, Frame.burst, hr i hi 1 (by decide), hr i hi 2 (by decide), ptr, len]
  exact a.result m j hj

end RoutingISA.CompactBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactPacket
section
/-!
# Compiling a genuine typed sparse packet entirely inside its private call

The burst carries a single framed metadata packet and an address-ordered list of
external wire values. The private translator consumes the metadata once, preserving
the external values. Literal preparation and sparse command expansion then execute on
the private stacks; neither instruction stream is supplied on the exterior RAM.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open CellMacro CellMacro.Generator CellSparse VPVNP.RAMTape VPVNP.BurstRAM
open RationalHitting.StackLanguage

def translatorPorts : IO → Port
  | .row => scratch | .env => row | .out => env

def generatorPorts : IO → Port
  | .row => env | .env => row | .out => out

private theorem translator_inj : Function.Injective translatorPorts := by
  intro x y h; cases x <;> cases y <;> simp_all [translatorPorts,row,env,scratch]
private theorem generator_inj : Function.Injective generatorPorts := by
  intro x y h; cases x <;> cases y <;> simp_all [generatorPorts,row,env,out]

/-- A fixed driver splits the packet from its external bank, invokes the private
translator, seeds the signed bytecode and expands the translated sparse directory. -/
noncomputable def driver (translate : Fragment IO) (d h : ℕ) : Fragment IO :=
  ((Fragment.split row scratch).seq ((translate.mount translatorPorts).seq
    (seed.seq ((generate d h).mount generatorPorts)))).hide

/-- Cost before the physical word decoder, final reversal and signed bytecode interpreter. -/
noncomputable def generationCost (d : ℕ) (metadata external : List Bool) (body : Stmt)
    (translatorCost : ℕ) :=
  2*(7*metadata.length+10) + translatorCost + (5*external.length+2) +
    scanCost (jobs (clocks d) d body [])

/-- The driver supplies the physical external suffix to its translator, which may
restore a sparse encoding to the logical assignment before seeding the bytecode. -/
theorem driver_run_external (translate : Fragment IO) (d h : ℕ) (metadata physical external : List Bool)
    (body : Stmt) (depth : body.FitsDepth d h) {t : ℕ}
    (compiled : translate.Runs t (io metadata physical []) (io [] external (serialized d body))) :
    ∃ cost ≤ generationCost d metadata external body t, (driver translate d h).Runs cost
      (io (codeWord metadata ++ physical) [] [])
      (io [] [] (stream ((CompactMachine.withExternal external body).expand [])).reverse) := by
  let cmds := serialized d body
  let first := bank (codeWord metadata ++ physical) [] [] []
  obtain ⟨a,ha,split⟩ := Fragment.split_run (src := row) (dst := scratch) (by decide)
    first metadata physical rfl rfl
  have mid : Function.update (Function.update first row physical) scratch metadata = bank physical [] [] metadata := by
    funext i; rcases i with (j|u)
    · cases j <;> rfl
    · cases u; rfl
  rw [mid] at split
  have translation : (translate.mount translatorPorts).Runs t
      (bank physical [] [] metadata) (bank external cmds [] []) := by
    apply translate.runs_mount translator_inj compiled
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i|u) hi
      · cases i with
        | row => exact (hi .env rfl).elim
        | env => exact (hi .out rfl).elim
        | out => rfl
      · cases u; exact (hi .row rfl).elim
  let rev := (stream (external.reverse.map Op.literal)).reverse
  have hs : seed.Runs (5*external.length+2) (bank external cmds [] []) (bank [] cmds rev []) := by
    simpa only [List.append_nil] using seed_run external cmds []
  obtain ⟨b,hb,generated⟩ := generate_run d h body [] rev depth
  have gen : ((generate d h).mount generatorPorts).Runs b (bank [] cmds rev [])
      (bank [] [] ((stream (body.expand [])).reverse ++ rev) []) := by
    apply Fragment.runs_mount _ generator_inj generated
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i|u) hi
      · cases i with
        | row => rfl
        | env => exact (hi .row rfl).elim
        | out => exact (hi .out rfl).elim
      · rfl
  have target : (stream ((CompactMachine.withExternal external body).expand [])).reverse =
      (stream (body.expand [])).reverse ++ rev := by
    unfold CompactMachine.withExternal
    simp [CompactMachine.expand_push,stream,rev]
  refine ⟨a+(t+((5*external.length+2)+b)),?_,?_⟩
  · unfold generationCost
    omega
  · rw [target]
    exact Fragment.runs_hide (Fragment.runs_seq _ _ split
      (Fragment.runs_seq _ _ translation (Fragment.runs_seq _ _ hs gen)))

/-- The driver preserves every external assignment bit while materializing the true
sparse bytecode on the private output stack. The translator may use its own scratch. -/
theorem driver_run (translate : Fragment IO) (d h : ℕ) (metadata external : List Bool)
    (body : Stmt) (depth : body.FitsDepth d h) {t : ℕ}
    (compiled : translate.Runs t (io metadata external []) (io [] external (serialized d body))) :
    ∃ cost ≤ generationCost d metadata external body t, (driver translate d h).Runs cost
      (io (codeWord metadata ++ external) [] [])
      (io [] [] (stream ((CompactMachine.withExternal external body).expand [])).reverse) :=
  driver_run_external translate d h metadata external external body depth compiled

/-- The finite table installed at slot zero consumes the packed typed packet, runs
the private translator, and counts all internal assignments with their local weights. -/
theorem typed_cell_sum {w n d h : ℕ} (translate : Fragment IO) (D : Directory)
    (k : ℕ) (ext : List Bool) (hw : 0 < w) (depth : (D.program k).FitsDepth d h)
    {t : ℕ} (compiled : translate.Runs t (io (Packet.bits D k) ext [])
      (io [] ext (serialized d (D.program k))))
    (time : let input := Packet.input D k ext
      let ops := (CompactMachine.withExternal ext (D.program k)).expand []
      2*(3*((CompactFrame.pack w input).length*w) + generationCost d (Packet.bits D k) ext (D.program k) t +
        (2*(stream ops).length+1) + budget ops) ≤ n^25) :
    ∑ o ∈ CompactMachine.choices (driver translate d h) n
        (CompactFrame.pack w (Packet.input D k ext)), o.2.value =
      ∑ x : Fin k → Bool, D.weight (lookup (List.ofFn x ++ ext)) := by
  obtain ⟨cost,hc,run⟩ := driver_run translate d h (Packet.bits D k) ext (D.program k) depth compiled
  exact (CompactMachine.sum_choices_packed _ n hw _ _ run (by dsimp only [Packet.input] at time; omega)).trans
    (CompactMachine.value_external_directory ..)

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeCellValue
section
/-! # Native weighted cell calls with a state-dependent continuation

The signed finite enumeration of private cell outcomes factors from the remaining
tally and residue computation. Every accepting private outcome in one directory
leaves the external continuation in the same registers and memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator
open scoped BigOperators Classical

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)

/-- The final bank after scanning the call directory. Choosing the initial bank in
the empty case has no effect on any weighted sum because the directory rejects. -/
noncomputable def cellBank : Bank w :=
  if h : Nonempty (Returns callOwnedCells pub mac s m) then h.some.val.2.1 else s

/-- Enumerated real directory events correspond to full returns with their post-state.
This also proves finiteness on every bounded input for which the private outcomes are finite. -/
noncomputable def cellHistoriesEquiv {choices : List (Word w) → Finset Outcome}
    (spec : ∀ v o, o ∈ choices v ↔ mac 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w) (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w) :
    Returns callOwnedCells pub mac s m ≃ ↑((Frame.ofMemory pub m).histories pub m choices) := by
  let f (z : Returns callOwnedCells pub mac s m) : ↑((Frame.ofMemory pub m).histories pub m choices) :=
    ⟨z.val.1,(Frame.mem_histories spec frameFit room _).2 z.property.execute⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    have e : a.val.1 = b.val.1 := congrArg Subtype.val h
    obtain ⟨r1,r2⟩ := CellDispatch.same_post a.property b.property
    exact Subtype.ext (Prod.ext e (Prod.ext r1 r2))
  · rintro ⟨es,he⟩
    obtain ⟨⟨t,mt,r⟩,_⟩ := (Code.execute_iff_runs (c := callOwnedCells) (by decide)).mp
      ((Frame.mem_histories (s := s) spec frameFit room _).1 he)
    exact ⟨⟨(es,t,mt),r⟩,rfl⟩

/-- All private weights multiply the same continuation value. An empty private
history set contributes zero, irrespective of the continuation. -/
theorem cell_sum_with {choices : List (Word w) → Finset Outcome}
    (spec : ∀ v o, o ∈ choices v ↔ mac 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w) (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (next : Bank w → Memory w → ℤ) [Fintype (Returns callOwnedCells pub mac s m)] :
    (∑ z : Returns callOwnedCells pub mac s m, pathWeight z.val.1 * next z.val.2.1 z.val.2.2) =
      (∑ es ∈ (Frame.ofMemory pub m).histories pub m choices, pathWeight es) * next (cellBank pub mac s m) m := by
  let e := cellHistoriesEquiv pub mac s m spec frameFit room
  rw [Finset.sum_mul,← Finset.sum_coe_sort ((Frame.ofMemory pub m).histories pub m choices)
    (fun es => pathWeight es * next (cellBank pub mac s m) m),← e.sum_comp (fun z => pathWeight z.val * next (cellBank pub mac s m) m)]
  apply Finset.sum_congr rfl
  intro z _
  have nonempty : Nonempty (Returns callOwnedCells pub mac s m) := ⟨z⟩
  have reg := (CellDispatch.same_post z.property nonempty.some.property).1
  obtain ⟨_,_,_,_,_,mem⟩ := CellDispatch.directory_decode frameFit room z.property
  change pathWeight z.val.1 * next z.val.2.1 z.val.2.2 = pathWeight z.val.1 * next (cellBank pub mac s m) m
  rw [mem,cellBank,dite_eq_left nonempty,reg]

/-- For the installed fixed private generator the coefficient of a native continuation
is the product of all owned sparse cell weights. The actual argument words, clock and
burst constraints are the same as those of the native private machine. -/
theorem sparseCell_sum_with (d h n : ℕ) (cells : ℕ → CellInput) (hw : 0 < w)
    (frameFit : (pub 0).val+15 < 2^w) (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (span : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val = (Frame.ofMemory pub m).team →
      (m ((Frame.ofMemory pub m).address i+1)).val + (m ((Frame.ofMemory pub m).address i+2)).val ≤ 2^w)
    (cap : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val = (Frame.ofMemory pub m).team →
      (m ((Frame.ofMemory pub m).address i+2)).val ≤ TeamScales.width n (1/2))
    (words : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val = (Frame.ofMemory pub m).team →
      TeamRAM.previous m ((Frame.ofMemory pub m).burst m i) = CompactFrame.pack w (serialized d (cells i).stmt))
    (depth : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val = (Frame.ofMemory pub m).team →
      ((cells i).directory.program (cells i).privateWires).FitsDepth d h)
    (clock : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val = (Frame.ofMemory pub m).team →
      2*(cells i).allowance w d ≤ n^25) (next : Bank w → Memory w → ℤ)
    [Fintype (Returns callOwnedCells pub (install (generate d h) n mac) s m)] :
    let f := Frame.ofMemory pub m
    let compiled := install (generate d h) n mac
    (∑ z : Returns callOwnedCells pub compiled s m, pathWeight z.val.1 * next z.val.2.1 z.val.2.2) =
      ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod * next (cellBank pub compiled s m) m := by
  let compiled := install (generate d h) n mac
  have matchRows := sparse_directory_sum (d := d) (h := h) (n := n) pub cells hw span cap words depth clock
  exact (cell_sum_with pub compiled s m (mem_choices (generate d h) n mac) frameFit room next).trans
    (congrArg (· * next (cellBank pub compiled s m) m) matchRows)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellVisitWidth
section
/-! # Binary width of polynomially bounded private loop and address fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting

/-- Bounding a natural by a fixed polynomial costs only linearly many digits in the
binary width of its argument, with the actual leading coefficient and exponent accounted for. -/
theorem size_of_polynomial_field {x n C k : ℕ} (hx : x ≤ C*(n+2)^k) :
    x.size ≤ C.size + k*(n.size+1) := by
  have hb : n+2 ≤ 2^(n.size+1) := by
    have h := Nat.lt_size_self n
    have hp : 0 < 2^n.size := pow_pos (by decide) _
    rw [pow_succ]
    omega
  rw [Nat.size_le,pow_add,Nat.mul_comm k (n.size+1),pow_mul]
  exact hx.trans_lt ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left hb k)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self C) (pow_pos (pow_pos (by decide) _) _)))

/-- One polynomial in the base parameter's binary width suffices for all lexical and
arithmetic visits when the largest literal and largest actual counter have polynomial bounds. -/
theorem visitClock_polynomial_fields (d h J C₁ k₁ C₂ k₂ : ℕ) :
    ∃ A k : ℕ, 0 < A ∧ 0 < k ∧ ∀ n M U : ℕ,
      M ≤ C₁*(n+2)^k₁ → U ≤ C₂*(n+2)^k₂ →
      (visitClock d h).eval (visitWidth M U J) ≤ A*(n.size+1)^k := by
  let B := 1+J+C₁.size+C₂.size+k₁+k₂
  obtain ⟨A,k,hA,hk,growth⟩ := (visitClock d h).growth
  refine ⟨A*B^k,k,Nat.mul_pos hA (pow_pos (show 0 < B by dsimp [B]; omega) _),hk,?_⟩
  intro n M U hM hU
  have bm := size_of_polynomial_field hM
  have bu := size_of_polynomial_field hU
  have w : visitWidth M U J ≤ B*(n.size+1) := by
    dsimp [B,visitWidth]
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at *
    omega
  have h := growth (visitWidth M U J) (by dsimp [visitWidth]; omega)
  apply h.trans
  calc A*(visitWidth M U J)^k ≤ A*(B*(n.size+1))^k :=
         Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _)
       _ = _ := by rw [mul_pow,Nat.mul_assoc]

/-- Every input dimension fits in the physical logarithmic width, for every positive batch
count, including the zero-dimensional input. -/
theorem size_le_logWidth (n r : ℕ) (hr : 1 ≤ r) : n.size ≤ TeamScales.logWidth r n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have npos : 0 < (n : ℝ) := by exact_mod_cast hn
  have rone : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have x : 0 < 2*(n : ℝ)*r := by positivity
  have ceil : Real.logb 2 (2*(n : ℝ)*r) ≤ (TeamScales.logWidth r n : ℝ) := Nat.le_ceil _
  have bound := (Real.logb_le_iff_le_rpow (by norm_num : 1 < (2 : ℝ)) x).mp ceil
  rw [Real.rpow_natCast] at bound
  have strict : (n : ℝ) < 2*(n : ℝ)*r := by nlinarith only [npos, mul_nonneg npos.le (sub_nonneg.mpr rone)]
  rw [Nat.size_le]
  exact_mod_cast strict.trans_le bound

end CellMacro.Generator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryInputSize
section
/-! # Physical length of the sparse program supplied to a private cell

The cell's local load controls its static syntax mass. A polynomial bound on numeric
fields contributes just one factor of the binary width of the global input length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Generator

/-- Quantitative one-copy description and report bounds at local load scale `M`. -/
structure Directory.StaticBounds (D : Directory) (A M : ℕ) : Prop where
  /-- Wiring and profile descriptors. -/
  records : D.recordMass ≤ A*(M+1)^2
  /-- One-copy box table dimensions for one static sweep. -/
  boxes : D.boxMass ≤ A*(M+1)
  /-- Total binary digits reported for all gadget positions. -/
  digits : D.reportWidth ≤ A*(M+1)^2
  /-- Number of subtotal scans, one per reported position. -/
  reports : D.reportedCounts.length ≤ A*(M+1)

/-- A coefficient independent of the cell size absorbs the additional scans and their
binary-digit comparisons. -/
def directoryMassCoefficient (A : ℕ) : ℕ := A^2 + 2004*A + 1010

/-- Static syntax mass grows quadratically with the physical local load. -/
theorem Directory.program_mass_quadratic (D : Directory) (p : ℕ) {A M : ℕ} (h : D.StaticBounds A M) :
    (D.program p).mass ≤ directoryMassCoefficient A*(M+1)^2 := by
  let X := M+1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hX2 : X ≤ X^2 := by simpa [pow_two] using Nat.mul_le_mul_left X hX
  have ha : A*X ≤ A*X^2 := Nat.mul_le_mul_left A hX2
  obtain ⟨hr,hb,hw,hn⟩ := h
  apply (D.program_mass_le p).trans
  unfold Directory.gadgetMass
  calc
    _ ≤ A*X^2 + A*X + ((A*X+1)*(A*X) + 1000*(A*X^2+A*X+1)) + 10 := by
      gcongr
    _ ≤ _ := by
      change _ ≤ directoryMassCoefficient A*X^2
      unfold directoryMassCoefficient
      nlinarith only [ha,hX,hX2,Nat.zero_le (A*X^2)]

/-- Length of the actual framed command stream from an arbitrary polynomial upper bound
on its source fields. The numerical exponent enters only the constant coefficient. -/
theorem Directory.program_serialized_length_le (D : Directory) (p : ℕ) {A M U B j n : ℕ}
    (h : D.StaticBounds A M) (hf : D.CompactFields p U) (hu : U ≤ B*(n+2)^j) :
    (serialized 8 (D.program p)).length ≤
      (16^4*64^9 * directoryMassCoefficient A * ((10000*(B+2)^3).size+3*j+3)) *
        (M+1)^2 * (n.size+1) := by
  let s := D.program p
  have hp : 1 ≤ (n+2)^j := Nat.one_le_pow _ _ (by omega)
  have hu' : U+2 ≤ (B+2)*(n+2)^j := by rw [Nat.add_mul]; omega
  have hfield : s.field ≤ (10000*(B+2)^3)*(n+2)^(3*j) := by
    apply (D.program_field_le p hf).trans
    calc 10000*(U+2)^3 ≤ 10000*((B+2)*(n+2)^j)^3 := by gcongr
         _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm j 3]; ring
  have hsize := size_of_polynomial_field hfield
  have hlex : s.lexical ≤ 2 := D.program_lexical_le p
  have hdigits : 1+s.field.size+s.lexical ≤ ((10000*(B+2)^3).size+3*j+3)*(n.size+1) := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at hsize ⊢
    omega
  apply (serialized_length 8 3 s (D.program_fitsDepth p)).trans
  calc
    _ ≤ (16^4*64^9)*(directoryMassCoefficient A*(M+1)^2)*
          (((10000*(B+2)^3).size+3*j+3)*(n.size+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (D.program_mass_quadratic p h)) hdigits
    _ = _ := by ring

/-- The cubic field scale from local and external loads gives one logarithmic factor
in the global length, uniformly over all cells and all private-wire counts. -/
theorem uniform_program_input_size (A : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ n M E p : ℕ, ∀ D : Directory, M ≤ n → E ≤ n →
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      (D.program p).mass ≤ C*(M+1)^2 ∧
      (serialized 8 (D.program p)).length ≤ C*(M+1)^2*(n.size+1) := by
  let C := 16^4*64^9 * directoryMassCoefficient A * ((10000*((32:ℕ)+2)^3).size+3*3+3)
  refine ⟨C+directoryMassCoefficient A+1, by omega, ?_⟩
  intro n M E p D hM hE hs hf
  have hn : M+E+1 ≤ 2*(n+2) := by omega
  have hu : 4*(M+E+1)^3 ≤ 32*(n+2)^3 := by
    apply (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hn 3)).trans
    rw [mul_pow]; omega
  exact ⟨(D.program_mass_quadratic p hs).trans (Nat.mul_le_mul_right _ (by omega)),
    (D.program_serialized_length_le p hs hf hu).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show C ≤ C+directoryMassCoefficient A+1 by omega)))⟩

end CellSparse

namespace RoutingISA.CompactMachine

open CellSparse CellMacro.Generator CellDispatch

/-- The exact seeded input retains a linear additive charge for external bits. -/
theorem CellInput.serialized_size_le (c : CellInput) {A M U B j n : ℕ}
    (hs : c.directory.StaticBounds A M) (hf : c.directory.CompactFields c.privateWires U)
    (hu : U ≤ B*(n+2)^j) :
    (serialized 8 c.stmt).length ≤ 12*c.external.length +
      (16^4*64^9 * directoryMassCoefficient A * ((10000*(B+2)^3).size+3*j+3)) *
        (M+1)^2 * (n.size+1) := by
  rw [CellInput.stmt,serialized_withExternal,List.length_append,length_externalRecords]
  exact Nat.add_le_add_left (c.directory.program_serialized_length_le _ hs hf hu) _

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellEmitLists
section
/-! # Concatenating static record bodies into a compact command sequence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

/-- Serialized sequences concatenate their component streams, including the empty sequence. -/
theorem serialized_sequence_list (d : ℕ) (l : List Stmt) :
    serialized d (sequence l) = l.flatMap (serialized d) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.flatMap_cons,sequence,List.foldr_cons,serialized,wire,records_append] using
      congrArg (serialized d x ++ ·) ih

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}

/-- Visit each metadata record and emit the corresponding stored command tree. -/
noncomputable def sequenceMap (b : β) {l : α → List β} {f : α → β → Stmt}
    (hl : Procedure ea (listCode eb) l) (hf : Statement (prodCode ea eb) (fun z => f z.1 z.2)) :
    Statement ea (fun x => sequence ((l x).map (f x))) :=
  (flatMapList (f := fun a i => serialized 8 (f a i)) b hl hf).congrFun (fun x => by rw [serialized_sequence_list,List.flatMap_def,List.flatMap_def,List.map_map]; rfl)

/-- Emit a command body for each explicitly stored row together with its zero-based index. -/
noncomputable def sequenceMapIdx (b : β) {l : α → List β} {f : α → ℕ → β → Stmt}
    (hl : Procedure ea (listCode eb) l)
    (hf : Statement (prodCode ea (prodCode Nat.bits eb)) (fun z => f z.1 z.2.1 z.2.2)) :
    Statement ea (fun x => sequence ((l x).zipIdx.map fun z => f x z.2 z.1)) :=
  (flatMapIdxList (f := fun a i b => serialized 8 (f a i b)) b hl hf).congrFun (fun x => by
    rw [serialized_sequence_list,List.mapIdx_eq_zipIdx_map,List.flatMap_def,List.map_map]
    rfl)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P066
section


-- ORIGINAL MODULE OAI.Fused.B0285x0
section


-- SOURCE OAI.Computability.BorderVNP.CellEmitBoxes
section
/-! # Resolving private box references on actual bit stacks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- Stored field encodings for the three sections of a sparse directory. -/
abbrev boxesCode := listCode (listCode Typed.factor)
/-- Stored list of public records. -/
abbrev recordsCode := listCode Typed.record
/-- Stored reported subtotal bit addresses. -/
abbrev reportsCode := listCode Typed.naturals

/-- Recover the table directory from the complete typed packet. -/
noncomputable def getBoxes : Procedure Typed.directory boxesCode Directory.boxes :=
  (Procedure.first boxesCode (prodCode recordsCode reportsCode)).precompose
    (fun D : Directory => (D.boxes,D.records,D.reportedCounts))

/-- Recover the public record list. -/
noncomputable def getRecords : Procedure Typed.directory recordsCode Directory.records :=
  ((Procedure.first recordsCode reportsCode).comp (Procedure.second boxesCode (prodCode recordsCode reportsCode))).precompose
    (fun D : Directory => (D.boxes,D.records,D.reportedCounts))

/-- Recover the report vector. -/
noncomputable def getReports : Procedure Typed.directory reportsCode Directory.reportedCounts :=
  ((Procedure.second recordsCode reportsCode).comp (Procedure.second boxesCode (prodCode recordsCode reportsCode))).precompose
    (fun D : Directory => (D.boxes,D.records,D.reportedCounts))

/-- Identifier, base, multiplicity and stride of a site-box reference. -/
abbrev Ref := ℕ × ℕ × ℕ × ℕ

/-- Encoding of a public box reference. -/
abbrev refCode := prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits))

/-- A box reference or the empty list for another row kind. -/
def refOf : Record → List Ref
  | .box id base c stride => [(id,base,c,stride)]
  | _ => []

/-- A tagged native dispatcher extracts public box rows in order. -/
noncomputable def getRef : Procedure Typed.record (listCode refCode) refOf := by
  let once : Procedure refCode (listCode refCode) (fun x => [x]) :=
    (Procedure.listCons refCode).comp ((Procedure.identity refCode).pair (Procedure.constant _ _ []))
  let zero := prodCode Nat.bits (prodCode Nat.bits Typed.port)
  let equal := prodCode Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port))
  let profile := prodCode Nat.bits (prodCode Typed.port (prodCode Nat.bits (prodCode Typed.naturals (listCode Typed.route))))
  let get := Procedure.casesSum (Procedure.constant zero (listCode refCode) ([] : List Ref))
    (Procedure.casesSum (Procedure.constant equal (listCode refCode) [])
      (Procedure.casesSum once (Procedure.constant profile (listCode refCode) [])))
  exact (get.precompose Typed.recordFields).congrFun (by intro r; cases r <;> rfl)

/-- Physical computation of the complete compact reference sequence. -/
noncomputable def getRefs : Procedure Typed.directory (listCode refCode) (fun D => D.records.flatMap refOf) :=
  ((Procedure.listFlatten refCode (0,0,0,0)).comp ((Procedure.listMap (.box 0 0 0 0) [] getRef).comp getRecords)).congrFun
    (fun _ => List.flatMap_def.symm)

/-- Internal encoding of one resolved box, preserving a single copy of its factor list. -/
def blockCode (b : BoxBlock) := prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits (listCode Typed.factor)))
  (b.base,b.copies,b.stride,b.factors)

def resolve (boxes : List (List Factor)) (r : Ref) : BoxBlock :=
  ⟨r.2.1,r.2.2.1,r.2.2.2,boxes.getD r.1 []⟩

theorem drop_headD {α : Type} (xs : List α) (i : ℕ) (d : α) :
    (xs.drop i).headD d = xs.getD i d := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih => cases i with
    | zero => rfl
    | succ i => exact ih i

noncomputable def resolveP :
    Procedure (prodCode boxesCode refCode) blockCode (fun x => resolve x.1 x.2) := by
  let boxes := Procedure.first boxesCode refCode
  let r := Procedure.second boxesCode refCode
  let id := (Procedure.first Nat.bits _).comp r
  let args := (Procedure.second Nat.bits _).comp r
  let base := (Procedure.first Nat.bits _).comp args
  let rest := (Procedure.second Nat.bits _).comp args
  let copies := (Procedure.first Nat.bits Nat.bits).comp rest
  let stride := (Procedure.second Nat.bits Nat.bits).comp rest
  let factors := (Procedure.listGet (listCode Typed.factor) []).comp (id.pair boxes)
  exact (base.pair (copies.pair (stride.pair factors))).result (by
    rintro ⟨tables,r⟩
    change prodCode _ _ (r.2.1,r.2.2.1,r.2.2.2,(tables.drop r.1).headD []) = _
    rw [drop_headD]
    rfl)

theorem blocks_eq (D : Directory) :
    (D.records.flatMap refOf).map (resolve D.boxes) = D.blocks := by
  rcases D with ⟨boxes,rs,counts⟩
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [Directory.blocks,refOf,resolve] at ih ⊢ <;> exact ih

/-- The real stack compiler performs every private table lookup needed for the
compact repeated-site scan, even when several public references name one site. -/
noncomputable def getBlocks : Procedure Typed.directory (listCode blockCode) Directory.blocks :=
  (((Procedure.listMapWith (0,0,0,0) ⟨0,0,0,[]⟩ resolveP).comp (getBoxes.pair getRefs))).congrFun blocks_eq

/-- Read each of the four encoded fields of a resolved box. -/
def blockFields (b : BoxBlock) := (b.base,b.copies,b.stride,b.factors)

/-- Native access to a resolved base address. -/
noncomputable def blockBase : Procedure blockCode Nat.bits BoxBlock.base :=
  (Procedure.first Nat.bits _).precompose blockFields

/-- Native access to the repeated box multiplicity. -/
noncomputable def blockCopies : Procedure blockCode Nat.bits BoxBlock.copies :=
  ((Procedure.first Nat.bits _).comp (Procedure.second Nat.bits _)).precompose blockFields

/-- Native access to the stride between copies. -/
noncomputable def blockStride : Procedure blockCode Nat.bits BoxBlock.stride :=
  ((Procedure.first Nat.bits _).comp ((Procedure.second Nat.bits _).comp (Procedure.second Nat.bits _))).precompose blockFields

/-- Access the actual one-copy table descriptions. -/
noncomputable def blockFactors : Procedure blockCode (listCode Typed.factor) BoxBlock.factors :=
  ((Procedure.second Nat.bits _).comp ((Procedure.second Nat.bits _).comp (Procedure.second Nat.bits _))).precompose blockFields

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellEmitBoxCounts
section
/-! # Physical visit counts and global offsets for the sparse box printer

The source packet contains multiplicities in binary. Each resolved reference contributes
its multiplicity times the number of factors in one copy. Prefix sums use those binary
products directly and do not enumerate the corresponding repeated occurrences.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- Number of original factor occurrences at one resolved box descriptor. -/
noncomputable def blockMultiplicity : Procedure blockCode Nat.bits (fun b => b.copies * b.factors.length) :=
  Procedure.binaryMul.comp (blockCopies.pair ((Procedure.listLength Typed.factor (.truth [] [])).comp blockFactors))

noncomputable def oneWeight :
    Procedure (prodCode emptyCode blockCode) Nat.bits
      (fun x : Unit × BoxBlock => x.2.copies*x.2.factors.length) :=
  blockMultiplicity.comp (Procedure.second emptyCode blockCode)

noncomputable def weights : Procedure Typed.directory Typed.naturals
    (fun d => d.blocks.map fun b => b.copies*b.factors.length) :=
  (Procedure.listMapWith (f := fun (_ : Unit) (b : BoxBlock) => b.copies*b.factors.length)
    (⟨0,0,0,[]⟩ : BoxBlock) 0 oneWeight).comp
    ((Procedure.constant Typed.directory emptyCode ()).pair getBlocks)

theorem fold_sum (xs : List ℕ) (n : ℕ) :
    xs.foldl (fun acc x => x+acc) n = xs.sum+n := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

theorem sum_length (xs : List ℕ) (n : ℕ) :
    (xs.sum+n).bits.length ≤ (listCode Nat.bits xs).length+n.bits.length := by
  induction xs generalizing n with
  | nil => simp [listCode]
  | cons x xs ih =>
    have h := ih (x+n)
    have hx := bits_length_add x n
    rw [listCode_length_cons]
    simpa only [List.sum_cons, Nat.add_right_comm x xs.sum n, Nat.add_comm (x+n) xs.sum] using
      (show (xs.sum+(x+n)).bits.length ≤ 2*x.bits.length+2+(listCode Nat.bits xs).length+n.bits.length by omega)

noncomputable def sumBinary : Procedure Typed.naturals Nat.bits List.sum := by
  let fold := Procedure.foldList 0 Procedure.binaryAdd Polynomial.X (by
    intro xs n i
    change ((xs.take i).foldl (fun acc x => x+acc) n).bits.length ≤ _
    rw [fold_sum,Polynomial.eval_X]
    exact (sum_length _ _).trans (Nat.add_le_add_right (listCode_length_take_le Nat.bits i xs) _))
  exact (fold.comp ((Procedure.identity Typed.naturals).pair (Procedure.constant _ Nat.bits 0))).congrFun
    (fun xs => by change xs.foldl _ 0 = _; rw [fold_sum,Nat.add_zero])

/-- The actual typed packet computes the total visit count without expanding any site copy. -/
noncomputable def getVisitCount : Procedure Typed.directory Nat.bits Directory.visitCount :=
  sumBinary.comp weights

noncomputable def takeWeights : Procedure (prodCode Typed.naturals Nat.bits) Typed.naturals
    (fun x => x.1.take x.2) := by
  let xs := Procedure.first Typed.naturals Nat.bits
  let i := Procedure.second Typed.naturals Nat.bits
  let n := (Procedure.listLength Nat.bits 0).comp xs
  let left := Procedure.binarySub.comp (n.pair i)
  let rev := Procedure.listReverse Nat.bits 0
  let keep := (Procedure.listDrop Nat.bits).comp (left.pair (rev.comp xs))
  apply (rev.comp keep).congrFun
  rintro ⟨l,j⟩
  change (l.reverse.drop (l.length-j)).reverse = l.take j
  rw [← List.rdrop_eq_reverse_drop_reverse, List.rdrop]
  by_cases h : j ≤ l.length
  · rw [Nat.sub_sub_self h]
  · rw [Nat.sub_eq_zero_of_le (by omega : l.length ≤ j),Nat.sub_zero,
      List.take_length,List.take_of_length_le (by omega)]

/-- Original global row number of the first factor in the indexed box. The input box index
may exceed the number of descriptors, in which case the full prefix sum is returned. -/
noncomputable def getBlockStart : Procedure (prodCode Typed.directory Nat.bits) Nat.bits
    (fun x => ((x.1.blocks.take x.2).map (fun b => b.copies*b.factors.length)).sum) := by
  let w := weights.comp (Procedure.first Typed.directory Nat.bits)
  let i := Procedure.second Typed.directory Nat.bits
  exact (sumBinary.comp (takeWeights.comp (w.pair i))).congrFun (fun x => by
    change (((x.1.blocks.map _).take x.2).sum) = _
    rw [List.map_take])

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0278x1
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskSetup
section
/-! # Native setup for the owned cell-task table scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM


private theorem controlEval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (controlWord d f).fixedEval pub z = ⟨Function.update
      (Function.update (Function.update z.reg 63 f.val) 62 (z.reg 61+f.val)) d
        (z.mem (z.reg 61+f.val)),z.mem⟩ := by
  simp (config := {decide:=true}) [controlWord,Code.block,Code.fixedEval,Code.evalNat,addressOp]

set_option maxHeartbeats 2000000 in
/-- Load the public directory and allocation headers without writing any shared word. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (hp : (pub 0).val = l.frame) (fields : l.Fields (readings m)) (room : l.Room (readings m) w) :
    BoundedRun pub mac setup s m setup.slots (fun z => l.Ready 0 0 z ∧ z.mem=readings m) := by
  have hpub : readings pub 0 = l.frame := hp
  obtain ⟨⟨ft,fm,fc,fn,fb,fo,fr,fh⟩,⟨h0,h1,h2,h3,h4,h5,h6,h7⟩⟩ := fields
  have fs (d : Reg) (f : Word 8) (z : NatState) (hf : f.val ≤ 92) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe _ _ _ _ _ (by rw [hpub]; have := room.frame; omega)
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide:=true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,readFrame_fixedEval,addressOpFits,addressOp,NatState.ofWords,hpub,ft,fm,fc,fn,fb,fo,fr,fh,
      h0,h1,h2,h3,h4,h5,h6,
      fs _ _ _ (by decide : (0 : Word 8).val ≤ 92),fs _ _ _ (by decide : (15 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (14 : Word 8).val ≤ 92),fs _ _ _ (by decide : (72 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (87 : Word 8).val ≤ 92),fs _ _ _ (by decide : (7 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (92 : Word 8).val ≤ 92),fs _ _ _ (by decide : (89 : Word 8).val ≤ 92),controlWord]
    have := room.frame
    have := room.control
    have := room.sorted
    have := room.offsets
    have hw : 0 < w := by by_contra! z; have := Nat.eq_zero_of_le_zero z; subst w; norm_num at *
    have hpow := Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2)
    omega
  apply (setup.runFixed pub mac s m safe).mono le_rfl
  rintro z rfl
  constructor
  · intro r hr
    rcases r with ⟨r,hr'⟩
    change r < 20 at hr
    interval_cases r <;> simp (config := {decide:=true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
      readFrame_fixedEval,controlEval,NatState.ofWords,addressOp,Layout.regValue,hpub,ft,fm,fc,fn,fb,fo,fr,fh,h0,h1,h2,h3,h4,h5,h6,h7]
  · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,controlEval,NatState.ofWords]

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskOwnership
section
/-! # Compact local task ordinals and the full set of owned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open scoped Classical

variable (l : Layout) (mem : ℕ → ℕ)

/-- Global cells owned by the executing team. -/
abbrev Owned := {c : Fin l.cells // l.owner mem c.val=l.team}

/-- Map a global owned cell to its native local task-table position. -/
noncomputable def ownedOrder : Owned l mem ≃ Fin (l.before mem l.cells) :=
  let f (c : Owned l mem) : Fin (l.before mem l.cells) :=
    ⟨l.before mem c.val.val,l.before_strict mem c.val.isLt c.property⟩
  Equiv.ofBijective f ⟨by
    intro a b h
    have he : l.before mem a.val.val = l.before mem b.val.val := congrArg Fin.val h
    apply Subtype.ext; apply Fin.ext
    rcases lt_trichotomy a.val.val b.val.val with h|h|h
    · have := l.before_strict mem h a.property; omega
    · exact h
    · have := l.before_strict mem h b.property; omega,
    by intro j; obtain ⟨c,hc,ho,hj⟩ := l.before_surjective mem j.isLt; exact ⟨⟨⟨c,hc⟩,ho⟩,Fin.ext hj⟩⟩

/-- The global cell referred to by a task of the compact local scan. -/
noncomputable def globalCell (j : ℕ) : ℕ :=
  if h : j < l.before mem l.cells then ((ownedOrder l mem).symm ⟨j,h⟩).val.val else 0

/-- Within the true table each decoded cell is owned and has precisely the requested local ordinal. -/
theorem global_spec {j : ℕ} (hj : j < l.before mem l.cells) :
    globalCell l mem j < l.cells ∧ l.owner mem (globalCell l mem j)=l.team ∧
      l.before mem (globalCell l mem j)=j := by
  rw [globalCell,dite_eq_left hj]
  let u := (ownedOrder l mem).symm ⟨j,hj⟩
  exact ⟨u.val.isLt,u.property,congrArg Fin.val ((ownedOrder l mem).apply_symm_apply ⟨j,hj⟩)⟩

/-- Every owned global cell points back to its unique emitted task row. -/
theorem global_at {c : ℕ} (hc : c < l.cells) (ho : l.owner mem c=l.team) :
    globalCell l mem (l.before mem c)=c := by
  let u : Owned l mem := ⟨⟨c,hc⟩,ho⟩
  rw [globalCell,dite_eq_left (l.before_strict mem hc ho)]
  exact congrArg (fun v : Owned l mem => v.val.val) ((ownedOrder l mem).symm_apply_apply u)

/-- Exact per-team work, data lengths, or other additive charges reindexed by global owner. -/
theorem sum_owned {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    (∑ j : Fin (l.before mem l.cells), f (globalCell l mem j.val)) =
      ∑ c : Fin l.cells, if l.owner mem c.val=l.team then f c.val else 0 := by
  rw [← (ownedOrder l mem).sum_comp]
  have he (u : Owned l mem) : globalCell l mem ((ownedOrder l mem) u).val = u.val.val :=
    global_at l mem u.val.isLt u.property
  simp only [he]
  rw [← Finset.sum_filter,Finset.sum_subtype (p := fun c : Fin l.cells => l.owner mem c.val=l.team) _
    (fun _ => by simp) (fun c => f c.val)]

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskStep
section
/-! # Native memory stores and the ownership branch of one cell task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM Packing.Directory.ISA

theorem pushEval (rs : List Reg) (pub : Arg → ℕ) (z : NatState) (a : ℕ)
    (one : z.reg 1=1) (ptr : z.reg 20=a) (apart : ∀ r ∈ rs, r ≠ 20) :
    (pushWords rs).fixedEval pub z =
      ⟨Function.update z.reg 20 (a+rs.length),putNat z.mem a (rs.map z.reg)⟩ := by
  induction rs generalizing a z with
  | nil =>
    simp only [pushWords,Code.fixedEval,Code.evalNat,List.length_nil,Nat.add_zero,List.map_nil,putNat,← ptr,
      Function.update_eq_self]
  | cons r rs ih =>
    let z' : NatState := ⟨Function.update z.reg 20 (a+1),Function.update z.mem a (z.reg r)⟩
    have hmap : rs.map z'.reg = rs.map z.reg := by
      apply List.map_congr_left
      intro v hv
      exact Function.update_of_ne (apart v (List.mem_cons_of_mem r hv)) ..
    have h := ih z' (a+1) (by simp [z',one]) (by simp [z'])
      (fun v hv => apart v (List.mem_cons_of_mem _ hv))
    rw [hmap] at h
    simp only [pushWords,Code.fixedEval,Code.evalNat,addressOp,one,ptr,List.length_cons,List.map_cons,putNat]
    simpa only [z',Function.update_idem,Nat.add_right_comm a 1 rs.length,Nat.add_assoc] using h

theorem pushSafe (rs : List Reg) (pub : Arg → ℕ) (z : NatState) (w : ℕ)
    (one : z.reg 1=1) (room : z.reg 20+rs.length < 2^w) : (pushWords rs).fixedSafe w pub z := by
  induction rs generalizing z with
  | nil => trivial
  | cons r rs ih =>
    let z' : NatState := ⟨Function.update z.reg 20 (z.reg 20+1),Function.update z.mem (z.reg 20) (z.reg r)⟩
    have h := ih z' (by simp [z',one]) (by simpa [z',Nat.add_assoc,Nat.add_comm 1] using room)
    simp only [pushWords,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,Code.evalNat,addressOp,addressOpFits,one,true_and]
    exact ⟨by simp only [List.length_cons] at room; omega,h⟩

private theorem ready_update (l : Layout) (i j k : ℕ) (z : NatState) (hr : l.Ready i j z)
    (out : NatState) (ht : ∀ r : Reg, r.val < 20 → r ≠ 18 → r ≠ 19 → out.reg r=z.reg r)
    (hi : out.reg 18=i+1) (hj : out.reg 19=k) : l.Ready (i+1) k out := by
  intro r hh
  by_cases a : r=18
  · subst r
    exact hi
  by_cases b : r=19
  · subst r
    exact hj
  rw [ht r hh a b,hr r hh]
  rcases r with ⟨r,rr⟩
  change r < 20 at hh
  interval_cases r <;> first | rfl | contradiction

private abbrev seven : List Reg := [24,25,26,27,28,29,30]

private def writeOwner (l : Layout) (original : ℕ → ℕ) (i : ℕ) (z : NatState) : NatState :=
  ⟨z.reg,Function.update z.mem (l.call i) (l.owner original i)⟩

private def afterEmit (l : Layout) (original : ℕ → ℕ) (i j : ℕ) (z : NatState) : NatState :=
  let a := l.tasks+7*j
  ⟨Function.update (Function.update z.reg 20 (a+7)) 19 (j+1),putNat z.mem a (l.row original i)⟩

private theorem emit_eval (l : Layout) (original : ℕ → ℕ) (pub : Arg → ℕ)
    (i j : ℕ) (z : NatState) (h : l.Gathered original i j z) (own : l.owner original i=l.team) :
    emit.fixedEval pub z = afterEmit l original i j z := by
  have one : z.reg 1=1 := h.ready 1 (by decide)
  have cursor : z.reg 19=j := h.ready 19 (by decide)
  have push := pushEval seven pub z (l.tasks+7*j) one h.next (by decide)
  rw [show seven.map z.reg = l.row original i from h.fields own] at push
  change (Code.binary .add 19 19 1).fixedEval pub ((pushWords seven).fixedEval pub z) = _
  rw [push]
  simp (config := {decide:=true}) [Code.fixedEval,Code.evalNat,addressOp,afterEmit,seven,one,cursor]

private theorem emit_safe {w : ℕ} (l : Layout) (original : ℕ → ℕ) (pub : Arg → ℕ)
    (i j : ℕ) (z : NatState) (h : l.Gathered original i j z) (fit : l.tasks+7*j+7 < 2^w) :
    emit.fixedSafe w pub z := by
  have one : z.reg 1=1 := h.ready 1 (by decide)
  have cursor : z.reg 19=j := h.ready 19 (by decide)
  have push := pushEval seven pub z (l.tasks+7*j) one h.next (by decide)
  change (pushWords seven).fixedSafe w pub z ∧
    (Code.binary .add 19 19 1).fixedSafe w pub ((pushWords seven).fixedEval pub z)
  refine ⟨pushSafe seven pub z w one (by change z.reg 20+7 < _; rwa [h.next]),?_⟩
  rw [push]
  simp (config := {decide:=true}) [Code.fixedSafe,Code.safeReadOnly,addressOpFits,one,cursor]
  omega

private theorem commit_effect {w : ℕ} (l : Layout) (original : ℕ → ℕ) (room : l.Room original w)
    (pub : Arg → ℕ) (i : ℕ) (hi : i < l.cells) (z : NatState)
    (hg : l.Gathered original i (l.before original i) z) (hm : z.mem=l.image original i) :
    commitRow.fixedSafe w pub z ∧
    l.Ready (i+1) (l.before original (i+1)) (commitRow.fixedEval pub z) ∧
    (commitRow.fixedEval pub z).mem=l.image original (i+1) := by
  let j := l.before original i
  let u := writeOwner l original i z
  have hu : (Code.store 30 21).fixedEval pub z = u := by simp only [Code.fixedEval,hg.call,hg.owner,u,writeOwner]
  have gu : l.Gathered original i j u := ⟨hg.ready,hg.next,hg.owner,hg.fields,hg.call⟩
  let branch : Code := .ifEq 21 4 emit .nop
  let v := branch.fixedEval pub u
  have own : u.reg 21=l.owner original i := hg.owner
  have team : u.reg 4=l.team := hg.ready 4 (by decide)
  have idx : u.reg 18=i := hg.ready 18 (by decide)
  have cur : u.reg 19=j := hg.ready 19 (by decide)
  have one : u.reg 1=1 := hg.ready 1 (by decide)
  have ev : v = if l.owner original i=l.team then afterEmit l original i j u else u := by
    change (if u.reg 21=u.reg 4 then emit.fixedEval pub u else (Code.nop.fixedEval pub u)) = _
    rw [own,team]
    split
    · exact emit_eval l original pub i j u gu (by assumption)
    · rfl
  have hj := l.before_le original i
  have fits : l.tasks+7*j+7 < 2^w := by change l.tasks+7*l.before original i+7 < _; have := room.tasks; omega
  have sb : branch.fixedSafe w pub u := by
    change (if u.reg 21=u.reg 4 then emit.fixedSafe w pub u else Code.nop.fixedSafe w pub u)
    rw [own,team]; split
    · exact emit_safe l original pub i j u gu fits
    · trivial
  have keep (r : Reg) (h19 : r ≠ 19) (h20 : r ≠ 20) : v.reg r=u.reg r := by
    rw [ev]
    split <;> simp [afterEmit,h19,h20]
  have idx' := (keep 18 (by decide) (by decide)).trans idx
  have one' := (keep 1 (by decide) (by decide)).trans one
  have last : v.reg 19=l.before original (i+1) := by
    rw [ev,Layout.before]
    split <;> simp [afterEmit,cur,j]
  have mv : v.mem=l.image original (i+1) := by
    rw [ev,Layout.image]
    split <;> simp [afterEmit,u,writeOwner,hm,j]
  have fin : commitRow.fixedEval pub z = ⟨Function.update v.reg 18 (i+1),v.mem⟩ := by
    change (Code.binary .add 18 18 1).fixedEval pub
      (branch.fixedEval pub ((Code.store 30 21).fixedEval pub z)) = _
    rw [hu]
    change (Code.binary .add 18 18 1).fixedEval pub v = _
    simp only [Code.fixedEval,Code.evalNat,addressOp,idx',one']
  have safe : commitRow.fixedSafe w pub z := by
    change True ∧ branch.fixedSafe w pub ((Code.store 30 21).fixedEval pub z) ∧
      (Code.binary .add 18 18 1).fixedSafe w pub (branch.fixedEval pub ((Code.store 30 21).fixedEval pub z))
    rw [hu]
    refine ⟨trivial,sb,?_⟩
    change v.reg 18 + v.reg 1 < 2^w
    rw [idx',one']; have := room.calls; omega
  rw [fin]
  refine ⟨safe,ready_update l i j _ u gu.ready _ ?_ ?_ ?_,mv⟩
  · intro r rr h18 h19
    have h20 : r ≠ 20 := fun e => by subst r; exact (by decide : ¬ (20 : Reg).val < 20) rr
    exact (Function.update_of_ne h18 ..).trans (keep r h19 h20)
  · change Function.update v.reg (18 : Reg) (i+1) 18 = i+1
    simp
  · change Function.update v.reg (18 : Reg) (i+1) 19 = l.before original (i+1)
    rw [Function.update_of_ne (by decide : (19 : Reg) ≠ 18)]
    exact last

/-- One actual iteration writes the public owner and conditionally adds one typed task.
Only source addresses of the current cell need to agree with the original memory. -/
theorem body_step {w : ℕ} (l : Layout) (original : ℕ → ℕ) (room : l.Room original w)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (i : ℕ) (hi : i < l.cells) (s : Bank w) (m : Memory w)
    (hr : l.Ready i (l.before original i) (.ofWords s m)) (hm : readings m = l.image original i) :
    BoundedRun pub mac body s m body.slots (fun z =>
      l.Ready (i+1) (l.before original (i+1)) z ∧ z.mem=l.image original (i+1)) := by
  let j := l.before original i
  let z := NatState.ofWords s m
  have hs : l.Reads original z.mem i := by
    intro a ha; change readings m a=original a
    rw [hm]; exact l.image_input original room hi.le hi ha
  have safe := gather_safe l original room (readings pub) i j z hi (l.before_le original i) hr hs
  have first := (gather.runFixed pub mac s m safe).mono le_rfl (fun out eqn => eqn ▸
    gather_eval l original (readings pub) i j z hr hs)
  apply first.seq
  rintro t mt ⟨hg,hmem⟩
  have h := commit_effect l original room (readings pub) i hi (.ofWords t mt) hg (hmem.trans hm)
  exact (commitRow.runFixed pub mac t mt h.1).mono le_rfl (fun out eqn => eqn ▸ h.2)

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportOrder
section
/-! # The native report row order is the filtered list of global cell numbers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

variable (l : Layout) (mem : ℕ → ℕ)

/-- At each global cursor the compact rows already filled are exactly the
owned cells below that cursor, in increasing order. -/
theorem globalCell_prefix (c : ℕ) (hc : c ≤ l.cells) :
    (List.ofFn fun i : Fin (l.before mem c) => globalCell l mem i.val) =
      (List.range c).filter fun a => decide (l.owner mem a=l.team) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have before := ih (Nat.le_of_succ_le hc)
    rw [List.range_succ,List.filter_append]
    by_cases owned : l.owner mem c=l.team
    · have extend : l.before mem (c+1)=l.before mem c+1 := by simp only [Layout.before,ite_eq_left owned]
      simp only [extend,List.ofFn_succ',Fin.val_cast,Fin.val_castSucc,Fin.val_last,List.concat_eq_append]
      rw [before,global_at l mem hc owned]
      simp [owned]
    · simp [Layout.before,owned,before]

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end
end
end
