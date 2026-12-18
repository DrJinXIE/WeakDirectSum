module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G013
public import OAI.Compact.P051
public import OAI.Fused.B0022

@[expose] public section

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalTallyGather
section


/-!
# Reading report operands through a public address vector

The public vector names one bit address per digit, from high to low. Its elements can
refer to arbitrary words in the cell's report bank. Each instruction iteration reads
the next address, reads that bit, rejects a nonbinary value and doubles the accumulator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyGather

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ}

/-- Public address vector and the verified Boolean digits it reaches. -/
def DigitsAt (m : Memory w) : ℕ → List Bool → Prop
  | _, [] => True
  | p, b::bs => (m (m p).val).val = b.toNat ∧ DigitsAt m (p+1) bs

/-- Natural accumulation with the most significant digit first. -/
def readDigits (a : ℕ) (bs : List Bool) : ℕ := bs.foldl (fun x b => x+x+b.toNat) a

private theorem le_readDigits (a : ℕ) (bs : List Bool) : a ≤ readDigits a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    change a ≤ readDigits (a+a+b.toNat) bs
    exact Nat.le_trans (by omega) (ih _)

/-- Reversing an address vector for a little-endian field preserves its specified value. -/
theorem readDigits_reverse (bs : List Bool) : readDigits 0 bs.reverse = VPVNP.TapeWord.value bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [readDigits,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,
      VPVNP.TapeWord.value] at *
    omega

/-- Read one address and bit, and accumulate it only after checking that it is binary. -/
def digitBody : Code := .seq (.load 56 50) (.seq (.load 56 56) (.ifLt 63 56 .reject
  (.block [.binary .add 55 55 55, .binary .add 55 55 56, .binary .add 50 50 63])))

/-- Gather the bits whose addresses occupy the half-open interval in registers 50 and 52.
The value of register 55 is the accumulator. -/
def gather : Code := .whileLt 50 52 digitBody

private theorem body_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (p a : ℕ) (b : Bool)
    (hp : (s 50).val = p) (ha : (s 55).val = a) (h1 : (s 63).val = 1)
    (hb : (m (m p).val).val = b.toNat) (hval : a+a+b.toNat < 2^w) (hptr : p+1 < 2^w) :
    ∃ es t, Runs pub mac digitBody s m es t m ∧ traceCost es ≤ digitBody.slots ∧
      (t 50).val = p+1 ∧ (t 55).val = a+a+b.toNat ∧
      ∀ i : Reg, i ≠ 50 → i ≠ 55 → i ≠ 56 → t i = s i := by
  have hn : ¬ 1 < b.toNat := by cases b <;> decide
  have safe : digitBody.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [digitBody,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,
      addressOpFits,addressOp,readings,hp,ha,h1,hb,hn,hptr,hval]
    omega
  obtain ⟨es,t,r,hc,ht⟩ := Code.runReadOnly digitBody pub mac m s safe
  have hm : readings t 50 = p+1 ∧ readings t 55 = a+a+b.toNat := by
    rw [ht]
    simp [digitBody,Code.block,Code.evalNat,Function.update,addressOp,readings,hp,ha,h1,hb,hn]
  refine ⟨es,t,r,hc,hm.1,hm.2,?_⟩
  intro i h50 h55 h56
  apply Fin.ext
  change readings t i = readings s i
  rw [ht]
  simp [digitBody,Code.block,Code.evalNat,Function.update,readings,hp,hb,h1,hn,h50,h55,h56]

/-- Genuine execution through an arbitrary address vector. It costs at most eight ticks per
bit and preserves every register outside the pointer, accumulator and bit scratch. -/
theorem gather_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bs : List Bool) (p a stop : ℕ)
    (hp : (s 50).val = p) (ha : (s 55).val = a) (hstop : (s 52).val = stop)
    (h1 : (s 63).val = 1) (hlen : p+bs.length = stop)
    (hbits : DigitsAt m p bs) (hval : readDigits a bs < 2^w) :
    ∃ es t, Runs pub mac gather s m es t m ∧ traceCost es ≤ 8*bs.length+1 ∧
      (t 50).val = stop ∧ (t 55).val = readDigits a bs ∧
      ∀ i : Reg, i ≠ 50 → i ≠ 55 → i ≠ 56 → t i = s i := by
  induction bs generalizing s p a with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at hlen
    refine ⟨_,s,.whileDone (by change ¬(s 50).val < (s 52).val; omega), ?_,hp.trans hlen,ha,
      fun _ _ _ _ => rfl⟩
    simp [traceCost,VPVNP.RAMBuckets.cost,tick,TeamTranscript.Action.extra]
  | cons b bs ih =>
    change readDigits (a+a+b.toNat) bs < 2^w at hval
    simp only [List.length_cons] at hlen
    have hlimit : stop < 2^w := hstop ▸ (s 52).isLt
    obtain ⟨a₁,t,r,hc,htp,hta,preserve⟩ := body_runs pub mac s m p a b hp ha h1 hbits.1
      ((le_readDigits _ _).trans_lt hval) (by omega)
    obtain ⟨a₂,z,r₂,hc₂,hzp,hza,preserve₂⟩ := ih t (p+1) (a+a+b.toNat) htp hta
      (by rw [preserve 52 (by decide) (by decide) (by decide),hstop])
      (by rw [preserve 63 (by decide) (by decide) (by decide),h1])
      (by omega) hbits.2 hval
    refine ⟨_,z,.whileStep (by change (s 50).val < (s 52).val; omega) r r₂,?_,hzp,hza,
      fun i h50 h55 h56 => (preserve₂ i h50 h55 h56).trans (preserve i h50 h55 h56)⟩
    change 1+traceCost (a₁++a₂) ≤ _
    rw [show traceCost (a₁++a₂) = traceCost a₁+traceCost a₂ from VPVNP.RAMBuckets.cost_append ..]
    have hslots : digitBody.slots = 7 := by decide
    simp only [List.length_cons]; omega

end DiagonalTallyGather

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalTallyMaterialize
section


/-! # Native materialization of assignment-dependent tally records

The public description of a record contains a coordinate base, an address of a
coordinate offset, a half-open vector of bit addresses, and an address of a shift.
The offset and shift words can be delivered fields of the selected batch. Digits come
from the verified cell report or from a packet's actual assignment. Only the output
pair contains the resulting coordinate and the shifted value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyMaterialize

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM DiagonalTallyGather

/-- One physical operand with the mathematical values witnessed by the delivered
words and the assignments at its named bit addresses. -/
structure Operand where
  /-- Fixed part of the coordinate, such as the number of parameter coordinates. -/
  base : ℕ
  /-- Address of the coordinate offset supplied by a record or packet. -/
  offsetAddr : ℕ
  /-- Actual value of the offset at that address. -/
  offset : ℕ
  /-- First word of the public vector of digit addresses. -/
  digitsAddr : ℕ
  /-- Raw bit addresses and actual values, highest significance first. -/
  digits : List (ℕ × Bool)
  /-- Address of the binary place in the delivered unary descriptor, or a zero word. -/
  placeAddr : ℕ
  /-- Actual value of that delivered place. -/
  place : ℕ

/-- Coordinate and increment of an instantiated native record. -/
def Operand.pair (o : Operand) : ℕ × ℕ :=
  (o.base+o.offset, readDigits 0 (o.digits.map Prod.snd) * 2^o.place)

variable {w : ℕ}

/-- Both words read by each indirect bit probe have the designated values. -/
def digitRefsAt (m : Memory w) : ℕ → List (ℕ × Bool) → Prop
  | _, [] => True
  | p, (a,b)::xs => (m p).val = a ∧ (m a).val = b.toNat ∧ digitRefsAt m (p+1) xs

/-- Physical five-word descriptor and the data reached by its pointers. -/
def Operand.resident (o : Operand) (m : Memory w) (p : ℕ) : Prop :=
  (m p).val = o.base ∧ (m (p+1)).val = o.offsetAddr ∧ (m o.offsetAddr).val = o.offset ∧
  (m (p+2)).val = o.digitsAddr ∧ (m (p+3)).val = o.digitsAddr+o.digits.length ∧
  (m (p+4)).val = o.placeAddr ∧ (m o.placeAddr).val = o.place ∧
  digitRefsAt m o.digitsAddr o.digits

/-- Exact natural output in the machine word, including its place computation. -/
def Operand.fits (o : Operand) (w : ℕ) : Prop :=
  o.pair.1 < 2^w ∧ o.place < w ∧ o.pair.2 < 2^w

/-- Load all five fields, gather the dynamic coordinate offset and shift, and advance
the public descriptor cursor by one row. -/
def loadOperand : Code := .block [
  .load 48 40, .binary .add 40 40 63, .load 56 40, .load 56 56, .binary .add 48 48 56,
  .binary .add 40 40 63, .load 50 40, .binary .add 40 40 63, .load 52 40,
  .binary .add 40 40 63, .load 49 40, .load 49 49, .binary .add 40 40 63, .constant 55 0]

/-- Write the coordinate and its shifted increment to adjacent output words. -/
def emitPair : Code := .block [.binary .shiftLeft 55 55 49, .store 42 48,
  .binary .add 42 42 63, .store 42 55, .binary .add 42 42 63]

/-- Process one physical descriptor into the scatter routine's exact wire format. -/
def body : Code := .seq loadOperand (.seq DiagonalTallyGather.gather emitPair)

/-- The descriptor region is in registers 40 and 41. Register 42 addresses the first
output word. The cursor advances by five input words and two output words per record. -/
def loop : Code := .whileLt 40 41 body

/-- Load the input descriptor pointer from slot 44, the number of records from 35, and
the destination array from 34. This table does not depend on the parsed batch. -/
def setup : Code := .block [readFrame 40 60 61 44,
  readFrame 41 60 61 35, readFrame 42 60 61 34,
  .constant 63 1, .constant 57 5, .binary .mul 41 41 57, .binary .add 41 40 41]

/-- The entry after private calls and before the native tally's scatter loop. -/
def materialize : Code := .seq setup loop

/-- Registers maintained at the start of each outer iteration. -/
def ready (s : Bank w) (p stop dst : ℕ) : Prop :=
  (s 40).val = p ∧ (s 41).val = stop ∧ (s 42).val = dst ∧ (s 63).val = 1

/-- Physical memory after a single generated scatter record. -/
def storePair (m : Memory w) (p : ℕ) (r : ℕ × ℕ) : Memory w :=
  Function.update (Function.update m p (word w r.1)) (p+1) (word w r.2)

theorem digitsAt_of_refsAt (m : Memory w) (p : ℕ) (xs : List (ℕ × Bool))
    (h : digitRefsAt m p xs) : DigitsAt m p (xs.map Prod.snd) := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    exact ⟨by rw [h.1]; exact h.2.1, ih _ h.2.2⟩

set_option maxRecDepth 4000 in
private theorem load_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (o : Operand) (p stop dst : ℕ) (hs : ready s p stop dst)
    (hr : o.resident m p) (hptr : p+5 < 2^w) (hf : o.fits w) :
    ∃ es t, Runs pub mac loadOperand s m es t m ∧ traceCost es ≤ loadOperand.slots ∧
      ready t (p+5) stop dst ∧ (t 48).val = o.pair.1 ∧ (t 49).val = o.place ∧
      (t 50).val = o.digitsAddr ∧ (t 52).val = o.digitsAddr+o.digits.length ∧ (t 55).val = 0 := by
  obtain ⟨h40,h41,h42,h63⟩ := hs
  obtain ⟨hbase,hOffsetAddr,hOffset,hDigits,hDigitsEnd,hPlaceAddr,hPlace,_⟩ := hr
  have hcoord : o.base+o.offset < 2^w := hf.1
  have safe : loadOperand.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [loadOperand,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,
      addressOpFits,addressOp,readings,h40,h63,hbase,hOffsetAddr,hOffset,hcoord]
    omega
  obtain ⟨es,t,r,hc,ht⟩ := Code.runReadOnly loadOperand pub mac m s safe
  refine ⟨es,t,r,hc,?_⟩
  change (readings t 40 = _ ∧ readings t 41 = _ ∧ readings t 42 = _ ∧ readings t 63 = _) ∧
    readings t 48 = _ ∧ readings t 49 = _ ∧ readings t 50 = _ ∧ readings t 52 = _ ∧ readings t 55 = _
  rw [ht]
  simp [loadOperand,Code.block,Code.evalNat,Function.update,addressOp,readings,h40,h41,h42,h63,
    hbase,hOffsetAddr,hOffset,hDigits,hDigitsEnd,hPlaceAddr,hPlace,Operand.pair]

private theorem emit_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (o : Operand) (p stop dst : ℕ) (hs : ready s p stop dst)
    (hcoord : (s 48).val = o.pair.1) (hplace : (s 49).val = o.place)
    (hval : (s 55).val = readDigits 0 (o.digits.map Prod.snd))
    (hdst : dst+2 < 2^w) (hf : o.fits w) :
    ∃ es t, Runs pub mac emitPair s m es t (storePair m dst o.pair) ∧ traceCost es = 5 ∧
      ready t p stop (dst+2) := by
  obtain ⟨h40,h41,h42,h63⟩ := hs
  have h48 : s 48 = word w o.pair.1 := Fin.ext (hcoord.trans (word_val _ _ hf.1).symm)
  have shift : BinaryOp.shiftLeft.eval (s 55) (s 49) = word w o.pair.2 := by
    simp [BinaryOp.eval,hplace,hf.2.1,Nat.shiftLeft_eq,hval,Operand.pair,word]
  have hd1 : (s 42+s 63).val = dst+1 := by rw [Fin.val_add,h42,h63,Nat.mod_eq_of_lt (by omega)]
  have hd2 : (s 42+s 63+s 63).val = dst+2 := by rw [Fin.val_add,hd1,h63,Nat.mod_eq_of_lt (by omega)]
  let e := effect false s m emitPair
  have r := effect_runs pub mac false s m emitPair (by decide)
  change Runs pub mac emitPair s m e.trace e.bank e.mem at r
  have hm : e.mem = storePair m dst o.pair := by
    change Function.update (Function.update m (s 42).val (s 48)) (s 42+s 63).val
      (BinaryOp.shiftLeft.eval (s 55) (s 49)) = storePair m dst o.pair
    rw [h42,h48,hd1,shift]
    rfl
  rw [hm] at r
  refine ⟨_,_,r,?_,?_⟩
  · rw [DiagonalTallyRAM.ordinary_cost (by decide) r]; rfl
  · simp [ready,e,emitPair,Code.block,effect,Function.update,BinaryOp.eval,h40,h41,h63,hd2]

/-- One materialized record has the exact integer coordinate and increment from
the delivered words and private bits. -/
theorem body_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (o : Operand) (p stop dst : ℕ) (hs : ready s p stop dst)
    (hr : o.resident m p) (hf : o.fits w) (hptr : p+5 < 2^w) (hdst : dst+2 < 2^w) :
    ∃ es t, Runs pub mac body s m es t (storePair m dst o.pair) ∧
      traceCost es ≤ 20+8*o.digits.length ∧ ready t (p+5) stop (dst+2) := by
  obtain ⟨a,t,ra,ha,rt,t48,t49,t50,t52,t55⟩ := load_runs pub mac s m o p stop dst hs hr hptr hf
  have hv : readDigits 0 (o.digits.map Prod.snd) < 2^w := by
    apply lt_of_le_of_lt _ hf.2.2
    apply Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  obtain ⟨b,u,rb,hb,_,u55,pr⟩ := DiagonalTallyGather.gather_runs pub mac t m (o.digits.map Prod.snd)
    o.digitsAddr 0 _ t50 t55 t52 rt.2.2.2 (by simp) (digitsAt_of_refsAt m _ _ hr.2.2.2.2.2.2.2) hv
  have ru : ready u (p+5) stop dst := by
    simpa only [ready,pr 40 (by decide) (by decide) (by decide),
      pr 41 (by decide) (by decide) (by decide),pr 42 (by decide) (by decide) (by decide),
      pr 63 (by decide) (by decide) (by decide)] using rt
  obtain ⟨c,z,rc,hc,rz⟩ := emit_runs pub mac u m o _ stop dst ru
    ((congrArg Fin.val (pr 48 (by decide) (by decide) (by decide))).trans t48)
    ((congrArg Fin.val (pr 49 (by decide) (by decide) (by decide))).trans t49) u55 hdst hf
  refine ⟨_,z,ra.seq (rb.seq rc),?_,rz⟩
  unfold traceCost
  simp only [VPVNP.RAMBuckets.cost_append]
  change traceCost a+(traceCost b+traceCost c) ≤ _
  simp only [List.length_map] at hb
  have hl : loadOperand.slots = 14 := by decide
  omega

end DiagonalTallyMaterialize

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalTallyMaterializeLoop
section


/-! # Execution of the complete native sparse record producer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyMaterialize

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ}

/-- All physical source words referred to by this operand lie before a fresh output bank. -/
def Operand.before (o : Operand) (limit : ℕ) : Prop :=
  o.offsetAddr < limit ∧ o.placeAddr < limit ∧ o.digitsAddr+o.digits.length ≤ limit ∧
    ∀ r ∈ o.digits, r.1 < limit

/-- A consecutive input descriptor region and its separate indirect sources. -/
def supplied (m : Memory w) (limit : ℕ) : ℕ → List Operand → Prop
  | _, [] => True
  | p, o::os => p+5 ≤ limit ∧ o.before limit ∧ o.resident m p ∧ o.fits w ∧ supplied m limit (p+5) os

theorem refs_congr (m m' : Memory w) (limit p : ℕ) (xs : List (ℕ × Bool))
    (he : ∀ a < limit, m' a = m a) (hr : digitRefsAt m p xs) (hp : p+xs.length ≤ limit)
    (hv : ∀ r ∈ xs, r.1 < limit) : digitRefsAt m' p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨a,b⟩ := r
    simp only [List.length_cons] at hp
    refine ⟨(congrArg Fin.val (he _ (by omega))).trans hr.1,
      (congrArg Fin.val (he _ (hv _ List.mem_cons_self))).trans hr.2.1,
      ih _ hr.2.2 (by omega) (fun x hx => hv x (.tail _ hx))⟩

private theorem supplied_congr (m m' : Memory w) (limit p : ℕ) (xs : List Operand)
    (he : ∀ a < limit, m' a = m a) (h : supplied m limit p xs) : supplied m' limit p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons o os ih =>
    obtain ⟨hp,ho,hr,hf,ht⟩ := h
    refine ⟨hp,ho,?_,hf,ih _ ht⟩
    obtain ⟨a,b,c,d,e,f,g,r⟩ := hr
    obtain ⟨hOff,hPlace,hDigits,hRefs⟩ := ho
    refine ⟨?_,?_,?_,?_,?_,?_,?_,refs_congr m m' limit _ _ he r hDigits hRefs⟩
    all_goals rwa [he _ (by omega)]

/-- Successive writes in the exact two-word layout read by the scatter routine. -/
def storeAll (m : Memory w) : ℕ → List Operand → Memory w
  | _, [] => m
  | dst, o::os => storeAll (storePair m dst o.pair) (dst+2) os

/-- Source addresses and earlier output records survive every remaining write. -/
theorem storeAll_before (m : Memory w) (dst i : ℕ) (os : List Operand) (hi : i < dst) :
    storeAll m dst os i = m i := by
  induction os generalizing m dst with
  | nil => rfl
  | cons o os ih =>
    rw [storeAll,ih _ _ (by omega)]
    simp [storePair,Function.update_of_ne (by omega : i ≠ dst+1),Function.update_of_ne hi.ne]

/-- The emitted dynamic words can be passed directly to the previously verified
native scatter routine. -/
theorem storeAll_recordsAt (m : Memory w) (dst : ℕ) (os : List Operand)
    (hf : ∀ o ∈ os, o.fits w) :
    DiagonalTallyScatter.RecordsAt (storeAll m dst os) dst (os.map Operand.pair) := by
  induction os generalizing m dst with
  | nil => trivial
  | cons o os ih =>
    have h := hf o List.mem_cons_self
    refine ⟨?_,?_,ih _ _ (fun x hx => hf x (.tail _ hx))⟩
    · rw [storeAll,storeAll_before _ _ _ _ (by omega)]
      simp [storePair,word_val _ _ h.1]
    · rw [storeAll,storeAll_before _ _ _ _ (by omega)]
      simp [storePair,word_val _ _ h.2.2]

/-- An actual run of the materializer loop, using one shared instruction table for all
rows. Its work is linear in the number of rows and the number of reached bit addresses. -/
theorem loop_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (os : List Operand) (p stop dst limit : ℕ) (hs : ready s p stop dst)
    (hr : supplied m limit p os) (hsep : limit ≤ dst) (hend : p+5*os.length = stop)
    (hroom : dst+2*os.length < 2^w) :
    ∃ es t, Runs pub mac loop s m es t (storeAll m dst os) ∧
      traceCost es ≤ 21*os.length+8*(os.map fun o => o.digits.length).sum+1 ∧
      ready t stop stop (dst+2*os.length) := by
  induction os generalizing s m p dst with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at hend
    refine ⟨_,s,.whileDone (by change ¬(s 40).val < (s 41).val; rw [hs.1,hs.2.1,hend]; omega),?_,?_⟩
    · simp [traceCost,VPVNP.RAMBuckets.cost,tick,TeamTranscript.Action.extra]
    · simpa [hend] using hs
  | cons o os ih =>
    obtain ⟨_,_,resident,fits,tail⟩ := hr
    have hstop : stop < 2^w := hs.2.1 ▸ (s 41).isLt
    simp only [List.length_cons,Nat.mul_succ] at hend hroom
    obtain ⟨a,t,ra,ha,ht⟩ := body_runs pub mac s m o p stop dst hs resident fits (by omega) (by omega)
    have keep (i : ℕ) (hi : i < limit) : storePair m dst o.pair i = m i := by
      simp [storePair,Function.update_of_ne (by omega : i ≠ dst+1),Function.update_of_ne (by omega : i ≠ dst)]
    have updated := supplied_congr m _ limit (p+5) os keep tail
    obtain ⟨b,z,rb,hb,hz⟩ := ih t (storePair m dst o.pair) (p+5) (dst+2) ht updated
      (by omega) (by omega) (by omega)
    refine ⟨_,z,.whileStep (by change (s 40).val < (s 41).val; rw [hs.1,hs.2.1]; omega) ra rb,?_,?_⟩
    · change 1+traceCost (a++b) ≤ _
      rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ,Nat.mul_add]
      omega
    · simpa only [List.length_cons,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hz

theorem supplied_fits (m : Memory w) (limit p : ℕ) (os : List Operand)
    (hs : supplied m limit p os) (o : Operand) (ho : o ∈ os) : o.fits w := by
  induction os generalizing p with
  | nil => simp at ho
  | cons x xs ih =>
    rcases List.mem_cons.mp ho with rfl | h
    · exact hs.2.2.2.1
    · exact ih _ hs.2.2.2.2 h

/-- The directory points to this team's *delivered* metadata and the destination bank. -/
def frameAt (pub : Arg → Word w) (m : Memory w) (p dst n : ℕ) : Prop :=
  (m ((pub 0).val+44)).val = p ∧ (m ((pub 0).val+34)).val = dst ∧ (m ((pub 0).val+35)).val = n

/-- Execute the actual directory loader, the whole descriptor loop and all output writes. -/
theorem materialize_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (os : List Operand) (p dst limit : ℕ) (hf : frameAt pub m p dst os.length)
    (hs : supplied m limit p os) (hsep : limit ≤ dst) (hdir : (pub 0).val+44 < 2^w)
    (hin : p+5*os.length < 2^w) (hout : dst+2*os.length < 2^w) :
    ∃ es t, Runs pub mac materialize s m es t (storeAll m dst os) ∧
      traceCost es ≤ setup.slots+21*os.length+8*(os.map fun o => o.digits.length).sum+1 ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) ∧
      DiagonalTallyScatter.RecordsAt (storeAll m dst os) dst (os.map Operand.pair) := by
  obtain ⟨hp,hd,hn⟩ := hf
  have hw : w ≠ 0 := by intro hh; subst w; simp at hdir
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [setup,readFrame,Code.block,Code.evalNat,Code.safeReadOnly,readings,Function.update,addressOp,
      addressOpFits,hp,hn,Nat.mul_comm os.length 5,hw]; omega
  obtain ⟨a,t,ra,ha,ht⟩ := Code.runReadOnly setup pub mac m s safe
  have loaded : ready t p (p+5*os.length) dst := by
    change readings t 40 = _ ∧ readings t 41 = _ ∧ readings t 42 = _ ∧ readings t 63 = _
    rw [ht]
    simp [setup,readFrame,Code.block,Code.evalNat,readings,Function.update,addressOp,hp,hd,hn,Nat.mul_comm]
  obtain ⟨b,z,rb,hb,_⟩ := loop_runs pub mac t m os p _ dst limit loaded hs hsep rfl hout
  have run := ra.seq rb
  refine ⟨_,z,run,?_,DiagonalTallyRAM.ordinary_run (show DiagonalTallyRAM.ordinary materialize = true by decide) run,
    storeAll_recordsAt m dst os (supplied_fits m limit p os hs)⟩
  rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]
  omega

end DiagonalTallyMaterialize

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalTallyCellOperands
section


/-! # Connecting actual cell reports to native tally operands

The finite public directory stores addresses of reported little-endian fields. A passing
private call verifies their contents against the actual table observations. Its outer
reader constructs a weighted use record from a delivered coordinate and binary place,
and a count record per fixed gadget position.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyMaterialize

open CellSparse DiagonalTallyGather

/-- A unary occurrence names its parameter and binary place in the delivered local
record, and its one-bit use flag in the returned assignment bank. -/
def unaryOperand (paramAddr placeAddr refAddr bitAddr i j : ℕ) (b : Bool) : Operand :=
  ⟨0,paramAddr,i,refAddr,[(bitAddr,b)],placeAddr,j⟩

/-- The real branch flag contributes its binary place exactly on selection. -/
theorem unaryOperand_pair (paramAddr placeAddr refAddr bitAddr i j : ℕ) (b : Bool) :
    (unaryOperand paramAddr placeAddr refAddr bitAddr i j b).pair =
      (i,if b then 2^j else 0) := by
  cases b <;> simp [unaryOperand,Operand.pair,readDigits]

/-- Read one cell's count field, retaining every supplied bit address and reversing
only the public traversal order for the most-significant-first native accumulator. -/
def countOperand (h zeroAddr refAddr : ℕ) (D : Directory) (bank : ℕ → Bool)
    (g : Fin D.reportedCounts.length) : Operand :=
  ⟨h+g.val,zeroAddr,0,refAddr,((D.reportedCounts[g]).map (fun a => (a,bank a))).reverse,zeroAddr,0⟩

private theorem report_value (bank : ℕ → Bool) (bits : List ℕ) :
    VPVNP.TapeWord.value (bits.map bank) = CellSparse.word bank bits := by
  induction bits with
  | nil => rfl
  | cons a xs ih =>
    cases h : bank a <;> simp [CellSparse.word,VPVNP.TapeWord.value,ih,h]

/-- The native pair computed for a checked count field stores exactly the number of
observed occurrences of that gadget ID, independently of its scalar value. -/
theorem countOperand_pair (h zeroAddr refAddr : ℕ) (D : Directory) (bank : ℕ → Bool)
    (g : Fin D.reportedCounts.length) (obs : List (Bool × Option ℕ))
    (checked : countsValid bank D.reportedCounts obs) :
    (countOperand h zeroAddr refAddr D bank g).pair =
      (h+g.val,(obs.filterMap Prod.snd).count g.val) := by
  rw [Operand.pair,countOperand]
  simp only [Nat.add_zero,List.map_reverse,List.map_map,Function.comp_def,pow_zero,Nat.mul_one]
  rw [readDigits_reverse, report_value,← checked.2 g]

/-- When the mathematical private cell generator passes, its count operand reads
exactly the ID frequency, with the required observation list produced by that generator. -/
theorem countOperands_of_passing (h zeroAddr refAddr : ℕ) (D : Directory) (bank : ℕ → Bool)
    (passing : D.weight bank ≠ 0) : ∃ obs, D.observations bank = some obs ∧
      ∀ g, (countOperand h zeroAddr refAddr D bank g).pair =
        (h+g.val,(obs.filterMap Prod.snd).count g.val) := by
  classical
  unfold Directory.weight at passing
  cases ho : D.observations bank with
  | none => simp [ho] at passing
  | some obs =>
    have hv : (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs := by
      by_contra hn
      simp [ho,hn] at passing
    exact ⟨obs,rfl,fun g => countOperand_pair h zeroAddr refAddr D bank g obs hv.2⟩

/-- A chosen cube table position is named by its runtime output word and contributes
one occurrence. The one-bit operand points to a literal true word. -/
def packetOperand (h idAddr zeroAddr refAddr trueAddr id : ℕ) : Operand :=
  ⟨h,idAddr,id,refAddr,[(trueAddr,true)],zeroAddr,0⟩

/-- Each selected table position has its own exact count coordinate. -/
theorem packetOperand_pair (h idAddr zeroAddr refAddr trueAddr id : ℕ) :
    (packetOperand h idAddr zeroAddr refAddr trueAddr id).pair = (h+id,1) := by
  simp [packetOperand,Operand.pair,readDigits]

end DiagonalTallyMaterialize

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalTallyCellReports
section


/-! # The fixed gadget count fields in a cell's supplemental input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

/-- The gadget words precede the variable-length use tail. Addresses here are indices
in the private macro's full assignment, including its private wires. -/
def countFields (base gadgets width : ℕ) : List (List ℕ) :=
  List.ofFn fun g : Fin gadgets => List.ofFn fun j : Fin width => base+g.val*width+j.val

@[simp] theorem countFields_length (base gadgets width : ℕ) :
    (countFields base gadgets width).length = gadgets := by simp [countFields]

theorem countField_length (base gadgets width : ℕ) {bits : List ℕ}
    (hb : bits ∈ countFields base gadgets width) : bits.length = width := by
  simp only [countFields,List.mem_ofFn] at hb
  obtain ⟨i,rfl⟩ := hb
  simp

/-- Each bit of a declared count is at its canonical little-endian assignment index. -/
theorem countFields_at (base gadgets width : ℕ) (g : Fin gadgets) (j : Fin width) :
    ((countFields base gadgets width)[g.val]'(by simp))[j.val]'(by simp [countFields]) =
      base+g.val*width+j.val := by simp [countFields]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end
