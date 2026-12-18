module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import OAI.Grouped.G009
public import OAI.Grouped.G011
public import OAI.Compact.P044
public import OAI.Compact.P004
public import OAI.Grouped.G014
public import OAI.Grouped.G006
public import OAI.Grouped.G010
public import Mathlib.Data.List.GetD
public import OAI.Grouped.G004
public import OAI.Fused.B0104

@[expose] public section

-- ORIGINAL MODULE OAI.Fused.B0252x0
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISACellBankProof
section
/-! # Execution proof for the physical cell receiving directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellBanks

open VPVNP.BurstRAM

private theorem setup_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (frame : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (fit : l.Fits w) :
    BoundedRun pub macros setup s m setup.slots (fun z ↦ l.Ready z 0 ∧ z.mem = readings m) := by
  obtain ⟨cells,groups,labels,owners,dest,powers,header,controls,axis,place,start,stride⟩ := fields
  have next : l.controls+9+1 = l.controls+10 := by omega
  have fr := fit.frameRoom
  have hw : w ≠ 0 := by rintro rfl; simp at fr
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 92) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ _ _ (by rw [frame]; omega)
  apply (setup.runFixed pub macros s m ?_).mono le_rfl
  · rintro z rfl
    simp (config := {decide:=true}) [setup,Code.block,readFrame_fixedEval,Code.fixedEval,Code.evalNat,
      addressOp,requireLt,Layout.Ready,NatState.ofWords,frame,cells,groups,labels,owners,dest,
      powers,header,controls,axis,place,start,stride,next,fit.positive,fit.divisor]
  · have cr := fit.controlRoom
    have hh := fit.headerRoom
    have pow := fit.powerRoom
    simp (disch := decide) [setup,Code.block,Code.fixedSafe,readFrame_fixedEval,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,requireLt,fs,
      NatState.ofWords,frame,cells,groups,labels,owners,dest,powers,header,controls,
      axis,place,start,stride,next,fit.positive,fit.divisor]
    omega

private theorem step_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (orig : ℕ → ℕ) (fit : l.Fits w) {i : ℕ} (hi : i < l.cells)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m) i)
    (memory : readings m = l.written orig i) :
    BoundedRun pub macros step s m step.slots
      (fun z ↦ l.Ready z (i+1) ∧ z.mem = l.written orig (i+1)) := by
  let z := NatState.ofWords s m
  change z.mem = l.written orig i at memory
  change l.Ready z i at ready
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩ := ready
  have g : l.group orig i < l.groups := Nat.mod_lt _ fit.positive
  have oldL : z.mem (l.labels+i) = orig (l.labels+i) := by
    rw [memory]
    apply l.written_outside
    obtain h | h := fit.labelsOff <;> omega
  have oldO : z.mem (l.owners+l.group orig i) = l.owner orig i := by
    rw [memory,Layout.owner]
    apply l.written_outside
    obtain h | h := fit.ownersOff <;> omega
  have gExpr : (orig (l.labels+i)/l.place)%l.groups = l.group orig i := rfl
  have imul : i*2 = 2*i := Nat.mul_comm ..
  have lab := fit.labelRoom
  have own := fit.ownerRoom
  have tab := fit.tableRoom
  have bank := fit.bankRoom
  have prod := Nat.mul_le_mul_right l.stride hi.le
  apply (step.runFixed pub macros s m ?_).mono le_rfl
  · rintro u rfl
    change l.Ready (step.fixedEval _ z) (i+1) ∧ (step.fixedEval _ z).mem = l.written orig (i+1)
    simp (config := {decide:=true}) [step,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      Layout.Ready,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,oldL,gExpr,oldO,imul]
    rw [memory,Layout.written]
    rfl
  · change step.fixedSafe w (readings pub) z
    simp (config := {decide:=true}) [step,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,r1,r2,r4,r5,r6,r7,r8,r9,r10,r11,oldL,gExpr,imul,
      fit.divisor,fit.positive]
    omega

/-- The actual native code visits each cell once and installs its chosen owner
and bank address. The exact memory image includes preservation of every word
outside the two-word-per-cell table. -/
theorem install_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (frame : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (fit : l.Fits w) :
    BoundedRun pub macros install s m (setup.slots+l.cells*15+1)
      (fun z ↦ z.mem = l.written (readings m) l.cells) := by
  let I (i : ℕ) (z : NatState) := l.Ready z i ∧ z.mem = l.written (readings m) i
  have first := setup_run pub macros l s m frame fields fit
  have tail (t : Bank w) (mt : Memory w) (h : l.Ready (.ofWords t mt) 0 ∧ readings mt = readings m) :=
    run_counted_loop pub macros 11 3 step l.cells step.slots I
      (fun _ _ hz ↦ ⟨hz.1.2.2.2.2.2.2.2.2.2.2.2,hz.1.2.2.2.1⟩)
      (fun i hi u mu hu ↦ step_run pub macros l (readings m) fit hi u mu hu.1 hu.2)
      0 (Nat.zero_le _) t mt h
  exact (first.seq tail).mono (by change _ + ((l.cells-0)*15+1) ≤ _; omega) (fun _ h ↦ h.2)

end RoutingISA.CellBanks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAAdviceProof
section
/-! # Exact memory image of the literal advice copy -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The address directory for one bit of advice in each of the first processors. -/
structure AdviceLayout where
  /-- Offset from the start of each source processor's literal. -/
  offset : ℕ
  /-- Number of actual copied words. -/
  count : ℕ
  /-- Start of the consecutive output array. -/
  dst : ℕ

/-- The three directory entries are loaded from the original shared-memory frame. -/
def AdviceLayout.At (a : AdviceLayout) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop :=
  frameField pub mem 26 = a.offset ∧ frameField pub mem 27 = a.count ∧ frameField pub mem 28 = a.dst

/-- Address of the advice bit in the literal field of the specified processor. -/
def AdviceLayout.src (a : AdviceLayout) (f : BroadcastFrame) (i : ℕ) := i*f.stride+a.offset

/-- The physical source and destination intervals are addressable and disjoint. -/
structure AdviceLayout.Fits (a : AdviceLayout) (f : BroadcastFrame) (w base : ℕ) : Prop where
  /-- The source offset belongs to the first literal, before the exterior bits. -/
  literal : a.offset < f.literal
  /-- There is an initialized processor segment for every requested advice bit. -/
  count : a.count ≤ f.processors
  /-- Every destination word fits. -/
  dest : a.dst + a.count ≤ 2^w
  /-- Stores cannot overwrite any part of an initialized processor tape. -/
  sourceDisjoint : ∀ x < f.processors*f.stride, ¬ (a.dst ≤ x ∧ x-a.dst < a.count)
  /-- Stores cannot overwrite any of the 31 boot-frame fields. -/
  frameDisjoint : ∀ j < 31, ¬ (a.dst ≤ base+j ∧ base+j-a.dst < a.count)

/-- The array after processing the first `n` source processors. -/
def AdviceLayout.copied (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) (n x : ℕ) : ℕ :=
  if a.dst ≤ x ∧ x-a.dst < n then original (a.src f (x-a.dst)) else original x

/-- Every addressed output word is exactly the processor's original literal word. -/
theorem AdviceLayout.copied_at (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) {i n : ℕ}
    (hi : i < n) : a.copied f original n (a.dst+i) = original (a.src f i) := by simp [copied,hi]

/-- Any physical address outside the output interval retains its original word. -/
theorem AdviceLayout.copied_outside (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ)
    {x n : ℕ} (hx : ¬ (a.dst ≤ x ∧ x-a.dst < n)) : a.copied f original n x = original x := by
  simp [copied,hx]

private theorem copied_next (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) (i : ℕ) :
    Function.update (a.copied f original i) (a.dst+i) (original (a.src f i)) = a.copied f original (i+1) := by
  funext x
  by_cases hx : x = a.dst+i
  · subst x; simp [AdviceLayout.copied]
  · rw [Function.update_of_ne hx]
    unfold AdviceLayout.copied
    split_ifs <;> first | rfl | omega

/-- A requested literal slot is inside the corresponding processor's input segment. -/
theorem AdviceLayout.src_lt_input {a : AdviceLayout} {f : BroadcastFrame} {w base : ℕ}
    (fit : a.Fits f w base) {i : ℕ} (hi : i < a.count) : a.src f i < f.processors*f.stride := by
  have h₁ : a.offset < f.stride := by unfold BroadcastFrame.stride; have := fit.literal; omega
  have h₂ := Nat.mul_le_mul_right f.stride (hi.trans_le fit.count : i < f.processors)
  rw [Nat.succ_mul] at h₂
  unfold src; omega

private structure AdviceState (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) (bank : Reg → ℕ)
    (i : ℕ) (z : NatState) : Prop where
  off : z.reg 34 = a.offset
  count : z.reg 35 = a.count
  dst : z.reg 36 = a.dst
  stride : z.reg 38 = f.stride
  cursor : z.reg 39 = i
  one : z.reg 40 = 1
  two : z.reg 41 = 2
  memory : z.mem = a.copied f original i
  keep : ∀ j : Reg, j.val < 30 → z.reg j = bank j

private theorem advice_setup {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val) :
    BoundedRun pub macros literalAdviceSetup s m literalAdviceSetup.slots
      (AdviceState a f (readings m) (readings s) 0) := by
  obtain ⟨_,r,p,lit,link,_,_⟩ := image
  obtain ⟨off,count,dst⟩ := fields
  have hs : f.stride < 2^w := by
    have hh := Nat.le_mul_of_pos_left f.stride fit.procs
    exact hh.trans_lt (fit.input.trans_lt (pub 0).isLt)
  have size : (pub 0).val + 28 < 2^w := by have := fit.frame; have := fit.out; omega
  have nonzero : w ≠ 0 := by rintro rfl; simp at size
  have read (d : Reg) (k : Word 8) (hk : k.val ≤ 28) (t : Reg → ℕ) :
      (readFrame d 62 63 k).safeReadOnly w (readings pub) (readings m) t := by
    simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,readings]
    omega
  have guard : ¬ f.processors < a.count := Nat.not_lt.mpr room.count
  have safe : literalAdviceSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [literalAdviceSetup,Code.block,readFrameFixed,requireLt,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r,p,lit,link,off,count,dst,guard,
      room.literal,read _ _ (by decide : (1:Word 8).val ≤ 28),
      read _ _ (by decide : (2:Word 8).val ≤ 28), read _ _ (by decide : (3:Word 8).val ≤ 28),
      read _ _ (by decide : (4:Word 8).val ≤ 28), read _ _ (by decide : (26:Word 8).val ≤ 28),
      read _ _ (by decide : (27:Word 8).val ≤ 28), read _ _ (by decide : (28:Word 8).val ≤ 28)]
    have := fit.three
    unfold BroadcastFrame.stride at hs
    omega
  obtain ⟨es,t,run,cap,val⟩ := literalAdviceSetup.runReadOnly pub macros m s safe
  refine ⟨es,t,m,run,cap,?_⟩
  constructor
  case keep =>
    intro j hj
    exact (congrFun val j).trans (literalAdviceSetup.evalNat_protected _ _ _
      (by decide : literalAdviceSetup.protects 30 = true) j hj)
  case memory => funext x; simp [AdviceLayout.copied,NatState.ofWords]
  all_goals
    change readings t _ = _
    rw [val]
    simp (config := {decide := true}) [literalAdviceSetup,Code.block,
      Code.evalNat,readFrameFixed,addressOp,requireLt,r,p,lit,link,off,count,dst,guard,
      room.literal,BroadcastFrame.stride,Nat.add_comm,Nat.mul_comm]

private theorem advice_bit {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (original : ℕ → ℕ) (bank : Reg → ℕ)
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, original (a.src f i) < 2)
    (i : ℕ) (hi : i < a.count) (s : Bank w) (m : Memory w)
    (hs : AdviceState a f original bank i (.ofWords s m)) :
    BoundedRun pub macros literalAdviceBit s m literalAdviceBit.slots (AdviceState a f original bank (i+1)) := by
  let st := NatState.ofWords s m
  have off : st.reg 34 = a.offset := hs.off
  have count : st.reg 35 = a.count := hs.count
  have dest : st.reg 36 = a.dst := hs.dst
  have stride : st.reg 38 = f.stride := hs.stride
  have cur : st.reg 39 = i := hs.cursor
  have one : st.reg 40 = 1 := hs.one
  have two : st.reg 41 = 2 := hs.two
  have addr := AdviceLayout.src_lt_input room hi
  have inside : i*f.stride+a.offset < 2^w := addr.trans_le (fit.input.trans (pub 0).isLt.le)
  have outside : ¬ (a.dst ≤ a.src f i ∧ a.src f i - a.dst < i) :=
    fun h => room.sourceDisjoint _ addr ⟨h.1,h.2.trans hi⟩
  have originalBit : st.mem (i*f.stride+a.offset) = original (a.src f i) :=
    (congrFun hs.memory _).trans (a.copied_outside f original outside)
  have bit := boolean i hi
  have stridePos : 0 < f.stride := by unfold BroadcastFrame.stride; have := room.literal; omega
  have procFits : f.processors < 2^w :=
    (Nat.le_mul_of_pos_right _ stridePos).trans_lt (fit.input.trans_lt (pub 0).isLt)
  have safe : literalAdviceBit.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedSafe,Code.fixedEval,
      requireLt,Code.evalNat,Code.safeReadOnly,addressOpFits,addressOp,cur,stride,off,dest,one,two,originalBit,bit]
    have := room.dest
    have := room.count
    omega
  apply (literalAdviceBit.runFixed pub macros s m safe).mono le_rfl
  intro z hz
  rw [hz]
  constructor
  case keep =>
    intro j hj
    exact (literalAdviceBit.fixedEval_protected (readings pub) st
      (by decide : literalAdviceBit.protects 30 = true) j hj).trans (hs.keep j hj)
  case memory =>
    change (literalAdviceBit.fixedEval (readings pub) st).mem = _
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedEval,Code.evalNat,
      requireLt,addressOp,cur,stride,off,dest,two,originalBit,bit,← copied_next]
    exact congrArg (fun b => Function.update b (a.dst+i) (original (a.src f i))) hs.memory
  all_goals
    change (literalAdviceBit.fixedEval (readings pub) st).reg _ = _
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedEval,Code.evalNat,
      requireLt,addressOp,cur,one,off,dest,two,stride,originalBit,bit,count]

/-- A fitted finite word table copies exactly the declared physical literal bits.
The formula for the memory image covers every address, including untouched
input tapes and frame slots. Each copied bit uses a constant number of ticks. -/
theorem readLiteralAdvice_run {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, readings m (a.src f i) < 2) :
    BoundedRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      (fun z => z.mem = a.copied f (readings m) a.count ∧ ∀ j : Reg, j.val < 30 → z.reg j = (s j).val) := by
  have start := advice_setup f a pub macros s m image fields fit room
  let I := AdviceState a f (readings m) (readings s)
  have loop t mt (h : I 0 (.ofWords t mt)) := run_counted_loop pub macros 39 35 literalAdviceBit
    a.count literalAdviceBit.slots I (fun _ _ h => ⟨h.cursor,h.count⟩)
    (fun i hi => advice_bit f a pub macros (readings m) (readings s) fit room boolean i hi)
    0 (Nat.zero_le _) t mt h
  apply (start.seq loop).mono
  · simp [Nat.add_assoc]
  · exact fun _ h => ⟨h.memory,h.keep⟩

/-- Arbitrary successful native returns have the identical memory image and
preserve the same low registers. -/
theorem readLiteralAdvice_test {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, readings m (a.src f i) < 2) :
    TestRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = a.copied f (readings m) a.count ∧ ∀ j : Reg, j.val < 30 → z.reg j = (s j).val) :=
  (readLiteralAdvice_run f a pub macros s m image fields fit room boolean).asTest (by decide)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAAdviceInput
section
/-! # The advice array contains bits of the actual initialized processor literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {f : BroadcastFrame} {a : AdviceLayout} {L : Pins.Layout}
  {pub : Arg → Word w} {m : Memory w}

private theorem same_geometry (broadcast : f.At (readings pub) (readings m))
    (pins : Pins.Frame L (readings pub) (readings m)) :
    f.processors = L.processors ∧ f.literal = L.literal ∧ f.stride = L.stride := by
  obtain ⟨_,teams,proc,lit,link,_,_⟩ := broadcast
  refine ⟨proc.symm.trans pins.processors,lit.symm.trans pins.literal,?_⟩
  rw [BroadcastFrame.stride,Pins.Layout.stride,Pins.Layout.offset,teams.symm.trans pins.teams,
    lit.symm.trans pins.literal,link.symm.trans pins.link]
  omega

/-- A physical advice word is the actual specified bit of the specified
processor's original literal field, including program-prefix bits. -/
theorem AdviceLayout.src_literal {r : Pins.ProcessorFields L}
    (broadcast : f.At (readings pub) (readings m)) (pins : Pins.Frame L (readings pub) (readings m))
    (input : r.ContainsInput m) (i : Fin L.processors)
    (j : Fin L.literal) (off : j.val = a.offset) :
    m (a.src f i) = TeamTapeInputEmit.headerWord w (r.literal i) j := by
  have h := (same_geometry broadcast pins).2.2
  simpa only [src,h,← off] using input.literal i j

private theorem headerWord_lt_two (bits : List Bool) (i : ℕ) :
    (TeamTapeInputEmit.headerWord w bits i).val < 2 := by
  have hb : (bits[i]?.getD false).toNat ≤ 1 := by cases (bits[i]?.getD false) <;> decide
  change (bits[i]?.getD false).toNat % 2^w < 2
  exact (Nat.mod_le ..).trans_lt (by omega)

/-- Every source word of the fitted copy is Boolean by the initialized tape
layout; no separate advice-bit premise is needed. -/
theorem AdviceLayout.source_bits {r : Pins.ProcessorFields L}
    (broadcast : f.At (readings pub) (readings m)) (pins : Pins.Frame L (readings pub) (readings m))
    (input : r.ContainsInput m) (room : a.Fits f w (pub 0).val) :
    ∀ i < a.count, readings m (a.src f i) < 2 := by
  intro i hi
  obtain ⟨procs,lit,_⟩ := same_geometry broadcast pins
  let k : Fin L.processors := ⟨i,procs ▸ hi.trans_le room.count⟩
  let j : Fin L.literal := ⟨a.offset,lit ▸ room.literal⟩
  change (m (a.src f k)).val < 2
  rw [AdviceLayout.src_literal broadcast pins input k j rfl]
  exact headerWord_lt_two (r.literal k) j

/-- The accepted startup execution copies bits from the actual parser fields
to consecutive destination addresses and preserves every other physical word. -/
theorem readLiteralAdvice_processorFields (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (r : Pins.ProcessorFields L) (broadcast : f.At (readings pub) (readings m))
    (pins : Pins.Frame L (readings pub) (readings m)) (input : r.ContainsInput m)
    (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val) :
    TestRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = a.copied f (readings m) a.count ∧
        (∀ j : Reg, j.val < 30 → z.reg j = (s j).val) ∧
        ∀ i : Fin L.processors, i.val < a.count → ∀ j : Fin L.literal, j.val = a.offset →
          z.mem (a.dst+i) = (TeamTapeInputEmit.headerWord w (r.literal i) j).val) := by
  apply (readLiteralAdvice_test f a pub macros s m broadcast fields fit room
    (AdviceLayout.source_bits broadcast pins input room)).mono le_rfl Iff.rfl
  rintro z ⟨hm,hr⟩
  refine ⟨hm,hr,?_⟩
  intro i hi j off
  rw [hm,a.copied_at f (readings m) hi]
  exact congrArg Fin.val (AdviceLayout.src_literal broadcast pins input i j off)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelPassFit
section
/-! # The native trial and commit arithmetic from the semantic cache bounds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube.MeanChoice Finset
open scoped BigOperators

/-- The contiguous cable and delivery caches assign distinct physical addresses to
all visited ordinal positions. -/
theorem Frame.cacheAddr_injective (p : Frame) (separate : p.cables+p.Z^2 ≤ p.data)
    {i j : ℕ} (eq : p.cacheAddr i = p.cacheAddr j) : i = j := by
  unfold cacheAddr at eq
  split at eq <;> split at eq <;> omega

/-- Every bin address follows the immutable incidence and demand directories. -/
theorem Frame.cacheAddr_lower (p : Frame) (separate : p.cables+p.Z^2 ≤ p.data)
    (i : ℕ) : p.cables ≤ p.cacheAddr i := by unfold cacheAddr; split <;> omega

/-- Commit and trial prefixes preserve all memory below the cache. -/
theorem prefix_below (p : Frame) (b : PassBins) (addr : b.addr = p.cacheAddr)
    (separate : p.cables+p.Z^2 ≤ p.data) (commit : Bool) (m : ℕ → ℕ) (i x : ℕ)
    (hx : x < p.cables) : b.memory commit m i x = m x := by
  cases commit
  · rfl
  · exact b.image_off m i x (fun k _ eq => by
      rw [addr] at eq; have := p.cacheAddr_lower separate k; omega)

/-- The unvisited position still contains its old mean on a partially written pass. -/
theorem PassBins.before_image (b : PassBins) (m : ℕ → ℕ) (i : ℕ)
    (distinct : ∀ j < i, b.addr i ≠ b.addr j) : b.image m i (b.addr i) = m (b.addr i) :=
  b.image_off m i _ distinct

/-- Componentwise correspondence with the source traffic tables yields both the
underflow check and the word-size bound for an updated mean. -/
theorem commit_fits {C I : Type*} [DecidableEq C] [Fintype I] {z w : ℕ}
    (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (b : PassBins) (m : ℕ → ℕ) (means : ∀ j, m (b.addr (binOrdinal z j).val) = cache rows s x j)
    (before : ∀ j, b.before (binOrdinal z j).val = incidentSum rows c s x j)
    (after : ∀ j, b.after (binOrdinal z j).val =
      incidentSum rows c (insert c s) (Function.update x c v) j)
    (cap : totalWidth rows*(z+1)^2 < 2^w) (i score : ℕ) (hi : i < (z+1)^2+(z+1))
    (distinct : ∀ j < i, b.addr i ≠ b.addr j) : b.fits true w m score i := by
  let j := (binOrdinal z).symm ⟨i,hi⟩
  have ord : (binOrdinal z j).val = i := congrArg Fin.val ((binOrdinal z).apply_symm_apply _)
  have cacheEq := means j
  have old := before j
  have new := after j
  rw [ord] at cacheEq old new
  change b.before i ≤ _ ∧ _ < _
  rw [b.before_image m i distinct,cacheEq,old,new]
  constructor
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
  · change commit rows s x c v (cache rows s x) j < _
    rw [commit_cache]
    exact (cache_le ..).trans_lt cap

/-- Every trial prefix is a partial sum of the final nonnegative semantic score.
The final score bound therefore protects every multiply and add of the scan. -/
theorem trial_fits {C I : Type*} [DecidableEq C] [Fintype I] {z w : ℕ}
    (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (b : PassBins) (m : ℕ → ℕ) (means : ∀ j, m (b.addr (binOrdinal z j).val) = cache rows s x j)
    (after : ∀ j, b.after (binOrdinal z j).val =
      incidentSum rows c (insert c s) (Function.update x c v) j)
    (score : ℕ) (cap : score+2*(z+1)^6*(totalWidth rows)^2 < 2^w)
    (i : ℕ) (hi : i < (z+1)^2+(z+1)) : b.fits false w m score i := by
  change score+b.score m i + m (b.addr i)*b.after i < _
  rw [Nat.add_assoc,← b.score_succ]
  have leq : b.score m (i+1) ≤ b.score m ((z+1)^2+(z+1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hi) fun _ _ _ => Nat.zero_le _
  rw [pass_score_eq rows s x c v b m means after] at leq
  exact (Nat.add_le_add_left (leq.trans (scoreNat_le ..)) score).trans_lt cap

/-- At the end of a commit, each native bin contains exactly the conditional
mean after fixing the chosen label. -/
theorem commit_image_cache {C I : Type*} [DecidableEq C] [Fintype I] {z : ℕ}
    (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (b : PassBins) (m : ℕ → ℕ) (means : ∀ j, m (b.addr (binOrdinal z j).val) = cache rows s x j)
    (before : ∀ j, b.before (binOrdinal z j).val = incidentSum rows c s x j)
    (after : ∀ j, b.after (binOrdinal z j).val =
      incidentSum rows c (insert c s) (Function.update x c v) j)
    (distinct : Function.Injective b.addr) (j : Bins z) :
    b.image m ((z+1)^2+(z+1)) (b.addr (binOrdinal z j).val) =
      cache rows (insert c s) (Function.update x c v) j := by
  rw [b.image_at _ _ _ (binOrdinal z j).isLt (fun _ _ _ _ he => distinct he),means,before,after]
  exact congrFun (commit_cache rows s x c v) j

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAFramePass
section
/-! # Running the bin-directory pass with the actual incident-chain scanner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Cache coordinates and per-bin changes for the candidate at the current cell. -/
def Frame.bins (p : Frame) (c v : ℕ) (m : ℕ → ℕ) (es : List Incident) : PassBins where
  addr := p.cacheAddr
  before i := (p.incident c v i m es).1
  after i := (p.incident c v i m es).2

/-- Neither pass changes the fixed parameters, cell, candidate or incumbent. -/
theorem framePass_keeps (commit : Bool) :
    ∀ k ∈ params ++ [1,2,17,18], (pass commit binContrib).keeps k = true := by
  cases commit <;> decide

/-- All scored and committed bins follow a deterministic instruction sequence. -/
theorem framePass_deterministic (commit : Bool) :
    (pass commit binContrib).deterministic = true := by cases commit <;> decide

/-- The native scanner and cache updater process the ordered cable and delivery bins
using a bounded number of passes over the incidence list of this cell. -/
theorem framePass_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (commit : Bool) (p : Frame) (c v : ℕ) (s : Bank w) (m : Memory w) (es : List Incident)
    (loaded : p.loaded (.ofWords s m)) (cell : (s 1).val = c) (cand : (s 2).val = v)
    (room : ∀ i < p.Z^2+p.Z, p.room w c v i
      ((p.bins c v (readings m) es).memory commit (readings m) i) es)
    (agrees : ∀ i < p.Z^2+p.Z, p.incident c v i
      ((p.bins c v (readings m) es).memory commit (readings m) i) es = p.incident c v i (readings m) es)
    (fit : ∀ i < p.Z^2+p.Z, (p.bins c v (readings m) es).fits commit w (readings m) (s 16).val i) :
    let b := p.bins c v (readings m) es
    let G := p.Z^2+p.Z
    ∃ tr t mt, Runs pub macros (pass commit binContrib) s m tr t mt ∧
      traceCost tr ≤ G*(24*es.length+18)+2 ∧ (t 37).val = G ∧
      (t 16).val = b.total commit (readings m) (s 16).val G ∧
      readings mt = b.memory commit (readings m) G := by
  let b := p.bins c v (readings m) es
  apply pass_run pub macros commit binContrib b s m (p.Z^2+p.Z) (24*es.length+12)
    (loaded 39 (by decide)) (loaded 20 (by decide)) (by decide) _ fit
  intro i hi t mt kept idx memory
  have ready : p.ready c v i (.ofWords t mt) := by
    refine ⟨fun k hk => (congrArg Fin.val (kept k (framePass_keeps commit k
      (List.mem_append_left _ hk)))).trans (loaded k hk),?_,?_,idx⟩
    · exact (congrArg Fin.val (kept 1 (framePass_keeps commit 1 (by decide)))).trans cell
    · exact (congrArg Fin.val (kept 2 (framePass_keeps commit 2 (by decide)))).trans cand
  obtain ⟨tr,u,ru,cost,addr,old,new⟩ := binContrib_run pub macros p c v i t mt es ready
    (memory ▸ room i hi)
  rw [memory, agrees i hi] at old new
  exact ⟨tr,u,ru,cost,old,new,addr⟩

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAPassFootprint
section
/-! # Separation of the incident-directory inputs from the bin cache

The sparse memory hypothesis refers to the addresses of the cells actually read:
the head, the delivery total, five addresses per incidence, and the cache words.
It permits empty lists and any physical order of the incident nodes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

/-- Probe addresses along the actual pointer chain, including the opposite-end labels. -/
def chainProbes (nodes labels : ℕ) (m : ℕ → ℕ) : ℕ → List Incident → List ℕ
  | _, [] => []
  | ptr, e :: es =>
    let a := nodeAddr nodes ptr
    [a,a+1,a+2,a+3,labels+e.other] ++ chainProbes nodes labels m (m a) es

/-- The input addresses used when scanning one cell in the cable and delivery bins. -/
def Frame.probes (p : Frame) (c : ℕ) (m : ℕ → ℕ) (es : List Incident) : List ℕ :=
  (p.heads+c) :: (p.demands+c) :: chainProbes p.nodes p.labels m (m (p.heads+c)) es

private theorem chain_transport (q : Query) (w : ℕ) (m n : ℕ → ℕ) (ptr : ℕ) (es : List Incident)
    (ch : Chain m q.nodes ptr es) (room : q.room w m ptr es)
    (same : ∀ a ∈ chainProbes q.nodes q.labels m ptr es, n a = m a) :
    Chain n q.nodes ptr es ∧ q.room w n ptr es ∧ q.sums n es = q.sums m es := by
  induction ch with
  | nil => exact ⟨.nil,trivial,rfl⟩
  | @cons ptr e es live dir other width tail ih =>
    let a := nodeAddr q.nodes ptr
    have word (j) (hj : j ∈ ([a,a+1,a+2,a+3,q.labels+e.other] : List ℕ)) : n j = m j :=
      same _ (List.mem_append_left _ hj)
    have next : n a = m a := word a (by simp)
    obtain ⟨ch',room',sums⟩ := ih room.2.2.2 fun j hj => same j (List.mem_append_right _ hj)
    have eEq : q.weights n e = q.weights m e := by
      simp only [Query.weights,word (q.labels+e.other) (by simp)]
    refine ⟨.cons live ((word _ (by simp [a])).trans dir) ((word _ (by simp [a])).trans other)
      ((word _ (by simp [a])).trans width) (next ▸ ch'),⟨room.1,room.2.1,room.2.2.1,next ▸ room'⟩,?_⟩
    have add (f : ℕ → ℕ) : q.sums f (e::es) =
        ((q.weights f e).1+(q.sums f es).1,(q.weights f e).2+(q.sums f es).2) := by
      simp [Query.sums]
    rw [add,add,eEq,sums]

/-- Matching words at the physical input addresses preserve the fit conditions and
both incident numerators, including those for a delivery bin. -/
theorem Frame.transport (p : Frame) (w c v i : ℕ) (m n : ℕ → ℕ) (es : List Incident)
    (room : p.room w c v i m es) (same : ∀ a ∈ p.probes c m es, n a = m a) :
    p.room w c v i n es ∧ p.incident c v i n es = p.incident c v i m es := by
  have head : n (p.heads+c) = m (p.heads+c) := same _ (by simp [probes])
  have demand : n (p.demands+c) = m (p.demands+c) := same _ (by simp [probes])
  rcases room with ⟨hz,cache,room⟩
  by_cases hi : i < p.Z^2
  · simp only [hi,ite_true] at room
    obtain ⟨fit,chain,safe,old,new⟩ := room
    obtain ⟨chain',safe',sums⟩ := chain_transport (p.query c v i) w m n _ es chain safe
      (fun a ha => same a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)))
    simp only [Frame.room, Frame.incident,hi,ite_true,head,sums]
    exact ⟨⟨hz,cache,fit,chain',safe',old,new⟩,trivial⟩
  · simp only [hi,ite_false] at room
    simp only [Frame.room, Frame.incident,hi,ite_false,demand]
    exact ⟨⟨hz,cache,room⟩,trivial⟩

/-- Disjoint input and cache addresses suffice for the scan hypotheses throughout a
pass. Only the preceding bins have been written at ordinal `i`. -/
theorem Frame.pass_room (p : Frame) (commit : Bool) (w c v i : ℕ) (m : ℕ → ℕ) (es : List Incident)
    (room : p.room w c v i m es)
    (off : ∀ a ∈ p.probes c m es, ∀ j < i, a ≠ p.cacheAddr j) :
    let n := (p.bins c v m es).memory commit m i
    p.room w c v i n es ∧ p.incident c v i n es = p.incident c v i m es := by
  apply p.transport w c v i m _ es room
  intro a ha
  cases commit with
  | false => rfl
  | true => exact (p.bins c v m es).image_off m i a (off a ha)

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAChooser
section
/-! # Public frame, score, and reference images for the native label chooser -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Load the alphabet, arrays and cell count, and start at cell zero. -/
def setup : Code := .block [
  readFrame 0 62 63 56, readFrame 19 62 63 11, readFrame 21 62 63 48,
  readFrame 28 62 63 49, readFrame 29 62 63 50, readFrame 34 62 63 51,
  readFrame 35 62 63 52, readFrame 36 62 63 53, .constant 1 0, .constant 23 0,
  .constant 20 1, .constant 30 4, .binary .mul 38 0 0, .binary .add 39 38 0]

/-- Score one candidate, including a fresh zero accumulator. -/
def candidate : Code := .seq (.constant 16 0) (pass false binContrib)

/-- Commit the winning candidate by replacing each scaled cache word. -/
def commit : Code := pass true binContrib

/-- Complete finite instruction table after the linked incidence index has been built. -/
def program : Code := .seq setup (assign candidate commit)

/-- The fixed label program contains only ordinary deterministic operations. -/
theorem program_deterministic : program.deterministic = true := by decide

set_option maxHeartbeats 600000 in
/-- Loading the allocated frame preserves shared memory and produces every static
parameter of the chooser. Only the last frame address and the bin count need room. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hf : (pub 0).val + 56 < 2^w)
    (hz : let p := Frame.decode (pub 0).val (readings m); p.Z^2+p.Z < 2^w) :
    let p := Frame.decode (pub 0).val (readings m)
    ∃ tr t, Runs pub macros setup s m tr t m ∧ traceCost tr ≤ setup.slots ∧
      p.loaded (.ofWords t m) ∧ (t 1).val = 0 := by
  intro p
  let z := NatState.ofWords s m
  have fs (d : Reg) (f : Word 8) (z' : NatState) (h : f.val ≤ 56) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z' :=
    readFrame_fixedSafe d f _ _ w (by change (pub 0).val+f.val < _; omega)
  have safe : setup.fixedSafe w (readings pub) z := by
    change (readings m ((pub 0).val+56))^2 + readings m ((pub 0).val+56) < 2^w at hz
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,readFrame_fixedEval,fs,z,
      NatState.ofWords,readings,pow_two] at hz ⊢
    have hw : w ≠ 0 := by rintro rfl; simp at hf
    simp_all
    omega
  obtain ⟨tr,t,mt,r,hcost,he⟩ := setup.runFixed pub macros s m safe
  have eqmem : mt = m := funext fun a => Fin.ext (congrFun (congrArg NatState.mem he) a)
  subst mt
  refine ⟨_,t,r,hcost,?_,?_⟩
  · intro k hk
    rw [he]
    simp only [params,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;>
      simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
        readFrame_fixedEval,Frame.param,Frame.decode,p,addressOp,NatState.ofWords,readings,pow_two]
  · change (NatState.ofWords t m).reg 1 = 0
    rw [he]
    simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,readFrame_fixedEval]

/-- Score computed from the true old means and the new incident contributions. -/
def Frame.score (p : Frame) (c : ℕ) (m : ℕ → ℕ) (rows : List Incident) (v : ℕ) :=
  (p.bins c v m rows).score m (p.Z^2+p.Z)

/-- The first minimizing label in public numeric order. -/
def Frame.winner (p : Frame) (z c : ℕ) (m : ℕ → ℕ) (rows : List Incident) : Fin (z+1) :=
  Cube.firstMinimum (fun v => p.score c m rows v.val)

/-- Full committed mean table before writing the cell label. -/
def Frame.updated (p : Frame) (z c : ℕ) (m : ℕ → ℕ) (rows : List Incident) : ℕ → ℕ :=
  (p.bins c (p.winner z c m rows).val m rows).image m (p.Z^2+p.Z)

/-- The mathematical memory image after the first `c` decisions. The recurrence
takes its minimizer over unbounded natural scores. -/
def Frame.prefix (p : Frame) (z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => m
  | c+1 => let t := p.prefix z rows m c
           Function.update (p.updated z c t (rows c)) (p.labels+c) (p.winner z c t (rows c)).val

/-- Conditions on physical addresses and natural arithmetic at the bin probes of a pass. -/
structure PassRoom (p : Frame) (w c v : ℕ) (m : ℕ → ℕ) (rows : List Incident) (change : Bool) : Prop where
  /-- The incidence links are valid and all of their address computations fit. -/
  room : ∀ i < p.Z^2+p.Z, p.room w c v i ((p.bins c v m rows).memory change m i) rows
  /-- Earlier cache writes preserve the row data and labels used by this bin. -/
  same : ∀ i < p.Z^2+p.Z, p.incident c v i ((p.bins c v m rows).memory change m i) rows =
    p.incident c v i m rows
  /-- Each visited bin and the accumulated integer score fit the selected word width. -/
  fit : ∀ i < p.Z^2+p.Z, (p.bins c v m rows).fits change w m 0 i

/-- Native cost of one whole pass excluding the optional score-accumulator reset. -/
def Frame.passTicks (p : Frame) (rows : List Incident) :=
  (p.Z^2+p.Z)*(24*rows.length+18)+2

/-- Static register invariant independent of memory. -/
def Frame.registers {w : ℕ} (p : Frame) (s : Bank w) := ∀ k ∈ params, (s k).val = p.param k.val

/-- Assigning a scratch register preserves the fixed layout parameters. -/
theorem Frame.registers_update {w : ℕ} {p : Frame} {s : Bank w} (h : p.registers s)
    {r : Reg} (off : r ∉ params) (u : Word w) : p.registers (Function.update s r u) := by
  intro k hk
  have ne : k ≠ r := by rintro rfl; exact off hk
  rw [Function.update_of_ne ne]
  exact h k hk

/-- A run that does not overwrite any layout parameter preserves the static frame. -/
theorem Frame.registers_run {w : ℕ} {p : Frame} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m c tr t mt} (h : p.registers s) (r : Runs pub macros c s m tr t mt)
    (kept : ∀ k ∈ params, c.keeps k = true) : p.registers t := by
  intro k hk
  rw [r.keepsReg (kept k hk)]
  exact h k hk

/-- The fitted native trial fragment computes its score from the physical old means
and all incident-after sums, leaving shared memory unchanged. -/
theorem candidate_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (p : Frame) (c v : ℕ) (s : Bank w) (m : Memory w) (rows : List Incident)
    (h : p.registers s) (hc : (s 1).val = c) (hv : (s 2).val = v)
    (room : PassRoom p w c v (readings m) rows false) :
    ∃ tr t, Runs pub macros candidate s m tr t m ∧ traceCost tr ≤ p.passTicks rows+1 ∧
      p.registers t ∧ (t 1).val = c ∧ (t 16).val = p.score c (readings m) rows v := by
  let u := Function.update s 16 (0 : Word w)
  have init : Runs pub macros (.constant 16 0) s m [tick w] u m := Runs.localStep m rfl rfl
  have hu := p.registers_update h (r := 16) (by decide) (0 : Word w)
  have u16 : (u 16).val = 0 := by simp [u]
  obtain ⟨fs,t,mt,run,cost,_,score,mem⟩ := framePass_run pub macros false p c v u m rows hu
    (by simpa (config := {decide := true}) [u] using hc)
    (by simpa (config := {decide := true}) [u] using hv) room.room room.same
    (by simpa only [u16] using room.fit)
  have mt' : mt = m := funext fun j => Fin.ext (congrFun mem j)
  subst mt
  have rr : Runs pub macros candidate s m _ t m := init.seq run
  refine ⟨_,_,rr,?_,p.registers_run h rr (by decide),?_,?_⟩
  · change 1+traceCost fs ≤ _; unfold Frame.passTicks; omega
  · rw [rr.keepsReg (k := 1) (by decide)]; exact hc
  · simpa only [PassBins.total,u16,Frame.score,Bool.false_eq_true,ite_false,Nat.zero_add] using score

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelTrialTables
section
/-! # Trial arithmetic on the linked rows agrees with the traffic-table minimizer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open _root_.OAI.Computability.BorderVNP.Cube Cube.MeanChoice Cube.LabelIndex Finset
open scoped BigOperators

/-- The two outputs of the native incident scan are the semantic before and after subtotals
of the sparse traffic tables, with both types of bins in their actual public order. -/
theorem Frame.incident_tables {z : ℕ} (p : Frame) (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before)
    (m : ℕ → ℕ) (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v : Fin (z+1))
    (hz : p.Z = z+1) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (p.labels+o.val) = (x o).val)
    (demand : m (p.demands+c.val) = sumWidth
      (fun i => if (deliveryAt l before i).1 = c.val then (deliveryAt l before i).2 else 0) l.deliveryCount)
    (j : MeanChoice.Bins z) :
    p.incident c.val v.val (binOrdinal z j).val m (incidents (cableAt l before) c.val l.cableCount) =
      (incidentSum (fromTables l before ep) c s x j,
       incidentSum (fromTables l before ep) c (insert c s) (Function.update x c v) j) := by
  rcases j with ⟨u,t⟩|u
  · obtain ⟨hi,hu,ht⟩ := binOrdinal_cable_decode u t
    simp only [Frame.incident,Frame.query,hz,hi,ite_true,hu,ht]
    exact cable_subtotals l before ep m c s x v u t p.labels p.nodes prior read
  · obtain ⟨hi,hu⟩ := binOrdinal_data_decode u
    have hc := (prior c).not.mpr (lt_irrefl c)
    simp only [Frame.incident,hz,not_lt.mpr hi,ite_false,hu,demand,data_subtotal,factor,hc,
      mem_insert_self,Function.update_self,mul_one]
    by_cases h : v = u
    · simp only [h,ite_true]
    · have ne : v.val ≠ u.val := fun hv => h (Fin.ext hv)
      simp only [h,ne,ite_false,ite_true,mul_zero]

/-- A complete pass returns the exact natural score used to choose this cell's next label. -/
theorem Frame.score_tables {z : ℕ} (p : Frame) (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before)
    (m : ℕ → ℕ) (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v : Fin (z+1))
    (hz : p.Z = z+1) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (p.labels+o.val) = (x o).val)
    (demand : m (p.demands+c.val) = sumWidth
      (fun i => if (deliveryAt l before i).1 = c.val then (deliveryAt l before i).2 else 0) l.deliveryCount)
    (means : ∀ j, m (p.cacheAddr (binOrdinal z j).val) = cache (fromTables l before ep) s x j) :
    p.score c.val m (incidents (cableAt l before) c.val l.cableCount) v.val = scoreNat (fromTables l before ep) s x c v := by
  rw [Frame.score,hz]
  apply pass_score_eq _ _ _ _ _ _ _ means
  intro j; exact congrArg Prod.snd (p.incident_tables l before ep m c s x v hz prior read demand j)

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAPassRoom
section
/-! # Word and address bounds for the complete label pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

/-- The scored partial sums increase with the number of visited bins. -/
theorem PassBins.score_mono (b : PassBins) (m : ℕ → ℕ) : Monotone (b.score m) :=
  monotone_nat_of_le_succ fun i => by rw [b.score_succ]; omega

/-- The trial's full score bounds every intermediate score and each multiplication. -/
theorem PassRoom.trial (p : Frame) (w c v : ℕ) (m : ℕ → ℕ) (es : List Incident)
    (initial : ∀ i < p.Z^2+p.Z, p.room w c v i m es)
    (cap : p.score c m es v < 2^w) : PassRoom p w c v m es false := by
  refine ⟨initial,fun _ _ => rfl,?_⟩
  intro i hi
  let b := p.bins c v m es
  change 0 + b.score m i + m (b.addr i) * b.after i < 2^w
  rw [Nat.zero_add, ← b.score_succ]
  exact (b.score_mono m (Nat.succ_le_of_lt hi)).trans_lt cap

/-- Disjoint cache segments assign a unique physical address to every bin ordinal. -/
theorem Frame.cacheAddr_inj (p : Frame)
    (segments : p.cables+p.Z^2 ≤ p.data ∨ p.data+p.Z ≤ p.cables)
    {i j : ℕ} (hi : i < p.Z^2+p.Z) (hj : j < p.Z^2+p.Z) (eq : p.cacheAddr i = p.cacheAddr j) :
    i = j := by
  unfold cacheAddr at eq
  split at eq <;> split at eq <;> omega

/-- A commit can use initial fit bounds at every bin, since earlier writes touch
distinct cache addresses and leave the scanner's input words intact. -/
theorem PassRoom.commit (p : Frame) (w c v : ℕ) (m : ℕ → ℕ) (es : List Incident)
    (initial : ∀ i < p.Z^2+p.Z, p.room w c v i m es)
    (segments : p.cables+p.Z^2 ≤ p.data ∨ p.data+p.Z ≤ p.cables)
    (off : ∀ a ∈ p.probes c m es, ∀ j < p.Z^2+p.Z, a ≠ p.cacheAddr j)
    (safe : ∀ i < p.Z^2+p.Z,
      let b := p.bins c v m es
      b.before i ≤ m (b.addr i) ∧ m (b.addr i) - b.before i + b.after i < 2^w) :
    PassRoom p w c v m es true := by
  let b := p.bins c v m es
  have transport (i : ℕ) (hi : i < p.Z^2+p.Z) := p.pass_room true w c v i m es (initial i hi)
    (fun a ha j hj => off a ha j (hj.trans hi))
  refine ⟨fun i hi => (transport i hi).1,fun i hi => (transport i hi).2,?_⟩
  intro i hi
  have orig : b.image m i (b.addr i) = m (b.addr i) := b.image_off m i (b.addr i) (by
    intro j hj eq
    exact (Nat.ne_of_gt hj) (p.cacheAddr_inj segments hi (hj.trans hi) eq))
  change b.before i ≤ b.image m i (b.addr i) ∧ b.image m i (b.addr i)-b.before i+b.after i < 2^w
  rw [orig]
  exact safe i hi

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISARealization
section
/-! # Physical execution of the complete sparse label scan

The hypotheses refer only to the decoded frame, incidence lists, and the unbounded
natural memory images. The conclusion runs the single fixed instruction table with
arbitrary initial registers and reads back every chosen label and final bin word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Natural-word room for the reachable label and mean tables, including separation
of the output label array from all cache writes. -/
structure Frame.Fitted (p : Frame) (w z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) : Prop where
  /-- Number of legal labels. -/
  alphabet : p.Z = z+1
  /-- Last counted bin ordinal fits in a word. -/
  count : p.Z^2+p.Z < 2^w
  /-- Addresses of the final chosen labels. -/
  labels : ∀ c < p.cells, p.labels+c < 2^w
  /-- The label array is disjoint from the conditional-mean cache. -/
  distinct : ∀ c < p.cells, ∀ i < p.Z^2+p.Z, p.labels+c ≠ p.cacheAddr i
  /-- All candidate queries are safe on the natural prefix image. -/
  trials : ∀ c < p.cells, ∀ v : Fin (z+1),
    PassRoom p w c v.val (p.prefix z rows m c) (rows c) false
  /-- Updating the winning cache preserves its own incident input arrays. -/
  commits : ∀ c < p.cells, let t := p.prefix z rows m c
    PassRoom p w c (p.winner z c t (rows c)).val t (rows c) true

private theorem commit_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (p : Frame) (c v : ℕ) (s : Bank w) (m : Memory w) (rows : List Incident)
    (h : p.registers s) (hc : (s 1).val = c) (hv : (s 2).val = v)
    (room : PassRoom p w c v (readings m) rows true) :
    ∃ tr t mt, Runs pub macros commit s m tr t mt ∧ traceCost tr ≤ p.passTicks rows ∧
      p.registers t ∧ readings mt = (p.bins c v (readings m) rows).image (readings m) (p.Z^2+p.Z) := by
  obtain ⟨tr,t,mt,run,cost,_,_,mem⟩ := framePass_run pub macros true p c v s m rows h hc hv
    room.room room.same room.fit
  exact ⟨_,_,_,run,cost,p.registers_run h run (by decide),mem⟩

private theorem readings_update {w : ℕ} (m : Memory w) (k : ℕ) (v : Word w) :
    readings (Function.update m k v) = Function.update (readings m) k v.val := by
  funext j
  by_cases eq : j = k <;> simp [readings,eq]

private theorem assignment {w z : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (p : Frame) (rows : ℕ → List Incident) (m₀ : ℕ → ℕ) (fit : p.Fitted w z rows m₀) :
    let pref := p.prefix z rows m₀
    let score := fun c (v : Fin (z+1)) => p.score c (pref c) (rows c) v.val
    AssignmentPass pub macros candidate commit p.cells p.labels
      (fun c => p.passTicks (rows c)+1) (fun c => p.passTicks (rows c)) score p.registers
      (fun c m => readings m = pref c) (fun c m => readings m = p.updated z c (pref c) (rows c)) := by
  intro pref score
  refine ⟨fun s h => ⟨h 19 (by decide), h 20 (by decide), h 21 (by decide)⟩,?_,fit.labels,?_,
    by decide,?_,?_⟩
  · intro s h k hk u
    apply p.registers_update h
    rcases hk with rfl|rfl|rfl <;> decide
  · intro c hc m image
    refine ⟨fun s h => ⟨(h.1 0 (by decide)).trans fit.alphabet, h.1 20 (by decide),h.1 23 (by decide)⟩,
      ?_,?_,?_⟩
    · intro s hs k hk u
      have off : k ∉ params := by rcases hk with rfl|rfl|rfl <;> decide
      have ne : (1 : Reg) ≠ k := by rcases hk with rfl|rfl|rfl <;> decide
      exact ⟨p.registers_update hs.1 off u,by rw [Function.update_of_ne ne]; exact hs.2⟩
    · intro k hk
      rcases hk with rfl|rfl|rfl <;> decide
    · intro v s hs hv
      obtain ⟨tr,t,run,cost,ht,cell,result⟩ := candidate_run pub macros p c v s m (rows c)
        hs.1 hs.2 hv (image ▸ fit.trials c hc v)
      rw [image] at result
      exact ⟨_,_,run,cost,⟨ht,cell⟩,result⟩
  · intro c hc s m hs cell image hv
    let v := p.winner z c (pref c) (rows c)
    change (s 2).val = v.val at hv
    obtain ⟨tr,t,mt,run,cost,ht,mem⟩ := commit_run pub macros p c v s m (rows c) hs cell hv
      (image ▸ fit.commits c hc)
    refine ⟨_,_,_,run,cost,ht,by simpa only [image,Frame.updated,v] using mem,?_⟩
    intro j hj
    apply Fin.ext
    change readings mt (p.labels+j) = readings m (p.labels+j)
    rw [mem]
    exact PassBins.image_off _ _ _ _ (fun i hi => fit.distinct j (hj.trans hc) i hi)
  · intro c _ m after v hv
    rw [readings_update,after,hv]
    rfl

/-- The actual native table returns the complete memory image, including the same first
minimizer as the unbounded natural calculation for each visited cell. The upper bound
counts the linked visits, arithmetic, all trials and commits, and frame reads. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (z : ℕ) (rows : ℕ → List Incident) (s : Bank w) (m : Memory w)
    (hf : (pub 0).val+56 < 2^w)
    (fit : (Frame.decode (pub 0).val (readings m)).Fitted w z rows (readings m)) :
    let p := Frame.decode (pub 0).val (readings m)
    let pref := p.prefix z rows (readings m)
    ∃ tr t mt, Runs pub macros program s m tr t mt ∧
      traceCost tr ≤ assignmentTicks setup.slots z p.cells (fun c => (rows c).length) ∧
      (t 1).val = p.cells ∧ readings mt = pref p.cells ∧
      ∀ c < p.cells, (mt (p.labels+c)).val = (p.winner z c (pref c) (rows c)).val := by
  intro p pref
  obtain ⟨gs,b,load,setupCost,params,zero⟩ := setup_run pub macros s m hf fit.count
  have ctx := assignment pub macros p rows (readings m) fit
  obtain ⟨fs,t,mt,run,cost,_,cells,mem,labels⟩ := assign_run ctx (c := 0) (Nat.zero_le _)
    b m params zero rfl (fun _ hj => (Nat.not_lt_zero _ hj).elim)
  refine ⟨_,t,mt,load.seq run,?_,cells,mem,labels⟩
  unfold assignmentTicks
  apply (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add setupCost ?_)
  have hz : p.Z = z+1 := fit.alphabet
  simpa only [Frame.passTicks,hz,scoreTicks,commitTicks,Nat.add_assoc] using cost

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelStageCache
section
/-! # Cache and chosen labels after each physical stage

Initialization establishes the empty conditioned means. At a fresh cell the read-only trial
computes its semantic score, and committing its least minimizer replaces every affected mean.
The label word is written after this commit, leaving the linked rows and all preceding labels
intact.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open _root_.OAI.Computability.BorderVNP.Cube Cube.MeanChoice Cube.LabelIndex Finset

/-- Memory readback for the assigned prefix and the current conditional means. -/
structure StageView (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (labelBase z k : ℕ)
    (initial current : ℕ → ℕ) : Prop where
  /-- Every label word below the native cursor is the corresponding selected label. -/
  labels : ∀ c : Fin l.cells, c.val < k → current (labelBase+c.val) = (stage (fromTables l before ep) z k c).val
  /-- Every cache word is the scaled conditional mean on exactly that prefix of cells. -/
  means : ∀ j, current ((l.trialFrame labelBase).cacheAddr (binOrdinal z j).val) =
    cache (fromTables l before ep) (cellsBefore l.cells k) (stage (fromTables l before ep) z k) j
  /-- Heads, linked rows, and per-cell demands retain their initialized values. -/
  inputs : ∀ a, l.heads ≤ a → a < l.cableMean → current a = initial a

private theorem first_stage {l : Layout} {before : ℕ → ℕ} (ep : Endpoints l before)
    (a : Acc) (view : View l before a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (labelBase z : ℕ) (hz : l.labels = z+1) : StageView l before ep labelBase z 0 a.mem a.mem := by
  constructor
  · intro c hc; omega
  · have empty : cellsBefore l.cells 0 = ∅ := by simp [cellsBefore]
    intro j
    rw [empty]
    rcases j with ⟨u,t⟩|u
    · obtain ⟨hi,_,_⟩ := binOrdinal_cable_decode u t
      rw [empty_cable_cache]
      change a.mem (if _ < l.labels^2 then l.cableMean+_ else l.dataMean+_) = _
      rw [hz,ite_eq_left hi]
      exact (view.pairs _ (by simpa [hz,pow_two] using hi)).trans view.cableTotal
    · obtain ⟨hi,hu⟩ := binOrdinal_data_decode u
      rw [empty_data_cache]
      change a.mem (if _ < l.labels^2 then l.cableMean+_ else l.dataMean+_) = _
      simp only [Layout.trialFrame,hz,not_lt.mpr hi,ite_false,hu]
      rw [view.bins u.val (by rw [hz]; exact u.isLt),view.dataTotal,hz]
  · exact fun _ _ _ => rfl

/-- The full prefix of the physical scoring and commit table agrees with the ascending
semantic minimizer after every stage, on both the chosen labels and the scaled mean cache. -/
theorem stage_cache (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (al : Allocated l)
    (a : Acc) (view : View l before a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (labelBase z : ℕ) (hz : l.labels = z+1) (separate : labelBase+l.cells ≤ l.heads)
    (k : ℕ) (hk : k ≤ l.cells) :
    StageView l before ep labelBase z k a.mem ((l.trialFrame labelBase).prefix z
      (fun c => incidents (cableAt l before) c l.cableCount) a.mem k) := by
  let p := l.trialFrame labelBase
  let es := fun c => incidents (cableAt l before) c l.cableCount
  let rows := fromTables l before ep
  have seg : p.cables+p.Z^2 ≤ p.data := by simpa only [p,Layout.trialFrame,pow_two] using al.cableMean
  induction k with
  | zero => exact first_stage ep a view labelBase z hz
  | succ k ih =>
    have ok : k < l.cells := hk
    let c : Fin l.cells := ⟨k,ok⟩
    let old := p.prefix z es a.mem k
    let s := cellsBefore l.cells k
    let x := stage rows z k
    let v := firstMinimum (scoreNat rows s x c)
    let pass := p.bins c.val v.val old (es k)
    let mid := pass.image old (p.Z^2+p.Z)
    have oldView : StageView l before ep labelBase z k a.mem old := ih ok.le
    have prior (o : Fin l.cells) : o ∈ s ↔ o < c := by simp [s,cellsBefore,Fin.lt_def,c]
    have read (o : Fin l.cells) (h : o < c) : old (p.labels+o.val) = (x o).val := oldView.labels o h
    have he := al.heads
    have hn := al.nodes
    have hd := al.data
    have demand : old (p.demands+c.val) = sumWidth
        (fun i => if (deliveryAt l before i).1 = c.val then (deliveryAt l before i).2 else 0) l.deliveryCount :=
      (oldView.inputs _ (by change l.heads ≤ l.data+k; omega) (by change l.data+k < l.cableMean; omega)).trans
        (view.data k ok)
    have chosen : p.winner z k old (es k) = v := congrArg firstMinimum (funext fun u =>
      p.score_tables l before ep old c s x u hz prior read demand oldView.means)
    have incident (j) := p.incident_tables l before ep old c s x v hz prior read demand j
    have off (addr : ℕ) (h : addr < l.cableMean) : mid addr = old addr := by
      apply pass.image_off
      intro j _ eq
      have low := p.cacheAddr_lower seg j
      change p.cables ≤ p.cacheAddr j at low
      change addr = p.cacheAddr j at eq
      change addr < p.cables at h; omega
    have writes : p.prefix z es a.mem (k+1) = Function.update mid (labelBase+k) v.val := by
      change Function.update (p.updated z k old (es k)) (labelBase+k) (p.winner z k old (es k)).val = _
      rw [Frame.updated,chosen]
    have semantic : stage rows z (k+1) = Function.update x c v := by rw [stage,dite_eq_left ok]
    have fixed : cellsBefore l.cells (k+1) = insert c s := cellsBefore_succ ok
    change StageView l before ep labelBase z (k+1) a.mem (p.prefix z es a.mem (k+1))
    rw [writes]
    constructor
    · intro o h
      change Function.update mid (labelBase+k) v.val (labelBase+o.val) = (stage rows z (k+1) o).val
      rw [semantic]
      by_cases same : o = c
      · subst o; simp [c]
      · have hn : o.val ≠ k := fun hv => same (Fin.ext hv)
        rw [Function.update_of_ne (show labelBase+o.val ≠ labelBase+k by omega),Function.update_of_ne same,
          off _ (by omega)]
        exact oldView.labels o (by omega)
    · intro j
      change Function.update mid (labelBase+k) v.val (p.cacheAddr (binOrdinal z j).val) =
        cache rows (cellsBefore l.cells (k+1)) (stage rows z (k+1)) j
      have low := p.cacheAddr_lower seg (binOrdinal z j).val
      change l.cableMean ≤ _ at low
      rw [Function.update_of_ne (show p.cacheAddr (binOrdinal z j).val ≠ labelBase+k by omega),semantic,fixed]
      change pass.image old (p.Z^2+p.Z) (pass.addr (binOrdinal z j).val) = _
      rw [show p.Z = z+1 from hz]
      exact commit_image_cache rows s x c v pass old oldView.means
        (fun b => congrArg Prod.fst (incident b)) (fun b => congrArg Prod.snd (incident b))
        (fun _ _ eq => p.cacheAddr_injective seg eq) j
    · intro addr h₁ h₂
      rw [Function.update_of_ne (show addr ≠ labelBase+k by omega),off addr h₂]
      exact oldView.inputs addr h₁ h₂

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0254
section


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRows
section
/-! # Executing the physical packet and singleton iterators

The only varying code is the local work for a selected packet or bit family.
Candidate generation, digit validation, address preparation, counter advance,
and skipped candidates use fixed ordinary instructions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM _root_.OAI.Computability.BorderVNP.Cube Cube.Physical.Owned

variable {n d blocks w : ℕ}

/-- Input registers for an owned packet row. -/
def packetReady (i : Fin (n+1)) (pair : Symbols d) (stride base cursor : ℕ) (z : NatState) : Prop :=
  z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 2 = 2 ∧ z.reg 10 = d ∧ z.reg 11 = d*d ∧
  z.reg 12 = (d*d)^i.val ∧ z.reg 13 = blocks ∧ z.reg 14 = pair.val.1.val ∧
  z.reg 15 = pair.val.2.val ∧ z.reg 16 = stride ∧ z.reg 17 = base ∧ z.reg 18 = cursor ∧
  z.reg 19 = packetTrials n d blocks

/-- Register-level address delivered to the packet callback. -/
def packetAt (i : Fin (n+1)) (pair : Symbols d) (stride base : ℕ)
    (t : Fin (packetTrials n d blocks)) (z : NatState) : Prop :=
  let k := trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val
  z.reg 24 = base+k*stride ∧ z.reg 25 = t.val/blocks%2 ∧ z.reg 26 = k

/-- The full local packet loop runs exactly the successful checks on the
physical row. Its output contains their accumulated state in the invariant. -/
theorem packetRow_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (i : Fin (n+1)) (pair : Symbols d) (stride base : ℕ) (body : Code)
    (cost : Fin (packetTrials n d blocks) → ℕ) (good : Fin (packetTrials n d blocks) → Prop)
    (I : ℕ → NatState → Prop) (stable : stableLow I)
    (regs : ∀ k z, I k z → packetReady (blocks := blocks) i pair stride base k z)
    (fit : packetTrials n d blocks < 2^w) (hs : 0 < stride)
    (room : ∀ t : Fin (packetTrials n d blocks),
      base + trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val * stride < 2^w)
    (visit : ∀ t, packetTrialValid t → ∀ s m, I t.val (.ofWords s m) →
      packetAt i pair stride base t (.ofWords s m) →
      TestRun pub macros body s m (cost t) (good t) (nextAt I 18 t.val))
    (skip : ∀ t : Fin (packetTrials n d blocks), ¬packetTrialValid t →
      ∀ z, I t.val z → I (t.val+1) (increment 18 z))
    (s : Bank w) (m : Memory w) (start : I 0 (.ofWords s m)) :
    TestRun pub macros (rowLoop (packetCandidate n) body) s m
      ((∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then cost t else 1))+1)
      (∀ t, packetTrialValid t → good t) (I (packetTrials n d blocks)) := by
  apply finiteRow_run pub macros (packetCandidate n) body (6*n+19) cost packetTrialValid good
    (packetAt i pair stride base) I fit stable ?_ ?_ (packetCandidate_deterministic n) visit skip s m start
  · intro k z hi
    obtain ⟨_,h1,_,_,_,_,_,_,_,_,_,hc,hN⟩ := regs k z hi
    exact ⟨h1,hc,hN⟩
  · intro t u mu hi
    obtain ⟨r0,r1,r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,_⟩ := regs t.val _ hi
    apply (packetCandidate_run pub macros u mu i pair t r0 r1 r2 r10 r11 r12 r13 r14 r15
      r16 r17 r18 hs (room t)).mono le_rfl
    rintro z ⟨a,o,k,f,hl,hm⟩
    exact ⟨⟨a,o,k⟩,f,hl,hm⟩

/-- Input registers for one orientation of a singleton row. -/
def singleReady (i : Fin (n+1)) (a b : Fin d) (cursor : ℕ) (z : NatState) : Prop :=
  z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 10 = d ∧ z.reg 11 = d^n ∧ z.reg 12 = d^i.val ∧
  z.reg 14 = a.val ∧ z.reg 15 = b.val ∧ z.reg 18 = cursor ∧ z.reg 19 = singlePairTrials n d

/-- The callback reads the actual full label codes of the two endpoints. -/
def singleAt (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d)) (z : NatState) : Prop :=
  let p := (singleOrderedPairs i a b t).val
  z.reg 24 = (finFunctionFinEquiv p.1).val ∧ z.reg 25 = (finFunctionFinEquiv p.2).val

/-- The singleton family fragment is entered only for actual singleton pairs,
where registers 24 and 25 contain the true ordered endpoint labels. -/
theorem singleRow_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (i : Fin (n+1)) (a b : Fin d) (body : Code) (cost : Fin (singlePairTrials n d) → ℕ)
    (good : Fin (singlePairTrials n d) → Prop) (I : ℕ → NatState → Prop) (stable : stableLow I)
    (regs : ∀ k z, I k z → singleReady i a b k z)
    (fit : singlePairTrials n d < 2^w) (labels : d^(n+1) ≤ 2^w)
    (visit : ∀ t, singleTrialValid i a b t → ∀ s m, I t.val (.ofWords s m) →
      singleAt i a b t (.ofWords s m) →
      TestRun pub macros body s m (cost t) (good t) (nextAt I 18 t.val))
    (skip : ∀ t : Fin (singlePairTrials n d), ¬singleTrialValid i a b t →
      ∀ z, I t.val z → I (t.val+1) (increment 18 z))
    (s : Bank w) (m : Memory w) (start : I 0 (.ofWords s m)) :
    TestRun pub macros (rowLoop (singleCandidate n) body) s m
      ((∑ t : Fin (singlePairTrials n d), (6*n+20 + if singleTrialValid i a b t then cost t else 1))+1)
      (∀ t, singleTrialValid i a b t → good t) (I (singlePairTrials n d)) := by
  apply finiteRow_run pub macros (singleCandidate n) body (6*n+17) cost (singleTrialValid i a b)
    good (singleAt i a b) I fit stable ?_ ?_ (singleCandidate_deterministic n) visit skip s m start
  · intro k z hi
    obtain ⟨_,h1,_,_,_,_,_,hc,hN⟩ := regs k z hi
    exact ⟨h1,hc,hN⟩
  · intro t u mu hi
    obtain ⟨r0,r1,r10,r11,r12,r14,r15,r18,_⟩ := regs t.val _ hi
    apply (singleCandidate_run pub macros u mu i a b t r0 r1 r10 r11 r12 r14 r15 r18
      (Fin.isLt _ |>.trans_le labels) (Fin.isLt _ |>.trans_le labels)).mono le_rfl
    rintro z ⟨src,dst,f,hl,hm⟩
    exact ⟨⟨src,dst⟩,f,hl,hm⟩

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRowSetupModel
section
/-! # Addressed inputs of the physical cube row iterators -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Primary and secondary scalars needed by the row setup code. -/
structure Layout where
  /-- Symbol alphabet. -/
  d : ℕ
  /-- Number of physical blocks. -/
  blocks : ℕ
  /-- Scalar block width. -/
  bc : ℕ
  /-- Base of the table of alphabet powers. -/
  power : ℕ
  /-- Secondary header base. -/
  header : ℕ
  /-- Packet bank base. -/
  bank : ℕ

/-- Real frame and table words read by the native setup. -/
structure Layout.Loaded (l : Layout) (n : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Alphabet. -/
  d : frameField pub mem 59 = l.d
  /-- Direction count. -/
  axes : frameField pub mem 60 = n+1
  /-- Scalar width. -/
  bc : frameField pub mem 61 = l.bc
  /-- Power table pointer. -/
  power : frameField pub mem 62 = l.power
  /-- Header pointer. -/
  header : frameField pub mem 63 = l.header
  /-- Physical blocks. -/
  blocks : mem (l.header+7) = l.blocks
  /-- Actual bank pointer. -/
  bank : mem (l.header+8) = l.bank
  /-- Every table entry used by a valid axis, including the last. -/
  powers : ∀ j ≤ n, mem (l.power+j) = l.d^j

/-- Address and arithmetic bounds for the mixed-radix row loop setup. -/
structure Layout.Fits (l : Layout) (w n frame : ℕ) : Prop where
  /-- Last primary-frame address read. -/
  primary : frame+63 < 2^w
  /-- Last secondary field read. -/
  header : l.header+8 < 2^w
  /-- Last addressed power. -/
  powers : l.power+n < 2^w
  /-- Symbol square radix. -/
  square : l.d*l.d < 2^w
  /-- Whole singleton trial bound. -/
  endpoints : l.d^n*l.d^n < 2^w
  /-- Bits in the oriented scalar-block rectangle. -/
  single : l.blocks*l.bc < 2^w

/-- Calling registers kept across each row setup. -/
abbrev Held (j : Reg) : Prop := j ∈ ([0,1,3,4,7,14,15,22,23,36,37] : List Reg)

/-- Native setup common to the packet and singleton iterators. It also computes the
singleton trial count and the per-orientation number of scalar bits. -/
def single : Code := .block [readFrame 10 62 63 59,readFrame 5 62 63 60,.binary .sub 5 5 1,
  readFrame 51 62 63 63,.constant 54 7,.binary .add 54 51 54,.load 13 54,
  .constant 54 8,.binary .add 54 51 54,.load 17 54,readFrame 52 62 63 62,
  .binary .add 53 52 4,.load 12 53,.binary .add 53 52 5,.load 11 53,
  .binary .mul 19 11 11,readFrame 55 62 63 61,.binary .mul 21 13 55,
  .copy 18 0,.constant 2 2]

/-- Read-only register result before selecting an orientation or a packet stride. -/
structure Prepared (l : Layout) (n i : ℕ) (reg : Reg → ℕ) : Prop where
  /-- Orientation radix. -/
  two : reg 2 = 2
  /-- Number of other coordinates. -/
  dim : reg 5 = n
  /-- Symbol radix. -/
  radix : reg 10 = l.d
  /-- Number of other-coordinate labels. -/
  labels : reg 11 = l.d^n
  /-- Grouping coordinate place. -/
  place : reg 12 = l.d^i
  /-- Packet blocks. -/
  blocks : reg 13 = l.blocks
  /-- Packet-bank base. -/
  bank : reg 17 = l.bank
  /-- Initial trial cursor. -/
  cursor : reg 18 = 0
  /-- Ordered endpoint label trial count. -/
  trials : reg 19 = singlePairTrials n l.d
  /-- Bits at one singleton orientation. -/
  bits : reg 21 = l.blocks*l.bc

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISASingleTallyFamily
section
/-! # Native local tallies for a whole accepted singleton interval

One classified ordered label pair supplies its two packed endpoint words.
Only that pair's occupied interval is traversed. Each offset executes the
physical cut scan, adding one precisely on directions where the two radix
digits differ.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open Cube.RowAccum VPVNP.BurstRAM

/-- Initialize the actual row base, dimension, and radix for the accepted pair. -/
def setup : Code := .block [.copy 45 9, .binary .add 46 5 1, .copy 47 10]

/-- Run one actual coordinate-tally scan per scalar singleton offset. -/
def family : Code := .seq setup (Owned.bitLoop singleLoop)

/-- Memory after `k` bits of one singleton family have been added. -/
def familyImage (mem : ℕ → ℕ) (base dim d x y k addr : ℕ) :=
  mem addr + k*(if base ≤ addr ∧ addr < base+dim then unequalDigit d x y (addr-base) else 0)

private theorem image_step (mem : ℕ → ℕ) (base dim d x y k : ℕ) :
    singleImage (familyImage mem base dim d x y k) base d x y dim =
      familyImage mem base dim d x y (k+1) := by
  funext a
  by_cases h : base ≤ a ∧ a < base+dim <;> simp [singleImage, familyImage, h, Nat.succ_mul, Nat.add_assoc]

/-- The singleton callback computes its exact aggregate row image and
preserves the outer candidate registers. It accepts every legal layout. -/
theorem family_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (base n d x y bits : ℕ)
    (r0 : (r 0).val = 0) (r1 : (r 1).val = 1) (rb : (r 9).val = base)
    (rn : (r 5).val = n) (rd : (r 10).val = d) (rx : (r 24).val = x) (ry : (r 25).val = y)
    (r21 : (r 21).val = bits) (hd : 0 < d) (dim : n+1 < 2^w) (room : base+(n+1) ≤ 2^w)
    (fit : ∀ j < n+1, readings m (base+j) + bits*unequalDigit d x y j < 2^w) :
    TestRun pub macros family r m (5 + bits*(13*(n+1)+7)) True (fun z =>
      z.mem = familyImage (readings m) base (n+1) d x y bits ∧
      ∀ j : Reg, j.val < 24 → j ≠ 20 → z.reg j = (r j).val) := by
  let I (k : ℕ) (z : NatState) : Prop := z.reg 20 = k ∧ z.reg 21 = bits ∧ z.reg 1 = 1 ∧
    z.reg 45 = base ∧ z.reg 46 = n+1 ∧ z.reg 47 = d ∧ z.reg 24 = x ∧ z.reg 25 = y ∧
    z.mem = familyImage (readings m) base (n+1) d x y k ∧
    ∀ j : Reg, j.val < 24 → j ≠ 20 → z.reg j = (r j).val
  have regs (j : ℕ) (z : NatState) (hj : I j z) := And.intro hj.1 hj.2.1
  have visit (k : ℕ) (hk : k < bits) (u : Bank w) (mm : Memory w) (hh : I k (.ofWords u mm)) :
      TestRun pub macros singleLoop u mm (13*(n+1)+5) True (Owned.nextAt I 20 k) := by
    obtain ⟨h20,h21,h1,h45,h46,h47,h24,h25,hm,hr⟩ := hh
    have cap (j : ℕ) (hj : j < n+1) : readings mm (base+j) + unequalDigit d x y j < 2^w := by
      change (NatState.ofWords u mm).mem _ + _ < _
      rw [hm]
      simp only [familyImage, Nat.le_add_right, Nat.add_lt_add_iff_left, hj, and_self, ite_true,
        Nat.add_sub_cancel_left]
      have h := Nat.mul_le_mul_right (unequalDigit d x y j) hk
      rw [Nat.succ_mul] at h
      exact (by omega : readings m (base+j) + k*unequalDigit d x y j + unequalDigit d x y j ≤
        readings m (base+j)+bits*unequalDigit d x y j).trans_lt (fit j hj)
    have run := singleLoop_run pub macros u mm base (n+1) d x y h45 h46 h47 h24 h25 hd room cap
    obtain ⟨es,t,mt,rt,cost,mem⟩ := run
    have keep (j : Reg) (hj : j.val < 50) : (t j).val = (u j).val :=
      congrArg Fin.val (rt.keepsReg ((by decide : ∀ j : Reg, j.val < 50 → singleLoop.keeps j = true) j hj))
    have br : BoundedRun pub macros singleLoop u mm (13*(n+1)+5) (Owned.nextAt I 20 k) := by
      refine ⟨es,t,mt,rt,cost,(keep 1 (by decide)).trans h1,(keep 20 (by decide)).trans h20,?_⟩
      have hm' : readings mt = familyImage (readings m) base (n+1) d x y (k+1) := by
        change (NatState.ofWords t mt).mem = _
        rw [mem, show readings mm = _ from hm, image_step]
      have eq (j : Reg) (hj : j.val < 50) (hne : j ≠ 20) :
          (Owned.increment 20 (.ofWords t mt)).reg j = (u j).val :=
        (Function.update_of_ne hne ..).trans (keep j hj)
      refine ⟨?_, (eq 21 (by decide) (by decide)).trans h21, (eq 1 (by decide) (by decide)).trans h1,
        (eq 45 (by decide) (by decide)).trans h45, (eq 46 (by decide) (by decide)).trans h46,
        (eq 47 (by decide) (by decide)).trans h47, (eq 24 (by decide) (by decide)).trans h24,
        (eq 25 (by decide) (by decide)).trans h25, hm', fun j hj hne => (eq j (by omega) hne).trans (hr j hj hne)⟩
      simp [Owned.increment, NatState.ofWords, readings, keep 20 (by decide), show (u 20).val = k from h20]
    exact br.asTest (by decide)
  have safe : setup.fixedSafe w (readings pub) (.ofWords r m) := by
    simpa (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,Code.evalNat,addressOpFits,NatState.ofWords,readings,rn,r1] using dim
  have init := (setup.runFixed pub macros r m safe).asTest (by decide)
  have run := init.seq (b := Owned.bitLoop singleLoop) (cb := 2 + bits*(13*(n+1)+7))
    (ob := True) (Q := I bits) (fun u mm hu => by
      have hz : readings u 0 = 0 := by
        have e := congrArg (fun z : NatState => z.reg 0) hu
        exact (e.trans (setup.fixedEval_protected _ _ (by decide : setup.protects 45 = true) 0 (by decide))).trans r0
      apply (Owned.bitLoop_run singleLoop bits (fun _ => 13*(n+1)+5) (fun _ => True) I
        (r21 ▸ (r 21).isLt) regs visit u mm hz ?_).mono (by simp) (by simp) (fun _ h => h)
      change I 0 ⟨Function.update (NatState.ofWords u mm).reg 20 0,(NatState.ofWords u mm).mem⟩
      rw [hu]
      refine ⟨by simp,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using r21
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using r1
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using rb
      · simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,readings,rn,r1]
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using rd
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using rx
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using ry
      · funext a
        simp [setup,Code.block,Code.fixedEval,Code.evalNat,familyImage,NatState.ofWords]
      · intro j hj hne
        change Function.update _ _ _ _ = _
        rw [Function.update_of_ne hne]
        exact setup.fixedEval_protected _ _ (by decide : setup.protects 45 = true) j (by omega))
  exact run.mono (by change 3+(2+_) ≤ _; omega) (by simp) (fun _ hz => hz.2.2.2.2.2.2.2.2)

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRowSetupSingle
section
/-! # Native setup for the two orientations of an owned singleton row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Shared-frame reads compute the grouping place, number of trials and scalar width. -/
theorem prepare_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : Layout) (i : Fin (n+1)) (loaded : l.Loaded n (readings pub) (readings m))
    (fit : l.Fits w n (readings pub 0)) (h0 : readings s 0 = 0) (h1 : readings s 1 = 1)
    (axis : readings s 4 = i.val) : BoundedRun pub mac single s m single.slots (fun z =>
      Prepared l n i.val z.reg ∧ (∀ j, Held j → z.reg j = readings s j) ∧ z.mem = readings m) := by
  obtain ⟨d,axes,bc,power,header,blocks,bank,powers⟩ := loaded
  simp only [frameField] at d axes bc power header
  have pi := powers i.val (Nat.le_of_lt_succ i.isLt)
  have pn := powers n le_rfl
  have frame (dst : Reg) (f : Word 8) (st : NatState) (h : f.val ≤ 63) :
      (readFrame dst 62 63 f).fixedSafe w (readings pub) st := readFrame_fixedSafe _ _ _ _ _
        ((Nat.add_le_add_left h _).trans_lt fit.primary)
  have room : single.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [single,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,addressOp,addressOpFits,readFrame_fixedEval,NatState.ofWords,d,axes,bc,power,header,
      blocks,bank,pn,axis,h1,fit.header,fit.powers,fit.endpoints,fit.single,
      frame _ _ _ (by decide : (59 : Word 8).val ≤ 63),frame _ _ _ (by decide : (60 : Word 8).val ≤ 63),
      frame _ _ _ (by decide : (61 : Word 8).val ≤ 63),frame _ _ _ (by decide : (62 : Word 8).val ≤ 63),
      frame _ _ _ (by decide : (63 : Word 8).val ≤ 63)]
    have hi := i.isLt
    have hh := fit.header
    have hp := fit.powers
    omega
  apply (Code.runFixed single pub mac s m room).mono le_rfl
  rintro _ rfl
  refine ⟨?_,?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [single,Code.block,readFrame_fixedEval,Code.fixedEval,
      Code.evalNat,addressOp,NatState.ofWords,d,axes,bc,power,header,blocks,bank,pi,pn,axis,h0,h1,singlePairTrials]
  · intro j hj
    simp only [Held,List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with h|h|h|h|h|h|h|h|h|h|h <;> subst j <;>
      simp (config := {decide := true}) [single,Code.block,readFrame_fixedEval,Code.fixedEval,Code.evalNat,NatState.ofWords]
  · simp [single,Code.block,readFrame_fixedEval,Code.fixedEval,NatState.ofWords]

/-- Singleton row setup supplies the full iterator contract and the endpoint scalar-bit count. -/
theorem single_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : Layout) (i : Fin (n+1)) (a b : Fin l.d)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (h0 : readings s 0 = 0) (h1 : readings s 1 = 1) (axis : readings s 4 = i.val)
    (ha : readings s 14 = a.val) (hb : readings s 15 = b.val) :
    BoundedRun pub mac single s m single.slots (fun z => Owned.singleReady i a b 0 z ∧ z.reg 5 = n ∧
      z.reg 21 = l.blocks*l.bc ∧ (∀ j, Held j → z.reg j = readings s j) ∧ z.mem = readings m) := by
  apply (prepare_run pub mac s m l i loaded fit h0 h1 axis).mono le_rfl
  rintro z ⟨p,keep,mem⟩
  exact ⟨⟨(keep _ (by decide)).trans h0,(keep _ (by decide)).trans h1,p.radix,p.labels,p.place,
    (keep _ (by decide)).trans ha,(keep _ (by decide)).trans hb,p.cursor,p.trials⟩,p.dim,p.bits,keep,mem⟩

/-- Reverse the two endpoint symbols for the second orientation. -/
def swap : Code := .block [.copy 54 14,.copy 14 15,.copy 15 54]

/-- The reversed row has exactly the interchanged endpoint symbols, with memory, trial
cursor and every other caller register preserved. -/
theorem swap_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :
    BoundedRun pub mac swap s m 3 (fun z => z.reg 14 = readings s 15 ∧ z.reg 15 = readings s 14 ∧
      (∀ j : Reg, j ≠ 14 → j ≠ 15 → j ≠ 54 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  apply (Code.runFixed swap pub mac s m (by exact ⟨trivial,trivial,trivial⟩)).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [swap,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords]
  intro j h14 h15 h54
  simp [h14,h15,h54]

/-- Both singleton setup and symbol reversal are deterministic. -/
theorem single_swap_deterministic : single.deterministic = true ∧ swap.deterministic = true := by decide

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportGuess
section
/-! # Exactly one native guess per actual supplemental report bit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- The public length has already been computed from the owned cell's actual
weighted positions and fixed gadget fields. Registers 22 and 18 are its base and length. -/
def guessSetup : Code := .block [.copy 33 18,.constant 38 1,.constant 39 0,.copy 40 22,.constant 41 0]

/-- Guess the compact report bank once, before the cell's private macro reads it. -/
def guessReports : Code := .seq guessSetup (.whileLt 41 33 guessBody)

/-- Any prescribed sequence of raw report bits has one positive native run; only
its compact external interval is written. Registers below 33 remain caller-owned. -/
theorem guessReports_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (start : ℕ) (bs : List Bool) (hs : (s 22).val=start)
    (hn : (s 18).val=bs.length) (hspace : start+bs.length<2^w) :
    ∃ es z, Runs pub mac guessReports s m es z (putBits m start bs) ∧
      TraceOK es bs (6*bs.length+6) ∧ (∀ j : Reg, j.val<33 → z j=s j) := by
  let a := effect false s m guessSetup
  let d : Frame := ⟨(s 32).val,bs.length,(s 34).val,(s 35).val,(s 36).val,(s 37).val⟩
  have valword (x : Word w) : x=word w x.val := Fin.ext (word_val w x.val x.isLt).symm
  have header : d.stable a.bank ∧ a.bank 41=word w 0 ∧ a.bank 40=word w start ∧ a.mem=m ∧
      TraceOK a.trace [] 5 := by
    simp [a,d,guessSetup,Code.block,effect,Frame.stable,Frame.loaded,Function.update,TraceOK,tick,
      ← hn,← hs]
    exact ⟨⟨⟨valword _,valword _,valword _,valword _,valword _,valword _⟩,rfl⟩,valword _⟩
  obtain ⟨stable,i,cur,mem,tr⟩ := header
  obtain ⟨z,⟨es,rr,hr⟩,_,_⟩ := guess_loop pub mac d bs a.bank m 0 start
    stable i cur (by simp [d]) (by change bs.length<2^w; omega) hspace
  have first := effect_runs pub mac false s m guessSetup (by decide)
  change Runs pub mac guessSetup s m a.trace a.bank a.mem at first
  rw [mem] at first
  refine ⟨_,z,first.seq rr,?_,?_⟩
  · rw [show 6*bs.length+6=5+(6*bs.length+1) by omega]
    simpa only [List.nil_append] using tr.append hr
  intro j hj
  have keeps : ∀ r : Reg, r.val<33 → guessReports.keeps r=true := by decide
  exact (first.seq rr).keepsReg (keeps j hj)

/-- Every returning path guesses exactly the bits it wrote. This includes arbitrary
machine tapes, even if a caller supplies extra choices. -/
theorem guessReports_cover {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (start len : ℕ) (hs : (s 22).val=start) (hn : (s 18).val=len)
    (hspace : start+len<2^w) {es z mt} (run : Runs pub mac guessReports s m es z mt) :
    ∃ bs, bs.length=len ∧ TraceOK es bs (6*len+6) ∧ mt=putBits m start bs := by
  let stream := es.flatMap TeamRAM.Event.choices ++ List.replicate len false
  have hlen : len ≤ stream.length := by simp [stream]
  let bs := stream.take len
  have hb : bs.length=len := by simp [bs,hlen]
  obtain ⟨fs,t,r,tr,_⟩ := guessReports_runs pub mac s m start bs hs (hn.trans hb.symm) (hb ▸ hspace)
  have he : es.flatMap TeamRAM.Event.choices ++ List.replicate len false =
      fs.flatMap TeamRAM.Event.choices ++ stream.drop len := by rw [tr.2.1]; exact (List.take_append_drop ..).symm
  obtain ⟨rfl,_,hm⟩ := unique_returns (c := guessReports) (by decide) run r he
  exact ⟨bs,hb,hb ▸ tr,hm⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinsReplay
section
/-!
# Exact multiplicity of a fixed-length pin guess

The original native fetch semantics determines the full chronological trace from a stream
of guesses. Padding a returned stream is used only in this proof, to show that prescribed
fixed-length executions exhaust every possible successful return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w k : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
  {s : Bank w} {m : Memory w}

/-- One possible return of the preparation code, recording the whole trace and both
the actual final register bank and the actual final memory. -/
def Return (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {z : List (TeamRAM.Event w) × Bank w × Memory w // Runs pub macros preparePins s m z.1 z.2.1 z.2.2}

/-- Two returns of pin preparation on compatible complete guess streams coincide, including
all accesses, words and the final bank. -/
theorem return_eq_of_stream {a b : Return pub macros s m} {u v : List Bool}
    (h : a.val.1.flatMap TeamRAM.Event.choices ++ u = b.val.1.flatMap TeamRAM.Event.choices ++ v) :
    a = b := by
  obtain ⟨he,hr,hm⟩ := DiagonalResidueRAM.unique_returns (c := preparePins)
    (by decide) a.property b.property h
  exact Subtype.ext (Prod.ext he (Prod.ext hr hm))

/-- Every return of the actual native pin preparation is represented by the fixed
number of guessed bits, provided one returning execution has been constructed for
each of these bit assignments. Its effects and trace are uniquely determined. -/
noncomputable def returnEquiv (run : (Fin k → Bool) → Return pub macros s m)
    (bits : ∀ b, (run b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b) :
    (Fin k → Bool) ≃ Return pub macros s m := Equiv.ofBijective run (by
  constructor
  · intro a b he
    exact List.ofFn_injective ((bits a).symm.trans (he ▸ bits b))
  · intro z
    let stream := z.val.1.flatMap TeamRAM.Event.choices ++ List.replicate k false
    have hk : k ≤ stream.length := by simp [stream]
    let b (i : Fin k) := stream[i.val]'(i.isLt.trans_le hk)
    have cut : List.ofFn b = stream.take k := by
      apply List.ext_getElem (by simp [hk])
      intro i _ _
      simp [b]
    have shared : (run b).val.1.flatMap TeamRAM.Event.choices ++ stream.drop k =
        z.val.1.flatMap TeamRAM.Event.choices ++ List.replicate k false := by
      rw [bits, cut, List.take_append_drop]
    exact ⟨b, return_eq_of_stream shared⟩)

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinsComplete
section
/-!
# The exact fixed-length index guess in the native evaluator

Every return is counted once by its prescribed index assignment. The statement includes
zero-width indices, the other teams, the physical memory effect and the uniform runtime.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

/-- Number of real private guesses made by this team. -/
def Layout.guessWidth (L : Layout) := if L.team = 0 then L.width else 0

/-- Extend the true fixed-length assignment by zero on the unused pin positions. -/
def extendGuess {k : ℕ} (b : Fin k → Bool) (x : ℕ) : Bool := if h : x < k then b ⟨x,h⟩ else false

/-- Section 11's substituted-index choices are in bijection with all returns of the
physical native fragment. Each return has positive sign, uses precisely its bit string,
fits the stated clock, and produces the specified copy of the live and substituted pins. -/
theorem preparePins_exact {w : ℕ} (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (hwidth : L.width ≤ L.count) (fits : LoopFits w L) :
    ∃ E : (Fin L.guessWidth → Bool) ≃ Return pub macros s m, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      traceCost (E b).val.1 ≤ pinSetup.slots + 17*L.count + 1 ∧
      (∀ e ∈ (E b).val.1, e.sign = .plus) ∧ Ready L L.count (E b).val.2.1 ∧
      (E b).val.2.2 = preparedMemory L (extendGuess b) m L.count := by
  have complete (b : Fin L.guessWidth → Bool) : ∃ z : Return pub macros s m,
      z.val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      traceCost z.val.1 ≤ pinSetup.slots + 17*L.count + 1 ∧
      (∀ e ∈ z.val.1, e.sign = .plus) ∧ Ready L L.count z.val.2.1 ∧
      z.val.2.2 = preparedMemory L (extendGuess b) m L.count := by
    obtain ⟨es,t,r,ct,bits,hr⟩ := preparePins_run L pub macros m s (extendGuess b) frame hframe
      ht hs hc hwidth fits
    refine ⟨⟨⟨es,t,_⟩,r⟩, ?_, ct, preparePins_positive r, hr, rfl⟩
    change es.flatMap TeamRAM.Event.choices = _
    rw [bits]
    apply congrArg List.ofFn
    funext i
    exact dite_eq_left i.isLt
  choose run effects using complete
  exact ⟨returnEquiv run (fun b => (effects b).1), effects⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterDispatch
section
/-! # Finite native dispatch of the owned packet layout

Register 43 names the selector, 44 carries the one-hot coordinate and 45 the
owner bit. Register 59 contains one. The generated code scans consecutive
selector numbers by increment and coordinate masks by doubling. It writes only
register 58 before the selected layout begins. Exhaustion or a nonbinary owner
reaches the rejecting opcode.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

def scan (key : Reg) (advance : Code) : {k : ℕ} → (Fin k → Code) → Code
  | 0, _ => .reject
  | _+1, branches => .ifEq key 58 (branches 0) (.seq advance (scan key advance (branches ∘ Fin.succ)))

inductive Indexing where
  | selector | coordinate

def Indexing.key : Indexing → Reg | .selector => 43 | .coordinate => 44

def Indexing.value : Indexing → ℕ → ℕ | .selector, i => i | .coordinate, i => 2^i

def Indexing.advance : Indexing → Code
  | .selector => .binary .add 58 58 59
  | .coordinate => .binary .add 58 58 58

def Indexing.initial : Indexing → Word 8 | .selector => 0 | .coordinate => 1

def Indexing.lookup {k : ℕ} (idx : Indexing) (branches : Fin k → Code) : Code :=
  .seq (.constant 58 idx.initial) (scan idx.key idx.advance branches)

def ownerCode (branches : Bool → Code) : Code :=
  .seq (.constant 58 0) (.ifEq 45 58 (branches false) (.ifEq 45 59 (branches true) .reject))

/-- Finite length-independent layout selection on selector, coordinate, and owner. -/
def dispatch {count a : ℕ} (branch : Fin count → Fin a → Bool → Code) : Code :=
  Indexing.selector.lookup fun k => Indexing.coordinate.lookup fun i => ownerCode (branch k i)

private abbrev mark {w : ℕ} (s : Bank w) (x : Word w) := Function.update s (58 : Reg) x

private abbrev ticks {w : ℕ} (k : ℕ) (fs : List (TeamRAM.Event w)) := List.replicate k (tick w) ++ fs

private theorem ticks_add {w : ℕ} (j k : ℕ) (fs : List (TeamRAM.Event w)) :
    ticks j (ticks k fs) = ticks (j+k) fs := by simp only [ticks, List.replicate_add, List.append_assoc]

private theorem ticks_two {w : ℕ} (i : ℕ) (fs : List (TeamRAM.Event w)) :
    ticks (2*(i+1)+1) fs = tick w :: tick w :: ticks (2*i+1) fs := by
  rw [show 2*(i+1)+1 = (2*i+1)+1+1 by omega]
  simp only [ticks, List.replicate_succ, List.cons_append]

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem reject_false {s m es t mt} (r : Runs pub mac .reject s m es t mt) : False := by
  cases r with | atom h _ _ => cases h

private theorem ifEq_iff {x y : Reg} {a b : Code} {s m es t mt} :
    Runs pub mac (.ifEq x y a b) s m es t mt ↔ ∃ gs, es = tick w :: gs ∧
      Runs pub mac (if s x = s y then a else b) s m gs t mt := by
  constructor
  · intro h
    cases h with
    | atom h _ _ => cases h
    | ifEq h => exact ⟨_, rfl, h⟩
  · rintro ⟨_,rfl,h⟩
    exact .ifEq h

private theorem seq_tick_iff {a b : Code} {s m u es t mt} (det : a.deterministic = true)
    (head : Runs pub mac a s m [tick w] u m) :
    Runs pub mac (.seq a b) s m es t mt ↔ ∃ gs, es = tick w :: gs ∧ Runs pub mac b u m gs t mt := by
  constructor
  · intro h
    obtain ⟨v,mv,fs,gs,he,hf,hg⟩ := Runs.seq_iff.mp h
    obtain ⟨rfl,rfl,rfl⟩ := hf.unique_of_deterministic det head
    exact ⟨gs, he, hg⟩
  · rintro ⟨_,rfl,h⟩
    exact head.seq h

private theorem Indexing.advance_run (idx : Indexing) (s : Bank w) (m : Memory w)
    (one : s 59 = 1) (i : ℕ) :
    Runs pub mac idx.advance (mark s (word w (idx.value i))) m [tick w]
      (mark s (word w (idx.value (i+1)))) m := by
  apply Runs.localStep m (by cases idx <;> rfl)
  cases idx with
  | selector =>
    simp (config := {decide := true}) [Indexing.advance, Indexing.value, Code.atom, BinaryOp.eval,
      mark, Function.update_of_ne, one, Function.update_idem]
  | coordinate =>
    have h : 2^(i+1) = 2^i+2^i := by rw [pow_succ]; omega
    simp [Indexing.advance, Indexing.value, Code.atom, BinaryOp.eval, mark, Function.update_idem, h]

private theorem Indexing.guard_eq (idx : Indexing) (s : Bank w) (i : ℕ) :
    mark s (word w (idx.value i)) idx.key = mark s (word w (idx.value i)) 58 ↔
    s idx.key = word w (idx.value i) := by
  cases idx <;> simp (config := {decide := true}) [mark, Indexing.key, Function.update_of_ne]

private theorem Indexing.value_inj (idx : Indexing) {i j : ℕ}
    (hi : idx.value i < 2^w) (hj : idx.value j < 2^w)
    (h : word w (idx.value i) = word w (idx.value j)) : i = j := by
  have he := congrArg Fin.val h
  rw [word_val _ _ hi, word_val _ _ hj] at he
  cases idx with
  | selector => exact he
  | coordinate => exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) he

private theorem Indexing.scan_iff (idx : Indexing) (s : Bank w) (m : Memory w) (one : s 59 = 1)
    (off k : ℕ) (branch : Fin k → Code) (fit : ∀ j : Fin k, idx.value (off+j.val) < 2^w)
    {es t mt} : Runs pub mac (scan idx.key idx.advance branch) (mark s (word w (idx.value off))) m es t mt ↔
      ∃ j : Fin k, s idx.key = word w (idx.value (off+j.val)) ∧ ∃ fs,
        es = ticks (2*j.val+1) fs ∧ Runs pub mac (branch j) (mark s (word w (idx.value (off+j.val)))) m fs t mt := by
  induction k generalizing off es with
  | zero =>
    exact ⟨fun h => (reject_false h).elim, fun ⟨j,_⟩ => j.elim0⟩
  | succ k ih =>
    have add_succ (j : Fin k) : (off+1)+j.val = off+j.succ.val := by simp only [Fin.val_succ]; omega
    have fit' (j : Fin k) : idx.value ((off+1)+j.val) < 2^w := by
      rw [add_succ]; exact fit j.succ
    have tail (gs : List (TeamRAM.Event w)) := ih (off+1) (branch ∘ Fin.succ) fit' (es := gs)
    have heq := idx.guard_eq s off
    rw [scan, ifEq_iff]
    constructor
    · rintro ⟨gs,rfl,run⟩
      by_cases he : s idx.key = word w (idx.value off)
      · rw [ite_eq_left (heq.mpr he)] at run
        exact ⟨0, by simpa using he, gs, rfl, by simpa using run⟩
      · rw [ite_eq_right (fun h => he (heq.mp h))] at run
        obtain ⟨hs,rfl,hr⟩ := (seq_tick_iff (by cases idx <;> rfl) (idx.advance_run s m one off)).mp run
        obtain ⟨j,hj,fs,hes,hf⟩ := (tail _).mp hr
        refine ⟨j.succ, by simpa only [add_succ] using hj, fs, ?_, ?_⟩
        · rw [Fin.val_succ, ticks_two, hes]
        · simpa only [Function.comp_apply, add_succ] using hf
    · rintro ⟨j,hj,fs,rfl,hf⟩
      cases j using Fin.cases with
      | zero =>
        have he : s idx.key = word w (idx.value off) := by simpa using hj
        refine ⟨fs, rfl, ?_⟩
        rw [ite_eq_left (heq.mpr he)]
        simpa using hf
      | succ j =>
        have he : s idx.key ≠ word w (idx.value off) := by
          intro h0
          have hv := idx.value_inj (i := off+0) (j := off+j.succ.val) (fit 0) (fit j.succ) (h0.symm.trans hj)
          simp at hv
        refine ⟨tick w :: ticks (2*j.val+1) fs, ticks_two j.val fs, ?_⟩
        rw [ite_eq_right (fun h => he (heq.mp h))]
        apply (seq_tick_iff (by cases idx <;> rfl) (idx.advance_run s m one off)).mpr
        refine ⟨_,rfl,(tail _).mpr ⟨j, ?_, fs, rfl, ?_⟩⟩
        · simpa only [add_succ] using hj
        · simpa only [Function.comp_apply, add_succ] using hf

private theorem Indexing.lookup_iff (idx : Indexing) {k : ℕ} (branch : Fin k → Code)
    (s : Bank w) (m : Memory w) (one : s 59 = 1) (fit : ∀ j : Fin k, idx.value j.val < 2^w)
    {es t mt} : Runs pub mac (idx.lookup branch) s m es t mt ↔
      ∃ j : Fin k, s idx.key = word w (idx.value j.val) ∧ ∃ fs,
        es = ticks (2*j.val+2) fs ∧ Runs pub mac (branch j) (mark s (word w (idx.value j.val))) m fs t mt := by
  have init : Runs pub mac (.constant 58 idx.initial) s m [tick w] (mark s (word w (idx.value 0))) m :=
    Runs.localStep m rfl (by cases idx <;> rfl)
  have tail (gs : List (TeamRAM.Event w)) :=
    idx.scan_iff (pub := pub) (mac := mac) s m one 0 k branch (by simpa using fit) (es := gs) (t := t) (mt := mt)
  simp only [Nat.zero_add] at tail
  rw [lookup, seq_tick_iff rfl init]
  constructor
  · rintro ⟨gs,rfl,h⟩
    obtain ⟨j,hj,fs,rfl,hf⟩ := (tail gs).mp h
    exact ⟨j,hj,fs,rfl,hf⟩
  · rintro ⟨j,hj,fs,rfl,hf⟩
    exact ⟨_, rfl, (tail _).mpr ⟨j,hj,fs,rfl,hf⟩⟩

private theorem owner_iff (branch : Bool → Code) (s : Bank w) (m : Memory w)
    (one : s 59 = 1) (hne : (1 : Word w) ≠ 0) {es t mt} :
    Runs pub mac (ownerCode branch) s m es t mt ↔ ∃ b : Bool, s 45 = wordBit w b ∧ ∃ fs,
      es = ticks (2+b.toNat) fs ∧ Runs pub mac (branch b) (mark s 0) m fs t mt := by
  have init : Runs pub mac (.constant 58 0) s m [tick w] (mark s 0) m := Runs.localStep m rfl rfl
  have h0 : mark s 0 45 = mark s 0 58 ↔ s 45 = 0 := by simp (config := {decide := true}) [mark,Function.update]
  have h1 : mark s 0 45 = mark s 0 59 ↔ s 45 = 1 := by simp (config := {decide := true}) [mark,Function.update,one]
  rw [ownerCode, seq_tick_iff rfl init]
  constructor
  · rintro ⟨gs,rfl,r⟩
    obtain ⟨hs,rfl,guard⟩ := ifEq_iff.mp r
    by_cases hz : s 45 = 0
    · rw [ite_eq_left (h0.mpr hz)] at guard
      exact ⟨false,hz,hs,rfl,guard⟩
    · rw [ite_eq_right (fun h => hz (h0.mp h))] at guard
      obtain ⟨fs,rfl,test⟩ := ifEq_iff.mp guard
      by_cases hu : s 45 = 1
      · rw [ite_eq_left (h1.mpr hu)] at test
        exact ⟨true,hu,fs,rfl,test⟩
      · rw [ite_eq_right (fun h => hu (h1.mp h))] at test
        exact (reject_false test).elim
  · rintro ⟨b,hb,fs,rfl,hf⟩
    cases b with
    | false =>
      refine ⟨_, rfl, ifEq_iff.mpr ⟨fs,rfl,?_⟩⟩
      rwa [ite_eq_left (h0.mpr hb)]
    | true =>
      have hu : s 45 = 1 := hb
      have hz : s 45 ≠ 0 := hu.symm ▸ hne
      refine ⟨_,rfl,ifEq_iff.mpr ⟨_,rfl,?_⟩⟩
      rw [ite_eq_right (fun h => hz (h0.mp h))]
      refine ifEq_iff.mpr ⟨fs,rfl,?_⟩
      rwa [ite_eq_left (h1.mpr hu)]

/-- Exact number of ordinary positive ticks before the branch, including all
failed candidates and the valid owner test. -/
def dispatchTicks {count a : ℕ} (k : Fin count) (i : Fin a) (owner : Bool) : ℕ :=
  2*k.val + 2*i.val + 6 + owner.toNat

/-- Linear dispatch cost in the two finite table dimensions. -/
theorem dispatchTicks_le {count a : ℕ} (k : Fin count) (i : Fin a) (owner : Bool) :
    dispatchTicks k i owner ≤ 2*(count+a)+3 := by
  have hk := k.isLt
  have hi := i.isLt
  have hb := owner.toNat_le
  unfold dispatchTicks
  omega

/-- Complete forward and inverse execution of the dispatcher. The prefix is
probe-free and contains no choices. At the branch entry register 58 contains
zero, all other registers retain their values, and the memory is unchanged. -/
theorem dispatch_iff {count a : ℕ} (branch : Fin count → Fin a → Bool → Code) (s : Bank w) (m : Memory w)
    (one : s 59 = 1) (fit : max count (2^a) < 2^w) {es t mt} :
    Runs pub mac (dispatch branch) s m es t mt ↔ ∃ k : Fin count, ∃ i : Fin a, ∃ owner : Bool,
      s 43 = word w k.val ∧ s 44 = word w (2^i.val) ∧ s 45 = wordBit w owner ∧
      ∃ fs, es = List.replicate (dispatchTicks k i owner) (tick w) ++ fs ∧
        Runs pub mac (branch k i owner) (Function.update s (58 : Reg) 0) m fs t mt := by
  let byCoord (k : Fin count) := Indexing.coordinate.lookup fun i => ownerCode (branch k i)
  let bankK (k : Fin count) := mark s (word w k.val)
  let bankI (i : Fin a) := mark s (word w (2^i.val))
  have fitsK (k : Fin count) : Indexing.selector.value k.val < 2^w :=
    k.isLt.trans ((le_max_left ..).trans_lt fit)
  have fitsI (i : Fin a) : Indexing.coordinate.value i.val < 2^w :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) i.isLt.le).trans_lt ((le_max_right ..).trans_lt fit)
  have keyLookup := Indexing.selector.lookup_iff (pub := pub) (mac := mac) byCoord s m one fitsK (es := es) (t := t) (mt := mt)
  change Runs pub mac (Indexing.selector.lookup byCoord) s m es t mt ↔ _
  rw [keyLookup]
  have coords (k : Fin count) (gs : List (TeamRAM.Event w)) :
      Runs pub mac (byCoord k) (bankK k) m gs t mt ↔
      ∃ i : Fin a, s 44 = word w (2^i.val) ∧ ∃ hs, gs = ticks (2*i.val+2) hs ∧
        Runs pub mac (ownerCode (branch k i)) (bankI i) m hs t mt := by
    simpa (config := {decide := true}) only [Indexing.key, Indexing.value, byCoord, bankK, bankI,
      mark, Function.update_of_ne (show (44 : Reg) ≠ 58 by decide), Function.update_idem] using
      (Indexing.coordinate.lookup_iff (fun i => ownerCode (branch k i)) (bankK k) m
        (by simpa (config := {decide := true}) [bankK, mark, Function.update] using one) fitsI (es := gs) (t := t) (mt := mt) (pub := pub) (mac := mac))
  have hne : (1 : Word w) ≠ 0 := by
    have hfit : 1 < 2^w := (Nat.one_le_pow a 2 (by decide)).trans_lt ((le_max_right ..).trans_lt fit)
    intro he
    have hz : (word w 1).val = (word w 0).val := congrArg Fin.val he
    rw [word_val _ _ hfit, word_val _ _ (by omega)] at hz
    contradiction
  have owns (k : Fin count) (i : Fin a) (hs : List (TeamRAM.Event w)) :
      Runs pub mac (ownerCode (branch k i)) (bankI i) m hs t mt ↔ ∃ b : Bool, s 45 = wordBit w b ∧
      ∃ fs, hs = ticks (2+b.toNat) fs ∧ Runs pub mac (branch k i b) (mark s 0) m fs t mt := by
    simpa only [bankI, mark, Function.update_of_ne (show (45 : Reg) ≠ 58 by decide), Function.update_idem] using
      (owner_iff (branch k i) (bankI i) m (by simpa (config := {decide := true}) [bankI, mark, Function.update] using one)
        hne (es := hs) (t := t) (mt := mt) (pub := pub) (mac := mac))
  have clock (k : Fin count) (i : Fin a) (b : Bool) (fs : List (TeamRAM.Event w)) :
      ticks (2*k.val+2) (ticks (2*i.val+2) (ticks (2+b.toNat) fs)) = ticks (dispatchTicks k i b) fs := by
    rw [ticks_add, ticks_add, dispatchTicks]
    congr 1
    omega
  constructor
  · rintro ⟨k,hk,gs,rfl,hr⟩
    obtain ⟨i,hi,hs,rfl,hc⟩ := (coords k gs).mp hr
    obtain ⟨b,hb,fs,rfl,hf⟩ := (owns k i hs).mp hc
    exact ⟨k,i,b,hk,hi,hb,fs,clock k i b fs,hf⟩
  · rintro ⟨k,i,b,hk,hi,hb,fs,rfl,hf⟩
    refine ⟨k,hk,_,(clock k i b fs).symm,(coords k _).mpr ⟨i,hi,_,rfl,(owns k i _).mpr ⟨b,hb,fs,rfl,hf⟩⟩⟩

/-- Native layout branches give a fully native dispatch table, even when the number of
selectors and coordinates is a symbolic parameter. -/
theorem dispatch_nativeOnly {count a : ℕ} (branch : Fin count → Fin a → Bool → Code)
    (native : ∀ k i owner, (branch k i owner).nativeOnly = true) : (dispatch branch).nativeOnly = true := by
  have scanNative (key : Reg) (step : Code) (hs : step.nativeOnly = true) (l : ℕ) (f : Fin l → Code)
      (hf : ∀ i, (f i).nativeOnly = true) : (scan key step f).nativeOnly = true := by
    induction l with
    | zero => rfl
    | succ l ih =>
      simp only [scan,Code.nativeOnly,hf,hs,Bool.true_and]
      exact ih _ (fun j => hf j.succ)
  have lookup (idx : Indexing) {l : ℕ} (f : Fin l → Code) (hf : ∀ i, (f i).nativeOnly = true) :
      (idx.lookup f).nativeOnly = true := by
    simp only [Indexing.lookup,Code.nativeOnly,Bool.true_and]
    exact scanNative _ _ (by cases idx <;> rfl) _ f hf
  apply lookup
  intro k
  apply lookup
  intro i
  simp [ownerCode,Code.nativeOnly,native]

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterImage
section
/-! # Exact image of a packet scatter with its two routed input streams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

/-- The actual expected bit and the way it reaches its packet slot. -/
inductive Position
  | selector (bit : Bool) | crossing (bit : Bool) | localBit (bit : Bool) | unused

/-- Routed bits carry no local choice. -/
def Position.digit : Position → Digit
  | .selector _ => .selector | .crossing _ => .crossing | .localBit b => .privateBit b | .unused => .unused

/-- Unused reservations have no specified value and retain their incoming word. -/
def Position.value : Position → Option Bool
  | .selector b | .crossing b | .localBit b => some b | .unused => none

/-- The two routed read cursors and the consecutive destination cursor. -/
structure Cursor where
  /-- Address of the next common selector bit. -/
  selector : ℕ
  /-- Address of the next crossing bit after the selector prefix. -/
  crossing : ℕ
  /-- Address of the next reserved word in this packet or singleton block. -/
  dest : ℕ

/-- Each source advances exactly on positions supplied by its corresponding stream. -/
def Cursor.next (c : Cursor) (p : Position) : Cursor :=
  ⟨match p with | .selector _ => c.selector+1 | _ => c.selector,
   match p with | .crossing _ => c.crossing+1 | _ => c.crossing, c.dest+1⟩

/-- The entry ABI of the per-digit scatter. -/
def Cursor.loaded {w : ℕ} (c : Cursor) (s : Bank w) : Prop :=
  s 36 = word w c.selector ∧ s 37 = word w c.crossing ∧ s 38 = word w c.dest ∧ s 59 = 1

/-- Resident, addressable source and a separated packet-bank destination. -/
def Position.ready {w : ℕ} (p : Position) (src : Set ℕ) (c : Cursor) (m : Memory w) : Prop :=
  c.dest ∉ src ∧ c.dest < 2^w ∧ match p with
    | .selector b => c.selector ∈ src ∧ c.selector < 2^w ∧ m c.selector = wordBit w b
    | .crossing b => c.crossing ∈ src ∧ c.crossing < 2^w ∧ m c.crossing = wordBit w b
    | _ => True

/-- The write at a single reserved packet position. -/
def Position.write {w : ℕ} (p : Position) (dst : ℕ) (m : Memory w) : Memory w :=
  match p.value with | some b => Function.update m dst (wordBit w b) | none => m

private theorem ready_congr {w : ℕ} {src : Set ℕ} {c : Cursor} {p : Position} {m m' : Memory w}
    (h : ∀ x ∈ src, m' x = m x) (hp : p.ready src c m) : p.ready src c m' := by
  cases p with
  | selector b | crossing b =>
    obtain ⟨d,e,f,g,i⟩ := hp
    exact ⟨d,e,f,g,(h _ f).trans i⟩
  | localBit _ | unused => exact hp

private theorem writes_outside {w : ℕ} (p : Position) (m : Memory w) {dst x : ℕ} (h : x ≠ dst) :
    p.write dst m x = m x := by
  cases p <;> simp [Position.write,Position.value,Function.update_of_ne h]

/-- Exact word, cursor and register effects of one instruction group. -/
theorem digit_image {w : ℕ} (p : Position) (src : Set ℕ) (c : Cursor) (s : Bank w) (m : Memory w)
    (hc : c.loaded s) (hp : p.ready src c m) :
    let e := p.digit.step s m
    (c.next p).loaded e.bank ∧ e.mem = p.write c.dest m ∧
      ∀ j : Reg, j ∉ ([36,37,38,60] : List Reg) → e.bank j = s j := by
  obtain ⟨h36,h37,h38,h59⟩ := hc
  obtain ⟨_,hd,hr⟩ := hp
  have succWord (a : ℕ) : word w a + 1 = word w (a+1) := (word_add w a 1).symm
  cases p with
  | selector b | crossing b =>
    obtain ⟨_,ha,hb⟩ := hr
    simp (config := {decide := true}) [Position.digit,Digit.step,Digit.mode,Mode.code,copyDigit,
      Code.block,effect,Cursor.next,Cursor.loaded,Position.write,Position.value,
      BinaryOp.eval,Function.update,h36,h37,h38,h59,succWord,-word_add,word_val _ _ hd,
      word_val _ _ ha,hb]
    intro j h36' h37' h38' h60'
    simp [h36',h37',h38',h60']
  | localBit b =>
    cases b <;>
      simp (config := {decide := true}) [Position.digit,Digit.step,Digit.mode,Mode.code,writeLocal,
        Code.block,effect,Cursor.next,Cursor.loaded,Position.write,Position.value,wordBit,
        BinaryOp.eval,Function.update,h36,h37,h38,h59,succWord,-word_add,word_val _ _ hd] <;>
      intro j h36' h37' h38' h60' <;> simp [h38',h60']
  | unused =>
    simp (config := {decide := true}) [Position.digit,Digit.step,Digit.mode,Mode.code,effect,
      Cursor.next,Cursor.loaded,Position.write,Position.value,BinaryOp.eval,Function.update,
      h36,h37,h38,h59,succWord,-word_add]
    intro j h36' h37' h38' h60'
    simp [h38']

/-- Prescribed routed words and separation for every position in chronological order. -/
def Prepared {w : ℕ} (src : Set ℕ) : List Position → Cursor → Memory w → Prop
  | [],_,_ => True
  | p::ps,c,m => p.ready src c m ∧ Prepared src ps (c.next p) m

/-- A prepared scatter depends only on the contents of its routed source addresses. -/
theorem prepared_congr {w : ℕ} {src : Set ℕ} (ps : List Position) (c : Cursor)
    (m m' : Memory w) (h : ∀ x ∈ src, m' x = m x) (hp : Prepared src ps c m) : Prepared src ps c m' := by
  induction ps generalizing c with
  | nil => trivial
  | cons p ps ih => exact ⟨ready_congr h hp.1, ih _ hp.2⟩

/-- Mathematical writes to the destination bank in native order. -/
def image {w : ℕ} : List Position → ℕ → Memory w → Memory w
  | [],_,m => m
  | p::ps,dst,m => image ps (dst+1) (p.write dst m)

/-- Final routed cursor values after the listed positions. -/
def advance : List Position → Cursor → Cursor
  | [],c => c
  | p::ps,c => advance ps (c.next p)

/-- The entire returned packet bank is the mathematical image; all scratch-free registers
retain their values for the surrounding owned-row scan. -/
theorem result_image {w : ℕ} (src : Set ℕ) (ps : List Position) (c : Cursor) (s : Bank w)
    (m : Memory w) (hc : c.loaded s) (hp : Prepared src ps c m) :
    let e := result (ps.map Position.digit) s m
    (advance ps c).loaded e.bank ∧ e.mem = image ps c.dest m ∧
      ∀ j : Reg, j ∉ ([36,37,38,60] : List Reg) → e.bank j = s j := by
  induction ps generalizing c s m with
  | nil => exact ⟨hc,rfl,fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨hc',hm,hr⟩ := digit_image p src c s m hc hp.1
    have same (x : ℕ) (hx : x ∈ src) : (p.digit.step s m).mem x = m x := by
      rw [hm]
      exact writes_outside p m (by intro h; exact hp.1.1 (h ▸ hx))
    obtain ⟨endc,endm,endr⟩ := ih _ _ _ hc' (prepared_congr ps _ _ _ same hp.2)
    exact ⟨endc,by simpa only [List.map_cons,result,image,Cursor.next,hm] using endm,
      fun j hj => (endr j hj).trans (hr j hj)⟩

/-- An address outside the packet reservation retains its original contents. -/
theorem image_outside {w : ℕ} (ps : List Position) (dst : ℕ) (m : Memory w) {a : ℕ}
    (ha : a < dst ∨ dst+ps.length ≤ a) : image ps dst m a = m a := by
  induction ps generalizing dst m with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.length_cons] at ha
    exact (ih (dst+1) _ (by omega)).trans (writes_outside p m (by omega))

/-- The image of a prepared scatter leaves every word of the routed source region in place. -/
theorem Prepared.image_source {w : ℕ} {src : Set ℕ} {ps : List Position} {c : Cursor} {m : Memory w}
    (hp : Prepared src ps c m) {a : ℕ} (ha : a ∈ src) : image ps c.dest m a = m a := by
  induction ps generalizing c m with
  | nil => rfl
  | cons p ps ih =>
    have kept (j : ℕ) (hj : j ∈ src) : p.write c.dest m j = m j :=
      writes_outside p m (by intro eqn; exact hp.1.1 (eqn ▸ hj))
    have ready := prepared_congr ps (c.next p) m (p.write c.dest m) kept hp.2
    exact (ih (c := c.next p) ready).trans (kept a ha)

/-- Split a single prepared sequence at its prefix, taking the actual prefix writes and cursor
advances into account in the preparation of the remaining positions. -/
theorem Prepared.split {w : ℕ} {src : Set ℕ} {ps qs : List Position} {c : Cursor} {m : Memory w}
    (hp : Prepared src (ps ++ qs) c m) :
    Prepared src ps c m ∧ Prepared src qs (advance ps c) (image ps c.dest m) := by
  have orig : Prepared src ps c m ∧ Prepared src qs (advance ps c) m := by
    induction ps generalizing c with
    | nil => exact ⟨trivial,hp⟩
    | cons p ps ih =>
      obtain ⟨pre,tail⟩ := ih (c := c.next p) hp.2
      exact ⟨⟨hp.1,pre⟩,tail⟩
  exact ⟨orig.1,prepared_congr qs _ _ _ (fun _ ha => orig.1.image_source ha) orig.2⟩

/-- Every used slot contains its prescribed bit at its native word address. -/
theorem image_at {w : ℕ} (ps : List Position) (dst : ℕ) (m : Memory w) (k : Fin ps.length)
    {b : Bool} (hb : ps[k].value = some b) : image ps dst m (dst+k.val) = wordBit w b := by
  induction ps generalizing dst m with
  | nil => exact Fin.elim0 k
  | cons p ps ih =>
    refine Fin.cases ?_ (fun j => ?_) k hb
    · intro h
      have e : p.value = some b := h
      rw [image,image_outside _ _ _ (Or.inl (by simp)),Position.write,e]
      simp
    · intro h
      have e := ih (dst+1) (p.write dst m) j h
      simpa [image,Nat.add_assoc,Nat.add_comm 1] using e

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterSingletonLoop
section
/-! # Native singleton scatter over a runtime-sized interval

The loop issues one shared word copy or one binary local choice per physical
bit. Its output memory agrees with the per-position scatter model even though
the instruction table is independent of the length in the register.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Actual guard and ordinary instruction events of the counted native scatter. -/
def walkTrace : List Digit → Bank w → Memory w → List (TeamRAM.Event w)
  | [],_,_ => [tick w]
  | d::ds,r,m => tick w :: ((d.step r m).trace ++ walkTrace ds (d.step r m).bank (d.step r m).mem)

private theorem step_cursors (d : Digit) (r : Bank w) (m : Memory w) (one : r 59 = 1) :
    let t := (d.step r m).bank
    t 59 = 1 ∧ t 57 = r 57 ∧ t 38 = r 38 + 1 := by
  cases d with
  | privateBit b =>
    cases b <;> simp (config := {decide := true}) [Digit.step,Digit.mode,Mode.code,writeLocal,
      Code.block,effect,BinaryOp.eval,Function.update,one]
  | _ =>
    simp (config := {decide := true}) [Digit.step,Digit.mode,Mode.code,copyDigit,
      Code.block,effect,BinaryOp.eval,Function.update,one]

/-- At the physical cursor and end sentinel, all returning runs are precisely the
listed realizations of the fixed bit source, in the original wire order. -/
theorem walk_iff (mode : Mode) (len start : ℕ) (r : Bank w) (m : Memory w)
    (one : r 59 = 1) (cur : r 38 = word w start) (stop : r 57 = word w (start+len))
    (fits : start+len < 2^w) {es t mt} :
    Runs pub mac (.whileLt 38 57 mode.code) r m es t mt ↔
      ∃ ds, ds.map Digit.mode = List.replicate len mode ∧
        es = walkTrace ds r m ∧ t = (result ds r m).bank ∧ mt = (result ds r m).mem := by
  induction len generalizing start r m es t mt with
  | zero =>
    have ends : r 38 = r 57 := by simp [stop,cur]
    constructor
    · intro h
      cases h with
      | atom ha _ _ => cases ha
      | whileDone => exact ⟨[],rfl,rfl,rfl,rfl⟩
      | whileStep h _ _ => exact False.elim (h.ne ends)
    · rintro ⟨ds,hd,rfl,rfl,rfl⟩
      have eq : ds = [] := by simpa using hd
      subst ds
      exact .whileDone (by rw [ends]; exact lt_irrefl _)
  | succ len ih =>
    have guard : r 38 < r 57 := by
      change (r 38).val < (r 57).val
      rw [cur,stop,word_val _ _ (by omega),word_val _ _ fits]
      omega
    have succInput (d : Digit) :
        let next := (d.step r m).bank
        next 59 = 1 ∧ next 38 = word w (start+1) ∧ next 57 = word w (start+1+len) := by
      obtain ⟨o,e,v⟩ := step_cursors d r m one
      exact ⟨o,by rw [v,cur,word_add,word_one],by rw [e,stop]; congr 1; omega⟩
    constructor
    · intro h
      cases h with
      | atom ha _ _ => cases ha
      | whileDone hg => contradiction
      | whileStep _ first tail =>
        obtain ⟨d,hd,rfl,rfl,rfl⟩ := step_inv first
        obtain ⟨o,c,e⟩ := succInput d
        obtain ⟨ds,hds,rfl,rfl,rfl⟩ := (ih (start+1) _ _ o c e (by omega)).mp tail
        exact ⟨d::ds,by simp [hd,hds,List.replicate_succ],rfl,rfl,rfl⟩
    · rintro ⟨ds,hd,rfl,rfl,rfl⟩
      cases ds with
      | nil => simp [List.replicate_succ] at hd
      | cons d ds =>
        obtain ⟨hm,hds⟩ := List.cons.inj (show d.mode::ds.map Digit.mode = mode::List.replicate len mode by
          simpa [List.replicate_succ] using hd)
        obtain ⟨o,c,e⟩ := succInput d
        exact .whileStep guard (hm ▸ step_run _ _ d r m)
          ((ih (start+1) _ _ o c e (by omega)).mpr ⟨ds,hds,rfl,rfl,rfl⟩)

/-- The only choices are local singleton bits, each made at a positive-sign step. -/
theorem walk_cost (ds : List Digit) (r : Bank w) (m : Memory w) :
    let es := walkTrace ds r m
    TraceOK es (ds.flatMap Digit.choices) es.length ∧ traceCost es ≤ 5*ds.length+1 := by
  induction ds generalizing r m with
  | nil => simp [walkTrace,TraceOK,tick,traceCost,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]
  | cons d ds ih =>
    obtain ⟨step,hs,hcost⟩ := d.trace_spec r m
    obtain ⟨rest,hr⟩ := ih (d.step r m).bank (d.step r m).mem
    refine ⟨by simpa [walkTrace] using (step.append rest).cons_tick,?_⟩
    change 1+traceCost ((d.step r m).trace++_) ≤ _
    simp only [traceCost,VPVNP.RAMBuckets.cost_append,List.length_cons]
    change 1+(traceCost (d.step r m).trace+traceCost (walkTrace ds _ _)) ≤ _
    omega

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterRawFrame
section
/-! # Write confinement for arbitrary routed machine words

The byte ISA copies the raw source word, whatever its value. Every position
advances the destination by exactly one word, and no store can modify an
address outside the consecutive destination rectangle. This fact applies to
returning malformed declarations before decoding their crossing payload.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

variable {w : ℕ}

private theorem raw_step (d : Digit) (r : Bank w) (m : Memory w) (base : ℕ)
    (one : r 59 = 1) (address : r 38 = word w base) (room : base < 2^w) :
    let e := d.step r m
    e.bank 38 = word w (base+1) ∧ (∀ j : Reg, j ∉ ([36,37,38,60] : List Reg) → e.bank j = r j) ∧
      (∀ x, x ≠ base → e.mem x = m x) ∧ (d.mode ≠ .selector → e.bank 36 = r 36) := by
  have inc : word w base+1 = word w (base+1) := (word_add w base 1).symm
  cases d with
  | privateBit bit =>
    cases bit <;> simp (config := {decide := true}) [Digit.step,Digit.mode,Mode.code,writeLocal,
      Code.block,effect,BinaryOp.eval,Function.update,one,address,inc,-word_add,word_val _ _ room] <;>
      constructor <;> first | (intro j h36 h37 h38 h60; simp_all) | (intro x hx eqn; exact (hx eqn).elim)
  | selector | crossing | unused =>
    simp (config := {decide := true}) [Digit.step,Digit.mode,Mode.code,copyDigit,
      Code.block,effect,BinaryOp.eval,Function.update,one,address,inc,-word_add,word_val _ _ room]
    first | (constructor <;> first | (intro j h36 h37 h38 h60; simp_all) | (intro x hx eqn; exact (hx eqn).elim))
            | (intro j h36 h37 h38 h60; simp_all)

/-- Exact destination and memory confinement of any realized native digit sequence.
Only selector digits can move the selector cursor. No premise constrains the
crossing cursor, the copied words, or the values of private choices. -/
theorem result_frame (ds : List Digit) (r : Bank w) (m : Memory w) (base : ℕ)
    (one : r 59 = 1) (address : r 38 = word w base) (room : base+ds.length ≤ 2^w) :
    let e := result ds r m
    e.bank 38 = word w (base+ds.length) ∧
      (∀ j : Reg, j ∉ ([36,37,38,60] : List Reg) → e.bank j = r j) ∧
      (∀ x, x < base ∨ base+ds.length ≤ x → e.mem x = m x) ∧
      (Mode.selector ∉ ds.map Digit.mode → e.bank 36 = r 36) := by
  induction ds generalizing base r m with
  | nil => exact ⟨address,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  | cons d ds ih =>
    simp only [List.length_cons] at room ⊢
    obtain ⟨ptr,keep,away,sel⟩ := raw_step d r m base one address (by omega)
    obtain ⟨ptr',keep',away',sel'⟩ := ih (d.step r m).bank (d.step r m).mem (base+1)
      ((keep 59 (by decide)).trans one) ptr (by omega)
    refine ⟨by simpa only [result,Nat.add_right_comm,Nat.add_assoc,Nat.add_comm 1] using ptr',
      fun j hj => (keep' j hj).trans (keep j hj),fun j hj => (away' j (by omega)).trans (away j (by omega)),?_⟩
    intro no
    simp only [List.map_cons,List.mem_cons,not_or] at no
    exact (sel' no.2).trans (sel (Ne.symm no.1))

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMRecords
section
/-!
# Sparse subtotal records emitted for a private cell

One native record is needed per weighted unary occurrence and per fixed gadget position.
The private cell's own checker accounts for every scalar occurrence, including zero entries,
before reporting the counts of the fixed positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open Diagonal.CellEntries DiagonalTallyScatter

variable {h u : ℕ}

/-- Emit each unary occurrence's two public words, including a zero increment for
a false use bit. Ordinary tests and private scalar reads emit no unary record. -/
def unaryRecord : Leaf (Fin h) (Fin u) → Option (ℕ × ℕ)
  | .power i j b => some (i.val, if b then 2^j else 0)
  | _ => none

/-- A private cell reports the total number of selections of each fixed gadget entry. -/
def gadgetRecords (h : ℕ) (counts : Fin u → ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun g => (h+g.val, counts g)

/-- Actual sparse stream for a cell with a private assignment and checked counts. -/
noncomputable def cellRecords (ls : List (Leaf (Fin h) (Fin u))) : List (ℕ × ℕ) :=
  ls.filterMap unaryRecord ++ gadgetRecords h (scalarCounts ls)

private theorem increment_append (base a : ℕ) (xs ys : List (ℕ × ℕ)) :
    incrementAt base a (xs++ys) = incrementAt base a xs + incrementAt base a ys := by
  induction xs with
  | nil => simp [incrementAt]
  | cons x xs ih => simp [incrementAt,ih,Nat.add_assoc]

private theorem increment_gadget (base a offset : ℕ) (c : Fin u → ℕ) :
    incrementAt base a (gadgetRecords offset c) =
      ∑ g, if base+(offset+g.val) = a then c g else 0 := by
  induction u generalizing offset with
  | zero => simp [gadgetRecords,incrementAt]
  | succ u ih =>
    rw [Fin.sum_univ_succ]
    unfold gadgetRecords
    rw [List.ofFn_succ,incrementAt]
    have htail :
        (List.ofFn (fun g : Fin u => (offset+(g.succ).val,c g.succ))) =
          gadgetRecords (offset+1) (fun g => c g.succ) := by
      simp [gadgetRecords,Fin.val_succ,Nat.add_comm,Nat.add_left_comm]
    rw [htail,ih]
    simp [Fin.val_succ,Nat.add_comm,Nat.add_left_comm]

private theorem increment_unary (ls : List (Leaf (Fin h) (Fin u))) (base : ℕ) (i : Fin h) :
    incrementAt base (base+i.val) (ls.filterMap unaryRecord) = powerCounts ls i := by
  classical
  induction ls with
  | nil => simp [incrementAt,powerCounts]
  | cons l ls ih =>
    cases l with
    | check b | scalar b =>
      simpa [unaryRecord,powerCounts,List.filterMap_cons,Leaf.powerEvent] using ih
    | power p j b =>
      cases b <;> by_cases he : p = i <;>
        simp_all [unaryRecord,powerCounts,List.filterMap_cons,Leaf.powerEvent,
          Finsupp.single_apply,incrementAt,Fin.ext_iff]

private theorem increment_unary_outside (ls : List (Leaf (Fin h) (Fin u))) (base a : ℕ) (ha : h ≤ a) :
    incrementAt base (base+a) (ls.filterMap unaryRecord) = 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    cases l with
    | check b | scalar b => simpa [List.filterMap_cons,unaryRecord] using ih
    | power p j b =>
      have he : p.val ≠ a := by omega
      simp [unaryRecord,incrementAt,he,ih]

/-- The external sparse update accumulates precisely the private assignment's
selected binary powers for this parameter. -/
theorem cellRecords_parameter (ls : List (Leaf (Fin h) (Fin u))) (base : ℕ) (p : Fin h) :
    incrementAt base (base+p.val) (cellRecords ls) = powerCounts ls p := by
  classical
  rw [cellRecords,increment_append,increment_unary,increment_gadget]
  have hz (g : Fin u) : h+g.val ≠ p.val := by omega
  simp [hz]

/-- The external update adds the private checker's count for a particular table
position, regardless of the scalar stored in that position. -/
theorem cellRecords_gadget (ls : List (Leaf (Fin h) (Fin u))) (base : ℕ) (g : Fin u) :
    incrementAt base (base+(h+g.val)) (cellRecords ls) = scalarCounts ls g := by
  classical
  rw [cellRecords,increment_append,increment_unary_outside ls base _ (by omega),zero_add,
    increment_gadget]
  simp [← Fin.ext_iff]

/-- Reading a cell's summaries requires one external update per weighted occurrence
and one per fixed gadget position. -/
theorem cellRecords_length (ls : List (Leaf (Fin h) (Fin u))) :
    (cellRecords ls).length = (ls.filterMap unaryRecord).length+u := by
  simp [cellRecords,gadgetRecords]

/-- Several cells with the same owner contribute additively even when their
record coordinates coincide. -/
theorem increment_flatMap {α : Type*} (base a : ℕ) (xs : List α) (records : α → List (ℕ × ℕ)) :
    incrementAt base a (xs.flatMap records) =
      (xs.map fun x => incrementAt base a (records x)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [increment_append,ih]

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyBits
section
/-! # Native little-endian packing of broadcast subtotal bits

Registers 50 through 53 contain the first bit address, word count, bits per
word, and first destination address. Register 63 contains one. The fragment
consumes consecutive one-word bits, advances both cursors, and verifies the
encoding and machine width on the actual instruction path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits
open scoped Fin.CommRing

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK effect effect_runs)

/-- Consume one Boolean digit and advance its address, power of two, and position. -/
def digitUpdate : Code := .block [.binary .mul 60 59 57, .binary .add 56 56 60,
  .binary .add 57 57 57, .binary .add 50 50 63, .binary .add 55 55 63]

/-- Read and reject a nonbinary digit before arithmetic uses it. -/
def bitBody : Code := .seq (.load 59 50) (.ifLt 63 59 .reject digitUpdate)

/-- Start a subtotal with zero bits, accumulator zero, and place value one. -/
def startWord : Code := .block [.constant 55 0, .constant 56 0, .copy 57 63]

/-- Store the packed word and advance the destination and completed-word counter. -/
def finishWord : Code := .block [.store 53 56, .binary .add 53 53 63, .binary .add 54 54 63]

/-- Pack one word from its low bit upwards. -/
def wordBody : Code := .seq startWord (.seq (.whileLt 55 52 bitBody) finishWord)

/-- For positive width test the highest requested place value. Shifting beyond the
physical word width gives zero, which rejects. Zero requested bits always fit. -/
def widthGuard : Code := .seq (.constant 60 0) (.ifEq 52 60 .nop
  (.seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61)
    (.ifEq 61 60 .reject .nop))))

/-- Validate the width and pack every claimed subtotal. -/
def pack : Code := .seq widthGuard (.seq (.constant 54 0) (.whileLt 54 51 wordBody))

/-- Bits laid out consecutively in the physical input memory, one full word each. -/
def BitsAt {w : ℕ} (m : Memory w) : ℕ → List Bool → Prop
  | _, [] => True
  | p, b :: bs => (m p).val = b.toNat ∧ BitsAt m (p+1) bs

/-- Register bank agreement outside a finite list of destinations. -/
def Preserves {w : ℕ} (d : List Reg) (s t : Bank w) : Prop := ∀ i ∉ d, t i = s i

/-- Word registers touched by the digit loop. -/
def digitScratch : List Reg := [50,55,56,57,59,60]

/-- Word registers touched by the complete packing fragment. -/
def scratch : List Reg := [50,53,54,55,56,57,59,60,61]

/-- Untouched registers are preserved across a sequence of instructions. -/
theorem Preserves.trans {w : ℕ} {d : List Reg} {s t z : Bank w}
    (h : Preserves d s t) (h' : Preserves d t z) : Preserves d s z :=
  fun i hi => (h' i hi).trans (h i hi)

private theorem word_eq {w a : ℕ} (x : Word w) (h : x.val = a) : x = word w a := by
  rw [← h]
  exact Fin.ext (word_val w _ x.isLt).symm

/-- One legal bit consumes seven native ticks. Arithmetic takes place in words,
so the last doubling may wrap without altering the accumulated result. -/
theorem bitBody_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) (hone : (s 63).val = 1)
    (hb : (m (s 50).val).val = b.toNat) :
    ∃ es t, Runs pub mac bitBody s m es t m ∧ TraceOK es [] 7 ∧ Preserves digitScratch s t ∧
      t 50 = s 50+1 ∧ t 55 = s 55+1 ∧ t 56 = s 56 + word w b.toNat * s 57 ∧ t 57 = s 57+s 57 := by
  let u := Function.update s (59 : Reg) (m (s 50).val)
  let e := effect false u m digitUpdate
  have h63 : s 63 = 1 := word_eq _ hone
  have h59 : m (s 50).val = word w b.toNat := word_eq _ hb
  have hle : ¬ u 63 < u 59 := by
    change ¬ (u 63).val < (u 59).val
    cases b <;> simp [u, hone, hb]
  have update := effect_runs pub mac false u m digitUpdate (by decide)
  have hm : e.mem = m := rfl
  change Runs pub mac digitUpdate u m e.trace e.bank e.mem at update
  rw [hm] at update
  have step := Runs.seq (Runs.load pub mac 59 50 s m)
    (Runs.ifLt (a := .reject) (x := 63) (y := 59) (b := digitUpdate)
      (s := u) (by simpa only [ite_eq_right hle] using update))
  refine ⟨_,e.bank,step,?_,?_,?_⟩
  · simp [e, digitUpdate, Code.block, effect, TraceOK, tick]
  · intro i hi
    simp only [digitScratch,List.mem_cons,not_or] at hi
    simp [e,digitUpdate,Code.block,effect,u,Function.update,hi]
  · simp [e,digitUpdate,Code.block,effect,u,Function.update,BinaryOp.eval,h63,h59]

/-- The digit loop at an arbitrary current position adds the natural value of the
remaining little-endian bits times the current place. It performs no writes. -/
theorem bitLoop_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bs : List Bool) {p j width : ℕ}
    (hp : (s 50).val = p) (hj : (s 55).val = j) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hlen : j+bs.length = width) (hfit : p+bs.length < 2^w) (hbits : BitsAt m p bs) :
    ∃ es t, Runs pub mac (.whileLt 55 52 bitBody) s m es t m ∧ TraceOK es [] (8*bs.length+1) ∧
      Preserves digitScratch s t ∧ (t 50).val = p+bs.length ∧
      t 56 = s 56 + s 57 * word w (VPVNP.TapeWord.value bs) := by
  induction bs generalizing s p j with
  | nil =>
    have heq : s 55 = s 52 := Fin.ext (by simp_all)
    refine ⟨_,s,.whileDone (by simp [heq]),?_,(fun _ _ => rfl),by simpa using hp,?_⟩
    · simp [TraceOK,tick]
    · simp [VPVNP.TapeWord.value]
  | cons b bs ih =>
    obtain ⟨hb,hrest⟩ := hbits
    obtain ⟨es,t,run,htrace,hpres,hp',hj',ha',hv'⟩ := bitBody_runs pub mac s m b hone (hp ▸ hb)
    have hval1 : (1 : Word w).val = 1 := by
      rw [← show s 63 = 1 from word_eq _ hone,hone]
    have hp'' : (t 50).val = p+1 := by
      rw [hp', Fin.val_add_eq_of_add_lt (by simp only [hp,hval1]; simp at hfit; omega), hp,hval1]
    have hj'' : (t 55).val = j+1 := by
      have hbound : width < 2^w := hw ▸ (s 52).isLt
      rw [hj', Fin.val_add_eq_of_add_lt (by simp only [hj,hval1]; simp at hlen; omega),hj,hval1]
    have hguard : s 55 < s 52 := by
      change (s 55).val < (s 52).val
      simp only [List.length_cons] at hlen
      omega
    obtain ⟨fs,z,next,hft,hpZ,hptr,hacc⟩ := ih t hp'' hj'' ((congrArg Fin.val (hpres 52 (by decide))).trans hw)
      ((congrArg Fin.val (hpres 63 (by decide))).trans hone) (by simp at hlen; omega)
      (by simp at hfit; omega) hrest
    refine ⟨_,z,.whileStep hguard run next,?_, hpres.trans hpZ, ?_, ?_⟩
    · have he : 7+(8*bs.length+1)+1 = 8*(b::bs).length+1 := by simp; omega
      simpa only [he, List.nil_append] using (htrace.append hft).cons_tick
    · simp only [List.length_cons]; omega
    · rw [hacc,ha',hv']
      rw [VPVNP.TapeWord.value, DiagonalResidueRAM.word_add,
        show word w (2 * VPVNP.TapeWord.value bs) = word w 2 * word w (VPVNP.TapeWord.value bs) from Fin.ext (Nat.mul_mod ..),
        DiagonalResidueRAM.word_two]
      ring

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyBitsWidth
section
/-! # Native validation of the bit width for a tally broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (TraceOK effect effect_runs)

/-- Width zero takes the short branch. Positive width performs a highest-bit test. -/
def widthTicks (width : ℕ) := if width = 0 then 3 else 6

/-- The physical width test accepts every fitting width, preserving every register
other than the two scratch values used for the high-bit calculation. -/
theorem widthGuard_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hone : (s 63).val = 1) (hfit : (s 52).val ≤ w) :
    ∃ es t, Runs pub mac widthGuard s m es t m ∧ TraceOK es [] (widthTicks (s 52).val) ∧
      Preserves [60,61] s t := by
  let a := Function.update s (60 : Reg) (0 : Word w)
  have init : Runs pub mac (.constant 60 0) s m [tick w] a m := Runs.localStep _ rfl rfl
  by_cases hz : (s 52).val = 0
  · have eq : a 52 = a 60 := by apply Fin.ext; simp [a,hz]
    have tail : Runs pub mac (.ifEq 52 60 .nop (.seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61)
      (.ifEq 61 60 .reject .nop)))) a m [tick w,tick w] a m :=
      .ifEq (by rw [ite_eq_left eq]; exact Runs.localStep _ rfl rfl)
    refine ⟨_,a,.seq init tail,?_,?_⟩
    · simp [TraceOK,tick,widthTicks,hz]
    · intro j hj
      simp at hj
      simp [a,hj]
  · have neq : a 52 ≠ a 60 := fun he => hz (by simpa [a] using congrArg Fin.val he)
    let y := Function.update a (61 : Reg) (a 52-a 63)
    let z := Function.update y (61 : Reg) (BinaryOp.shiftLeft.eval (y 63) (y 61))
    have sub : Runs pub mac (.binary .sub 61 52 63) a m [tick w] y m := Runs.localStep _ rfl rfl
    have shift : Runs pub mac (.binary .shiftLeft 61 63 61) y m [tick w] z m := Runs.localStep _ rfl rfl
    have hle : s 63 ≤ s 52 := by change (s 63).val ≤ (s 52).val; omega
    have sy : (y 61).val = (s 52).val-1 := by simp [y,a,Fin.sub_val_of_le hle,hone]
    have sy63 : (y 63).val = 1 := by simpa [y,a,Function.update] using hone
    have hk : (s 52).val-1 < w := by omega
    have hpow : 2 ^ ((s 52).val-1) < 2^w := Nat.pow_lt_pow_right Nat.one_lt_two hk
    have high : (z 61).val = 2 ^ ((s 52).val-1) := by
      simp [z,BinaryOp.eval,sy,sy63,hk,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hpow]
    have zero : (z 60).val = 0 := by simp [z,y,a,Function.update]
    have test : z 61 ≠ z 60 := fun he => by rw [he,zero] at high; exact (Nat.ne_of_gt (Nat.two_pow_pos _)) high.symm
    have yes : Runs pub mac (.ifEq 61 60 .reject .nop) z m [tick w,tick w] z m :=
      .ifEq (by rw [ite_eq_right test]; exact Runs.localStep _ rfl rfl)
    have main := Runs.ifEq (s := a) (x := 52) (y := 60) (a := .nop)
      (b := .seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61) (.ifEq 61 60 .reject .nop)))
      (by simpa only [ite_eq_right neq] using Runs.seq sub (Runs.seq shift yes))
    refine ⟨_,z,.seq init main,?_,?_⟩
    · simp [TraceOK,tick,widthTicks,hz]
    · intro j hj
      simp at hj
      simp [z,y,a,Function.update,hj]

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyBitsLoop
section
/-! # Packing every claimed subtotal at its allocated physical destination -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK effect effect_runs)
open VPVNP.TapeWord (value value_lt)

variable {w : ℕ}

/-- The input buffer is a list of consecutive little-endian words. -/
def WordsAt (m : Memory w) : ℕ → List (List Bool) → Prop
  | _, [] => True
  | p, b::bs => BitsAt m p b ∧ WordsAt m (p+b.length) bs

/-- Write the decoded words at successive destination addresses. -/
def outputMemory : Memory w → ℕ → List (List Bool) → Memory w
  | m, _, [] => m
  | m, d, b::bs => outputMemory (Function.update m d (word w (value b))) (d+1) bs

private theorem bits_congr (m m' : Memory w) (p : ℕ) (bs : List Bool) (hb : BitsAt m p bs)
    (he : ∀ j, p ≤ j → j < p+bs.length → m' j = m j) : BitsAt m' p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    have h := he p le_rfl (by simp)
    refine ⟨h ▸ hb.1, ih _ hb.2 (fun j hj hn => he j (by omega) ?_)⟩
    simp at *; omega

/-- The encoded words can be read from any memory agreeing throughout the raw bit interval. -/
theorem words_congr (m m' : Memory w) (p width : ℕ) (xs : List (List Bool))
    (hx : WordsAt m p xs) (hw : ∀ b ∈ xs, b.length = width)
    (he : ∀ j, p ≤ j → j < p+xs.length*width → m' j = m j) : WordsAt m' p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b xs ih =>
    have h := hw b List.mem_cons_self
    have he' : ∀ j, p ≤ j → j < p+width+xs.length*width → m' j = m j := by
      simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using he
    refine ⟨bits_congr _ _ _ _ hx.1 (fun j hj hh => he' j hj (by omega)),
      ih (p+b.length) hx.2 (fun l hl => hw _ (.tail _ hl)) ?_⟩
    intro j hj hn; exact he' j (by omega) (by omega)

/-- A complete word consumes three setup instructions, eight instructions per
bit including its loop test, a terminal bit-loop test, and three write instructions. -/
theorem wordBody_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bs : List Bool) {p d i : ℕ}
    (hp : (s 50).val = p) (hd : (s 53).val = d) (hi : (s 54).val = i)
    (hw : (s 52).val = bs.length) (hone : (s 63).val = 1)
    (hfit : p+bs.length < 2^w) (hdfit : d+1 < 2^w) (hifit : i+1 < 2^w)
    (hb : BitsAt m p bs) :
    ∃ es t, Runs pub mac wordBody s m es t (Function.update m d (word w (value bs))) ∧
      TraceOK es [] (8*bs.length+7) ∧ Preserves scratch s t ∧
      (t 50).val = p+bs.length ∧ (t 53).val = d+1 ∧ (t 54).val = i+1 := by
  let a := effect false s m startWord
  have ha := effect_runs pub mac false s m startWord (by decide)
  change Runs pub mac startWord s m a.trace a.bank m at ha
  have a50 : (a.bank 50).val = p := by simpa [a,startWord,effect,Code.block,Function.update] using hp
  have a55 : (a.bank 55).val = 0 := by simp [a,startWord,effect,Code.block,Function.update]
  have a52 : (a.bank 52).val = 0+bs.length := by simpa [a,startWord,effect,Code.block,Function.update] using hw
  have a63 : (a.bank 63).val = 1 := by simpa [a,startWord,effect,Code.block,Function.update] using hone
  obtain ⟨fs,y,loop,ht,hy,hy50,hy56⟩ := bitLoop_runs pub mac a.bank m bs a50 a55 a52 a63 rfl hfit hb
  have h1 : s 63 = 1 := Fin.ext (by rw [hone, ← DiagonalResidueRAM.word_one]; exact
    (word_val w 1 (hone ▸ (s 63).isLt)).symm)
  have hyacc : y 56 = word w (value bs) := by
    simpa [a,startWord,Code.block,effect,Function.update,h1] using hy56
  have y53 : (y 53).val = d := by
    rw [hy 53 (by decide)]
    simpa [a,startWord,Code.block,effect,Function.update] using hd
  have y54 : (y 54).val = i := by
    rw [hy 54 (by decide)]
    simpa [a,startWord,Code.block,effect,Function.update] using hi
  have y63 : (y 63).val = 1 := (congrArg Fin.val (hy 63 (by decide))).trans a63
  let e := effect false y m finishWord
  have run := effect_runs pub mac false y m finishWord (by decide)
  change Runs pub mac finishWord y m e.trace e.bank e.mem at run
  have hem : e.mem = Function.update m d (word w (value bs)) := by
    simp [e,finishWord,Code.block,effect,y53,hyacc]
  rw [hem] at run
  refine ⟨_,e.bank,.seq ha (.seq loop run),?_,?_,?_,?_,?_⟩
  · have hta : TraceOK a.trace [] 3 := by simp [a,startWord,Code.block,effect,TraceOK,tick]
    have hte : TraceOK e.trace [] 3 := by simp [e,finishWord,Code.block,effect,TraceOK,tick]
    have he : 3 + (8*bs.length+1+3) = 8*bs.length+7 := by omega
    simpa only [List.nil_append, he] using hta.append (ht.append hte)
  · intro j hj
    have hd' : j ∉ digitScratch := fun h => hj (by simpa [scratch,digitScratch] using
      (show j = 50 ∨ j = 53 ∨ j = 54 ∨ j = 55 ∨ j = 56 ∨ j = 57 ∨ j = 59 ∨ j = 60 ∨ j = 61 from by
        simp [digitScratch] at h; tauto))
    have h₁ := hy j hd'
    simp [scratch] at hj
    simpa [e,finishWord,Code.block,effect,a,startWord,Function.update,hj] using h₁
  · simpa [e,finishWord,Code.block,effect,Function.update] using hy50
  · simp only [e,finishWord,Code.block,effect,BinaryOp.eval]
    simp [Function.update,Fin.val_add_eq_of_add_lt (show (y 53).val+(y 63).val < 2^w by omega),y53,y63]
  · simp only [e,finishWord,Code.block,effect,BinaryOp.eval]
    simp [Function.update,Fin.val_add_eq_of_add_lt (show (y 54).val+(y 63).val < 2^w by omega),y54,y63]

/-- All words are packed in sequence, on disjoint bounded input and output intervals.
The destination stores coincide with the mathematical little-endian interpretation. -/
theorem wordsLoop_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (xs : List (List Bool)) {p d i width total : ℕ}
    (hp : (s 50).val = p) (hd : (s 53).val = d) (hi : (s 54).val = i)
    (hc : (s 51).val = total) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hlen : i+xs.length = total) (hwidth : ∀ b ∈ xs, b.length = width)
    (hfit : p+xs.length*width < 2^w) (hdfit : d+xs.length < 2^w)
    (hsep : p+xs.length*width ≤ d ∨ d+xs.length ≤ p) (hb : WordsAt m p xs) :
    ∃ es t, Runs pub mac (.whileLt 54 51 wordBody) s m es t (outputMemory m d xs) ∧
      TraceOK es [] (xs.length*(8*width+8)+1) ∧ Preserves scratch s t ∧
      (t 50).val = p+xs.length*width ∧ (t 53).val = d+xs.length := by
  induction xs generalizing s m p d i with
  | nil =>
    have heq : s 54 = s 51 := Fin.ext (by simp_all)
    refine ⟨_,s,.whileDone (by simp [heq]),?_,(fun _ _ => rfl),by simpa using hp,by simpa using hd⟩
    simp [TraceOK,tick]
  | cons b xs ih =>
    obtain ⟨hbits,hrest⟩ := hb
    have hbwidth := hwidth b List.mem_cons_self
    have hn := fun l (h : l ∈ xs) => hwidth l (.tail b h)
    simp only [List.length_cons, Nat.succ_mul] at hlen hfit hdfit hsep
    have htotal : total < 2^w := hc ▸ (s 51).isLt
    have guard : s 54 < s 51 := by change (s 54).val < (s 51).val; omega
    obtain ⟨es,t,run,htrace,hp',ht50,ht53,ht54⟩ := wordBody_runs pub mac s m b hp hd hi
      (hw.trans hbwidth.symm) hone (by omega) (by omega) (by omega) hbits
    let m' := Function.update m d (word w (value b))
    have hr : WordsAt m' (p+b.length) xs :=
      words_congr m m' _ width xs hrest hn (fun j hj hj' => by
        have : j ≠ d := by omega
        simp [m',this])
    obtain ⟨fs,z,loop,hft,hpr,hz50,hz53⟩ := ih t m' ht50 ht53 ht54
      ((congrArg Fin.val (hp' 51 (by decide))).trans hc) ((congrArg Fin.val (hp' 52 (by decide))).trans hw)
      ((congrArg Fin.val (hp' 63 (by decide))).trans hone) (by omega) hn (by omega) (by omega)
      (by omega) hr
    refine ⟨_,z,.whileStep guard run loop,?_,hp'.trans hpr,by simp only [List.length_cons, Nat.succ_mul]; omega,by simp only [List.length_cons]; omega⟩
    have he : 8*b.length+7+(xs.length*(8*width+8)+1)+1 = (b::xs).length*(8*width+8)+1 := by rw [List.length_cons,Nat.succ_mul xs.length (8*width+8)]; omega
    simpa only [he, List.nil_append] using (htrace.append hft).cons_tick

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0255x0
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMSum
section
/-! # Summing a column of team subtotals

The verified broadcast is team-major. The values for one fixed coordinate
therefore lie at a regular stride. This fixed table reads exactly those words and
accumulates their sum in a single register, leaving every input array untouched.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- One probe of the current team subtotal. Advance by one row's width. -/
def sumOne : Code := .block [.load 54 48, .binary .add 52 52 54,
  .binary .add 48 48 49, .binary .add 51 51 63]

/-- The column loop. Registers 48–52 carry the pointer, stride, team limit,
current team, and sum. Register 63 holds one. -/
def sumColumn : Code := .whileLt 51 50 sumOne

/-- Word sum of a finite strided sequence, read from the actual memory. -/
def stridedSum (m : Memory w) (stride : ℕ) (ptr : ℕ) : ℕ → Word w
  | 0 => 0
  | n+1 => m ptr + stridedSum m stride (ptr+stride) n

/-- The strided scan visits each broadcast subtotal exactly once. -/
theorem stridedSum_eq (m : Memory w) (stride ptr n : ℕ) :
    stridedSum m stride ptr n = ∑ i : Fin n, m (ptr+stride*i.val) := by
  induction n generalizing ptr with
  | zero => simp [stridedSum]
  | succ n ih =>
    rw [stridedSum, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.mul_succ]
    congr 1
    omega

/-- The registers outside the loop's four scratch destinations survive it. -/
def ColumnFrame (s t : Bank w) : Prop :=
  ∀ j : Reg, j ≠ 48 → j ≠ 51 → j ≠ 52 → j ≠ 54 → t j = s j

private theorem sumOne_effect (s : Bank w) (m : Memory w) :
    let e := effect false s m sumOne
    e.bank 48 = s 48+s 49 ∧ e.bank 51 = s 51+s 63 ∧
    e.bank 52 = s 52+m (s 48).val ∧ ColumnFrame s e.bank ∧
    e.mem = m ∧ TraceOK e.trace [] 4 := by
  simp [sumOne, Code.block, effect, BinaryOp.eval, TraceOK, tick, ColumnFrame, Function.update]
  intro j ha hb hc hd
  simp [ha, hb, hc, hd]

/-- Native evaluation of a whole column. Its full trace has five ticks per
word and a final loop test. All accumulation takes place at word width. -/
theorem sumColumn_runs (len i ptr stride : ℕ) (s : Bank w) (m : Memory w)
    (hptr : ptr + stride*len < 2^w) (hidx : i+len < 2^w)
    (h48 : s 48 = word w ptr) (h49 : s 49 = word w stride)
    (h50 : s 50 = word w (i+len)) (h51 : s 51 = word w i) (h63 : s 63 = 1) :
    ∃ es t, Runs pub macros sumColumn s m es t m ∧ TraceOK es [] (5*len+1) ∧
      t 48 = word w (ptr+stride*len) ∧ t 51 = word w (i+len) ∧
      t 52 = s 52 + stridedSum m stride ptr len ∧ ColumnFrame s t := by
  induction len generalizing i ptr s with
  | zero =>
    refine ⟨_,_, .whileDone (by rw [h51,h50]; simp), ?_, ?_⟩
    · simp [TraceOK, tick]
    · simp [h48,h51,stridedSum,ColumnFrame]
  | succ len ih =>
    have hg : s 51 < s 50 := by
      change (s 51).val < (s 50).val
      rw [h51,h50,word_val _ _ (by omega),word_val _ _ hidx]; omega
    let e := effect false s m sumOne
    obtain ⟨hp,hj,hs,hframe,hm,ht⟩ := sumOne_effect s m
    have body := effect_runs pub macros false s m sumOne (by decide)
    change Runs pub macros sumOne s m e.trace e.bank e.mem at body
    change e.mem = m at hm
    rw [hm] at body
    have hp' : e.bank 48 = word w (ptr+stride) := by rw [hp,h48,h49,word_add]
    have hj' : e.bank 51 = word w (i+1) := by rw [hj,h51,h63,word_add,word_one]
    have h49' := (hframe 49 (by decide) (by decide) (by decide) (by decide)).trans h49
    have h50' := (hframe 50 (by decide) (by decide) (by decide) (by decide)).trans h50
    have h63' := (hframe 63 (by decide) (by decide) (by decide) (by decide)).trans h63
    have ptrEq : ptr+stride+stride*len = ptr+stride*(len+1) := by ring
    obtain ⟨fs,t,loop,ft,ep,ej,et,ef⟩ :=
      ih (i+1) (ptr+stride) e.bank (ptrEq ▸ hptr) (by omega) hp' h49'
        (by rw [h50']; congr 1; omega) hj' h63'
    refine ⟨_,_, .whileStep hg body loop, ?_, ep.trans (congrArg _ ptrEq), ?_, ?_, ?_⟩
    · rw [show 5*(len+1)+1 = (4+(5*len+1))+1 by omega]
      exact (ht.append ft).cons_tick
    · rw [ej]; congr 1; omega
    · rw [et, hs, h48, word_val _ _ (by omega), stridedSum, add_assoc]
    · intro j ha hb hc hd
      exact (ef j ha hb hc hd).trans (hframe j ha hb hc hd)

/-- Each valid column scan has at most one trace. -/
theorem sumColumn_unique {s t u : Bank w} {m mt mu : Memory w} {es fs}
    (a : Runs pub macros sumColumn s m es t mt) (b : Runs pub macros sumColumn s m fs u mu) :
    es = fs ∧ t = u ∧ mt = mu := a.unique_of_deterministic (by decide) b

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMTotals
section
/-! # Writing every global parameter and gadget total

The common broadcast stores teams in increasing order and the coordinates of each team
contiguously. This deterministic outer loop runs the strided scan once per coordinate.
Its output is an ordinary word array at distinct addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Select the current column and zero the accumulator and team counter. -/
def startColumn : Code := .block [.binary .add 48 59 56, .constant 51 0, .constant 52 0]

/-- Write the completed global sum at its own coordinate. -/
def finishColumn : Code := .block [.binary .add 54 58 56, .store 54 52, .binary .add 56 56 63]

/-- Scan one complete team column, store it and advance the coordinate index. -/
def columnBody : Code := .seq startColumn (.seq sumColumn finishColumn)

/-- Collect all parameter exponents and gadget multiplicities. -/
def aggregate : Code := .whileLt 56 49 columnBody

/-- Addresses and dimensions for a common broadcast and its totals. -/
structure TotalsFrame where
  /-- Number of parameter and gadget coordinates combined. -/
  dim : ℕ
  /-- Number of teams. -/
  teams : ℕ
  /-- Word address of the first decoded subtotal. -/
  claims : ℕ
  /-- Word address of the first global total. -/
  totals : ℕ

/-- The invariant registers for the aggregation loop. -/
def TotalsFrame.loaded (f : TotalsFrame) (s : Bank w) : Prop :=
  s 49 = word w f.dim ∧ s 50 = word w f.teams ∧ s 58 = word w f.totals ∧
    s 59 = word w f.claims ∧ s 63 = 1

/-- Addresses, counters, and post-loop pointer values fit in one machine word. -/
def TotalsFrame.fits (f : TotalsFrame) (w : ℕ) : Prop :=
  f.claims+f.dim*f.teams+f.dim < 2^w ∧ f.totals+f.dim < 2^w ∧ f.teams < 2^w

/-- The decoded broadcast in shared word memory. -/
def TotalsFrame.contains (f : TotalsFrame) (a : ℕ → ℕ → Word w) (m : Memory w) : Prop :=
  ∀ i < f.teams, ∀ j < f.dim, m (f.claims+j+f.dim*i) = a i j

private theorem startColumn_effect (f : TotalsFrame) (s : Bank w) (m : Memory w)
    (h : f.loaded s) {j : ℕ} (hj : s 56 = word w j) :
    let e := effect false s m startColumn
    f.loaded e.bank ∧ e.bank 56 = word w j ∧ e.bank 48 = word w (f.claims+j) ∧
    e.bank 51 = 0 ∧ e.bank 52 = 0 ∧ e.mem = m ∧ TraceOK e.trace [] 3 := by
  obtain ⟨h49,h50,h58,h59,h63⟩ := h
  simp [startColumn, Code.block, effect, BinaryOp.eval, TotalsFrame.loaded, Function.update,
    TraceOK, tick, h49,h50,h58,h59,h63,hj]

private theorem finishColumn_effect (f : TotalsFrame) (s : Bank w) (m : Memory w)
    (h : f.loaded s) {j : ℕ} (hj : s 56 = word w j) (haddr : f.totals+j < 2^w) :
    let e := effect false s m finishColumn
    f.loaded e.bank ∧ e.bank 56 = word w (j+1) ∧
    e.mem = Function.update m (f.totals+j) (s 52) ∧ TraceOK e.trace [] 3 := by
  obtain ⟨h49,h50,h58,h59,h63⟩ := h
  have hx : (word w f.totals+word w j).val = f.totals+j := by
    rw [← word_add,word_val _ _ haddr]
  simp [finishColumn, Code.block, effect, BinaryOp.eval, TotalsFrame.loaded, Function.update,
    TraceOK, tick,h49,h50,h58,h59,h63,hj,hx]

private theorem columnBody_runs (f : TotalsFrame) (hfit : f.fits w)
    (s : Bank w) (m : Memory w) (h : f.loaded s) {j : ℕ} (hj : s 56 = word w j) (hd : j < f.dim) :
    ∃ es t, Runs pub macros columnBody s m es t
      (Function.update m (f.totals+j) (stridedSum m f.dim (f.claims+j) f.teams)) ∧
      TraceOK es [] (5*f.teams+7) ∧ f.loaded t ∧ t 56 = word w (j+1) := by
  obtain ⟨hf₁,hf₂,hf₃⟩ := hfit
  let e := effect false s m startColumn
  obtain ⟨hl,hj',hptr,hctr,hacc,hm,hTrace⟩ := startColumn_effect f s m h hj
  have hs := effect_runs pub macros false s m startColumn (by decide)
  change Runs pub macros startColumn s m e.trace e.bank e.mem at hs
  change e.mem = m at hm
  rw [hm] at hs
  obtain ⟨fs,t,run,ft,_,_,h52,frame⟩ :=
    sumColumn_runs (pub := pub) (macros := macros) f.teams 0 (f.claims+j) f.dim e.bank m
      (by omega) (by simpa using hf₃) hptr hl.1 (by simpa using hl.2.1)
      (by simpa using hctr) hl.2.2.2.2
  have stable : f.loaded t :=
    ⟨(frame 49 (by decide) (by decide) (by decide) (by decide)).trans hl.1,
    (frame 50 (by decide) (by decide) (by decide) (by decide)).trans hl.2.1,
    (frame 58 (by decide) (by decide) (by decide) (by decide)).trans hl.2.2.1,
    (frame 59 (by decide) (by decide) (by decide) (by decide)).trans hl.2.2.2.1,
    (frame 63 (by decide) (by decide) (by decide) (by decide)).trans hl.2.2.2.2⟩
  have hjt := (frame 56 (by decide) (by decide) (by decide) (by decide)).trans hj'
  let z := effect false t m finishColumn
  obtain ⟨hz,hzj,hzm,hzt⟩ := finishColumn_effect f t m stable hjt (by omega)
  have hr := effect_runs pub macros false t m finishColumn (by decide)
  change Runs pub macros finishColumn t m z.trace z.bank z.mem at hr
  change z.mem = _ at hzm
  rw [hzm, h52,hacc,zero_add] at hr
  refine ⟨_,_,.seq hs (.seq run hr), ?_, hz, hzj⟩
  rw [show 5*f.teams+7 = 3+((5*f.teams+1)+3) by omega]
  exact hTrace.append (ft.append hzt)

/-- Memory obtained by writing the indicated slice of the sum array. -/
def writeTotals (f : TotalsFrame) (a : ℕ → Word w) (m : Memory w) (j : ℕ) : ℕ → Memory w
  | 0 => m
  | len+1 => writeTotals f a (Function.update m (f.totals+j) (a j)) (j+1) len

/-- The complete aggregation has one actual returning run with a fixed linear tick bound
in the number of broadcast subtotals. It materializes their word sums coordinatewise. -/
theorem aggregate_runs (f : TotalsFrame) (hfit : f.fits w)
    (hsep : f.claims+f.dim*f.teams ≤ f.totals)
    (data : ℕ → ℕ → Word w) (j len : ℕ) (hjl : j+len = f.dim)
    (s : Bank w) (m : Memory w) (h : f.loaded s) (hj : s 56 = word w j)
    (ha : f.contains data m) :
    ∃ es t, Runs pub macros aggregate s m es t
      (writeTotals f (fun c => ∑ i : Fin f.teams, data i.val c) m j len) ∧
      TraceOK es [] ((5*f.teams+8)*len+1) ∧ f.loaded t ∧ t 56 = word w f.dim := by
  induction len generalizing j s m with
  | zero =>
    have hjd : j = f.dim := by omega
    refine ⟨_,_,.whileDone (by rw [hj,h.1,hjd]; simp), ?_, h, hjd ▸ hj⟩
    simp [TraceOK, tick]
  | succ len ih =>
    have hd : j < f.dim := by omega
    have hg : s 56 < s 49 := by
      change (s 56).val < (s 49).val
      rw [hj,h.1,word_val _ _ (by have := hfit.2.1; omega),
        word_val _ _ (by have := hfit.2.1; omega)]
      exact hd
    obtain ⟨es,t,hr,ht,hl,htj⟩ := columnBody_runs (pub := pub) (macros := macros) f hfit s m h hj hd
    have he : stridedSum m f.dim (f.claims+j) f.teams = ∑ i : Fin f.teams, data i.val j := by
      rw [stridedSum_eq]
      exact Finset.sum_congr rfl fun i _ => ha i i.isLt j hd
    rw [he] at hr
    let m' := Function.update m (f.totals+j) (∑ i : Fin f.teams, data i.val j)
    have ha' : f.contains data m' := by
      intro i hi c hc
      have hlt : f.claims+c+f.dim*i < f.totals+j := by
        have hh := Nat.mul_le_mul_left f.dim (Nat.succ_le_of_lt hi)
        rw [Nat.mul_succ] at hh
        omega
      exact (Function.update_of_ne hlt.ne ..).trans (ha i hi c hc)
    obtain ⟨fs,u,loop,ft,hu,uj⟩ := ih (j+1) (by omega) t m' hl htj ha'
    refine ⟨_,_, .whileStep hg hr loop, ?_, hu, uj⟩
    rw [show (5*f.teams+8)*(len+1)+1 =
      (5*f.teams+7+((5*f.teams+8)*len+1))+1 by ring]
    exact (ht.append ft).cons_tick

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMValues
section
/-! # Natural exponents in the global tally array

On bounded inputs the native column scans compute the natural exponents of the
assigned monomial. The first coordinates store parameter exponents, followed by
the multiplicities of the fixed list of gadget entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Inside the written slice, each coordinate has precisely its designated total. -/
theorem writeTotals_at {w : ℕ} (f : TotalsFrame) (a : ℕ → Word w) (m : Memory w)
    (j len c : ℕ) (hl : j ≤ c) (hu : c < j+len) :
    writeTotals f a m j len (f.totals+c) = a c := by
  have outside (m : Memory w) (i l d : ℕ) (hd : d < i ∨ i+l ≤ d) :
      writeTotals f a m i l (f.totals+d) = m (f.totals+d) := by
    induction l generalizing i m with
    | zero => rfl
    | succ l ih =>
      rw [writeTotals, ih _ _ (by omega)]
      exact Function.update_of_ne (by omega) ..
  induction len generalizing j m with
  | zero => omega
  | succ l ih =>
    rw [writeTotals]
    rcases Nat.eq_or_lt_of_le hl with rfl | hlt
    · rw [outside _ _ _ _ (.inl (by omega)), Function.update_self]
    · exact ih _ _ (by omega) (by omega)

/-- Casting the natural subtotal sum into a machine word agrees with word addition. -/
theorem word_sum {w R : ℕ} (f : Fin R → ℕ) :
    (∑ i, word w (f i)) = word w (∑ i, f i) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Fin.sum_univ_succ (fun i => word w (f i)), Fin.sum_univ_succ f, ih, word_add]

/-- The emitted word can be read as the natural sum when that sum fits the selected width. -/
theorem totals_nat {w : ℕ} (f : TotalsFrame) (a : ℕ → ℕ → ℕ) (m : Memory w)
    (c : ℕ) (hc : c < f.dim) (hfit : (∑ i : Fin f.teams, a i.val c) < 2^w) :
    (writeTotals f (fun j => ∑ i : Fin f.teams, word w (a i.val j)) m 0 f.dim (f.totals+c)).val =
      ∑ i : Fin f.teams, a i.val c := by
  rw [writeTotals_at _ _ _ _ _ _ (by omega) (by omega),word_sum,word_val _ _ hfit]

/-- Natural tally row associated to one fully specified team's unary bits and
gadget counts. This is the precise data used by the final residue entry. -/
noncomputable def tallyRow {R h u b : ℕ} (t : Diagonal.Tally (Fin R) (Fin h) (Fin u) b)
    (i : Fin R) (j : Fin (h+u)) : ℕ :=
  Fin.append (fun p => ∑ k : Fin b, if t.powers i p k then 2^k.val else 0) (t.counts i) j

/-- The parameter part of the column sum is the exponent of the actual formal monomial. -/
theorem tallyRow_parameter {R h u b : ℕ} (t : Diagonal.Tally (Fin R) (Fin h) (Fin u) b)
    (p : Fin h) : (∑ i, tallyRow t i (Fin.castAdd u p)) = t.exponents p := by
  classical
  simp [tallyRow, Fin.append_left, Diagonal.Tally.exponents, Diagonal.batchExponent,
    Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- Each chosen gadget entry contributes its multiplicity even if that entry has value zero. -/
theorem tallyRow_gadget {R h u b : ℕ} (t : Diagonal.Tally (Fin R) (Fin h) (Fin u) b)
    (g : Fin u) : (∑ i, tallyRow t i (Fin.natAdd h g)) = ∑ i, t.counts i g := by
  simp only [tallyRow, Fin.append_right]

/-- Verifying every team's own broadcast row forces the entire array. -/
theorem unique_claims {R d : ℕ} (a : Fin R → Fin d → ℕ) :
    ∃! claim : Fin R → Fin d → ℕ, ∀ team coord, claim team coord = a team coord :=
  ⟨a, fun _ _ => rfl, fun _ h => funext fun i => funext fun j => h i j⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyScatterGuards
section
/-! # Necessary word-range checks on a returning scatter instruction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyScatter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem tail_run {a b : Code} {s m es t mt gs y my}
    (hd : a.deterministic = true) (pre : Runs pub mac a s m gs y my)
    (run : Runs pub mac (.seq a b) s m es t mt) :
    ∃ fs, Runs pub mac b y my fs t mt := by
  cases run with
  | atom h _ _ => cases h
  | seq first second =>
    obtain ⟨_,rfl,rfl⟩ := pre.unique_of_deterministic hd first
    exact ⟨_, second⟩

private theorem requireLt {a : Code} {x y : Reg} {s m es t mt}
    (run : Runs pub mac (.ifLt x y a .reject) s m es t mt) :
    s x < s y ∧ ∃ fs, Runs pub mac a s m fs t mt := by
  cases run with
  | atom h _ _ => cases h
  | ifLt child =>
    by_cases h : s x < s y
    · exact ⟨h, _, by simpa only [ite_eq_left h] using child⟩
    · rw [ite_eq_right h] at child
      cases child with | atom ha _ _ => cases ha

private theorem requireLe {a : Code} {x y : Reg} {s m es t mt}
    (run : Runs pub mac (.ifLt x y .reject a) s m es t mt) :
    s y ≤ s x ∧ ∃ fs, Runs pub mac a s m fs t mt := by
  cases run with
  | atom h _ _ => cases h
  | ifLt child =>
    by_cases h : s x < s y
    · rw [ite_eq_left h] at child
      cases child with | atom ha _ _ => cases ha
    · exact ⟨le_of_not_gt h, _, by simpa only [ite_eq_right h] using child⟩

private theorem no_wrap (x y : Word w) (h : x ≤ x+y) : x.val + y.val < 2^w := by
  change x.val ≤ (x+y).val at h
  rw [Fin.val_add_eq_ite] at h
  have := y.isLt
  split at h <;> omega

/-- On an arbitrary returning body trace, the coordinate is in range, the increment
word is before the end of the record stream, and neither the tally address nor the
new tally wraps. These properties follow from the four emitted comparisons. -/
theorem body_guards {s t : Bank w} {m mt : Memory w} {es}
    (run : Runs pub mac body s m es t mt) :
    let coord := m (s 50).val
    let inc := m (s 50+s 63).val
    let old := m (s 48 + coord).val
    s 50+s 63 < s 51 ∧ coord < s 49 ∧ (s 48).val + coord.val < 2^w ∧ old.val + inc.val < 2^w := by
  let u := effect false s m (readNext 52)
  let v := effect false u.bank u.mem (readNext 53)
  let y := effect false v.bank v.mem (.binary .add 54 48 52)
  obtain ⟨_,r₁⟩ := tail_run (by decide) (effect_runs pub mac false s m (readNext 52) (by decide)) run
  obtain ⟨h₁,_,r₂⟩ := requireLt r₁
  obtain ⟨_,r₃⟩ := tail_run (by decide) (effect_runs pub mac false u.bank u.mem (readNext 53) (by decide)) r₂
  obtain ⟨h₂,_,r₄⟩ := requireLt r₃
  obtain ⟨_,r₅⟩ := tail_run (by decide) (effect_runs pub mac false v.bank v.mem (.binary .add 54 48 52) (by decide)) r₄
  obtain ⟨h₃,_,r₆⟩ := requireLe r₅
  obtain ⟨_,r₇⟩ := tail_run (by decide) (effect_runs pub mac false y.bank y.mem sumStep (by decide)) r₆
  obtain ⟨h₄,_,_⟩ := requireLe r₇
  simp [u,v,y,readNext,sumStep,effect,BinaryOp.eval,Function.update] at h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,no_wrap _ _ h₃,no_wrap _ _ h₄⟩

end DiagonalTallyScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReturningRange
section
/-! # Overflow rejection implies natural bounds on each actually returned operand stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyScatter

open VPVNP.BurstRAM RoutingISA


variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Every intermediate addition in a returning scatter passed its actual overflow
check. Consequently even a guessed stream that has not been authenticated elsewhere
has a genuinely bounded natural subtotal at every address whenever the loop returns. -/
theorem loop_return_guards (rs : List (ℕ × ℕ)) {s t : Bank w} {m mt : Memory w} {es}
    {base dim p stop : ℕ} (loaded : Loaded s base dim p stop)
    (span : p+2*rs.length=stop) (separate : Separate base dim p stop) (records : RecordsAt m p rs)
    (run : Runs pub mac (.whileLt 50 51 body) s m es t mt) :
    (∀ r ∈ rs, r.1<dim) ∧ ∀ a, (m a).val+incrementAt base a rs < 2^w := by
  induction rs generalizing s m p es with
  | nil => simp [incrementAt]
  | cons r rs ih =>
    rcases r with ⟨i,v⟩
    obtain ⟨coord,inc,tail⟩ := records
    obtain ⟨hb,hd,hp,he,one⟩ := loaded
    have hs : stop < 2^w := he ▸ (s 51).isLt
    have more : s 50 < s 51 := by
      change (s 50).val < (s 51).val
      simp only [List.length_cons] at span
      omega
    cases run with
    | atom bad _ _ => cases bad
    | whileDone done => exact (done more).elim
    | whileStep _ first rest =>
      have guards := body_guards first
      have ptr : (s 50+s 63).val=p+1 := by
        rw [Fin.val_add,hp,one,Nat.mod_eq_of_lt]
        simp only [List.length_cons] at span
        omega
      have bounded : base+i < 2^w := by simpa only [hb,hp,coord] using guards.2.2.1
      have addr : (s 48 + m (s 50).val).val=base+i := by rw [Fin.val_add,hp,hb,coord,Nat.mod_eq_of_lt bounded]
      have noWrap : (m (base+i)).val+v < 2^w := by simpa only [ptr,addr,inc] using guards.2.2.2
      have hi : i<dim := by
        have test : (m (s 50).val).val < (s 49).val := guards.2.1
        rwa [hp,hd,coord] at test
      have len : p+2+2*rs.length=stop := by simp only [List.length_cons] at span; omega
      obtain ⟨_,u,step,next,_,_⟩ := body_runs pub mac s m ⟨hb,hd,hp,he,one⟩ (by omega) hi bounded noWrap coord inc
      obtain ⟨_,eq,bank⟩ := first.unique_of_deterministic (by decide) step
      rw [eq,bank] at rest
      let m' := Function.update m (base+i) (m (base+i)+m (p+1))
      have intact : RecordsAt m' (p+2) rs := recordsAt_congr m m' rs _ tail (fun a lo top => by
        have off := separate i hi
        have other : a≠base+i := by omega
        simp [m',other])
      have continued : Separate base dim (p+2) stop := by
        intro j hj
        have off := separate j hj
        omega
      obtain ⟨remaining,total⟩ := ih next len continued intact rest
      refine ⟨?_,?_⟩
      · intro r mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact hi
        · exact remaining r later
      intro a
      by_cases same : a=base+i
      · subst a
        have add : (m (base+i)+m (p+1)).val=(m (base+i)).val+v := by
          rw [Fin.val_add,inc,Nat.mod_eq_of_lt noWrap]
        simpa [m',incrementAt,add,Nat.add_assoc] using total (base+i)
      · simpa [m',incrementAt,same,Ne.symm same] using total a

/-- Returning through the whole scatter includes a returning guarded loop. -/
theorem scatter_return_guards (rs : List (ℕ × ℕ)) {s t : Bank w} {m mt : Memory w} {es}
    {base dim p stop : ℕ} (loaded : Loaded s base dim p stop)
    (span : p+2*rs.length=stop) (separate : Separate base dim p stop) (records : RecordsAt m p rs)
    (run : Runs pub mac scatter s m es t mt) :
    (∀ r ∈ rs, r.1<dim) ∧ ∀ a, (m a).val+incrementAt base a rs < 2^w := by
  cases run with
  | atom bad _ _ => cases bad
  | seq first _ => exact loop_return_guards rs loaded span separate records first

end DiagonalTallyScatter

end BorderVNP
end Computability
end OAI
end
end
