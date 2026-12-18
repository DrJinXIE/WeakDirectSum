module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Compact.P044
public import OAI.Grouped.G016
public import OAI.Compact.P002
public import OAI.Grouped.G009
public import Mathlib.Data.Finset.Sort
public import OAI.Grouped.G014
public import OAI.Compact.P051
public import OAI.Grouped.G010
public import OAI.Grouped.G006
public import OAI.Grouped.G011
public import OAI.Grouped.G015
public import OAI.Grouped.G019
public import OAI.Compact.P032

@[expose] public section

-- CLEAN MODULE OAI.Computability.BorderVNP.FragmentBucketPrefix
section


/-! # Executing stable counting-sort header construction in linear work -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Clear and count the histogram, reset the accumulator, then prefix-scan the cells. -/
def prefixProgram : Code := (forEach 10 4 clearStep).seq ((forEach 10 3 countStep).seq
  ((Code.constant 15 0).seq (forEach 10 4 scanStep)))

private theorem reset_preserves {l : Layout} {before z : NatState} (p : l.Preserved before z)
    (pub : Arg → ℕ) {r : Reg} (hr : 8 ≤ r.val) :
    l.Preserved before ((Code.constant r 0).fixedEval pub z) :=
  preserved_fixed p _ _ (by simpa [Code.protects] using hr) (fun _ _ _ => rfl)

private theorem run_clear {l : Layout} {w : ℕ} (fit : l.Fits w)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {before : NatState} (preserved : l.Preserved before (.ofWords s m)) :
    BoundedRun pub mac (forEach 10 4 clearStep) s m (2+l.cells*(clearStep.slots+1)) (fun z =>
      l.Preserved before z ∧ ∀ c : Fin l.cells, z.mem (l.countAddr c.val) = 0) := by
  let I := fun (i : ℕ) (z : NatState) => l.Preserved before z ∧ z.reg 10 = i ∧
    ∀ c : Fin l.cells, c.val < i → z.mem (l.countAddr c.val) = 0
  apply (forEach_run pub mac 10 4 clearStep l.cells clearStep.slots I s m ?_ ?_ ?_).mono le_rfl
  · intro z h
    exact ⟨h.1,fun c => h.2.2 c c.isLt⟩
  · refine ⟨reset_preserves preserved _ (by decide), ?_, fun c hc => by omega⟩
    simp [Code.fixedEval, Code.evalNat]
  · intro i z h
    exact ⟨h.2.1,h.1.ready.2.2.1⟩
  · intro c t mt h
    apply (clearStep_run fit c pub mac t mt h.1 h.2.1).mono le_rfl
    rintro z ⟨p, idx, mem⟩
    refine ⟨p,idx,fun d hd => ?_⟩
    by_cases same : d = c
    · subst d; rw [mem, Function.update_self]
    · have ne : d.val ≠ c.val := fun he => same (Fin.ext he)
      rw [mem, Function.update_of_ne (show l.countAddr d.val ≠ l.countAddr c.val by
        unfold Layout.countAddr; omega)]
      exact h.2.2 d (by omega)

private theorem run_count {l : Layout} {w : ℕ} (fit : l.Fits w)
    (tag : Fin l.rows → Fin l.cells) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {before : NatState}
    (input : ∀ i, before.mem (l.quads+4*i.val) = (tag i).val)
    (preserved : l.Preserved before (.ofWords s m))
    (cleared : ∀ c : Fin l.cells, readings m (l.countAddr c.val) = 0) :
    BoundedRun pub mac (forEach 10 3 countStep) s m (2+l.rows*(countStep.slots+1)) (fun z =>
      l.Preserved before z ∧ ∀ c : Fin l.cells, z.mem (l.countAddr c.val) = count tag c) := by
  let I := fun (i : ℕ) (z : NatState) => l.Preserved before z ∧ z.reg 10 = i ∧
    ∀ c : Fin l.cells, z.mem (l.countAddr c.val) = prior tag i c
  apply (forEach_run pub mac 10 3 countStep l.rows countStep.slots I s m ?_ ?_ ?_).mono le_rfl
  · intro z h
    exact ⟨h.1,fun c => (h.2.2 c).trans (prior_end tag c)⟩
  · refine ⟨reset_preserves preserved _ (by decide), ?_, fun c => (cleared c).trans (prior_zero tag c).symm⟩
    simp [Code.fixedEval, Code.evalNat]
  · intro i z h
    exact ⟨h.2.1,h.1.ready.2.1⟩
  · intro i t mt h
    have hcell : readings mt (l.quads+4*i.val) = (tag i).val := by
      have hi := i.isLt
      apply (h.1.frame _ ?_ ?_).trans (input i)
      · rcases fit.qp with hp|hp <;> omega
      · rcases fit.qc with hc|hc <;> omega
    apply (countStep_run fit tag i pub mac t mt h.1 h.2.1 hcell (h.2.2 _)).mono le_rfl
    rintro z ⟨p,idx,mem⟩
    refine ⟨p,idx,fun c => ?_⟩
    rw [prior_step, mem]
    by_cases same : tag i = c
    · subst c; simp
    · have ne : c.val ≠ (tag i).val := fun he => same (Fin.ext he.symm)
      rw [Function.update_of_ne (show l.countAddr c.val ≠ l.countAddr (tag i).val by
        unfold Layout.countAddr; omega), ite_eq_right same, Nat.add_zero]
      exact h.2.2 c

private theorem run_scan {l : Layout} {w : ℕ} (fit : l.Fits w)
    (tag : Fin l.rows → Fin l.cells) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {before : NatState} (preserved : l.Preserved before (.ofWords s m))
    (counts : ∀ c : Fin l.cells, readings m (l.countAddr c.val) = count tag c) :
    BoundedRun pub mac ((Code.constant 15 0).seq (forEach 10 4 scanStep)) s m
      (1+(2+l.cells*(scanStep.slots+1))) (l.PrefixReady tag before) := by
  let I := fun (i : ℕ) (z : NatState) => l.Preserved before z ∧ z.reg 10 = i ∧ z.reg 15 = start tag i ∧
    (∀ c : Fin l.cells, z.mem (l.countAddr c.val) = count tag c) ∧
    ∀ c : Fin l.cells, c.val < i → z.mem (l.startAddr c.val) = start tag c.val ∧
      z.mem (l.cursors+c.val) = start tag c.val
  apply ((Code.constant 15 0).runFixed pub mac s m (by simp [Code.fixedSafe, Code.safeReadOnly])).seq
  intro t mt eq
  apply (forEach_run pub mac 10 4 scanStep l.cells scanStep.slots I t mt ?_ ?_ ?_).mono le_rfl
  · intro z h
    exact ⟨h.1, h.2.2.2.1, fun c => (h.2.2.2.2 c c.isLt).1, fun c => (h.2.2.2.2 c c.isLt).2⟩
  · rw [eq]
    refine ⟨reset_preserves (reset_preserves preserved _ (by decide)) _ (by decide), ?_, ?_, counts,
      fun c hc => by omega⟩
    · simp [Code.fixedEval, Code.evalNat]
    · simp (config := {decide := true}) [Code.fixedEval, Code.evalNat, start_zero]
  · intro i z h
    exact ⟨h.2.1, h.1.ready.2.2.1⟩
  · intro c u mu h
    apply (scanStep_run fit tag c pub mac u mu h.1 h.2.1 h.2.2.1 (h.2.2.2.1 c)).mono le_rfl
    rintro z ⟨p,idx,acc,mem⟩
    have hc := c.isLt
    refine ⟨p,idx,acc,?_,?_⟩
    · intro d
      have hd := d.isLt
      have apartC : l.countAddr d.val ≠ l.cursors+c.val := by
        unfold Layout.countAddr
        rcases fit.pc with hh|hh <;> omega
      rw [mem, Function.update_of_ne apartC, Function.update_of_ne
        (show l.countAddr d.val ≠ l.startAddr c.val by unfold Layout.countAddr Layout.startAddr; omega)]
      exact h.2.2.2.1 d
    · intro d hd
      have lim := d.isLt
      have apartS : l.startAddr d.val ≠ l.cursors+c.val := by
        unfold Layout.startAddr
        rcases fit.pc with hh|hh <;> omega
      rw [mem, Function.update_of_ne apartS]
      by_cases same : d = c
      · subst d; simp
      · have ne : d.val ≠ c.val := fun he => same (Fin.ext he)
        have apartD : l.cursors+d.val ≠ l.startAddr c.val := by
          unfold Layout.startAddr
          rcases fit.pc with hh|hh <;> omega
        rw [Function.update_of_ne (show l.startAddr d.val ≠ l.startAddr c.val by unfold Layout.startAddr; omega),
          Function.update_of_ne (show l.cursors+d.val ≠ l.cursors+c.val by omega),
          Function.update_of_ne apartD]
        exact h.2.2.2.2 d (by omega)

/-- The three native passes initialize every directory pair and scatter cursor in linear work.
The source quadruples, output triple arena, and all other caller memory are preserved. -/
theorem prefixProgram_run {w : ℕ} (l : Layout) (fit : l.Fits w)
    (tag : Fin l.rows → Fin l.cells) (payload : Fin l.rows → Fin 3 → ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ready : l.Ready (.ofWords s m)) (input : l.Input tag payload (readings m)) :
    BoundedRun pub mac prefixProgram s m (7+19*l.cells+13*l.rows)
      (l.PrefixReady tag (.ofWords s m)) := by
  let before := NatState.ofWords s m
  have p : l.Preserved before before := ⟨ready, rfl, fun _ _ _ => rfl⟩
  have hr := (run_clear fit pub mac s m p).seq (fun t mt h =>
    (run_count fit tag pub mac t mt input.cell h.1 h.2).seq (fun u mu h' =>
      run_scan fit tag pub mac u mu h'.1 h'.2))
  apply hr.mono _ (fun _ h => h)
  change (2+l.cells*(7+1))+((2+l.rows*(12+1))+(1+(2+l.cells*(10+1)))) ≤ _
  omega

end FragmentBucket

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Fused.B0266x0
section


-- SOURCE OAI.Computability.BorderVNP.CubeDirectedInterval
section
/-! # Directed label-pair intervals in the physical cable directory

The three words in each processed cable row are its source cell, destination
cell and width. A live row adds its width to the directed pair of its cell
labels, even when the two labels coincide. A cable internal to one cell has
already been absorbed, and receives a dummy ordinal of zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Addresses of the processed geometry, chosen cell labels and the two public output arrays. -/
structure Layout where
  /-- The address of the shared frame. -/
  frame : ℕ
  /-- Base of the three-word processed cable rows. -/
  cables : ℕ
  /-- Number of processed cable rows. -/
  count : ℕ
  /-- Base of the per-cell label array. -/
  labels : ℕ
  /-- Number of product-alphabet labels. -/
  alphabet : ℕ
  /-- Base of the directed square width table. -/
  widths : ℕ
  /-- Base of the cable-order interval start table. -/
  ordinals : ℕ

/-- The three processed columns and their label codes are read directly from the caller's RAM. -/
def Layout.src (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i)

/-- Destination cell number in the processed cable row. -/
def Layout.dst (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i+1)

/-- Public width of the processed cable. -/
def Layout.width (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i+2)

/-- Row-major directed pair address; the orientation is the cable's public source order. -/
def Layout.key (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  m (l.labels+l.src m i)*l.alphabet + m (l.labels+l.dst m i)

/-- Total width of the live cables in one directed bin up to a given row. -/
def Layout.prefix (l : Layout) (m : ℕ → ℕ) (j k : ℕ) :=
  ∑ i ∈ Finset.range j, if l.src m i ≠ l.dst m i ∧ l.key m i = k then l.width m i else 0

/-- The stored ordinal is the prefix width of the cable's ordered pair, for a live cable. -/
def Layout.ordinal (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  if l.src m i = l.dst m i then 0 else l.prefix m i (l.key m i)

/-- Configuration words read by the native setup. -/
def Layout.Fields (l : Layout) (m : ℕ → ℕ) : Prop :=
  m (l.frame+6) = l.cables ∧ m (l.frame+7) = l.count ∧ m (l.frame+48) = l.labels ∧
    m (l.frame+56) = l.alphabet ∧ m (l.frame+57) = l.widths ∧ m (l.frame+58) = l.ordinals

/-- Register values reserved throughout the native scan. -/
def Layout.regValue (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => l.cables | 4 => l.count
  | 5 => l.labels | 6 => l.alphabet | 7 => l.widths | 8 => l.ordinals | 9 => l.alphabet^2 | _ => 0

/-- Ready configuration with all cable and scratch pointers loaded. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop := ∀ j : Reg, j.val ≤ 9 → z.reg j = l.regValue j.val

/-- A scratch-only instruction block retains the persistent setup registers. -/
theorem Layout.Ready.fixed {l : Layout} {z : NatState} (h : l.Ready z)
    {c : Code} (hc : c.protects 10 = true) (pub : Arg → ℕ) : l.Ready (c.fixedEval pub z) :=
  fun j hj => (c.fixedEval_protected pub z hc j (by omega)).trans (h j hj)

/-- Input addresses, scratch allocations, and total directed widths fit the native word. -/
structure Layout.Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Frame pointer addition and its largest field offset fit. -/
  frameFit : l.frame+58 < 2^w
  /-- Cable scanning counter fits. -/
  countFit : l.count < 2^w
  /-- Clearing the square table uses a word-sized limit. -/
  squareFit : l.alphabet^2 < 2^w
  /-- Each three-word cable interval is addressable. -/
  cableFit : l.cables + 3*l.count ≤ 2^w
  /-- Every label read is addressable and contains an in-range product-alphabet code. -/
  labelsFit : ∀ i < l.count, ∀ c ∈ [l.src m i, l.dst m i], l.labels+c < 2^w ∧ m (l.labels+c) < l.alphabet
  /-- Width output interval fits. -/
  widthsFit : l.widths + l.alphabet^2 ≤ 2^w
  /-- Ordinal output interval fits. -/
  ordinalsFit : l.ordinals+l.count ≤ 2^w
  /-- The two output intervals are disjoint. -/
  disjoint : ∀ k < l.alphabet^2, ∀ i < l.count, l.widths+k ≠ l.ordinals+i
  /-- Every processed row and label lookup avoids both output intervals. -/
  input : ∀ i < l.count, ∀ a ∈ [l.cables+3*i,l.cables+3*i+1,l.cables+3*i+2,
    l.labels+l.src m i,l.labels+l.dst m i],
    (¬(l.widths ≤ a ∧ a < l.widths+l.alphabet^2)) ∧ (¬(l.ordinals ≤ a ∧ a < l.ordinals+l.count))
  /-- Cumulative bin widths do not overflow in the selected word size. -/
  volume : ∀ i ≤ l.count, ∀ k, l.prefix m i k < 2^w

/-- An exact prefix image of both output arrays, retaining all other memory. -/
structure Layout.Image (l : Layout) (before : ℕ → ℕ) (j : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Width after the first `j` descriptors. -/
  widths : ∀ k < l.alphabet^2, mem (l.widths+k) = l.prefix before j k
  /-- Ordinal of each completed descriptor. -/
  ordinals : ∀ i < j, mem (l.ordinals+i) = l.ordinal before i
  /-- Contents away from both output arrays. -/
  outside : ∀ x, ¬(l.widths ≤ x ∧ x < l.widths+l.alphabet^2) →
    ¬(l.ordinals ≤ x ∧ x < l.ordinals+l.count) → mem x = before x

/-- The directed ordered-pair index lies inside its square, even for matching labels. -/
theorem Layout.key_lt {l : Layout} {w : ℕ} {m : ℕ → ℕ} (h : l.Fits w m) {i : ℕ} (hi : i < l.count) :
    l.key m i < l.alphabet^2 := by
  have hs := (h.labelsFit i hi (l.src m i) (by simp)).2
  have hd := (h.labelsFit i hi (l.dst m i) (by simp)).2
  calc
    _ < (m (l.labels+l.src m i)+1)*l.alphabet := by dsimp [Layout.key]; rw [Nat.add_mul,one_mul]; omega
    _ ≤ _ := (Nat.mul_le_mul_right _ hs).trans_eq (pow_two l.alphabet).symm

/-- Saving the start and advancing a bin count only for a live crossing. -/
def Layout.store (l : Layout) (before mem : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  if l.src before i = l.dst before i then Function.update mem (l.ordinals+i) 0 else
    let a := l.widths+l.key before i
    Function.update (Function.update mem (l.ordinals+i) (mem a)) a (mem a+l.width before i)

/-- Prefix and ordinal identities are preserved by both genuine native stores. -/
theorem Layout.Image.store {l : Layout} {w j : ℕ} {before mem : ℕ → ℕ} (h : l.Image before j mem)
    (fit : l.Fits w before) (hj : j < l.count) : l.Image before (j+1) (l.store before mem j) := by
  have hkey := l.key_lt fit hj
  constructor
  · intro k hk
    have sep := fit.disjoint k hk j hj
    by_cases hc : l.src before j = l.dst before j
    · simp [Layout.store,hc, Function.update_of_ne sep, h.widths k hk, Layout.prefix, Finset.sum_range_succ]
    · by_cases he : k = l.key before j
      · subst k
        simp [Layout.store,hc,h.widths _ hkey,Layout.prefix,Finset.sum_range_succ]
      · have ha : l.widths+k ≠ l.widths+l.key before j := by omega
        simp [Layout.store,hc,Function.update_of_ne ha,Function.update_of_ne sep,
          h.widths k hk,Layout.prefix,Finset.sum_range_succ,Ne.symm he]
  · intro i hi
    have sep := (fit.disjoint _ hkey i (by omega)).symm
    by_cases eq : i = j
    · subst i
      by_cases hc : l.src before j = l.dst before j <;> simp [Layout.store,Layout.ordinal,hc,Function.update_of_ne sep,h.widths _ hkey]
    · have ha : l.ordinals+i ≠ l.ordinals+j := by omega
      have hv := h.ordinals i (by omega)
      by_cases hc : l.src before j = l.dst before j <;> simp [Layout.store,hc,Function.update_of_ne sep,Function.update_of_ne ha,hv]
  · intro x hx hy
    have hxo : x ≠ l.ordinals+j := by intro he; apply hy; omega
    have hxw : x ≠ l.widths+l.key before j := by intro he; apply hx; omega
    by_cases hc : l.src before j = l.dst before j <;> simp [Layout.store,hc,Function.update_of_ne hxo,
      Function.update_of_ne hxw,h.outside x hx hy]

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeDirectedIntervalInit
section
/-! # Native initialization of the directed cable interval scan

The public setup loads the six pointers and sizes from the frame. A counted loop
clears the entire square table, including equal-label pairs. It makes no writes
to cable ordinals. Their entries are assigned when the scan reaches the cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Load the geometry and scratch configuration, then compute the square table length. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 3,
  readFrame 3 62 63 6, readFrame 4 62 63 7, readFrame 5 62 63 48,
  readFrame 6 62 63 56, readFrame 7 62 63 57, readFrame 8 62 63 58,
  .binary .mul 9 6 6]

private theorem read_eval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState) :
    (readFrame d 62 63 f).fixedEval pub s = ⟨Function.update
      (Function.update (Function.update s.reg 63 f.val) 62 (pub 0+f.val)) d
        (s.mem (pub 0+f.val)), s.mem⟩ := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedEval, Code.evalNat, addressOp,
    Function.update_comm (show (62 : Reg) ≠ 63 by decide)]

private theorem read_safe (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState)
    (w : ℕ) (hf : pub 0+f.val < 2^w) :
    (readFrame d 62 63 f).fixedSafe w pub s := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedSafe, Code.fixedEval,
    Code.safeReadOnly, Code.evalNat, addressOpFits, hf]
  omega

/-- Execute the fixed configuration code from any incoming register bank. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub macros setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  obtain ⟨h3,h4,h5,h6,h7,h8⟩ := fields
  have hs : l.alphabet*l.alphabet < 2^w := by simpa only [pow_two] using fit.squareFit
  have ha := fit.frameFit
  have hf' : readings pub 0 = l.frame := hf
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 58) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    read_safe d f _ _ _ (by rw [hf']; omega)
  apply (Code.runFixed setup pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    constructor
    · intro j hj
      rcases j with ⟨j,hj'⟩
      change j ≤ 9 at hj
      interval_cases j <;>
        simp (config := { decide := true }) [setup, Code.block, read_eval, Code.fixedEval, Code.evalNat,
          addressOp, NatState.ofWords, hf', h3,h4,h5,h6,h7,h8, Layout.regValue, pow_two]
    · simp (config := { decide := true }) [setup, Code.block, read_eval, Code.fixedEval, Code.evalNat,
        NatState.ofWords]
  · simp (config := { decide := true }) [setup, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, read_eval, NatState.ofWords, hf', h6, hs,
      fs _ _ _ (by decide : (6 : Word 8).val ≤ 58), fs _ _ _ (by decide : (7 : Word 8).val ≤ 58),
      fs _ _ _ (by decide : (48 : Word 8).val ≤ 58), fs _ _ _ (by decide : (56 : Word 8).val ≤ 58),
      fs _ _ _ (by decide : (57 : Word 8).val ≤ 58), fs _ _ _ (by decide : (58 : Word 8).val ≤ 58)]
    constructor
    · rintro rfl
      simp at ha
    · omega

/-- Clear one directed label-pair entry on each loop iteration. -/
def clear : Code := .block [
  .copy 13 0, .whileLt 13 9 (.block [.binary .add 14 7 13, .store 14 0, .binary .add 13 13 1])]

private theorem zero_succ (base n : ℕ) (mem : ℕ → ℕ) :
    Function.update (zeroPrefix base n mem) (base+n) 0 = zeroPrefix base (n+1) mem := by
  funext a
  by_cases h : a = base+n
  · simp [h,RoutingISA.zeroPrefix]
  · rw [Function.update_of_ne h]
    have he : (base ≤ a ∧ a < base+n) ↔ (base ≤ a ∧ a < base+(n+1)) := by omega
    simp only [RoutingISA.zeroPrefix, he]

/-- After clearing, all directed widths are zero and the other addresses have their incoming words. -/
theorem run_clear {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m))
    (widthsFit : l.widths+l.alphabet^2 ≤ 2^w) (squareFit : l.alphabet^2 < 2^w) :
    BoundedRun pub macros clear s m (4*l.alphabet^2+2)
      (fun z => l.Ready z ∧ z.mem = zeroPrefix l.widths (l.alphabet^2) (readings m)) := by
  let b := Code.block [.binary .add 14 7 13, .store 14 0, .binary .add 13 13 1]
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 13 = i ∧ z.mem = zeroPrefix l.widths i (readings m)
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 13 = i ∧ z.reg 9 = l.alphabet^2 :=
    ⟨h.2.1, h.1 9 (by decide)⟩
  have step (i : ℕ) (hi : i < l.alphabet^2) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros b u mu 3 (P (i+1)) := by
    let z := NatState.ofWords u mu
    have h0 : z.reg 0 = 0 := h.1 0 (by decide)
    have h1 : z.reg 1 = 1 := h.1 1 (by decide)
    have h7 : z.reg 7 = l.widths := h.1 7 (by decide)
    have h13 : z.reg 13 = i := h.2.1
    have fit : l.widths+i < 2^w := by omega
    have inc : i+1 < 2^w := by omega
    have hs : b.fixedSafe w (readings pub) z := by
      simp (config := { decide := true }) [b, Code.block, Code.fixedSafe, Code.fixedEval,
        Code.safeReadOnly, Code.evalNat, addressOpFits, h1,h7,h13,fit,inc]
    apply (b.runFixed pub macros u mu hs).mono (by decide)
    rintro y rfl
    refine ⟨Layout.Ready.fixed h.1 (c := b) (by decide) _, ?_, ?_⟩
    · change (b.fixedEval (readings pub) z).reg 13 = i+1
      simp (config := { decide := true }) [b, Code.block, Code.fixedEval, Code.evalNat, addressOp,h13,h1]
    · change (b.fixedEval (readings pub) z).mem = _
      simp (config := { decide := true }) [b, Code.block, Code.fixedEval, Code.evalNat, addressOp,h7,h13,h0]
      rw [show z.mem = _ from h.2.2, zero_succ]
  have start := (Code.copy 13 0).runFixed pub macros s m trivial
  have run := start.seq (b := .whileLt 13 9 b) (t := (l.alphabet^2-0)*(3+1)+1) (Q := P (l.alphabet^2))
    (fun u mu hu => run_counted_loop pub macros 13 9 b (l.alphabet^2) 3 P regs step 0 (Nat.zero_le _) u mu (by
      rw [hu]
      refine ⟨Layout.Ready.fixed ready (c := .copy 13 0) (by decide) _, ?_, ?_⟩
      · simp [Code.fixedEval,Code.evalNat, show (NatState.ofWords s m).reg 0 = 0 from ready 0 (by decide)]
      · funext a
        simp [RoutingISA.zeroPrefix, Code.fixedEval, NatState.ofWords]))
  exact run.mono (by change 1+(l.alphabet^2-0)*(3+1)+1 ≤ _; omega) fun _ h => ⟨h.1,h.2.2⟩

/-- Load the geometry configuration and initialize its pair-width scratch array. -/
def init : Code := .seq setup clear

/-- Full native initialization, with the instruction budget uniform in the incoming bank and memory. -/
theorem run_init {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub macros init s m (setup.slots+(4*l.alphabet^2+2))
      (fun z => l.Ready z ∧ z.mem = zeroPrefix l.widths (l.alphabet^2) (readings m)) := by
  apply (run_setup pub macros s m l fit hf fields).seq
  intro u mu hu
  exact (run_clear pub macros l u mu hu.1 fit.widthsFit fit.squareFit).mono le_rfl
    fun z hz => ⟨hz.1, by rw [hz.2, show readings mu = readings m from hu.2]⟩

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeDirectedIntervalPhysical
section
/-! # Physical addresses recovered by the directed interval pass

The physical enumeration skips the internal cables and padding of the processed
directory. Their contribution to every prefix is zero. The native ordinal of
each crossing is therefore its start in the physical slot embedding, even when
distinct endpoint cells have the same product label.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open Physical Crossing

/-- Enumerate the occupied rows of a padded directory in increasing address order. -/
theorem exists_ordered_rows {E : Type*} [Fintype E] {c : ℕ} (addr : E ↪ Fin c) :
    ∃ (ord : E ≃ Fin (Fintype.card E)) (row : Fin (Fintype.card E) ↪o Fin c),
      ∀ e, row (ord e) = addr e := by
  classical
  let s := Finset.univ.map addr
  have hcard : s.card = Fintype.card E := by simp [s]
  let loc (e : E) : s := ⟨addr e, Finset.mem_map.mpr ⟨e, Finset.mem_univ e, rfl⟩⟩
  have hloc : Function.Bijective loc := by
    constructor
    · intro e f h
      exact addr.injective (congrArg Subtype.val h)
    · rintro ⟨r, hr⟩
      obtain ⟨e, _, he⟩ := Finset.mem_map.mp hr
      exact ⟨e, Subtype.ext he⟩
  refine ⟨(Equiv.ofBijective loc hloc).trans (s.orderIsoOfFin hcard).symm.toEquiv,
    s.orderEmbOfFin hcard, fun e => ?_⟩
  change ((s.orderIsoOfFin hcard) ((s.orderIsoOfFin hcard).symm (loc e))).val = addr e
  rw [OrderIso.apply_symm_apply]

/-- Row-major address of a pair in the RAM square. -/
def pairCode {L : Type*} {z : ℕ} (enc : L ↪ Fin z) (u : L × L) : ℕ :=
  (enc u.1).val*z + (enc u.2).val

theorem pairCode_eq {L : Type*} {z : ℕ} (enc : L ↪ Fin z) (u : L × L) :
    pairCode enc u = (finProdFinEquiv (enc u.1,enc u.2)).val := by
  dsimp [pairCode,finProdFinEquiv]
  ac_rfl

/-- Different ordered label pairs have different addresses. -/
theorem pairCode_injective {L : Type*} {z : ℕ} (enc : L ↪ Fin z) :
    Function.Injective (pairCode enc) := by
  intro u v h
  simp only [pairCode_eq] at h
  have hv := finProdFinEquiv.injective (Fin.ext h)
  exact Prod.ext (enc.injective (congrArg Prod.fst hv)) (enc.injective (congrArg Prod.snd hv))

/-- A pair address lies within the native square width table. -/
theorem pairCode_lt {L : Type*} {z : ℕ} (enc : L ↪ Fin z) (u : L × L) :
    pairCode enc u < z^2 := by
  rw [pairCode_eq, pow_two]
  exact (finProdFinEquiv (enc u.1,enc u.2)).isLt

variable {D m n d : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable {N : Network D P bits} {cell : N.Site → Cell}
variable {l : Layout} {before mem : ℕ → ℕ}
variable {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin l.count}
variable {code : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {enc : Label (n+1) d ↪ Fin l.alphabet}

/-- Physical interpretation of the input columns. Rows outside the crossings may
be internal to a cell or zero-width padding. -/
structure PhysicalRows (N : Network D P bits) (cell : N.Site → Cell) (l : Layout)
    (before : ℕ → ℕ) (ord : N.CrossingEdge cell ≃ Fin m) (row : Fin m ↪o Fin l.count)
    (code : Cell ↪ ℕ) (label : Cell → Label (n+1) d) (enc : Label (n+1) d ↪ Fin l.alphabet) : Prop where
  /-- The live row retains both cell names and its width. A zero-width cable
  may instead occupy an internal or empty dummy row. -/
  cable : ∀ i,
    (l.src before (row i) = code (crossSrc N cell (ord.symm i)) ∧
      l.dst before (row i) = code (crossDst N cell (ord.symm i)) ∧
      l.width before (row i) = crossWidth N cell (ord.symm i)) ∨
    ((l.src before (row i) = l.dst before (row i) ∨ l.width before (row i) = 0) ∧
      crossWidth N cell (ord.symm i) = 0)
  /-- The cell table contains the chosen product-label code. -/
  labels : ∀ c, before (l.labels + code c) = (enc (label c)).val
  /-- All positive-width cables between distinct cells occur in the enumeration. -/
  holes : ∀ r : Fin l.count, r ∉ Set.range row →
    l.src before r = l.dst before r ∨ l.width before r = 0

abbrev pairs (N : Network D P bits) (cell : N.Site → Cell) (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) := cablePair ord (crossSrc N cell) (crossDst N cell) label

abbrev widths (N : Network D P bits) (cell : N.Site → Cell) (ord : N.CrossingEdge cell ≃ Fin m) :=
  crossWidth N cell ∘ ord.symm

private def weight (l : Layout) (before : ℕ → ℕ) (key i : ℕ) :=
  if l.src before i ≠ l.dst before i ∧ l.key before i = key then l.width before i else 0

variable (h : PhysicalRows N cell l before ord row code label enc)

include h in
theorem PhysicalRows.columns (i : Fin m) (hw : 0 < crossWidth N cell (ord.symm i)) :
    l.src before (row i) = code (crossSrc N cell (ord.symm i)) ∧
    l.dst before (row i) = code (crossDst N cell (ord.symm i)) ∧
    l.width before (row i) = crossWidth N cell (ord.symm i) :=
  (h.cable i).resolve_right fun z => hw.ne' z.2

include h in
theorem PhysicalRows.live (i : Fin m) (hw : 0 < crossWidth N cell (ord.symm i)) :
    l.src before (row i) ≠ l.dst before (row i) := by
  rw [(h.columns i hw).1, (h.columns i hw).2.1]
  exact fun e => (ord.symm i).property (code.injective e)

include h in
/-- A live row uses the physical endpoint labels in their original order. -/
theorem PhysicalRows.key (i : Fin m) (hw : 0 < crossWidth N cell (ord.symm i)) :
    l.key before (row i) = pairCode enc (cablePair ord (crossSrc N cell) (crossDst N cell) label i) := by
  simp only [Layout.key, (h.columns i hw).1, (h.columns i hw).2.1, h.labels, pairCode, cablePair]

include h in
private theorem PhysicalRows.weight_eq (u : Label (n+1) d × Label (n+1) d) (i : Fin m) :
    weight l before (pairCode enc u) (row i) = binWidth (pairs N cell ord label) (widths N cell ord) u i := by
  by_cases hw : 0 < crossWidth N cell (ord.symm i)
  · simp [weight, h.live i hw, h.key i hw, (pairCode_injective enc).eq_iff, binWidth, (h.columns i hw).2.2]
  · have hz := Nat.eq_zero_of_not_pos hw
    have empty : l.src before (row i) = l.dst before (row i) ∨ l.width before (row i) = 0 :=
      (h.cable i).elim (fun col => Or.inr (col.2.2.trans hz)) And.left
    rcases empty with hs | hs <;> simp [weight,binWidth,widths,hs,hz]

include h in
private theorem PhysicalRows.emptyWeight (k : ℕ) (r : Fin l.count) (hr : r ∉ Set.range row) :
    weight l before k r = 0 := by
  rcases h.holes r hr with eq | zero <;> simp [weight, *]

include h in
/-- The final square table stores the exact physical bit count in each directed label bin. -/
theorem PhysicalRows.image_load (image : l.Image before l.count mem) (u : Label (n+1) d × Label (n+1) d) :
    mem (l.widths + pairCode enc u) =
      load (cablePair ord (crossSrc N cell) (crossDst N cell) label) (crossWidth N cell ∘ ord.symm) u := by
  rw [image.widths _ (pairCode_lt enc u)]
  change (∑ r ∈ Finset.range l.count, weight l before (pairCode enc u) r) = _
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_of_injective row row.injective _ _
    (h.emptyWeight (pairCode enc u)) (fun i => (h.weight_eq u i).symm)).symm

include h in
/-- The start stored at a crossing row equals the physical prefix in the compact cable order. -/
theorem PhysicalRows.image_intervalStart (image : l.Image before l.count mem) (e : Fin m)
    (hw : 0 < crossWidth N cell (ord.symm e)) :
    mem (l.ordinals + (row e).val) =
      intervalStart (cablePair ord (crossSrc N cell) (crossDst N cell) label) (crossWidth N cell ∘ ord.symm) e := by
  let u := pairs N cell ord label e
  rw [image.ordinals _ (row e).isLt, Layout.ordinal, ite_eq_right (h.live e hw), h.key e hw]
  change (∑ r ∈ Finset.range (row e).val, weight l before (pairCode enc u) r) = _
  rw [← Fin.sum_univ_eq_sum_range]
  let earlier (i : Fin e.val) : Fin (row e).val :=
    ⟨(row (Fin.castLE e.isLt.le i)).val, row.strictMono (show Fin.castLE e.isLt.le i < e from i.isLt)⟩
  have inj : Function.Injective earlier := by
    intro i j he
    have hv := congrArg (fun k : Fin (row e).val => k.val) he
    have hr := row.injective (Fin.ext hv : row (Fin.castLE e.isLt.le i) = row (Fin.castLE e.isLt.le j))
    exact Fin.ext (congrArg (fun k : Fin m => k.val) hr)
  apply (Fintype.sum_of_injective earlier inj _ _ ?_ ?_).symm
  · intro r hr
    let x : Fin l.count := ⟨r.val,r.isLt.trans (row e).isLt⟩
    apply h.emptyWeight (pairCode enc u) x
    rintro ⟨j, hj⟩
    have he : row j < row e := hj ▸ r.isLt
    have lt : j < e := row.lt_iff_lt.mp he
    apply hr
    exact ⟨⟨j.val,lt⟩, Fin.ext (congrArg (fun k : Fin l.count => k.val) hj)⟩
  · intro i
    exact (h.weight_eq u (Fin.castLE e.isLt.le i)).symm

include h in
/-- The native RAM values determine the full bin and offset of every real crossing bit. -/
theorem PhysicalRows.packedSlot (image : l.Image before l.count mem) (blocks bc : ℕ) (cap)
    (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let s := packedSlotEmbedding N cell ord label blocks bc cap ⟨e,j⟩
    l.key before (row (ord e)) = pairCode enc s.1 ∧
      s.2.val = mem (l.ordinals + (row (ord e)).val) + j.val := by
  obtain ⟨hp, hs⟩ := packedSlot_address N cell ord label blocks bc cap e j
  have hw : 0 < crossWidth N cell (ord.symm (ord e)) := by
    rw [ord.symm_apply_apply]; exact Nat.zero_lt_of_lt j.isLt
  constructor
  · rw [hp, h.key _ hw, cablePair, ord.symm_apply_apply]
  · exact (h.image_intervalStart image (ord e) hw) ▸ hs

/-- The native directory recovers the incident-row chooser's actual balanced embedding. -/
theorem PhysicalRows.meanPackedSlot [Fintype Cell] [DecidableEq Cell] {A : Type*} [Fintype A]
    (recv : A → Cell) (dataWidth : A → ℕ) (cs : List Cell) (nodup : cs.Nodup)
    (cover : cs.toFinset = Finset.univ) (hd : 0 < d) {bc : ℕ} (hb : 0 < bc) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (rows : PhysicalRows N cell l before ord row code (meanPackedLabel N cell recv dataWidth cs n d hd) enc)
    (image : l.Image before l.count mem) (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let s := meanPackedEmbedding N cell recv dataWidth ord cs nodup cover n d hd hb budget ⟨e,j⟩
    l.key before (row (ord e)) = pairCode enc s.1 ∧
      s.2.val = mem (l.ordinals + (row (ord e)).val) + j.val :=
  rows.packedSlot image _ _ _ e j

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeDirectedIntervalKernel
section
/-! # Native per-cable instruction block for the public cube-packet interval pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Read the two processed cells and their width. Preserve direction, and add the
whole live cable to its ordered-label counter with one native store per result. -/
def cableStep : Code := .block [
  .binary .mul 14 2 13, .binary .add 14 3 14, .load 15 14,
  .binary .add 14 14 1, .load 16 14, .binary .add 14 14 1, .load 17 14,
  .binary .add 18 8 13,
  .ifEq 15 16 (.store 18 0) (.block [
    .binary .add 19 5 15, .load 19 19, .binary .add 20 5 16, .load 20 20,
    .binary .mul 19 19 6, .binary .add 19 19 20, .binary .add 19 7 19,
    .load 20 19, .store 18 20, .binary .add 20 20 17, .store 19 20]),
  .binary .add 13 13 1]

set_option maxHeartbeats 2000000 in
/-- The fixed native instruction block reads this cable's real row and label words,
stores its correct ordered-bin ordinal, and retains every other completed interval. -/
theorem run_cableStep {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i)
    (image : l.Image before i (readings m)) :
    BoundedRun pub macros cableStep s m cableStep.slots (fun z =>
      l.Ready z ∧ z.reg 13 = i+1 ∧ l.Image before (i+1) z.mem) := by
  let z := NatState.ofWords s m
  have r0 : z.reg 0 = 0 := ready 0 (by decide)
  have r1 : z.reg 1 = 1 := ready 1 (by decide)
  have r2 : z.reg 2 = 3 := ready 2 (by decide)
  have r3 : z.reg 3 = l.cables := ready 3 (by decide)
  have r5 : z.reg 5 = l.labels := ready 5 (by decide)
  have r6 : z.reg 6 = l.alphabet := ready 6 (by decide)
  have r7 : z.reg 7 = l.widths := ready 7 (by decide)
  have r8 : z.reg 8 = l.ordinals := ready 8 (by decide)
  have r13 : z.reg 13 = i := idx
  have same (a : ℕ) (ha : a ∈ [l.cables+3*i,l.cables+3*i+1,l.cables+3*i+2,
      l.labels+l.src before i,l.labels+l.dst before i]) : z.mem a = before a :=
    image.outside _ (fit.input i hi a ha).1 (fit.input i hi a ha).2
  have e0 : z.mem (l.cables+3*i) = l.src before i := same _ (by simp)
  have e1 : z.mem (l.cables+3*i+1) = l.dst before i := same _ (by simp)
  have e2 : z.mem (l.cables+3*i+1+1) = l.width before i := same (l.cables+3*i+2) (by simp)
  have ls : z.mem (l.labels+l.src before i) = before (l.labels+l.src before i) := same _ (by simp)
  have ld : z.mem (l.labels+l.dst before i) = before (l.labels+l.dst before i) := same _ (by simp)
  have key := l.key_lt fit hi
  have width := image.widths _ key
  change z.mem (l.widths+l.key before i) = l.prefix before i (l.key before i) at width
  have keyEq : before (l.labels+l.src before i)*l.alphabet+before (l.labels+l.dst before i) = l.key before i := rfl
  have a0 : 3*i < 2^w := by have := fit.cableFit; omega
  have a1 : l.cables+3*i < 2^w := by have := fit.cableFit; omega
  have a2 : l.cables+3*i+1 < 2^w := by have := fit.cableFit; omega
  have a3 : l.cables+3*i+1+1 < 2^w := by have := fit.cableFit; omega
  have ao : l.ordinals+i < 2^w := by have := fit.ordinalsFit; omega
  have ai : i+1 < 2^w := by have := fit.countFit; omega
  have asrc := (fit.labelsFit i hi (l.src before i) (by simp)).1
  have adst := (fit.labelsFit i hi (l.dst before i) (by simp)).1
  have ak : l.key before i < 2^w := key.trans fit.squareFit
  have am : before (l.labels+l.src before i)*l.alphabet < 2^w := by omega
  have aw : l.widths+l.key before i < 2^w := by have := fit.widthsFit; omega
  have updateFits (hc : l.src before i ≠ l.dst before i) :
      z.mem (l.widths+l.key before i)+l.width before i < 2^w := by
    rw [width]
    simpa [Layout.prefix,Finset.sum_range_succ,hc] using fit.volume (i+1) hi (l.key before i)
  have safe : cableStep.fixedSafe w (readings pub) z := by
    by_cases eq : l.src before i = l.dst before i
    · simp (config := {decide := true}) [cableStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r0,r1,r2,r3,r8,r13,e0,e1,e2,
        eq,a0,a1,a2,a3,ai,ao]
    · simp (config := {decide := true}) [cableStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r1,r2,r3,r5,r6,r7,r8,r13,e0,e1,e2,ls,ld,
        keyEq,eq,a0,a1,a2,a3,ai,ao,asrc,adst,ak,am,aw,updateFits eq]
  apply (cableStep.runFixed pub macros s m safe).mono le_rfl
  rintro t rfl
  refine ⟨ready.fixed (c := cableStep) (by decide) _,?_,?_⟩
  · change (cableStep.fixedEval (readings pub) z).reg 13 = i+1
    by_cases eq : l.src before i = l.dst before i <;>
      simp (config := {decide := true}) [cableStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,
        r0,r1,r2,r3,r5,r6,r7,r8,r13,e0,e1,eq]
  have wrote : (cableStep.fixedEval (readings pub) z).mem = l.store before z.mem i := by
    by_cases eq : l.src before i = l.dst before i <;>
      simp (config := {decide := true}) [cableStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,
        r0,r1,r2,r3,r5,r6,r7,r8,r13,e0,e1,e2,ls,ld,keyEq,eq,Layout.store]
  rw [wrote]
  exact image.store fit hi

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeDirectedIntervalTables
section
/-! # Constructing the ordered physical intervals from the chooser's real cable table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open Physical Crossing MeanChoice

/-- Interval layout sharing the chooser's processed three-word table and alphabet. -/
def chooserLayout (t : LabelIndex.Layout) (frame labels widths ordinals : ℕ) : Layout :=
  ⟨frame,t.cables,t.cableCount,labels,t.labels,widths,ordinals⟩

/-- The product label's actual radix code in the public alphabet. -/
def productCode (n d z : ℕ) (h : d^(n+1) = z) : Label (n+1) d ↪ Fin z :=
  (finFunctionFinEquiv.trans (finCongr h)).toEmbedding

private theorem empty_iff (t : LabelIndex.Cable) : LabelIndex.liveWidth t = 0 ↔ t.src = t.dst ∨ t.width = 0 := by
  by_cases h : t.src = t.dst <;> simp [LabelIndex.liveWidth,h]

/-- Numbering the chooser's occupied cable rows in increasing address order
gives a physical interval directory for the actual mean-chosen labels. The
hypotheses describe the sparse traffic table and the resident chooser output. -/
theorem physicalRows_of_chooser {D n d : ℕ} {P : Type*} {bits : P → ℕ} {C : Type}
    [Fintype C] [DecidableEq C] {A : Type*} [Fintype A]
    (N : Network D P bits) (cell : N.Site → C) (recv : A → C) (dataWidth : A → ℕ)
    (t : LabelIndex.Layout) (before : ℕ → ℕ) (ep : LabelIndex.Endpoints t before)
    (cells : C ≃ Fin t.cells) (edges : N.CrossingEdge cell ↪ Fin t.cableCount)
    (data : A ↪ Fin t.deliveryCount) (hd : 0 < d) (hz : d^(n+1) = t.labels)
    (placement : RowPlacement (networkRows N cell recv dataWidth) (LabelIndex.fromTables t before ep)
      cells (edges.sumMap data)) (frame labels widths ordinals : ℕ)
    (assigned : ∀ c, before (labels+(cells c).val) = (tableCodes t before ep (d^(n+1)-1) (cells c)).val) :
    let l := chooserLayout t frame labels widths ordinals
    let cs := (List.finRange t.cells).map cells.symm
    ∃ (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
      (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin l.count),
      (∀ e, row (ord e) = edges e) ∧ PhysicalRows N cell l before ord row
        (cells.toEmbedding.trans Fin.valEmbedding) (meanPackedLabel N cell recv dataWidth cs n d hd)
        (productCode n d t.labels hz) := by
  classical
  obtain ⟨ord,row,loc⟩ := exists_ordered_rows edges
  refine ⟨ord,row,loc,?_,?_,?_⟩
  · intro i
    let e := ord.symm i
    have hi : row i = edges e := by simpa only [e,Equiv.apply_symm_apply] using loc e
    have hval : (row i).val = (edges e).val := congrArg Fin.val hi
    let r := LabelIndex.cableAt t before (edges e)
    have equiv := placement.live (.inl e)
    change rowEquivalent (.cable ⟨r.src,_⟩ ⟨r.dst,_⟩ (LabelIndex.liveWidth r))
      (.cable (cells (crossSrc N cell e)) (cells (crossDst N cell e)) (crossWidth N cell e)) at equiv
    change (before (t.cables+3*(row i).val) = _ ∧ before (t.cables+3*(row i).val+1) = _ ∧
      before (t.cables+3*(row i).val+2) = _) ∨
      ((before (t.cables+3*(row i).val) = before (t.cables+3*(row i).val+1) ∨
        before (t.cables+3*(row i).val+2) = 0) ∧ _)
    rw [hval,Nat.mul_comm 3]
    change (r.src = (cells (crossSrc N cell e)).val ∧ r.dst = (cells (crossDst N cell e)).val ∧
      r.width = crossWidth N cell e) ∨ ((r.src = r.dst ∨ r.width = 0) ∧ crossWidth N cell e = 0)
    rcases equiv with he | ⟨hr,hw⟩
    · obtain ⟨hs,ht,hw⟩ := Traffic.cable.inj he
      have a := congrArg (fun j : Fin t.cells => j.val) hs
      have b := congrArg (fun j : Fin t.cells => j.val) ht
      have distinct : r.src ≠ r.dst := by
        intro eq
        exact e.property (cells.injective (Fin.ext (a.symm.trans (eq.trans b))))
      exact Or.inl ⟨a,b,by simpa only [LabelIndex.liveWidth,ite_eq_right distinct] using hw⟩
    · exact Or.inr ⟨(empty_iff r).mp hr,hw⟩
  · intro c
    rw [← decoded_tableCodes N cell recv dataWidth t before ep cells placement n d hd c]
    change before (labels+(cells c).val) = (finFunctionFinEquiv (finFunctionFinEquiv.symm _)).val
    rw [Equiv.apply_symm_apply]
    exact assigned c
  · intro r hr
    have hx : Sum.inl r ∉ Set.range (edges.sumMap data) := by
      rintro ⟨e|a,he⟩
      · exact hr ⟨ord e,(loc e).trans (Sum.inl.inj he)⟩
      · cases he
    have hz := placement.unused (.inl r) hx
    change LabelIndex.liveWidth (LabelIndex.cableAt t before r) = 0 at hz
    simpa only [Layout.src,Layout.dst,Layout.width,chooserLayout,LabelIndex.cableAt,Nat.mul_comm 3]
      using (empty_iff _).mp hz

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeDirectedIntervalPass
section
/-! # Native scan of all processed cable descriptors in their public row order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Scan only cable rows, independently of their widths. -/
def cablePass : Code := .block [.copy 13 0,.whileLt 13 4 cableStep]

/-- The native pass consumes one fixed block per input descriptor and leaves the
entire directed width and ordinal image in RAM. It accepts empty directories. -/
theorem run_cablePass {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) (s : Bank w) (m : Memory w)
    (ready : l.Ready (.ofWords s m)) (image : l.Image before 0 (readings m)) :
    BoundedRun pub macros cablePass s m (2+l.count*(cableStep.slots+1))
      (fun z => l.Ready z ∧ l.Image before l.count z.mem) := by
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 13 = i ∧ l.Image before i z.mem
  have regs (i : ℕ) (z : NatState) (hz : P i z) : z.reg 13 = i ∧ z.reg 4 = l.count :=
    ⟨hz.2.1,hz.1 4 (by decide)⟩
  have step (i : ℕ) (hi : i < l.count) (s : Bank w) (m : Memory w) (hz : P i (.ofWords s m)) :
      BoundedRun pub macros cableStep s m cableStep.slots (P (i+1)) :=
    run_cableStep pub macros l before fit hi s m hz.1 hz.2.1 hz.2.2
  have init := (Code.copy 13 0).runFixed pub macros s m trivial
  have run := init.seq (b := .whileLt 13 4 cableStep) (t := (l.count-0)*(cableStep.slots+1)+1) (Q := P l.count)
    (fun u mu hu => run_counted_loop pub macros 13 4 cableStep l.count cableStep.slots P regs step
      0 (Nat.zero_le _) u mu (by
        rw [hu]
        exact ⟨ready.fixed (c := .copy 13 0) (by decide) _,ready 0 (by decide),image⟩))
  exact run.mono (by change 1+((l.count-0)*(cableStep.slots+1)+1) ≤ _; rw [Nat.sub_zero]; omega) fun _ h => ⟨h.1,h.2.2⟩

/-- The cleared square array is the image of the empty prefix, with arbitrary previous memory. -/
theorem cleared_image (l : Layout) (before : ℕ → ℕ) :
    l.Image before 0 (zeroPrefix l.widths (l.alphabet^2) before) := by
  constructor
  · intro k hk
    simp [RoutingISA.zeroPrefix,Layout.prefix,hk]
  · intro i hi
    omega
  · intro x hx _
    simp [RoutingISA.zeroPrefix,hx]

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeDirectedIntervalPrepare
section
/-! # Setting up and running the directed interval pass on the real public frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Complete native program for the ordered-pair intervals at the beginning of Section 8.2. -/
def prepare : Code := .seq init cablePass

/-- Exact postcondition and a linear cost in the square label array and number of
cable descriptors. The cost is independent of the sum of the cable widths. -/
theorem run_prepare {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub macros prepare s m (setup.slots + (4*l.alphabet^2+2) + (2+l.count*(cableStep.slots+1)))
      (fun z => l.Ready z ∧ l.Image (readings m) l.count z.mem) := by
  apply (run_init pub macros l s m fit hf fields).seq
  intro u mu hu
  exact run_cablePass pub macros l (readings m) fit u mu hu.1 (by rw [show readings mu = _ from hu.2]; exact cleared_image l _)

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterSingleton
section
/-! # Native scatter from a classified singleton row

The chosen symbol row is diagonal precisely when its singleton bits are
private to one group. Otherwise the shared suffix supplies the bits. A row
contains the runtime block count times the fixed block width, and the native
setup calculates its destination from the two actual label codes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The endpoint label codes occupy registers 24 and 25, and 21 holds the interval length.
The product alphabet and singleton bank are read from their physical frame positions. -/
def startSingle : Code := .block [
  readFrame 55 62 63 56,readFrame 56 62 63 88,.constant 59 1,
  .binary .mul 38 24 55,.binary .add 38 38 25,.binary .mul 38 38 21,
  .binary .add 38 38 56,.binary .add 57 38 21]

/-- Row-major destination of the entire singleton family. -/
def singleBase (bank alphabet len u v : ℕ) := bank+(u*alphabet+v)*len

private theorem frame_safe (d : Reg) (f : Word 8) (pub : Arg → ℕ) (st : NatState)
    (w : ℕ) (hf : pub 0+f.val < 2^w) :
    (readFrame d 62 63 f).fixedSafe w pub st := by
  simp (config := {decide := true}) [readFrame,Code.block,Code.fixedSafe,Code.fixedEval,
    Code.safeReadOnly,Code.evalNat,addressOpFits,hf]
  omega

private theorem frame_eval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (st : NatState) :
    (readFrame d 62 63 f).fixedEval pub st = ⟨Function.update
      (Function.update (Function.update st.reg 63 f.val) 62 (pub 0+f.val)) d
        (st.mem (pub 0+f.val)), st.mem⟩ := by
  simp (config := {decide := true}) [readFrame,Code.block,Code.fixedEval,Code.evalNat,addressOp,
    Function.update_comm (show (62 : Reg) ≠ 63 by decide)]

/-- The concrete frame reads and mixed-radix multiplication produce the exact start/end sentinels. -/
theorem startSingle_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (bank alphabet len u v : ℕ) (ru : readings r 24 = u) (rv : readings r 25 = v) (rl : readings r 21 = len)
    (alphabetAt : readings m ((pub 0).val+56) = alphabet) (bankAt : readings m ((pub 0).val+88) = bank)
    (frameFit : (pub 0).val+88 < 2^w) (keyFit : u*alphabet+v < 2^w)
    (destFit : singleBase bank alphabet len u v+len < 2^w) :
    ∃ es t, Runs pub mac startSingle r m es t m ∧ traceCost es ≤ startSingle.slots ∧
      t 38 = word w (singleBase bank alphabet len u v) ∧
      t 57 = word w (singleBase bank alphabet len u v+len) ∧ t 59 = 1 ∧
      ∀ j : Reg, j ∉ ([38,55,56,57,59,62,63] : List Reg) → t j = r j := by
  let st := NatState.ofWords r m
  have hz : readings m (readings pub 0 + 56) = alphabet := alphabetAt
  have hb : readings m (readings pub 0 + 88) = bank := bankAt
  have ha (z : NatState) := frame_safe (55 : Reg) (56 : Word 8) (readings pub) z w (by change (pub 0).val+56 < _; omega)
  have ha' (z : NatState) := frame_safe (56 : Reg) (88 : Word 8) (readings pub) z w frameFit
  have hdest : bank+(u*alphabet+v)*len+len < 2^w := destFit
  have safe : startSingle.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [startSingle,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.evalNat,Code.safeReadOnly,addressOpFits,addressOp,ha,ha',frame_eval,st,NatState.ofWords,hz,hb,
      ru,rv,rl]
    have small : w ≠ 0 := by rintro rfl; simp at frameFit
    omega
  obtain ⟨es,t,mt,run,cost,post⟩ := startSingle.runFixed pub mac r m safe
  have out : readings mt = readings m := by
    have hm := congrArg NatState.mem post
    simpa (config := {decide := true}) [startSingle,Code.block,Code.fixedEval,frame_eval,NatState.ofWords] using hm
  have eq : mt = m := funext fun j => Fin.ext (congrFun out j)
  subst mt
  have bankRead (j : Reg) := congrArg (fun z : NatState => z.reg j) post
  have read38 : (t 38).val = singleBase bank alphabet len u v := by
    change readings t 38 = _
    have eq := bankRead 38
    simp (config := {decide := true}) [startSingle,Code.block,Code.fixedEval,Code.evalNat,
      frame_eval,addressOp,NatState.ofWords,hz,hb,ru,rv,rl] at eq
    simpa only [singleBase,Nat.add_comm bank] using eq
  have read57 : (t 57).val = singleBase bank alphabet len u v+len := by
    change readings t 57 = _
    have eq := bankRead 57
    simp (config := {decide := true}) [startSingle,Code.block,Code.fixedEval,Code.evalNat,
      frame_eval,addressOp,NatState.ofWords,hz,hb,ru,rv,rl] at eq
    simpa only [singleBase,Nat.add_comm bank] using eq
  have read59 : (t 59).val = 1 := by
    change readings t 59 = 1
    simpa (config := {decide := true}) [startSingle,Code.block,Code.fixedEval,Code.evalNat,frame_eval,NatState.ofWords] using bankRead 59
  refine ⟨es,t,run,cost,Fin.ext (read38.trans (word_val _ _ (by omega)).symm),
    Fin.ext (read57.trans (word_val _ _ destFit).symm),Fin.ext (read59.trans (word_val _ 1 (by omega)).symm),?_⟩
  intro j hj
  simp at hj
  apply Fin.ext
  change readings t j = readings r j
  simpa [startSingle,Code.block,Code.fixedEval,Code.evalNat,frame_eval,Function.update,hj,NatState.ofWords] using bankRead j

/-- The native branch uses one private bit per singleton on a diagonal symbol row and
copies the crossing suffix in the same ordinal order on an off-diagonal row. -/
def singleBody : Code := .ifEq 14 15 (.whileLt 38 57 Mode.privateBit.code) (.whileLt 38 57 Mode.crossing.code)

/-- Scatter one classified singleton family into its actual bank interval. -/
def scatterSingle : Code := .seq startSingle singleBody

/-- Both the forward and reverse descriptions of the singleton family use the
same native chronological trace. The shared interval contributes no private choices. -/
theorem singleBody_iff (len start : ℕ) (r : Bank w) (m : Memory w)
    (one : r 59 = 1) (cur : r 38 = word w start) (stop : r 57 = word w (start+len))
    (fits : start+len < 2^w) {es t mt} :
    Runs pub mac singleBody r m es t mt ↔
      ∃ ds : List Digit, ds.map Digit.mode = List.replicate len
        (if r 14 = r 15 then Mode.privateBit else Mode.crossing) ∧
        es = tick w :: walkTrace ds r m ∧ t = (result ds r m).bank ∧ mt = (result ds r m).mem := by
  by_cases same : r 14 = r 15
  all_goals
    simp only [same,ite_true,ite_false]
    constructor
    · intro run
      cases run with
      | atom ha _ _ => cases ha
      | ifEq branch =>
        simp only [same,ite_true,ite_false] at branch
        obtain ⟨ds,hs,rfl,ht,hm⟩ := (walk_iff _ len start r m one cur stop fits).mp branch
        exact ⟨ds,hs,rfl,ht,hm⟩
    · rintro ⟨ds,hs,rfl,ht,hm⟩
      apply Runs.ifEq
      simp only [same,ite_true,ite_false]
      exact (walk_iff _ len start r m one cur stop fits).mpr ⟨ds,hs,rfl,ht,hm⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterRawSingletonFrame
section
/-! # Write confinement for singleton scatters on arbitrary routed words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA RoutingISA.CellDispatch VPVNP.BurstRAM DiagonalResidueRAM
/-- Inverting a real singleton family scatter gives its exact write interval without
any precondition on the routed source. -/
theorem scatterSingle_raw_outside {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r : Bank w} {m : Memory w} {es t mt} (bank alphabet len u v : ℕ)
    (ru : readings r 24 = u) (rv : readings r 25 = v) (rl : readings r 21 = len)
    (alphabetAt : readings m ((pub 0).val+56) = alphabet) (bankAt : readings m ((pub 0).val+88) = bank)
    (frameFit : (pub 0).val+88 < 2^w) (keyFit : u*alphabet+v < 2^w)
    (destFit : singleBase bank alphabet len u v+len < 2^w) (run : Runs pub mac scatterSingle r m es t mt) :
    ∀ x, x < singleBase bank alphabet len u v ∨ singleBase bank alphabet len u v+len ≤ x → mt x = m x := by
  obtain ⟨_,r',m',_,_,init,body⟩ := seq_split run
  obtain ⟨_,z,native,_,dst,stop,one,_⟩ := startSingle_run pub mac r m bank alphabet len u v ru rv rl
    alphabetAt bankAt frameFit keyFit destFit
  obtain ⟨_,rfl,rfl⟩ := native.unique_of_deterministic (by decide) init
  obtain ⟨ds,modes,_,_,image⟩ := (singleBody_iff len _ z m one dst stop destFit).mp body
  have size : ds.length = len := by simpa only [List.length_map,List.length_replicate] using congrArg List.length modes
  intro x hx
  rw [image]
  exact (result_frame ds z m _ one dst (size ▸ destFit.le)).2.2.1 x (size ▸ hx)

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterLayout
section
/-! # Actual public pointers for restoring each cell's external cable inputs

The directed-bin prefix and the canonical pair metadata determine the source.
The supplied two-sided physical slot directory determines the destination.
A team touches a bit only at a crossing endpoint of a cell that it owns.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Physical bases and sizes of the inputs to the final host-cable scatter. -/
structure Layout where
  /-- Common public frame. -/
  frame : ℕ
  /-- Three-word cable directory. -/
  cables : ℕ
  /-- Number of cable rows. -/
  count : ℕ
  /-- Per-cell chosen label. -/
  labels : ℕ
  /-- Number of product-alphabet labels. -/
  alphabet : ℕ
  /-- Within-bin starting ordinal per cable. -/
  ordinals : ℕ
  /-- Two words per cell, its owner and external bit-bank base. -/
  cells : ℕ
  /-- Two relative external offsets per cable, in source/destination order. -/
  relative : ℕ
  /-- Kind, first packet and antipodal vertex number per ordered label pair. -/
  pairs : ℕ
  /-- Base of the padded singleton bit array. -/
  singles : ℕ
  /-- Base of the packet bit banks. -/
  packets : ℕ
  /-- Number of blocks per directed pair. -/
  blocks : ℕ
  /-- Fixed block width. -/
  bc : ℕ
  /-- Uniform packet bank width. -/
  bankWidth : ℕ
  /-- Number of selector bits before the demand-end slots. -/
  selectorWidth : ℕ
  /-- Executing physical team. -/
  team : ℕ

/-- Persistent native registers occupied by the public configuration. -/
def Layout.regValue (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => l.cables | 5 => l.count | 6 => l.labels
  | 7 => l.alphabet | 8 => l.ordinals | 9 => l.cells | 10 => l.relative | 11 => l.pairs | 12 => l.singles
  | 24 => l.packets | 25 => l.blocks | 26 => l.bc | 27 => l.bankWidth | 28 => l.selectorWidth | 29 => l.team
  | _ => 0

/-- Configuration words already loaded from the public frame. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  ∀ j : Reg, (j.val ≤ 12 ∨ 24 ≤ j.val ∧ j.val ≤ 29) → z.reg j = l.regValue j.val

/-- Endpoint cell in the real cable directory. -/
def Layout.cell (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) := m (l.cables+3*i+side.toNat)

/-- Width of the real cable. -/
def Layout.width (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i+2)

/-- The directed ordered-label key read from the two chosen labels. -/
def Layout.key (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  m (l.labels+l.cell m i false)*l.alphabet+m (l.labels+l.cell m i true)

/-- The corresponding endpoint's physical owner. -/
def Layout.owner (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) := m (l.cells+2*l.cell m i side)

/-- Test before entering the bit loop, retaining arbitrary padding rows and internal cell cables. -/
def Layout.Owned (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) : Prop :=
  l.width m i ≠ 0 ∧ l.cell m i false ≠ l.cell m i true ∧ l.owner m i side = l.team

instance (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) : Decidable (l.Owned m i side) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The absolute start of this cable's exterior interval in its endpoint's cell. -/
def Layout.dest (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) :=
  m (l.cells+2*l.cell m i side+1) + m (l.relative+2*i+side.toNat)

/-- Read the appropriate singleton slot or packet's antipodal demand end, using the
within-pair ordinal, packet block division and the two public endpoint orientations. -/
def Layout.source (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) (j : ℕ) :=
  let k := l.key m i
  let a := l.pairs+3*k
  let ord := m (l.ordinals+i)+j
  if m a = 0 then l.singles + k*(l.blocks*l.bc) + ord else
    l.packets+(m (a+1)+ord/l.bc)*l.bankWidth+l.selectorWidth+
      (2*m (a+2)+side.toNat)*l.bc+ord%l.bc

/-- Header and metadata reads needed before the bit loop. -/
def Layout.rowReads (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) : List ℕ :=
  let c := l.cell m i side
  let a := l.pairs+3*l.key m i
  [l.cables+3*i,l.cables+3*i+1,l.cables+3*i+2,l.cells+2*c,l.cells+2*c+1,
   l.relative+2*i+side.toNat,l.labels+l.cell m i false,l.labels+l.cell m i true,
   l.ordinals+i,a,a+1,a+2]

/-- Input metadata and source-bit addresses whose initial values are retained throughout the pass. -/
def Layout.Input (l : Layout) (m : ℕ → ℕ) (a : ℕ) : Prop :=
  ∃ i < l.count, ∃ side : Bool, a ∈ l.rowReads m i side ∨
    (l.Owned m i side ∧ ∃ j < l.width m i, a = l.source m i side j)

/-- Memory agrees with the input on all future directory and bit-source reads. -/
def Layout.Frozen (l : Layout) (before mem : ℕ → ℕ) : Prop :=
  ∀ a, l.Input before a → mem a = before a

/-- One endpoint pass copies only its actual contiguous interval. -/
def Layout.copyEnd (l : Layout) (before mem : ℕ → ℕ) (i : ℕ) (side : Bool) (a : ℕ) :=
  if l.Owned before i side ∧ l.dest before i side ≤ a ∧ a < l.dest before i side+l.width before i
  then before (l.source before i side (a-l.dest before i side)) else mem a

/-- Entire memory after scanning the first `i` cables and visiting both endpoints. -/
def Layout.prefix (l : Layout) (before : ℕ → ℕ) : ℕ → (ℕ → ℕ)
  | 0 => before
  | i+1 => l.copyEnd before (l.copyEnd before (l.prefix before i) i false) i true

/-- Count of physical bit copies at an endpoint, including zero copies for nonowned or internal cables. -/
def Layout.bits (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) :=
  if l.Owned m i side then l.width m i else 0

/-- Total bit work is the incident width of crossing endpoints assigned to this team. -/
def Layout.incident (l : Layout) (m : ℕ → ℕ) :=
  ∑ i ∈ Finset.range l.count, (l.bits m i false + l.bits m i true)

/-- Finite word and separation conditions for the native cable pass. The source bits
and dynamic metadata avoid the written external interval of every owned endpoint. -/
structure Layout.Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Positive block and packet width allow the native division and products. -/
  positive : 0 < l.bc ∧ 0 < l.bankWidth
  /-- The loop's terminal counter fits. -/
  countFit : l.count < 2^w
  /-- The three-word directory fits. -/
  directory : l.cables+3*l.count ≤ 2^w
  /-- The selected owner's table is readable even for nonowned live endpoints. -/
  ownerFit : ∀ i < l.count, ∀ side, l.width m i ≠ 0 → l.cell m i false ≠ l.cell m i true →
    l.cells+2*l.cell m i side < 2^w
  /-- Metadata reads of owned endpoints fit. -/
  rowFit : ∀ i < l.count, ∀ side, l.Owned m i side → ∀ a ∈ l.rowReads m i side, a < 2^w
  /-- Absolute source address of every copied bit fits. -/
  sourceFit : ∀ i < l.count, ∀ side, l.Owned m i side → ∀ j < l.width m i, l.source m i side j < 2^w
  /-- Padded bin stride and the starting-ordinal counter fit even at zero key. -/
  stride : l.blocks*l.bc < 2^w
  /-- Starting ordinal plus the occupied width stays in the padded interval. -/
  ordFit : ∀ i < l.count, ∀ side, l.Owned m i side → m (l.ordinals+i)+l.width m i ≤ l.blocks*l.bc
  /-- Each written interval is addressable. -/
  destFit : ∀ i < l.count, ∀ side, l.Owned m i side → l.dest m i side+l.width m i ≤ 2^w
  /-- All metadata and source bits lie outside every actual write interval. -/
  disjoint : ∀ i < l.count, ∀ side, l.Owned m i side → ∀ a, l.Input m a →
    a < l.dest m i side ∨ l.dest m i side+l.width m i ≤ a

/-- One copied destination interval preserves every immutable metadata and source word. -/
theorem Layout.Frozen.copyEnd {l : Layout} {w i : ℕ} {before mem : ℕ → ℕ} (h : l.Frozen before mem)
    (fit : l.Fits w before) (hi : i < l.count) (side : Bool) : l.Frozen before (l.copyEnd before mem i side) := by
  intro a ha
  by_cases ho : l.Owned before i side
  · have hx := fit.disjoint i hi side ho a ha
    simp only [Layout.copyEnd,ho,true_and]
    rw [ite_eq_right (by omega)]
    exact h a ha
  · simp only [Layout.copyEnd,ho,false_and,ite_false]
    exact h a ha

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterRows
section
/-! # Native row and owner tests before entering the per-bit host scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The public registers and the outer index survive the read-only address stages. -/
def KeepsDirectory (c : Code) : Prop := ∀ j : Reg,
  (j.val ≤ 13 ∨ 24 ≤ j.val ∧ j.val ≤ 29) → c.keeps j = true

set_option maxHeartbeats 2000000 in
instance (c : Code) : Decidable (KeepsDirectory c) := by
  unfold KeepsDirectory
  infer_instance

/-- Extend a bounded run with the configuration and index retained by its actual instruction sequence. -/
theorem keep_directory {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {l : Layout} {i cost : ℕ} {P : NatState → Prop} {s : Bank w} {m : Memory w}
    (run : BoundedRun pub macros c s m cost P) (hk : KeepsDirectory c)
    (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i) :
    BoundedRun pub macros c s m cost (fun z => l.Ready z ∧ z.reg 13 = i ∧ P z) := by
  obtain ⟨es,t,mt,hr,hc,hpost⟩ := run
  refine ⟨es,t,mt,hr,hc,?_,?_,hpost⟩
  · intro j hj
    have keep := hr.keepsReg (hk j (by omega))
    exact (congrArg Fin.val keep).trans (ready j hj)
  · exact (congrArg Fin.val (hr.keepsReg (hk 13 (by decide)))).trans idx

/-- Load both cells and the width from the actual three-word record. -/
def readRow : Code := .block [
  .binary .mul 30 3 13,.binary .add 30 4 30,.load 31 30,
  .binary .add 30 30 1,.load 32 30,.binary .add 30 30 1,.load 15 30]

/-- Actual input columns resident before a team decides whether it owns this endpoint. -/
structure Header (l : Layout) (before : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop where
  /-- Stable configuration and row index. -/
  ready : l.Ready z
  /-- Current physical cable row. -/
  index : z.reg 13 = i
  /-- Actual width and both old cell numbers. -/
  fields : z.reg 15 = l.width before i ∧ z.reg 31 = l.cell before i false ∧ z.reg 32 = l.cell before i true

/-- Every address in this row's physical input list still contains its original word. -/
theorem Layout.Frozen.read {l : Layout} {before mem : ℕ → ℕ} (f : l.Frozen before mem) {i : ℕ}
    (hi : i < l.count) (side : Bool) (x : ℕ) (hx : x ∈ l.rowReads before i side) :
    mem x = before x := f x ⟨i,hi,side,Or.inl hx⟩

/-- The actual native descriptor read returns the untouched source, destination and width words. -/
theorem run_readRow {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i)
    (frozen : l.Frozen before (readings m)) :
    BoundedRun pub macros readRow s m readRow.slots (fun z => Header l before i z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  have r1 : z.reg 1 = 1 := ready 1 (by decide)
  have r3 : z.reg 3 = 3 := ready 3 (by decide)
  have r4 : z.reg 4 = l.cables := ready 4 (by decide)
  have r13 : z.reg 13 = i := idx
  have rsrc : z.mem (l.cables+3*i) = l.cell before i false := frozen.read hi false _ (by simp [Layout.rowReads])
  have rdst : z.mem (l.cables+3*i+1) = l.cell before i true := frozen.read hi false _ (by simp [Layout.rowReads])
  have rwid : z.mem (l.cables+3*i+1+1) = l.width before i := frozen.read hi false (l.cables+3*i+2) (by simp [Layout.rowReads])
  have safe : readRow.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [readRow,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,r1,r3,r4,r13]
    have := fit.directory
    omega
  have base := keep_directory (readRow.runFixed pub macros s m safe) (by decide) ready idx
  apply base.mono le_rfl
  rintro _ ⟨hready,hi',rfl⟩
  change Header l before i (readRow.fixedEval (readings pub) z) ∧ (readRow.fixedEval (readings pub) z).mem = z.mem
  refine ⟨⟨hready,hi',?_⟩,?_⟩ <;>
    simp (config := {decide := true}) [readRow,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      r1,r3,r4,r13,rsrc,rdst,rwid]

/-- The real cell-owner lookup uses the first word of the two-word per-cell directory. -/
def readOwner (side : Bool) : Code := .block [
  .copy 33 (if side then 32 else 31), .binary .mul 34 2 33,.binary .add 34 9 34,.load 35 34]

/-- Resident header and owner address, before the conditional branch. -/
structure Owner (l : Layout) (before : ℕ → ℕ) (i : ℕ) (side : Bool) (z : NatState) extends Header l before i z where
  /-- Pointer to this cell's two-word owner and bit-bank entry. -/
  pointer : z.reg 34 = l.cells+2*l.cell before i side
  /-- Actual team read from the pointed cell. -/
  owner : z.reg 35 = l.owner before i side

/-- Executing the live row's owner lookup does not visit any of its bits. -/
theorem run_readOwner {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count) (side : Bool)
    (s : Bank w) (m : Memory w) (head : Header l before i (.ofWords s m)) (frozen : l.Frozen before (readings m))
    (nonzero : l.width before i ≠ 0) (cross : l.cell before i false ≠ l.cell before i true) :
    BoundedRun pub macros (readOwner side) s m (readOwner side).slots (fun z => Owner l before i side z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  have r2 : z.reg 2 = 2 := head.ready 2 (by decide)
  have r9 : z.reg 9 = l.cells := head.ready 9 (by decide)
  have r15 : z.reg 15 = l.width before i := head.fields.1
  have r31 : z.reg 31 = l.cell before i false := head.fields.2.1
  have r32 : z.reg 32 = l.cell before i true := head.fields.2.2
  have ptr := fit.ownerFit i hi side nonzero cross
  have rmem : z.mem (l.cells+2*l.cell before i side) = l.owner before i side := frozen.read hi side _ (by simp [Layout.rowReads])
  have safe : (readOwner side).fixedSafe w (readings pub) z := by
    cases side <;> simp (config := {decide := true}) [readOwner,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,r2,r9,r31,r32] <;> omega
  have base := keep_directory ((readOwner side).runFixed pub macros s m safe) (by cases side <;> decide) head.ready head.index
  apply base.mono le_rfl
  rintro _ ⟨hready,hidx,rfl⟩
  change Owner l before i side ((readOwner side).fixedEval (readings pub) z) ∧ ((readOwner side).fixedEval (readings pub) z).mem = z.mem
  refine ⟨⟨⟨hready,hidx,?_⟩,?_,?_⟩,?_⟩
  all_goals cases side <;> simp (config := {decide := true}) [readOwner,Code.block,Code.fixedEval,Code.evalNat,
    addressOp,r2,r9,r15,r31,r32,rmem]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterCoupling
section
/-! # The checked bit loop reads the actual directed-bin and endpoint descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The concrete field values for a cable end in the real directory. -/
def Layout.cached (l : Layout) (before : ℕ → ℕ) (i : ℕ) (side : Bool) : BitFields :=
  let k := l.key before i
  let a := l.pairs+3*k
  ⟨l.width before i,k,before (l.ordinals+i),before a,before (a+1),before (a+2),side.toNat,
    l.dest before i side,l.singles,l.packets,l.blocks,l.bc,l.bankWidth,l.selectorWidth⟩

/-- Each cached source address is exactly the singleton or packet address of the real bit. -/
theorem Layout.cached_source (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) (j : ℕ) :
    (l.cached m i side).source j = l.source m i side j := rfl

/-- The word bounds for the native inner loop follow from the actual allocated addresses. -/
theorem Layout.Fits.cached {l : Layout} {before : ℕ → ℕ} {w i : ℕ} (fit : l.Fits w before)
    (hi : i < l.count) {side : Bool} (owned : l.Owned before i side) : (l.cached before i side).Fits w := by
  let f := l.cached before i side
  have room (j : ℕ) (hj : j < f.width) : f.source j < 2^w := fit.sourceFit i hi side owned j hj
  have pos : 0 < f.bankWidth := fit.positive.2
  have bc : 0 < f.bc := fit.positive.1
  change f.Fits w
  refine ⟨(fit.ordFit i hi side owned).trans fit.stride.le,fit.destFit i hi side owned,
    fun _ => fit.stride,fun _ _ => bc,?_,?_,room⟩
  · intro j hj hk
    have h := room j hj
    simp only [BitFields.source,ite_eq_right hk] at h
    have hle := Nat.le_mul_of_pos_right (f.first+(f.start+j)/f.bc) pos
    omega
  · intro hk hw
    have h := room 0 hw
    simp only [BitFields.source,ite_eq_right hk] at h
    have hle := Nat.le_mul_of_pos_right (2*f.vertex+f.side) bc
    omega

/-- Sources are outside this owned write interval. -/
theorem Layout.Fits.source_outside {l : Layout} {before : ℕ → ℕ} {w i : ℕ} (fit : l.Fits w before)
    (hi : i < l.count) {side : Bool} (owned : l.Owned before i side) (j : ℕ) (hj : j < l.width before i) :
    l.source before i side j < l.dest before i side ∨
      l.dest before i side+l.width before i ≤ l.source before i side j :=
  fit.disjoint i hi side owned _ ⟨i,hi,side,Or.inr ⟨owned,j,hj,rfl⟩⟩

/-- The image of an owned native bit copy restores the original sources, including
after previous cells have already populated their own external banks. -/
theorem Layout.Frozen.image_eq {l : Layout} {before mem : ℕ → ℕ} {i : ℕ} {side : Bool}
    (frozen : l.Frozen before mem) (hi : i < l.count) (owned : l.Owned before i side) :
    (l.cached before i side).image mem (l.width before i) = l.copyEnd before mem i side := by
  funext a
  simp only [BitFields.image,Layout.copyEnd,owned,true_and]
  change (if l.dest before i side ≤ a ∧ a < l.dest before i side+l.width before i then
    mem (l.source before i side (a-l.dest before i side)) else mem a) = _
  split_ifs with hx
  · have hj : a-l.dest before i side < l.width before i := by omega
    exact frozen _ ⟨i,hi,side,Or.inr ⟨owned,_,hj,rfl⟩⟩
  · rfl

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P058
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteEndpointRuns
section


/-!
# Exact physical endpoint bounds and record-buffer preservation

A computed processor exit uses its actual register words and the candidate
already present on its incident successor port. Validation preserves every
stack of the signed instruction loop, including the records still to be sorted.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamLocalClock TeamPrivateFragment

variable {w p r k a m g d : ℕ} {Q Γ : Type}

private theorem finish_ready (base : Stacks (Port r k d)) (core : Stacks (TeamLocalClock.Port r k))
    (hclock : ∀ i, base (.site (.clock i)) = core i) (payload : base .payload = [])
    (tmp : base .tmp = []) :
    base ∘ finish = Finish.bank core [] (base .outgoing) := by
  funext u
  cases u <;> first | rfl | exact hclock _ | exact payload | exact tmp

private theorem finish_site (base : Stacks (Port r k d)) (next : Stacks (Finish.Port r k))
    (clock : ∀ i, next (.clock i) = base (.site (.clock i))) (u : TeamSite.Port r k d) :
    installStacks finish base next (.site u) = base (.site u) := by
  cases u with
  | clock i => exact (installStacks_at finish_injective base next (.clock i)).trans (clock i)
  | _ => apply installStacks_outside; intro x; cases x <;> simp [finish]

/-- The Boolean condition tested by the endpoint's physical rows for the actual successor stream. -/
def valid (mode : Finish.Mode p) (last : Bool) (regs : Fin r → Word w) (elapsed : Word w)
    (candidate : List Bool) : Bool :=
  if last then mode.halted else decide ((Finish.frame mode regs elapsed).bits = candidate)

/-- At any inner-loop exit the physical sender compares its computed frame or checks finality.
It preserves *all* of the instruction loop's stacks for record closure and sorting. Its runtime
is bounded independently of the length and contents of a malformed successor guess. -/
theorem close_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (live : Option (Fin p)) (last : Bool)
    (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r) (block left elapsed max : Word w)
    (stamp bits : List Bool) (base : Stacks (Port r k (m*g)))
    (hclock : ∀ i, base (.site (.clock i)) = banks pub s (TeamTapeHandoff.chargeRegisters block left elapsed 0) max stamp i)
    (payload : base .payload = []) (tmp : base .tmp = []) :
    ∃ t ≤ (7*r+40)*(w+1), ∃ out, StackRuns (replay (code P lib)) t
      (.loop last (.close sg live),bits) base
      (finishLabel sg (valid (closeMode live) last s.reg elapsed (base .outgoing)),bits) out ∧
      ∀ i, out (.site i) = base (.site i) := by
  let mode := closeMode live
  let core := banks pub s (TeamTapeHandoff.chargeRegisters block left elapsed 0) max stamp
  have enter : StackRuns (code P lib) 1 (.loop last (.close sg live)) base (.finish sg (.enter mode last)) base :=
    .cons (.goto rfl) (.nil ..)
  have ready := finish_ready base core hclock payload tmp
  cases last with
  | true =>
    have hf := finish_run P lib sg (Finish.last_run mode (Finish.bank core [] (base .outgoing))) base ready bits
    rw [installStacks_eq finish_injective base _ (congrFun ready)] at hf
    refine ⟨_, ?_, _, (replay_segment enter bits).trans hf, fun _ => rfl⟩
    nlinarith [Nat.zero_le r, Nat.zero_le w]
  | false =>
    obtain ⟨st, hr, preserves⟩ := Finish.successor_run mode pub s block left elapsed max stamp (base .outgoing)
    have hf := finish_run P lib sg hr base ready bits
    refine ⟨_, ?_, _, (replay_segment enter bits).trans hf, fun i =>
      finish_site base st (fun u => (preserves u).trans (hclock u).symm) i⟩
    have hm := min_le_left (1+(r+2)*w) (base .outgoing).length
    nlinarith [Nat.zero_le r, Nat.zero_le w]

/-- Installed startup for any verified incoming frame gives its precise physical bank, exit and
time bound. Incoming frame decoding and dispatch do not consume any signed choice. -/
theorem predecessor_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (fits : p ≤ 2^w) (pub : Fin k → Word w) (f : TeamTapeHandoff.Frame w r)
    (H limit max : Word w) (suffix bits : List Bool) (base : Stacks (Port r k (m*g)))
    (ready : base ∘ startup = Startup.input pub H limit max (f.bits ++ suffix)) :
    ∃ t ≤ Startup.budget r w + 1, StackRuns (replay (code P lib)) t
      (.startup last (Startup.entry p r),bits) base (afterStartup last (Startup.result p f limit),bits)
      (installStacks startup base (Startup.decoded pub f H (Startup.remaining p f limit) max suffix)) := by
  obtain ⟨t, ht, hr⟩ := Startup.run p fits pub f H limit max suffix
  exact ⟨_, by omega, startup_run P lib last hr base ready bits⟩

/-- The public first processor enters the same signed loop at the public PC in two elementary
steps. The public register bank and incident suffix are preserved. -/
theorem first_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (pub : Fin k → Word w) (pc : Fin p) (regs : Fin r → Word w)
    (H limit max : Word w) (suffix bits : List Bool) (base : Stacks (Port r k (m*g)))
    (ready : base ∘ startup =
      Startup.decoded pub (TeamTapeHandoff.initial (packed w pc.val) regs) H limit max suffix) :
    StackRuns (replay (code P lib)) 2 (.startup last (.first pc),bits) base
      (.loop last (.clock (some false) (.enter pc)),bits) base := by
  have run := Startup.first_run pub pc regs H limit max suffix
  have installed := startup_run P lib last run base ready bits
  rw [installStacks_eq startup_injective base _ (congrFun ready)] at installed
  exact installed

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteWorkBurst
section


/-! # Shared physical bank across a private-call burst and native return

The guarded burst reads its operands from the charged RAM, emits the timed
records in order, and passes the words to the native machine through their
shared private-input port. On return the private workspace is empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Work

open VPVNP BurstRAM RAMTape TeamPrivateFragment
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {r k w p a d m g H : ℕ} {hw : 2 ≤ w+1}
variable {rs : List (WordRecord (w+1))}

/-- Replace only the physical ports accessible to the burst submachine. -/
def withBurst (s : Stacks (Port r k d)) (u : Stacks (TeamBurstCallbackSetup.Port r)) : Stacks (Port r k d)
  | .clock (.isa (.reg i)) => u (.reg i)
  | .clock .stamp => u .stamp
  | .clock .maxBurst => u .maxBurst
  | .burst j => u (.step j)
  | .guard j => u (.guard j)
  | .high => u .high
  | j => s j

/-- Mounting the complete burst leaves all private tape and non-register ISA stacks untouched. -/
theorem installBurst (s : Stacks (Port r k d)) (u : Stacks (TeamBurstCallbackSetup.Port r)) :
    installStacks Loop.burstPort s u = withBurst s u := by
  apply installStacks_frame Loop.burstPort_injective
  · intro j; cases j <;> rfl
  · intro j hj
    cases j with
    | clock j =>
      cases j with
      | isa i =>
        cases i with
        | reg i => exact (hj (.reg i) rfl).elim
        | _ => rfl
      | stamp => exact (hj .stamp rfl).elim
      | maxBurst => exact (hj .maxBurst rfl).elim
      | _ => rfl
    | burst i => exact (hj (.step i) rfl).elim
    | guard i => exact (hj (.guard i) rfl).elim
    | high => exact (hj .high rfl).elim
    | _ => rfl

theorem burstClock (s : Stacks (Port r k d)) (u : Stacks (TeamBurstCallbackSetup.Port r))
    (regs : ∀ i, u (.reg i) = s (isa (.reg i))) (stamp : u .stamp = s (.clock .stamp))
    (cap : u .maxBurst = s (.clock .maxBurst)) : withBurst s u ∘ Port.clock = s ∘ Port.clock := by
  funext j
  cases j with
  | isa j => cases j with
    | reg i => exact regs i
    | _ => rfl
  | stamp => exact stamp
  | maxBurst => exact cap
  | _ => rfl

/-- A valid physical burst produces the exact record suffix, fills the private
input in chronological order, and retains every clock and architectural port.
Its last transition already enters the real private loader. -/
theorem burst_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (j : Fin a) (addr len : Fin r) (pc : Fin p)
    {s : Stacks (Port r k (m*g))} (h : Ready hw H rs s) (start length tick cap : Word w)
    (address : s (isa (.reg addr)) = wordBits start) (count : s (isa (.reg len)) = wordBits length)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val) (suffix : List Bool) :
    ∃ t out, t ≤ 1 + TeamBurstCallback.entryCost w length.val + TeamBurstProbe.loopTime w length.val 0 ∧
      StackRuns (replay (Loop.code P lib)) t
        (.clock sg (.exit (.callback (.call j addr len pc))), TeamBurstProbe.choices vs++suffix) s
        (.privateCall sg j pc (.load .start),suffix) out ∧
      Bank hw H (rs++TeamBurstProbe.records start tick vs) (TeamPrivateCall.inputBits vs) out ∧
      out ∘ Port.clock = s ∘ Port.clock := by
  let label := Loop.Label.burst (P := P) (Q := Q) (m := m) (g := g) sg j addr len pc
  let resume := Loop.Label.privateCall (P := P) (Q := Q) (m := m) (g := g) sg j pc (.load .start)
  let base := s ∘ Loop.burstPort
  have ready := h.burstReady addr len address count stamp maxBurst
  obtain ⟨t,u,ht,run,step,raw,marks,width,saved,regs,st,cap',guard,high⟩ :=
    TeamBurstCallback.replay_callback (Loop.code P lib) Loop.burstPort Loop.burstPort_injective label resume
      (fun _ => rfl) s ready legal free vs hv suffix
  rw [installStacks_eq Loop.burstPort_injective s base (fun _ => rfl), installBurst] at run
  have first : StackRuns (replay (Loop.code P lib)) 1
      (.clock sg (.exit (.callback (.call j addr len pc))), TeamBurstProbe.choices vs++suffix) s
      (label (TeamBurstCallback.start addr len),TeamBurstProbe.choices vs++suffix) s := .cons (.goto rfl) (.nil ..)
  refine ⟨_,_,by omega,first.trans run,?_,burstClock s u regs st cap'⟩
  refine ⟨?_,step.scratch,step.lifted,step.buffer,step.fields,?_,
    raw.trans (TeamBurstProbe.bytes_eq_inputBits _),h.temp,h.tracks⟩
  · intro i
    cases i with
    | address => rw [show withBurst s u (probe (.operand .address)) = _ from step.address, length_wordBits]
    | tick => rw [show withBurst s u (probe (.operand .tick)) = _ from step.time, length_wordBits]
    | before => rw [show withBurst s u (probe (.operand .before)) = [] from step.before]; simp
    | after => rw [show withBurst s u (probe (.operand .after)) = [] from step.after]; simp
  · intro aux
    cases aux with
    | reverse => change (u (.step .privateReverse)).length ≤ w; rw [show u (.step .privateReverse) = [] from step.bytes]; simp
    | marks => change (u (.step .marks)).length ≤ w; simp [marks]
    | width => change (u (.step .width)).length ≤ w; simp [width]
    | saved => change (u (.step .saved)).length ≤ w; simp [saved]
    | high => change (u .high).length ≤ w; simp [high]
    | guard i =>
      change (u (.guard i)).length ≤ w; rw [guard]
      cases i with
      | length => change (s (isa (.reg len))).length ≤ w; simp [count]
      | address => exact h.aux (.guard .address)
      | cap => exact h.aux (.guard .cap)
      | _ => exact Nat.zero_le _

/-- An invalid burst takes a deterministic finite prefix to a genuine rejecting
halt in the site loop. No RAM-word or private choices are consumed. -/
theorem reject_burst_label (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (j : Fin a) (addr len : Fin r) (pc : Fin p)
    {s : Stacks (Port r k (m*g))} (h : Ready hw H rs s) (start length tick cap : Word w)
    (address : s (isa (.reg addr)) = wordBits start) (count : s (isa (.reg len)) = wordBits length)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap)
    (bad : ¬ (length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)) (suffix : List Bool) :
    ∃ t ≤ 1 + TeamBurstCallback.rejectCost w, ∃ b,
      StackRuns (replay (Loop.code P lib)) t
        (.clock sg (.exit (.callback (.call j addr len pc))),suffix) s ((.burst sg j addr len pc (.entry TeamBurstEntry.rejection)),suffix) b ∧
      Loop.code P lib (.burst sg j addr len pc (.entry TeamBurstEntry.rejection)) = .halt false := by
  let label := Loop.Label.burst (P := P) (Q := Q) (m := m) (g := g) sg j addr len pc
  let resume := Loop.Label.privateCall (P := P) (Q := Q) (m := m) (g := g) sg j pc (.load .start)
  obtain ⟨t,ht,b,run,reject⟩ := TeamBurstCallback.start_invalid_label (Loop.code P lib) Loop.burstPort
    Loop.burstPort_injective label resume (fun _ => rfl) s
    (h.burstReady addr len address count stamp maxBurst) bad
  rw [installStacks_eq Loop.burstPort_injective s (s ∘ Loop.burstPort) (fun _ => rfl)] at run
  have first : StackRuns (replay (Loop.code P lib)) 1
      (.clock sg (.exit (.callback (.call j addr len pc))),suffix) s
      (label (TeamBurstCallback.start addr len),suffix) s := .cons (.goto rfl) (.nil ..)
  exact ⟨_,by omega,_,first.trans (replay_segment run suffix),reject⟩

/-- An invalid private call halts with zero weight before any old-word guess. -/
theorem reject_burst (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (j : Fin a) (addr len : Fin r) (pc : Fin p)
    {s : Stacks (Port r k (m*g))} (h : Ready hw H rs s) (start length tick cap : Word w)
    (address : s (isa (.reg addr)) = wordBits start) (count : s (isa (.reg len)) = wordBits length)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap)
    (bad : ¬ (length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)) (suffix : List Bool) :
    ∃ t ≤ 1 + TeamBurstCallback.rejectCost w, ∃ q b,
      StackRuns (replay (Loop.code P lib)) t
        (.clock sg (.exit (.callback (.call j addr len pc))),suffix) s (q,suffix) b ∧
      Loop.code P lib q = .halt false := by
  obtain ⟨t,ht,b,run,halt⟩ := reject_burst_label P lib sg j addr len pc h start length tick cap
    address count stamp maxBurst bad suffix
  exact ⟨t,ht,_,b,run,halt⟩

/-- The native compiler receives exactly one occupied stack, containing the shared
burst argument. Every loader and private tape scratch location is empty. -/
theorem Bank.privateInput {s : Stacks (Port r k (m*g))} {bits : List Bool}
    (h : Bank hw H rs bits s) : s ∘ privateTape = TeamPrivateInput.initial bits := by
  funext i
  rcases i with bit | i
  · cases bit <;> first | exact h.raw | exact h.temp
  · exact h.tracks i

/-- Native return clears precisely the private stack ports. -/
def clearPrivate (s : Stacks (Port r k d)) : Stacks (Port r k d)
  | .burst .privateInput | .privateTemp | .track _ => []
  | j => s j

/-- Framing the native interpreter's empty return bank clears its shared raw
input, temporary stack, and all its work tapes. -/
theorem installPrivate (s : Stacks (Port r k (m*g))) :
    installStacks privateTape s (fun _ => []) = clearPrivate s := by
  apply installStacks_frame privateTape_injective
  · rintro (b | i) <;> first | cases b <;> rfl | rfl
  · intro i hi
    cases i with
    | burst j => cases j with
      | privateInput => exact (hi (.inl false) rfl).elim
      | _ => rfl
    | privateTemp => exact (hi (.inl true) rfl).elim
    | track j => exact (hi (.inr j) rfl).elim
    | _ => rfl

/-- A native return preserves the completed physical record prefix. -/
theorem Bank.clearPrivate {s : Stacks (Port r k d)} {bits : List Bool} (h : Bank hw H rs bits s) :
    Ready hw H rs (clearPrivate s) := by
  refine ⟨h.short,h.scratch,h.lifted,h.buffer,h.fields,?_,rfl,rfl,fun _ => rfl⟩
  intro j; have hj := h.aux j; cases j <;> exact hj

/-- Execute the mounted signed native subroutine in the site loop, consume its true
choices, multiply the returned sign, and deliver the common resume label. -/
theorem native_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (j : Fin a) (pc : Fin p) (vs : List (Word w))
    {s : Stacks (Port r k (m*g))} (h : Bank hw H rs (TeamPrivateCall.inputBits vs) s)
    {n choices sign u} (native : Run (TeamPrivateTape.trackTable (lib j).alphabet (lib j).table)
      n (lib j).start ((lib j).initial vs) choices sign u) (suffix : List Bool) :
    ∃ t ≤ (2*g+4)*(vs.length*w) + n*(3*(m*g)+2) + 2*(m*g)+6,
      StackRuns (replay (Loop.code P lib)) t (.privateCall sg j pc (.load .start),choices++suffix) s
        (Loop.resume (Loop.times sg sign) pc,suffix) (clearPrivate s) := by
  obtain ⟨t,ht,run⟩ := (lib j).run vs native suffix s h.privateInput
  let label := Loop.Label.privateCall (P := P) (Q := Q) (m := m) (g := g) sg j pc
  have lift := TeamLink.replay_lift run (Loop.code P lib) id Function.injective_id label s (by
    intro q hq; cases q <;> first | rfl | simp [Macro.rows,TeamPrivateCompiler.code] at hq)
  have hid (b : Stacks (Port r k (m*g))) : installStacks id s b = b :=
    funext (installStacks_at Function.injective_id s b)
  rw [hid,hid,installPrivate] at lift
  have last : StackRuns (replay (Loop.code P lib)) 1 (label (.result sign),suffix) (clearPrivate s)
      (Loop.resume (Loop.times sg sign) pc,suffix) (clearPrivate s) := .cons (.goto rfl) (.nil ..)
  exact ⟨_,by omega,lift.trans last⟩

/-- Exact joined execution of one valid private-call instruction on the common bank.
The physical record prefix, register/clock frame, chronological choice spelling,
and multiplied sign all survive return to the next instruction. -/
theorem private_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (j : Fin a) (addr len : Fin r) (pc : Fin p)
    {s : Stacks (Port r k (m*g))} (h : Ready hw H rs s) (start length tick cap : Word w)
    (address : s (isa (.reg addr)) = wordBits start) (count : s (isa (.reg len)) = wordBits length)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val)
    {n choices sign u} (native : Run (TeamPrivateTape.trackTable (lib j).alphabet (lib j).table)
      n (lib j).start ((lib j).initial vs) choices sign u) (suffix : List Bool) :
    ∃ t out, t ≤ 1 + TeamBurstCallback.entryCost w length.val + TeamBurstProbe.loopTime w length.val 0 +
        ((2*g+4)*(vs.length*w) + n*(3*(m*g)+2) + 2*(m*g)+6) ∧
      StackRuns (replay (Loop.code P lib)) t
        (.clock sg (.exit (.callback (.call j addr len pc))), TeamBurstProbe.choices vs++(choices++suffix)) s
        (Loop.resume (Loop.times sg sign) pc,suffix) out ∧
      Ready hw H (rs++TeamBurstProbe.records start tick vs) out ∧ out ∘ Port.clock = s ∘ Port.clock := by
  obtain ⟨t,b,ht,burst,ready,clock⟩ := burst_run P lib sg j addr len pc h start length tick cap
    address count stamp maxBurst legal free vs hv (choices++suffix)
  obtain ⟨t',ht',run⟩ := native_run P lib sg j pc vs ready native suffix
  exact ⟨_,_,Nat.add_le_add ht ht',burst.trans run,ready.clearPrivate,clock⟩

end TeamSite.Work

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteConsistencyHandoff
section


/-! # Gluing the physically shared handoff fields across all real sites

An internal sender and its successor inspect the identical raw bits in the actual wire
assignment. Canonical frame encoding is injective, so the decoded incoming control and
clock are the preceding outgoing control and clock. The final halt is checked locally and
adds no wire variable. All these checks also apply to a valid zero-weight path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP TeamContraction.Wires TeamTapeHandoff
open BurstRAM (Word)
open TeamSite.Endpoint (closeMode)

variable {r k w : ℕ}

/-- The internal array consists of the non-final real processor outputs in index order. -/
def internalFrames (out : Fin r → Frame w k) (i : Fin (r-1)) : Frame w k :=
  out ⟨i.val,by have := i.isLt; omega⟩

/-- Register-link readout at the incoming and outgoing checks of the actual processors,
with the program's public first frame taking the place of a missing predecessor. -/
structure FrameChecks (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k)
    (input out : Fin r → Frame w k) : Prop where
  /-- Public first-processor state. -/
  initial : ∀ j, j.val = 0 → input j = first
  /-- Decoded canonical predecessor at each real internal boundary. -/
  received : ∀ j, 0 < j.val → (input j).bits = frameInput raw true j
  /-- Actual transmitted canonical output at each real internal boundary. -/
  sent : ∀ j, j.val+1 < r → (out j).bits = frameInput raw false j

/-- The real finish table returns its successful label exactly for a correct frame.
This includes `sg = none`: the validity check precedes the signed zero contribution. -/
theorem finishLabel_done_iff {p a pub m g : ℕ} {P : TeamOpcode.Program p k pub a} {Q : Type}
    (sg : Option Bool) (live : Option (Fin p)) (last : Bool) (regs : Fin k → Word w)
    (elapsed : Word w) (candidate : List Bool) :
    TeamSite.Endpoint.finishLabel sg (TeamSite.Endpoint.valid (closeMode live) last regs elapsed candidate) =
      (TeamSite.Endpoint.Label.done sg : TeamSite.Endpoint.Label P Q m g) ↔
      if last then live = none else (TeamLocalClock.Finish.frame (closeMode live) regs elapsed).bits = candidate := by
  cases last with
  | false =>
    by_cases h : (TeamLocalClock.Finish.frame (closeMode live) regs elapsed).bits = candidate <;>
      simp [TeamSite.Endpoint.finishLabel,TeamSite.Endpoint.valid,h]
  | true =>
    cases live <;> simp [TeamSite.Endpoint.finishLabel,TeamSite.Endpoint.valid,closeMode,TeamLocalClock.Finish.Mode.halted]

/-- Raw slot agreement forces exact equality of the two neighboring typed frames. -/
theorem FrameChecks.adjacent {raw first input out} (checks : FrameChecks (r := r) (k := k) (w := w)
    raw first input out) (i j : Fin r) (h : j.val = i.val+1) : input j = out i := by
  have hi := i.isLt
  have hj := j.isLt
  let b : Fin (r-1) := ⟨i.val,by omega⟩
  have ei : i = ⟨b.val,by have := b.isLt; omega⟩ := rfl
  have ej : j = ⟨b.val+1,by have := b.isLt; omega⟩ := Fin.ext h
  have same := adjacent_frame b
  rw [← ei,← ej] at same
  apply Frame.bits_injective
  rw [checks.received _ (by omega),checks.sent _ (by omega),frameInput,frameInput,same]

/-- Internal output bits uniquely determine every actual raw frame wire, even when the
first processor also happens to be the final processor. -/
theorem FrameChecks.assignment {raw first input out} (checks : FrameChecks (r := r) (k := k) (w := w)
    raw first input out) : raw = frameAssignment (internalFrames out) := by
  funext i
  apply List.ofFn_injective
  rw [frameAssignment_bits]
  let j : Fin r := ⟨i.val,by have := i.isLt; omega⟩
  have hj : j.val+1 < r := by have := i.isLt; dsimp [j]; omega
  have he := checks.sent j hj
  simpa [frameInput,frameIndex,j,internalFrames,show i.val+1 < r from hj] using he.symm

private theorem chain_indices (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w)
    (r : ℕ) (first : Frame w k) (input out : Fin r → Frame w k) (chunks : Fin r → List (TeamRAM.Event w))
    (head : ∀ j, j.val = 0 → input j = first)
    (adj : ∀ i j, j.val=i.val+1 → input j = out i)
    (step : ∀ j, nextFrame P limit (input j) (chunks j) = some (out j)) :
    Chain P limit first (List.ofFn chunks) (List.ofFn out) := by
  induction r generalizing first with
  | zero => simp [Chain]
  | succ r ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    refine ⟨(head 0 rfl ▸ step 0),?_⟩
    apply ih (out 0) (fun j => input j.succ) (fun j => out j.succ) (fun j => chunks j.succ)
    · intro j h; apply adj 0 j.succ; simp [h]
    · intro i j h; apply adj i.succ j.succ; simp [h]
    · intro j; exact step j.succ

/-- Canonical physical predecessor decoding and sender equality join the local transition
tables to the original sequential register chain, without a further link assumption. -/
theorem FrameChecks.chain {raw first input out} (checks : FrameChecks (r := r) (k := k) (w := w)
    raw first input out) (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w)
    (chunks : Fin r → List (TeamRAM.Event w))
    (step : ∀ j, nextFrame P limit (input j) (chunks j) = some (out j)) :
    Chain P limit first (List.ofFn chunks) (List.ofFn out) :=
  chain_indices P limit r first input out chunks checks.initial checks.adjacent step

/-- A native sequential chain and any locally validated physical chain yield the same
complete frame list and the same canonical interior register-link bits. -/
theorem FrameChecks.native_frames {raw first input out} (checks : FrameChecks (r := r) (k := k) (w := w)
    raw first input out) (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w)
    (chunks : Fin r → List (TeamRAM.Event w)) (frames : Fin r → Frame w k)
    (native : Chain P limit first (List.ofFn chunks) (List.ofFn frames))
    (step : ∀ j, nextFrame P limit (input j) (chunks j) = some (out j)) :
    out = frames ∧ raw = frameAssignment (internalFrames frames) := by
  have he := List.ofFn_injective (chain_unique P limit (checks.chain P limit chunks step) native)
  exact ⟨he, he ▸ checks.assignment⟩

/-- Input to site zero is public; later sites receive the exact preceding native output. -/
def predecessor (first : Frame w k) (out : Fin r → Frame w k) (j : Fin r) : Frame w k :=
  if h : 0 < j.val then out ⟨j.val-1,by have := j.isLt; omega⟩ else first

/-- Conversely, the native frames fill the true handoff wires once and pass the receiver
and sender tests at every endpoint. -/
theorem native_frame_checks (first : Frame w k) (out : Fin r → Frame w k) :
    FrameChecks (frameAssignment (internalFrames out)) first (predecessor first out) out := by
  constructor
  · intro j h; simp [predecessor,h]
  · intro j h; simp [predecessor,frameInput,frameIndex,h,frameAssignment_bits,internalFrames]
  · intro j h; simp [frameInput,frameIndex,h,frameAssignment_bits,internalFrames]

private theorem indexed_step (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w)
    (r : ℕ) (first : Frame w k) (input out : Fin r → Frame w k) (chunks : Fin r → List (TeamRAM.Event w))
    (head : ∀ j, j.val = 0 → input j = first)
    (adj : ∀ i j, j.val=i.val+1 → input j = out i)
    (chain : Chain P limit first (List.ofFn chunks) (List.ofFn out)) :
    ∀ j, nextFrame P limit (input j) (chunks j) = some (out j) := by
  induction r generalizing first with
  | zero => intro j; exact j.elim0
  | succ r ih =>
    rw [List.ofFn_succ,List.ofFn_succ] at chain
    refine Fin.cases (head 0 rfl ▸ chain.1) ?_
    apply ih (out 0) (fun j => input j.succ) (fun j => out j.succ) (fun j => chunks j.succ) _ _ chain.2
    · intro j h; apply adj 0 j.succ; simp [h]
    · intro i j h; apply adj i.succ j.succ; simp [h]

/-- Each physical owner's predecessor in the canonical native assignment realizes exactly
the next-frame equation of the global native register chain. -/
theorem native_step (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w)
    (first : Frame w k) (out : Fin r → Frame w k) (chunks : Fin r → List (TeamRAM.Event w))
    (chain : Chain P limit first (List.ofFn chunks) (List.ofFn out)) (j : Fin r) :
    nextFrame P limit (predecessor first out j) (chunks j) = some (out j) :=
  let checks := native_frame_checks first out
  indexed_step P limit r first _ out chunks checks.initial checks.adjacent chain j

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteEndpointHalt
section


/-!
# Propagating an already accepted processor through its physical endpoint

The predecessor decoder installs the canonical halt, checks its elapsed time
and bypasses the signed instruction loop. The final processor accepts with
positive sign. An interior processor writes the canonical halted frame and
compares it with the outgoing candidate. Neither path consumes choice bits
or touches the record buffer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM TeamLocalClock TeamTapeHandoff TeamPrivateFragment

variable {w p r k a m g d : ℕ} {Q Γ : Type}

/-- Acceptance of a propagated halt, including the global clock check. The last processor
has no successor link to test. -/
def haltValid (last : Bool) (r : ℕ) (elapsed limit : Word w) (candidate : List Bool) : Bool :=
  decide (elapsed ≤ limit ∧ (last = true ∨ (Frame.accepted elapsed : Frame w r).bits = candidate))

/-- The final in-budget halt has signed value +1 for every outgoing candidate. -/
theorem final_halt_weight (P : TeamOpcode.Program p r k a) (elapsed limit : Word w)
    (safe : elapsed ≤ limit) (candidate : List Bool) :
    weight (finishLabel (P := P) (Q := Q) (m := m) (g := g) (some false)
      (haltValid true r elapsed limit candidate)) = 1 := by
  simp only [haltValid, safe, true_or, and_self, decide_true, weight_finishLabel, ite_true]
  rfl

private theorem decoded_site (pub : Fin k → Word w) (pc : Fin p) (H limit elapsed max : Word w)
    (suffix : List Bool) (base : Stacks (Port r k d)) (u : TeamSite.Port r k d) :
    let core := TeamLocalClock.bank pub ⟨pc, fun _ => 0⟩ H limit elapsed max
    let mid := installStacks startup base
      (Startup.decoded pub (.accepted elapsed) H limit max suffix)
    mid (.site u) = match u with
      | .clock j => core j
      | _ => base (.site u) := by
  intro core mid
  cases u with
  | clock j =>
    have h := installStacks_at startup_injective base
      (Startup.decoded pub (.accepted elapsed) H limit max suffix) (.clock j)
    cases j <;> exact h
  | _ =>
    apply installStacks_outside
    intro j
    cases j <;> simp [startup]

/-- Complete installed path for an already accepted predecessor on an arbitrary processor.
An excessive elapsed time rejects immediately. Otherwise the final processor returns +1,
and an interior processor returns +1 exactly for the identical successor frame. The incident
suffix, all record-buffer stacks and all other non-clock site ports retain their contents. -/
theorem halted_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (entryPC : Fin p) (fits : p ≤ 2 ^ w) (pub : Fin k → Word w)
    (H limit elapsed max : Word w) (suffix bits : List Bool) (base : Stacks (Port r k (m * g)))
    (ready : base ∘ startup = Startup.input pub H limit max
      ((Frame.accepted elapsed : Frame w r).bits ++ suffix)) (payload : base .payload = []) :
    ∃ t ≤ Startup.budget r w + (7 * r + 45) * (w + 1), ∃ out,
      StackRuns (replay (code P lib)) t (.startup last (Startup.entry p r), bits) base
        (finishLabel (some false) (haltValid last r elapsed limit (base .outgoing)), bits) out ∧
      out .incoming = suffix ∧ ∀ u, out (.site u) = match u with
        | .clock j => TeamLocalClock.bank pub ⟨entryPC, fun _ => 0⟩ H limit elapsed max j
        | _ => base (.site u) := by
  let f : Frame w r := .accepted elapsed
  let decoded := Startup.decoded pub f H limit max suffix
  let mid := installStacks startup base decoded
  let st : TeamOpcode.State w p r := ⟨entryPC, fun _ => 0⟩
  let core := TeamLocalClock.bank pub st H limit elapsed max
  obtain ⟨t, ht, pre⟩ := predecessor_run P lib last fits pub f H limit max suffix bits base ready
  change StackRuns (replay (code P lib)) t (.startup last (Startup.entry p r), bits) base
    (afterStartup last (if elapsed ≤ limit then .accepted else .reject), bits) mid at pre
  have inc : mid .incoming = suffix := installStacks_at startup_injective base decoded .wire
  have sites := decoded_site pub entryPC H limit elapsed max suffix base
  by_cases safe : elapsed ≤ limit
  · rw [ite_eq_left safe] at pre
    have raw : mid .outgoing = base .outgoing :=
      installStacks_outside base decoded (fun u => by cases u <;> simp [startup])
    have readyFinish : mid ∘ finish = Finish.bank core [] (base .outgoing) := by
      funext u
      cases u with
      | clock j => exact sites (.clock j)
      | candidate => exact raw
      | tmp => exact installStacks_at startup_injective base decoded .tmp
      | payload =>
        exact (installStacks_outside (l := Port.payload) base decoded
          (fun u => by cases u <;> simp [startup])).trans payload
    cases last with
    | true =>
      have fin := finish_run P lib (some false) (Finish.last_run (.accepted : Finish.Mode p)
        (Finish.bank core [] (base .outgoing))) mid readyFinish bits
      rw [installStacks_eq finish_injective mid _ (congrFun readyFinish)] at fin
      refine ⟨t + 2, ?_, mid, ?_, inc, fun u => by cases u <;> exact sites _⟩
      · nlinarith [Nat.zero_le (r * w)]
      · simpa only [haltValid, safe, true_or, and_self, decide_true, Finish.Mode.halted]
          using pre.trans fin
    | false =>
      obtain ⟨next, finishRun, preserved⟩ :=
        Finish.successor_run .accepted pub st.logged H limit elapsed max [] (base .outgoing)
      have fin := finish_run P lib (some false) finishRun mid readyFinish bits
      let out := installStacks finish mid next
      let cost := 2 * (8 * w + 3) + (r + 2) * (5 * w + 2) + 2 +
        (2 * min (1 + (r + 2) * w) (base .outgoing).length + 2) + 1 + 1
      refine ⟨t + cost, ?_, out, ?_, ?_, ?_⟩
      · have hmin := min_le_left (1 + (r + 2) * w) (base .outgoing).length
        dsimp only [cost]
        nlinarith [Nat.zero_le (r * w)]
      · by_cases he : (Frame.accepted elapsed : Frame w r).bits = base .outgoing <;>
          simpa only [haltValid, safe, Bool.false_eq_true, false_or, true_and, Finish.frame,
            he, decide_true, decide_false, ite_false, ite_true] using pre.trans fin
      · exact (installStacks_outside mid next (fun u => by cases u <;> simp [finish])).trans inc
      · intro u
        cases u with
        | clock j =>
          exact (installStacks_at finish_injective mid next (.clock j)).trans (preserved j)
        | _ =>
          exact (installStacks_outside mid next (fun u => by cases u <;> simp [finish])).trans
            (sites _)
  · rw [ite_eq_right safe] at pre
    refine ⟨t, ?_, mid, ?_, inc, fun u => by cases u <;> exact sites _⟩
    · nlinarith [Nat.zero_le (r * w)]
    · simpa only [haltValid, safe, false_and, decide_false, finishLabel, Bool.false_eq_true,
        ite_false, afterStartup] using pre

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteEndpointLive
section


/-!
# A complete processor block on a live incoming frame

The actual predecessor decoder installs the public words and received registers
directly into the signed-loop bank. Its retained successor candidate and fresh
workspace then serve the physical closing check. A replay of the guarded inner
loop composes with both endpoints using the identical sequence of choice bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamPrivateFragment TeamLocalClock TeamTapeHandoff

variable {w p r k a m g d : ℕ} {Q Γ : Type}

/-- Installing a decoded live frame changes just the clock and architectural registers
inside the signed-loop bank. In particular the initialized record buffer is preserved. -/
theorem startup_site (base : Stacks (Port r k d)) (pub : Fin k → Word w)
    (pc : Fin p) (word : Word w) (regs : Fin r → Word w) (H left elapsed max : Word w) (suffix : List Bool) :
    let decoded := Startup.decoded pub (.live word regs elapsed) H left max suffix
    (installStacks startup base decoded) ∘ Port.site =
      installStacks TeamSite.Port.clock (base ∘ Port.site) (TeamLocalClock.bank pub ⟨pc,regs⟩ H left elapsed max) := by
  intro decoded
  funext i
  cases i with
  | clock j =>
    exact ((installStacks_at startup_injective base decoded (.clock j)).trans
      (Startup.decoded_clock pub pc word elapsed regs H left max suffix j)).trans
      (installStacks_at (fun _ _ he => TeamSite.Port.clock.inj he) _ _ j).symm
  | _ =>
    change installStacks startup base decoded _ = _
    rw [installStacks_outside (hl := fun u => by cases u <;> simp [startup])]
    rw [installStacks_outside (hl := fun _ => by simp)]
    rfl

/-- An actual signed-loop replay on the just-decoded live bank gives an end-to-end
physical endpoint execution on the original incoming and outgoing streams. Its terminal
sign includes the outgoing frame test and its complete record-emission bank is exposed
to the sorter. -/
theorem live_block (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (fits : p ≤ 2^w) (pub : Fin k → Word w) (start z : TeamOpcode.State w p r)
    (H limit elapsed max block' left' elapsed' : Word w) (safe : elapsed ≤ limit)
    (suffix script rest stamp : List Bool) (base : Stacks (Port r k (m*g)))
    (ready : base ∘ startup =
      Startup.input pub H limit max ((Frame.live (packed w start.pc.val) start.reg elapsed).bits ++ suffix))
    (payload : base .payload = []) (steps : ℕ) (sg : Option Bool) (live : Option (Fin p))
    (final : Stacks (TeamSite.Port r k (m*g)))
    (run : StackRuns (replay (TeamSite.Loop.code P lib)) steps
      (.clock (some false) (.enter start.pc), script)
      (installStacks TeamSite.Port.clock (base ∘ Port.site)
        (TeamLocalClock.bank pub start H (packed w (limit.val-elapsed.val)) elapsed max))
      (.close sg live, rest) final)
    (finalClock : ∀ i, final (.clock i) = banks pub z.logged (chargeRegisters block' left' elapsed' 0) max stamp i) :
    ∃ t ≤ Startup.budget r w + 1 + steps + (7*r+40)*(w+1), ∃ out,
      StackRuns (replay (code P lib)) t (.startup last (Startup.entry p r),script) base
        (finishLabel sg (valid (closeMode live) last z.reg elapsed' (base .outgoing)),rest) out ∧
      ∀ i, out (.site i) = final i := by
  let f := Frame.live (packed w start.pc.val) start.reg elapsed
  let decoded := Startup.decoded pub f H (packed w (limit.val-elapsed.val)) max suffix
  let mid := installStacks startup base decoded
  obtain ⟨t, ht, first⟩ := predecessor_run P lib last fits pub f H limit max suffix script base ready
  have hv : (packed w start.pc.val).val = start.pc.val := packed_val (lt_of_lt_of_le start.pc.isLt fits)
  have hl : TeamLocalClockPC.lookup p start.pc.val = .live start.pc := by
    simpa only [hv] using TeamLocalClockPC.lookup_packed start.pc fits
  simp only [f, Startup.result, Frame.elapsed, safe, ite_true, hl,
    afterStartup, Startup.remaining, hv, start.pc.isLt, and_self] at first
  have hmid := startup_site base pub start.pc (packed w start.pc.val) start.reg H
    (packed w (limit.val-elapsed.val)) elapsed max suffix
  have body := loop_segment P lib last run mid hmid
  let endBank := installStacks Port.site mid final
  have aux (i : Port r k (m*g)) (h : ∀ u, Port.site u ≠ i) : endBank i = mid i :=
    installStacks_outside mid final h
  have temp : endBank .tmp = [] := (aux _ (fun _ => by simp)).trans
    (installStacks_at startup_injective base decoded Startup.Port.tmp)
  have stream : endBank .outgoing = base .outgoing := (aux _ (fun _ => by simp)).trans
    (installStacks_outside base decoded (fun u => by cases u <;> simp [startup]))
  have empty : endBank .payload = [] := (aux _ (fun _ => by simp)).trans
    ((installStacks_outside base decoded (fun u => by cases u <;> simp [startup])).trans payload)
  have site (i : TeamSite.Port r k (m*g)) : endBank (.site i) = final i :=
    installStacks_at (fun _ _ h => Port.site.inj h) mid final i
  obtain ⟨time, hb, out, endRun, preserve⟩ := close_run P lib sg live last pub z.logged block' left'
    elapsed' max stamp rest endBank (fun i => (site (.clock i)).trans (finalClock i)) empty temp
  rw [stream] at endRun
  exact ⟨t+steps+time, by omega, out, (first.trans body).trans endRun, fun i => (preserve i).trans (site i)⟩

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteChunkFrame
section


/-!
# Greedy finite-PC chunks and the transmitted word-sized register frame

A locally executed prefix evolves the architectural registers and cumulative
clock exactly as the word-PC replay used by the global handoff chain. At its
boundary, a remaining instruction yields a live handoff precisely when its full
charge exceeds the residual local budget. A terminal instruction yields the
canonical accepted frame even if the local countdown has reached zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamRAM
open TeamLocalClock

variable {w p r k m : ℕ}

/-- End-of-block status on a valid native continuation. -/
def chunkMode (tail : List (TeamRAM.Event w)) (s : TeamOpcode.State w p r) : Finish.Mode p :=
  if tail.isEmpty then .accepted else .live s.pc

/-- Physical pre-callback clock exit for a completed block. -/
def chunkExit (tail : List (TeamRAM.Event w)) (s : TeamOpcode.State w p r) : TeamLocalClock.Loop.Exit p r m :=
  if tail.isEmpty then .accepted else .handoff s.pc

/-- The word-sized register replay on every actual locally charged chunk returns the
encoded finite-PC state reached by the very same guessed words and branch bits. -/
theorem Chunk.word_advance {P : TeamOpcode.Program p r k m} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w m} {s z : TeamOpcode.State w p r} {c fin : Window w}
    {es : List (TeamRAM.Event w)} (run : Chunk (P.fetch pub lib) s c es z fin) (fits : p ≤ 2^w) :
    TeamTapeHandoff.advance (Model.wordFetch P pub lib) (Model.encode s) es = some (Model.encode z) := by
  induction run with
  | nil => rfl
  | cons action step budget bound rest ih =>
    simp only [TeamTapeHandoff.advance, Model.fetch_encode P pub lib fits, Model.advance_mapControl,
      step, Option.map_some, ih]

/-- Capturing the word-sized continuation transmits exactly its finite PC and registers
until the residual native path is empty, when it transmits the canonical halt. -/
theorem capture_local (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w m) (z : TeamOpcode.State w p r) (fits : p ≤ 2^w)
    (tail : List (TeamRAM.Event w)) (valid : Local (P.fetch pub lib) z tail) (elapsed : Word w) :
    capture (Model.wordFetch P pub lib) (Model.encode z) elapsed =
      Finish.frame (chunkMode tail z) z.reg elapsed := by
  rw [capture, Model.fetch_encode P pub lib fits]
  cases tail with
  | nil =>
    change P.fetch pub lib z = .accept at valid
    rw [valid]; rfl
  | cons e es =>
    have ha := valid.1
    cases h : P.fetch pub lib z <;> first | rfl | simp [h, TeamRAM.Instr.action] at ha

/-- The full-word handoff chain tests the exact outcome produced by the finite-PC
signed local execution, including the non-wrapping cumulative elapsed clock. -/
theorem Chunk.nextFrame {P : TeamOpcode.Program p r k m} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w m} {s z : TeamOpcode.State w p r} {c fin : Window w}
    {es tail : List (TeamRAM.Event w)} (run : Chunk (P.fetch pub lib) s c es z fin)
    (valid : Local (P.fetch pub lib) z tail) (fits : p ≤ 2^w) (limit : Word w)
    (total : limit.val = c.elapsed.val+c.global.val) :
    TeamTapeHandoff.nextFrame (Model.wordFetch P pub lib) limit
      (.live (packed w s.pc.val) s.reg c.elapsed) es =
      some (Finish.frame (chunkMode tail z) z.reg fin.elapsed) := by
  have safe : c.Safe := by change c.elapsed.val + c.global.val < 2^w; rw [← total]; exact limit.isLt
  obtain ⟨_,hg,_,_,_,ht,_⟩ := run.clock safe
  have cap : c.elapsed.val + cost es ≤ limit.val := by omega
  have he : packed w (c.elapsed.val+cost es) = fin.elapsed := by
    apply Fin.ext
    rw [packed_val (lt_of_le_of_lt cap limit.isLt), ht]
  change (if c.elapsed.val + cost es ≤ limit.val then
    (TeamTapeHandoff.advance (Model.wordFetch P pub lib) (Model.encode s) es).map
      (fun a => capture (Model.wordFetch P pub lib) a (packed w (c.elapsed.val+cost es))) else none) = _
  simp only [cap, ite_true, run.word_advance fits, Option.map_some, he, capture_local P pub lib z fits tail valid]

/-- A locally charged chunk has the prescribed physical end exit exactly when it is greedy.
The residual path's first opcode is inspected with its full burst before any mutation. -/
theorem Chunk.close_iff_maximal {P : TeamOpcode.Program p r k m} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w m} {s z : TeamOpcode.State w p r} {c fin : Window w}
    {es tail : List (TeamRAM.Event w)} (run : Chunk (P.fetch pub lib) s c es z fin)
    (valid : Local (P.fetch pub lib) z tail) (safe : c.Safe)
    (burst : ∀ e ∈ tail, e.action.extra ≤ fin.cap.val) :
    TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap =
      (chunkExit tail z, fin.bank pub z) ↔ Team.MaximalBlock (fun e => e.action.extra) c.block.val es tail := by
  obtain ⟨hb,_,_,hfin,_,_,_⟩ := run.clock safe
  cases tail with
  | nil =>
    change P.fetch pub lib z = .accept at valid
    have hk := (accept_iff P pub lib z).mp valid
    simp [TeamLocalClock.Loop.result, hk, chunkExit, Window.bank, Team.MaximalBlock, hb]
  | cons e xs =>
    have act := valid.1
    have eq := opcodeBurst_eq P pub lib z _ act
    have hr := result_action P pub lib z fin _ act (burst e (by simp))
    have max : Team.MaximalBlock (fun e : TeamRAM.Event w => e.action.extra) c.block.val es (e::xs) ↔
        fin.block.val < 1 + (opcodeBurst P z).val := by
      simp [Team.MaximalBlock, hb, eq]
      unfold TeamTapeHandoff.cost at hfin hb
      omega
    rw [hr, max, ← decision_handoff_iff fin.block.val fin.global.val (opcodeBurst P z).val]
    cases hd : decision fin.block.val fin.global.val (opcodeBurst P z).val <;>
      simp [TeamLocalClock.Loop.afterGuard, hd, chunkExit, Window.bank]

/-- A greedy valid processor block closes with exactly the frame expected by the global
word-PC chain. The bank returned by its physical preflight is the complete end bank
of this signed local chunk. -/
theorem Chunk.scheduled {P : TeamOpcode.Program p r k m} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w m} {s z : TeamOpcode.State w p r} {c fin : Window w}
    {es tail : List (TeamRAM.Event w)} (run : Chunk (P.fetch pub lib) s c es z fin)
    (valid : Local (P.fetch pub lib) z tail) (fits : p ≤ 2^w) (limit : Word w)
    (total : limit.val = c.elapsed.val+c.global.val) (burst : ∀ e ∈ tail, e.action.extra ≤ fin.cap.val)
    (greedy : Team.MaximalBlock (fun e => e.action.extra) c.block.val es tail) :
    TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap = (chunkExit tail z, fin.bank pub z) ∧
      TeamTapeHandoff.nextFrame (Model.wordFetch P pub lib) limit
        (.live (packed w s.pc.val) s.reg c.elapsed) es =
        some (Finish.frame (chunkMode tail z) z.reg fin.elapsed) :=
  ⟨(run.close_iff_maximal valid (by change c.elapsed.val + c.global.val < 2^w; rw [← total]; exact limit.isLt) burst).mpr greedy, run.nextFrame valid fits limit total⟩

end TeamSite

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteSupplyGuard
section


/-! # Terminal and callback cases of the processor guard

The pre-instruction countdown examines the same burst length used by the
prepared opcode. After it has admitted that opcode, every bounded native
private routine has a branch on every supply. The only rejecting callbacks
are a native rejection or a private interval exceeding the word address space.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices TeamTapeHandoff

variable {Q Γ : Type} {w p r k a m g : ℕ}

/-- Typed exit produced by the real processor's pre-instruction guard. -/
abbrev exit (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) :=
  (TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap).1

/-- Decode the event belonging to the prepared callback. -/
noncomputable def decode (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r)
    (c : Window w) (supply : Supply) :=
  let prep := TeamOpcode.prepare P pub s
  generate lib fuel c.cap.val prep.2 prep.1 supply

/-- Whenever dispatch selects an actual private callback, the pre-instruction
guard charged exactly the length in that callback's live register bank. -/
theorem preparedBurst (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) {j : Fin a} {addr len : Fin r} {next : Fin p}
    (out : (TeamOpcode.prepare P pub s).1 = .call j addr len next) :
    (TeamOpcode.prepare P pub s).2.reg len = opcodeBurst P s := by
  cases tag : P.tag s.pc with
  | sign => simp [TeamOpcode.prepare,tag] at out
  | native =>
    by_cases ok : TeamOpcode.enabled (P.base.code s.pc) s = true <;> simp [TeamOpcode.prepare,tag,ok] at out
  | call i ad le pc =>
    simp only [TeamOpcode.prepare,tag,TeamOpcode.Exit.call.injEq] at out
    rcases out with ⟨rfl,rfl,rfl,rfl⟩
    simp [TeamOpcode.prepare,tag,opcodeBurst,TeamOpcode.State.logged]
  | callReg idReg ad le pc =>
    cases hs : TeamOpcodeSelect.select a (s.reg idReg).val with
    | none => simp [TeamOpcode.prepare,tag,hs,TeamOpcode.selectedExit] at out
    | some i =>
      simp only [TeamOpcode.prepare,tag,hs,TeamOpcode.selectedExit,Option.elim_some,
        TeamOpcode.Exit.call.injEq] at out
      rcases out with ⟨rfl,rfl,rfl,rfl⟩
      simp [TeamOpcode.prepare,tag,opcodeBurst,TeamOpcode.State.logged]

/-- The pre-instruction guard and the prepared opcode read the same burst length. -/
theorem kind_burst (P : TeamOpcode.Program p r k a) (s : TeamOpcode.State w p r) :
    (match TeamLocalClock.Loop.kind P s.pc with
      | .burst len => s.reg len
      | _ => 0) = opcodeBurst P s := by
  cases tag : P.tag s.pc with
  | sign | call | callReg => simp [TeamLocalClock.Loop.kind, tag, opcodeBurst]
  | native => cases h : P.base.code s.pc <;> simp [TeamLocalClock.Loop.kind,tag,h,opcodeBurst]

private theorem guarded_callback (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (q : Word w) (out : TeamOpcode.Exit p r a) :
    (TeamLocalClock.Loop.afterGuard P pub s c.block c.global c.elapsed q c.cap).1 = .callback out ↔
      out = (TeamOpcode.prepare P pub s).1 ∧ c.Fits q.val := by
  rw [show c.Fits q.val ↔ decision c.block.val c.global.val q.val = .execute from (decision_execute_iff ..).symm]
  cases h : decision c.block.val c.global.val q.val <;> simp [TeamLocalClock.Loop.afterGuard,h,eq_comm]

/-- A callback can only appear after executing its entire local and global charge.
Its prepared exit and read limit match the live table and its source registers. -/
theorem callback_info (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (out : TeamOpcode.Exit p r a)
    (h : exit P pub s c = .callback out) :
    out = (TeamOpcode.prepare P pub s).1 ∧ c.Fits (opcodeBurst P s).val ∧ (opcodeBurst P s).val ≤ c.cap.val := by
  have eq := kind_burst P s
  cases hk : TeamLocalClock.Loop.kind P s.pc with
  | accept | reject => simp [exit, TeamLocalClock.Loop.result,hk] at h
  | ordinary =>
    simp only [hk] at eq
    rw [← eq]
    have hd := (guarded_callback P pub s c 0 out).mp (by simpa only [exit, TeamLocalClock.Loop.result,hk] using h)
    exact ⟨hd.1,hd.2,Nat.zero_le _⟩
  | burst len =>
    simp only [hk] at eq
    by_cases hc : s.reg len ≤ c.cap
    · have hd := (guarded_callback P pub s c (s.reg len) out).mp (by
        simpa only [exit, TeamLocalClock.Loop.result,hk,hc,↓reduceIte] using h)
      rw [← eq]
      exact ⟨hd.1,hd.2,hc⟩
    · simp [exit, TeamLocalClock.Loop.result,hk,hc] at h

/-- Handoff occurs before any instruction update and keeps the actual fetched PC. -/
theorem handoff_pc (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (pc : Fin p) (h : exit P pub s c = .handoff pc) : pc = s.pc := by
  cases hk : TeamLocalClock.Loop.kind P s.pc with
  | accept | reject => simp [exit,TeamLocalClock.Loop.result,hk] at h
  | ordinary =>
    cases hd : decision c.block.val c.global.val 0 <;>
      simp [exit,TeamLocalClock.Loop.result,hk,TeamLocalClock.Loop.afterGuard,hd] at h
    exact h.symm
  | burst len =>
    by_cases hc : s.reg len ≤ c.cap
    · cases hd : decision c.block.val c.global.val (s.reg len).val <;>
        simp [exit,TeamLocalClock.Loop.result,hk,hc,TeamLocalClock.Loop.afterGuard,hd] at h
      exact h.symm
    · simp [exit,TeamLocalClock.Loop.result,hk,hc] at h

/-- Failure of a prepared callback before taking any physical choices. -/
inductive Invalid (bank : PrivateRAM.LogConfig w p r) : TeamOpcode.Exit p r a → Prop
  | nativeReject : Invalid bank (.native .reject)
  | nativeReturn (src : Fin r) : Invalid bank (.native (.returnState src))
  | badAddress (j : Fin a) (addr len : Fin r) (pc : Fin p)
      (overflow : 2^w < (bank.reg addr).val + (bank.reg len).val) :
      Invalid bank (.call j addr len pc)

/-- A missing event at a real admitted callback has a concrete local rejection cause.
Private timeout is ruled out by the native path clock for every legal input burst. -/
theorem invalid_of_none (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r)
    (c : Window w) (supply : Supply) (admit : exit P pub s c = .callback (TeamOpcode.prepare P pub s).1)
    (hg : decode P pub lib fuel s c supply = none)
    (bounded : ∀ j vs, vs.length ≤ c.cap.val → (lib j).bounded fuel (vs : List (Word w))) :
    Invalid (TeamOpcode.prepare P pub s).2 (TeamOpcode.prepare P pub s).1 := by
  let b := (TeamOpcode.prepare P pub s).2
  have cap := (callback_info P pub s c _ admit).2.2
  have no : ¬ ∃ act, ((TeamOpcode.prepare P pub s).1.action (macros lib fuel) b).action = some act ∧
      act.extra ≤ c.cap.val := by
    intro ok
    have yes := (generate_isSome_iff lib fuel c.cap.val b _ supply bounded).mpr ok
    change (decode P pub lib fuel s c supply).isSome at yes
    simp [hg] at yes
  cases h : (TeamOpcode.prepare P pub s).1 with
  | sign => simp [h,TeamOpcode.Exit.action,TeamRAM.Instr.action,TeamTranscript.Action.extra] at no
  | native cb =>
    cases cb with
    | next | choose | read | write => simp [h, TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action,
        TeamRAM.Instr.action,TeamTranscript.Action.extra] at no
    | reject => exact .nativeReject
    | returnState src => exact .nativeReturn src
    | accept =>
      have terminal : P.fetch pub (macros lib fuel) s = .accept := by
        rw [← TeamOpcode.prepare_action,h]; rfl
      have hk := (accept_iff ..).mp terminal
      simp [exit,TeamLocalClock.Loop.result,hk] at admit
  | call j addr len pc =>
    have lim : (b.reg len).val ≤ c.cap.val := by
      rw [show b.reg len = opcodeBurst P s from preparedBurst P pub s h]; exact cap
    apply Invalid.badAddress
    by_contra! ok
    apply no
    rw [h]
    refine ⟨.burst (b.reg addr).val (b.reg len).val, ?_,lim⟩
    change (if (b.reg addr).val + (b.reg len).val ≤ 2^w then some _ else none) = some _
    exact ite_eq_left ok

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteCallback
section


/-! # Exact replay of every successful adaptive processor callback

The same physical site loop handles native continuations, binary choices,
ordinary probes, sign instructions and private bursts. The action and advance
conditions are the instruction semantics on its prepared register bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Work

open VPVNP BurstRAM RAMTape TeamPrivateFragment
open RAMSerialization (WordRecord)
open TeamEventRecords (physicalSlots)

variable {w H p r k a m g : ℕ} {hw : 2 ≤ w+1} {Q Γ : Type}

@[simp] theorem signBit_sign (out : Option Bool) : signBit (TeamPrivateCall.sign out) = out := by
  rcases out with _ | (_ | _) <;> rfl

@[simp] theorem times_plus (sg : Option Bool) : Loop.times sg (signBit .plus) = sg := by
  rcases sg with _ | (_ | _) <;> rfl

theorem encode_negative (b : Bool) : signBit (if b then .minus else .plus) = some b := by
  cases b <;> rfl

/-- Uniform elementary instruction budget for a callback with a burst of length
`q` and private native clock `fuel`. -/
def eventBudget (w m g fuel q : ℕ) : ℕ :=
  1200*(q+1)*(w+1) + (fuel+1)*(3*(m*g)+2) + (2*g+4)*(q*w) + 2*(m*g)+20

theorem ordinary_budget (w m g fuel : ℕ) : 186*w+227 ≤ eventBudget w m g fuel 0 := by
  unfold eventBudget; simp only [Nat.zero_add,Nat.mul_one,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]; omega

theorem burst_budget (w m g fuel q n : ℕ) (hn : n ≤ fuel) :
    1 + TeamBurstCallback.entryCost w q + TeamBurstProbe.loopTime w q 0 +
        ((2*g+4)*(q*w) + n*(3*(m*g)+2) + 2*(m*g)+6) ≤ eventBudget w m g fuel q := by
  have h := Nat.mul_le_mul_right (3*(m*g)+2) hn
  unfold eventBudget TeamBurstCallback.entryCost TeamBurstProbe.loopTime
  ring_nf at h ⊢
  omega

theorem slots_empty (tick : Word w) (bits : List Bool) (weight : TeamRAM.Sign) :
    physicalSlots (w := w) tick.val ⟨.ordinary none,[],bits,weight⟩ = [] := rfl

/-- Every successful RAM event replays on the real charged site with exactly its
old-word and native choices. Its canonical records are appended, the native
successor registers are committed, and its path contribution multiplies the
site sign before the next instruction is entered. -/
theorem callback_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (fuel : ℕ)
    (sg : Option Bool) (out : TeamOpcode.Exit p r a) (bank : PrivateRAM.LogConfig w p r)
    (e : TeamRAM.Event w) (next : TeamOpcode.State w p r) (win : Window w) (tick : Word w)
    (pub : Fin k → Word w) {rs : List (WordRecord (w+1))} {s : Stacks (Port r k (m*g))}
    (work : Ready hw H rs s) (clock : s ∘ Port.clock = win.callbackBank pub bank.reg tick)
    (action : (out.action (fun j => (lib j).eval fuel) bank).action = some e.action)
    (advance : (out.action (fun j => (lib j).eval fuel) bank).advance e.choices e.old = some (next,e.sign))
    (cap : e.action.extra ≤ win.cap.val) (time : tick.val+e.action.extra ≤ 2^w)
    (free : rs.length+2*e.old.length ≤ 4*H) (suffix : List Bool) :
    ∃ t b, t ≤ eventBudget w m g fuel e.action.extra ∧
      StackRuns (replay (Loop.code P lib)) t
        (.clock sg (.exit (.callback out)),eventBits e ++ suffix) s
        (Loop.resume (Loop.times sg (signBit e.sign)) next.pc,suffix) b ∧
      Ready hw H (rs++physicalSlots tick.val e) b ∧ b ∘ Port.clock = win.callbackBank pub next.reg tick := by
  simp only [eventBits,List.append_assoc]
  rcases e with ⟨ac,vs,bits,weight⟩
  have simpleTime : 1 ≤ eventBudget w m g fuel 0 := le_trans (by omega) (ordinary_budget w m g fuel)
  have regs (i) : s (isa (.reg i)) = wordBits (bank.reg i) := congrFun clock (.isa (.reg i))
  have st : s (.clock .stamp) = wordBits tick := congrFun clock .stamp
  have max : s (.clock .maxBurst) = wordBits win.cap := congrFun clock .maxBurst
  cases out with
  | sign negative pc =>
    change some (.ordinary none) = some ac at action
    cases action
    cases bits <;> cases vs <;> try contradiction
    change some (⟨pc,bank.reg⟩, if negative then .minus else .plus) = some (next,weight) at advance
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
    simp only [slots_empty,List.append_nil,encode_negative]
    exact ⟨1,s,simpleTime,.cons (.goto rfl) (.nil ..),work,clock⟩
  | native cb =>
    cases cb with
    | accept | reject | returnState => contradiction
    | next pc =>
      change some (.ordinary none) = some ac at action
      cases action
      cases bits <;> cases vs <;> try contradiction
      change some (⟨pc,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      simp only [slots_empty,List.append_nil,times_plus]
      exact ⟨1,s,simpleTime,.cons (.goto rfl) (.nil ..),work,clock⟩
    | choose yes no =>
      change some (.ordinary none) = some ac at action
      cases action
      rcases bits with _ | ⟨b,_ | ⟨_,tail⟩⟩ <;> cases vs <;> try contradiction
      change some (⟨if b then yes else no,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      simp only [slots_empty,List.append_nil,times_plus]
      exact ⟨1,s,simpleTime,Loop.choose_run P lib sg yes no b suffix s,work,clock⟩
    | read dst addr pc =>
      change some (.ordinary (some ((bank.reg addr).val,none))) = some ac at action
      cases action
      cases bits <;> rcases vs with _ | ⟨v,_ | ⟨_,tail⟩⟩ <;> try contradiction
      change some (⟨pc, Function.update bank.reg dst v⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      obtain ⟨t,b,ht,run,ready,bank'⟩ := memory_run P lib sg pc (.load dst addr) v suffix work pub
        ⟨pc,bank.reg⟩ (TeamTapeHandoff.chargeRegisters win.block win.global win.elapsed 0) tick win.cap clock
        (by simpa using free)
      rw [show TeamMemoryCallback.pair (.load dst addr) bank.reg tick v = _ from
        TeamEventRecords.ordinary_slots (.load dst addr) bank.reg tick v [] .plus] at ready
      simp only [times_plus]
      exact ⟨t,b,ht.trans (ordinary_budget ..),by simpa [TeamBurstProbe.choices,memoryExit] using run,ready,bank'⟩
    | write addr src pc =>
      change some (.ordinary (some ((bank.reg addr).val,some (bank.reg src)))) = some ac at action
      cases action
      cases bits <;> rcases vs with _ | ⟨v,_ | ⟨_,tail⟩⟩ <;> try contradiction
      change some (⟨pc,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      obtain ⟨t,b,ht,run,ready,bank'⟩ := memory_run P lib sg pc (.store addr src) v suffix work pub
        ⟨pc,bank.reg⟩ (TeamTapeHandoff.chargeRegisters win.block win.global win.elapsed 0) tick win.cap clock
        (by simpa using free)
      rw [show TeamMemoryCallback.pair (.store addr src) bank.reg tick v = _ from
        TeamEventRecords.ordinary_slots (.store addr src) bank.reg tick v [] .plus] at ready
      simp only [times_plus]
      exact ⟨t,b,ht.trans (ordinary_budget ..),by simpa [TeamBurstProbe.choices,memoryExit] using run,ready,bank'⟩
  | call j addr len pc =>
    change (if (bank.reg addr).val+(bank.reg len).val ≤ 2^w
      then some (.burst (bank.reg addr).val (bank.reg len).val) else none) = some ac at action
    split at action <;> try contradiction
    rename_i legal
    obtain rfl := Option.some.inj action
    change (if vs.length = (bank.reg len).val then ((lib j).eval fuel vs bits).map
      (fun z => (⟨pc,bank.reg⟩,z)) else none) = some (next,weight) at advance
    split at advance <;> try contradiction
    rename_i length
    obtain ⟨z,he,eq⟩ := Option.map_eq_some_iff.mp advance
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨n,hn,sign,u,native,rfl⟩ := ((lib j).eval_iff ..).mp he
    have range : (bank.reg addr).val+vs.length ≤ 2^w := length.symm ▸ legal
    have ticks : tick.val+vs.length ≤ 2^w := length.symm ▸ time
    obtain ⟨t,b,ht,run,ready,bank'⟩ := private_run P lib sg j addr len pc work (bank.reg addr)
      (bank.reg len) tick win.cap (regs addr) (regs len) st max ⟨cap,legal⟩ (length ▸ free)
      vs length native suffix
    have eqSlots := TeamEventRecords.burst_slots (bank.reg addr) tick vs bits (TeamPrivateCall.sign sign) range ticks
    rw [length] at eqSlots
    rw [eqSlots] at ready
    rw [length] at ht
    simp only [signBit_sign]
    exact ⟨_,_,ht.trans (burst_budget _ _ _ _ _ _ hn.le),run,ready,bank'.trans clock⟩

end TeamSite.Work

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteProcessorRoles
section


/-! # Role and frame parsing at the common signed processor

Two public role bits select the frame sources. A processor always gets one incoming
frame. Only the first takes it from the literal, and only a nonfinal processor cuts a
candidate outgoing frame. In all four cases the owner sorter receives the unconsumed
literal and interior tails exactly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout

variable {Q Γ : Type} {p r k a m g w : ℕ}

local notation "Bank" => Stacks (Layout.Port r k (m*g))

/-- Public role flags, the initial frame only at the first processor, and the residual literal. -/
def roleBytes (first last : Bool) (incoming tail : List Bool) : List Bool :=
  first :: last :: ((if first then incoming else []) ++ tail)

/-- Interior frame fields followed by the physical sorter stream. A missing endpoint
consumes no wire variables. -/
def incidentBytes (first last : Bool) (incoming outgoing tail : List Bool) : List Bool :=
  (if first then [] else incoming) ++ (if last then [] else outgoing) ++ tail

/-- Full poststate of the actual frame cutter. -/
def staged (s : Bank) (literalTail wires incoming outgoing : List Bool) : Bank :=
  Function.update (Function.update (Function.update (Function.update s metadata literalTail) incident wires)
    .incoming incoming) .outgoing outgoing

/-- Deterministic cost of reading the two flags, one incoming frame, and any outgoing frame. -/
def roleTime (last : Bool) (size : ℕ) := 2+(6*size+2)+(if last then 0 else 6*size+2)

/-- Read both role flags from the actual public stream and leave the complete frame
contents untouched until the selected cutter begins. -/
theorem roleFlags_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (s : Bank) (first last : Bool) (tail : List Bool) (hi : s metadata = first::last::tail) :
    StackRuns (code P lib) 2 .first s (.incoming first last (takeFrame (incomingSource first)).body.entry)
      (Function.update s metadata tail) := by
  refine .cons (.pop (k := metadata) (f := fun b => b.elim .reject .last) rfl) ?_
  simp only [hi,List.head?_cons,Option.elim_some,List.tail_cons]
  refine .cons (.pop (k := metadata) (f := fun b => b.elim .reject (fun last =>
    .incoming first last (takeFrame (incomingSource first)).body.entry)) rfl) ?_
  simp only [Function.update_self,List.head?_cons,Option.elim_some,List.tail_cons,Function.update_idem]
  exact .nil ..

private theorem incoming_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (s : Bank) (first last : Bool) (data tail : List Bool)
    (hi : s (incomingSource first).source = data ++ tail) (hw : s .frameWidth = List.replicate data.length true)
    (ht : s .tmp = []) (he : s (incomingSource first).dest = []) :
    StackRuns (code P lib) (6*data.length+2) (.incoming first last (takeFrame (incomingSource first)).body.entry)
      s (afterReceive last) (Function.update (Function.update s (incomingSource first).source tail) (incomingSource first).dest data) :=
  TeamLink.routine_id (takeFrame_runs (incomingSource first) s data tail hi hw ht he) (code P lib)
    (.incoming first last) (afterReceive last) (fun _ => rfl)

private theorem outgoing_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (s : Bank) (data tail : List Bool) (hi : s incident = data ++ tail)
    (hw : s .frameWidth = List.replicate data.length true) (ht : s .tmp = []) (he : s .outgoing = []) :
    StackRuns (code P lib) (6*data.length+2) (.outgoing (takeFrame .next).body.entry) s (beginBlock false)
      (Function.update (Function.update s incident tail) .outgoing data) :=
  TeamLink.routine_id (takeFrame_runs .next s data tail hi hw ht he) (code P lib)
    .outgoing (beginBlock false) (fun _ => rfl)

/-- Fixed parser on arbitrary ingress and egress payloads. The endpoint checker receives
the original bits, and every unrelated port, including the record buffer, is preserved. -/
theorem roles_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (s : Bank) (first last : Bool) (incoming outgoing literalTail wires : List Bool)
    (literal : s metadata = roleBytes first last incoming literalTail)
    (route : s incident = incidentBytes first last incoming outgoing wires)
    (width : s .frameWidth = List.replicate incoming.length true)
    (outWidth : last = false → outgoing.length = incoming.length)
    (tmp : s .tmp = []) (emptyIn : s .incoming = []) (emptyOut : s .outgoing = []) :
    StackRuns (code P lib) (roleTime last incoming.length) .first s (beginBlock last)
      (staged s literalTail wires incoming (if last then [] else outgoing)) := by
  let prefixTail := (if first then incoming else []) ++ literalTail
  let wire := (if last then [] else outgoing) ++ wires
  let s₁ := Function.update s metadata prefixTail
  let src := incomingSource first
  let tail := if first then literalTail else wire
  let s₂ := Function.update (Function.update s₁ src.source tail) src.dest incoming
  have flags := roleFlags_run P lib s first last prefixTail literal
  have take := incoming_run P lib s₁ first last incoming tail (by
    cases first <;> simp_all [s₁,incomingSource,FrameSource.source,tail,prefixTail,wire,incidentBytes,List.append_assoc])
    (by simpa [s₁] using width) (by simpa [s₁] using tmp)
    (by cases first <;> simpa [s₁,incomingSource,FrameSource.dest] using emptyIn)
  have head : StackRuns (code P lib) (2+(6*incoming.length+2)) .first s (afterReceive last) s₂ :=
    flags.trans take
  have hm : s₂ metadata = literalTail := by cases first <;> simp [s₂,s₁,prefixTail,src,incomingSource,tail,FrameSource.source,FrameSource.dest]
  have hw : s₂ incident = wire := by
    cases first <;> simp_all [s₂,s₁,src,incomingSource,tail,wire,FrameSource.source,FrameSource.dest,incidentBytes]
  have hin : s₂ .incoming = incoming := by cases first <;> simp [s₂,src,incomingSource,FrameSource.dest]
  have hout : s₂ .outgoing = [] := by cases first <;> simp [s₂,s₁,src,incomingSource,FrameSource.source,FrameSource.dest,emptyOut]
  have hs {j : Layout.Port r k (m*g)} (hneMeta : j ≠ metadata) (hneWire : j ≠ incident) (hneIn : j ≠ .incoming) :
      s₂ j = s j := by cases first <;> simp [s₂,s₁,src,incomingSource,FrameSource.source,FrameSource.dest,hneMeta,hneWire,hneIn]
  cases last with
  | true =>
    have he : s₂ = staged s literalTail wires incoming [] := by
      funext j
      by_cases h₁ : j = metadata
      · simpa [h₁,staged] using hm
      by_cases h₂ : j = incident
      · simpa [h₂,staged,wire] using hw
      by_cases h₃ : j = .incoming
      · simpa [h₃,staged] using hin
      by_cases h₄ : j = .outgoing
      · simpa [h₄,staged] using hout
      simpa [staged,h₁,h₂,h₃,h₄] using hs h₁ h₂ h₃
    simpa [roleTime,afterReceive,he] using head
  | false =>
    have second := outgoing_run P lib s₂ outgoing wires (by simpa [wire] using hw)
      (by rw [hs (j := .frameWidth) (by simp) (by simp) (by simp),outWidth rfl]; exact width)
      ((hs (j := .tmp) (by simp) (by simp) (by simp)).trans tmp) hout
    have he : Function.update (Function.update s₂ incident wires) .outgoing outgoing =
        staged s literalTail wires incoming outgoing := by
      funext j
      by_cases h₁ : j = metadata
      · simpa [h₁,staged] using hm
      by_cases h₂ : j = incident
      · simp [h₂,staged]
      by_cases h₃ : j = .incoming
      · simpa [h₃,staged] using hin
      by_cases h₄ : j = .outgoing
      · simp [h₄,staged]
      simpa [staged,h₁,h₂,h₃,h₄] using hs h₁ h₂ h₃
    simpa [roleTime,outWidth rfl,he] using head.trans second

end TeamSite.Processor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTraversal
section


/-! # Reading arbitrary proposed register links in physical processor order

Only the public initial frame is known in advance. For a tuple of locally accepted
physical leaves, the first sender checks a canonical output word, and the next
receiver sees exactly that word. Induction gives a decoded frame at every site
without imposing canonicality on the externally supplied assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteTraversal

open TeamTapeHandoff TeamContraction.Wires TeamSiteConsistency

variable {r k w : ℕ} {A : Type*}

/-- The first site uses the public frame, all others see its predecessor's exact bits. -/
def Reads (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k) (j : Fin r) (f : Frame w k) : Prop :=
  if j.val = 0 then f = first else f.bits = frameInput raw true j

/-- A nonfinal sender checks its outgoing bits; the final site instead checks acceptance. -/
def Writes (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (j : Fin r) (f : Frame w k) : Prop :=
  if j.val+1 < r then f.bits = frameInput raw false j else f.halted = true

private noncomputable def readCanonical (xs : List Bool) : Frame w k := by
  classical
  exact if h : ∃ f : Frame w k, f.bits = xs then h.choose else .accepted 0

private theorem readCanonical_bits (f : Frame w k) : readCanonical f.bits = f := by
  classical
  unfold readCanonical
  have h : ∃ g : Frame w k, g.bits = f.bits := ⟨f,rfl⟩
  rw [dite_eq_left h]
  exact Frame.bits_injective h.choose_spec

private noncomputable def inputFrame (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k)
    (j : Fin r) : Frame w k := if j.val=0 then first else readCanonical (frameInput raw true j)

private theorem adjacent_bits (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (i j : Fin r) (h : j.val=i.val+1) :
    frameInput raw false i = frameInput raw true j := by
  have hi : i.val+1 < r := h ▸ j.isLt
  have eq : frameIndex false i = frameIndex true j := by
    simp [frameIndex,hi,h]
  simp only [frameInput, eq]

/-- Traversing accepted rows constructs all native chunks and typed outputs in order,
as well as the exact physical frame checks and final accepted status. The row predicate
may also retain its emitted records, local sorting verdict, choice bits and sign. -/
theorem collect (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k)
    (R : Fin r → Frame w k → A → Frame w k → Prop)
    (row : ∀ j f, Reads raw first j f → ∃ a g, R j f a g ∧ Writes raw j g) :
    ∃ payload : Fin r → A, ∃ input output : Fin r → Frame w k,
      FrameChecks raw first input output ∧
      (∀ j, R j (input j) (payload j) (output j)) ∧ ∀ j, j.val+1=r → (output j).halted=true := by
  let input := inputFrame raw first
  have validN (n : ℕ) : ∀ h : n < r, Reads raw first ⟨n,h⟩ (input ⟨n,h⟩) := by
    induction n with
    | zero => intro h; simp [Reads,input,inputFrame]
    | succ n ih =>
      intro h
      let i : Fin r := ⟨n,by omega⟩
      let j : Fin r := ⟨n+1,h⟩
      obtain ⟨a,g,_,sent⟩ := row i _ (ih i.isLt)
      have hs : g.bits = frameInput raw false i := by simpa only [Writes,show i.val+1<r from h,ite_true] using sent
      have incoming := hs.trans (adjacent_bits raw i j rfl)
      change Reads raw first j (input j)
      simp only [Reads,input,inputFrame,show j.val≠0 from Nat.succ_ne_zero n,ite_false,← incoming,readCanonical_bits]
  choose dat output certified sent using fun j => row j (input j) (validN j.val j.isLt)
  refine ⟨dat,input,output,⟨?_,?_,?_⟩,certified,?_⟩
  · intro j h; simp [input,inputFrame,h]
  · intro j h; simpa [Reads,Nat.ne_of_gt h] using validN j.val j.isLt
  · intro j h; simpa [Writes,h] using sent j
  · intro j h; simpa [Writes,h] using sent j

/-- An already validated array passes the same per-site predecessor and output tests. -/
theorem frame_conditions (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k)
    (ins outs : Fin r → Frame w k) (frames : FrameChecks raw first ins outs)
    (final : ∀ j, j.val+1=r → (outs j).halted=true) (j : Fin r) :
    Reads raw first j (ins j) ∧ Writes raw j (outs j) := by
  constructor
  · by_cases hj : j.val=0
    · simpa [Reads,hj] using frames.initial j hj
    · simpa [Reads,hj] using frames.received j (Nat.pos_of_ne_zero hj)
  · by_cases hj : j.val+1<r
    · simpa [Writes,hj] using frames.sent j hj
    · simpa [Writes,hj] using final j (by have := j.isLt; omega)

/-- For one physical assignment the canonical incoming frames agree regardless of the
path witnesses used to reconstruct them. -/
theorem same_inputs {raw : Fin (r-1) → Fin (frameWidth k w) → Bool} {first : Frame w k}
    {i₁ o₁ i₂ o₂ : Fin r → Frame w k} (a : FrameChecks raw first i₁ o₁) (b : FrameChecks raw first i₂ o₂) :
    i₁ = i₂ := by
  funext j
  by_cases h : j.val=0
  · exact (a.initial j h).trans (b.initial j h).symm
  · exact Frame.bits_injective ((a.received j (Nat.pos_of_ne_zero h)).trans (b.received j (Nat.pos_of_ne_zero h)).symm)

end TeamSiteTraversal

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteEndpointReject
section


/-!
# Actual rejecting instruction-loop paths at a live processor

An explicit loop rejection is redirected to the invalid endpoint. An internal
callback may halt and reject at its own label. Both cases consume precisely the
loop's choice prefix, and neither can reach a verified zero-weight endpoint.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamPrivateFragment TeamLocalClock TeamTapeHandoff

variable {w p r k a m g : ℕ} {Q Γ : Type}

/-- Redirect the explicit reject label, or retain an internal rejecting callback halt.
A verified zero-weight close is excluded by its observable close label. -/
theorem loop_terminal (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (q : TeamSite.Loop.Label P Q m g) (h : TeamSite.Loop.code P lib q = .halt false)
    (bad : ∀ sg live, q ≠ .close sg live) (base : Stacks (Port r k (m*g))) (bits : List Bool) :
    ∃ t ≤ 1, ∃ z, StackRuns (replay (code P lib)) t (.loop last q,bits) base (z,bits) base ∧
      code P lib z = .halt false ∧ ∀ sg, z ≠ .done sg := by
  by_cases reject : q = .reject
  · subst q
    exact ⟨1,le_rfl,.invalid,loop_reject P lib last base bits,rfl,fun _ he => by contradiction⟩
  · refine ⟨0,Nat.zero_le _,.loop last q,.nil ..,?_,fun _ he => by contradiction⟩
    have row : code P lib (.loop last q) = (TeamSite.Loop.code P lib q).rename Port.site (Label.loop last) := by
      cases q with
      | reject => contradiction
      | close sg live => exact False.elim (bad sg live rfl)
      | _ => rfl
    rw [row,h]; rfl

/-- Decode the actual live incoming frame, replay the complete rejecting instruction
prefix and retain exactly its unused choices. The terminal is distinct from every
successful finish, including a zero-weight private return. -/
theorem live_reject (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (fits : p ≤ 2^w) (pub : Fin k → Word w) (start : TeamOpcode.State w p r)
    (H limit elapsed max : Word w) (safe : elapsed ≤ limit) (suffix script rest : List Bool)
    (base : Stacks (Port r k (m*g)))
    (ready : base ∘ startup =
      Startup.input pub H limit max ((Frame.live (packed w start.pc.val) start.reg elapsed).bits ++ suffix))
    (steps : ℕ) (q : TeamSite.Loop.Label P Q m g) (final : Stacks (TeamSite.Port r k (m*g)))
    (run : StackRuns (replay (TeamSite.Loop.code P lib)) steps
      (.clock (some false) (.enter start.pc),script)
      (installStacks TeamSite.Port.clock (base ∘ Port.site)
        (TeamLocalClock.bank pub start H (packed w (limit.val-elapsed.val)) elapsed max)) (q,rest) final)
    (halt : TeamSite.Loop.code P lib q = .halt false) (bad : ∀ sg live, q ≠ .close sg live) :
    ∃ t ≤ Startup.budget r w + 1 + steps + 1, ∃ z out, StackRuns (replay (code P lib)) t
      (.startup last (Startup.entry p r),script) base (z,rest) out ∧ code P lib z = .halt false ∧
      (∀ sg, z ≠ .done sg) ∧ ∀ i, out (.site i) = final i := by
  let f := Frame.live (packed w start.pc.val) start.reg elapsed
  let decoded := Startup.decoded pub f H (packed w (limit.val-elapsed.val)) max suffix
  let mid := installStacks startup base decoded
  obtain ⟨t,ht,first⟩ := predecessor_run P lib last fits pub f H limit max suffix script base ready
  have hv : (packed w start.pc.val).val = start.pc.val := packed_val (lt_of_lt_of_le start.pc.isLt fits)
  have hl : TeamLocalClockPC.lookup p start.pc.val = .live start.pc := by
    simpa only [hv] using TeamLocalClockPC.lookup_packed start.pc fits
  simp only [f, Startup.result, Frame.elapsed, safe, ite_true, hl, afterStartup, Startup.remaining,
    hv, start.pc.isLt, and_self] at first
  have hmid := startup_site base pub start.pc (packed w start.pc.val) start.reg H
    (packed w (limit.val-elapsed.val)) elapsed max suffix
  have body := loop_segment P lib last run mid hmid
  obtain ⟨u,hu,z,hr,hz,distinct⟩ := loop_terminal P lib last q halt bad (installStacks Port.site mid final) rest
  exact ⟨t+steps+u,by omega,z,_,(first.trans body).trans hr,hz,distinct,
    fun i => installStacks_at (fun _ _ he => Port.site.inj he) mid final i⟩

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteChunkSchedule
section


/-!
# Complete charged-block schedules for a finite signed RAM

A row begins on a live frame decoded from the shared predecessor, or propagates
an already accepted halt. A live row executes actual finite-PC charged events,
then tests the next opcode against its residual clock. Over a complete locally
accepting RAM path these row conditions are equivalent to the paper's greedy
partition together with its canonical word-sized handoff chain.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamLocalClock

variable {w p r k a : ℕ}

/-- Initial local and global countdowns installed from a decoded elapsed timestamp. -/
def blockWindow (H limit elapsed cap : Word w) : Window w :=
  ⟨H, packed w (limit.val - elapsed.val), elapsed, cap⟩

theorem blockWindow_total (H limit elapsed cap : Word w) (ht : elapsed ≤ limit) :
    limit.val = (blockWindow H limit elapsed cap).elapsed.val + (blockWindow H limit elapsed cap).global.val := by
  change limit.val = elapsed.val + (packed w (limit.val - elapsed.val)).val
  have h : elapsed.val ≤ limit.val := ht
  rw [packed_val (lt_of_le_of_lt (Nat.sub_le _ _) limit.isLt)]; omega

private theorem blockWindow_safe (H limit elapsed cap : Word w) (ht : elapsed ≤ limit) :
    (blockWindow H limit elapsed cap).Safe := by
  unfold Window.Safe
  rw [← blockWindow_total H limit elapsed cap ht]
  exact limit.isLt

/-- A local row with its actual finite-PC run and observed end exit. The tail determines
which next opcode the greedy test must inspect. -/
def ChargedRow (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (H limit cap : Word w) (input : Frame w r) (es tail : List (TeamRAM.Event w)) (output : Frame w r) : Prop :=
  match input with
  | .accepted elapsed => es = [] ∧ elapsed ≤ limit ∧ output = .accepted elapsed
  | .live word regs elapsed =>
    elapsed ≤ limit ∧ ∃ (pc : Fin p) (z : TeamOpcode.State w p r) (fin : Window w),
      word = packed w pc.val ∧
      Chunk (P.fetch pub lib) ⟨pc,regs⟩ (blockWindow H limit elapsed cap) es z fin ∧
      TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap = (chunkExit tail z, fin.bank pub z) ∧
      output = Finish.frame (chunkMode tail z) z.reg fin.elapsed

/-- All rows of the actual native finite-PC schedule with one transmitted frame at each end. -/
def ChargedRows (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (H limit cap : Word w) : Frame w r → List (List (TeamRAM.Event w)) → List (Frame w r) → Prop
  | _, [], fs => fs = []
  | _, _ :: _, [] => False
  | f, es::rows, next::fs => ChargedRow P pub lib H limit cap f es rows.flatten next ∧
    ChargedRows P pub lib H limit cap next rows fs

private theorem accept_of_exit (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (z : TeamOpcode.State w p r) (fin : Window w)
    (accept : (TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap).1 = .accepted) :
    P.fetch pub lib z = .accept := by
  apply (accept_iff P pub lib z).mpr
  cases h : TeamLocalClock.Loop.kind P z.pc with
  | accept => rfl
  | reject => simp [TeamLocalClock.Loop.result, h] at accept
  | ordinary =>
    cases hd : decision fin.block.val fin.global.val 0 <;>
      simp [TeamLocalClock.Loop.result, h, TeamLocalClock.Loop.afterGuard, hd] at accept
  | burst j =>
    by_cases size : z.reg j ≤ fin.cap
    · cases hd : decision fin.block.val fin.global.val (z.reg j).val <;>
        simp [TeamLocalClock.Loop.result, h, size, TeamLocalClock.Loop.afterGuard, hd] at accept
    · simp [TeamLocalClock.Loop.result, h, size] at accept

/-- Propagating an accepted status forces every subsequent block to be empty. -/
theorem ChargedRows.empty_halted {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap elapsed : Word w}
    {rows : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (hs : ChargedRows P pub lib H limit cap (.accepted elapsed) rows frames) : rows.flatten = [] := by
  induction rows generalizing frames with
  | nil => rfl
  | cons es rest ih =>
    cases frames with
    | nil => exact False.elim hs
    | cons f fs =>
      obtain ⟨rfl,_,rfl⟩ := hs.1
      simpa only [List.flatten_cons, List.nil_append] using ih hs.2

/-- Physical rows recover the whole finite-PC local path by concatenating the actual
charged chunks across the shared PC/register frames. No row is given the validity
of a future native path. -/
theorem ChargedRows.local_live {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap elapsed : Word w} {s : TeamOpcode.State w p r}
    {rows : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (hs : ChargedRows P pub lib H limit cap (.live (packed w s.pc.val) s.reg elapsed) rows frames)
    (fits : p ≤ 2^w) (ne : rows ≠ []) : TeamRAM.Local (P.fetch pub lib) s rows.flatten := by
  induction rows generalizing s elapsed frames with
  | nil => contradiction
  | cons es rest ih =>
    cases frames with
    | nil => exact False.elim hs
    | cons next fs =>
      obtain ⟨entry,regs⟩ := s
      obtain ⟨_,pc,z,fin,hw,run,close,rfl⟩ := hs.1
      have eq : entry = pc := by
        apply Fin.ext
        simpa only [packed_val (entry.isLt.trans_le fits), packed_val (pc.isLt.trans_le fits)] using congrArg Fin.val hw
      subst pc
      apply run.append_local
      cases hh : rest.flatten with
      | nil =>
        have hc := congrArg Prod.fst close
        simp only [chunkExit, hh, List.isEmpty_nil, ite_true] at hc
        exact accept_of_exit P pub lib z fin hc
      | cons e xs =>
        have tail := hs.2
        simp only [chunkMode, hh, List.isEmpty_cons, Bool.false_eq_true, ite_false, Finish.frame] at tail
        have nrest : rest ≠ [] := by rintro rfl; simp at hh
        rw [← hh]
        exact ih tail nrest

/-- A checked row followed by the checked remainder is greedy and its actual serialized
result equals the word-PC successor. The lookahead comes from that shared successor's
physical rows, or from the current physical accept instruction at the end. -/
theorem ChargedRow.spec {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {f next : Frame w r} {es : List (TeamRAM.Event w)}
    {rest : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (h : ChargedRow P pub lib H limit cap f es rest.flatten next)
    (tail : ChargedRows P pub lib H limit cap next rest frames) (fit : p ≤ 2^w)
    (bound : ∀ e ∈ rest.flatten, e.action.extra ≤ cap.val) :
    Team.MaximalBlock (fun e => e.action.extra) H.val es rest.flatten ∧
      nextFrame (Model.wordFetch P pub lib) limit f es = some next := by
  cases f with
  | accepted t =>
    obtain ⟨rfl,ht,rfl⟩ := h
    simp [tail.empty_halted, Team.MaximalBlock, RAMBuckets.cost, nextFrame, ht]
  | live word regs elapsed =>
    obtain ⟨ht,pc,z,fin,rfl,run,hclose,rfl⟩ := h
    have safe := blockWindow_safe H limit elapsed cap ht
    have same := (run.clock safe).2.2.2.2.2.2
    have localPath : TeamRAM.Local (P.fetch pub lib) z rest.flatten := by
      cases hh : rest.flatten with
      | nil =>
        have hc := congrArg Prod.fst hclose
        simp only [chunkExit, hh, List.isEmpty_nil, ite_true] at hc
        exact accept_of_exit P pub lib z fin hc
      | cons e xs =>
        simp only [chunkMode, hh, List.isEmpty_cons, Bool.false_eq_true, ite_false, Finish.frame] at tail
        rw [← hh]
        exact tail.local_live fit (by rintro rfl; simp at hh)
    exact ⟨(run.close_iff_maximal localPath safe (fun e he => same ▸ bound e he)).mp hclose,
      run.nextFrame localPath fit limit (blockWindow_total H limit elapsed cap ht)⟩

/-- A checked schedule induces the greedy partition and the canonical shared frame chain. -/
theorem ChargedRows.spec {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {f : Frame w r} {rows : List (List (TeamRAM.Event w))}
    {fs : List (Frame w r)} (hs : ChargedRows P pub lib H limit cap f rows fs) (fit : p ≤ 2^w)
    (bound : ∀ e ∈ rows.flatten, e.action.extra ≤ cap.val) :
    Team.ValidBlocks (fun e => e.action.extra) H.val rows ∧ Chain (Model.wordFetch P pub lib) limit f rows fs := by
  induction rows generalizing f fs with
  | nil => exact ⟨trivial, hs⟩
  | cons es rest ih =>
    cases fs with
    | nil => exact False.elim hs
    | cons next tail =>
      have bb (e) (he : e ∈ rest.flatten) := bound e (List.mem_append_right es he)
      obtain ⟨hmax,hnext⟩ := hs.1.spec hs.2 fit bb
      obtain ⟨hblocks,hchain⟩ := ih hs.2 bb
      exact ⟨⟨hmax,hblocks⟩,hnext,hchain⟩

private theorem exists_rows (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w)
    (s : TeamOpcode.State w p r) (elapsed : Word w) (input : Frame w r)
    (hin : input = .live (packed w s.pc.val) s.reg elapsed ∨ (P.fetch pub lib s = .accept ∧ input = .accepted elapsed))
    (rows : List (List (TeamRAM.Event w))) (path : TeamRAM.Local (P.fetch pub lib) s rows.flatten)
    (bounds : ∀ e ∈ rows.flatten, e.action.extra ≤ cap.val) (time : elapsed.val + cost rows.flatten ≤ limit.val)
    (greedy : Team.ValidBlocks (fun e => e.action.extra) H.val rows) :
    ∃ fs, ChargedRows P pub lib H limit cap input rows fs := by
  induction rows generalizing s elapsed input with
  | nil => exact ⟨[],rfl⟩
  | cons es rest ih =>
    change elapsed.val + cost (es ++ rest.flatten) ≤ limit.val at time
    rw [show cost (es ++ rest.flatten) = cost es + cost rest.flatten from RAMBuckets.cost_append ..] at time
    have ht : elapsed ≤ limit := show elapsed.val ≤ limit.val by omega
    have bb (e) (he : e ∈ rest.flatten) := bounds e (List.mem_append_right es he)
    rcases hin with rfl | ⟨ha,rfl⟩
    · let c := blockWindow H limit elapsed cap
      have hc := blockWindow_total H limit elapsed cap ht
      have safe := blockWindow_safe H limit elapsed cap ht
      obtain ⟨z,fin,run,valid⟩ := chunk_of_prefix (c := c) path
        (fun e he => bounds e (List.mem_append_left _ he)) greedy.1.1
        (by change cost es ≤ (packed w (limit.val-elapsed.val)).val; rw [packed_val (lt_of_le_of_lt (Nat.sub_le _ _) limit.isLt)]; omega) safe
      obtain ⟨_,_,_,_,_,clock,capEq⟩ := run.clock safe
      have localBurst (e) (he : e ∈ rest.flatten) : e.action.extra ≤ fin.cap.val := capEq ▸ bb e he
      have finish := (run.close_iff_maximal valid safe localBurst).mpr greedy.1
      let next := Finish.frame (chunkMode rest.flatten z) z.reg fin.elapsed
      have hrow : ChargedRow P pub lib H limit cap (.live (packed w s.pc.val) s.reg elapsed) es rest.flatten next :=
        ⟨ht,s.pc,z,fin,rfl,run,finish,rfl⟩
      have cont : next = .live (packed w z.pc.val) z.reg fin.elapsed ∨
          (P.fetch pub lib z = .accept ∧ next = .accepted fin.elapsed) := by
        cases hh : rest.flatten with
        | nil => exact Or.inr ⟨by rw [hh] at valid; exact valid, by simp [next, chunkMode, hh, Finish.frame]⟩
        | cons => exact Or.inl (by simp [next, chunkMode, hh, Finish.frame])
      obtain ⟨fs,hfs⟩ := ih z fin.elapsed next cont valid bb
        (by rw [clock]; change elapsed.val + cost es + cost rest.flatten ≤ limit.val; omega) greedy.2
      exact ⟨next::fs,hrow,hfs⟩
    · have empty : es ++ rest.flatten = [] := by
        cases he : es ++ rest.flatten with
        | nil => rfl
        | cons e xs =>
          change TeamRAM.Local (P.fetch pub lib) s (es ++ rest.flatten) at path
          rw [he] at path
          have h := path.1
          simp [ha, TeamRAM.Instr.action] at h
      obtain ⟨rfl,htail⟩ := List.append_eq_nil_iff.mp empty
      have cont : TeamRAM.Local (P.fetch pub lib) s rest.flatten := by rw [htail]; exact ha
      obtain ⟨fs,hfs⟩ := ih s elapsed (.accepted elapsed) (Or.inr ⟨ha,rfl⟩) cont bb
        (by simpa only [htail, cost, RAMBuckets.cost, Nat.add_zero] using (show elapsed.val ≤ limit.val from ht)) greedy.2
      exact ⟨.accepted elapsed::fs,⟨rfl,ht,rfl⟩,hfs⟩

/-- For any locally accepting, burst- and time-bounded complete path, every proposed
partition and proposed list of frames are accepted by the finite-PC charged rows exactly
when the partition is greedy and the full-word chain accepts those same frames. -/
theorem chargedRows_iff (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (fit : p ≤ 2^w)
    (s : TeamOpcode.State w p r) (rows : List (List (TeamRAM.Event w))) (fs : List (Frame w r))
    (path : TeamRAM.Local (P.fetch pub lib) s rows.flatten) (bounds : ∀ e ∈ rows.flatten, e.action.extra ≤ cap.val)
    (time : cost rows.flatten ≤ limit.val) :
    ChargedRows P pub lib H limit cap (initial (packed w s.pc.val) s.reg) rows fs ↔
      Team.ValidBlocks (fun e => e.action.extra) H.val rows ∧
      Chain (Model.wordFetch P pub lib) limit (initial (packed w s.pc.val) s.reg) rows fs := by
  refine ⟨fun h => h.spec fit bounds, ?_⟩
  rintro ⟨hg,hc⟩
  obtain ⟨fs',hs⟩ := exists_rows P pub lib H limit cap s 0 _ (Or.inl rfl) rows path bounds (by simpa using time) hg
  obtain rfl := chain_unique _ _ (hs.spec fit bounds).2 hc
  exact hs

end TeamSite

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteSupply
section


/-! # Finite processor executions on arbitrary choice supplies

One local processor follows its signed RAM instructions until acceptance, greedy
handoff or rejection. Every successful instruction reduces the local countdown
by at least one. This gives a finite execution on every infinite choice supply,
including branches of signed private routines that return zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices

variable {Q Γ : Type} {w p r k a m g : ℕ}

/-- End of a processor's local execution. A handoff retains the final state's PC. -/
inductive Verdict where
  | accepted | handoff | reject
  deriving DecidableEq

/-- Exact guarded instruction history for a single processor on one branch supply.
The final state/window are the ones reached after the listed successful events. -/
inductive Run (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) :
    TeamOpcode.State w p r → Window w → Supply → List (TeamRAM.Event w) →
    TeamOpcode.State w p r → Window w → Verdict → Prop
  | accept {s c supply} (terminal : exit P pub s c = .accepted) :
      Run P pub lib fuel s c supply [] s c .accepted
  | handoff {s c supply} (refused : exit P pub s c = .handoff s.pc) :
      Run P pub lib fuel s c supply [] s c .handoff
  | rejectGuard {s c supply} (refused : exit P pub s c = .reject) :
      Run P pub lib fuel s c supply [] s c .reject
  | rejectCallback {s c supply} (admit : exit P pub s c = .callback (TeamOpcode.prepare P pub s).1)
      (failed : decode P pub lib fuel s c supply = none)
      (reason : Invalid (TeamOpcode.prepare P pub s).2 (TeamOpcode.prepare P pub s).1) :
      Run P pub lib fuel s c supply [] s c .reject
  | cons {s c supply z es last fin verdict}
      (admit : exit P pub s c = .callback (TeamOpcode.prepare P pub s).1)
      (decoded : decode P pub lib fuel s c supply = some z)
      (fits : c.Fits z.event.action.extra)
      (tail : Run P pub lib fuel z.state (c.charge z.event.action.extra) (drop supply z.bits.length) es last fin verdict) :
      Run P pub lib fuel s c supply (z.event::es) last fin verdict

/-- The generated prepared event agrees with the original RAM fetch and its advance.
The next processor instruction gets the suffix following the complete event spelling. -/
theorem decode_iff (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r) (c : Window w)
    (supply : Supply) (z : Next w p r) :
    decode P pub lib fuel s c supply = some z ↔
      (P.fetch pub (macros lib fuel) s).action = some z.event.action ∧
      (P.fetch pub (macros lib fuel) s).advance z.event.choices z.event.old = some (z.state,z.event.sign) ∧
      z.event.action.extra ≤ c.cap.val ∧ Prefix supply z.bits := by
  rw [decode, generate_iff, TeamOpcode.prepare_action]

/-- Every supplied stream has a finite local execution. The native private clock
is required only on word lists admitted by the processor's burst cap. -/
theorem exists_run (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r) (c : Window w)
    (supply : Supply) (safe : c.Safe)
    (bounded : ∀ j vs, vs.length ≤ c.cap.val → (lib j).bounded fuel (vs : List (Word w))) :
    ∃ es last fin verdict, Run P pub lib fuel s c supply es last fin verdict := by
  cases hg : exit P pub s c with
  | accepted => exact ⟨_,_,_,_,.accept hg⟩
  | reject => exact ⟨_,_,_,_,.rejectGuard hg⟩
  | handoff pc => obtain rfl := handoff_pc P pub s c pc hg; exact ⟨_,_,_,_,.handoff hg⟩
  | callback out =>
    obtain ⟨rfl, fits, _⟩ := callback_info P pub s c out hg
    cases hd : decode P pub lib fuel s c supply with
    | none => exact ⟨_,_,_,_,.rejectCallback hg hd (invalid_of_none P pub lib fuel s c supply hg hd bounded)⟩
    | some z =>
      obtain ⟨ha,_,_,_⟩ := (decode_iff ..).mp hd
      rw [opcodeBurst_eq P pub (macros lib fuel) s z.event.action ha] at fits
      have charged := c.charged_values z.event.action.extra safe fits
      obtain ⟨es,last,fin,v,tail⟩ := exists_run P pub lib fuel z.state (c.charge z.event.action.extra)
        (drop supply z.bits.length) charged.2.2.2 bounded
      exact ⟨_,last,fin,v,.cons hg hd fits tail⟩
termination_by c.block.val
decreasing_by
  rw [charged.1]
  have := fits.1
  omega

variable {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {lib : Fin a → Macro Q Γ m g}
  {fuel : ℕ} {s last : TeamOpcode.State w p r} {c fin : Window w} {supply : Supply}
  {es : List (TeamRAM.Event w)} {verdict : Verdict}

/-- The events before the terminal verdict form a genuine guarded signed RAM chunk. -/
theorem Run.chunk (run : Run P pub lib fuel s c supply es last fin verdict) :
    Chunk (P.fetch pub (macros lib fuel)) s c es last fin := by
  induction run with
  | accept | handoff | rejectGuard | rejectCallback => exact .nil ..
  | cons _ decoded fits _ ih =>
    obtain ⟨ha,hn,hcap,_⟩ := (decode_iff ..).mp decoded
    exact .cons ha hn fits hcap ih

/-- The successful instruction history consumes exactly one finite initial segment.
The terminating refusal or failure consumes no additional choices. -/
theorem Run.prefix (run : Run P pub lib fuel s c supply es last fin verdict) :
    Prefix supply (chunkBits es) := by
  induction run with
  | accept | handoff | rejectGuard | rejectCallback => rfl
  | cons _ decoded _ _ ih =>
    exact (prefix_append ..).mpr ⟨((decode_iff ..).mp decoded).2.2.2,ih⟩

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteRun
section


/-! # Replaying a complete charged RAM event in the physical instruction loop

Starting at a fetch label, the finite processor charges its real countdown,
executes the complete native callback and restores the instruction boundary.
Its only new record bytes and consumed choices are precisely those specified
by the native event.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape TeamPrivateFragment TeamTapeHandoff
open BurstRAM (Word wordBits)
open RAMSerialization (WordRecord)
open TeamRAM (Event)
open TeamEventRecords (physicalSlots)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- Uniform cost of fetching, charging, executing and clearing one callback. -/
def instructionBudget (w m g fuel q : ℕ) : ℕ :=
  1050*(w+1)^2 + Work.eventBudget w m g fuel q + (w+1)

/-- Complete sequence of physically stored slots from a chronological list of events. -/
abbrev chunkSlots (t : ℕ) (es : List (Event w)) := TeamEventRecords.historySlots t es

/-- The sort buffer uses two records per logical probe, within its reserved ticks. -/
theorem slots_length_le (t : ℕ) (e : Event w) : (physicalSlots t e).length ≤ 2*(1+e.action.extra) := by
  have pairs {v : ℕ} (xs : List (TeamRecords.Record (Word v))) :
      (xs.flatMap TeamRecords.pair).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, ih]
      change 2+2*xs.length = 2*(xs.length+1); omega
  simp only [physicalSlots, TeamEventRecords.physicalFields, List.length_map, pairs]
  apply Nat.mul_le_mul_left
  simp only [TeamEventRecords.eventFields, List.length_zipWith, TeamEventRecords.access_length]
  cases e.action with
  | ordinary x => cases x <;> simp [TeamTranscript.Action.extra]
  | burst x q => simp [TeamTranscript.Action.extra]

theorem old_length_le {S : Type*} (i : TeamRAM.Instr w S) (e : Event w) (s : S)
    (act : i.action = some e.action) (go : i.advance e.choices e.old = some (s,e.sign)) :
    e.old.length ≤ 1+e.action.extra := by
  rw [← TeamEventRecords.arity_of_advance i e s act go 0, TeamEventRecords.access_length]
  cases e.action with
  | ordinary x => cases x <;> simp [TeamTranscript.Action.extra]
  | burst x q => simp [TeamTranscript.Action.extra]

theorem charged_result (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (M : TeamOpcode.Macros w a) (s : TeamOpcode.State w p r) (c : Window w) (e : Event w)
    (act : (P.fetch pub M s).action = some e.action) (cap : e.action.extra ≤ c.cap.val)
    (fits : c.Fits e.action.extra) :
    TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap =
      (.callback (TeamOpcode.prepare P pub s).1,
       (c.charge e.action.extra).callbackBank pub (TeamOpcode.prepare P pub s).2.reg c.first) := by
  let q := opcodeBurst P s
  have hq : q.val = e.action.extra := opcodeBurst_eq P pub M s _ act
  have gate : decision c.block.val c.global.val q.val = .execute := (decision_execute_iff ..).2 (hq ▸ fits)
  rw [result_action P pub M s c _ act cap, TeamLocalClock.Loop.afterGuard, gate]
  change (TeamLocalClock.Loop.Exit.callback _, TeamLocalClock.banks _ _ _ _ _) = _
  rw [Prod.mk.injEq, and_iff_right rfl]
  funext u
  obtain ⟨persist,writes⟩ := prepared_clean P pub s
  cases u with
  | isa j => simp [TeamLocalClock.banks, Window.callbackBank, ISA.configBank, persist, writes]
  | meter j => simp [TeamLocalClock.banks, Window.callbackBank, Window.charge, ← hq, q]
  | stamp | copyScratch | maxBurst => rfl

/-- Clearing a callback timestamp restores the actual canonical fetch bank, with the
returned register state and already charged countdowns. -/
theorem reset_clock (c : Window w) (pub : Fin k → Word w) (s : TeamOpcode.State w p r) (tick : Word w)
    {d : ℕ} (b : Stacks (Port r k d)) (h : b ∘ Port.clock = c.callbackBank pub s.reg tick) :
    Function.update b (.clock .stamp) [] ∘ Port.clock = c.bank pub s := by
  funext u
  by_cases hu : u = .stamp
  · subst u; simp [Window.bank, TeamLocalClock.bank, TeamLocalClock.banks]
  · have ne : (Port.clock u : Port r k d) ≠ .clock .stamp := fun e => hu (Port.clock.inj e)
    rw [Function.comp_apply, Function.update_of_ne ne, show b (.clock u) = c.callbackBank pub s.reg tick u from congrFun h u]
    cases u <;> first | rfl | contradiction

/-- One full charged native instruction, with no hidden choices in dispatch or reset.
The output is ready for any subsequent instruction on the same bank. -/
theorem event_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (fuel : ℕ)
    (pub : Fin k → Word w) (s next : TeamOpcode.State w p r) (c : Window w) (sg : Option Bool)
    (e : Event w) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (rest : List Bool)
    (safe : c.Safe) (fits : c.Fits e.action.extra) (cap : e.action.extra ≤ c.cap.val)
    (act : (P.fetch pub (fun j => (lib j).eval fuel) s).action = some e.action)
    (go : (P.fetch pub (fun j => (lib j).eval fuel) s).advance e.choices e.old = some (next,e.sign))
    (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ n out, n ≤ instructionBudget w m g fuel e.action.extra ∧
      StackRuns (replay (Loop.code P lib)) n (.clock sg (.enter s.pc),eventBits e++rest) base
        (.clock (Loop.times sg (signBit e.sign)) (.enter next.pc),rest) out ∧
      Work.Ready hw H (rs++physicalSlots (c.elapsed.val+1) e) out ∧
      out ∘ Port.clock = (c.charge e.action.extra).bank pub next ∧
      (rs++physicalSlots (c.elapsed.val+1) e).length + 2*(c.charge e.action.extra).block.val ≤ 4*H := by
  let M : TeamOpcode.Macros w a := fun j => (lib j).eval fuel
  let prep := TeamOpcode.prepare P pub s
  let win := c.charge e.action.extra
  let ticks := c.first
  let cb := win.callbackBank pub prep.2.reg ticks
  let mid := installStacks Port.clock base cb
  have cr := charged_result P pub M s c e act cap fits
  obtain ⟨n,hn,guard⟩ := Loop.clock_run P lib sg pub s c.block c.global c.elapsed c.cap safe base clock (eventBits e++rest)
  rw [cr] at guard
  have cm : mid ∘ Port.clock = cb := funext fun u => installStacks_at (fun _ _ he => Port.clock.inj he) ..
  rw [← TeamOpcode.prepare_action] at act go
  have first := c.first_val safe fits
  obtain ⟨hblock,_,htime,hs⟩ := c.charged_values e.action.extra safe fits
  have tickBound : ticks.val+e.action.extra ≤ 2^w := by
    have he := (c.charge e.action.extra).elapsed.isLt
    change c.first.val + _ ≤ _; rw [first]; omega
  have count := old_length_le _ _ _ act go
  have room := fits.1
  obtain ⟨t,b,ht,callback,hr,cbank⟩ := Work.callback_run P lib fuel sg prep.1 prep.2 e next win ticks pub
    (ready.installClock cb) cm act go cap tickBound (by omega) rest
  have reset := Loop.reset_run P lib (Loop.times sg (signBit e.sign)) next.pc b rest
  have tickLen : (b (.clock .stamp)).length = w := (congrArg List.length (congrFun cbank .stamp)).trans (BurstRAM.length_wordBits _)
  rw [tickLen] at reset
  rw [show ticks.val = c.elapsed.val+1 from first] at hr
  refine ⟨_,_,Nat.add_le_add_right (Nat.add_le_add hn ht) _, (guard.trans callback).trans reset,hr.reset,
    reset_clock win pub next ticks b cbank,?_⟩
  rw [List.length_append,hblock]
  have hlen := slots_length_le (c.elapsed.val+1) e
  omega

end TeamSite

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteProcessorSortReplay
section


/-! # Deterministic terminal witnesses of the physical signed team sorter

The record routing and sorting routines read their branches from stacks. Their unique
terminal execution leaves an arbitrary suffix of private choice bits untouched. The
unmasked sorter verdict records whether the physical assignment is consistent even when
the incoming signed weight is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape RAMSerialization Layout TeamTapeSorting
attribute [local instance] TeamTapeSorting.portDecidableEq

private def quiet {K Q : Type} : StackOp K Q → Bool
  | .choose .. => false
  | _ => true

private theorem terminal_quiet (q : SitePost.terminal.State) : quiet (SitePost.terminal.body.code q) = true := by
  rcases q with (q | q)
  · rcases q with (q | ⟨_,q⟩)
    · cases q <;> rfl
    · cases q with
      | field m j ok phase => cases phase <;> rfl
      | _ => rfl
  · cases q <;> rfl

variable {K L Q : Type} [DecidableEq K] [DecidableEq L]

/-- An internal halting row reached by a deterministic execution. The routine's ordinary
return port is excluded so the verdict survives installation into a larger routine. -/
private def Ends (r : FiniteRoutine K) (s : Stacks K) := ∃ t q out b,
  StackRuns r.body.standalone t (some r.body.entry) s (some q) out ∧ r.body.code q = .halt b

private theorem terminal_of_stops (r : FiniteRoutine K) (det : ∀ q, quiet (r.body.code q) = true)
    (n : ℕ) (q : Option r.State) (s : Stacks K) (stop : r.body.AllStopsFrom (fun _ _ => False) n q s) :
    ∃ t u out b, StackRuns r.body.standalone t q s (some u) out ∧ r.body.code u = .halt b := by
  induction n generalizing q s with
  | zero => cases q <;> exact stop.elim
  | succ n ih =>
    cases q with
    | none => exact stop.elim
    | some q =>
      rw [Routine.AllStopsFrom] at stop
      have go {q' s'} (step : StackStep r.body.standalone (some q) s q' s')
          (h : r.body.AllStopsFrom (fun _ _ => False) n q' s') :
          ∃ t u out b, StackRuns r.body.standalone t (some q) s (some u) out ∧ r.body.code u = .halt b := by
        obtain ⟨t,u,out,b,run,halt⟩ := ih q' s' h
        exact ⟨t+1,u,out,b,StackRuns.cons step run,halt⟩
      cases he : r.body.code q with
      | push k b u => exact go (.push he) (by simpa only [he] using stop)
      | pop k f => exact go (.pop he) (by simpa only [he] using stop)
      | goto u => exact go (.goto he) (by simpa only [he] using stop)
      | choose l h => have hh := det q; simp [he,quiet] at hh
      | halt b => exact ⟨0,q,s,b,.nil ..,he⟩

private theorem installed {src : Routine K Q} {R : Type} {target : Routine K R}
    (labels : Q → R) (next : Option R) (rows : ∀ u, target.code (labels u) = src.install labels next u)
    {q u s out t} (run : StackRuns src.standalone t (some q) s (some u) out) :
    StackRuns target.standalone t (some (labels q)) s (some (labels u)) out := by
  let lab (x : Option Q) := x.elim next (some ∘ labels)
  have h := run.lift id Function.injective_id lab s (target := target.standalone) (by
    rintro (_ | i) h
    · contradiction
    · exact rows i)
  have eq (v : Stacks K) : installStacks id s v = v := funext fun i => installStacks_at Function.injective_id ..
  simpa only [lab,Option.elim_some,Function.comp_apply,eq] using h

private theorem followed {a b : FiniteRoutine K} {s mid : Stacks K} {n : ℕ}
    (first : a.Runs n s mid) (last : Ends b mid) : Ends (a.followedBy b) s := by
  obtain ⟨t,q,out,ok,run,halt⟩ := last
  let target := (a.followedBy b).body
  have l := first.link target Sum.inl (some (.inr b.body.entry)) (fun _ => rfl)
  have r := installed Sum.inr none (target := target) (fun _ => rfl) run
  exact ⟨_,.inr q,out,ok,l.trans r,by change (b.body.code q).rename _ _ = _; rw [halt]; rfl⟩

private theorem on_ports {r : FiniteRoutine K} (ports : K → L) (inj : Function.Injective ports)
    (s : Stacks L) (h : Ends r (s ∘ ports)) : Ends (r.onPorts ports) s := by
  obtain ⟨t,q,out,b,run,halt⟩ := h
  have lift := run.lift ports inj id s (target := (r.onPorts ports).body.standalone) (by
    intro i _; cases i <;> rfl)
  rw [installStacks_eq inj s (s ∘ ports) (fun _ => rfl)] at lift
  exact ⟨t,q,_,b,lift,by change (r.body.code q).rename _ _ = _; rw [halt]; rfl⟩

variable {d e w : ℕ}

private theorem site_ends (hw : 2 ≤ w) (cap : 2^d*2^e < 2^w) (a : Fields d e w)
    (v : Word d) (x : ℕ → Option (WordRecord w)) : Ends TeamTapeSorting.program (siteInput hw a v x) := by
  let prev := incoming a v
  let sent := outgoing a v
  let raw := rawBlock hw e v x
  let tail := (List.ofFn (RAMLayout.incidentBits (embedFields a) v)).drop (16*w)
  let flags := [Sorter.verifyOK sent sent,Sorter.verifyOK prev prev]
  obtain ⟨out,guardRun,hbank⟩ := guard_runs v prev sent (raw,[]) tail
  change guard.Runs _ (siteInput hw a v x) out at guardRun
  change out ∘ Sum.inr = SitePost.prestate v prev sent (raw,flags) tail at hbank
  apply followed guardRun
  apply on_ports Sum.inr Sum.inr_injective
  rw [hbank]
  have can : SortReplay.CanonicalBlock hw raw := fun i => (SortReplay.canonical_iff hw _).mpr ⟨_,rfl⟩
  obtain ⟨t,_,y,run,_,_,_⟩ := SitePost.prepareSort_messages hw cap (embedFields a) v prev sent (raw,flags) can
  apply followed run
  exact terminal_of_stops SitePost.terminal terminal_quiet _ _ _ (SitePost.terminal_total v prev sent y _ 0)

private def firstLane (r : FiniteRoutine K) : FiniteRoutine K := .ofRoutine
  { entry := r.body.entry
    code := fun q => match r.body.code q with
      | .halt true => .goto none
      | op => op }

private theorem both_ends (r : FiniteRoutine K) (s : Stacks (Bool × K))
    (low : Ends r (s ∘ Prod.mk false)) (high : Ends r (s ∘ Prod.mk true)) : Ends (Lanes.both r) s := by
  let a := (firstLane r).onPorts (Prod.mk false)
  let b := r.onPorts (Prod.mk true)
  have eq : Lanes.both r = a.followedBy b := by
    unfold Lanes.both a b
    congr 3
    change Routine.mk _ _ = Routine.mk _ _
    congr 1
    funext q
    cases he : r.body.code q <;> first | rfl | (rename_i ok; cases ok <;> rfl)
  rw [eq]
  have inj (i : Bool) : Function.Injective (Prod.mk i : K → Bool × K) := fun _ _ h => (Prod.mk.inj h).2
  obtain ⟨t,q,out,ok,run,halt⟩ := low
  let z := installStacks (Prod.mk false) s out
  have h := run.lift (Prod.mk false) (inj false) id s (target := a.body.standalone) (by
    rintro (_|u) h
    · contradiction
    · change (((match r.body.code u with | .halt true => StackOp.goto none | op => op)).rename _ id) = _
      change (r.body.code u).returns = false at h
      cases op : r.body.code u <;> simp_all only [Routine.standalone,Routine.close,StackOp.returns,Bool.true_eq_false] <;> rfl)
  rw [installStacks_eq (inj false) s (s ∘ Prod.mk false) (fun _ => rfl)] at h
  change StackRuns a.body.standalone t (some a.body.entry) s (some q) z at h
  cases ok with
  | false =>
    have last : a.body.code q = .halt false := by change ((match r.body.code q with | .halt true => StackOp.goto none | op => op).rename _ id) = _; rw [halt]; rfl
    exact ⟨_,.inl q,z,false,installed Sum.inl (some (.inr b.body.entry)) (target := (a.followedBy b).body)
      (fun _ => rfl) h, by change (a.body.code q).rename _ _ = _; rw [last]; rfl⟩
  | true =>
    have last : a.body.standalone (some q) = .goto none := by change ((match r.body.code q with | .halt true => StackOp.goto none | op => op).rename _ id) = _; rw [halt]; rfl
    apply followed (h.trans (.cons (.goto last) (.nil ..)))
    apply on_ports (Prod.mk true) (inj true)
    have same : z ∘ Prod.mk true = s ∘ Prod.mk true := funext fun i => installStacks_outside s out (by simp)
    rwa [same]

private theorem pop_low {U V : Type} [Fintype U] [Fintype V] (port : K) (low : FiniteRoutine K) (high : Routine K U)
    (missing : Routine K V) (s : Stacks K) (tail : List Bool) (h : s port = false :: tail)
    (st : Ends low (Function.update s port tail)) : Ends (.ofRoutine (Routine.popCase port missing low.body high)) s := by
  let outer := Routine.popCase port missing low.body high
  obtain ⟨t,q,out,ok,run,halt⟩ := st
  let lab : low.State → Unit ⊕ (V ⊕ (low.State ⊕ U)) := Sum.inr ∘ Sum.inr ∘ Sum.inl
  have follow := installed lab none (target := outer) (fun _ => rfl) run
  have step : StackStep outer.standalone (some outer.entry) s (some (lab low.body.entry)) (Function.update s port tail) := by
    simpa only [lab,Function.comp_apply,h,List.head?_cons,List.tail_cons] using StackStep.pop (code := outer.standalone) (s := s)
      (q := some outer.entry) (show outer.standalone (some outer.entry) = .pop port _ from rfl)
  exact ⟨_,lab q,out,ok,.cons step follow,by change (low.body.code q).rename _ _ = _; rw [halt]; rfl⟩

private theorem pop_high {U V : Type} [Fintype U] [Fintype V] (port : K) (low : Routine K U) (high : FiniteRoutine K)
    (missing : Routine K V) (s : Stacks K) (tail : List Bool) (h : s port = true :: tail)
    (st : Ends high (Function.update s port tail)) : Ends (.ofRoutine (Routine.popCase port missing low high.body)) s := by
  let outer := Routine.popCase port missing low high.body
  obtain ⟨t,q,out,ok,run,halt⟩ := st
  let lab : high.State → Unit ⊕ (V ⊕ (U ⊕ high.State)) := Sum.inr ∘ Sum.inr ∘ Sum.inr
  have follow := installed lab none (target := outer) (fun _ => rfl) run
  have step : StackStep outer.standalone (some outer.entry) s (some (lab high.body.entry)) (Function.update s port tail) := by
    simpa only [lab,Function.comp_apply,h,List.head?_cons,List.tail_cons] using StackStep.pop (code := outer.standalone) (s := s)
      (q := some outer.entry) (show outer.standalone (some outer.entry) = .pop port _ from rfl)
  exact ⟨_,lab q,out,ok,.cons step follow,by change (high.body.code q).rename _ _ = _; rw [halt]; rfl⟩

private theorem owner_ends (hw : 2 ≤ w) (cap : 2^d*2^e < 2^w) (a : Fields d e w)
    (v : Word d) (x : ℕ → Option (WordRecord w)) (other : Option (Word d))
    (s : Stacks TeamTapeInputRoute.Verify.Port) (tail : List Bool)
    (flag : s (.inr TeamTapeInputRoute.secondFlag) = other.isSome :: tail)
    (real : s ∘ TeamTapeInputRoute.Verify.lanePort false = siteInput hw a v x)
    (virt : ∀ u, other = some u → s ∘ TeamTapeInputRoute.Verify.lanePort true = siteInput hw a u x) :
    Ends TeamTapeInputRoute.Verify.terminal s := by
  let port : TeamTapeInputRoute.Verify.Port := .inr TeamTapeInputRoute.secondFlag
  let pair (i : Bool × TeamTapeSorting.Port) := TeamTapeInputRoute.Verify.lanePort i.1 i.2
  let low := TeamTapeSorting.program.onPorts (TeamTapeInputRoute.Verify.lanePort false)
  let high := (Lanes.both TeamTapeSorting.program).onPorts pair
  let after := Function.update s port tail
  have eq (b : Bool) : after ∘ TeamTapeInputRoute.Verify.lanePort b = s ∘ TeamTapeInputRoute.Verify.lanePort b := by
    funext i; cases i <;> simp [after,port,TeamTapeInputRoute.Verify.lanePort]
  have hi : Function.Injective pair := by
    rintro ⟨b,i|i⟩ ⟨j,k|k⟩ he <;> simp_all [pair,TeamTapeInputRoute.Verify.lanePort]
  cases other with
  | none =>
    apply pop_low port low high.body (Routine.halt false) s tail flag
    apply on_ports _ (fun i j h => (Prod.mk.inj (hi (a₁ := (false,i)) (a₂ := (false,j)) h)).2)
    change Ends _ (after ∘ _)
    rw [eq,real]; exact site_ends hw cap a v x
  | some u =>
    apply pop_high port low.body high (Routine.halt false) s tail flag
    apply on_ports pair hi
    apply both_ends
    · change Ends _ (after ∘ TeamTapeInputRoute.Verify.lanePort false)
      rw [eq,real]; exact site_ends hw cap a v x
    · change Ends _ (after ∘ TeamTapeInputRoute.Verify.lanePort true)
      rw [eq,virt u rfl]; exact site_ends hw cap a u x

private theorem before_clock {C : StackCode K Q} {n q s u out t}
    (run : StackRuns C n q s u out) (stop : StopsWithin C t q s) : n < t := by
  by_contra hn
  have h := (run.stopsWithin_iff 0).mp (stop.mono (by omega))
  exact h

private theorem raw_sort_replay (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w) (f : Fields d e w)
    (v : Word d) (other : Option (Word d)) (rows : Word d → List (WordRecord w))
    (empty : ∀ u, other = some u → rows u = []) (raw : Stacks TeamTapeInputRoute.Port)
    (tail rest : List Bool) (hd : d ≤ n) (hw : w ≤ n) (hc : 2^e ≤ n) (hL : TeamTapeInputRoute.comparisonSize d e w ≤ n)
    (hi : raw TeamTapeInputRoute.metadata = TeamTapeInputRoute.metadataBits n e w v other ++ tail)
    (hs : raw TeamTapeInputRoute.source = TeamTapeInputRoute.ownerBits f v other ++ rest)
    (width : (raw TeamTapeInputRoute.widthSource).length = w) (bucket : (raw TeamTapeInputRoute.bucket).length = 2^e)
    (suffix : raw .suffixSize = []) (bits : raw (.entry (.inl .bits)) = []) (hh : raw (.entry (.inl .high)) = [])
    (tmp : raw (.entry (.inl .scratch)) = []) (count : raw (.work .count) = []) (scratch : raw (.work .tmp) = [])
    (post : ∀ b i, raw (.post b i) = [])
    (closed : raw TeamTapeInputRoute.closedBlock = List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) (rows v))))
    (fuel : ℕ) (budget : 600*(n+1)^2+2*siteBudget d e w+1 ≤ fuel) :
    let r := TeamTapeInputRoute.Verify.processor
    let ok := TeamTapeInputRoute.Verify.ownerValid hw₂ cap f (rowInput e rows) v other
    ∃ t < fuel, ∃ q out b, StackRuns r.body.standalone t (some r.body.entry) (TeamTapeInputRoute.Verify.initial raw)
      (some q) out ∧ r.body.code q = .halt b ∧ (b = true ↔ ok) := by
  intro r ok
  obtain ⟨_,_,out,run,_,_,hflag,hfirst,hsecond,_,_⟩ := TeamTapeInputRoute.loader_spec n hw₂ f v other raw tail rest (rows v)
    hd hw hc hL hi hs width bucket suffix bits hh tmp count scratch post closed
  have load := run.lift Sum.inr Sum.inr_injective id (TeamTapeInputRoute.Verify.initial raw)
    (target := (TeamTapeInputRoute.loader.onPorts Sum.inr).body.standalone) (by intro q _; cases q <;> rfl)
  have eq (x : Stacks TeamTapeInputRoute.Port) : installStacks Sum.inr (TeamTapeInputRoute.Verify.initial raw) x =
      TeamTapeInputRoute.Verify.initial x := by
    apply installStacks_frame (target := TeamTapeInputRoute.Verify.initial x) (small := x) Sum.inr_injective (fun _ => rfl)
    rintro (i|i) h; exacts [rfl,(h i rfl).elim]
  rw [eq,eq] at load
  have bank_eq (lane : Bool) (u : Word d) (h : out ∘ TeamTapeInputRoute.Port.post lane = SitePost.prestate u (incoming f u) (outgoing f u)
      (SortReplay.emittedBlock hw₂ e (rows u),[]) (TeamTapeInputRoute.comparisonBits f u)) :
      TeamTapeInputRoute.Verify.initial out ∘ TeamTapeInputRoute.Verify.lanePort lane = siteInput hw₂ f u (rowInput e rows) := by
    rw [siteInput,rawBlock_eq_emitted]; funext i; cases i with | inl => rfl | inr => exact congrFun h _
  have endRun : Ends r (TeamTapeInputRoute.Verify.initial raw) := followed load (owner_ends hw₂ cap f v (rowInput e rows) other
    _ _ hflag (bank_eq _ _ hfirst) (fun u hu => bank_eq _ _ (by simpa only [empty u hu] using hsecond u hu)))
  obtain ⟨t,q,out,b,path,halt⟩ := endRun
  have spec := TeamTapeInputRoute.Verify.processor_spec n hw₂ cap f v other rows empty raw tail rest hd hw hc hL hi hs
    width bucket suffix bits hh tmp count scratch post closed fuel budget
  have bound : t < fuel := before_clock path ((Routine.stopsWithin_close_iff ..).2 (spec.2 _))
  refine ⟨t,bound,q,out,b,path,halt,?_⟩
  let rem := fuel - (t+1)
  have he : rem+1+t = fuel := by dsimp [rem]; omega
  have countEq := path.paths (rem+1)
  rw [he,stackPaths,show r.body.standalone (some q) = .halt b from halt,Routine.stackPaths_close] at countEq
  have verdict := (spec.1 (fun n _ => if n = 0 then 0 else false.toNat)).symm.trans countEq
  change (@ite ℕ ok (Classical.propDecidable _) 1 0) = b.toNat at verdict
  by_cases h : ok <;> cases b <;> simp [h] at verdict ⊢

variable {Γ : Type} {p r k a m g n : ℕ}

/-- The actual two-lane sorter reaches an internal terminal without reading any choices.
Its unmasked halt records owner validity. Its physical halt also accounts for zero weight. -/
theorem sort_replay (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w) (f : Fields d e w) (v : Word d)
    (other : Option (Word d)) (rows : Word d → List (WordRecord w))
    (empty : ∀ u, other = some u → rows u = []) (s : Stacks (Layout.Port r k (m*g)))
    (ready : RouteReady n f v other s) (hd : d ≤ n) (hw : w ≤ n) (hc : 2^e ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize d e w ≤ n)
    (closed : s (buffer .output) = List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) (rows v))))
    (fuel : ℕ) (budget : 600*(n+1)^2+2*siteBudget d e w+1 ≤ fuel) :
    let checker := TeamTapeInputRoute.Verify.processor.body
    ∃ t < fuel, ∃ q out b, (∀ suffix, StackRuns (TeamPrivateFragment.replay (code P lib)) t
      (.sort sg (some checker.entry),suffix) s (.sort sg (some q),suffix) out) ∧
      checker.code q = .halt b ∧ (b = true ↔ TeamTapeInputRoute.Verify.ownerValid hw₂ cap f (rowInput e rows) v other) ∧
      code P lib (.sort sg (some q)) = .halt (b && sg.isSome) := by
  intro checker
  let raw := s ∘ Layout.Port.route ∘ Sum.inr
  have eq : s ∘ Layout.Port.route = TeamTapeInputRoute.Verify.initial raw := by
    funext i; cases i with | inl i => exact ready.guard i | inr i => rfl
  rcases ready.literal with ⟨tail,hi⟩; rcases ready.wires with ⟨rest,hs⟩
  obtain ⟨t,ht,q,out,b,run,halt,hb⟩ := raw_sort_replay n hw₂ cap f v other rows empty raw tail rest hd hw hc hL
    hi hs ready.width ready.bucket ready.suffix ready.bits ready.high ready.tmp ready.count ready.scratch ready.post closed fuel budget
  have inj : Function.Injective (Layout.Port.route (r := r) (k := k) (d := m*g)) := fun _ _ h => Layout.Port.route.inj h
  have h := run.lift Layout.Port.route inj (.sort sg) s (target := code P lib) (by
    intro u hu
    change (withWeight sg checker.standalone u).rename _ _ = (checker.standalone u).rename _ _
    change (checker.standalone u).returns = false at hu
    unfold withWeight; cases op : checker.standalone u <;> first | rfl | (simp [op] at hu))
  rw [installStacks_eq inj s (TeamTapeInputRoute.Verify.initial raw) (congrFun eq)] at h
  refine ⟨t,ht,q,_,b,TeamPrivateFragment.replay_segment h,halt,hb,?_⟩
  change (withWeight sg checker.standalone (some q)).rename _ _ = _
  unfold withWeight; rw [show checker.standalone (some q) = .halt b from halt]; rfl

/-- Closing the record buffer and checking its one or two virtual blocks preserves every
unused choice bit, including when a valid signed path has weight zero. -/
theorem closeSort_replay (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w) (f : Fields d e w) (v : Word d)
    (other : Option (Word d)) (rows : Word d → List (WordRecord w))
    (empty : ∀ u, other = some u → rows u = []) (s : Stacks (Layout.Port r k (m*g)))
    (ready : RouteReady n f v other s) (hd : d ≤ n) (hw : w ≤ n) (hc : 2^e ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize d e w ≤ n) (records : RecordBuffer.Holds hw₂ (2^e) (rows v) (s ∘ buffer))
    (fuel : ℕ) (budget : 600*(n+1)^2+2*siteBudget d e w+1 ≤ fuel) :
    let closeTime := (4*2^e-(rows v).length)*(25*w+12)+1+(2*(4*2^e*5*w)+1)
    let checker := TeamTapeInputRoute.Verify.processor.body
    ∃ t < fuel+closeTime, ∃ q out b, (∀ suffix, StackRuns (TeamPrivateFragment.replay (code P lib)) t
      (.close sg RecordBuffer.close.body.entry,suffix) s (.sort sg (some q),suffix) out) ∧
      checker.code q = .halt b ∧ (b = true ↔ TeamTapeInputRoute.Verify.ownerValid hw₂ cap f (rowInput e rows) v other) ∧
      code P lib (.sort sg (some q)) = .halt (b && sg.isSome) := by
  intro closeTime checker
  let out := Function.update (Function.update (Function.update (s ∘ buffer) .remaining []) .reverseBuffer [])
    .output (Boundary.blockBytes (List.ofFn (SortReplay.emittedBlock hw₂ e (rows v))))
  have hclose := SortReplay.close_emittedBlock records
  have inj : Function.Injective (buffer (r := r) (k := k) (d := m*g)) := by intro i j he; simpa using he
  have hr := TeamLink.routine hclose (code P lib) buffer inj (.close sg)
    (.sort sg (some checker.entry)) s (fun _ => rfl)
  rw [installStacks_eq inj s (s ∘ buffer) (fun _ => rfl)] at hr
  have closed : installStacks buffer s out (buffer .output) =
      List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) (rows v))) := by
    rw [installStacks_at inj,show out .output = Boundary.blockBytes (List.ofFn (SortReplay.emittedBlock hw₂ e (rows v))) from Function.update_self ..]
    exact SortReplay.emittedBlock_bytes ..
  obtain ⟨t,ht,q,u,b,run,halt,valid,physical⟩ := sort_replay P lib sg n hw₂ cap f v other rows empty _
    (ready.installBuffer _) hd hw hc hL closed fuel budget
  exact ⟨closeTime+t,by omega,q,u,b,fun bs => (TeamPrivateFragment.replay_segment hr bs).trans (run bs),halt,valid,physical⟩

/-- A terminal replay from the same sorter input uses the same time, terminal state and bank,
and returns the entire choice suffix. The accepted bit includes the incoming path's weight. -/
theorem sort_terminal_unique {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
    {entry u : Label P Q m g} {sg : Option Bool} {q : TeamTapeInputRoute.Verify.processor.State}
    {s out other : Stacks (Layout.Port r k (m*g))} {t t' : ℕ} {b ok : Bool} {bits rest : List Bool}
    (canonical : ∀ suffix, StackRuns (TeamPrivateFragment.replay (code P lib)) t
      (entry,suffix) s (.sort sg (some q),suffix) out)
    (row : code P lib (.sort sg (some q)) = .halt (b && sg.isSome))
    (run : StackRuns (TeamPrivateFragment.replay (code P lib)) t' (entry,bits) s (u,rest) other)
    (halt : code P lib u = .halt ok) :
    t' = t ∧ u = .sort sg (some q) ∧ rest = bits ∧ other = out ∧ ok = (b && sg.isSome) := by
  have h₁ : TeamPrivateFragment.replay (code P lib) (u,rest) = .halt ok := by simp [TeamPrivateFragment.replay,halt]
  have h₂ : TeamPrivateFragment.replay (code P lib) (.sort sg (some q),bits) = .halt (b && sg.isSome) := by
    simp [TeamPrivateFragment.replay,row]
  obtain ⟨time,control,bank⟩ := TeamContraction.Replay.terminal_unique run (canonical bits) h₁ h₂
  obtain ⟨rfl,suffix⟩ := Prod.mk.inj control
  exact ⟨time,rfl,suffix,bank,StackOp.halt.inj (halt.symm.trans row)⟩

/-- The sorter's accepting-leaf dictionary contains exactly the empty choice word with
its incoming sign on success. A valid zero-weight path retains its unmasked terminal
witness in `closeSort_replay`. -/
theorem sort_mem_leaves_iff {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
    {entry : Label P Q m g} {sg : Option Bool} {q : TeamTapeInputRoute.Verify.processor.State}
    {s out : Stacks (Layout.Port r k (m*g))} {t fuel : ℕ} {b : Bool} (time : t < fuel)
    (canonical : ∀ suffix, StackRuns (TeamPrivateFragment.replay (code P lib)) t
      (entry,suffix) s (.sort sg (some q),suffix) out)
    (row : code P lib (.sort sg (some q)) = .halt (b && sg.isSome)) (bits : List Bool) (z : Bool) :
    (bits,z) ∈ TeamContraction.Replay.leaves (code P lib) negative fuel entry s ↔ bits = [] ∧ b = true ∧ sg = some z := by
  rw [TeamContraction.Replay.mem_leaves_iff]
  constructor
  · rintro ⟨t',_,u,other,run,halt,sign⟩
    obtain ⟨_,rfl,suffix,_,accept⟩ := sort_terminal_unique canonical row run halt
    have ⟨valid,live⟩ := Bool.and_eq_true_iff.mp accept.symm
    exact ⟨suffix.symm,valid,by cases sg with | none => contradiction | some v => exact congrArg some sign⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨t,time,_,_,canonical [],row,rfl⟩

end TeamSite.Processor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteChunkJoint
section


/-!
# Finite-PC charged rows of the unique native execution transcript

The quantitative native path correspondence fixes not just a word-PC handoff
chain, but the actual finite-PC charged execution in each block. Arbitrary
signed private choices, old-word guesses, and globally compared memory records
are retained in the same transcript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamLocalClock Filter

variable {w p r k a teams h : ℕ}

/-- Local accepting path replay is invariant under finite-PC encoding, including the
precise sign and old-word data required at each continuation. -/
theorem local_encode (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (fits : p ≤ 2^w) (s : TeamOpcode.State w p r) (es : List (TeamRAM.Event w)) :
    TeamRAM.Local (Model.wordFetch P pub lib) (Model.encode s) es ↔ TeamRAM.Local (P.fetch pub lib) s es := by
  induction es generalizing s with
  | nil =>
    change Model.wordFetch P pub lib (Model.encode s) = .accept ↔ P.fetch pub lib s = .accept
    rw [Model.fetch_encode P pub lib fits]
    cases P.fetch pub lib s <;> simp [Model.mapControl]
  | cons e xs ih =>
    simp only [TeamRAM.Local, Model.fetch_encode P pub lib fits, Model.action_mapControl, Model.advance_mapControl]
    apply and_congr_right
    intro _
    cases ha : (P.fetch pub lib s).advance e.choices e.old with
    | none => simp
    | some z =>
      obtain ⟨next,sg⟩ := z
      simp [ih]

/-- A valid joint signed-RAM transcript directly supplies finite-PC charged rows for
every physical processor, with its own admitted bursts, precise clock and terminal frame. -/
theorem joint_chargedRows (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (fits : p ≤ 2^w) (s : TeamOpcode.State w p r)
    (t : Joint w r teams h) {hr : 0 < teams} {I : ℕ} {header : ℕ → Word w} {es : List (TeamRAM.Event w)}
    {bits : List (List Bool)} {place : Equiv.Perm (Fin (2^(h+Nat.clog 2 teams)))}
    (valid : t.Valid hr H.val (Model.wordFetch P pub lib) (Model.encode s) limit I header es bits place)
    (bounds : ∀ e ∈ es, e.action.extra ≤ cap.val) (time : cost es ≤ limit.val) :
    ChargedRows P pub lib H limit cap (initial (packed w s.pc.val) s.reg) t.history.chunks t.frames := by
  have flat := valid.1.2.1
  have path := (local_encode P pub lib fits s es).mp valid.2.1
  apply (chargedRows_iff P pub lib H limit cap fits s _ _ (flat ▸ path)
    (fun e he => bounds e (flat ▸ he)) (flat ▸ time)).mpr
  exact ⟨valid.1.2.2.1,valid.2.2.2.2.1⟩

/-- At the paper's quantitative team clock the native finite-PC accepting path is
equivalent to one joint transcript with both actual finite-PC charged rows and the
globally checked signed memory and successor data. -/
theorem eventually_execute_iff_charged {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3/2) :
    ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, ∀ hr : 0 < teams, ∀ {w p r k a : ℕ}
      (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a),
      p ≤ 2^w → ∀ (start : TeamOpcode.State w p r) (H limit cap : Word w),
      H.val = TeamScales.block ξ n → limit.val = TeamScales.ticks ξ teams n → cap.val = TeamScales.width n (1/2) →
      ∀ I : ℕ, I ≤ teams*(3*H.val) →
      ∀ (header : ℕ → Word w) (es : List (TeamRAM.Event w)) (bits : List (List Bool)),
      (∀ e ∈ es, e.action.extra ≤ cap.val) → cost es ≤ limit.val →
      let h := Nat.clog 2 (4*H.val)
      ∀ place : Equiv.Perm (Fin (2^(h+Nat.clog 2 teams))),
        TeamRAM.execute (P.fetch pub lib) start (RAMMemory.initialMemory I header) bits = some es ↔
        ∃! t : Joint w r teams h,
          t.Valid hr H.val (Model.wordFetch P pub lib) (Model.encode start) limit I header es bits place ∧
          ChargedRows P pub lib H limit cap (initial (packed w start.pc.val) start.reg) t.history.chunks t.frames := by
  filter_upwards [Model.eventually_execute_iff_joint hξ hξ'] with n native
  intro teams hr w p r k a P pub lib fits start H limit cap hH hlim hcap I hI header es bits bounds time h place
  have raw := native teams hr P pub lib fits start limit hlim I (hH ▸ hI) header es bits
    (fun e he => hcap ▸ bounds e he) time
  rw [← hH] at raw
  rw [raw place]
  apply existsUnique_congr
  intro t
  exact ⟨fun ht => ⟨ht,joint_chargedRows P pub lib H limit cap fits start t ht bounds time⟩,fun ht => ht.1⟩

end TeamSite

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteSupplyBank
section


/-! # Exact register banks on every processor clock exit

This calculation covers admitted callbacks even when their arithmetic guard or
private address check subsequently fails. On all earlier refusals the complete
physical word bank is restored to its fetch representation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP BurstRAM RAMTape TeamTapeHandoff

variable {w p r k a : ℕ}

/-- Physical register bank returned by the guarded fetch. -/
abbrev outputBank (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) :=
  (TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap).2

private def expected (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) : TeamLocalClock.Loop.Exit p r a → Stacks (TeamLocalClock.Port r k)
  | .callback _ => (c.charge (opcodeBurst P s).val).callbackBank pub (TeamOpcode.prepare P pub s).2.reg c.first
  | _ => c.bank pub s

private theorem guarded (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (q : Word w) (burst : q = opcodeBurst P s) :
    let result := TeamLocalClock.Loop.afterGuard P pub s c.block c.global c.elapsed q c.cap
    result.2 = expected P pub s c result.1 := by
  intro result
  cases h : decision c.block.val c.global.val q.val with
  | handoff | reject => simp [result,TeamLocalClock.Loop.afterGuard,h,expected,Window.bank]
  | execute =>
    simp only [result,TeamLocalClock.Loop.afterGuard,h,expected]
    funext u
    obtain ⟨persist,writes⟩ := prepared_clean P pub s
    cases u with
    | isa j => simp [TeamLocalClock.banks, Window.callbackBank, ISA.configBank,persist,writes]
    | meter j => simp [TeamLocalClock.banks, Window.callbackBank,Window.charge,burst]
    | stamp | copyScratch | maxBurst => rfl

private theorem bank_exit (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) :
    outputBank P pub s c = expected P pub s c (exit P pub s c) := by
  have burst := kind_burst P s
  cases h : TeamLocalClock.Loop.kind P s.pc with
  | accept | reject => simp [outputBank,exit,TeamLocalClock.Loop.result,h,expected,Window.bank]
  | ordinary =>
    exact (show (TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap).2 = _ by
      simpa only [outputBank,exit,TeamLocalClock.Loop.result,h] using guarded P pub s c 0 (by simpa only [h] using burst))
  | burst len =>
    by_cases cap : s.reg len ≤ c.cap
    · simpa only [outputBank,exit,TeamLocalClock.Loop.result,h,cap,↓reduceIte] using
        guarded P pub s c (s.reg len) (by simpa only [h] using burst)
    · simp [outputBank,exit,TeamLocalClock.Loop.result,h,cap,expected,Window.bank]

/-- Terminal acceptance, a refused handoff, and pre-instruction rejection each preserve
the complete architectural registers and both countdowns. -/
theorem noncallback_bank (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w)
    (terminal : ∀ out, exit P pub s c ≠ .callback out) :
    outputBank P pub s c = c.bank pub s := by
  rw [bank_exit]
  cases h : exit P pub s c with
  | accepted | reject | handoff => rfl
  | callback out => exact (terminal out h).elim

/-- Every admitted callback sees the prepared architecture, charged clock and exact
first-probe word. No valid-event or positive-sign hypothesis is required. -/
theorem callback_bank (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (out : TeamOpcode.Exit p r a)
    (admitted : exit P pub s c = .callback out) :
    outputBank P pub s c = (c.charge (opcodeBurst P s).val).callbackBank pub (TeamOpcode.prepare P pub s).2.reg c.first := by
  rw [bank_exit,admitted]; rfl

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteSupplyDeterminism
section


/-! # Uniqueness of finite signed processor paths

The complete finite spelling of a stopped processor path determines its events,
end state, final countdown and verdict. All extensions of that spelling follow
the same path, including when the terminal callback rejects.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices

variable {Q Γ : Type} {w p r k a m g : ℕ} {P : TeamOpcode.Program p r k a}
  {pub : Fin k → Word w} {lib : Fin a → Macro Q Γ m g} {fuel cap : ℕ}
  {s last : TeamOpcode.State w p r} {c fin : Window w} {supply : Supply}
  {es : List (TeamRAM.Event w)} {verdict : Verdict}

/-- A failed callback is independent of the infinite choices beyond the stopped trace. -/
theorem Invalid.generate_none {bank : PrivateRAM.LogConfig w p r} {out : TeamOpcode.Exit p r a}
    (reason : Invalid bank out) (sup : Supply) : generate lib fuel cap bank out sup = none := by
  cases reason with
  | nativeReject | nativeReturn => rfl
  | badAddress j addr len pc bad =>
    simp [generate,TeamOpcode.Exit.action, TeamRAM.Instr.action,Nat.not_le.mpr bad]

/-- Any other branch supply with the consumed spelling has the identical stopped execution. -/
theorem Run.on_prefix (h : Run P pub lib fuel s c supply es last fin verdict) (other : Supply)
    (hp : Prefix other (chunkBits es)) : Run P pub lib fuel s c other es last fin verdict := by
  induction h generalizing other with
  | accept t => exact .accept t
  | handoff t => exact .handoff t
  | rejectGuard t => exact .rejectGuard t
  | rejectCallback t _ reason => exact .rejectCallback t (reason.generate_none other) reason
  | cons admit decoded fits _ ih =>
    obtain ⟨this, rest⟩ := (prefix_append ..).mp hp
    obtain ⟨act,advance,cap,_⟩ := (decode_iff ..).mp decoded
    exact .cons admit ((decode_iff ..).mpr ⟨act,advance,cap,this⟩) fits (ih _ rest)

/-- A supplied stream determines one event history, architectural endpoint, clock and verdict. -/
theorem Run.determined (first : Run P pub lib fuel s c supply es last fin verdict)
    {es' last' fin' verdict'} (other : Run P pub lib fuel s c supply es' last' fin' verdict') :
    es = es' ∧ last = last' ∧ fin = fin' ∧ verdict = verdict' := by
  induction first generalizing es' last' fin' verdict' with
  | accept t =>
    cases other <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | grind only
  | handoff t =>
    cases other <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | grind only
  | rejectGuard t =>
    cases other <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | grind only
  | rejectCallback t f inv =>
    cases other <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | grind only
  | cons t hd fits run ih =>
    cases other with
    | accept | handoff | rejectGuard | rejectCallback => grind only
    | cons t' hd' fits' tail =>
      obtain rfl := Option.some.inj (hd.symm.trans hd')
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl,rfl⟩

/-- Equal complete physical choice spellings give equal native stopped traces even
when they are witnessed with different infinite extensions. -/
theorem Run.of_same_bits (first : Run P pub lib fuel s c supply es last fin verdict)
    {otherSupply es' last' fin' verdict'} (other : Run P pub lib fuel s c otherSupply es' last' fin' verdict')
    (bits : chunkBits es = chunkBits es') : es = es' ∧ last = last' ∧ fin = fin' ∧ verdict = verdict' :=
  (first.on_prefix otherSupply (bits ▸ other.prefix)).determined other

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteBudget
section


/-! # Elementary clock for an entire signed processor instruction segment

Each successful instruction includes physical dispatch, its actual callback and
the timestamp reset. Their costs add over a block. Both the number of calls and
the total number of burst words are bounded by the block's logical charge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Work

open VPVNP Filter

/-- Total physical stack-instruction bound for a given block of local events. -/
def chunkBudget (w m g fuel : ℕ) (es : List (TeamRAM.Event w)) : ℕ :=
  (es.map fun e => instructionBudget w m g fuel e.action.extra).sum

@[simp] theorem chunkBudget_nil (w m g fuel : ℕ) :
    chunkBudget w m g fuel ([] : List (TeamRAM.Event w)) = 0 := rfl

@[simp] theorem chunkBudget_cons (w m g fuel : ℕ) (e : TeamRAM.Event w) (es : List (TeamRAM.Event w)) :
    chunkBudget w m g fuel (e::es) = instructionBudget w m g fuel e.action.extra + chunkBudget w m g fuel es := rfl

/-- Per logical tick, bound the instruction's overhead, native clock and data movement. -/
def tickBudget (w m g fuel : ℕ) : ℕ :=
  instructionBudget w m g fuel 0 + (2*g+4)*w

theorem step_le_ticks (w m g fuel q : ℕ) :
    instructionBudget w m g fuel q ≤ (1+q)*tickBudget w m g fuel := by
  unfold tickBudget instructionBudget eventBudget
  ring_nf
  omega

/-- Total elementary cost follows from the same sum of `1+q` that is checked
by the real instruction clock. No separate bound on the number of probes is needed. -/
theorem chunk_le_ticks {w : ℕ} (m g fuel : ℕ) (es : List (TeamRAM.Event w)) :
    chunkBudget w m g fuel es ≤ TeamTapeHandoff.cost es * tickBudget w m g fuel := by
  induction es with
  | nil => simp [TeamTapeHandoff.cost,RAMBuckets.cost]
  | cons e es ih =>
    rw [chunkBudget_cons,show TeamTapeHandoff.cost (e::es) = 1+e.action.extra+TeamTapeHandoff.cost es from rfl,
      Nat.add_mul]
    exact Nat.add_le_add (step_le_ticks ..) ih

/-- The terminal fetch and possible deterministic range rejection. -/
def closeBudget (w : ℕ) : ℕ :=
  1050*(w+1)^2 + 1 + TeamBurstCallback.rejectCost w

/-- Fixed coefficient for the per-tick estimate of this machine, independent of
word width, processor index, register values and the choices made on the path. -/
def coefficient (m g : ℕ) := 7000 + 2*g + 12*(m*g)

private theorem tick_budget_le {w n fuel : ℕ} (m g : ℕ) (hn : 1 ≤ n) (hw : w ≤ n) (hf : fuel ≤ n^25+1) :
    tickBudget w m g fuel ≤ coefficient m g * n^25 := by
  have one : 1 ≤ n^25 := one_le_pow₀ hn
  have lin : n ≤ n^25 := Nat.le_self_pow (by decide) n
  have sq : n^2 ≤ n^25 := Nat.pow_le_pow_right hn (by decide)
  have le1 : w+1 ≤ 2*n := by omega
  have le2 : (w+1)^2 ≤ 4*n^2 := by simpa only [mul_pow, Nat.reducePow] using Nat.pow_le_pow_left le1 2
  have h₁ : 1050*(w+1)^2 ≤ 4200*n^25 := by
    calc _ ≤ 1050*(4*n^2) := Nat.mul_le_mul_left _ le2
         _ ≤ 1050*(4*n^25) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sq)
         _ = _ := by ring
  have h₂ : 1200*(w+1) ≤ 2400*n^25 := by omega
  have h₃ : (fuel+1)*(3*(m*g)+2) ≤ (3*n^25)*(3*(m*g)+2) :=
    Nat.mul_le_mul_right _ (by omega)
  have h₄ : (2*g+4)*w ≤ (2*g+4)*n^25 := Nat.mul_le_mul_left _ (hw.trans lin)
  have h₅ : 2*(m*g)+20 ≤ (2*(m*g)+20)*n^25 := Nat.le_mul_of_pos_right _ (by omega)
  unfold tickBudget instructionBudget eventBudget coefficient
  simp only [Nat.zero_add,Nat.mul_one,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
  ring_nf at h₁ h₂ h₃ h₄ h₅ ⊢
  omega

private theorem close_le {w n : ℕ} (hn : 1 ≤ n) (hw : w ≤ n) : closeBudget w ≤ 4500*n^25 := by
  have one : 1 ≤ n^25 := one_le_pow₀ hn
  have lin : n ≤ n^25 := Nat.le_self_pow (by decide) n
  have sq : n^2 ≤ n^25 := Nat.pow_le_pow_right hn (by decide)
  have lin' : w+1 ≤ 2*n := by omega
  have sq' : (w+1)^2 ≤ 4*n^2 := by simpa only [mul_pow,Nat.reducePow] using Nat.pow_le_pow_left lin' 2
  unfold closeBudget TeamBurstCallback.rejectCost
  omega

/-- Every admitted local path, including its terminal fetch, fits a fixed multiple
of the twenty-sixth power of the input length. A private native step bound of
`n^25` may use `n^25+1` clock checks to include the final halt. -/
theorem chunk_budget_le {w n fuel : ℕ} (m g : ℕ) (es : List (TeamRAM.Event w)) (hn : 1 ≤ n)
    (hw : w ≤ n) (hf : fuel ≤ n^25+1) (logical : TeamTapeHandoff.cost es ≤ n) :
    chunkBudget w m g fuel es + closeBudget w ≤ (coefficient m g+4500)*n^26 := by
  have h := (chunk_le_ticks m g fuel es).trans (Nat.mul_le_mul logical (tick_budget_le m g hn hw hf))
  have close := (close_le hn hw).trans (Nat.mul_le_mul_left 4500 (Nat.pow_le_pow_right hn (by decide : 25 ≤ 26)))
  calc
    _ ≤ n * (coefficient m g*n^25) + 4500*n^26 := Nat.add_le_add h close
    _ = _ := by ring

/-- The width, events, native clock, and all choices may vary with the site. Only
the fixed tape architecture contributes to the threshold for the physical bound. -/
theorem eventually_chunk_budget (m g : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {w fuel : ℕ} (es : List (TeamRAM.Event w)), w ≤ n →
      fuel ≤ n^25+1 → TeamTapeHandoff.cost es ≤ n → chunkBudget w m g fuel es + closeBudget w ≤ n^27 := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (coefficient m g+4500)] with n hn hc
  intro w fuel es hw hf bound
  calc
    _ ≤ (coefficient m g+4500)*n^26 := chunk_budget_le m g es hn hw hf bound
    _ ≤ n*n^26 := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

end TeamSite.Work

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteConsistencyHistory
section


/-! # Actual finite processor histories and transmitted interior bits

The sites store their native instruction events, canonical typed successor state and
one assignment on all real frame and sort wires. Shared physical receive and send
checks identify the typed inputs from the predecessor, including an accepted idle site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMTape.PublicExprMachine TeamRAM TeamTapeHandoff TeamContraction.Wires
open TeamTapeSorting TeamTapeInputRoute.Verify
open BurstRAM (Word)
variable {teams w p r k a e : ℕ}

/-- Fields of a complete one-team validator path. All physical interior wires occur once. -/
structure RawHistory (teams r w e : ℕ) where
  /-- The actual ordered events at each real site. -/
  blocks : Fin teams → List (Event w)
  /-- Complete outgoing register frame, with the accepted frame propagated across idle sites. -/
  frames : Fin teams → Frame w r
  /-- Every physical register, sorter-send and boundary field bit. -/
  links : Edge teams r w e (w+1) → Bool

/-- Actual typed inputs and raw frame wires are forced by the outgoing frames. -/
theorem frameChecks_iff {first : Frame w r} {ins out : Fin teams → Frame w r}
    {raw : Fin (teams-1) → Fin (frameWidth r w) → Bool} :
    FrameChecks raw first ins out ↔ raw = frameAssignment (internalFrames out) ∧ ins = predecessor first out := by
  constructor
  · intro check
    refine ⟨check.assignment,?_⟩
    funext j
    by_cases h : 0 < j.val
    · let i : Fin teams := ⟨j.val-1,by have := j.isLt; omega⟩
      have hij : j.val = i.val+1 := by dsimp [i]; omega
      simpa only [predecessor,dite_eq_left_iff,h,↓reduceDIte] using check.adjacent i j hij
    · simpa [predecessor,h] using check.initial j (by omega)
  · rintro ⟨rfl,rfl⟩
    exact native_frame_checks first out

/-- The finite-PC schedule checked on the physical path, including the mandatory
accepted frame on the final real processor. -/
def Scheduled (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (start : TeamOpcode.State w p r) (H limit cap : Word w) (es : List (Event w))
    (blocks : Fin teams → List (Event w)) (out : Fin teams → Frame w r) : Prop :=
  (List.ofFn blocks).flatten = es ∧ TeamSite.ChargedRows P pub lib H limit cap
    (initial (packed w start.pc.val) start.reg) (List.ofFn blocks) (List.ofFn out) ∧
    (List.ofFn out).getLast? = some (.accepted (packed w (cost es)))

/-- Both raw handoff checks and all actual real-owner memory checks, including the
secondary virtual lane when one is assigned to that owner. -/
def RawHistory.WireChecks (z : RawHistory teams r w e) (first : Frame w r) (input : Fin teams → List Bool)
    (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)) : Prop :=
  FrameChecks (edgeEquiv z.links).1 first (predecessor first z.frames) z.frames ∧
    ∀ j, ownerValid hw hc (edgeEquiv z.links).2 (array e input z.blocks) (primary j) (secondary j)

private theorem wireChecks_iff_owners (z : RawHistory teams r w e) (first : Frame w r) (input : Fin teams → List Bool)
    (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)) :
    z.WireChecks first input hw hc ↔ OwnerChecks hw hc input z.blocks (internalFrames z.frames) z.links := by
  simp only [RawHistory.WireChecks,OwnerChecks,frameChecks_iff,eq_self,and_true]
  apply and_congr_left'
  constructor
  · intro eq j; rw [eq,frameAssignment_bits]
  · intro h; funext j; exact List.ofFn_injective ((h j).trans (frameAssignment_bits _ _).symm)

/-- The real sender/receiver conditions and paired buffer checks at each site recover
the native execution and force the actual bit assignment, for every proposed path. -/
theorem RawHistory.wireChecks_iff_execute (z : RawHistory teams r w e) (first : Frame w r)
    (input : Fin teams → List Bool) {S : Type*} {P : S → Instr w S} {start : S}
    (hr : 0 < teams) (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1))
    (loc : Local P start (List.ofFn z.blocks).flatten)
    (time : 1+cost (List.ofFn z.blocks).flatten ≤ 2^w)
    (header : (List.ofFn input).flatten.length ≤ 2^w)
    (size : ∀ j, (realRows input z.blocks j).length ≤ 4*2^e) :
    z.WireChecks first input hw hc ↔ z.links = canonicalLinks hw (internalFrames z.frames) (array e input z.blocks) ∧
      execute P start (inputMemory w input) ((List.ofFn z.blocks).flatten.map Event.choices) =
        some (List.ofFn z.blocks).flatten :=
  (wireChecks_iff_owners ..).trans (ownerChecks_iff_execute hr hw hc input z.blocks _ z.links loc time header size)

/-- Signed contribution of all actual per-processor event paths, including an absorbed zero. -/
def RawHistory.weight (z : RawHistory teams r w e) : ℤ :=
  ((List.ofFn z.blocks).map fun es => (TeamPrivateCall.sign (TeamSite.chunkSign (some false) es)).value).prod

theorem RawHistory.weight_eq (z : RawHistory teams r w e) :
    z.weight = ((List.ofFn z.blocks).flatten.map (Sign.value ∘ Event.sign)).prod := by
  unfold RawHistory.weight
  have weight (es : List (Event w)) : (TeamPrivateCall.sign (TeamSite.chunkSign (some false) es)).value =
      (es.map (Sign.value ∘ Event.sign)).prod := by
    rw [TeamSite.chunkSign_value]
    change 1 * _ = _
    exact one_mul _
  simp_rw [weight]
  exact Team.prod_block_weights (Sign.value ∘ Event.sign) rfl

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteConsistencySchedules
section


/-!
# Finite schedule uniqueness and soundness

At any positive processor count the complete finite array of charged blocks and
outgoing frames is uniquely determined by the path if the explicit capacities
suffice. Conversely, a successful array starting from the public live registers
recovers the locally accepting native path without a supplied native-run premise.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamLocalClock

variable {w p r k a teams : ℕ}

/-- A complete finite-PC checked schedule from the public live state recovers its
native local accepting path, by concatenating checked rows across their shared
register frames. At least one row is required. -/
theorem ChargedRows.local_initial {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {start : TeamOpcode.State w p r}
    {rows : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (hs : ChargedRows P pub lib H limit cap (initial (packed w start.pc.val) start.reg) rows frames)
    (fits : p ≤ 2^w) (ne : rows ≠ []) :
    TeamRAM.Local (P.fetch pub lib) start rows.flatten :=
  hs.local_live fits ne

private def array {α : Type*} (xs : List α) (size : xs.length = teams) (i : Fin teams) : α :=
  xs[i.val]'(size.symm ▸ i.isLt)

private theorem ofFn_array {α : Type*} (xs : List α) (size : xs.length = teams) :
    List.ofFn (array xs size) = xs := by
  apply List.ext_getElem (by simp [size])
  intro i h₁ h₂; simp [array]

/-- The exact finite hypotheses of the greedy decomposition suffice for one and only
one array of actual charged rows and outgoing frames. The final processor has the
canonical accepted status at the exact total tick count. -/
theorem existsUnique_schedule (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (fits : p ≤ 2^w) (hr : 0 < teams)
    (start : TeamOpcode.State w p r) (es : List (TeamRAM.Event w))
    (path : TeamRAM.Local (P.fetch pub lib) start es) (bound : ∀ e ∈ es, e.action.extra ≤ cap.val)
    (time : cost es ≤ limit.val) (capacity : cost es ≤ teams*(H.val-cap.val)) :
    ∃! rows : (Fin teams → List (TeamRAM.Event w)) × (Fin teams → Frame w r),
      (List.ofFn rows.1).flatten = es ∧
      ChargedRows P pub lib H limit cap (initial (packed w start.pc.val) start.reg) (List.ofFn rows.1) (List.ofFn rows.2) ∧
      (List.ofFn rows.2).getLast? = some (.accepted (packed w (cost es))) := by
  obtain ⟨bs,⟨hb,hf,hg⟩,hu⟩ := Team.existsUnique_teamBlocks (fun e : TeamRAM.Event w => e.action.extra)
    H.val cap.val teams es bound capacity
  let input := initial (packed w start.pc.val) start.reg
  let src := Model.wordFetch P pub lib
  have wordPath := (local_encode P pub lib fits start es).mpr path
  obtain ⟨fs,hc,hlen,hend⟩ := exists_chain src (Model.encode start) 0 limit input (Or.inl rfl)
    bs (hf ▸ wordPath) (by simpa only [hf, Fin.val_zero, Nat.zero_add] using time)
  have nonempty : bs ≠ [] := by rintro rfl; simp at hb; omega
  have hrow := (chargedRows_iff P pub lib H limit cap fits start bs fs (hf ▸ path)
    (fun e he => bound e (hf ▸ he)) (hf ▸ time)).mpr ⟨hg,hc⟩
  have hlast : fs.getLast? = some (.accepted (packed w (cost es))) := by simpa only [hf, Fin.val_zero, Nat.zero_add] using hend nonempty
  let rb := array bs hb
  let rf := array fs (hlen.trans hb)
  have eb : List.ofFn rb = bs := ofFn_array bs hb
  have ef : List.ofFn rf = fs := ofFn_array fs (hlen.trans hb)
  refine ⟨(rb,rf),?_,?_⟩
  · simpa only [eb,ef] using And.intro hf (And.intro hrow hlast)
  · rintro ⟨blocks,out⟩ ⟨flat,checked,_⟩
    obtain ⟨maximal, chain⟩ := checked.spec fits (fun e he => bound e (flat ▸ he))
    have eql := hu (List.ofFn blocks) ⟨List.length_ofFn,flat,maximal⟩
    rw [eql] at chain
    have eqf := chain_unique src limit chain hc
    exact Prod.ext (List.ofFn_injective (eql.trans eb.symm)) (List.ofFn_injective (eqf.trans ef.symm))

end TeamSite

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteSupplyChunk
section


/-! # Equivalence of supplied executions and guarded native chunks

The local native path conditions suffice to recover the actual supplied execution
when its finite spelling and terminal guard agree. A native private choice count
is bounded by its continuing transition count; an ordinary binary branch uses
one bit. Both bounds include paths of zero signed contribution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices TeamTapeHandoff

variable {Q Γ : Type} {w p r k a m g : ℕ} {P : TeamOpcode.Program p r k a}
  {pub : Fin k → Word w} {lib : Fin a → Macro Q Γ m g} {fuel : ℕ}
  {s last : TeamOpcode.State w p r} {c fin : Window w} {supply : Supply}
  {es : List (TeamRAM.Event w)} {verdict : Verdict}

/-- Source action and countdown admission imply exactly the physical callback exit. -/
theorem admits_action (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (M : TeamOpcode.Macros w a) (s : TeamOpcode.State w p r) (c : Window w) (act : TeamTranscript.Action (Word w))
    (action : (P.fetch pub M s).action = some act) (cap : act.extra ≤ c.cap.val) (fits : c.Fits act.extra) :
    exit P pub s c = .callback (TeamOpcode.prepare P pub s).1 := by
  have charged : decision c.block.val c.global.val (opcodeBurst P s).val = .execute := by
    rw [opcodeBurst_eq P pub M s act action]
    exact (decision_execute_iff ..).mpr fits
  rw [exit, result_action P pub M s c act action cap, TeamLocalClock.Loop.afterGuard,charged]

/-- The terminal check on the remaining supply follows all complete event spellings. -/
theorem Run.stopped (h : Run P pub lib fuel s c supply es last fin verdict) :
    Run P pub lib fuel last fin (drop supply (chunkBits es).length) [] last fin verdict := by
  induction h with
  | accept t => exact .accept t
  | handoff t => exact .handoff t
  | rejectGuard t => exact .rejectGuard t
  | rejectCallback t failed reason =>
    simpa only [chunkBits,List.flatMap_nil,List.length_nil,drop_zero] using
      Run.rejectCallback (lib := lib) (fuel := fuel) t failed reason
  | @cons s c sup z es last fin verdict _ _ _ _ ih =>
    rw [drop_drop] at ih
    simpa only [chunkBits,List.flatMap_cons,List.length_append,Next.bits,eventBits] using ih

/-- Replay a locally valid chunk on any supply spelling all its events, with the
verified terminal check on the unread suffix. No extra RAM word guess is introduced. -/
theorem of_chunk (h : Chunk (P.fetch pub (macros lib fuel)) s c es last fin)
    (hp : Prefix supply (chunkBits es))
    (endRun : Run P pub lib fuel last fin (drop supply (chunkBits es).length) [] last fin verdict) :
    Run P pub lib fuel s c supply es last fin verdict := by
  induction h generalizing supply with
  | nil => simpa only [chunkBits,List.flatMap_nil,List.length_nil,drop_zero] using endRun
  | @cons s c e next es last fin action advance fits cap _ ih =>
    let z : Next w p r := ⟨e,next⟩
    obtain ⟨he,ht⟩ := (prefix_append supply z.bits (chunkBits es)).mp hp
    refine .cons (admits_action P pub _ s c _ action cap fits) ((decode_iff ..).mpr ⟨action,advance,cap,he⟩)
      fits (ih ht ?_)
    rw [drop_drop]
    simpa only [chunkBits,List.flatMap_cons,List.length_append,Next.bits,eventBits,z] using endRun

/-- Exact source description of every stopped processor execution, including rejection. -/
theorem run_iff_chunk : Run P pub lib fuel s c supply es last fin verdict ↔
    Chunk (P.fetch pub (macros lib fuel)) s c es last fin ∧ Prefix supply (chunkBits es) ∧
      Run P pub lib fuel last fin (drop supply (chunkBits es).length) [] last fin verdict :=
  ⟨fun h => ⟨h.chunk,h.prefix,h.stopped⟩, fun ⟨h,hp,terminal⟩ => of_chunk h hp terminal⟩

private theorem choices_le_steps {d n q t bs out u} {T : TeamPrivateTape.Table Q d}
    (run : TeamPrivateFragment.Run T n q t bs out u) : bs.length ≤ n := by
  induction run with
  | stop => rfl
  | one _ _ ih => omega
  | two _ _ _ ih => exact Nat.succ_le_succ ih

/-- The complete native choice block has at most the number of continuing private
transitions, or the one bit of an ordinary branch. The final native halt uses no bit. -/
theorem advance_choices_bound (lib : Fin a → Macro Q Γ m g) (fuel : ℕ)
    (b : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (bs : List Bool)
    (vs : List (Word w)) {next sign}
    (advance : (out.action (macros lib fuel) b).advance bs vs = some (next,sign)) :
    bs.length ≤ max 1 (fuel-1) := by
  cases out with
  | call j addr len pc =>
    change (if vs.length = _ then ((lib j).eval fuel vs bs).map _ else none) = _ at advance
    split at advance
    · obtain ⟨sg,eval,_⟩ := Option.map_eq_some_iff.mp advance
      obtain ⟨n,lt,out,u,run,_⟩ := ((lib j).eval_iff ..).mp eval
      have := choices_le_steps run
      omega
    · contradiction
  | sign =>
    cases bs <;> first | exact Nat.zero_le _ | contradiction
  | native cb =>
    cases cb <;> rcases bs with _ | ⟨b, _ | ⟨c,bs⟩⟩ <;>
      first | exact Nat.zero_le _ | exact le_max_left _ _ | contradiction

/-- Every event in a guarded chunk obeys the native binary choice clock. -/
theorem chunk_choices (h : Chunk (P.fetch pub (macros lib fuel)) s c es last fin) :
    ∀ e ∈ es, e.choices.length ≤ max 1 (fuel-1) := by
  induction h with
  | nil => simp
  | cons action advance fits cap tail ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rw [← TeamOpcode.prepare_action] at advance
      exact advance_choices_bound lib fuel _ _ _ _ advance
    · exact ih e he

/-- A complete processor spelling cannot be a proper prefix of a different stopped
history from the same initial state and window. -/
theorem Run.prefix_free (first : Run P pub lib fuel s c supply es last fin verdict)
    {otherSupply es' last' fin' verdict'} (other : Run P pub lib fuel s c otherSupply es' last' fin' verdict')
    (initial : (chunkBits es).IsPrefix (chunkBits es')) :
    es = es' ∧ last = last' ∧ fin = fin' ∧ verdict = verdict' := by
  obtain ⟨tail,h⟩ := initial
  have hp := other.prefix
  rw [← h] at hp
  exact (first.on_prefix otherSupply ((prefix_append ..).mp hp).1).determined other

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteChunkRun
section


/-! # Exact physical replay of every guarded processor chunk -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape TeamPrivateFragment TeamRAM
open BurstRAM (Word)
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- The complete chronological native block replays from the actual register, countdown
and record bank. Every subsequent continuation receives the untouched suffix of choice
bits and the unmodified order of the accumulated typed sorter slots. -/
theorem Chunk.run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (fuel : ℕ) (pub : Fin k → Word w) {s last : TeamOpcode.State w p r} {c fin : Window w}
    {es : List (Event w)} (chunk : Chunk (P.fetch pub (fun j => (lib j).eval fuel)) s c es last fin)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (rest : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ n out, n ≤ Work.chunkBudget w m g fuel es ∧
      StackRuns (replay (Loop.code P lib)) n (.clock sg (.enter s.pc),chunkBits es++rest) base
        (.clock (chunkSign sg es) (.enter last.pc),rest) out ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) out ∧
      out ∘ Port.clock = fin.bank pub last ∧
      (rs++chunkSlots (c.elapsed.val+1) es).length + 2*fin.block.val ≤ 4*H := by
  induction chunk generalizing sg rs base with
  | nil =>
    refine ⟨0,base,le_rfl,.nil ..,?_,clock,?_⟩ <;> simpa only [chunkSlots,TeamEventRecords.historySlots,List.append_nil]
  | @cons s c e next es last fin act go fits cap later ih =>
    obtain ⟨n,b,hn,first,hb,cb,room⟩ := event_run P lib fuel pub s next c sg e rs base
      (chunkBits es++rest) safe fits cap act go clock ready space
    obtain ⟨_,_,time,hs⟩ := c.charged_values e.action.extra safe fits
    obtain ⟨t,out,ht,tail,ready',bank',space'⟩ := ih (Loop.times sg (signBit e.sign)) _ b hs cb hb room
    have stamp : (c.charge e.action.extra).elapsed.val + 1 = c.elapsed.val+1+(1+e.action.extra) := by omega
    refine ⟨n+t,out,Nat.add_le_add hn ht,?_,?_,bank',?_⟩
    · simpa only [chunkBits, List.flatMap_cons, List.append_assoc, chunkSign, List.foldl_cons] using first.trans tail
    · simpa only [chunkSlots,TeamEventRecords.historySlots, stamp, List.append_assoc] using ready'
    · simpa only [chunkSlots,TeamEventRecords.historySlots, stamp, List.append_assoc] using space'

end TeamSite

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteProcessorBudget
section


/-! # Clock for an entire physical team processor

The bound includes reading the raw input, emitting time-zero records, loading the
public words, extracting the handoffs, executing the signed instruction block,
checking its endpoint, closing the shared buffer, and verifying both sorting lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Budget

open Filter TeamTapeSorting

/-- Upper bound from the real input parser and time-zero emitter. The sorter uses words
one bit wider than the ISA so the two phases of the last address fit. -/
def inputCost (n w capacity dataLength : ℕ) : ℕ :=
  46*n+19 + (3*(w+1)+9*Nat.clog 2 (n+1)+7*capacity+4) +
    (10*(w+1)+20*capacity+13+TeamTapeInputEmit.budget (w+1) dataLength)

/-- Exact startup instruction count after time-zero emission and before frame decoding. -/
def prefixCost (r k w : ℕ) (last : Bool) : ℕ :=
  ((5*(w+1)+2+2) + ((k+8)*(6*w+2)+1)) +
    ((r+2)*(5*w+2)+1) + roleTime last (Layout.frameSize r w)

/-- Physical clock envelope for either a live block or a propagated halt, including
the final transition from an accepted endpoint to buffer closure. -/
def endpoint (r w body : ℕ) : ℕ :=
  TeamLocalClock.Startup.budget r w + 1 + body + (7*r+45)*(w+1) + 1

/-- Exact closure cost for the shared record buffer. -/
def close (w capacity rowCount : ℕ) : ℕ :=
  (4*capacity-rowCount)*(25*(w+1)+12)+1+(2*(4*capacity*5*(w+1))+1)

/-- Both sorting lanes of the real owner, with their actual routing-table startup. -/
def sort (n d e w : ℕ) : ℕ :=
  600*(n+1)^2+2*siteBudget d e (w+1)+1

/-- The whole processor path, including the sorter fuel needed after the last
deterministic transition. -/
def total (r k n d e w dataLength body rowCount : ℕ) (last : Bool) : ℕ :=
  inputCost n w (2^e) dataLength + prefixCost r k w last + endpoint r w body +
    close w (2^e) rowCount + sort n d e w

/-- All phases fit below the chosen elementary clock, uniformly in the site, its
handoff contents, the number of emitted records, and the chosen RAM path. -/
theorem total_le {r k n d e w dataLength body : ℕ} (rowCount : ℕ) (last : Bool)
    (hn : 4000010 ≤ n) (hr : r+2 ≤ n) (hk : k+8 ≤ n) (hw : w+1 ≤ n) (hB : 2^e ≤ n)
    (hd : 2+e+d ≤ n) (hdata : dataLength ≤ n) (hbody : body ≤ n^28) :
    total r k n d e w dataLength body rowCount last ≤ n^29 := by
  have pos : 1 ≤ n := by omega
  have lin : n ≤ n^2 := Nat.le_self_pow (by decide) n
  have one : 1 ≤ n^2 := pos.trans lin
  have log : Nat.clog 2 (n+1) ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n))
  have init : inputCost n w (2^e) dataLength ≤ 400*n^2 := by
    calc
      _ ≤ 46*n+19+(3*n+9*n+7*n+4)+(10*n+20*n+13+(n*(138*n+60)+1)) := by
        unfold inputCost TeamTapeInputEmit.budget; gcongr
      _ ≤ _ := by nlinarith
  have width : w ≤ n := by omega
  have role : roleTime last (Layout.frameSize r w) ≤ 30*n^2 := by
    have size : Layout.frameSize r w ≤ 1+n*n :=
      Nat.add_le_add_left (Nat.mul_le_mul hr width) 1
    cases last <;> simp only [roleTime, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> nlinarith
  have front : prefixCost r k w last ≤ 60*n^2 := by
    calc
      _ ≤ ((5*n+2+2)+(n*(6*n+2)+1))+(n*(5*n+2)+1)+30*n^2 := by
        unfold prefixCost; gcongr
      _ ≤ _ := by nlinarith
  have cube : n^2 ≤ n^3 := Nat.pow_le_pow_right pos (by decide)
  have bound : endpoint r w body ≤ n^28+262*n^3 := by
    have reg : 8*r+200 ≤ 208*n := by omega
    have finish : 7*r+45 ≤ 52*n := by omega
    calc
      _ ≤ 208*n*n^2+1+n^28+52*n*n+1 := by
        unfold endpoint TeamLocalClock.Startup.budget; gcongr
      _ ≤ _ := by nlinarith
  have closed : close w (2^e) rowCount ≤ 190*n^2 := by
    have slots : 4*2^e-rowCount ≤ 4*n := (Nat.sub_le ..).trans (Nat.mul_le_mul_left 4 hB)
    calc
      _ ≤ 4*n*(25*n+12)+1+(2*(4*n*5*n)+1) := by unfold close; gcongr
      _ ≤ _ := by nlinarith
  have sorter := TeamTapeSorting.siteBudget_le hn (hB.trans (by omega)) hd hw
  have add : (n+1)^2 ≤ 4*n^2 := by nlinarith
  have sorted : sort n d e w ≤ 2400*n^2+2*n^8+1 := by unfold sort; omega
  have p2 : n^2 ≤ n^28 := Nat.pow_le_pow_right pos (by decide)
  have p3 : n^3 ≤ n^28 := Nat.pow_le_pow_right pos (by decide)
  have p8 : n^8 ≤ n^28 := Nat.pow_le_pow_right pos (by decide)
  calc
    _ ≤ 4000*n^28 := by unfold total; omega
    _ ≤ n*n^28 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- The fixed source and register table determine the threshold. The same threshold
covers all processor counts, choices and inputs satisfying the geometry bounds. -/
theorem eventually_clock (r k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {d e w dataLength body : ℕ} (rowCount : ℕ) (last : Bool),
      w+1 ≤ n → 2^e ≤ n → 2+e+d ≤ n → dataLength ≤ n → body ≤ n^28 →
      total r k n d e w dataLength body rowCount last ≤ n^36 := by
  filter_upwards [eventually_ge_atTop 4000010, eventually_ge_atTop (r+2),
    eventually_ge_atTop (k+8)] with n hn hr hk
  intro d e w dataLength body rowCount last hw hB hd hdata hbody
  exact (total_le rowCount last hn hr hk hw hB hd hdata hbody).trans
    (Nat.pow_le_pow_right (by omega) (by decide))


/-- The source's native private-machine clock and the block's logical tick charge
already suffice for the whole processor. There is one threshold for every word
width, processor index, record count and native path of the fixed table. -/
theorem eventually_chunk_clock (r k m g : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {d e w dataLength fuel : ℕ} (es : List (TeamRAM.Event w))
      (rowCount : ℕ) (last : Bool), w+1 ≤ n → 2^e ≤ n → 2+e+d ≤ n → dataLength ≤ n →
      fuel ≤ n^25+1 → TeamTapeHandoff.cost es ≤ n →
      total r k n d e w dataLength (Work.chunkBudget w m g fuel es + Work.closeBudget w)
        rowCount last ≤ n^36 := by
  filter_upwards [eventually_clock r k, Work.eventually_chunk_budget m g, eventually_ge_atTop 1]
    with n full chunk pos
  intro d e w dataLength fuel es rowCount last hw hB hd hdata hf charge
  exact full rowCount last hw hB hd hdata
    ((chunk es (by omega) hf charge).trans (Nat.pow_le_pow_right pos (by decide)))

/-- Subtracting the steps actually taken before the sorter leaves its full required
fuel. This includes the transition into record closure. -/
theorem sorter_fuel {r k n d e w dataLength body rowCount elapsed clock : ℕ} {last : Bool}
    (fits : total r k n d e w dataLength body rowCount last ≤ clock)
    (spent : elapsed ≤ inputCost n w (2^e) dataLength + prefixCost r k w last +
      endpoint r w body + close w (2^e) rowCount) :
    sort n d e w ≤ clock-elapsed := by
  unfold total at fits
  omega

end TeamSite.Processor.Budget

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteProcessorPrelude
section


/-! # Execution from the raw n-bit input to a signed processor block

The real parser's time-zero memory initialization is followed by public word loading,
frame measurement and role dispatch. All of these steps use deterministic rows, so the
first block instruction receives exactly the original choice stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout TeamPrivateFragment

variable {Q Γ : Type} {p r k a m g w d : ℕ}

private theorem loaded_marks (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (literalTail wires marks incoming outgoing marks' : List Bool) :
    Function.update (Bank.loaded (d := d) (r := r) s pub H limit max literalTail wires marks incoming outgoing)
      .frameWidth marks' = Bank.loaded s pub H limit max literalTail wires marks' incoming outgoing := by
  funext j
  cases j with
  | work j => cases j <;> rfl
  | route j =>
    rcases j with j | j
    · rfl
    · cases j with
      | entry j =>
        rcases j with j | j
        · cases j with
          | cut i | peek i => cases i <;> rfl
          | _ => rfl
        · rfl
      | _ => rfl
  | _ => rfl

private theorem loaded_staged (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (literalTail wires marks incoming outgoing lit' wires' in' out' : List Bool) :
    staged (r := r) (m := m) (g := g) (Bank.loaded s pub H limit max literalTail wires marks incoming outgoing)
      lit' wires' in' out' = Bank.loaded s pub H limit max lit' wires' marks in' out' := by
  funext j
  cases j with
  | work j => cases j <;> rfl
  | route j =>
    rcases j with j | j
    · rfl
    · cases j with
      | entry j =>
        rcases j with j | j
        · cases j with
          | cut i | peek i => cases i <;> rfl
          | _ => rfl
        · rfl
      | _ => rfl
  | _ => rfl

/-- Source-stack time for the deterministic prefix, including the actual initialization
run and all role-dependent frame reads. -/
def preludeTime (entryTicks r k w : ℕ) (last : Bool) :=
  entryTicks + ((5*(w+1)+2+2)+((k+8)*(6*w+2)+1)) + ((r+2)*(5*w+2)+1) + roleTime last (frameSize r w)

/-- One actual raw-input initialization run passes through the public loader and both
field cutters. This is valid for all frame bits, regardless of what the subsequent
canonicality and RAM checks decide. -/
theorem prelude_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (raw : List Bool) (s : Stacks TeamTapeInput.Entry.Port) {t : ℕ}
    (init : TeamTapeInput.Entry.program.Runs t (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) s)
    (pub : Fin k → Word w) (H limit max : Word w) (first last : Bool)
    (ingress egress literalTail wireTail : List Bool) (width : (s (.inr .start)).length = w+1)
    (literal : s (.inl (.peek .input)) =
      TeamPublicWords.bytes (parameters pub H limit max) ++ roleBytes first last ingress literalTail)
    (wires : s (.inl (.cut .incident)) = incidentBytes first last ingress egress wireTail)
    (inSize : ingress.length = frameSize r w) (outSize : last = false → egress.length = frameSize r w) :
    StackRuns (code P lib) (preludeTime t r k w last) start (StackCompiler.labeledInput input raw)
      (beginBlock last) (Bank.loaded s pub H limit max literalTail wireTail
        (List.replicate (frameSize r w) true) ingress (if last then [] else egress)) := by
  let lit := roleBytes first last ingress literalTail
  let route := incidentBytes first last ingress egress wireTail
  let marks := List.replicate (frameSize r w) true
  let initBank := Bank.loaded (r := r) (d := m*g) s pub H limit max lit route [] [] []
  let marked := Bank.loaded (r := r) (d := m*g) s pub H limit max lit route marks [] []
  have parsed :=  initialize_run P lib raw s init
  have words := parameters_run P lib s pub H limit max lit width literal
  rw [wires] at words
  have measure := frameMarks_runs initBank (show (initBank .width).length = w from List.length_replicate)
    (show initBank .frameWidth = [] from rfl) (show initBank .tmp = [] from rfl)
  rw [loaded_marks] at measure
  have linked : StackRuns (code P lib) ((r+2)*(5*w+2)+1)
      (.measure frameMarks.body.entry) initBank .first marked :=
    TeamLink.routine_id measure (code P lib) .measure .first (fun _ => rfl)
  have roles := roles_run P lib marked first last ingress egress literalTail wireTail rfl rfl
    (by rw [inSize]; rfl) (fun hl => (outSize hl).trans inSize.symm) rfl rfl rfl
  rw [inSize,loaded_staged] at roles
  exact ((parsed.trans words).trans linked).trans roles

/-- The complete endpoint path sits inside the assembled signed processor and consumes
exactly the same choice prefix. The record close and sorter receive its actual final bank. -/
theorem endpoint_replay (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    {t q bits localBank q' rest out} (hr : StackRuns (replay (Endpoint.code P lib)) t (q,bits) localBank (q',rest) out)
    (s : Stacks (Layout.Port r k (m*g))) (ready : s ∘ endpoint = localBank) :
    StackRuns (replay (code P lib)) t (.block q,bits) s (.block q',rest) (installStacks endpoint s out) := by
  have h := TeamLink.replay_lift hr (code P lib) endpoint endpoint_injective .block s (by
    intro q hc; cases q <;> first | rfl | simp [Endpoint.code] at hc)
  rwa [installStacks_eq endpoint_injective s localBank (congrFun ready)] at h

/-- The endpoint's successful consistency result enters the shared record closer even
when its accumulated private weight is zero. -/
theorem endpoint_done (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (s : Stacks (Layout.Port r k (m*g))) (bits : List Bool) :
    StackRuns (replay (code P lib)) 1 (.block (.done sg),bits) s
      (.close sg RecordBuffer.close.body.entry,bits) s := .cons (.goto rfl) (.nil ..)

end TeamSite.Processor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteConsistency
section


/-! # Unique physical team histories of native signed-RAM paths

The charged per-processor executions fix the greedy blocks and all register frames.
The actual input/output rows fix all interior sorter and boundary bits. Together these
checks establish both directions of native path correctness and preserve the signed
path contribution, including a legitimate zero weight.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMTape.PublicExprMachine TeamRAM TeamTapeHandoff TeamContraction.Wires
open TeamTapeSorting TeamTapeInputRoute.Verify
open BurstRAM (Word)
variable {teams w p r k a e : ℕ}

/-- The locally charged events and real shared bits validating a specified finite path.
The trace specifies its entire choice list, including the internal native choices of
each private call. The old-word and record correctness is decided by the physical sorter. -/
def RawHistory.Valid (z : RawHistory teams r w e) (P : TeamOpcode.Program p r k a)
    (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a) (start : TeamOpcode.State w p r)
    (H limit cap : Word w) (input : Fin teams → List Bool) (hw : 2 ≤ w+1)
    (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)) (es : List (Event w)) (bits : List (List Bool)) : Prop :=
  Scheduled P pub lib start H limit cap es z.blocks z.frames ∧ es.map Event.choices = bits ∧
    z.WireChecks (initial (packed w start.pc.val) start.reg) input hw hc

private theorem valid_block_cost {α : Type*} {f : α → ℕ} {H : ℕ} {bs : List (List α)}
    (h : Team.ValidBlocks f H bs) : ∀ b ∈ bs, RAMBuckets.cost f b ≤ H := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.1
    · exact ih h.2 _ hx

private theorem scheduled_size (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (fits : p ≤ 2^w) (start : TeamOpcode.State w p r)
    (H limit cap : Word w) (input : Fin teams → List Bool) (es : List (Event w))
    (bound : ∀ z ∈ es, z.action.extra ≤ cap.val)
    (own : ∀ j, (input j).length ≤ 3*H.val) (space : 2*H.val ≤ 2^e)
    (blocks : Fin teams → List (Event w)) (out : Fin teams → Frame w r)
    (h : Scheduled P pub lib start H limit cap es blocks out) :
    ∀ j, (realRows input blocks j).length ≤ 4*2^e := by
  obtain ⟨flat,charged,_⟩ := h
  have hb := (charged.spec fits (fun z hz => bound z (flat ▸ hz))).1
  intro j
  have costJ := valid_block_cost hb _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  exact (realRows_length_le input blocks j H.val (own j) costJ).trans (by omega)

/-- Each passing complete physical history yields a true accepting RAM computation.
Soundness is for every individual witness, without a uniqueness assumption. -/
theorem RawHistory.execute_of_valid (z : RawHistory teams r w e) (P : TeamOpcode.Program p r k a)
    (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a) (start : TeamOpcode.State w p r)
    (H limit cap : Word w) (input : Fin teams → List Bool) (hr : 0 < teams) (fits : p ≤ 2^w)
    (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1))
    (header : (List.ofFn input).flatten.length ≤ 2^w) (own : ∀ j, (input j).length ≤ 3*H.val)
    (space : 2*H.val ≤ 2^e) (es : List (Event w)) (bits : List (List Bool))
    (bound : ∀ x ∈ es, x.action.extra ≤ cap.val) (time : cost es ≤ limit.val)
    (ok : z.Valid P pub lib start H limit cap input hw hc es bits) :
    execute (P.fetch pub lib) start (inputMemory w input) bits = some es ∧
      z.links = canonicalLinks hw (internalFrames z.frames) (array e input z.blocks) := by
  obtain ⟨sched,choices,wires⟩ := ok
  have flat := sched.1
  have charged := sched.2.1
  have ne : List.ofFn z.blocks ≠ [] := by simp [List.ofFn_eq_nil_iff,hr.ne']
  have loc := charged.local_initial fits ne
  have clock : 1+cost (List.ofFn z.blocks).flatten ≤ 2^w := by rw [flat]; have := limit.isLt; omega
  have size := scheduled_size P pub lib fits start H limit cap input es bound own space _ _ sched
  have result := (z.wireChecks_iff_execute _ input hr hw hc loc clock header size).mp wires
  rw [flat,choices] at result
  exact ⟨result.2,result.1⟩

/-- A genuine bounded accepting computation extends to one and only one full history:
the actual greedy finite-PC rows, their complete outgoing frames, and every physical
shared sorting and register bit. Every path retains its native choices and sign. -/
theorem execute_iff_unique_rawHistory (P : TeamOpcode.Program p r k a)
    (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a) (start : TeamOpcode.State w p r)
    (H limit cap : Word w) (input : Fin teams → List Bool) (hr : 0 < teams) (fits : p ≤ 2^w)
    (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1))
    (header : (List.ofFn input).flatten.length ≤ 2^w) (own : ∀ j, (input j).length ≤ 3*H.val)
    (space : 2*H.val ≤ 2^e) (es : List (Event w)) (bits : List (List Bool))
    (bound : ∀ x ∈ es, x.action.extra ≤ cap.val) (time : cost es ≤ limit.val)
    (capacity : cost es ≤ teams*(H.val-cap.val)) :
    execute (P.fetch pub lib) start (inputMemory w input) bits = some es ↔
      ∃! z : RawHistory teams r w e, z.Valid P pub lib start H limit cap input hw hc es bits := by
  constructor
  · intro native
    obtain ⟨loc,_,choices⟩ := execute_spec native
    obtain ⟨⟨blocks,out⟩,sched,unique⟩ :=
      TeamSite.existsUnique_schedule P pub lib H limit cap fits hr start es loc bound time capacity
    change Scheduled P pub lib start H limit cap es blocks out at sched
    let z : RawHistory teams r w e := ⟨blocks,out,canonicalLinks hw (internalFrames out) (array e input blocks)⟩
    have flat := sched.1
    have loc' : Local (P.fetch pub lib) start (List.ofFn z.blocks).flatten := flat ▸ loc
    have clock : 1+cost (List.ofFn z.blocks).flatten ≤ 2^w := by rw [show z.blocks = blocks from rfl,flat]; have := limit.isLt; omega
    have size := scheduled_size P pub lib fits start H limit cap input es bound own space _ _ sched
    refine ⟨z,⟨sched,choices,(z.wireChecks_iff_execute _ input hr hw hc loc' clock header size).mpr ⟨rfl,?_⟩⟩,?_⟩
    · simpa only [z,flat,choices] using native
    · rintro ⟨other,frames,links⟩ ok
      have eq := unique (other,frames) ok.1
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have link := (RawHistory.execute_of_valid _ P pub lib start H limit cap input hr fits hw hc header own space
        es bits bound time ok).2
      exact congrArg (RawHistory.mk other frames) link
  · rintro ⟨z,ok,_⟩
    exact (z.execute_of_valid P pub lib start H limit cap input hr fits hw hc header own space es bits bound time ok).1

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteConsistencyExits
section


/-!
# Independent physical end modes force the greedy schedule

Each site can decide only its own guarded exit. Its local certificate below
does not refer to any future instruction or even whether later blocks contain
events. A final accepted frame, together with the shared state and clock, forces
these independent exits to agree with the globally recovered accepting path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamLocalClock

variable {w p r k a teams : ℕ}

/-- The semantic certificate of one actual physical endpoint, reading only the incident
input/output state and its own charged signed events. -/
def EndpointRow (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (H limit cap : Word w) (input : Frame w r) (es : List (TeamRAM.Event w)) (output : Frame w r) : Prop :=
  match input with
  | .accepted elapsed => es = [] ∧ elapsed ≤ limit ∧ output = .accepted elapsed
  | .live word regs elapsed =>
    elapsed ≤ limit ∧ ∃ (pc : Fin p) (z : TeamOpcode.State w p r) (fin : Window w),
      word = packed w pc.val ∧ Chunk (P.fetch pub lib) ⟨pc,regs⟩ (blockWindow H limit elapsed cap) es z fin ∧
      ((TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap =
          (.accepted,fin.bank pub z) ∧ output = .accepted fin.elapsed) ∨
        (TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap =
          (.handoff z.pc,fin.bank pub z) ∧ output = .live (packed w z.pc.val) z.reg fin.elapsed))

/-- Consecutive physical rows identify only their adjacent frames. -/
def EndpointRows (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (H limit cap : Word w) : Frame w r → List (List (TeamRAM.Event w)) → List (Frame w r) → Prop
  | _, [], fs => fs = []
  | _, _ :: _, [] => False
  | f, es::rows, next::fs => EndpointRow P pub lib H limit cap f es next ∧ EndpointRows P pub lib H limit cap next rows fs

/-- The charged schedule supplies a certificate for each independent physical exit. -/
theorem ChargedRows.endpoints {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {f : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {fs : List (Frame w r)} (hs : ChargedRows P pub lib H limit cap f rows fs) :
    EndpointRows P pub lib H limit cap f rows fs := by
  induction rows generalizing f fs with
  | nil => exact hs
  | cons es rest ih =>
    cases fs with
    | nil => exact False.elim hs
    | cons out tail =>
      refine ⟨?_, ih hs.2⟩
      cases f with
      | accepted => exact hs.1
      | live word regs elapsed =>
        obtain ⟨ht,pc,z,fin,hw,run,exit,hframe⟩ := hs.1
        refine ⟨ht,pc,z,fin,hw,run,?_⟩
        cases hh : rest.flatten with
        | nil => exact Or.inl (by simpa [chunkExit, chunkMode, hh, Finish.frame] using And.intro exit hframe)
        | cons => exact Or.inr (by simpa [chunkExit, chunkMode, hh, Finish.frame] using And.intro exit hframe)

/-- Independent physical endpoints plus the final accepted-halt requirement recover the
charged schedule. In particular a live handoff cannot precede a completely empty suffix
of accepted processors: that would require the exact same PC to be both accepting and
denied by the clock guard. -/
theorem EndpointRows.charged {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {f : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {fs : List (Frame w r)}
    (physical : EndpointRows P pub lib H limit cap f rows fs) (fits : p ≤ 2^w)
    (last : ∀ out, fs.getLast? = some out → out.halted = true) :
    ChargedRows P pub lib H limit cap f rows fs := by
  induction rows generalizing f fs with
  | nil => exact physical
  | cons es rest ih =>
    cases fs with
    | nil => exact False.elim physical
    | cons out tail =>
      have lastTail (x) (hx : tail.getLast? = some x) : x.halted = true := by
        apply last x
        cases tail with
        | nil => simp at hx
        | cons y ys => simpa only [List.getLast?_cons_cons] using hx
      have checked := ih physical.2 lastTail
      refine ⟨?_,checked⟩
      cases f with
      | accepted => exact physical.1
      | live word regs elapsed =>
        obtain ⟨ht,pc,z,fin,hw,run,hend⟩ := physical.1
        refine ⟨ht,pc,z,fin,hw,run,?_⟩
        rcases hend with ⟨exit,rfl⟩ | ⟨exit,rfl⟩
        · simp [chunkExit, chunkMode, checked.empty_halted, Finish.frame, exit]
        · have future : rest.flatten ≠ [] := by
            by_cases hr : rest = []
            · subst rest
              have ht0 : tail = [] := checked
              subst tail
              have := last (.live (packed w z.pc.val) z.reg fin.elapsed) rfl
              contradiction
            · intro flat
              have h := checked.local_live fits hr
              rw [flat] at h
              have halt := (accept_iff P pub lib z).mp h
              simp [TeamLocalClock.Loop.result, halt] at exit
          cases hh : rest.flatten with
          | nil => contradiction
          | cons => simp [chunkExit, chunkMode, Finish.frame, exit]

/-- A physically checked complete array starting at the prescribed registers recovers
the native locally accepting sequence without any assumed validity of a future path. -/
theorem EndpointRows.local_initial {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {s : TeamOpcode.State w p r}
    {rows : List (List (TeamRAM.Event w))} {fs : List (Frame w r)}
    (physical : EndpointRows P pub lib H limit cap (initial (packed w s.pc.val) s.reg) rows fs)
    (fits : p ≤ 2^w) (ne : rows ≠ []) (last : ∀ f, fs.getLast? = some f → f.halted = true) :
    TeamRAM.Local (P.fetch pub lib) s rows.flatten :=
  (physical.charged fits last).local_initial fits ne

/-- Unique finite array of genuine independent endpoints, with no lookahead and an
explicit final accepted frame at the cumulative charged time. -/
theorem existsUnique_endpointSchedule (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (fits : p ≤ 2^w) (hr : 0 < teams)
    (start : TeamOpcode.State w p r) (es : List (TeamRAM.Event w))
    (path : TeamRAM.Local (P.fetch pub lib) start es) (bound : ∀ e ∈ es, e.action.extra ≤ cap.val)
    (time : cost es ≤ limit.val) (capacity : cost es ≤ teams*(H.val-cap.val)) :
    ∃! rows : (Fin teams → List (TeamRAM.Event w)) × (Fin teams → Frame w r),
      (List.ofFn rows.1).flatten = es ∧
      EndpointRows P pub lib H limit cap (initial (packed w start.pc.val) start.reg) (List.ofFn rows.1) (List.ofFn rows.2) ∧
      (List.ofFn rows.2).getLast? = some (.accepted (packed w (cost es))) := by
  apply (existsUnique_congr (q := fun rows : (Fin teams → List (TeamRAM.Event w)) × (Fin teams → Frame w r) =>
    (List.ofFn rows.1).flatten = es ∧ ChargedRows P pub lib H limit cap (initial (packed w start.pc.val) start.reg)
      (List.ofFn rows.1) (List.ofFn rows.2) ∧ (List.ofFn rows.2).getLast? = some (.accepted (packed w (cost es)))) ?_).mpr
  · exact existsUnique_schedule P pub lib H limit cap fits hr start es path bound time capacity
  · intro rows
    refine ⟨fun ⟨flat,h,last⟩ => ⟨flat,h.charged fits ?_,last⟩,
      fun ⟨flat,h,last⟩ => ⟨flat,h.endpoints,last⟩⟩
    intro f hf
    rw [last, Option.some.injEq] at hf
    subst f; rfl

end TeamSite

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteStop
section


/-! # Exact physical outcomes of a stopped processor instruction loop

The clock guard preserves the bank on a live handoff or an accepted halt. An
admitted but out-of-range read interval stops at the range check's rejecting
label before any old-word guess. These failures remain distinguishable from
a valid chunk of signed weight zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape TeamPrivateFragment TeamSiteChoices
open BurstRAM (Word wordBits)
open TeamRAM (Event)
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- A genuine local close, or an invalid halt outside all local close labels. -/
def Outcome (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (pc : Fin p) (label : Loop.Label P Q m g) : Verdict → Prop
  | .accepted => label = .close sg none
  | .handoff => label = .close sg (some pc)
  | .reject => Loop.code P lib label = .halt false ∧ ∀ z live, label ≠ .close z live

private theorem noncallback_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (pub : Fin k → Word w) (s : TeamOpcode.State w p r) (c : Window w) (sg : Option Bool)
    (ex : TeamLocalClock.Loop.Exit p r a) (q : Loop.Label P Q m g)
    (guard : exit P pub s c = ex) (terminal : ∀ out, ex ≠ .callback out)
    (row : Loop.code P lib (.clock sg (.exit ex)) = .goto q) (base : Stacks (Port r k (m*g))) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) :
    ∃ n ≤ Work.closeBudget w, StackRuns (replay (Loop.code P lib)) n
      (.clock sg (.enter s.pc),suffix) base (q,suffix) base := by
  obtain ⟨t,ht,run⟩ := Loop.clock_run P lib sg pub s c.block c.global c.elapsed c.cap safe base clock suffix
  change StackRuns (replay (Loop.code P lib)) _ _ _ (.clock sg (.exit (exit P pub s c)),suffix) (installStacks Port.clock base (outputBank P pub s c)) at run
  rw [guard, noncallback_bank P pub s c (fun o => guard ▸ terminal o),
    installStacks_eq (fun _ _ he => Port.clock.inj he) base _ (congrFun clock)] at run
  have go : StackRuns (replay (Loop.code P lib)) 1 (.clock sg (.exit ex),suffix) base (q,suffix) base :=
    replay_segment (.cons (.goto row) (.nil ..)) suffix
  exact ⟨t+1,by unfold Work.closeBudget; omega,run.trans go⟩

private theorem invalid_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (pc : Fin p) (bank : BurstRAM.PrivateRAM.LogConfig w p r)
    (out : TeamOpcode.Exit p r a) (bad : Invalid bank out) (win : Window w) (tick : Word w)
    (pub : Fin k → Word w) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g)))
    (ready : Work.Ready hw H rs base) (clock : base ∘ Port.clock = win.callbackBank pub bank.reg tick)
    (suffix : List Bool) :
    ∃ t q b, t ≤ 1+TeamBurstCallback.rejectCost w ∧
      StackRuns (replay (Loop.code P lib)) t (.clock sg (.exit (.callback out)),suffix) base (q,suffix) b ∧
      Outcome P lib sg pc q .reject := by
  cases bad with
  | nativeReject | nativeReturn =>
    exact ⟨1,.reject,base,Nat.le_add_right ..,.cons (.goto rfl) (.nil ..),rfl,fun _ _ => by simp⟩
  | badAddress j addr len next overflow =>
    obtain ⟨t,ht,b,run,halt⟩ := Work.reject_burst_label P lib sg j addr len next ready
      (bank.reg addr) (bank.reg len) tick win.cap (congrFun clock (.isa (.reg addr)))
      (congrFun clock (.isa (.reg len))) (congrFun clock .stamp) (congrFun clock .maxBurst)
      (fun h => Nat.not_le_of_lt overflow h.2) suffix
    exact ⟨t,_,b,ht,run,halt,fun _ _ => by simp⟩

/-- Every stopping case of the source loop has its exact physical path on the unchanged
remaining choice stream. Successful terminal cases leave all machine data intact. -/
theorem stop_run (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r) (c : Window w)
    (supply : Supply) (v : Verdict) (halt : Run P pub lib fuel s c supply [] s c v)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base) :
    ∃ t q b, t ≤ Work.closeBudget w ∧
      StackRuns (replay (Loop.code P lib)) t (.clock sg (.enter s.pc),suffix) base (q,suffix) b ∧
      Outcome P lib sg s.pc q v ∧ (v ≠ .reject → b = base) := by
  cases halt with
  | accept h =>
    obtain ⟨t,ht,run⟩ := noncallback_run P lib pub s c sg _ (.close sg none) h (fun _ => by simp) rfl base suffix safe clock
    exact ⟨t,_,base,ht,run,rfl,fun _ => rfl⟩
  | handoff h =>
    obtain ⟨t,ht,run⟩ := noncallback_run P lib pub s c sg _ (.close sg (some s.pc)) h (fun _ => by simp) rfl base suffix safe clock
    exact ⟨t,_,base,ht,run,rfl,fun _ => rfl⟩
  | rejectGuard h =>
    obtain ⟨t,ht,run⟩ := noncallback_run P lib pub s c sg _ .reject h (fun _ => by simp) rfl base suffix safe clock
    exact ⟨t,_,base,ht,run,⟨rfl,fun _ _ => by simp⟩,fun _ => rfl⟩
  | rejectCallback admit _ reason =>
    let win := c.charge (opcodeBurst P s).val
    let cb := win.callbackBank pub (TeamOpcode.prepare P pub s).2.reg c.first
    let mid := installStacks Port.clock base cb
    obtain ⟨t,ht,guard⟩ := Loop.clock_run P lib sg pub s c.block c.global c.elapsed c.cap safe base clock suffix
    change StackRuns (replay (Loop.code P lib)) _ _ _ (.clock sg (.exit (exit P pub s c)),suffix) (installStacks Port.clock base (outputBank P pub s c)) at guard
    rw [admit, callback_bank P pub s c _ admit] at guard
    have hb : mid ∘ Port.clock = cb := funext fun j => installStacks_at (fun _ _ he => Port.clock.inj he) ..
    obtain ⟨u,q,b,hu,run,failed⟩ := invalid_run P lib sg s.pc _ _ reason win c.first pub rs mid (ready.installClock cb) hb suffix
    exact ⟨t+u,q,b,by unfold Work.closeBudget; omega,guard.trans run,failed,fun h => (h rfl).elim⟩

/-- Every complete source execution, including any rejected one, consumes its precise
choice spelling in the actual site loop. A successful closure retains the full record
and clock output for the physical outgoing frame and sorting tests. -/
theorem Run.replay (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) {s last : TeamOpcode.State w p r} {c fin : Window w}
    {supply : Supply} {es : List (Event w)} {v : Verdict} (run : Run P pub lib fuel s c supply es last fin v)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ t q b, t ≤ Work.chunkBudget w m g fuel es + Work.closeBudget w ∧
      StackRuns (TeamPrivateFragment.replay (Loop.code P lib)) t (.clock sg (.enter s.pc),chunkBits es++suffix) base (q,suffix) b ∧
      Outcome P lib (chunkSign sg es) last.pc q v ∧ (v ≠ .reject →
        Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) b ∧ b ∘ Port.clock = fin.bank pub last) := by
  have ch := run.chunk
  obtain ⟨n,mid,hn,body,hwork,hclock,_⟩ := ch.run P lib fuel pub sg rs base suffix safe clock ready space
  obtain ⟨t,q,b,ht,stop,ok,steady⟩ := stop_run P pub lib fuel last fin _ v run.stopped (chunkSign sg es)
    _ mid suffix (ch.clock safe).2.2.1 hclock hwork
  exact ⟨n+t,q,b,Nat.add_le_add hn ht,body.trans stop,ok,fun h => steady h ▸ ⟨hwork,hclock⟩⟩

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteConsistencyPaths
section


/-! # Weight-preserving bijection between genuine native paths and team histories

A raw history stores the individual physical interior bit assignment and the full
choice-labeled events at each processor. Its flattening is the original native path.
Genuine zero paths are included in the first bijection. Restricting both sides to
nonzero weight gives the indexing needed for the accepting-leaf contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP TeamRAM TeamContraction TeamTapeHandoff
open BurstRAM (Word)
variable {teams w p r k a e : ℕ}

/-- Fixed data and word bounds for the physical team implementing a particular RAM. -/
structure Setup (teams w p r k a e : ℕ) where
  /-- The signed instruction table. -/
  program : TeamOpcode.Program p r k a
  /-- Shared public input words. -/
  pub : Fin k → Word w
  /-- Native routines called at the private instructions. -/
  lib : TeamOpcode.Macros w a
  /-- Initial finite-PC control. -/
  start : TeamOpcode.State w p r
  /-- Per-processor charged tick bound. -/
  block : Word w
  /-- Whole-team charged tick bound. -/
  limit : Word w
  /-- Largest admitted consecutive read. -/
  cap : Word w
  /-- Maximum native choice bits at each instruction. -/
  privateClock : ℕ
  /-- Real local memory portions initialized by the processor input parser. -/
  input : Fin teams → List Bool
  /-- Positive processor count. -/
  positive : 0 < teams
  /-- Each finite PC is representable in the transmitted frame. -/
  pcs : p ≤ 2^w
  /-- Sufficient width for physical tags and phase bits. -/
  width : 2 ≤ w+1
  /-- Global sorter indices fit the physical width. -/
  sorter : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)
  /-- All header addresses fit the logical width. -/
  header : (List.ofFn input).flatten.length ≤ 2^w
  /-- Input prefix bound per real processor. -/
  localInput : ∀ j, (input j).length ≤ 3*block.val
  /-- Doubling each logical record fits the physical array. -/
  rowCapacity : 2*block.val ≤ 2^e
  /-- Global ticks fit after allowing idle suffixes at handoff. -/
  schedule : limit.val ≤ teams*(block.val-cap.val)

namespace Setup

variable (g : Setup teams w p r k a e)

/-- Native RAM and its complete initialized input on the same physical layout. -/
def machine : MachineInput w (TeamOpcode.State w p r) :=
  ⟨g.program.fetch g.pub g.lib,g.start,(List.ofFn g.input).flatten.length,
    TeamTapeInputEmit.headerWord w (List.ofFn g.input).flatten⟩

/-- Native accepting paths under the charged, burst and private path bounds. -/
abbrev Paths := NativePath g.machine g.limit.val g.cap.val g.privateClock

/-- The complete semantic histories with an actual interior assignment and all the
physically imposed native resource bounds. -/
abbrev Histories := {z : RawHistory teams r w e //
  let es := (List.ofFn z.blocks).flatten
  z.Valid g.program g.pub g.lib g.start g.block g.limit g.cap g.input g.width g.sorter es (es.map Event.choices) ∧
    Within g.limit.val g.cap.val g.privateClock es}

theorem unique_raw (path : g.Paths) : ∃! z : RawHistory teams r w e,
    z.Valid g.program g.pub g.lib g.start g.block g.limit g.cap g.input g.width g.sorter path.val
      (path.val.map Event.choices) :=
  (execute_iff_unique_rawHistory g.program g.pub g.lib g.start g.block g.limit g.cap g.input g.positive g.pcs
    g.width g.sorter g.header g.localInput g.rowCapacity _ _ path.property.2.length path.property.2.cost
    (path.property.2.cost.trans g.schedule)).mp path.property.1

def recover (z : g.Histories) : g.Paths := by
  refine ⟨(List.ofFn z.val.blocks).flatten,?_,z.property.2⟩
  have ok := z.property.1
  have within := z.property.2
  exact (z.val.execute_of_valid g.program g.pub g.lib g.start g.block g.limit g.cap g.input g.positive g.pcs g.width
    g.sorter g.header g.localInput g.rowCapacity _ _ within.length within.cost ok).1

noncomputable def expand (path : g.Paths) : g.Histories := by
  let z := (g.unique_raw path).exists.choose
  have ok := (g.unique_raw path).exists.choose_spec
  have eq : (List.ofFn z.blocks).flatten = path.val := ok.1.1
  exact ⟨z,eq ▸ ⟨ok,path.property.2⟩⟩

/-- The native path and its unique bit-level shared history are mutually inverse.
The inverse reads the actual chronological list from the local blocks. -/
noncomputable def rawEquivNative : g.Histories ≃ g.Paths where
  toFun := g.recover
  invFun := g.expand
  left_inv z := by
    apply Subtype.ext
    exact (g.unique_raw (g.recover z)).unique (g.unique_raw (g.recover z)).exists.choose_spec z.property.1
  right_inv path := Subtype.ext (g.unique_raw path).exists.choose_spec.1.1

/-- The inverse's native event list is literally the processor-block flattening. -/
theorem rawEquivNative_events (z : g.Histories) : (g.rawEquivNative z).val = (List.ofFn z.val.blocks).flatten := rfl

/-- Signed products agree on every path, including a valid zero-weight history. -/
theorem rawEquivNative_weight (z : g.Histories) : z.val.weight = pathWeight (g.rawEquivNative z).val :=
  z.val.weight_eq

/-- Real raw histories corresponding to accepting nonzero leaves. -/
abbrev NonzeroHistories := { z : g.Histories // z.val.weight ≠ 0 }

/-- Restrict the complete path bijection to the nonzero leaves observed by the signed
universal machine. -/
noncomputable def nonzeroEquiv : g.NonzeroHistories ≃ NonzeroPath g.machine g.limit.val g.cap.val g.privateClock :=
  g.rawEquivNative.subtypeEquiv (fun z => by rw [g.rawEquivNative_weight z])

/-- Sum of weights over the actual native-equivalent finite set of interior assignments
and complete local event paths. -/
noncomputable def rawValue : ℤ :=
  letI : Fintype g.Paths := Fintype.ofFinite g.Paths
  letI : Fintype g.Histories := Fintype.ofEquiv g.Paths g.rawEquivNative.symm
  ∑ z : g.Histories, z.val.weight

/-- The finite sum over physical interior histories is exactly the paper's native
signed path value on the real initialized input. -/
theorem rawValue_eq_native : g.rawValue = nativeValue g.machine g.limit.val g.cap.val g.privateClock := by
  classical
  let : Fintype g.Paths := Fintype.ofFinite g.Paths
  let : Fintype g.Histories := Fintype.ofEquiv g.Paths g.rawEquivNative.symm
  unfold rawValue nativeValue
  exact Finset.sum_equiv g.rawEquivNative (by simp) (fun z _ => g.rawEquivNative_weight z)

end Setup
end TeamSiteConsistency

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteConsistencyEndpointBounds
section


/-! # Bounds forced by each real processor's charged events

Every private read passes the burst cap before emitting. Every choice list in a private
call is the exact native run prefix, while a native branch takes one bit. These give the
burst and private-choice bounds needed to interpret physical histories as native paths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape TeamRAM TeamSite TeamTapeHandoff
open BurstRAM (Word)
variable {Q Γ : Type} {w p r k a m g d : ℕ}

/-- An admitted chunk checked the true read length at every instruction. -/
theorem chunk_bursts {P : TeamOpcode.State w p r → Instr w (TeamOpcode.State w p r)}
    {s z : TeamOpcode.State w p r} {c fin : Window w} {es : List (Event w)} (run : Chunk P s c es z fin) :
    ∀ e ∈ es, e.action.extra ≤ c.cap.val := by
  induction run with
  | nil => simp
  | cons _ _ _ hb _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | ht
    · exact hb
    · exact ih _ ht

/-- The cap survives all genuine physical handoffs and is checked on every real event. -/
theorem endpoint_bursts {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {lib : TeamOpcode.Macros w a}
    {H limit cap : Word w} {f : Frame w r} {rows : List (List (Event w))} {fs : List (Frame w r)}
    (h : EndpointRows P pub lib H limit cap f rows fs) :
    ∀ e ∈ rows.flatten, e.action.extra ≤ cap.val := by
  induction rows generalizing f fs with
  | nil => simp
  | cons es rows ih =>
    cases fs with
    | nil => exact False.elim h
    | cons out fs =>
      intro e he
      rcases List.mem_append.mp he with head | tail
      · have one := h.1
        cases f with
        | accepted elapsed => obtain ⟨rfl,_,_⟩ := one; contradiction
        | live word regs elapsed =>
          obtain ⟨_,pc,z,fin,_,run,_⟩ := one
          exact chunk_bursts run e head
      · exact ih h.2 _ tail

private theorem native_choices {T : TeamPrivateTape.Table Q d} {n state tapes bits result u}
    (run : TeamPrivateFragment.Run T n state tapes bits result u) : bits.length ≤ n := by
  induction run with
  | stop => simp
  | one _ _ ih => omega
  | two _ _ _ ih => simpa using ih

private theorem at_exit (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (bank : BurstRAM.PrivateRAM.LogConfig w p r)
    (out : TeamOpcode.Exit p r a) (bs : List Bool) (vs : List (Word w))
    {st : TeamOpcode.State w p r} {sg : Sign}
    (go : (out.action (TeamSiteEvents.macros lib fuel) bank).advance bs vs = some (st,sg)) :
    bs.length ≤ max 1 (fuel-1) := by
  cases out with
  | sign b pc => cases bs <;> cases vs <;> first | contradiction | simp
  | native cb =>
    cases cb <;> cases bs with
    | nil => simp
    | cons b bs => cases bs <;> cases vs <;> first | exact le_max_left _ _ | contradiction
  | call j addr len pc =>
    change (if vs.length = (bank.reg len).val then
      ((lib j).eval fuel vs bs).map (fun x => ((⟨pc,bank.reg⟩ : TeamOpcode.State w p r),x)) else none) = some _ at go
    split at go <;> try contradiction
    obtain ⟨out,he,_⟩ := Option.map_eq_some_iff.mp go
    obtain ⟨n,hn,_,_,run,_⟩ := ((lib j).eval_iff ..).mp he
    exact (native_choices run).trans ((show n ≤ fuel-1 by omega).trans (le_max_right _ _))

/-- The actual native clock bounds the exact choice tape of every ordinary or private
instruction on every locally replayed path. -/
theorem local_choice_bounds_pred (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) {start : TeamOpcode.State w p r} {es : List (Event w)}
    (path : Local (P.fetch pub (TeamSiteEvents.macros lib fuel)) start es) :
    ∀ e ∈ es, e.choices.length ≤ max 1 (fuel-1) := by
  induction es generalizing start with
  | nil => simp
  | cons e es ih =>
    obtain ⟨_,next,go,rest⟩ := path
    intro f hf
    rcases List.mem_cons.mp hf with rfl | ht
    · rw [← TeamOpcode.prepare_action] at go
      exact at_exit lib fuel _ _ _ _ go
    · exact ih rest _ ht

/-- The same private-prefix bound expressed directly in the evaluator's fuel. -/
theorem local_choice_bounds (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) {start : TeamOpcode.State w p r} {es : List (Event w)}
    (path : Local (P.fetch pub (TeamSiteEvents.macros lib fuel)) start es) :
    ∀ e ∈ es, e.choices.length ≤ max 1 fuel :=
  fun e he => (local_choice_bounds_pred P pub lib fuel path e he).trans (by omega)

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteEndpointArray
section


/-! # Array form of independent physical processor endpoints

The finite array of shared outgoing frames is checked at each site's own input
and output. In row zero the input is the public frame; all other rows use the
immediately preceding output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP BurstRAM TeamTapeHandoff TeamSiteConsistency

variable {w p r k a teams : ℕ}

private theorem endpoint_indices (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (teams : ℕ) (first : Frame w r)
    (input out : Fin teams → Frame w r) (blocks : Fin teams → List (TeamRAM.Event w))
    (head : ∀ j, j.val = 0 → input j = first)
    (adj : ∀ i j, j.val = i.val+1 → input j = out i) :
    EndpointRows P pub lib H limit cap first (List.ofFn blocks) (List.ofFn out) ↔
      ∀ j, EndpointRow P pub lib H limit cap (input j) (blocks j) (out j) := by
  induction teams generalizing first with
  | zero => simp [EndpointRows]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,EndpointRows,Fin.forall_fin_succ,head 0 rfl]
    apply and_congr_right
    intro _
    apply ih (out 0) (fun j => input j.succ) (fun j => out j.succ) (fun j => blocks j.succ)
    · intro j h; apply adj 0 j.succ; simp [h]
    · intro i j h; apply adj i.succ j.succ; simp [h]

/-- The complete native-PC handoff schedule is precisely the family of independently
checked processor rows, with their actual shared predecessor words. -/
theorem endpointRows_iff_pointwise (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (first : Frame w r)
    (blocks : Fin teams → List (TeamRAM.Event w)) (out : Fin teams → Frame w r) :
    EndpointRows P pub lib H limit cap first (List.ofFn blocks) (List.ofFn out) ↔
      ∀ j, EndpointRow P pub lib H limit cap (predecessor first out j) (blocks j) (out j) :=
  let checked := native_frame_checks first out
  endpoint_indices P pub lib H limit cap teams first _ out blocks checked.initial checked.adjacent

end TeamSite

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteRowUnique
section


/-! # Unique local instruction history from one processor's exact choices

A canonical predecessor and the complete physical guess spelling determine
the native signed events and the complete outgoing frame. The proof follows
the finite native machine on the spelled branch supply, including valid
zero-weight paths and an already halted predecessor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape RAMTape.PublicExprMachine TeamTapeHandoff TeamSiteChoices TeamSiteEvents SupplyRun
open BurstRAM (Word)
open TeamRAM (Event)

variable {Q Γ : Type} {w p r k a m g : ℕ}

/-- Decode a local physical end mode back to its canonical output frame. -/
private def resultFrame (z : TeamOpcode.State w p r) (fin : Window w) (out : Frame w r) : Verdict → Prop
  | .accepted => out = .accepted fin.elapsed
  | .handoff => out = .live (packed w z.pc.val) z.reg fin.elapsed
  | .reject => False

private theorem live_run (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (H limit cap : Word w)
    (word : Word w) (regs : Fin r → Word w) (elapsed : Word w) (es : List (Event w)) (f : Frame w r)
    (h : EndpointRow P pub (macros lib fuel) H limit cap (.live word regs elapsed) es f) :
    ∃ pc : Fin p, ∃ z fin verdict, word = packed w pc.val ∧
      Run P pub lib fuel ⟨pc,regs⟩ (blockWindow H limit elapsed cap) (extend (chunkBits es)) es z fin verdict ∧
      resultFrame z fin f verdict := by
  obtain ⟨_,pc,z,fin,word,chunk,stopped⟩ := h
  have hp : Prefix (extend (chunkBits es)) (chunkBits es) := prefix_extend _
  rcases stopped with ⟨ha,frame⟩ | ⟨hh,frame⟩
  · exact ⟨pc,z,fin,.accepted,word,of_chunk chunk hp (Run.accept (congrArg Prod.fst ha)),frame⟩
  · exact ⟨pc,z,fin,.handoff,word,of_chunk chunk hp (Run.handoff (congrArg Prod.fst hh)),frame⟩

/-- An accepted or propagated local row has a unique native event list and output
frame once its input frame and exact finite spelling are fixed. -/
theorem EndpointRow.determined (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (H limit cap : Word w) (fits : p ≤ 2^w)
    (f : Frame w r) {x y : List (Event w)} {out₁ out₂ : Frame w r}
    (hx : EndpointRow P pub (macros lib fuel) H limit cap f x out₁)
    (hy : EndpointRow P pub (macros lib fuel) H limit cap f y out₂)
    (bits : chunkBits x = chunkBits y) : x = y ∧ out₁ = out₂ := by
  cases f with
  | accepted elapsed => exact ⟨hx.1.trans hy.1.symm,hx.2.2.trans hy.2.2.symm⟩
  | live word regs elapsed =>
    obtain ⟨pc,z,c,v,hpc,run,out⟩ := live_run P pub lib fuel H limit cap word regs elapsed _ _ hx
    obtain ⟨pc',z',c',v',hpc',run',out'⟩ := live_run P pub lib fuel H limit cap word regs elapsed _ _ hy
    have same : pc = pc' := by
      apply Fin.ext
      have he := congrArg Fin.val (hpc.symm.trans hpc')
      simpa only [packed_val (lt_of_lt_of_le pc.isLt fits), packed_val (lt_of_lt_of_le pc'.isLt fits)] using he
    subst pc'
    obtain ⟨he,rfl,rfl,rfl⟩ := run.of_same_bits run' bits
    cases v with
    | accepted | handoff => exact ⟨he,out.trans out'.symm⟩
    | reject => exact False.elim out

end TeamSite

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteInverse
section


/-! # Exact correspondence between local RAM chunks and physical close witnesses

The physical choice string may have arbitrary length and the recorded weight
may be zero. A genuine close uniquely determines the native event sequence,
architectural state, clock, sign and continuation PC. A range failure has a
different terminal label even when its coefficient is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape TeamPrivateFragment TeamSiteChoices TeamSiteEvents SupplyRun
open BurstRAM (Word)
open TeamRAM (Event)
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- The final local control either accepts or refuses the next whole instruction,
sending the unmodified live PC in the latter case. -/
def Closed (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (live : Option (Fin p)) : Prop :=
  (live = none ∧ exit P pub s c = .accepted) ∨
    (live = some s.pc ∧ exit P pub s c = .handoff s.pc)

private theorem terminal_accept {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : Fin a → Macro Q Γ m g} {fuel : ℕ} {s : TeamOpcode.State w p r} {c : Window w} {u : Supply}
    (h : Run P pub lib fuel s c u [] s c .accepted) : exit P pub s c = .accepted := by
  cases h; assumption

private theorem terminal_handoff {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : Fin a → Macro Q Γ m g} {fuel : ℕ} {s : TeamOpcode.State w p r} {c : Window w} {u : Supply}
    (h : Run P pub lib fuel s c u [] s c .handoff) : exit P pub s c = .handoff s.pc := by
  cases h; assumption

private theorem halts_of_outcome (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    {sg pc q v} (h : Outcome P lib sg pc q v) : ∃ b, Loop.code P lib q = .halt b := by
  cases v with
  | accepted | handoff => subst_vars; exact ⟨_,rfl⟩
  | reject => exact ⟨false,h.1⟩

/-- A stopped physical close determines the native chunk it executed, with identical
consumed bits, exact chronological records and the physically carried final clock.
No validity assumption on the proposed branch bits is needed. -/
theorem close_sound (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (fuel : ℕ) (s : TeamOpcode.State w p r) (c : Window w) (rs : List (WordRecord (w+1)))
    (base : Stacks (Port r k (m*g))) (sg : Option Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (work : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) (bound : ∀ j vs, vs.length ≤ c.cap.val → (lib j).bounded fuel (vs : List (Word w)))
    (bits : List Bool) (weight : Option Bool) (live : Option (Fin p)) {n b}
    (actual : StackRuns (replay (Loop.code P lib)) n (.clock sg (.enter s.pc),bits) base (.close weight live,[]) b) :
    ∃ es last fin, Chunk (P.fetch pub (macros lib fuel)) s c es last fin ∧
      bits = chunkBits es ∧ weight = chunkSign sg es ∧ Closed P pub last fin live ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) b ∧ b ∘ Port.clock = fin.bank pub last ∧
      n ≤ Work.chunkBudget w m g fuel es + Work.closeBudget w := by
  let u := extend bits
  obtain ⟨es,last,fin,v,run⟩ := exists_run P pub lib fuel s c u safe bound
  obtain ⟨t,q,b',ht,model,out,good⟩ := run.replay P pub lib fuel sg rs base [] safe clock work space
  rw [List.append_nil] at model
  obtain ⟨acc,halt⟩ := halts_of_outcome P lib out
  obtain ⟨eq,time,label,bank⟩ := TeamSiteWitness.prefix_unique u (x := bits) (y := chunkBits es)
    (prefix_extend bits) run.prefix actual model (h₁ := rfl) halt
  subst q b' t
  have success : v ≠ .reject := by intro hv; subst v; exact out.2 weight live rfl
  obtain ⟨wr,cr⟩ := good success
  refine ⟨es,last,fin,run.chunk,eq,?_,?_,wr,cr,ht⟩
  · cases v with
    | accepted | handoff => exact (Loop.Label.close.inj out).1
    | reject => contradiction
  · cases v with
    | accepted => exact Or.inl ⟨(Loop.Label.close.inj out).2,terminal_accept run.stopped⟩
    | handoff => exact Or.inr ⟨(Loop.Label.close.inj out).2,terminal_handoff run.stopped⟩
    | reject => contradiction

/-- Conversely every complete guarded native chunk has its own exact physical close
witness at the specified weight, including a valid weight-zero chunk. -/
theorem close_complete (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (fuel : ℕ) {s last : TeamOpcode.State w p r} {c fin : Window w} {es : List (Event w)}
    (chunk : Chunk (P.fetch pub (macros lib fuel)) s c es last fin) (live : Option (Fin p))
    (closed : Closed P pub last fin live) (sg : Option Bool) (rs : List (WordRecord (w+1)))
    (base : Stacks (Port r k (m*g))) (suffix : List Bool) (safe : c.Safe)
    (clock : base ∘ Port.clock = c.bank pub s) (work : Work.Ready hw H rs base) (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ n b, n ≤ Work.chunkBudget w m g fuel es + Work.closeBudget w ∧
      StackRuns (replay (Loop.code P lib)) n (.clock sg (.enter s.pc),chunkBits es++suffix) base
        (.close (chunkSign sg es) live,suffix) b ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) b ∧ b ∘ Port.clock = fin.bank pub last := by
  let u := extend (chunkBits es)
  have hp : Prefix u (chunkBits es) := prefix_extend _
  rcases closed with ⟨rfl,endGuard⟩ | ⟨rfl,endGuard⟩
  · have run := of_chunk chunk hp (Run.accept endGuard)
    obtain ⟨t,q,b,ht,body,outcome,good⟩ := run.replay P pub lib fuel sg rs base suffix safe clock work space
    rw [show q = .close (chunkSign sg es) none from outcome] at body
    exact ⟨t,b,ht,body,good (by decide)⟩
  · have run := of_chunk chunk hp (Run.handoff endGuard)
    obtain ⟨t,q,b,ht,body,outcome,good⟩ := run.replay P pub lib fuel sg rs base suffix safe clock work space
    rw [show q = .close (chunkSign sg es) (some last.pc) from outcome] at body
    exact ⟨t,b,ht,body,good (by decide)⟩

end TeamSite

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamContractionSpelling
section


/-! # Exact shared links, local branch scripts and signed weights

A physical witness spells a checked history by reading the same interior links
and consuming precisely its native event choices, including the old-word guesses.
Each site sign is the sign reached by its actual accumulator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency TeamContraction.Wires TeamSite TeamSiteEvents
open scoped BigOperators Classical

variable {R teams t d link inner n p regs pub a e w m g : ℕ} {Q Γ : Type}
variable {P : TeamOpcode.Program p regs pub a} {lib : Fin a → Macro Q Γ m g}
variable {G : Wiring R teams t d link inner n (Edge teams regs w e (w+1))}
variable {pin : Fin d → Bool} {ext : Exterior R teams link → Bool} {team : Fin (R+1)}

/-- The link assignment, each complete native choice spelling, and each nonzero local
sign agree between an actual physical universal witness and a checked team history. -/
structure Spells (z : RawHistory teams regs w e) (s : SiteWitness G P lib pin ext team) : Prop where
  /-- The concrete assignment on the shared register and sorter fields. -/
  links : s.1 = z.links
  /-- Every guessed word and every native choice bit appears in the physical script. -/
  bits : ∀ j, chunkBits (z.blocks j) = (s.2 j).val.1
  /-- Actual terminal sign of the accumulator on every real site. -/
  sign : ∀ j, chunkSign (some false) (z.blocks j) = some (s.2 j).val.2

/-- The integer contribution in a checked history factors over exactly its real sites. -/
theorem rawWeight_prod (z : RawHistory teams regs w e) :
    z.weight = ∏ j, (TeamPrivateCall.sign (chunkSign (some false) (z.blocks j))).value := by
  rw [RawHistory.weight,← List.ofFn_comp', Fin.prod_ofFn]

/-- Exactly the histories without an absorbed zero in any real processor have nonzero weight. -/
theorem rawWeight_ne_zero_iff (z : RawHistory teams regs w e) :
    z.weight ≠ 0 ↔ ∀ j, (chunkSign (some false) (z.blocks j)).isSome = true := by
  rw [rawWeight_prod,Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro j
  cases chunkSign (some false) (z.blocks j) with
  | none => decide
  | some b => cases b <;> decide

/-- The sign of the physical tensor factor is the product of the actual native signs. -/
theorem Spells.weight {z : RawHistory teams regs w e} {s : SiteWitness G P lib pin ext team}
    (h : Spells z s) : siteWeight s = z.weight := by
  rw [siteWeight,rawWeight_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [h.sign]
  cases (s.2 j).val.2 <;> rfl

/-- Every checked history has at most one physical witness with the specified spellings. -/
theorem Spells.physical_unique {z : RawHistory teams regs w e} {s₁ s₂ : SiteWitness G P lib pin ext team}
    (h₁ : Spells z s₁) (h₂ : Spells z s₂) : s₁ = s₂ := by
  obtain ⟨f₁,s₁⟩ := s₁
  obtain ⟨f₂,s₂⟩ := s₂
  obtain rfl : f₁ = f₂ := h₁.links.trans h₂.links.symm
  apply congrArg (Sigma.mk f₁)
  funext j
  apply Subtype.ext
  exact Prod.ext ((h₁.bits j).symm.trans (h₂.bits j)) (Option.some.inj ((h₁.sign j).symm.trans (h₂.sign j)))

/-- A nonzero history specifies its physical scripts and terminal sign bits exactly;
only membership of those exact pairs in the actual replay-leaf sets remains to check. -/
theorem spells_exists_iff (z : RawHistory teams regs w e) (hz : z.weight ≠ 0) :
    (∃ s : SiteWitness G P lib pin ext team, Spells z s) ↔
      ∀ j, (chunkBits (z.blocks j), (chunkSign (some false) (z.blocks j)).getD false) ∈
        physicalLeaves G Layout.input (Processor.code P lib) Processor.negative Processor.start
          36 pin ext z.links team j := by
  have hs := (rawWeight_ne_zero_iff z).mp hz
  constructor
  · rintro ⟨⟨f,s⟩,h⟩
    obtain rfl : f = z.links := h.links
    intro j
    rw [h.bits j,h.sign j]
    exact (s j).property
  · intro h
    refine ⟨⟨z.links,fun j => ⟨_,h j⟩⟩,rfl,fun _ => rfl,?_⟩
    intro j
    cases eq : chunkSign (some false) (z.blocks j) with
    | none => have := hs j; simp [eq] at this
    | some b => simp [eq]

end TeamContraction

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteEndpointTimes
section


/-!
# Elapsed times recovered from the shared physical frame array

Each accepted local block spends exactly its cumulative native instruction and
burst charge. Summing the verified local transitions identifies the incoming
offset of every processor and fixes the final word-sized elapsed timestamp.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamSiteConsistency

variable {w p r k a teams : ℕ}

/-- The clock recorded by a single independent physical endpoint is exactly the
incoming clock plus the charged local path, without wraparound. -/
theorem EndpointRow.elapsed_cost {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {first out : Frame w r}
    {es : List (TeamRAM.Event w)} (row : EndpointRow P pub lib H limit cap first es out) :
    out.elapsed.val = first.elapsed.val + cost es ∧ out.elapsed ≤ limit := by
  cases first with
  | accepted t =>
    obtain ⟨rfl,ht,rfl⟩ := row
    exact ⟨by simp [Frame.elapsed,cost,RAMBuckets.cost],ht⟩
  | live word regs t =>
    obtain ⟨ht,pc,z,fin,_,run,endMode⟩ := row
    have tot := blockWindow_total H limit t cap ht
    have safe : (blockWindow H limit t cap).Safe := by unfold Window.Safe; rw [← tot]; exact limit.isLt
    obtain ⟨_,hg,_,_,_,hz,_⟩ := run.clock safe
    change limit.val = t.val+(blockWindow H limit t cap).global.val at tot
    change fin.elapsed.val = t.val+cost es at hz
    have bounded : fin.elapsed ≤ limit := show fin.elapsed.val ≤ limit.val by omega
    rcases endMode with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact ⟨hz,bounded⟩

private theorem offset_indices (teams : ℕ) (first : Frame w r) (input out : Fin teams → Frame w r)
    (blocks : Fin teams → List (TeamRAM.Event w)) (head : ∀ j, j.val = 0 → input j = first)
    (adj : ∀ i j, j.val = i.val+1 → input j = out i)
    (time : ∀ j, (out j).elapsed.val = (input j).elapsed.val + cost (blocks j)) :
    ∀ j, (input j).elapsed.val = first.elapsed.val + blockOffset blocks j := by
  induction teams generalizing first with
  | zero => intro j; exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ ?_
    · simp [head 0 rfl,blockOffset,RAMBuckets.cost]
    · intro j
      have sub := ih (out 0) (fun j => input j.succ) (fun j => out j.succ) (fun j => blocks j.succ)
        (fun j h => adj 0 j.succ (by simp [h]))
        (fun i j h => adj i.succ j.succ (by simp [h])) (fun j => time j.succ) j
      rw [sub,time 0,head 0 rfl]
      simp [blockOffset,cost,Nat.add_assoc]

/-- The physical incoming clock agrees with the timestamp used to lay out this
processor's sorter records. This holds even for empty trailing blocks after acceptance. -/
theorem EndpointRows.predecessor_elapsed {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {first : Frame w r}
    {blocks : Fin teams → List (TeamRAM.Event w)} {out : Fin teams → Frame w r}
    (rows : EndpointRows P pub lib H limit cap first (List.ofFn blocks) (List.ofFn out)) (j : Fin teams) :
    (predecessor first out j).elapsed.val = first.elapsed.val + blockOffset blocks j :=
  let checks := native_frame_checks first out
  offset_indices teams first _ out blocks checks.initial checks.adjacent
    (fun i => (((endpointRows_iff_pointwise ..).mp rows i).elapsed_cost).1) j

/-- The final elapsed word stores the total charge of the concatenated native path. -/
theorem EndpointRows.last_elapsed {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {first final : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {out : List (Frame w r)}
    (checked : EndpointRows P pub lib H limit cap first rows out) (last : out.getLast? = some final) :
    final.elapsed.val = first.elapsed.val + cost rows.flatten := by
  induction rows generalizing first out with
  | nil =>
    have eq : out = [] := checked
    simp [eq] at last
  | cons es rest ih =>
    cases out with
    | nil => simp at last
    | cons next fs =>
      have here := checked.1.elapsed_cost.1
      cases fs with
      | nil =>
        have e : next = final := by simpa using last
        subst final
        cases rest with
        | nil => simpa [cost] using here
        | cons => exact False.elim checked.2
      | cons f fs =>
        have hz := ih checked.2 (by simpa only [List.getLast?_cons_cons] using last)
        simp [hz,here,cost,Nat.add_assoc]

/-- Testing only the actual final halt bit recovers the complete canonical final frame
and exact total time when the initial public timestamp is zero. -/
theorem EndpointRows.final_frame {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {first final : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {out : List (Frame w r)}
    (checked : EndpointRows P pub lib H limit cap first rows out) (zero : first.elapsed = 0)
    (last : out.getLast? = some final) (halt : final.halted = true) :
    out.getLast? = some (.accepted (packed w (cost rows.flatten))) := by
  have he := checked.last_elapsed last
  rw [zero,Fin.val_zero,Nat.zero_add] at he
  cases final with
  | live => contradiction
  | accepted t =>
    change t.val = cost rows.flatten at he
    have word : t = packed w (cost rows.flatten) := by
      apply Fin.ext
      rw [packed_val (he ▸ t.isLt),he]
    exact word ▸ last

end TeamSite

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteProcessorRow
section


/-! # Exact physical replay of a processor row

A row starts at the raw input. Its fixed prefix has run to the frame decoder, its
initializer has produced the specified word records, and its local sorter sees the
two streams cut from that input. Every RAM replay that reaches a tested outgoing
frame then has a complete physical terminal witness, including legitimate zero
weights and arbitrary proposed successor and sorting messages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment Layout TeamTapeSorting TeamTapeHandoff
open scoped Classical

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}

/-- The prepared row, together with its actual deterministic execution from the raw input.
The input layout construction supplies these data and proofs for every interior assignment. -/
structure Context (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (n d e w : ℕ) where
  /-- The complete physical processor input, including its own program prefix. -/
  raw : List Bool
  /-- All physical stacks after the deterministic prefix. -/
  base : Stacks (Layout.Port r k (m*g))
  /-- Whether this processor must check the final halt. -/
  last : Bool
  /-- Exact source-stack steps spent before decoding the incoming frame. -/
  preludeTicks : ℕ
  prelude : StackRuns (code P lib) preludeTicks start (StackCompiler.labeledInput input raw) (beginBlock last) base
  /-- Public operands of the fixed RAM template. -/
  pub : Fin k → Word w
  /-- The logical tick allocation for this block. -/
  block : Word w
  /-- The global tick limit for the whole team. -/
  limit : Word w
  /-- The maximum length of a private read. -/
  cap : Word w
  /-- The typed incoming register frame supplied by the predecessor or first literal. -/
  frame : Frame w r
  startup : base ∘ endpoint ∘ Endpoint.startup = TeamLocalClock.Startup.input pub block limit cap frame.bits
  payload : base .payload = []
  /-- The actual assignment to physical sorting and boundary wires. -/
  fields : Fields d e (w+1)
  /-- The real virtual-sorter block owned by the processor. -/
  primary : Word d
  /-- The optional padding block checked by the same physical processor. -/
  secondary : Option (Word d)
  distinct : ∀ u, secondary = some u → u ≠ primary
  /-- Time-zero records emitted from this processor’s own initialized memory segment. -/
  initial : List (WordRecord (w+1))
  hw₂ : 2 ≤ w+1
  capacity : 2^d*2^e < 2^(w+1)
  hd : d ≤ n
  hw : w+1 ≤ n
  hB : 2^e ≤ n
  hL : TeamTapeInputRoute.comparisonSize d e (w+1) ≤ n
  work : Work.Ready hw₂ (2^e) initial (base ∘ site)
  space : initial.length+2*block.val ≤ 4*(2^e)
  fits : p ≤ 2^w
  route : RouteReady n fields primary secondary base

variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Word records for the real sorting lane of this row. -/
def Context.slots (es : List (TeamRAM.Event w)) :=
  X.initial ++ chunkSlots (X.frame.elapsed.val+1) es

/-- Virtual padding owners have empty rows. Only the primary lane consumes the records
of this RAM block. -/
def Context.rows (es : List (TeamRAM.Event w)) (v : Word d) : List (WordRecord (w+1)) :=
  if v = X.primary then X.slots es else []

@[simp] theorem Context.rows_primary (es : List (TeamRAM.Event w)) : X.rows es X.primary = X.slots es := by
  simp [Context.rows]

/-- All physical comparisons and boundary checks on the owner's occupied lanes. -/
def Context.sorted (es : List (TeamRAM.Event w)) : Prop :=
  TeamTapeInputRoute.Verify.ownerValid X.hw₂ X.capacity X.fields (rowInput e (X.rows es)) X.primary X.secondary

/-- Required final halt, or exact equality of all proposed bits of the successor. -/
def Context.guard (output : Frame w r) : Bool :=
  if X.last then output.halted else decide (output.bits=X.base .outgoing)

/-- A concrete whole-processor time envelope using this prefix's actual elapsed time. -/
def Context.cost (body : ℕ) (es : List (TeamRAM.Event w)) : ℕ :=
  X.preludeTicks + Budget.endpoint r w body + Budget.close w (2^e) (X.slots es).length + Budget.sort n d e w

/-- A physically checked terminal carries the original sorter accept bit even when
the coefficient machine assigns that path weight zero. -/
def Checked (q : Label P Q m g) (sg : Option Bool) : Prop :=
  ∃ z, q = .sort sg (some z) ∧ TeamTapeInputRoute.Verify.processor.body.code z = .halt true

/-- Complete replay from the sole input stack, with its physical and unmasked terminal
outcomes. The recorded finite bit list is exactly the consumed choice prefix. -/
def Context.Model (bits : List Bool) (sg : Option Bool) (pass : Prop) (clock : ℕ) : Prop :=
  ∃ t < clock, ∃ q out b, StackRuns (replay (code P lib)) t (start,bits)
    (StackCompiler.labeledInput input X.raw) (q,[]) out ∧ code P lib q = .halt b ∧
    (b = true ↔ pass ∧ sg.isSome = true) ∧
    (∀ z, Checked q z ↔ pass ∧ z = sg) ∧ (b = true → negative q = sg.getD false)

/-- A full endpoint replay is extended through the real physical record close and sorter.
Incorrect successor bits reject before sorting. Valid zero-weight endpoints still undergo
the complete memory validation and retain its verdict in their terminal label. -/
theorem Context.finish (es : List (TeamRAM.Event w)) (sg : Option Bool) (ok : Bool) (body : ℕ)
    {ticks : ℕ} {out : Stacks (Endpoint.Port r k (m*g))}
    (bound : ticks ≤ TeamLocalClock.Startup.budget r w+1+body+(7*r+45)*(w+1))
    (ep : StackRuns (replay (Endpoint.code P lib)) ticks (.startup X.last (TeamLocalClock.Startup.entry p r),chunkBits es)
      (X.base ∘ endpoint) (Endpoint.finishLabel sg ok,[]) out)
    (buffered : RecordBuffer.Holds X.hw₂ (2^e) (X.slots es)
      (out ∘ Endpoint.Port.site ∘ probe ∘ TeamProbeEmit.Port.buffer)) :
    X.Model (chunkBits es) sg (ok=true ∧ X.sorted es) (X.cost body es) := by
  let full := installStacks endpoint X.base out
  have pre := replay_segment X.prelude (chunkBits es)
  have mid := endpoint_replay P lib ep X.base rfl
  have whole := pre.trans mid
  have budget : X.preludeTicks + ticks + 1 ≤ X.preludeTicks + Budget.endpoint r w body := by
    unfold Budget.endpoint; omega
  cases ok with
  | false =>
    refine ⟨_, ?_, _,_,false,whole,rfl,by simp,?_,by simp⟩
    · have hpos : 0 < Budget.sort n d e w := by unfold Budget.sort; omega
      unfold Context.cost; omega
    · intro z; simp [Checked,Endpoint.finishLabel]
  | true =>
    have eq (i : RecordBuffer.Port) :
        full (buffer i) = out (.site (probe (.buffer i))) := installStacks_at endpoint_injective X.base out (.site (probe (.buffer i)))
    have hb : RecordBuffer.Holds X.hw₂ (2^e) (X.rows es X.primary) (full ∘ buffer) := by
      rw [X.rows_primary]
      have hv : full ∘ buffer = out ∘ Endpoint.Port.site ∘ probe ∘ TeamProbeEmit.Port.buffer := funext eq
      rw [hv]; exact buffered
    obtain ⟨t,ht,q,b,srt,finishRun,sortRow,check,row⟩ := closeSort_replay P lib sg n X.hw₂ X.capacity
      X.fields X.primary X.secondary (X.rows es) (fun u h => by simp [Context.rows,X.distinct u h])
      full (X.route.installEndpoint _) X.hd X.hw X.hB X.hL hb (Budget.sort n d e w) (by rfl)
    have fin := (whole.trans (endpoint_done P lib sg full [])).trans (finishRun [])
    refine ⟨_, ?_, _,_,_,fin,row,?_,?_,?_,⟩
    · change t < Budget.sort n d e w + Budget.close w (2^e) (X.rows es X.primary).length at ht
      rw [X.rows_primary] at ht
      unfold Context.cost; omega
    · simp only [Bool.and_eq_true_iff,true_and,Context.sorted]
      exact and_congr_left (fun _ => check)
    · intro z
      constructor
      · rintro ⟨z',e,h⟩
        have h' := Label.sort.inj e
        obtain ⟨rfl,he⟩ := h'
        obtain rfl := Option.some.inj he
        exact ⟨⟨rfl,check.mp (StackOp.halt.inj (sortRow.symm.trans h))⟩,rfl⟩
      · rintro ⟨⟨_,pass⟩,rfl⟩
        exact ⟨q,rfl,check.mpr pass ▸ sortRow⟩
    · intro _; rfl

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteConsistencyEndpoints
section


/-! # Direct local endpoint checks for a concrete team history

Each processor inspects its own guarded charged run, the actual handoff bytes and
the raw memory checks. On the last processor only the halt flag is tested. The
final timestamp, total clock, maximal burst and private choice length are recovered
from the physically checked instructions, with no access to a future native path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency.Setup

open VPVNP RAMTape RAMTape.PublicExprMachine TeamRAM TeamTapeHandoff TeamSite TeamContraction
open BurstRAM (Word)
variable {teams w p r k a e m g : ℕ} {Q Γ : Type}
variable (cfg : Setup teams w p r k a e)

/-- Prescribed public incoming state of the first physical processor. -/
def first : Frame w r := initial (packed w cfg.start.pc.val) cfg.start.reg

/-- Conditions observed locally at the raw endpoints. Their final halt-bit check
does not compare the cumulative timestamp against the complete event list. -/
def EndpointChecks (z : RawHistory teams r w e) : Prop :=
  (∀ j, EndpointRow cfg.program cfg.pub cfg.lib cfg.block cfg.limit cfg.cap
    (predecessor cfg.first z.frames j) (z.blocks j) (z.frames j)) ∧
  (∀ j, j.val+1 = teams → (z.frames j).halted = true) ∧
  z.WireChecks cfg.first cfg.input cfg.width cfg.sorter

private def finalIndex : Fin teams := ⟨teams-1,by have := cfg.positive; omega⟩

private theorem last_output (z : RawHistory teams r w e) :
    (List.ofFn z.frames).getLast? = some (z.frames cfg.finalIndex) := by
  have hne : List.ofFn z.frames ≠ [] := mt List.ofFn_eq_nil_iff.mp cfg.positive.ne'
  rw [List.getLast?_eq_some_getLast hne,List.getLast_ofFn]
  rfl

/-- The endpoint-only local verifier is equivalent to full physical-history validity,
and its true guards imply every one of the declared native resource bounds. -/
theorem endpointChecks_iff_fuel (z : RawHistory teams r w e) (lib : Fin a → Macro Q Γ m g) (fuel : ℕ)
    (hlib : cfg.lib = TeamSiteEvents.macros lib fuel) (clock : max 1 (fuel-1) ≤ cfg.privateClock) :
    cfg.EndpointChecks z ↔ let es := (List.ofFn z.blocks).flatten
      z.Valid cfg.program cfg.pub cfg.lib cfg.start cfg.block cfg.limit cfg.cap cfg.input cfg.width cfg.sorter
        es (es.map Event.choices) ∧ Within cfg.limit.val cfg.cap.val cfg.privateClock es := by
  let es := (List.ofFn z.blocks).flatten
  let j := cfg.finalIndex
  have endj : j.val+1 = teams := by dsimp [j,finalIndex]; have := cfg.positive; omega
  have last := cfg.last_output z
  have point := endpointRows_iff_pointwise cfg.program cfg.pub cfg.lib cfg.block cfg.limit cfg.cap cfg.first z.blocks z.frames
  constructor
  · rintro ⟨rows,halt,wires⟩
    have hs := point.mpr rows
    have hf := hs.final_frame (zero := rfl) last (halt j endj)
    have finalHalted : ∀ f, (List.ofFn z.frames).getLast? = some f → f.halted = true := by
      intro f he; rw [hf, Option.some.injEq] at he; subst f; rfl
    have charged := hs.charged cfg.pcs finalHalted
    have time := hs.last_elapsed last
    change (z.frames j).elapsed.val = 0+cost es at time
    have stop := (rows j).elapsed_cost.2
    have ne : List.ofFn z.blocks ≠ [] := mt List.ofFn_eq_nil_iff.mp cfg.positive.ne'
    have loc := hs.local_initial cfg.pcs ne finalHalted
    rw [hlib] at loc
    have choices := local_choice_bounds_pred cfg.program cfg.pub lib fuel loc
    refine ⟨⟨⟨rfl,charged,hf⟩,rfl,wires⟩,?_,endpoint_bursts hs,fun e he => (choices e he).trans clock⟩
    exact (Nat.zero_add _ ▸ time.symm).trans_le stop
  · rintro ⟨⟨⟨_,charged,hf⟩,_,wires⟩,_⟩
    refine ⟨point.mp charged.endpoints,?_,wires⟩
    intro i hi
    have eq : i = j := Fin.ext (by omega)
    subst i
    have he := Option.some.inj (last.symm.trans hf)
    rw [he]; rfl

/-- A same-clock form for callers already allowing the halting check in their
private choice envelope. -/
theorem endpointChecks_iff (z : RawHistory teams r w e) (lib : Fin a → Macro Q Γ m g)
    (hlib : cfg.lib = TeamSiteEvents.macros lib cfg.privateClock) (clock : 0 < cfg.privateClock) :
    cfg.EndpointChecks z ↔ let es := (List.ofFn z.blocks).flatten
      z.Valid cfg.program cfg.pub cfg.lib cfg.start cfg.block cfg.limit cfg.cap cfg.input cfg.width cfg.sorter
        es (es.map Event.choices) ∧ Within cfg.limit.val cfg.cap.val cfg.privateClock es :=
  cfg.endpointChecks_iff_fuel z lib cfg.privateClock hlib (by omega)

end TeamSiteConsistency.Setup

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteProcessorRowHalt
section


/-! # Physical processor rows after the native RAM has accepted

A canonical halted predecessor consumes no branch choices. The local clock, physical
successor comparison and occupied sort lanes are still checked on each such row. Its
initialization records are the entire row presented to the sorter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape Layout TeamTapeHandoff TeamPrivateFragment

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Exact terminal execution after a prior acceptance, including on wrong successor
bits, an excessive global tick, or malformed comparison messages. -/
theorem Context.halted_model (elapsed : Word w) (frame : X.frame = .accepted elapsed) :
    X.Model [] (some false)
      (Endpoint.haltValid X.last r elapsed X.limit (X.base .outgoing) = true ∧ X.sorted [])
      (X.cost 0 []) := by
  have ready : (X.base ∘ endpoint) ∘ Endpoint.startup = TeamLocalClock.Startup.input
      X.pub X.block X.limit X.cap ((Frame.accepted elapsed : Frame w r).bits ++ []) := by
    simpa only [frame, List.append_nil, Function.comp_assoc] using X.startup
  obtain ⟨t,ht,out,ep,_,preserve⟩ := Endpoint.halted_run P lib X.last P.base.entry X.fits X.pub
    X.block X.limit elapsed X.cap [] [] (X.base ∘ endpoint) ready X.payload
  have bufferEq : out ∘ Endpoint.Port.site ∘ probe ∘ TeamProbeEmit.Port.buffer =
      (X.base ∘ site) ∘ probe ∘ TeamProbeEmit.Port.buffer :=
    funext fun j => preserve (probe (.buffer j))
  apply X.finish [] (some false) _ 0 (by omega) ep
  have noEvents : X.slots [] = X.initial := List.append_nil _
  rw [bufferEq,noEvents]
  exact X.work.buffer

/-- The logical endpoint relation for this branch names the single empty event list
and the propagated time. The frame guard compares the same bits as the actual tape. -/
theorem Context.halt_pass_iff (elapsed : Word w) (frame : X.frame = .accepted elapsed)
    (macros : TeamOpcode.Macros w a) :
    (Endpoint.haltValid X.last r elapsed X.limit (X.base .outgoing) = true ∧ X.sorted []) ↔
      ∃ output, EndpointRow P X.pub macros X.block X.limit X.cap X.frame [] output ∧
        X.guard output = true ∧ X.sorted [] := by
  cases last : X.last <;> simp [Endpoint.haltValid,Context.guard,EndpointRow,frame,last,Frame.halted,
    and_assoc]


/-- On the actual bounded signed machine the only possible accepting leaf after a
prior halt is the empty choice word with positive sign. It occurs exactly when the
clock, successor frame, and local sorter all accept. -/
theorem Context.halted_leaf_iff (elapsed : Word w) (frame : X.frame = .accepted elapsed)
    (clock : ℕ) (fits : X.cost 0 [] ≤ clock) (bits : List Bool) (z : Bool) :
    (bits,z) ∈ TeamContraction.Replay.leaves (code P lib) negative clock start
      (StackCompiler.labeledInput input X.raw) ↔
      bits = [] ∧ z = false ∧ Endpoint.haltValid X.last r elapsed X.limit (X.base .outgoing) = true ∧
        X.sorted [] := by
  rw [TeamContraction.Replay.mem_leaves_iff]
  obtain ⟨t,ht,q,out,b,run,halt,valid,_,sign⟩ := X.halted_model elapsed frame
  constructor
  · rintro ⟨t',_,q',s',other,accept,sg⟩
    have withBits := TeamSiteWitness.append_choices run bits
    simp only [List.nil_append] at withBits
    have accept' : replay (code P lib) (q',[]) = .halt true := by simp [replay,accept]
    have halt' : replay (code P lib) (q,bits) = .halt b := by simp [replay,halt]
    obtain ⟨_,same,_⟩ := TeamContraction.Replay.terminal_unique other withBits accept' halt'
    obtain ⟨rfl,empty⟩ := Prod.mk.inj same
    have yes := StackOp.halt.inj (halt.symm.trans accept)
    exact ⟨empty.symm,sg.symm.trans (sign yes),(valid.mp yes).1⟩
  · rintro ⟨rfl,rfl,pass,sorted⟩
    have yes := valid.mpr ⟨⟨pass,sorted⟩,rfl⟩
    exact ⟨t,ht.trans_le fits,q,out,run,yes ▸ halt,sign yes⟩

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteProcessorRowLive
section


/-! # From a guarded live RAM row to a complete physical processor replay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment Layout TeamTapeHandoff TeamLocalClock
open TeamSiteChoices TeamSiteEvents SupplyRun RAMTape.PublicExprMachine

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Clock window after successful reception of a live predecessor. -/
abbrev Context.window (elapsed : Word w) := blockWindow X.block X.limit elapsed X.cap

/-- Canonical actual register/clock installation inside the full endpoint's work bank. -/
noncomputable def Context.loopBank (s : TeamOpcode.State w p r) (elapsed : Word w) :=
  installStacks TeamSite.Port.clock (X.base ∘ site) ((X.window elapsed).bank X.pub s)

theorem Context.windowSafe (elapsed : Word w) (ok : elapsed ≤ X.limit) : (X.window elapsed).Safe := by
  unfold Window.Safe
  rw [← blockWindow_total X.block X.limit elapsed X.cap ok]
  exact X.limit.isLt

/-- Actual starting RAM clock bank at the beginning of the live row. -/
theorem Context.loopBank_clock (s : TeamOpcode.State w p r) (elapsed : Word w) :
    X.loopBank s elapsed ∘ TeamSite.Port.clock = (X.window elapsed).bank X.pub s :=
  funext fun i => installStacks_at (fun _ _ he => TeamSite.Port.clock.inj he) _ _ i

/-- Initialized chronological records and all private scratch survive the startup decoder. -/
theorem Context.loopBank_work (s : TeamOpcode.State w p r) (elapsed : Word w) :
    Work.Ready X.hw₂ (2^e) X.initial (X.loopBank s elapsed) := X.work.installClock _

/-- The physical ending-frame test on a live block is exactly the row's transmitted
candidate (or the final halt test). -/
theorem Context.guard_frame (live : Option (Fin p)) (regs : Fin r → Word w) (elapsed : Word w) :
    X.guard (Finish.frame (Endpoint.closeMode live) regs elapsed) =
      Endpoint.valid (Endpoint.closeMode live) X.last regs elapsed (X.base .outgoing) := by
  cases hl : X.last <;> cases live <;> simp [Context.guard,Endpoint.valid,hl,Endpoint.closeMode,Finish.frame,Finish.Mode.halted,Frame.halted]

/-- Time envelope of one complete physical instruction loop, including its terminal fetch. -/
abbrev nativeCost (w m g fuel : ℕ) (es : List (TeamRAM.Event w)) :=
  Work.chunkBudget w m g fuel es + Work.closeBudget w

/-- An exact guarded native chunk gives a true physical terminal. Its transmitted frame
and memory sorting tests determine whether that terminal validates the chunk. -/
theorem Context.live_model (fuel : ℕ) (s z : TeamOpcode.State w p r) (elapsed : Word w)
    (inputFrame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit)
    (es : List (TeamRAM.Event w)) (fin : Window w) (live : Option (Fin p))
    (chunk : Chunk (P.fetch X.pub (macros lib fuel)) s (X.window elapsed) es z fin)
    (closed : Closed P X.pub z fin live) :
    X.Model (chunkBits es) (chunkSign (some false) es)
      (X.guard (Finish.frame (Endpoint.closeMode live) z.reg fin.elapsed) = true ∧ X.sorted es)
      (X.cost (nativeCost w m g fuel es) es) := by
  let sg := chunkSign (some false) es
  let decoded := X.loopBank s elapsed
  have sc := X.windowSafe elapsed safe
  obtain ⟨t,b,ht,run,wr,cr⟩ := close_complete P X.pub lib fuel chunk live closed (some false) X.initial
    decoded [] sc (X.loopBank_clock ..) (X.loopBank_work ..) X.space
  rw [List.append_nil] at run
  have fc : fin.cap = X.cap := (chunk.clock sc).2.2.2.2.2.2
  have view := X.startup
  rw [inputFrame] at view
  obtain ⟨tt,htt,out,hfull,hsites⟩ := Endpoint.live_block P lib X.last X.fits X.pub s z X.block X.limit
    elapsed X.cap fin.block fin.global fin.elapsed safe [] (chunkBits es) [] [] (X.base ∘ endpoint)
    (by simpa only [List.append_nil,Function.comp_assoc] using view) X.payload t sg live b run (fun i => by
      rw [← fc]; exact congrFun cr i)
  have hb : RecordBuffer.Holds X.hw₂ (2^e) (X.slots es) (out ∘ Endpoint.Port.site ∘ probe ∘ TeamProbeEmit.Port.buffer) := by
    have same : out ∘ Endpoint.Port.site ∘ probe ∘ TeamProbeEmit.Port.buffer = b ∘ probe ∘ TeamProbeEmit.Port.buffer :=
      funext fun i => hsites _
    rw [same,Context.slots,inputFrame]
    exact wr.buffer
  rw [X.guard_frame]
  apply X.finish es sg _ (nativeCost w m g fuel es) _ hfull hb
  change t ≤ nativeCost w m g fuel es at ht
  nlinarith

/-- From a typed live exit certificate, recover the exact native chunk and close mode. -/
theorem Context.forward_live (fuel : ℕ) (word elapsed : Word w) (regs : Fin r → Word w)
    (inputFrame : X.frame = .live word regs elapsed) {es : List (TeamRAM.Event w)} {out : Frame w r}
    (certificate : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out) :
    X.Model (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es)
      (X.cost (nativeCost w m g fuel es) es) := by
  rw [inputFrame] at certificate
  obtain ⟨ok,pc,z,fin,hpc,chunk,endMode⟩ := certificate
  subst word
  let s : TeamOpcode.State w p r := ⟨pc,regs⟩
  rcases endMode with ⟨guard,rfl⟩ | ⟨guard,rfl⟩
  · exact X.live_model fuel s z elapsed inputFrame ok es fin none chunk (Or.inl ⟨rfl,congrArg Prod.fst guard⟩)
  · exact X.live_model fuel s z elapsed inputFrame ok es fin (some z.pc) chunk (Or.inr ⟨rfl,congrArg Prod.fst guard⟩)

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteProcessorRowReadout
section


/-! # Reading exact signed witnesses from a physical team processor

The physical replay reads one finite string of branch choices. Extending that
string to a supply determines the same terminal on the native row and on the
physical processor. The underlying sorter verdict also identifies valid rows
whose accumulated sign is zero and whose physical coefficient is therefore zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape TeamPrivateFragment TeamTapeHandoff
open TeamSiteChoices TeamSiteEvents
open TeamContraction.Replay (leaves mem_leaves_iff)

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- A physically valid sorter halt at its exact consumed branch string. It retains
the sign, including zero, before the accepting bit is masked by that sign. -/
def Context.checkedRun (clock : ℕ) (bits : List Bool) (sg : Option Bool) : Prop :=
  ∃ t < clock, ∃ q bank, StackRuns (replay (code P lib)) t (start,bits)
    (StackCompiler.labeledInput Layout.input X.raw) (q,[]) bank ∧ Checked q sg

/-- The physical inputs certify a native event sequence with this exact spelling
and accumulated sign. Both the frame test and the memory tests are required. -/
def Context.certified (fuel : ℕ) (bits : List Bool) (sg : Option Bool) : Prop :=
  ∃ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out ∧
    X.guard out = true ∧ X.sorted es ∧ bits = chunkBits es ∧ chunkSign (some false) es = sg

/-- The unmasked sorter verdict fixes both the actual masked halt and the
reported negative bit for every physically checked terminal label. -/
theorem checked_halt {q : Label P Q m g} {sg : Option Bool} (h : Checked q sg) :
    code P lib q = .halt sg.isSome ∧ negative q = sg.getD false := by
  obtain ⟨z,rfl,row⟩ := h
  exact ⟨by simp [code,withWeight,Routine.standalone,Routine.close,row,StackOp.rename],rfl⟩

/-- The native and physical row have the same terminal and exact spelling on
any common extension of their finite choice strings. -/
private theorem compare {u : Supply} {bits bs : List Bool} {weight : Option Bool} {pass : Prop} {clock t : ℕ}
    (h : X.Model bs weight pass clock) (left : Prefix u bits) (right : Prefix u bs)
    {q bank b} (run : StackRuns (replay (code P lib)) t (start,bits)
      (StackCompiler.labeledInput Layout.input X.raw) (q,[]) bank) (halt : code P lib q = .halt b) :
    bits = bs ∧ (b = true ↔ pass ∧ weight.isSome = true) ∧
      (∀ z, Checked q z ↔ pass ∧ z = weight) ∧ (b = true → negative q = weight.getD false) := by
  obtain ⟨t',_,q',bank',b',model,terminal,accepted,checked,sign⟩ := h
  obtain ⟨spelling,_,rfl,_⟩ := TeamSiteWitness.prefix_unique u left right run model halt terminal
  obtain rfl := StackOp.halt.inj (halt.symm.trans terminal)
  exact ⟨spelling,accepted,checked,sign⟩

/-- Every choice supply follows either a genuinely rejected physical row or an exact
native event sequence whose checked frame and sort tests determine its contribution. -/
def Context.coverage (fuel : ℕ) (envelope : List (TeamRAM.Event w) → ℕ) : Prop :=
  ∀ u : Supply,
    (∃ bs sg T, Prefix u bs ∧ X.Model bs sg False T) ∨
    (∃ es out, Prefix u (chunkBits es) ∧
      EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out ∧
      X.Model (chunkBits es) (chunkSign (some false) es)
        (X.guard out = true ∧ X.sorted es) (envelope es))

private theorem some_getD (s : Option Bool) (alive : s.isSome = true) : s = some (s.getD false) := by
  cases s <;> first | rfl | contradiction

private theorem terminal_certified {fuel : ℕ} {envelope : List (TeamRAM.Event w) → ℕ}
    (covers : X.coverage fuel envelope) {bits : List Bool} {t q bank b}
    (run : StackRuns (replay (code P lib)) t (start,bits) (StackCompiler.labeledInput Layout.input X.raw) (q,[]) bank)
    (halt : code P lib q = .halt b) :
    (b = true → X.certified fuel bits (some (negative q))) ∧
      (∀ sg, Checked q sg → X.certified fuel bits sg) := by
  let u := extend bits
  have hpBits : Prefix u bits := prefix_extend _
  rcases covers u with ⟨bs,weight,T,hp,model⟩ | ⟨es,out,hp,cert,model⟩
  · obtain ⟨_,accept,check,_⟩ := compare X model hpBits hp run halt
    exact ⟨fun hb => ((accept.mp hb).1).elim,fun sg h => (((check sg).mp h).1).elim⟩
  · obtain ⟨eq,accept,check,sign⟩ := compare X model hpBits hp run halt
    constructor
    · intro hb
      obtain ⟨⟨guard,sorted⟩,alive⟩ := accept.mp hb
      refine ⟨es,out,cert,guard,sorted,eq,?_⟩
      rw [sign hb]
      exact some_getD _ alive
    · intro sg h
      obtain ⟨⟨guard,sorted⟩,hs⟩ := (check sg).mp h
      exact ⟨es,out,cert,guard,sorted,eq,hs.symm⟩

/-- Every native endpoint replays on the same input within its event-specific
cost. The finite branch string and native signed weight are preserved. -/
def Context.forwardModels (fuel : ℕ) (envelope : List (TeamRAM.Event w) → ℕ) : Prop :=
  ∀ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out →
    X.Model (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es) (envelope es)

/-- A uniform processor clock covers every proposed endpoint's measured cost. -/
def Context.coversClock (fuel T : ℕ) (envelope : List (TeamRAM.Event w) → ℕ) : Prop :=
  ∀ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out → envelope es ≤ T

/-- The unmasked terminal dictionary contains exactly the certified native rows,
including valid paths of zero weight. -/
theorem Context.checked_iff_of_models {fuel clock : ℕ} {envelope : List (TeamRAM.Event w) → ℕ}
    (forward : X.forwardModels fuel envelope) (covers : X.coverage fuel envelope)
    (time : X.coversClock fuel clock envelope) (bits : List Bool) (sg : Option Bool) :
    X.checkedRun clock bits sg ↔ X.certified fuel bits sg := by
  constructor
  · rintro ⟨t,_,q,b,run,hq⟩
    exact (terminal_certified X covers run (checked_halt hq).1).2 sg hq
  · rintro ⟨es,out,cert,frame,sort,rfl,rfl⟩
    obtain ⟨t,ht,q,b,_,run,_,_,check,_⟩ := forward es out cert
    exact ⟨t,ht.trans_le (time es out cert),q,b,run,(check _).mpr ⟨⟨frame,sort⟩,rfl⟩⟩

/-- An actual accepting leaf has the certified event spelling and its exact
positive or negative sign. The proof compares the terminal of the full physical
processor with the native row on an extension of that same choice string. -/
theorem Context.leaf_iff_of_models {fuel clock : ℕ} {envelope : List (TeamRAM.Event w) → ℕ}
    (forward : X.forwardModels fuel envelope) (covers : X.coverage fuel envelope)
    (time : X.coversClock fuel clock envelope) (bits : List Bool) (z : Bool) :
    (bits,z) ∈ leaves (code P lib) negative clock start (StackCompiler.labeledInput Layout.input X.raw) ↔
      X.certified fuel bits (some z) := by
  rw [mem_leaves_iff]
  constructor
  · rintro ⟨t,_,q,b,run,halt,sg⟩
    exact sg ▸ (terminal_certified X covers run halt).1 rfl
  · rintro ⟨es,out,cert,frame,sort,rfl,hs⟩
    obtain ⟨t,ht,q,b,ok,run,halt,valid,_,sign⟩ := forward es out cert
    have yes := valid.mpr ⟨⟨frame,sort⟩,hs ▸ rfl⟩
    exact ⟨t,ht.trans_le (time es out cert),q,b,run,yes ▸ halt,(sign yes).trans (by rw [hs]; rfl)⟩

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteTraversalSort
section


/-! # Local sorter checks and the unique decoded history of a team

A real processor's post-pass inspects its own row and possibly one empty padded
row. Its local input therefore gives exactly the verdict computed with the entire
array once the decoded predecessor timestamp is known. On a fixed link assignment
the complete physical branch spelling determines all the semantic rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteTraversal

open VPVNP RAMTape TeamTapeHandoff TeamContraction.Wires TeamSiteConsistency TeamTapeSorting
open TeamSite TeamTapeInputRoute.Verify TeamEventRecords
open BurstRAM (Word)
open RAMSerialization (WordRecord)
open TeamRAM (Event)

variable {w r k e d W p pub a m g : ℕ} {Q Γ : Type}

private theorem valid_same (hw : 2 ≤ W) (hc : 2^d*2^e < 2^W) (f : Fields d e W)
    (v : Word d) (xs ys : Word d → List (WordRecord W)) (eq : xs v = ys v) :
    valid hw hc f (rowInput e xs) v ↔ valid hw hc f (rowInput e ys) v := by
  have blocks : RAMSort.block (2+e) v.val (wire (rowInput e xs)) =
      RAMSort.block (2+e) v.val (wire (rowInput e ys)) := by
    funext i
    simp [RAMSort.block, wire, rowInput, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt i.isLt,
      Nat.mul_comm v.val, Nat.mod_eq_of_lt i.isLt, v.isLt,eq]
  simp only [valid,blocks]

/-- The actual sort predicate evaluated on the real row data and the empty secondary
row, before any data at other sites is known. -/
def sorted (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1))
    (input : Fin r → List Bool) (links : Edge r k w e (w+1) → Bool) (j : Fin r) (f : Frame w k) (es : List (Event w)) : Prop :=
  let slots := TeamTapeInputEmit.records (w+1) (TeamTapeInputEmit.rowStart input j) (input j) ++
    TeamEventRecords.historySlots (f.elapsed.val+1) es
  let rows := fun v => if v = primary j then slots else []
  ownerValid hw hc (edgeEquiv links).2 (rowInput e rows) (primary j) (secondary j)

/-- The local memory post-pass and the complete physical sorting array agree exactly
on this owner's data. The time equality follows by counting charges along the shared
predecessor frames. -/
theorem sorted_iff_global (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1))
    (input : Fin r → List Bool) (links : Edge r k w e (w+1) → Bool) (blocks : Fin r → List (Event w))
    (j : Fin r) (f : Frame w k) (elapsed : f.elapsed.val+1 = 1+blockOffset blocks j) :
    sorted hw hc input links j f (blocks j) ↔
      ownerValid hw hc (edgeEquiv links).2 (array e input blocks) (primary j) (secondary j) := by
  let slots := TeamTapeInputEmit.records (w+1) (TeamTapeInputEmit.rowStart input j) (input j) ++
    TeamEventRecords.historySlots (f.elapsed.val+1) (blocks j)
  let xs (v : Word (Nat.clog 2 r)) := if v = primary j then slots else []
  let ys := padRows (realRows input blocks)
  have main : xs (primary j) = ys (primary j) := by
    simp [xs,slots,ys,padRows,realRows,primary,elapsed]
  have other (u : Word (Nat.clog 2 r)) (hu : secondary j = some u) : xs u = ys u := by
    unfold secondary at hu
    split at hu <;> try contradiction
    cases hu
    have notReal : ¬ j.val+r < r := by omega
    have neq : (⟨j.val+r,by assumption⟩ : Word (Nat.clog 2 r)) ≠ primary j := by
      intro h
      have hh := congrArg Fin.val h
      change j.val+r = j.val at hh
      have := j.isLt
      omega
    simp [xs,ys,padRows,notReal,neq]
  change (valid hw hc _ (rowInput e xs) _ ∧ ∀ u, secondary j = some u → valid hw hc _ (rowInput e xs) u) ↔
    valid hw hc _ (rowInput e ys) _ ∧ ∀ u, secondary j = some u → valid hw hc _ (rowInput e ys) u
  apply and_congr (valid_same hw hc _ _ _ _ main)
  exact forall_congr' fun u => imp_congr_right fun hu => valid_same hw hc _ _ _ _ (other u hu)

/-- Two fully checked histories with the same raw interior assignment and the same
physical choice spelling coincide. The argument uses the unique incoming frame at
each receiver and the actual native decoder for every local block. -/
theorem histories_unique_fuel (cfg : Setup r w p k pub a e) (lib : Fin a → Macro Q Γ m g)
    (fuel : ℕ) (hlib : cfg.lib = TeamSiteEvents.macros lib fuel) (bound : max 1 (fuel-1) ≤ cfg.privateClock)
    (x y : cfg.Histories) (links : x.val.links = y.val.links)
    (bits : ∀ j, chunkBits (x.val.blocks j) = chunkBits (y.val.blocks j)) : x = y := by
  have hx := (cfg.endpointChecks_iff_fuel x.val lib fuel hlib bound).mpr x.property
  have hy := (cfg.endpointChecks_iff_fuel y.val lib fuel hlib bound).mpr y.property
  have incoming := same_inputs hx.2.2.1 (raw := (edgeEquiv x.val.links).1) (links ▸ hy.2.2.1)
  have eq (j : Fin r) : x.val.blocks j = y.val.blocks j ∧ x.val.frames j = y.val.frames j := by
    have left := hx.1 j
    have right := hy.1 j
    rw [← incoming] at right
    apply EndpointRow.determined cfg.program cfg.pub lib fuel cfg.block cfg.limit cfg.cap cfg.pcs _
      (bits := bits j)
    · simpa only [← hlib] using left
    · simpa only [← hlib] using right
  apply Subtype.ext
  obtain ⟨⟨xb,xf,xl⟩,xvalid⟩ := x
  obtain ⟨⟨yb,yf,yl⟩,yvalid⟩ := y
  exact (congrArg₂ (fun u v => RawHistory.mk u v xl) (funext fun j => (eq j).1) (funext fun j => (eq j).2)).trans
    (congrArg (RawHistory.mk yb yf) links)

/-- The same uniqueness at a native evaluator clock equal to the declared choice bound. -/
theorem histories_unique (cfg : Setup r w p k pub a e) (lib : Fin a → Macro Q Γ m g)
    (hlib : cfg.lib = TeamSiteEvents.macros lib cfg.privateClock) (fuel : 0 < cfg.privateClock)
    (x y : cfg.Histories) (links : x.val.links = y.val.links)
    (bits : ∀ j, chunkBits (x.val.blocks j) = chunkBits (y.val.blocks j)) : x = y :=
  histories_unique_fuel cfg lib cfg.privateClock hlib (by omega) x y links bits

end TeamSiteTraversal

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteProcessorRowSupply
section


/-! # Complete physical processor models for all branch supplies

Every infinite supply determines a finite physical prefix. It either rejects before
reaching a consistent typed block, or is the exact bit spelling of a genuine native
row. Its outgoing frame and physical sorter still test their arbitrary proposed bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment Layout TeamTapeHandoff TeamLocalClock
open TeamSiteChoices TeamSiteEvents SupplyRun RAMTape.PublicExprMachine

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

private theorem model_cast {bits sg pass pass' T T'} (h : X.Model bits sg pass T)
    (he : pass ↔ pass') (ht : T ≤ T') : X.Model bits sg pass' T' := by
  have h' := propext he
  subst pass'
  obtain ⟨t,time,q,out,b,rest⟩ := h
  exact ⟨t,time.trans_le ht,q,out,b,rest⟩

/-- A genuine typed endpoint row has the full physical model, whether live or propagated. -/
theorem Context.forward (fuel : ℕ) (es : List (TeamRAM.Event w)) (out : Frame w r)
    (cert : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out) :
    X.Model (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es)
      (X.cost (nativeCost w m g fuel es) es) := by
  cases hf : X.frame with
  | live pc regs elapsed => exact X.forward_live fuel pc elapsed regs hf cert
  | accepted elapsed =>
    rw [hf] at cert
    obtain ⟨rfl,safe,rfl⟩ := cert
    apply model_cast X (X.halted_model elapsed hf)
    · cases h : X.last <;> simp [Endpoint.haltValid,Context.guard,h,safe,Frame.halted]
    · unfold Context.cost Budget.endpoint; omega

/-- One of the two genuine alternatives for a physical branch supply. -/
def Context.Supplied (fuel : ℕ) (u : Supply) : Prop :=
  (∃ bits sg clock, Prefix u bits ∧ X.Model bits sg False clock) ∨
  ∃ es out, Prefix u (chunkBits es) ∧ EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out ∧
    X.Model (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es)
      (X.cost (nativeCost w m g fuel es) es)

private theorem invalid (bits : List Bool) (q : Endpoint.Label P Q m g) {t out}
    (hr : StackRuns (replay (Endpoint.code P lib)) t (.startup X.last (Startup.entry p r),bits)
      (X.base ∘ endpoint) (q,[]) out)
    (bad : Endpoint.code P lib q = .halt false) (away : ∀ sg, q ≠ .done sg) :
    X.Model bits none False (X.preludeTicks+t+1) := by
  have pre := replay_segment X.prelude bits
  have endRun := endpoint_replay P lib hr X.base rfl
  have eq : code P lib (.block q) = .halt false := by
    cases q with
    | done sg => exact (away sg rfl).elim
    | _ => simp only [code,bad,StackOp.rename]
  exact ⟨_,by omega,_,_,false,pre.trans endRun,eq,by simp,fun z => by simp [Checked],by simp⟩

private theorem invalidStartup (fuel : ℕ) (u : Supply) (bad : Startup.result p X.frame X.limit = .reject) :
    X.Supplied fuel u := by
  obtain ⟨t,_,pre⟩ := Endpoint.predecessor_run P lib X.last X.fits X.pub X.frame X.block X.limit X.cap
    [] [] (X.base ∘ endpoint) (by simpa only [List.append_nil,Function.comp_assoc] using X.startup)
  rw [bad] at pre
  exact Or.inl ⟨[],none,_,prefix_nil _,invalid X [] .invalid pre rfl (by simp)⟩

private theorem suppliedLive (fuel : ℕ) (bound : ∀ j vs, vs.length ≤ X.cap.val →
    (lib j).bounded fuel (vs : List (Word w))) (u : Supply)
    (s : TeamOpcode.State w p r) (elapsed : Word w)
    (frame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit) :
    X.Supplied fuel u := by
  let c := X.window elapsed
  let base := X.loopBank s elapsed
  have safety := X.windowSafe elapsed safe
  obtain ⟨es,z,fin,v,h⟩ := exists_run P X.pub lib fuel s c u safety bound
  have ch := h.chunk
  have stopped := h.stopped
  have pre := h.prefix
  have finish (out : Frame w r) (cert : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out) :
      X.Supplied fuel u := Or.inr ⟨es,out,pre,cert,X.forward fuel es out cert⟩
  cases v with
  | accepted =>
    have guard : exit P X.pub z fin = .accepted := by cases stopped; assumption
    have hb := noncallback_bank P X.pub z fin (fun _ => by simp [guard])
    apply finish (.accepted fin.elapsed)
    rw [frame]
    exact ⟨safe,s.pc,z,fin,rfl,ch,Or.inl ⟨Prod.ext guard hb,rfl⟩⟩
  | handoff =>
    have guard : exit P X.pub z fin = .handoff z.pc := by cases stopped; assumption
    have hb := noncallback_bank P X.pub z fin (fun _ => by simp [guard])
    apply finish (.live (packed w z.pc.val) z.reg fin.elapsed)
    rw [frame]
    exact ⟨safe,s.pc,z,fin,rfl,ch,Or.inr ⟨Prod.ext guard hb,rfl⟩⟩
  | reject =>
    obtain ⟨t,q,b,_,run,bad,_⟩ := h.replay P X.pub lib fuel (some false) X.initial base []
      safety (X.loopBank_clock ..) (X.loopBank_work ..) X.space
    rw [List.append_nil] at run
    obtain ⟨time,_,z',out,hend,halt,away,_⟩ := Endpoint.live_reject P lib X.last X.fits X.pub s
      X.block X.limit elapsed X.cap safe [] (chunkBits es) [] (X.base ∘ endpoint)
      (by simpa only [List.append_nil,Function.comp_assoc,frame] using X.startup) t q b run bad.1 bad.2
    exact Or.inl ⟨chunkBits es,none,_,pre,invalid X _ z' hend halt away⟩

/-- Complete supply interpretation for arbitrary typed predecessor frames, including
word-PC values outside the fixed instruction table and already halted predecessors. -/
theorem Context.supply (fuel : ℕ) (bound : ∀ j vs, vs.length ≤ X.cap.val →
    (lib j).bounded fuel (vs : List (Word w))) (u : Supply) : X.Supplied fuel u := by
  by_cases safe : X.frame.elapsed ≤ X.limit
  · cases hf : X.frame with
    | live word regs elapsed =>
      have ok : elapsed ≤ X.limit := by simpa only [hf,Frame.elapsed] using safe
      by_cases valid : word.val < p
      · let pc : Fin p := ⟨word.val,valid⟩
        have eq : packed w pc.val = word := Fin.ext (packed_val word.isLt)
        exact suppliedLive X fuel bound u ⟨pc,regs⟩ elapsed (by simpa only [eq] using hf) ok
      · apply invalidStartup X fuel u
        simp [Startup.result,hf,Frame.elapsed,ok,(TeamLocalClockPC.lookup_reject_iff ..).mpr (Nat.le_of_not_gt valid)]
    | accepted elapsed =>
      have ok : elapsed ≤ X.limit := by simpa only [hf,Frame.elapsed] using safe
      have cert : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame [] (.accepted elapsed) := by
        rw [hf]; exact ⟨rfl,ok,rfl⟩
      exact Or.inr ⟨[],.accepted elapsed,prefix_nil _,cert,X.forward fuel [] _ cert⟩
  · apply invalidStartup X fuel u
    simp [Startup.result,safe]

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0262x12
section


-- SOURCE OAI.Computability.BorderVNP.TeamContractionSiteEquiv
section
/-! # Signed reindexing from actual finite site leaves to checked native executions

The branch scripts, raw links and accumulator signs determine the finite-site witness.
When the endpoint replay produces a unique checked history for those spellings, this
identification composes with the native RAM history equivalence, preserving signs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency TeamContraction.Wires TeamSite TeamSiteEvents
open scoped BigOperators Classical

variable {R teams t d link inner n p regs pub a e w m g : ℕ} {Q Γ : Type}
variable {M : Setup teams w p regs pub a e} {lib : Fin a → Macro Q Γ m g}
variable {G : Wiring R teams t d link inner n (Edge teams regs w e (w+1))}
variable {pin : Fin d → Bool} {ext : Exterior R teams link → Bool} {team : Fin (R+1)}

/-- The verified physical parsing and the checked row reconstruction supply these two
directions. Their common relation contains the exact machine input bits and sign, so
finite terminal paths are never counted by a guessed multiplicity. -/
structure SpellingBijection (M : Setup teams w p regs pub a e) (G : Wiring R teams t d link inner n (Edge teams regs w e (w+1)))
    (lib : Fin a → Macro Q Γ m g) (pin : Fin d → Bool) (ext : Exterior R teams link → Bool) (team : Fin (R+1)) : Prop where
  /-- Each actual collection of successful processor scripts recovers one native history. -/
  sound : ∀ s : SiteWitness G M.program lib pin ext team, ∃! z : M.Histories, Spells z.val s
  /-- Each nonzero history runs its exact script successfully on every real processor. -/
  complete : ∀ z : M.NonzeroHistories, ∃ s : SiteWitness G M.program lib pin ext team, Spells z.val.val s

variable (b : SpellingBijection M G lib pin ext team)

/-- The explicit bijection from physical finite scripts and shared bits to nonzero
checked histories. It retains the original links, private choices and endpoint sign. -/
noncomputable def SpellingBijection.rawEquiv : SiteWitness G M.program lib pin ext team ≃ M.NonzeroHistories where
  toFun s := ⟨(b.sound s).choose, ((b.sound s).choose_spec.1.weight ▸ siteWeight_ne_zero s)⟩
  invFun z := (b.complete z).choose
  left_inv s := (b.complete _).choose_spec.physical_unique (b.sound s).choose_spec.1
  right_inv z := Subtype.ext (((b.sound _).choose_spec.2 _ (b.complete z).choose_spec).symm)

/-- Every bit and sign agree pointwise under the physical-to-raw identification. -/
theorem SpellingBijection.spells_equiv (s : SiteWitness G M.program lib pin ext team) :
    Spells (b.rawEquiv s).val.val s := (b.sound s).choose_spec.1

/-- Physical accepted witnesses correspond to genuine nonzero RAM paths on the entire
shared mutable memory, with their complete native tapes and original word bounds. -/
noncomputable def SpellingBijection.nativeEquiv :
    SiteWitness G M.program lib pin ext team ≃ NonzeroPath M.machine M.limit.val M.cap.val M.privateClock :=
  b.rawEquiv.trans M.nonzeroEquiv

/-- Physical terminal weights agree pointwise with the product of signs on actual RAM instructions. -/
theorem SpellingBijection.native_weight (s : SiteWitness G M.program lib pin ext team) :
    siteWeight s = pathWeight (b.nativeEquiv s).val.val :=
  (b.spells_equiv s).weight.trans (M.rawEquivNative_weight (b.rawEquiv s).val)

include b in
/-- Reindexing the actual finite integer sum along the proved path equivalence preserves
the full native signed RAM value, including the harmless zero contributions. -/
theorem SpellingBijection.sum_eq_native :
    (∑ s : SiteWitness G M.program lib pin ext team, siteWeight s) =
      nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  let := Fintype.ofFinite (NativePath M.machine M.limit.val M.cap.val M.privateClock)
  rw [nativeValue_nonzero]
  apply Finset.sum_equiv b.nativeEquiv (by simp)
  intro s _
  exact b.native_weight s

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamContractionPhysical
section
/-! # From the actual row replay dictionary to the whole signed team

The real register wires are traversed in processor order. Their typed states fix the
timestamps used by each local emitted sorting row. All the validated rows together
recover a unique native execution on the original shared memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency TeamContraction.Wires TeamSite TeamSiteEvents TeamTapeHandoff TeamSiteTraversal
open scoped Classical

variable {R teams t d link inner n p regs pub a e w m g : ℕ} {Q Γ : Type}
variable (M : Setup teams w p regs pub a e) (G : Wiring R teams t d link inner n (Edge teams regs w e (w+1)))
    (lib : Fin a → Macro Q Γ m g) (pin : Fin d → Bool) (ext : Exterior R teams link → Bool) (team : Fin (R+1))

/-- The single-site dictionary on the true physical assignment. It is tested only for
a canonical predecessor already present on the incident wires, exactly as at startup. -/
def RowDictionary : Prop :=
  ∀ links j incoming, Reads (edgeEquiv links).1 M.first j incoming → ∀ (bits : List Bool) (neg : Bool),
    (bits,neg) ∈ physicalLeaves G Layout.input (Processor.code M.program lib) Processor.negative Processor.start
      36 pin ext links team j ↔
    ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap incoming es out ∧
      Writes (edgeEquiv links).1 j out ∧ sorted M.width M.sorter M.input links j incoming es ∧
      bits = chunkBits es ∧ chunkSign (some false) es = some neg

theorem elapsed {blocks : Fin teams → List (TeamRAM.Event w)} {outs : Fin teams → Frame w regs}
    (row : ∀ j, EndpointRow M.program M.pub M.lib M.block M.limit M.cap (predecessor M.first outs j) (blocks j) (outs j))
    (j : Fin teams) : (predecessor M.first outs j).elapsed.val+1 = 1+blockOffset blocks j := by
  have rows := (endpointRows_iff_pointwise ..).mpr row
  have eq := rows.predecessor_elapsed j
  change (predecessor M.first outs j).elapsed.val = 0+blockOffset blocks j at eq
  omega

variable {M G lib pin ext team}

/-- Recover a complete checked history from any collection of actual local leaves on
one shared assignment. Replaying the exact finite branch bits makes this history unique. -/
theorem RowDictionary.history (localLaw : RowDictionary M G lib pin ext team)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (clock : max 1 (fuel-1) ≤ M.privateClock)
    (s : SiteWitness G M.program lib pin ext team) : ∃! z : M.Histories, Spells z.val s := by
  let R' (j : Fin teams) (f : Frame w regs) (es : List (TeamRAM.Event w)) (out : Frame w regs) :=
    EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
    sorted M.width M.sorter M.input s.1 j f es ∧ chunkBits es = (s.2 j).val.1 ∧
      chunkSign (some false) es = some (s.2 j).val.2
  have find (j : Fin teams) (f : Frame w regs) (input : Reads (edgeEquiv s.1).1 M.first j f) :
      ∃ es out, R' j f es out ∧ Writes (edgeEquiv s.1).1 j out := by
    obtain ⟨es,out,row,guard,sort,bs,sign⟩ :=
      (localLaw s.1 j f input (s.2 j).val.1 (s.2 j).val.2).mp (s.2 j).property
    exact ⟨es,out,⟨row,sort,bs.symm,sign⟩,guard⟩
  obtain ⟨bs,input,out,frames,rows,last⟩ := collect (edgeEquiv s.1).1 M.first R' find
  obtain rfl : input = predecessor M.first out := (frameChecks_iff.mp frames).2
  let z : RawHistory teams regs w e := ⟨bs,out,s.1⟩
  have checks : M.EndpointChecks z := by
    refine ⟨fun j => (rows j).1,last,frames,?_⟩
    intro j
    exact (sorted_iff_global M.width M.sorter M.input s.1 bs j (predecessor M.first out j)
      (elapsed M (fun j => (rows j).1) j)).mp (rows j).2.1
  let hist : M.Histories := ⟨z,(M.endpointChecks_iff_fuel z lib fuel hlib clock).mp checks⟩
  have spelled : Spells hist.val s := ⟨rfl,fun j => (rows j).2.2.1,fun j => (rows j).2.2.2⟩
  refine ⟨hist,spelled,?_⟩
  intro other hother
  exact histories_unique_fuel M lib fuel hlib clock other hist (hother.links.symm.trans spelled.links)
    (fun j => (hother.bits j).trans (spelled.bits j).symm)

/-- Conversely, each nonzero genuine checked history contributes its prescribed raw
links, sign and script to the actual leaf set on every real processor. -/
theorem RowDictionary.witness (localLaw : RowDictionary M G lib pin ext team)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (clock : max 1 (fuel-1) ≤ M.privateClock)
    (z : M.NonzeroHistories) : ∃ s : SiteWitness G M.program lib pin ext team, Spells z.val.val s := by
  apply (spells_exists_iff z.val.val z.property).mpr
  have checks := (M.endpointChecks_iff_fuel z.val.val lib fuel hlib clock).mpr z.val.property
  obtain ⟨rows,last,frames,owners⟩ := checks
  intro j
  let f := predecessor M.first z.val.val.frames j
  have both := frame_conditions (edgeEquiv z.val.val.links).1 M.first _ _ frames last j
  apply (localLaw _ j f both.1 ..).mpr
  refine ⟨_,_,rows j,both.2,(sorted_iff_global M.width M.sorter M.input _ _ j f (elapsed M rows j)).mpr (owners j),rfl,?_⟩
  have good := (rawWeight_ne_zero_iff z.val.val).mp z.property j
  cases eq : chunkSign (some false) (z.val.val.blocks j) with
  | none => simp [eq] at good
  | some b => rfl

/-- The actual local replay dictionary suffices for the global signed identification.
The native shared-memory execution, scheduler and link uniqueness all follow from
the physical endpoint, frame and sorter checks. -/
theorem RowDictionary.bijection (localLaw : RowDictionary M G lib pin ext team)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (clock : max 1 (fuel-1) ≤ M.privateClock) :
    SpellingBijection M G lib pin ext team :=
  ⟨localLaw.history fuel hlib clock,localLaw.witness fuel hlib clock⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteProcessorRowIff
section


/-! # Native certificates for the complete signed physical processor

At a clock covering the measured row costs, an actual accepting leaf has exactly the
native bit spelling and weight. The unmasked physical consistency check also certifies
zero-weight native paths, after validating every proposed handoff and sorting bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape TeamSiteEvents TeamContraction.Replay

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Every accepting leaf of the signed raw input is exactly a native guarded row
with the supplied incident frame, consistent memory records and the same sign. -/
theorem Context.row_iff (fuel clock : ℕ)
    (bound : ∀ j vs, vs.length ≤ X.cap.val → (lib j).bounded fuel (vs : List (Word w)))
    (time : ∀ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out →
      X.cost (nativeCost w m g fuel es) es ≤ clock) (bits : List Bool) (negativeBit : Bool) :
    (bits,negativeBit) ∈ leaves (code P lib) negative clock start (StackCompiler.labeledInput Layout.input X.raw) ↔
      X.certified fuel bits (some negativeBit) :=
  X.leaf_iff_of_models (envelope := fun es => X.cost (nativeCost w m g fuel es) es) (X.forward fuel)
    (X.supply fuel bound) time bits negativeBit

/-- The terminal consistency witness includes paths whose private sign is zero.
It always reaches the actual unmasked successful sorter row. -/
theorem Context.checked_row_iff (fuel clock : ℕ)
    (bound : ∀ j vs, vs.length ≤ X.cap.val → (lib j).bounded fuel (vs : List (Word w)))
    (time : ∀ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out →
      X.cost (nativeCost w m g fuel es) es ≤ clock) (bits : List Bool) (sg : Option Bool) :
    X.checkedRun clock bits sg ↔ X.certified fuel bits sg :=
  X.checked_iff_of_models (envelope := fun es => X.cost (nativeCost w m g fuel es) es) (X.forward fuel)
    (X.supply fuel bound) time bits sg

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0279x8
section


-- SOURCE OAI.Computability.BorderVNP.TeamContractionAllPaths
section
/-! # The unique physical extension of every native team path

The signed sum only observes nonzero accepting leaves. The processor also has
an unmasked memory-check verdict before it reports its path contribution. Using
that verdict includes valid paths whose private factors multiply to zero. The
bijection below retains all physical link bits, all exact local choices and all
three possible local weights.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSite TeamSiteEvents TeamSiteConsistency TeamSiteTraversal TeamContraction.Wires
open TeamPrivateFragment TeamTapeHandoff

variable {R r t d link inner n p regs k a e w m g : ℕ} {Q Γ : Type}

/-- One concrete team assignment, with the exact choices and path factor at each site. -/
structure LocalScripts (r : ℕ) (E : Type*) where
  /-- Physically shared interior bits. -/
  links : E → Bool
  /-- Ordered native and probe choices at each site. -/
  bits : Fin r → List Bool
  /-- Signed local contribution; `none` is an absorbed zero. -/
  sign : Fin r → Option Bool

variable (M : Setup r w p regs k a e) (G : Wiring R r t d link inner n (Edge r regs w e (w+1)))
    (lib : Fin a → Macro Q Γ m g) (pin : Fin d → Bool) (team : Fin (R+1))

/-- The physical run reaches the successful unmasked sorting terminal of the full
processor code, with no surplus binary choices. Its local coefficient can be zero. -/
def checkedSite (ext : Exterior R r link → Bool) (int : Edge r regs w e (w+1) → Bool)
    (j : Fin r) (bits : List Bool) (sign : Option Bool) : Prop :=
  ∃ h < n^36, ∃ q b, StackRuns (replay (Processor.code M.program lib)) h (Processor.start,bits)
    (StackCompiler.labeledInput Layout.input (G.input pin ext int team j)) (q,[]) b ∧ Processor.Row.Checked q sign

/-- A legitimate distributed path tests its physical output frame and all memory
messages, including after a zero private weight. -/
def FullyChecked (ext : Exterior R r link → Bool) (s : LocalScripts r (Edge r regs w e (w+1))) : Prop :=
  ∀ j, checkedSite M G lib pin team ext s.links j (s.bits j) (s.sign j)

/-- Dictionary for the unmasked physical verdict on every supplied canonical predecessor. -/
def CheckedDictionary (ext : Exterior R r link → Bool) : Prop :=
  ∀ int j f, Reads (edgeEquiv int).1 M.first j f → ∀ bits sign,
    checkedSite M G lib pin team ext int j bits sign ↔
      ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
        Writes (edgeEquiv int).1 j out ∧ sorted M.width M.sorter M.input int j f es ∧
        bits = chunkBits es ∧ chunkSign (some false) es = sign

/-- Complete physical spelling determined by the native history. -/
def scripts (z : RawHistory r regs w e) : LocalScripts r (Edge r regs w e (w+1)) :=
  ⟨z.links,fun j => chunkBits (z.blocks j),fun j => chunkSign (some false) (z.blocks j)⟩

private theorem history_elapsed (z : RawHistory r regs w e)
    (rows : ∀ j, EndpointRow M.program M.pub M.lib M.block M.limit M.cap
      (predecessor M.first z.frames j) (z.blocks j) (z.frames j)) (j : Fin r) :
    (predecessor M.first z.frames j).elapsed.val+1 = 1+blockOffset z.blocks j := by
  have hh := ((endpointRows_iff_pointwise ..).mpr rows).predecessor_elapsed j
  change _ = 0+blockOffset z.blocks j at hh
  omega

variable {M G lib pin team}
variable {extBits : Exterior R r link → Bool}

/-- Physical validity of a complete tuple is equivalent to being the exact spelling
of a native-equivalent history. The implication from a physical witness traverses
the real register wires from the public first frame. -/
theorem CheckedDictionary.checked_iff (dict : CheckedDictionary M G lib pin team extBits) (fuel : ℕ)
    (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock)
    (s : LocalScripts r (Edge r regs w e (w+1))) :
    FullyChecked M G lib pin team extBits s ↔ ∃ z : M.Histories, scripts z.val = s := by
  constructor
  · intro checked
    let row (j : Fin r) (f : Frame w regs) (es : List (TeamRAM.Event w)) (out : Frame w regs) :=
      EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
        sorted M.width M.sorter M.input s.links j f es ∧ s.bits j = chunkBits es ∧
        chunkSign (some false) es = s.sign j
    have found (j : Fin r) (f : Frame w regs) (input : Reads (edgeEquiv s.links).1 M.first j f) :
        ∃ es out, row j f es out ∧ Writes (edgeEquiv s.links).1 j out := by
      obtain ⟨es,out,h,frame,sort,bits,sign⟩ := (dict _ _ _ input ..).mp (checked j)
      exact ⟨es,out,⟨h,sort,bits,sign⟩,frame⟩
    obtain ⟨bs,ins,outs,frames,rows,last⟩ := collect _ _ row found
    obtain rfl : ins = predecessor M.first outs := (frameChecks_iff.mp frames).2
    let z : RawHistory r regs w e := ⟨bs,outs,s.links⟩
    have valid : M.EndpointChecks z := by
      refine ⟨fun j => (rows j).1,last,frames,?_⟩
      intro j
      apply (sorted_iff_global M.width M.sorter M.input s.links bs j _
        (history_elapsed M z (fun i => (rows i).1) j)).mp (rows j).2.1
    refine ⟨⟨z,(M.endpointChecks_iff_fuel z lib fuel hlib bound).mp valid⟩,?_⟩
    rcases s with ⟨links,bits,sign⟩
    exact congrArg₂ (LocalScripts.mk links) (funext fun j => (rows j).2.2.1.symm) (funext fun j => (rows j).2.2.2)
  · rintro ⟨z,rfl⟩ j
    have valid := (M.endpointChecks_iff_fuel z.val lib fuel hlib bound).mpr z.property
    obtain ⟨rows,last,frames,owners⟩ := valid
    let f := predecessor M.first z.val.frames j
    have frame := frame_conditions _ _ _ _ frames last j
    apply (dict z.val.links j f frame.1 ..).mpr
    exact ⟨z.val.blocks j,z.val.frames j,rows j,frame.2,
      (sorted_iff_global M.width M.sorter M.input z.val.links z.val.blocks j f (history_elapsed M z.val rows j)).mpr (owners j),
      rfl,rfl⟩

/-- The exact assignment and finite choice spelling form a bijection between checked
physical scripts and the semantic histories with canonical frame and sorting fields. -/
noncomputable def CheckedDictionary.scriptEquiv (dict : CheckedDictionary M G lib pin team extBits)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock) :
    M.Histories ≃ {s // FullyChecked M G lib pin team extBits s} := by
  let embed (z : M.Histories) : {s // FullyChecked M G lib pin team extBits s} :=
    ⟨scripts z.val,(dict.checked_iff fuel hlib bound _).mpr ⟨z,rfl⟩⟩
  apply Equiv.ofBijective embed
  constructor
  · intro x y he
    have same : scripts x.val = scripts y.val := congrArg Subtype.val he
    exact histories_unique_fuel M lib fuel hlib bound x y (congrArg LocalScripts.links same)
      (congrFun (congrArg LocalScripts.bits same))
  · intro s
    obtain ⟨z,h⟩ := (dict.checked_iff fuel hlib bound s.val).mp s.property
    exact ⟨z,Subtype.ext h⟩

/-- The native path has precisely one complete physically checked extension, even
when one of its local subroutines returns zero. -/
noncomputable def CheckedDictionary.physicalEquiv (dict : CheckedDictionary M G lib pin team extBits)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock) :
    {s // FullyChecked M G lib pin team extBits s} ≃ M.Paths :=
  (dict.scriptEquiv fuel hlib bound).symm.trans M.rawEquivNative

/-- The actual coefficient contributed by the local halts. -/
def LocalScripts.weight {E : Type*} (s : LocalScripts r E) : ℤ :=
  ∏ j, (TeamPrivateCall.sign (s.sign j)).value

/-- Every factor in the product of the physical site weights agrees with the native
execution, including an absorbed zero. -/
theorem CheckedDictionary.physicalEquiv_weight (dict : CheckedDictionary M G lib pin team extBits)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock)
    (s : {s // FullyChecked M G lib pin team extBits s}) :
    s.val.weight = pathWeight ((dict.physicalEquiv fuel hlib bound) s).val := by
  obtain ⟨z,rfl⟩ := (dict.scriptEquiv fuel hlib bound).surjective s
  simp only [physicalEquiv,Equiv.trans_apply,Equiv.symm_apply_apply]
  change (scripts z.val).weight = _
  exact (rawWeight_prod z.val).symm.trans (M.rawEquivNative_weight z)

/-- Pathwise uniqueness and equality of the native and physical weights, independently
of whether that weight survives the signed sum. -/
theorem CheckedDictionary.existsUnique_extension (dict : CheckedDictionary M G lib pin team extBits)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock)
    (p : M.Paths) :
    ∃! s : {s // FullyChecked M G lib pin team extBits s},
      (dict.physicalEquiv fuel hlib bound) s = p ∧ s.val.weight = pathWeight p.val := by
  let E := dict.physicalEquiv fuel hlib bound
  refine ⟨E.symm p,⟨E.apply_symm_apply p,?_⟩,fun s h => E.injective (h.1.trans (E.apply_symm_apply p).symm)⟩
  have eq := dict.physicalEquiv_weight fuel hlib bound (E.symm p)
  rw [show (dict.physicalEquiv fuel hlib bound) (E.symm p) = p from E.apply_symm_apply p] at eq
  exact eq

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentBucketHeader
section
/-! # Loading the true fragment table bases from the extended evaluator controller -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM


/-- The dynamic occupied row count is read after the sparse fragment emitter. The
other five words are the bases and cell count published by geometry. -/
structure Layout.Header (l : Layout) (frame ctl : ℕ) (mem : ℕ → ℕ) : Prop where
  pointer : mem (frame+92) = ctl
  quads : mem (ctl+28) = l.quads
  rows : mem (ctl+29) = l.rows
  cells : mem (ctl+30) = l.cells
  pairs : mem (ctl+31) = l.pairs
  triples : mem (ctl+32) = l.triples
  cursors : mem (ctl+33) = l.cursors

/-- Dereference the actual frame and controller using native public-operand and
word-load instructions. No input register contents are required. -/
def setup : Code := .block [readFrame 27 62 63 92,Cube.SharedRows.indirect 2 28,Cube.SharedRows.indirect 3 29,
  Cube.SharedRows.indirect 4 30,Cube.SharedRows.indirect 5 31,Cube.SharedRows.indirect 6 32,Cube.SharedRows.indirect 7 33]

theorem setup_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (frame ctl : ℕ) (addr : readings pub 0 = frame)
    (header : l.Header frame ctl (readings m)) (fr : frame+92 < 2^w) (cr : ctl+33 < 2^w) :
    BoundedRun pub macros setup s m setup.slots (fun z => l.Ready z ∧ z.reg 0 = (s 0).val ∧ z.mem = readings m) := by
  obtain ⟨ptr,q,n,c,b,t,u⟩ := header
  have fs := readFrame_fixedSafe 27 92 (readings pub) (.ofWords s m) w (by rw [addr]; exact fr)
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,Cube.SharedRows.indirect,readFrame_fixedEval,NatState.ofWords,addr,ptr,addressOp,addressOpFits]
    exact ⟨fs,by omega⟩
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,readFrame_fixedEval,Cube.SharedRows.indirect_eval,
    NatState.ofWords,Layout.Ready,addr,ptr,q,n,c,b,t,u]
  rfl

end FragmentBucket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentBucketProgram
section
/-! # The actual linear-time stable bucket program on the sparse input fragment stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM


/-- The same fixed evaluator code reads the real controller, constructs its cell
headers and writes every occupied input interval exactly once. -/
def program : Code := setup.seq (prefixProgram.seq scatter)

/-- Native postcondition of the three passes on the initialized physical memory. -/
structure Result (l : Layout) (tag : Fin l.rows → Fin l.cells) (p : Fin l.rows → Fin 3 → ℕ)
    (before z : NatState) : Prop where
  ready : l.Ready z
  root : z.reg 0 = before.reg 0
  starts : ∀ c : Fin l.cells, z.mem (l.pairs+2*c.val) = start tag c.val
  counts : ∀ c : Fin l.cells, z.mem (l.pairs+2*c.val+1) = count tag c
  cursors : ∀ c : Fin l.cells, z.mem (l.cursors+c.val) = start tag c.val + count tag c
  fields : ∀ i : Fin l.rows, ∀ j : Fin 3, z.mem (l.triples+3*(dest tag i).val+j.val) = p i j
  other : ∀ a, Outside l.pairs (2*l.cells) a → Outside l.triples (3*l.rows) a →
    Outside l.cursors l.cells a → z.mem a = before.mem a

/-- Reading a cell's contiguous output slice yields exactly its original
subsequence of triples, in the order supplied by the native fragment emitter. -/
theorem Result.stable {l : Layout} {tag : Fin l.rows → Fin l.cells} {p : Fin l.rows → Fin 3 → ℕ} {before z}
    (h : Result l tag p before z) (c : Fin l.cells) :
    (List.finRange (count tag c)).map (fun k => fun j : Fin 3 =>
      z.mem (l.triples+3*(start tag c.val+k.val)+j.val)) =
        ((List.finRange l.rows).filter (fun i => tag i = c)).map p := by
  rw [← stable_cell tag p c]
  apply List.map_congr_left
  intro k _
  funext j
  have hr := h.fields ((dest tag).symm (cellPos tag c k)) j
  rwa [Equiv.apply_symm_apply,cellPos_val] at hr

private theorem prefixInput {l : Layout} {tag : Fin l.rows → Fin l.cells} {p : Fin l.rows → Fin 3 → ℕ}
    {w : ℕ} {z before : NatState} (fit : l.Fits w) (h : l.PrefixReady tag before z)
    (input : l.Input tag p before.mem) : l.Input tag p z.mem := by
  have read (i : Fin l.rows) (j : ℕ) (hj : j < 4) :
      z.mem (l.quads+4*i.val+j) = before.mem (l.quads+4*i.val+j) := by
    have bound : 4*i.val+j < 4*l.rows := by have := i.isLt; omega
    rw [Nat.add_assoc]
    exact h.frame _ (outside_of_apart fit.qp bound) (outside_of_apart fit.qc bound)
  refine ⟨fun i => (read i 0 (by decide)).trans (input.cell i),fun i j => ?_⟩
  rw [Nat.add_assoc,read i (1+j.val) (by have := j.isLt; omega),← Nat.add_assoc]
  exact input.field i j

/-- The fully linked code has a constant cost per occupied fragment and per cell,
with no cost proportional to the logical input width or sparse address gaps. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (tag : Fin l.rows → Fin l.cells) (p : Fin l.rows → Fin 3 → ℕ) (frame ctl : ℕ)
    (fit : l.Fits w) (input : l.Input tag p (readings m)) (addr : readings pub 0 = frame)
    (hdr : l.Header frame ctl (readings m)) (fr : frame+92 < 2^w) (cr : ctl+33 < 2^w) :
    BoundedRun pub macros program s m (31+19*l.cells+38*l.rows) (Result l tag p (.ofWords s m)) := by
  have load := setup_run pub macros s m l frame ctl addr hdr fr cr
  have all := load.seq (Q:=Result l tag p (.ofWords s m)) (t:=(7+19*l.cells+13*l.rows)+(2+l.rows*(scatterStep.slots+1)))
    (fun b mb header => by
      obtain ⟨rd,root,mem⟩ := header
      change readings mb = readings m at mem
      have inp : l.Input tag p (readings mb) := mem ▸ input
      apply (prefixProgram_run l fit tag p pub macros b mb rd inp).seq
      intro c mc pf
      have pass := scatter_run tag p pub macros fit c mc pf.ready (prefixInput fit pf inp) pf.cursors
      apply pass.mono le_rfl
      rintro z ⟨endReady,endRoot,h⟩
      have keep (k : Fin l.cells) (offset : ℕ) (ho : offset < 2) :
          z.mem (l.pairs+2*k.val+offset) = readings mc (l.pairs+2*k.val+offset) := by
        have bound : 2*k.val+offset < 2*l.cells := by have := k.isLt; omega
        rw [Nat.add_assoc]
        exact h.other _ (outside_of_apart fit.pt bound) (outside_of_apart fit.pc bound)
      refine ⟨endReady,endRoot.trans (pf.root.trans root),?_,?_,?_,fun i => h.written i i.isLt,?_⟩
      · intro k
        have base := pf.starts k
        change readings mc (l.startAddr k.val) = _ at base
        rw [Layout.startAddr,← two_mul] at base
        exact (keep k 0 (by decide)).trans base
      · intro k
        have b := pf.counts k
        change readings mc (l.countAddr k.val) = _ at b
        rw [Layout.countAddr,← two_mul] at b
        exact (keep k 1 (by decide)).trans b
      · intro k
        rw [h.cursor,prior_end]
      · intro a pa ta ca
        exact (h.other a ta ca).trans ((pf.frame a pa ca).trans (congrFun mem a)))
  apply all.mono _ (fun _ h => h)
  change 22+((7+19*l.cells+13*l.rows)+(2+l.rows*(24+1))) ≤ _
  omega

/-- All passes are ordinary deterministic native instructions and reach the
enclosing evaluator's continuation. -/
theorem program_control : program.deterministic = true ∧ program.withoutAccept = true := by decide

/-- Every chronological step is positive and consumes no private choice bit. -/
theorem program_unsigned : program.unsigned = true := by decide

end FragmentBucket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentBucketWordImage
section
/-! # Every memory word after the stable fragment bucket

The bucket program writes two header words per cell, three fragment fields
per sorted row, and a cursor per cell. This gives a single computed RAM image
for the following task builder, including the words outside all three tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA

variable (l : Layout) (tag : Fin l.rows → Fin l.cells) (fields : Fin l.rows → Fin 3 → ℕ)

/-- Complete physical output of the stable bucket, as a function of the input
memory, the directed owner tags and the three actual fragment fields. -/
def Layout.wordImage (before : ℕ → ℕ) (a : ℕ) : ℕ :=
  if h : l.pairs ≤ a ∧ a < l.pairs+2*l.cells then
    let c : Fin l.cells := ⟨(a-l.pairs)/2,by omega⟩
    if (a-l.pairs)%2=0 then start tag c.val else count tag c
  else if h : l.triples ≤ a ∧ a < l.triples+3*l.rows then
    let i : Fin l.rows := ⟨(a-l.triples)/3,by omega⟩
    let j : Fin 3 := ⟨(a-l.triples)%3,Nat.mod_lt _ (by decide)⟩
    fields ((dest tag).symm i) j
  else if h : l.cursors ≤ a ∧ a < l.cursors+l.cells then
    let c : Fin l.cells := ⟨a-l.cursors,by omega⟩
    start tag c.val + count tag c
  else before a

/-- The native bucket result fixes the complete word memory used by all
subsequent stages, including when either of the output tables is empty. -/
theorem Result.memory {before after : NatState} (result : Result l tag fields before after) :
    after.mem = l.wordImage tag fields before.mem := by
  funext a
  unfold Layout.wordImage
  split
  · rename_i h
    let c : Fin l.cells := ⟨(a-l.pairs)/2,by omega⟩
    split
    · rename_i even
      have pos : l.pairs+2*c.val=a := by dsimp [c]; omega
      exact (congrArg after.mem pos.symm).trans (result.starts c)
    · rename_i odd
      have pos : l.pairs+2*c.val+1=a := by dsimp [c]; omega
      exact (congrArg after.mem pos.symm).trans (result.counts c)
  · rename_i noHeader
    split
    · rename_i h
      let i : Fin l.rows := ⟨(a-l.triples)/3,by omega⟩
      let j : Fin 3 := ⟨(a-l.triples)%3,Nat.mod_lt _ (by decide)⟩
      have word := result.fields ((dest tag).symm i) j
      rw [Equiv.apply_symm_apply] at word
      have pos : l.triples+3*i.val+j.val=a := by dsimp [i,j]; omega
      exact (congrArg after.mem pos.symm).trans word
    · rename_i noTriple
      split
      · rename_i h
        let c : Fin l.cells := ⟨a-l.cursors,by omega⟩
        have pos : l.cursors+c.val=a := by dsimp [c]; omega
        exact (congrArg after.mem pos.symm).trans (result.cursors c)
      · rename_i noCursor
        apply result.other
        all_goals unfold Outside; omega

end FragmentBucket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterSetup
section
/-! # Loading the cell-cable scatter from the executing team's shared frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM


/-- Input words read by the scatter. The last two fields are reached through the
pointer in frame word 63. Word zero identifies the team in the routing ABI. -/
structure Layout.Frame (l : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Team that executes the scatter. -/
  team : mem l.frame = l.team
  /-- Public cable directory and row count. -/
  cables : mem (l.frame+6) = l.cables ∧ mem (l.frame+7) = l.count
  /-- Cell labels, alphabet size and within-bin ordinals. -/
  labels : mem (l.frame+48) = l.labels ∧ mem (l.frame+56) = l.alphabet ∧ mem (l.frame+58) = l.ordinals
  /-- Owner and bank directory, and relative bit offsets. -/
  cells : mem (l.frame+72) = l.cells ∧ mem (l.frame+87) = l.relative
  /-- Pair metadata and singleton bank. -/
  pairs : mem (l.frame+91) = l.pairs ∧ mem (l.frame+88) = l.singles
  /-- Per-block width, packet-bank stride and selector prefix width. -/
  widths : mem (l.frame+61) = l.bc ∧ mem (l.frame+93) = l.bankWidth ∧ mem (l.frame+94) = l.selectorWidth
  /-- Packet bit-bank base and block count in the declaration header. -/
  declaration : mem (mem (l.frame+63)+8) = l.packets ∧ mem (mem (l.frame+63)+7) = l.blocks

/-- Decode the actual shared-memory frame used by the executing team. -/
def Layout.fromFrame (frame : ℕ) (mem : ℕ → ℕ) : Layout where
  frame := frame
  cables := mem (frame+6)
  count := mem (frame+7)
  labels := mem (frame+48)
  alphabet := mem (frame+56)
  ordinals := mem (frame+58)
  cells := mem (frame+72)
  relative := mem (frame+87)
  pairs := mem (frame+91)
  singles := mem (frame+88)
  packets := mem (mem (frame+63)+8)
  blocks := mem (mem (frame+63)+7)
  bc := mem (frame+61)
  bankWidth := mem (frame+93)
  selectorWidth := mem (frame+94)
  team := mem frame

/-- The decoded layout satisfies the scatter's frame specification for any memory image. -/
theorem Layout.fromFrame_frame (frame : ℕ) (mem : ℕ → ℕ) :
    (Layout.fromFrame frame mem).Frame mem :=
  ⟨rfl,⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩

/-- Set the four arithmetic constants, load the thirteen direct frame fields and
read the two declaration fields before reusing register 27 for the bank stride. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 2, .constant 3 3,
  readFrame 4 62 63 6, readFrame 5 62 63 7, readFrame 6 62 63 48,
  readFrame 7 62 63 56, readFrame 8 62 63 58, readFrame 9 62 63 72,
  readFrame 10 62 63 87, readFrame 11 62 63 91, readFrame 12 62 63 88,
  readFrame 27 62 63 63, SharedRows.indirect 24 8, SharedRows.indirect 25 7,
  readFrame 26 62 63 61, readFrame 27 62 63 93, readFrame 28 62 63 94, readFrame 29 62 63 0]

/-- The native scatter setup has constant cost. -/
theorem setup_slots : setup.slots = 66 := by decide

set_option maxHeartbeats 2000000 in
/-- From any initial register bank, obtain every persistent scatter register and
leave the entire memory image intact. Only the two header extents must fit. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (hf : readings pub 0 = l.frame)
    (fields : l.Frame (readings m)) (frameFit : l.frame+94 < 2^w)
    (headerFit : readings m (l.frame+63)+8 < 2^w) :
    BoundedRun pub macros setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  obtain ⟨ht,⟨hc,hn⟩,⟨hl,ha,ho⟩,⟨hb,hr⟩,⟨hp,hs⟩,⟨hbc,hbw,hsw⟩,⟨hpk,hbl⟩⟩ := fields
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 94) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [hf]; omega)
  have hw : w ≠ 0 := by rintro rfl; norm_num at frameFit
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup, Code.block, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly,
      Code.evalNat, readFrame_fixedEval, SharedRows.indirect, NatState.ofWords, hf, addressOpFits, addressOp,
      hw, fs]
    omega
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro z rfl
  constructor
  · intro j hj
    rcases j with ⟨j,hj'⟩
    change j ≤ 12 ∨ 24 ≤ j ∧ j ≤ 29 at hj
    rcases hj with h | ⟨h,h'⟩ <;> interval_cases j <;>
      simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,readFrame_fixedEval,
        Cube.SharedRows.indirect_eval,NatState.ofWords,hf,ht,hc,hn,hl,ha,ho,hb,hr,hp,hs,hbc,hbw,hsw,hpk,hbl,Layout.regValue]
  · simp [setup, Code.block, Code.fixedEval, readFrame_fixedEval, Cube.SharedRows.indirect_eval, NatState.ofWords]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end
end
end
