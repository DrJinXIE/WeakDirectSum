module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G009
public import OAI.Compact.P015
public import OAI.Grouped.G002
public import OAI.Compact.P044
public import OAI.Fused.B0076x4
public import OAI.Grouped.G006
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.IntervalCases
public import OAI.Compact.P031
public import Mathlib.Order.Sym2
public import Mathlib.Logic.Equiv.Fin.Basic
public import OAI.Grouped.G014
public import OAI.Compact.P051
public import Mathlib.Data.List.OfFn

@[expose] public section

-- CLEAN MODULE OAI.Fused.B0251x0
section


-- SOURCE OAI.Computability.BorderVNP.PrivatePlacementImage
section
/-! # Running counts and output slots in the private placement pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

/-- Concrete frame words needed to initialize the placement registers. -/
structure Layout.Fields (l : Layout) (before : ℕ → ℕ) : Prop where
  /-- Placement pointer, number of original sites, and description width. -/
  raw : before (l.frame+64) = l.raw ∧ before (l.frame+66) = l.entries ∧ before (l.frame+69) = l.desc
  /-- Incidence pointer, cell count, and cable count. -/
  geometry : before (l.frame+87) = l.incidence ∧ before (l.frame+11) = l.cells ∧ before (l.frame+7) = l.cables
  /-- The task-control subdirectory stores the reserved tail capacity at offset eight. -/
  gap : before (before (l.frame+92)+8) = l.gap

/-- Word fit and separation of the three addressed arrays. -/
structure Layout.Fits (l : Layout) (w : ℕ) (before : ℕ → ℕ) : Prop where
  /-- Frame fields fit their physical addresses. -/
  frame : l.frame+92 < 2^w
  /-- The tail-capacity word in the secondary control directory is addressable. -/
  control : before (l.frame+92)+8 < 2^w
  /-- The initialized scratch pointer fits even when its array is empty. -/
  base : l.scratch < 2^w
  /-- Both count arrays fit, including the last scratch cell. -/
  counts : l.scratch+l.cells ≤ 2^w
  /-- Every two-word raw placement record is addressable. -/
  raw : l.raw+2*l.entries ≤ 2^w
  /-- Placements are outside both consecutive count arrays. -/
  apart : l.scratch+l.cells ≤ l.raw ∨ l.raw+2*l.entries ≤ l.supplied
  /-- Each genuine record names a final cell. -/
  owners : ∀ i < l.entries, l.owner before i < l.cells
  /-- The two values stored for this record are representable machine words. -/
  values : ∀ i < l.entries, let c := l.owner before i
    let n := prefixCounts (l.owner before) l.desc i c
    before (l.supplied+c)+l.gap+n < 2^w ∧ n+l.desc < 2^w

/-- Exact partial output, running count for every cell, and every untouched word. -/
structure Layout.Image (l : Layout) (before : ℕ → ℕ) (i : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Every counter is the total width of the already visited descriptions for that cell. -/
  counters : ∀ c < l.cells, mem (l.scratch+c) = prefixCounts (l.owner before) l.desc i c
  /-- Completed slots follow the supplied inputs and the reserved report-tail capacity for each cell. -/
  slots : ∀ j < i, let c := l.owner before j
    mem (l.raw+2*j+1) = before (l.supplied+c)+l.gap+prefixCounts (l.owner before) l.desc j c
  /-- The entire complement of the counters and populated slot words is preserved. -/
  outside : ∀ x, (∀ j < i, x ≠ l.raw+2*j+1) → (x < l.scratch ∨ l.scratch+l.cells ≤ x) → mem x = before x

theorem apart (l : Layout) {w : ℕ} {before : ℕ → ℕ} (fit : l.Fits w before)
    {x : ℕ} (lo : l.raw ≤ x) (hi : x < l.raw+2*l.entries) :
    x < l.supplied ∨ l.scratch+l.cells ≤ x := by rcases fit.apart with h|h <;> omega

/-- The first word of each record retains its original destination cell. -/
theorem Layout.Image.owner_eq {l : Layout} {before mem : ℕ → ℕ} {i j w : ℕ}
    (image : l.Image before i mem) (fit : l.Fits w before) (hj : j < l.entries) :
    mem (l.raw+2*j) = l.owner before j := by
  apply image.outside _ (fun k _ => by omega)
  have := apart l fit (x := l.raw+2*j) (by omega) (by omega)
  dsimp only [Layout.scratch] at *
  omega

/-- The supplied-count array survives all writes by the placement pass. -/
theorem Layout.Image.supplied_eq {l : Layout} {before mem : ℕ → ℕ} {i w c : ℕ}
    (image : l.Image before i mem) (fit : l.Fits w before) (hi : i ≤ l.entries) (hc : c < l.cells) :
    mem (l.supplied+c) = before (l.supplied+c) := by
  apply image.outside
  · intro j hj
    have := apart l fit (x := l.raw+2*j+1) (by omega) (by omega)
    dsimp only [Layout.scratch] at *
    omega
  · left; dsimp only [Layout.scratch]; omega

private theorem prefix_next (owner : ℕ → ℕ) (desc i c : ℕ) :
    prefixCounts owner desc (i+1) c = prefixCounts owner desc i c + if owner i=c then desc else 0 :=
  Finset.sum_range_succ ..

/-- The two stores extend the exact placement image by one original site. -/
theorem Layout.Image.step {l : Layout} {before mem : ℕ → ℕ} {i w : ℕ}
    (image : l.Image before i mem) (fit : l.Fits w before) (hi : i < l.entries) :
    let c := l.owner before i
    let n := prefixCounts (l.owner before) l.desc i c
    l.Image before (i+1) (Function.update (Function.update mem (l.raw+2*i+1)
      (before (l.supplied+c)+l.gap+n)) (l.scratch+c) (n+l.desc)) := by
  intro c n
  have hc : c < l.cells := fit.owners i hi
  have sep {j b : ℕ} (hj : j < l.entries) (hb : b < l.cells) : l.raw+2*j+1 ≠ l.scratch+b := by
    have := apart l fit (x := l.raw+2*j+1) (by omega) (by omega)
    dsimp only [Layout.scratch] at *
    omega
  constructor
  · intro b hb
    rw [prefix_next]
    by_cases eq : c=b
    · subst b
      rw [Function.update_self,ite_eq_left (show l.owner before i = c from rfl)]
    · rw [ite_eq_right eq,Nat.add_zero,Function.update_of_ne (by omega : l.scratch+b ≠ l.scratch+c),
        Function.update_of_ne (sep hi hb).symm,image.counters b hb]
      exact (Nat.add_zero _).symm
  · intro j hj
    rw [Function.update_of_ne (sep (by omega : j < l.entries) hc)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
    · rw [Function.update_of_ne (by omega : l.raw+2*j+1 ≠ l.raw+2*i+1)]
      exact image.slots j hj
    · exact Function.update_self ..
  · intro x notSlot notCounter
    rw [Function.update_of_ne (by omega : x ≠ l.scratch+c),Function.update_of_ne (notSlot i i.lt_succ_self)]
    exact image.outside x (fun j hj => notSlot j (hj.trans i.lt_succ_self)) notCounter

end RoutingISA.PrivatePlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PrivatePlacementProof
section
/-! # Native execution and cost of the original-site placement pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

open VPVNP.BurstRAM

private def ready (l : Layout) (z : NatState) : Prop :=
  z.reg 1 = 1 ∧ z.reg 2 = 2 ∧ z.reg 3 = l.raw ∧ z.reg 4 = l.entries ∧ z.reg 5 = l.desc ∧
    z.reg 6 = l.supplied ∧ z.reg 7 = l.scratch ∧ z.reg 9 = l.gap

private def state (l : Layout) (before : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop :=
  ready l z ∧ z.reg 10 = i ∧ l.Image before i z.mem

set_option maxHeartbeats 1200000 in
private theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (frame : (pub 0).val = l.frame) (h : l.Fields (readings m))
    (zero : ∀ c < l.cells, readings m (l.scratch+c) = 0) :
    BoundedRun pub macros setup s m setup.slots (state l (readings m) 0) := by
  have hp : readings pub 0 = l.frame := frame
  have read (d : Reg) (f : Word 8) (z : NatState) (small : f.val ≤ 92) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [hp]; have := fit.frame; omega)
  obtain ⟨⟨hraw,hn,hd⟩,⟨hinc,hc,hm⟩,hgap⟩ := h
  have hcap := fit.base
  dsimp only [Layout.scratch,Layout.supplied] at hcap
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,readFrame_fixedEval,NatState.ofWords,hp,addressOpFits,addressOp,hinc,hc,hm,
      read _ _ _ (by decide : (64 : Word 8).val ≤ 92),read _ _ _ (by decide : (66 : Word 8).val ≤ 92),
      read _ _ _ (by decide : (69 : Word 8).val ≤ 92),read _ _ _ (by decide : (87 : Word 8).val ≤ 92),
      read _ _ _ (by decide : (92 : Word 8).val ≤ 92),
      read _ _ _ (by decide : (11 : Word 8).val ≤ 92),read _ _ _ (by decide : (7 : Word 8).val ≤ 92)]
    have := fit.control
    have := fit.frame
    have hw : w ≠ 0 := by rintro rfl; simp at this
    omega
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro z rfl
  have img : l.Image (readings m) 0 (readings m) := ⟨by simpa [prefixCounts] using zero,by simp,by simp⟩
  simpa (config := {decide := true}) [state,ready,setup,Code.block,Code.fixedEval,Code.evalNat,
    readFrame_fixedEval,NatState.ofWords,hp,addressOp,hraw,hn,hd,hinc,hc,hm,hgap,Layout.scratch,Layout.supplied] using img

set_option maxHeartbeats 1200000 in
private theorem run_step {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.entries)
    (s : Bank w) (m : Memory w) (hs : state l before i (.ofWords s m)) :
    BoundedRun pub macros step s m step.slots (state l before (i+1)) := by
  let z := NatState.ofWords s m
  change state l before i z at hs
  obtain ⟨hr,idx,img⟩ := hs
  obtain ⟨one,two,raw,entries,desc,supplied,scratch,gap⟩ := hr
  let c := l.owner before i
  let n := prefixCounts (l.owner before) l.desc i c
  have owner : z.mem (l.raw+2*i) = c := img.owner_eq fit hi
  have hc : c < l.cells := fit.owners i hi
  have total : z.mem (l.supplied+c) = before (l.supplied+c) := img.supplied_eq fit hi.le hc
  have seen : z.mem (l.scratch+c) = n := img.counters c hc
  obtain ⟨slotFit,nextFit⟩ := fit.values i hi
  change before (l.supplied+c)+l.gap+n < 2^w at slotFit
  change n+l.desc < 2^w at nextFit
  have rawFit := fit.raw
  have countsFit := fit.counts
  have totalFit : l.supplied+c < 2^w := by dsimp only [Layout.scratch] at countsFit; omega
  have safe : step.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [step,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,one,two,raw,desc,supplied,scratch,gap,idx,owner,total,seen]
    omega
  apply (step.runFixed pub macros s m safe).mono le_rfl
  rintro u rfl
  have stable (r : Reg) (h : r.val < 10) := step.fixedEval_protected (readings pub) z (by decide) r h
  refine ⟨?_,?_,?_⟩
  · exact ⟨(stable 1 (by decide)).trans one,(stable 2 (by decide)).trans two,
      (stable 3 (by decide)).trans raw,(stable 4 (by decide)).trans entries,
      (stable 5 (by decide)).trans desc,(stable 6 (by decide)).trans supplied,
      (stable 7 (by decide)).trans scratch,(stable 9 (by decide)).trans gap⟩
  · change (step.fixedEval (readings pub) z).reg 10 = i+1
    simp (config := {decide := true}) [step,Code.block,Code.fixedEval,Code.evalNat,addressOp,one,idx]
  · change l.Image before (i+1) (step.fixedEval (readings pub) z).mem
    simpa (config := {decide := true}) [step,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      one,two,raw,desc,supplied,scratch,gap,idx,owner,total,seen] using img.step fit hi

/-- Starting at an arbitrary register bank with the geometry publisher's zero counters,
the actual pass writes the complete ordered private placement and returns within a
fixed setup charge plus fifteen ticks per original site and the exit guard. -/
theorem run_program {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (frame : (pub 0).val = l.frame) (fields : l.Fields (readings m))
    (zero : ∀ c < l.cells, readings m (l.scratch+c) = 0) :
    BoundedRun pub macros program s m (setup.slots + (l.entries*15+1))
      (fun z => l.Image (readings m) l.entries z.mem) := by
  apply (run_setup pub macros l s m fit frame fields zero).seq
  intro u mu init
  apply (run_counted_loop pub macros 10 4 step l.entries step.slots (state l (readings m))
    (fun _ _ h => ⟨h.2.1,h.1.2.2.2.1⟩) (fun _ hi b v h => run_step pub macros l _ fit hi b v h)
    0 (Nat.zero_le _) u mu init).mono
  · simp only [Nat.sub_zero]; exact le_rfl
  · exact fun _ h => h.2.2

end RoutingISA.PrivatePlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PrivatePlacementBank
section
/-! # Separation of supplied inputs and staged private metadata in each cell

The original description records follow the complete supplied region. Their order inside
a cell is the order of the public original-site indices. No metadata bit has to be
interpreted as a live algebraic input to obtain its physical address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Function
open scoped Classical

variable {A : Type*} [Fintype A] {entries cells M : ℕ}

/-- Concatenated public numbering, with the bounded IDs of genuine supplied words
before every original private metadata row. -/
def numbered (id : A ↪ Fin M) : (A ⊕ Fin entries) ↪ ℕ where
  toFun := Sum.elim (fun a => (id a).val) (fun j => M+j.val)
  inj' := by
    rintro (a|i) (b|j) h
    · exact congrArg Sum.inl (id.injective (Fin.ext h))
    · change (id a).val = M+j.val at h; have := (id a).isLt; omega
    · change M+i.val = (id b).val at h; have := (id b).isLt; omega
    · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h))

omit [Fintype A] in
private theorem numbered_left (id : A ↪ Fin M) (a : A) :
    numbered (entries := entries) id (.inl a) = (id a).val := rfl

omit [Fintype A] in
private theorem numbered_right (id : A ↪ Fin M) (j : Fin entries) :
    numbered id (.inr j) = M+j.val := rfl

variable (supplyCell : A → Fin cells) (originalCell : Fin entries → Fin cells)
    (id : A ↪ Fin M) (width : A → ℕ) (desc : ℕ)

/-- Supplied bit displacements are identical after appending the metadata suffix. -/
theorem base_supplied (a : A) :
    DataSlabs.base (Sum.elim supplyCell originalCell) (numbered id) (Sum.elim width (fun _ => desc)) (.inl a) =
      DataSlabs.base supplyCell (id.trans Fin.valEmbedding) width a := by
  simp only [DataSlabs.base,CellSlabs.start,Fintype.sum_sum_type,numbered_left,numbered_right,
    Sum.elim_inl,Sum.elim_inr,Embedding.trans_apply,Fin.valEmbedding_apply]
  have no (j : Fin entries) : ¬M+j.val < (id a).val := by have := (id a).isLt; omega
  simp only [no,ite_false,Finset.sum_const_zero,Nat.add_zero]
  apply Finset.sum_congr rfl
  intro x _; by_cases h : supplyCell x = supplyCell a <;> split_ifs <;> simp_all

/-- The starting offset of a private metadata row is the complete supplied width
plus exactly the increments written by the native per-cell counter. -/
theorem base_private (old : ℕ → ℕ) (owners : ∀ i : Fin entries, old i.val = (originalCell i).val)
    (i : Fin entries) :
    DataSlabs.base (Sum.elim supplyCell originalCell) (numbered id) (Sum.elim width (fun _ => desc)) (.inr i) =
      DataSlabs.size supplyCell width (originalCell i) +
        RoutingISA.PrivatePlacement.prefixCounts old desc i.val (originalCell i).val := by
  simp only [DataSlabs.base,CellSlabs.start,Fintype.sum_sum_type,numbered_left,numbered_right,
    Sum.elim_inl,Sum.elim_inr, Nat.add_lt_add_iff_left,DataSlabs.size]
  have first (a : A) : (id a).val < M+i.val := by have := (id a).isLt; omega
  simp only [first,ite_true]
  apply congrArg (_ + ·)
  have owner (j : Fin entries) : originalCell j = originalCell i ↔ old j.val = (originalCell i).val :=
    (Fin.ext_iff).trans (by rw [owners])
  simp only [owner,RoutingISA.PrivatePlacement.prefixCounts]
  let f := fun j : ℕ => if j < i.val then (if old j = (originalCell i).val then desc else 0) else 0
  change (∑ j : Fin entries, f j.val) = _
  rw [Fin.sum_univ_eq_sum_range f]
  calc
    _ = ∑ j ∈ Finset.range i.val, f j := (Finset.sum_subset (Finset.range_mono i.isLt.le) (by
      intro j _ hj
      simp only [Finset.mem_range] at hj
      simp [f,hj])).symm
    _ = _ := Finset.sum_congr rfl fun j hj => by simp [f, Finset.mem_range.mp hj]

/-- The metadata table produced by the native prefix pass and the live supplied-slot
table together realize an injective compact placement in the combined physical cell bank. -/
def placement {d : Layout} (pp lp : ℕ → ℕ × ℕ)
    (oldCell : Fin d.entries → Fin cells) (old : ℕ → ℕ)
    (owners : ∀ j : Fin d.entries, old j.val = (oldCell j).val)
    (live : (Fin d.teams × Fin d.sites) ↪ A) (liveWidth : ∀ k, width (live k) = d.block)
    (privateRows : ∀ j : Fin d.entries, pp j.val = ((oldCell j).val,
      DataSlabs.size supplyCell width (oldCell j) +
        RoutingISA.PrivatePlacement.prefixCounts old d.description j.val (oldCell j).val))
    (liveRows : ∀ k : Fin d.teams × Fin d.sites, lp (k.1.val*d.sites+k.2.val) =
      ((supplyCell (live k)).val,DataSlabs.base supplyCell (id.trans Fin.valEmbedding) width (live k))) :
    BankPlacement d pp lp (A ⊕ Fin d.entries) (Sum.elim supplyCell oldCell) (numbered id)
      (Sum.elim width fun _ => d.description) where
  key := { toFun := Sum.elim Sum.inr (Sum.inl ∘ live)
           inj' := by
             rintro (a|b) (c|e) h
             · exact congrArg Sum.inl (Sum.inr.inj h)
             · cases h
             · cases h
             · exact congrArg Sum.inr (live.injective (Sum.inl.inj h)) }
  width_eq k := by cases k with | inl j => rfl | inr t => exact liveWidth t
  entry k := by
    cases k with
    | inl j => exact (privateRows j).trans (congrArg (Prod.mk (oldCell j).val)
        (base_private supplyCell oldCell id width d.description old owners j).symm)
    | inr t => exact (liveRows t).trans (congrArg (Prod.mk (supplyCell (live t)).val)
        (base_supplied supplyCell oldCell id width d.description (live t)).symm)

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PrivatePlacementAddressed
section
/-! # The populated native frame supplies the separated cell-bank placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Function RoutingISA
open scoped Classical

/-- The first placement table is the actual output of the per-cell native prefix
pass. Its second word follows the entire supplied-input region. The live placement
table stays verbatim in the protected suffix and addresses the supplied words. -/
def ofNativeImage {d : Layout} {w cells M : ℕ} {A : Type*} [Fintype A]
    (supplyCell : A → Fin cells) (id : A ↪ Fin M) (width : A → ℕ)
    (oldCell : Fin d.entries → Fin cells) (live : (Fin d.teams × Fin d.sites) ↪ A)
    (liveWidth : ∀ k, width (live k) = d.block)
    (l : PrivatePlacement.Layout) (before after : ℕ → ℕ)
    (image : l.Image before l.entries after) (fit : l.Fits w before)
    (entries : l.entries = d.entries) (desc : l.desc = d.description)
    (owners : ∀ j : Fin d.entries, l.owner before j.val = (oldCell j).val)
    (counts : ∀ c : Fin cells, before (l.supplied+c.val)+l.gap = DataSlabs.size supplyCell width c)
    (liveBase : ℕ) (separateRaw : l.raw+2*l.entries ≤ liveBase)
    (separateCounters : l.scratch+l.cells ≤ liveBase)
    (liveRows : ∀ k : Fin d.teams × Fin d.sites, ISA.placement before liveBase (k.1.val*d.sites+k.2.val) =
      ((supplyCell (live k)).val, DataSlabs.base supplyCell (id.trans Fin.valEmbedding) width (live k))) :
    BankPlacement d (ISA.placement after l.raw) (ISA.placement after liveBase) (A ⊕ Fin d.entries)
      (Sum.elim supplyCell oldCell) (numbered id) (Sum.elim width fun _ => d.description) := by
  apply placement supplyCell id width _ _ oldCell (l.owner before) owners live liveWidth
  · intro j
    have hj : j.val < l.entries := by simpa only [entries] using j.isLt
    have first := image.owner_eq fit hj
    have second := image.slots j.val hj
    simp only [owners j,counts,desc] at second
    exact Prod.ext (by simpa only [ISA.placement,Nat.mul_comm j.val 2] using first.trans (owners j))
      (by simpa only [ISA.placement,Nat.mul_comm j.val 2] using second)
  · intro k
    have unchanged (x : ℕ) (hx : liveBase ≤ x) : after x = before x :=
      image.outside x (fun j hj => by omega) (Or.inr (separateCounters.trans hx))
    rw [← liveRows k]
    apply Prod.ext
    · exact unchanged _ (Nat.le_add_right ..)
    · exact unchanged _ (by omega)

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PrivatePlacementNetwork
section
/-! # Native placement for the packed network with private report-tail capacity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Crossing CellAddresses RoutingISA Function
open scoped Classical

/-- Extend bounded supplied IDs by one reserved report region per cell. -/
def reserveID {A : Type*} {M C : ℕ} (id : A ↪ Fin M) : (A ⊕ Fin C) ↪ Fin (M+C) where
  toFun a := ⟨numbered id a, by
    cases a with
    | inl a => change (id a).val < M+C; have := (id a).isLt; omega
    | inr c => change M+c.val < M+C; exact Nat.add_lt_add_left c.isLt _⟩
  inj' := fun _ _ e => (numbered id).injective (congrArg Fin.val e)

theorem reserve_val {A : Type*} {M C : ℕ} (id : A ↪ Fin M) :
    ((reserveID (C := C) id).trans Fin.valEmbedding) = numbered id := by ext x; rfl

/-- One fixed reserved interval follows the true supplied words of each cell. It is
used only for address capacity; the machine never guesses or scans its unused suffix. -/
theorem reservedSize {A : Type*} [Fintype A] {C : ℕ} (sc : A → Fin C) (sw : A → ℕ) (gap : ℕ) (c : Fin C) :
    DataSlabs.size (Sum.elim sc id) (Sum.elim sw (fun _ : Fin C => gap)) c = DataSlabs.size sc sw c + gap := by
  simp only [DataSlabs.size, Fintype.sum_sum_type, Sum.elim_inl,Sum.elim_inr,id_eq]
  congr 1
  rw [Finset.sum_eq_single c]
  · exact ite_eq_left rfl
  · intro a _ h; exact ite_eq_right h
  · simp

variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- The actual frame64 image from the native prefix pass, together with frame65's true
network-port offsets, gives separated absolute addresses for every private or live
data lane. This includes the complete crossing-incidence prefix and the fixed report
capacity before any private description. -/
noncomputable def networkPlacement (d : Layout) {w : ℕ} (l : PrivatePlacement.Layout)
    (before after : ℕ → ℕ) (image : l.Image before l.entries after) (fit : l.Fits w before)
    (entries : l.entries = d.entries) (desc : l.desc = d.description)
    (oldCell : Fin d.entries → Fin C) (owners : ∀ j : Fin d.entries, l.owner before j.val = (oldCell j).val)
    (live : (Fin d.teams × Fin d.sites) ↪ P) (liveWidth : ∀ k, bits (live k) = d.block)
    (counts : ∀ c : Fin C, before (l.supplied+c.val) = suppliedSize N cell c)
    (liveBase : ℕ) (separateRaw : l.raw+2*l.entries ≤ liveBase) (separateCounters : l.scratch+l.cells ≤ liveBase)
    (liveRows : ∀ k : Fin d.teams × Fin d.sites,
      let p := live k
      let c := cell (N.attach p)
      ISA.placement before liveBase (k.1.val*d.sites+k.2.val) =
        (c.val,CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (.inr ⟨p,rfl⟩))) :
    let genuine := SuppliedWord N cell
    let sc := Sum.elim (fun x : genuine => x.1) (id : Fin C → Fin C)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin C => l.gap)
    let si := reserveID (C := C) (suppliedID N cell edgeID portID)
    BankPlacement d (ISA.placement after l.raw) (ISA.placement after liveBase) ((genuine ⊕ Fin C) ⊕ Fin d.entries)
      (Sum.elim sc oldCell) (numbered si) (Sum.elim sw fun _ => d.description) := by
  intro genuine sc sw si
  let keys : (Fin d.teams × Fin d.sites) ↪ genuine ⊕ Fin C :=
    (live.trans (suppliedPort N cell)).trans Embedding.inl
  apply ofNativeImage sc si sw oldCell keys liveWidth l before after image fit entries desc owners _ liveBase
    separateRaw separateCounters
  · intro k
    rw [liveRows k]
    congr 1
    change _ = DataSlabs.base (Sum.elim (fun x : genuine => x.1) id)
      ((reserveID (C := C) (suppliedID N cell edgeID portID)).trans Fin.valEmbedding)
      (Sum.elim (supplyWidth N cell) (fun _ => l.gap)) (.inl (suppliedPort N cell (live k)))
    rw [reserve_val,base_supplied]
    exact (dataSlabs_base N cell edgeID portID _ (.inr ⟨live k,rfl⟩)).symm
  · intro c
    rw [counts, reservedSize, dataSlabs_size]

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryFrame
section
/-! # Frame setup and output-count publication for the public delivery directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word word_val)

private theorem readFrame_fit {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0 + f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,addressOpFits]
  omega

/-- It suffices to fit the frame, the total candidate count and the full processor
stride. This ensures all intermediate loop-counter products fit as well. -/
theorem setup_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    let d := frameLayout pub mem
    0 < d.teams → 0 < d.processors → 0 < d.block →
    pub 0 + 70 < 2^w → d.candidates < 2^w → d.stride < 2^w →
    setup.safeReadOnly w pub mem s := by
  intro d ht hr hg hframe hc hs
  have hf : 0 < d.fields := Nat.zero_lt_succ _
  let count := d.teams*d.processors*d.fields
  let pieces := d.literal/d.block+2
  have hcount : 0 < count := by dsimp [count]; positivity
  have hpieces : 0 < pieces := Nat.zero_lt_succ _
  have one := Nat.le_mul_of_pos_right count hpieces
  have two := Nat.le_mul_of_pos_left pieces hcount
  have three := Nat.le_mul_of_pos_right (d.teams*d.processors) hf
  have four := Nat.le_mul_of_pos_left d.fields (Nat.mul_pos ht hr)
  have five := Nat.le_mul_of_pos_left d.literal hf
  dsimp only [count,pieces,d,frameLayout,Layout.candidates,Layout.stride] at *
  simp (config := { decide := true }) [setup,Code.block,Code.safeReadOnly,Code.evalNat,readFrameFixed,
    readFrame_fit,addressOpFits,addressOp]
  repeat' apply And.intro
  all_goals first | omega | (intro hw; subst w; simp at hframe)

/-- Publish the final count into the real frame word 9. The preceding loop advanced its
cursor by exactly seven words for each populated row. -/
theorem finish_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base rows : ℕ) (hstart : (s 21).val = base)
    (hend : (s 20).val = base+7*rows) (hframe : (pub 0).val+9 < 2^w) :
    ∃ es t, Runs pub macros finish s m es t
      (Function.update m ((pub 0).val+9) (word w rows)) ∧ traceCost es ≤ 7 := by
  have safe : finishCalc.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [finishCalc,Code.safeReadOnly,Code.evalNat,Code.block,
      addressOp,addressOpFits,readings,hstart,hend]
    omega
  obtain ⟨es,t,run,ct,values⟩ := finishCalc.runReadOnly pub macros m s safe
  have addr : (t 62).val = (pub 0).val+9 := by
    simpa (config := { decide := true }) [finishCalc,Code.block,Code.evalNat,readings,addressOp] using congrFun values 62
  have value : (t 40).val = rows := by
    simpa (config := { decide := true }) [finishCalc,Code.block,Code.evalNat,readings,addressOp,
      hstart,hend] using congrFun values 40
  have wordValue : t 40 = word w rows := Fin.ext (value.trans (word_val w rows (value ▸ (t 40).isLt)).symm)
  have store := Runs.store pub macros 62 40 t m
  rw [addr,wordValue] at store
  refine ⟨_,_,run.seq store,?_⟩
  rw [show traceCost (es++_) = traceCost es+1 from VPVNP.RAMBuckets.cost_append ..]
  change traceCost es ≤ 6 at ct
  omega

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryLoop
section
/-! # Running the compact directory loop on the shared team memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word word_val word_add)

variable {w : ℕ}

/-- The memory words emitted by a positive candidate; empty candidates emit none. -/
def output (w : ℕ) (r : Row) : List (Word w) :=
  if r.width = 0 then [] else r.words.map (word w)

/-- Each populated record occupies seven words; a skipped record occupies zero. -/
theorem output_length (w : ℕ) (r : Row) : (output w r).length = if r.width = 0 then 0 else 7 := by
  by_cases h : r.width = 0 <;> simp [output,h,Row.words]

private theorem prepared_congr {d : Layout} {p l : ℕ} {s t : Reg → ℕ} (h : Prepared d p l s)
    (ht : ∀ i : Reg, i.val ≤ 18 → t i = s i) : Prepared d p l t := by
  rcases h with ⟨hc,hs,hb,hd⟩
  constructor <;> simp (config := { decide := true }) [ht,hc,hs,hb,hd]

private theorem result_words (s : Bank w) :
    [32,33,34,35,36,37,38].map s = (result (readings s)).words.map (word w) := by
  simp [result,Row.words,readings,word]

/-- Execute a single candidate, skipping it if its width vanishes. The candidate counter
advances in both cases, but the output address advances only on a populated row. -/
theorem rowStep_runs {d : Layout} {p l : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a : ℕ) (prepared : Prepared d p l (readings s))
    (ptr : (s 20).val = a) (room : a+7 < 2^w) (next : (s 19).val+1 < 2^w)
    (safe : candidate.safeReadOnly w (readings pub) (readings m) (readings s)) :
    let row := d.row (placement (readings m) p) (placement (readings m) l) (s 19).val
    ∃ es t, Runs pub macros rowStep s m es t (putWords m a (output w row)) ∧
      traceCost es ≤ candidate.slots+18 ∧ Prepared d p l (readings t) ∧
      (t 19).val = (s 19).val+1 ∧ (t 20).val = a+(output w row).length ∧ t 21 = s 21 := by
  let row := d.row (placement (readings m) p) (placement (readings m) l) (s 19).val
  obtain ⟨es,u,hcalc,hcost,hu⟩ := candidate.runReadOnly pub macros m s safe
  have hlow (i : Reg) (hi : i.val < 22) : u i = s i := by
    apply Fin.ext
    exact (congrFun hu i).trans (candidate.evalNat_protected _ _ _ (by decide : candidate.protects 22 = true) i hi)
  have hres : result (readings u) = row :=
    (congrArg result hu).trans (candidate_eval _ _ _ prepared)
  have hzero : (u 0).val = 0 := (congrArg Fin.val (hlow 0 (by decide))).trans prepared.constants.1
  have hone : u 1 = 1 := by
    have h : (u 1).val = 1 := (congrArg Fin.val (hlow 1 (by decide))).trans prepared.constants.2.1
    apply Fin.ext
    simpa only [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2^w)] using h
  have hptr : u 20 = word w a := Fin.ext (by rw [hlow _ (by decide),ptr,word_val w a (by omega)])
  have hw : (u 38).val = row.width := congrArg Row.width hres
  let branch : Code := .ifLt 0 38 (pushWords [32,33,34,35,36,37,38]) .nop
  have emit : ∃ fs v, Runs pub macros branch u m fs v (putWords m a (output w row)) ∧
      traceCost fs ≤ 16 ∧ (∀ i : Reg, i ≠ 20 → v i = u i) ∧
      (v 20).val = a+(output w row).length := by
    by_cases hz : row.width = 0
    · have guard : ¬ u 0 < u 38 := by change ¬ (u 0).val < (u 38).val; omega
      have r := Runs.ifLt (pub := pub) (macros := macros) (s := u) (m := m) (x := 0) (y := 38) (a := pushWords [32,33,34,35,36,37,38]) (b := .nop)
        (by simpa only [guard,ite_false] using (Runs.localStep (pub := pub) (macros := macros)
          (c := .nop) (s := u) m rfl rfl))
      refine ⟨[tick w,tick w],u,?_,by change 2 ≤ 16; decide, fun _ _ => rfl,?_⟩
      · simpa [branch,output,hz,putWords] using r
      · simpa [output,hz] using (congrArg Fin.val (hlow 20 (by decide))).trans ptr
    · have guard : u 0 < u 38 := by change (u 0).val < (u 38).val; omega
      obtain ⟨fs,run,ct⟩ := pushWords_runs pub macros [32,33,34,35,36,37,38] u m a hptr hone room (by decide)
      have words : [32,33,34,35,36,37,38].map u = output w row := by
        rw [result_words,hres,output,ite_eq_right hz]
      rw [words] at run
      refine ⟨_,_,Runs.ifLt (by simpa only [guard,ite_true] using run),?_,
        fun i hi => Function.update_of_ne hi ..,?_⟩
      · change 1+traceCost fs ≤ 16
        simp only [List.length_cons,List.length_nil] at ct
        omega
      · rw [Function.update_self,output_length,ite_eq_right hz]
        exact word_val w (a+7) room
  obtain ⟨fs,v,r,hc,hkeep,hv⟩ := emit
  let m' := putWords m a (output w row)
  let t := Function.update v 19 (v 19 + v 1)
  have advance : Runs pub macros (.binary .add 19 19 1) v m' [tick w] t m' := Runs.localStep _ rfl rfl
  have keep (i : Reg) (hi : i.val ≤ 18) : t i = s i := by
    have h19 : i ≠ 19 := by intro e; subst i; omega
    have h20 : i ≠ 20 := by intro e; subst i; omega
    exact (Function.update_of_ne h19 ..).trans ((hkeep i h20).trans (hlow i (by omega)))
  refine ⟨_,t,.seq hcalc (.seq r advance),?_,prepared_congr prepared (fun i hi => congrArg Fin.val (keep i hi)),?_,?_,?_⟩
  · rw [show traceCost (es ++ (fs ++ [tick w])) = traceCost es + (traceCost fs + 1) by
      simp only [traceCost,VPVNP.RAMBuckets.cost_append]; rfl]
    omega
  · rw [show t 19 = v 19+v 1 from Function.update_self .., hkeep 19 (by decide), hkeep 1 (by decide),
      hlow 19 (by decide), hone, Fin.val_add]
    simp only [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2^w),Nat.mod_eq_of_lt next]
  · simpa [t] using hv
  · change Function.update v 19 (v 19+v 1) 21 = s 21
    rw [Function.update_of_ne (by decide : (21:Reg) ≠ 19),hkeep 21 (by decide),hlow 21 (by decide)]

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryScan
section
/-! # Sparse native traversal of all Section 7.3 delivery records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Consecutive emitted words for a range of candidate indices. -/
def stream (row : ℕ → Row) (w i n : ℕ) : List (Word w) :=
  (List.range' i n).flatMap fun j => output w (row j)

private theorem placement_putWords {w : ℕ} (m : Memory w) (a base : ℕ) (xs : List (Word w))
    (h : a+xs.length ≤ base) :
    placement (readings (putWords m a xs)) base = placement (readings m) base := by
  funext j
  simp only [placement,readings]
  rw [putWords_outside _ _ _ _ (Or.inr (by omega : a+xs.length ≤ base+j*2)),
    putWords_outside _ _ _ _ (Or.inr (by omega : a+xs.length ≤ base+j*2+1))]

/-- Scanning a suffix from a populated prefix emits its live rows exactly in order. Its
cost is linear in the number of public candidates even when the rows carry many bits. -/
theorem scan_runs (d : Layout) (pb lb : ℕ) (pp lp : ℕ → ℕ × ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (i n : ℕ) (hindex : i+n = d.candidates)
    (positive : 0 < d.processors ∧ 0 < d.fields)
    (fits : ∀ j < d.candidates, if j < 2*d.entries then LayoutFitsPrivate d w pb pp j
      else LayoutFitsLive d w lb lp j)
    (s : Bank w) (m : Memory w) (a : ℕ) (h : Prepared d pb lb (readings s))
    (hi : (s 19).val = i) (ha : (s 20).val = a)
    (hp : placement (readings m) pb = pp) (hl : placement (readings m) lb = lp)
    (bounds : a+7*n < 2^w ∧ a+7*n ≤ pb ∧ a+7*n ≤ lb) :
    let words := stream (d.row pp lp) w i n
    ∃ es t, Runs pub macros (.whileLt 19 18 rowStep) s m es t (putWords m a words) ∧
      traceCost es ≤ (candidate.slots+19)*n+1 ∧ (t 20).val = a+words.length ∧ t 21 = s 21 := by
  induction n generalizing i a s m with
  | zero =>
    have endLoop : ¬ s 19 < s 18 := by
      change ¬ (s 19).val < (s 18).val
      have last : (s 18).val = d.candidates := h.derived.2.2.2.2.2
      omega
    exact ⟨_,s,.whileDone endLoop,le_rfl,by simpa [stream] using ha,rfl⟩
  | succ n ih =>
    let row := d.row pp lp i
    let first := output w row
    have size : first.length ≤ 7 := by rw [show first = output w row by rfl,output_length]; split <;> decide
    have lt : i < d.candidates := by omega
    have hn : d.candidates < 2^w := (h.derived.2.2.2.2.2 ▸ (s 18).isLt)
    have go : s 19 < s 18 := by
      change (s 19).val < (s 18).val
      rw [hi,show (s 18).val = d.candidates from h.derived.2.2.2.2.2]
      exact lt
    have valid := candidate_safe (readings pub) (readings m) (readings s) h positive.1 positive.2
      (by simpa only [readings,hi,hp,hl] using fits i lt)
    obtain ⟨es,t,run,ct,stable,next,ptr,h21⟩ :=
      rowStep_runs pub macros s m a h ha (by omega) (by omega) valid
    simp only [hp,hl,hi] at run next ptr
    let m' := putWords m a first
    have hp' : placement (readings m') pb = pp := (placement_putWords m a pb first (by omega)).trans hp
    have hl' : placement (readings m') lb = lp := (placement_putWords m a lb first (by omega)).trans hl
    obtain ⟨fs,z,loop,ft,addr,end21⟩ := ih (i+1) (by omega) t m' (a+first.length) stable
      next ptr hp' hl' (by omega)
    let words := stream (d.row pp lp) w (i+1) n
    have join : stream (d.row pp lp) w i (n+1) = first ++ words := by
      simp only [stream,List.range'_succ,List.flatMap_cons,first,row,words]
    refine ⟨tick w :: (es++fs),z,?_,?_,?_,end21.trans h21⟩
    · rw [join,putWords_append]
      exact .whileStep go run loop
    · change 1+traceCost (es++fs) ≤ (candidate.slots+19)*(n+1)+1
      rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..,
        Nat.mul_succ]
      omega
    · rw [join,List.length_append]
      simpa [words,Nat.add_assoc] using addr

/-- Expanding the completed compact directory gives exactly the native word stream. -/
theorem stream_directory (d : Layout) (pp lp : ℕ → ℕ × ℕ) (w : ℕ) :
    stream (d.row pp lp) w 0 d.candidates =
      (d.directory pp lp).flatMap fun r => r.words.map (DiagonalResidueRAM.word w) := by
  simp only [stream,← List.range_eq_range',Layout.directory]
  generalize List.range d.candidates = xs
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    by_cases h : (d.row pp lp j).width = 0 <;>
      simpa [List.flatMap_cons,List.map_cons,output,h,Nat.pos_iff_ne_zero] using ih

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryProgram
section
/-! # The executable public placement directory in Proposition 7.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word)

/-- Wire encoding of the populated seven-word demand rows. -/
def encodeRows (w : ℕ) (rows : List Row) : List (Word w) :=
  rows.flatMap fun r => r.words.map (word w)

/-- No hidden padding or record separator intervenes between the seven-word rows. -/
theorem encodeRows_length (w : ℕ) (rows : List Row) :
    (encodeRows w rows).length = 7*rows.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change ((r.words.map (word w)) ++ encodeRows w rs).length = 7*(rs.length+1)
    rw [List.length_append,List.length_map,ih]
    change 7+7*rs.length = _
    omega

/-- The final word memory is the compact row directory together with its true populated
count. The output base remains in frame word 8. -/
def publish {w : ℕ} (m : Memory w) (frame base : ℕ) (rows : List Row) : Memory w :=
  Function.update (putWords m base (encodeRows w rows)) (frame+9) (word w rows.length)

/-- Given the reconstructed placements and word room, the actual fixed RAM table returns
the complete seven-word directory and its count. There is one constant number of native
ticks per candidate, including the empty candidates and terminal loop test. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let d := frameLayout (readings pub) (readings m)
    let f := frameField (readings pub) (readings m)
    let pp := placement (readings m) (f 64)
    let lp := placement (readings m) (f 65)
    let rows := d.directory pp lp
    0 < d.teams → 0 < d.processors → 0 < d.block →
    (pub 0).val+70 < f 8 → d.stride < 2^w → f 8+7*d.candidates < 2^w →
    f 8+7*d.candidates ≤ f 64 → f 8+7*d.candidates ≤ f 65 →
    (∀ i < d.candidates, if i < 2*d.entries then LayoutFitsPrivate d w (f 64) pp i
      else LayoutFitsLive d w (f 65) lp i) →
    ∃ es t, Runs pub macros program s m es t (publish m (pub 0).val (f 8) rows) ∧
      traceCost es ≤ setup.slots + (candidate.slots+19)*d.candidates + 8 := by
  intro d f pp lp rows ht hr hb before stride room hpb hlb fits
  have safe := setup_safe (w := w) (readings pub) (readings m) (readings s) ht hr hb (by
    change (pub 0).val+70 < 2^w
    omega) (by change d.candidates < 2^w; omega) stride
  obtain ⟨es,u,hsetup,ct,values⟩ := setup.runReadOnly pub macros m s safe
  have ready := setup_eval (readings pub) (readings m) (readings s)
  rw [← values] at ready
  obtain ⟨prepared,hi,ha,base⟩ := ready
  have hf : 0 < d.fields := Nat.zero_lt_succ _
  obtain ⟨fs,v,loop,ft,ptr,end21⟩ := scan_runs d (f 64) (f 65) pp lp pub macros 0
    d.candidates (Nat.zero_add _) ⟨hr,hf⟩ fits u m (f 8) prepared hi ha rfl rfl ⟨room,hpb,hlb⟩
  have eq : stream (d.row pp lp) w 0 d.candidates = encodeRows w rows :=
    stream_directory d pp lp w
  rw [eq] at loop ptr
  rw [encodeRows_length] at ptr
  have vbase : (v 21).val = f 8 := (congrArg Fin.val end21).trans base
  obtain ⟨gs,t,finishRun,gt⟩ := finish_runs pub macros v (putWords m (f 8) (encodeRows w rows))
    (f 8) rows.length vbase ptr (by omega)
  refine ⟨_,_,.seq hsetup (.seq loop finishRun),?_⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at *
  omega

/-- The populated count and every occupied output address can be read by the next stage. -/
theorem publish_read {w : ℕ} (m : Memory w) (frame base : ℕ) (rows : List Row)
    (before : frame+9 < base) :
    publish m frame base rows (frame+9) = word w rows.length ∧
      ∀ i : Fin (encodeRows w rows).length, publish m frame base rows (base+i) = (encodeRows w rows)[i] := by
  refine ⟨Function.update_self ..,fun i => ?_⟩
  rw [publish,Function.update_of_ne (by omega : base+i.val ≠ frame+9)]
  exact putWords_read ..

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryRoom
section
/-! # A polynomial word range suffices for every placement-directory operation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

/-- A common bound for public parameters, array indices and the stored cell offsets.
Only the second word of a descriptor is subsequently used in address arithmetic. -/
structure Sizes (d : Layout) (pb lb : ℕ) (pp lp : ℕ → ℕ × ℕ) (B : ℕ) : Prop where
  /-- All enumerated candidate indices. -/
  candidates : d.candidates ≤ B
  /-- Processor literal width. -/
  literal : d.literal ≤ B
  /-- Padded private-description width. -/
  description : d.description ≤ B
  /-- Width of an initial site block. -/
  block : d.block ≤ B
  /-- Number of sites. -/
  sites : d.sites ≤ B
  /-- Consecutive slot distance between processors. -/
  stride : d.stride ≤ B
  /-- Offset of the extra field after literal and exterior inputs. -/
  extraStart : d.literal+(d.teams-1)*d.link ≤ B
  /-- The two placement-table base addresses. -/
  bases : pb ≤ B ∧ lb ≤ B
  /-- The offsets actually fetched in the private and live placement arrays, including
  the unused terminal candidates. -/
  offsets : (∀ j ≤ B, (pp j).2 ≤ B) ∧ (∀ j ≤ B^2+(2*B^2+B), (lp j).2 ≤ B)

/-- A common polynomial in the public scalar bounds for all intermediate words. -/
def wordBound (B : ℕ) : ℕ := 32*(B+1)^4

private theorem poly_bound (B : ℕ) :
    2*B^2+B ≤ wordBound B ∧ (2*B^2+B)*B + 2*B ≤ wordBound B ∧
    B+(B^2+(2*B^2+B))*2+1 ≤ wordBound B ∧ 2*B^2+B+B ≤ wordBound B := by
  unfold wordBound
  repeat' apply And.intro
  all_goals nlinarith [Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2)]

private theorem geometry_bound {w B start len block step : ℕ} (hstart : start ≤ 2*B^2)
    (hlen : len ≤ B) (hb : 0 < block) (hblock : block ≤ B) (hstep : step ≤ B)
    (room : wordBound B < 2^w) :
    EndpointsFit w start len block step ∧
      B + max start ((start/block+step)*block) < 2^w ∧ start/block+step ≤ 2*B^2+B := by
  have hi := Nat.add_le_add ((Nat.div_le_self start block).trans hstart) hstep
  have hl := Nat.mul_le_mul hi hblock
  obtain ⟨hp,hq,_,_⟩ := poly_bound B
  refine ⟨⟨hb,hi.trans_lt (hp.trans_lt room),?_,?_⟩,?_,hi⟩ <;> omega

/-- The test used by the native traversal follows for every candidate from one
quartic address bound. There is no hypothesis about an execution or a trace. -/
theorem candidates_fit {d : Layout} {w B pb lb : ℕ} {pp lp : ℕ → ℕ × ℕ}
    (size : Sizes d pb lb pp lp B) (tailPos : 0 < d.literal/2) (blockPos : 0 < d.block)
    (room : wordBound B < 2^w) (i : ℕ) (hi : i < d.candidates) :
    if i < 2*d.entries then LayoutFitsPrivate d w pb pp i else LayoutFitsLive d w lb lp i := by
  have hI := hi.le.trans size.candidates
  obtain ⟨_,_,address,_⟩ := poly_bound B
  by_cases h : i < 2*d.entries
  · rw [ite_eq_left h]
    let j := i/2
    let start := j*d.description
    have hj : j ≤ B := (Nat.div_le_self ..).trans hI
    have hs : start ≤ 2*B^2 := by
      have := Nat.mul_le_mul hj size.description
      dsimp only [start]; rw [sq]; omega
    have ht : d.literal/2 ≤ B := (Nat.div_le_self ..).trans size.literal
    obtain ⟨ends,off,_⟩ := geometry_bound hs size.description tailPos ht ((Nat.mod_le i 2).trans hI) room
    have a : pb+j*2+1 < 2^w := by
      have hp := size.bases.1
      omega
    have hd := size.offsets.1 j hj
    have hl := size.literal
    exact ⟨ends,a,(Nat.add_le_add_right hl _).trans_lt off,(Nat.add_le_add_right hd _).trans_lt off⟩
  · rw [ite_eq_right h]
    let j := i-2*d.entries
    let k := d.literal/d.block+2
    let u := j/k
    let a := u/d.fields
    let t := a/d.processors
    let p := a%d.processors
    let f := u%d.fields
    let start := p*d.stride+f*(d.literal+(d.teams-1)*d.link)
    let site := start/d.block+j%k
    let entry := t*d.sites+site
    have hj : j ≤ B := (Nat.sub_le ..).trans hI
    have hu : u ≤ B := (Nat.div_le_self ..).trans hj
    have ha : a ≤ B := (Nat.div_le_self ..).trans hu
    have ht : t ≤ B := (Nat.div_le_self ..).trans ha
    have hproc : p ≤ B := (Nat.mod_le ..).trans ha
    have hf : f ≤ B := (Nat.mod_le ..).trans hu
    have hstart : start ≤ 2*B^2 := by
      have hl := Nat.mul_le_mul hproc size.stride
      have hr := Nat.mul_le_mul hf size.extraStart
      dsimp only [start]; rw [sq]; omega
    obtain ⟨ends,off,hsite⟩ := geometry_bound hstart size.literal blockPos size.block ((Nat.mod_le ..).trans hj) room
    have he : entry ≤ B^2+(2*B^2+B) := by
      dsimp only [entry,site]
      rw [sq]
      simpa only [sq] using Nat.add_le_add (Nat.mul_le_mul ht size.sites) hsite
    have hd := size.offsets.2 entry he
    have hl := size.bases.2
    refine ⟨ends,by change lb+entry*2+1 < 2^w; omega,?_⟩
    exact (Nat.add_le_add hd (Nat.sub_le ..)).trans_lt off

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryNative
section
/-! # Native execution and uniqueness of the populated delivery table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- For a sufficiently large word and disjoint placement tables, the actual signed native
machine accepts the directory construction uniquely. It publishes the required ordered
intervals, makes no guesses, and adds only positive signs. The tick cost is at most a
constant per team/site in the sparse grid. -/
theorem native_directory {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (B : ℕ) :
    let d := frameLayout (readings pub) (readings m)
    let f := frameField (readings pub) (readings m)
    let pp := placement (readings m) (f 64)
    let lp := placement (readings m) (f 65)
    let rows := d.directory pp lp
    0 < d.teams → 0 < d.processors → 0 < d.block → 0 < d.literal/2 →
    d.fields ≤ 2 → d.processors*d.literal ≤ d.sites*d.block → d.processors ≤ d.sites →
    d.entries ≤ d.teams*d.sites → Sizes d (f 64) (f 65) pp lp B →
    wordBound B < 2^w → (pub 0).val+70 < f 8 → f 8+7*d.candidates ≤ f 64 →
    f 8+7*d.candidates ≤ f 65 →
    ∃ es t, Runs pub macros program s m es t (publish m (pub 0).val (f 8) rows) ∧
      traceCost es ≤ setup.slots + (candidate.slots+19)*(8*(d.teams*d.sites)) + 8 ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus) ∧
      (∀ bits fs, TeamRAM.execute (program.program.fetch pub macros) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices) := by
  intro d f pp lp rows ht hr hb htail hfields capacity sites entries sz wordRoom before privateRoom liveRoom
  have small : B ≤ wordBound B := by
    unfold wordBound
    nlinarith [Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2)]
  have bound : d.stride < 2^w := sz.stride.trans_lt (small.trans_lt wordRoom)
  have room : f 8 + 7*d.candidates < 2^w :=
    privateRoom.trans_lt (sz.bases.1.trans_lt (small.trans_lt wordRoom))
  obtain ⟨es,t,run,ct⟩ := program_runs pub macros s m ht hr hb before bound room privateRoom liveRoom
    (candidates_fit sz htail hb wordRoom)
  have cost := d.candidates_le hb hfields capacity sites entries
  refine ⟨es,t,run,?_,run.unsigned_events (by decide),fun bits fs => ?_⟩
  · exact ct.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _) _)
  · rw [Code.execute_iff_runs (by decide : program.withoutAccept = true)]
    constructor
    · rintro ⟨⟨u,mu,r⟩,hbits⟩
      obtain ⟨rfl,_,_⟩ := r.unique_of_deterministic deterministic run
      exact ⟨rfl,hbits.symm⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨⟨t,_,run⟩,rfl⟩

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryOccupiedRoom
section
/-! # Native directory safety on its real private and live entries

A terminal candidate may fetch two words beyond a team's site interval. Its start is then
at the candidate block boundary, its destination displacement is zero, and its width is
zero. The machine consequently handles arbitrary words at unused addresses. Only the
actual private and live placement offsets require a polynomial size bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM
open scoped Classical

/-- A common bound formed from public scalar dimensions, the true placement bases, and the
maximum occupied receiving offset. -/
def placementBound (d : Layout) (pb lb extent : ℕ) :=
  d.candidates+d.literal+d.description+d.block+d.sites+d.stride+
    (d.literal+(d.teams-1)*d.link)+pb+lb+extent

def limited (p : ℕ → ℕ × ℕ) (count i : ℕ) := if i < count then p i else (0,0)

theorem limitedSizes (d : Layout) (pb lb extent : ℕ) (pp lp : ℕ → ℕ × ℕ)
    (privateRoom : ∀ j < d.entries, (pp j).2 ≤ extent)
    (liveRoom : ∀ a < d.teams*d.sites, (lp a).2 ≤ extent) :
    Sizes d pb lb (limited pp d.entries) (limited lp (d.teams*d.sites)) (placementBound d pb lb extent) := by
  unfold placementBound
  constructor
  case offsets =>
    constructor
    · intro j _
      by_cases h : j<d.entries
      · simp only [limited,h,ite_true]
        have := privateRoom j h
        omega
      · simp [limited,h]
    · intro a _
      by_cases h : a<d.teams*d.sites
      · simp only [limited,h,ite_true]
        have := liveRoom a h
        omega
      · simp [limited,h]
  all_goals omega

private theorem fieldStart_le (d : Layout) (bounds : d.DestinationBounds) (p f : ℕ)
    (hp : p < d.processors) (hf : f < d.fields) :
    p*d.stride + f*(d.literal+(d.teams-1)*d.link) ≤ d.sites*d.block := by
  have last : f*(d.literal+(d.teams-1)*d.link) ≤ d.stride := by
    have cases : f=0 ∨ (f=1 ∧ d.fields=2) := by have := bounds.fields; omega
    rcases cases with h|⟨h,hf⟩
    · simp [h]
    · simp [h,hf,Layout.stride,Nat.two_mul]
  have limit := Nat.mul_le_mul_right d.stride hp
  rw [Nat.succ_mul] at limit
  exact ((Nat.add_le_add_left last _).trans limit).trans bounds.room

private theorem fieldTeam_lt (d : Layout) {i : ℕ} (hi : i < d.candidates) (live : 2*d.entries ≤ i)
    (hp : 0 < d.processors) (hf : 0 < d.fields) :
    ((i-2*d.entries)/(d.literal/d.block+2)/d.fields)/d.processors < d.teams := by
  have step : 0 < d.literal/d.block+2 := Nat.zero_lt_succ _
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  apply (Nat.div_lt_iff_lt_mul hf).mpr
  apply (Nat.div_lt_iff_lt_mul step).mpr
  change i < 2*d.entries + d.teams*d.processors*d.fields*(d.literal/d.block+2) at hi
  omega

/-- The complete candidate loop is safe in actual word memory. The hypotheses on fetched
offsets apply to just the occupied placement table entries, even for the final empty slices. -/
theorem occupied_candidates_fit {d : Layout} {w pb lb extent : ℕ} (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (privateRoom : ∀ j < d.entries, (pp j).2 ≤ extent)
    (liveRoom : ∀ a < d.teams*d.sites, (lp a).2 ≤ extent)
    (word : ∀ a, (lp a).2 < 2^w) (room : wordBound (placementBound d pb lb extent) < 2^w)
    (i : ℕ) (hi : i < d.candidates) :
    if i < 2*d.entries then LayoutFitsPrivate d w pb pp i else LayoutFitsLive d w lb lp i := by
  have clipped := candidates_fit (limitedSizes d pb lb extent pp lp privateRoom liveRoom)
    bounds.tail bounds.block room i hi
  by_cases priv : i < 2*d.entries
  · have hj : i/2 < d.entries := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by omega)
    simpa only [priv,ite_true,LayoutFitsPrivate,limited,hj] using clipped
  · simp only [priv,ite_false,LayoutFitsLive] at clipped ⊢
    let j := i-2*d.entries
    let pieces := d.literal/d.block+2
    let u := j/pieces
    let a := u/d.fields
    let team := a/d.processors
    let start := (a%d.processors)*d.stride+(u%d.fields)*(d.literal+(d.teams-1)*d.link)
    let site := start/d.block+j%pieces
    let entry := team*d.sites+site
    change EndpointsFit w start d.literal d.block (j%pieces) ∧ lb+entry*2+1 < 2^w ∧
      (limited lp (d.teams*d.sites) entry).2+(max start (site*d.block)-site*d.block) < 2^w at clipped
    refine ⟨clipped.1,clipped.2.1,?_⟩
    change (lp entry).2+(max start (site*d.block)-site*d.block) < 2^w
    by_cases inside : entry < d.teams*d.sites
    · simpa only [limited,inside,ite_true] using clipped.2.2
    · have ht : team < d.teams := fieldTeam_lt d hi (by omega) bounds.processors fields
      have hs : d.sites ≤ site := by
        have h := Nat.mul_le_mul_right d.sites ht
        rw [Nat.succ_mul] at h
        dsimp only [entry] at inside
        omega
      have startRoom : start ≤ site*d.block :=
        (fieldStart_le d bounds _ _ (Nat.mod_lt _ bounds.processors) (Nat.mod_lt _ fields)).trans
          (Nat.mul_le_mul_right _ hs)
      simpa only [max_eq_right startRoom,Nat.sub_self,Nat.add_zero] using word entry

/-- Four operand-width multiples and ten extra bits suffice for the quartic intermediate
bound, including the entire private and live address space. -/
theorem placement_word_room {B b W : ℕ} (bound : B < 2^b) (wide : 4*b+6 ≤ W) :
    wordBound B < 2^W := by
  have h := Nat.pow_le_pow_left (show B+1 ≤ 2^b by omega) 4
  have eq : (2^b)^4 = 2^(4*b) := by rw [←pow_mul,Nat.mul_comm]
  have half : 32*(2^(4*b)) < 2^(4*b+6) := by rw [pow_add]; have := Nat.two_pow_pos (4*b); norm_num; omega
  exact ((Nat.mul_le_mul_left 32 (h.trans_eq eq)).trans_lt half).trans_le (Nat.pow_le_pow_right (by decide) wide)

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P047
section


-- ORIGINAL MODULE OAI.Fused.B0250
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISAOffsetControl
section
/-! # Native cursor operations and the terminal store of an oriented leg -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {l : TableLayout} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

private theorem ready_update (st : NatState) (hd : l.ready st) {d : Reg} (h : 12 < d.val)
    (v : ℕ) (mem : ℕ → ℕ) : l.ready ⟨Function.update st.reg d v, mem⟩ := by
  intro j hj
  have hne : j ≠ d := fun he => by subst j; omega
  exact (Function.update_of_ne hne ..).trans (hd j hj)

/-- Reset a loop cursor using the protected zero register. -/
theorem reset_cursor (d : Reg) (hd : 12 < d.val) (s : Bank w) (m : Memory w)
    (h : l.ready (.ofWords s m)) :
    BoundedRun pub macros (.copy d 0) s m 1 (fun z =>
      l.ready z ∧ z.reg d = 0 ∧ (∀ i, i ≠ d → z.reg i = (readings s) i) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have h₀ : st.reg 0 = 0 := h 0 (by decide)
  apply ((Code.copy d 0).runFixed pub macros s m trivial).mono le_rfl
  intro z hz
  rw [hz]
  exact ⟨ready_update st h hd _ _, (Function.update_self ..).trans h₀,
    fun i hi => Function.update_of_ne hi .., rfl⟩

/-- Increment a loop cursor using the protected one register. -/
theorem advance_cursor (d : Reg) (hd : 12 < d.val) (s : Bank w) (m : Memory w) (i : ℕ)
    (h : l.ready (.ofWords s m)) (hi : (readings s) d = i) (hfit : i+1 < 2^w) :
    BoundedRun pub macros (.binary .add d d 1) s m 1 (fun z =>
      l.ready z ∧ z.reg d = i+1 ∧ (∀ j, j ≠ d → z.reg j = (readings s) j) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have h₁ : st.reg 1 = 1 := h 1 (by decide)
  have hreg : st.reg d = i := hi
  have val : addressOp .add (st.reg d) (st.reg 1) = i+1 := by rw [hreg,h₁]; rfl
  have safe : (Code.binary .add d d 1).fixedSafe w (readings pub) st := by
    change st.reg d + st.reg 1 < 2^w
    simpa only [hreg,h₁] using hfit
  apply ((Code.binary .add d d 1).runFixed pub macros s m safe).mono le_rfl
  intro z hz
  rw [hz]
  exact ⟨ready_update st h hd _ _, (Function.update_self ..).trans val,
    fun j hj => Function.update_of_ne hj .., rfl⟩

/-- Compute the pair address, write the terminal prefix, and advance the relay cursor. -/
def legTail : Code := .block [pairAddress 25 21 22 3 10, .store 25 20, .binary .add 22 22 1]

/-- The terminal pair store of one complete partner scan. -/
theorem legTail_image (s : Bank w) (m : Memory w) {u v sum : ℕ}
    (h : l.ready (.ofWords s m)) (alloc : l.Allocated w) (hu : u < l.teams) (hv : v < l.teams)
    (h21 : (readings s) 21 = u) (h22 : (readings s) 22 = v) (h20 : (readings s) 20 = sum) :
    BoundedRun pub macros legTail s m legTail.slots (fun z =>
      l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v+1 ∧
        z.mem = Function.update (readings m) (pairIndex l.used l.teams u v) sum) := by
  let st := NatState.ofWords s m
  have h3 : st.reg 3 = l.teams := h 3 (by decide)
  have h10 : st.reg 10 = l.used := h 10 (by decide)
  have h1 : st.reg 1 = 1 := h 1 (by decide)
  have h₂₁ : st.reg 21 = u := h21
  have h₂₂ : st.reg 22 = v := h22
  have h₂₀ : st.reg 20 = sum := h20
  have hp := alloc.address (used_contains hu hv)
  change u*l.teams+v+l.used < 2^w at hp
  have hs : v+1 < 2^w := (show v+1 ≤ l.teams from hv).trans_lt alloc.teamsFit
  have safe : legTail.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [legTail, Code.block, pairAddress, Code.fixedSafe,
      Code.fixedEval, Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp,
      h₂₁,h₂₂,h3,h10,h1]
    omega
  apply (legTail.runFixed pub macros s m safe).mono le_rfl
  intro z hz
  rw [hz]
  constructor
  · intro j hj
    have h₂₅ : j ≠ 25 := fun he => by subst j; norm_num at hj
    have h₂₂' : j ≠ 22 := fun he => by subst j; norm_num at hj
    simpa (config := {decide := true}) only [legTail, Code.block, pairAddress, Code.fixedEval, Code.evalNat,
      Function.update_of_ne h₂₅, Function.update_of_ne h₂₂'] using h j hj
  · change (legTail.fixedEval (readings pub) st).reg 21 = _ ∧
      (legTail.fixedEval (readings pub) st).reg 22 = _ ∧ (legTail.fixedEval (readings pub) st).mem = _
    simp (config := {decide := true}) [legTail, Code.block, pairAddress, pairIndex, Code.fixedEval,
      Code.evalNat, addressOp, h₂₁,h₂₂,h₂₀,h3,h10,h1,st]
    rfl

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAOffsetLoops
section
/-! # Iterating the partner-prefix calculation over all three team coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The single-partner instruction fragment returns the next prefix and cursor and
writes precisely the prefix at the current triple address. -/
def PartnerKernel {w : ℕ} (l : TableLayout) (row : ℕ → TableRow)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) : Prop :=
  ∀ (u v j : ℕ), u < l.teams → v < l.teams → j < l.teams → ∀ (s : Bank w) (m : Memory w),
    l.ready (.ofWords s m) → (∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i) →
    readings s 21 = u → readings s 22 = v → readings s 23 = j →
    readings s 20 = l.legPrefix row u v j →
    BoundedRun pub macros tabulatePartner s m tabulatePartner.slots (fun z =>
      l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v ∧ z.reg 23 = j+1 ∧
        z.reg 20 = l.legPrefix row u v (j+1) ∧
        z.mem = Function.update (readings m) (tripleIndex l.offsets l.teams u v j) (l.legPrefix row u v j))

variable {w : ℕ} {l : TableLayout} {row : ℕ → TableRow} {old : ℕ → ℕ}
  {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private def Inner (l : TableLayout) (row : ℕ → TableRow) (old : ℕ → ℕ) (u v j : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v ∧ z.reg 23 = j ∧ z.reg 20 = l.legPrefix row u v j ∧
    OffsetMemory l row old z.mem ((u*l.teams+v)*l.teams+j) (u*l.teams+v)

private def Middle (l : TableLayout) (row : ℕ → TableRow) (old : ℕ → ℕ) (u v : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v ∧
    OffsetMemory l row old z.mem ((u*l.teams+v)*l.teams) (u*l.teams+v)

private def Outer (l : TableLayout) (row : ℕ → TableRow) (old : ℕ → ℕ) (u : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.reg 21 = u ∧ OffsetMemory l row old z.mem (u*l.teams*l.teams) (u*l.teams)

private theorem inner_run (ha : l.Allocated w)
    (hwidth : ∀ i < l.teams^2, old (l.widths+i) = l.pairWidth row l.count i)
    (step : PartnerKernel l row pub macros) {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams)
    (s : Bank w) (m : Memory w) (h : Inner l row old u v 0 (.ofWords s m)) :
    BoundedRun pub macros (.whileLt 23 3 tabulatePartner) s m
      (l.teams*(tabulatePartner.slots+1)+1) (Inner l row old u v l.teams) := by
  have inc (j : ℕ) (hj : j < l.teams) (t : Bank w) (mt : Memory w)
      (inv : Inner l row old u v j (.ofWords t mt)) :
      BoundedRun pub macros tabulatePartner t mt tabulatePartner.slots (Inner l row old u v (j+1)) := by
    obtain ⟨hr,hr21,hr22,hr23,hr20,hm⟩ := inv
    have hw i hi := (hm.width ha hi).trans (hwidth i hi)
    apply (step u v j hu hv hj t mt hr hw hr21 hr22 hr23 hr20).mono le_rfl
    rintro z ⟨hready,h21,h22,h23,h20,hmem⟩
    refine ⟨hready,h21,h22,h23,h20,?_⟩
    rw [hmem]
    simpa only [NatState.ofWords, Nat.add_assoc] using hm.store_front hu hv hj ha
  exact run_counted_loop pub macros 23 3 _ l.teams tabulatePartner.slots (Inner l row old u v)
    (fun _ _ hi => ⟨hi.2.2.2.1, hi.1 3 (by decide)⟩) inc 0 (Nat.zero_le _) s m h

/-- Time allowance for processing one oriented pair of teams, including both loop resets. -/
def legCost (R : ℕ) := 1+(1+((R*(tabulatePartner.slots+1)+1)+legTail.slots))

private theorem leg_run (ha : l.Allocated w)
    (hwidth : ∀ i < l.teams^2, old (l.widths+i) = l.pairWidth row l.count i)
    (step : PartnerKernel l row pub macros) {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams)
    (s : Bank w) (m : Memory w) (h : Middle l row old u v (.ofWords s m)) :
    BoundedRun pub macros tabulateLeg s m (legCost l.teams) (Middle l row old u (v+1)) := by
  obtain ⟨hr,h21,h22,hm⟩ := h
  apply (reset_cursor pub macros 20 (by decide) s m hr).seq
  rintro t mt ⟨hr',h20,p₁,m₁⟩
  apply (reset_cursor pub macros 23 (by decide) t mt hr').seq
  rintro t' mt' ⟨hr'',h23,p₂,m₂⟩
  have i21 := (p₂ 21 (by decide)).trans ((p₁ 21 (by decide)).trans h21)
  have i22 := (p₂ 22 (by decide)).trans ((p₁ 22 (by decide)).trans h22)
  have start : Inner l row old u v 0 (.ofWords t' mt') := by
    refine ⟨hr'',i21,i22,h23,?_,?_⟩
    · simpa [TableLayout.legPrefix] using (p₂ 20 (by decide)).trans h20
    · change OffsetMemory l row old (readings mt') _ _
      change readings mt' = readings mt at m₂
      change readings mt = readings m at m₁
      rw [Nat.add_zero, m₂, m₁]
      exact hm
  apply (inner_run ha hwidth step hu hv t' mt' start).seq
  rintro t₁ m₃ ⟨hr₁,h₂₁,h₂₂,_,h₂₀,hm₁⟩
  apply (legTail_image pub macros t₁ m₃ hr₁ ha hu hv h₂₁ h₂₂ h₂₀).mono le_rfl
  rintro z ⟨hrz,rz21,rz22,mz⟩
  refine ⟨hrz,rz21,rz22,?_⟩
  rw [mz, ← Nat.add_assoc, Nat.add_mul, Nat.one_mul]
  exact hm₁.store_total hu hv ha

private def oneEndpoint : Code := .block [.copy 22 0, .whileLt 22 3 tabulateLeg, .binary .add 21 21 1]

/-- Tick allowance for completing all relays of one endpoint. -/
def endpointCost (R : ℕ) := 1+((R*(legCost R+1)+1)+1)

private theorem endpoint_run (ha : l.Allocated w)
    (hwidth : ∀ i < l.teams^2, old (l.widths+i) = l.pairWidth row l.count i)
    (step : PartnerKernel l row pub macros) {u : ℕ} (hu : u < l.teams)
    (s : Bank w) (m : Memory w) (h : Outer l row old u (.ofWords s m)) :
    BoundedRun pub macros oneEndpoint s m (endpointCost l.teams) (Outer l row old (u+1)) := by
  obtain ⟨hr,h21,hm⟩ := h
  apply (reset_cursor pub macros 22 (by decide) s m hr).seq
  rintro t mt ⟨hr',h22,p₁,m₁⟩
  have start : Middle l row old u 0 (.ofWords t mt) := by
    refine ⟨hr', (p₁ 21 (by decide)).trans h21, h22, ?_⟩
    change OffsetMemory l row old (readings mt) _ _
    change readings mt = readings m at m₁
    rw [m₁]
    simpa only [Nat.add_zero,NatState.ofWords] using hm
  have loop := run_counted_loop pub macros 22 3 tabulateLeg l.teams (legCost l.teams)
    (Middle l row old u) (fun _ _ z => ⟨z.2.2.1,z.1 3 (by decide)⟩)
    (fun _ hv _ _ z => leg_run ha hwidth step hu hv _ _ z) 0 (Nat.zero_le _) t mt start
  apply loop.seq
  rintro t' mt' ⟨hr'',h₂₁,_,hm'⟩
  apply (advance_cursor pub macros 21 (by decide) t' mt' u hr'' h₂₁
    (lt_of_le_of_lt (show u+1 ≤ l.teams from hu) ha.teamsFit)).mono le_rfl
  rintro z ⟨hrz,rz,_,mz⟩
  refine ⟨hrz,rz,?_⟩
  rw [mz,Nat.add_mul,Nat.one_mul]
  exact hm'

/-- End-to-end native iteration of the certified one-partner instruction block,
with both output tables complete and all other words preserved. -/
theorem offsetPass_of_partnerKernel (s : Bank w) (m : Memory w) (ha : l.Allocated w)
    (hready : l.ready (.ofWords s m))
    (hwidth : ∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i)
    (step : PartnerKernel l row pub macros) :
    BoundedRun pub macros offsetPass s m (128*(l.teams+1)^3) (fun z =>
      l.ready z ∧ (∀ u < l.teams, ∀ v < l.teams, ∀ j < l.teams,
        z.mem (tripleIndex l.offsets l.teams u v j) = l.legPrefix row u v j) ∧
      (∀ u < l.teams, ∀ v < l.teams,
        z.mem (pairIndex l.used l.teams u v) = l.legPrefix row u v l.teams) ∧
      ∀ i, ¬l.contains .offsets i → ¬l.contains .used i → z.mem i = readings m i) := by
  let old := readings m
  have r := (reset_cursor pub macros 21 (by decide) s m hready).seq (Q := Outer l row old l.teams)
    (b := Code.whileLt 21 3 oneEndpoint) (t := l.teams*(endpointCost l.teams+1)+1) (by
      rintro t mt ⟨hr,h21,_,hm⟩
      have start : Outer l row old 0 (.ofWords t mt) := by
        refine ⟨hr,h21,?_⟩
        change OffsetMemory l row old (readings mt) _ _
        change readings mt = readings m at hm
        simpa [hm,old] using (OffsetMemory.empty (l := l) (row := row) (old := readings m))
      exact run_counted_loop pub macros 21 3 oneEndpoint l.teams (endpointCost l.teams)
        (Outer l row old) (fun _ _ z => ⟨z.2.1,z.1 3 (by decide)⟩)
        (fun _ hu _ _ z => endpoint_run ha hwidth step hu _ _ z) 0 (Nat.zero_le _) t mt start)
  apply r.mono
  · have hp : tabulatePartner.slots ≤ 100 := by decide
    have ht : legTail.slots ≤ 10 := by decide
    dsimp only [endpointCost,legCost]
    nlinarith only [Nat.mul_le_mul_left (l.teams^3) hp, Nat.mul_le_mul_left (l.teams^2) ht]
  · rintro z ⟨hr,_,hm⟩
    refine ⟨hr,fun u hu v hv j hj => hm.front u hu v hv j hj ?_,
      fun u hu v hv => hm.total u hu v hv ?_,hm.other⟩
    · simpa [pow_succ] using tripleKey_bound hu hv hj
    · simpa [pow_two] using pairKey_bound hu hv

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISARelayLoops
section
/-! # The triangular enumeration of the physical relay program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM Finset

/-- Registers and memory retained between adjacent endpoint pairs. -/
def RelayState (l : TableLayout) (mem : ℕ → ℕ) (relay u : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.mem = mem ∧ z.reg 21 = u ∧ z.reg 22 = relay

/-- The positive natural length used for each local quotient loop is computed
by the fixed scheduler code on the caller's own public width table. -/
def RelayLengthRuns {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (l : TableLayout)
    (mem : ℕ → ℕ) (relay : ℕ) (len : ℕ → ℕ → ℕ) : Prop :=
  ∀ u < l.teams, ∀ y < l.teams, ∀ s m, RelayState l mem relay u (.ofWords s m) → readings s 23 = y →
    BoundedRun pub macros scheduledLengthWord s m scheduledLengthWord.slots
      (fun z => RelayState l mem relay u z ∧ z.reg 23 = y ∧ z.reg 28 = len u y)

/-- Cost of one iteration at a pair of endpoints. -/
def relayPairCost (n : ℕ) : ℕ := scheduledLengthWord.slots + (n * (relayBody.slots+1) + 2) + 1

/-- Cost of processing all upper-triangular pairs with the same first endpoint. -/
def relayRowCost (R : ℕ) (len : ℕ → ℕ → ℕ) (u : ℕ) : ℕ :=
  1 + ((∑ y ∈ Ico (u+1) R, (relayPairCost (len u y) + 1)) + 1) + 1

/-- Physical trace allowance including setup, both endpoint counters, all loop
guards and the actual quotient comparisons. -/
def relayCheckCost (R : ℕ) (len : ℕ → ℕ → ℕ) : ℕ :=
  tableSetup.slots + 4 + 1 + ((∑ u ∈ Ico 0 R, (relayRowCost R len u + 1)) + 1)

/-- Occupied physical leg words of every unordered pair agree at this relay. -/
def RelayChecks (R : ℕ) (len : ℕ → ℕ → ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) (v : ℕ) : Prop :=
  ∀ u < R, ∀ y, u < y → y < R → ∀ q < len u y, RelayWordAgrees pub mem u v y q

/-- Space for the two addresses actually accessed at each occupied quotient. -/
def RelayRooms (w R : ℕ) (len : ℕ → ℕ → ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) (v : ℕ) : Prop :=
  ∀ u < R, ∀ y, u < y → y < R → ∀ q < len u y,
    LegRoom w pub mem u v y q ∧ LegRoom w pub mem y v u q

private def pairCheck : Code := .block [scheduledLengthWord,compareRelayPositions,.binary .add 23 23 1]
private def rowCheck : Code := .block [.binary .add 23 21 1,.whileLt 23 3 pairCheck,.binary .add 21 21 1]

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    {l : TableLayout} (al : l.Allocated w) {mem : ℕ → ℕ} {v : ℕ} {len : ℕ → ℕ → ℕ}
    (lengths : RelayLengthRuns pub macros l mem v len) (room : RelayRooms w l.teams len (readings pub) mem v)

include al lengths room

private theorem pair_test {u y : ℕ} (hu : u < l.teams) (hy : y < l.teams) (huy : u < y)
    (s : Bank w) (m : Memory w) (h : RelayState l mem v u (.ofWords s m)) (cur : readings s 23 = y) :
    TestRun pub macros pairCheck s m (relayPairCost (len u y))
      (∀ q < len u y, RelayWordAgrees (readings pub) mem u v y q)
      (fun z => RelayState l mem v u z ∧ z.reg 23 = y+1) := by
  let Q z := RelayState l mem v u z ∧ z.reg 23 = y ∧ z.reg 28 = len u y
  have first := (lengths u hu y hy s m h cur).asTest (by decide)
  have next (t : Bank w) (mt : Memory w) (hs : Q (.ofWords t mt)) := by
    have r21 : (t 21).val = u := hs.1.2.2.1
    have r22 : (t 22).val = v := hs.1.2.2.2
    have r23 : (t 23).val = y := hs.2.1
    have r28 : (t 28).val = len u y := hs.2.2
    have mm : readings mt = mem := hs.1.2.1
    have fit : ∀ q < (t 28).val,
        LegRoom w (readings pub) (readings mt) (t 21).val (t 22).val (t 23).val q ∧
        LegRoom w (readings pub) (readings mt) (t 23).val (t 22).val (t 21).val q := by
      rw [r21,r22,r23,r28,mm]; exact room u hu y huy hy
    have test := compareRelayPositions_test pub macros t mt (hs.1.1 0 (by decide))
      (hs.1.1 1 (by decide)) (hs.1.1 2 (by decide)) fit
    refine test.mono (cost' := len u y * (relayBody.slots+1)+2)
      (ok' := ∀ q < len u y, RelayWordAgrees (readings pub) mem u v y q)
      (Q := fun z => RelayState l mem v u z ∧ z.reg 23 = y) (by rw [r28]) (by rw [r28,r21,r22,r23,mm]) ?_
    intro z hz
    have unchanged (i : Reg) (hi : i.val ≤ 12) : z.reg i = readings t i := by
      apply hz.keep i (by omega) <;> rintro rfl <;> norm_num at hi
    exact ⟨⟨fun i hi => (unchanged i hi).trans (hs.1.1 i hi), hz.memory.trans mm,
      (hz.keep 21 (by decide) (by decide) (by decide) (by decide)).trans r21,
      (hz.keep 22 (by decide) (by decide) (by decide) (by decide)).trans r22⟩,
      (hz.keep 23 (by decide) (by decide) (by decide) (by decide)).trans r23⟩
  have inc (t : Bank w) (mt : Memory w) (hs : RelayState l mem v u (.ofWords t mt) ∧ readings t 23 = y) := by
    have step := (advance_cursor pub macros 23 (by decide) t mt y hs.1.1 hs.2 (Nat.lt_of_le_of_lt hy al.teamsFit)).asTest rfl
    refine step.mono (Q := fun z => RelayState l mem v u z ∧ z.reg 23 = y+1) le_rfl Iff.rfl ?_
    rintro z ⟨ready,cur,kept,hm⟩
    exact ⟨⟨ready,hm.trans hs.1.2.1,(kept 21 (by decide)).trans hs.1.2.2.1,
      (kept 22 (by decide)).trans hs.1.2.2.2⟩,cur⟩
  apply (first.seq fun t mt hp => (next t mt hp).seq inc).mono
  · simp [relayPairCost, Nat.add_assoc]
  · simp
  · exact fun _ hp => hp

private theorem row_test {u : ℕ} (hu : u < l.teams) (s : Bank w) (m : Memory w)
    (h : RelayState l mem v u (.ofWords s m)) :
    TestRun pub macros rowCheck s m (relayRowCost l.teams len u)
      (∀ y, u < y → y < l.teams → ∀ q < len u y, RelayWordAgrees (readings pub) mem u v y q)
      (RelayState l mem v (u+1)) := by
  let I (i : ℕ) (z : NatState) := (RelayState l mem v u z ∧ z.reg 23 = i) ∧ u < i
  let a := Code.binary .add 23 21 1
  have r21 : readings s 21 = u := h.2.2.1
  have r1 : readings s 1 = 1 := h.1 1 (by decide)
  have safe : a.safeReadOnly w (readings pub) (readings m) (readings s) := by
    change readings s 21 + readings s 1 < 2^w
    rw [r21,r1]; exact Nat.lt_of_le_of_lt hu al.teamsFit
  obtain ⟨es,t,run,cap,vals⟩ := a.runReadOnly pub macros m s safe
  have first : BoundedRun pub macros a s m 1 (I (u+1)) := by
    have out := congrFun vals
    have keep (j : Reg) (hj : j ≠ 23) : readings t j = readings s j := by
      simpa [a,Code.evalNat,hj] using out j
    refine ⟨es,t,m,run,cap,⟨⟨⟨fun j hj => (keep j (by rintro rfl; norm_num at hj)).trans (h.1 j hj),
      h.2.1,(keep 21 (by decide)).trans r21,(keep 22 (by decide)).trans h.2.2.2⟩,?_⟩,Nat.lt_succ_self _⟩⟩
    change readings t 23 = u+1
    simpa [a,Code.evalNat,addressOp,r21,r1] using out 23
  have loop (z : Bank w) (mz : Memory w) (init : I (u+1) (.ofWords z mz)) :=
    test_counted_loop 23 3 pairCheck l.teams (fun j => relayPairCost (len u j))
      (fun j => ∀ q < len u j, RelayWordAgrees (readings pub) mem u v j q) I
      (fun _ _ hz => ⟨hz.1.2,hz.1.1.1 3 (by decide)⟩)
      (fun i hi z mz hz => (pair_test pub macros al lengths room hu hi hz.2 z mz hz.1.1 hz.1.2).mono le_rfl Iff.rfl
        (fun _ h => ⟨h,Nat.lt_succ_of_lt hz.2⟩))
      (u+1) hu z mz init
  have inc (z : Bank w) (mz : Memory w) (hz : I l.teams (.ofWords z mz)) := by
    have step := (advance_cursor pub macros 21 (by decide) z mz u hz.1.1.1 hz.1.1.2.2.1
      (Nat.lt_of_le_of_lt hu al.teamsFit)).asTest rfl
    refine step.mono (Q := RelayState l mem v (u+1)) le_rfl Iff.rfl ?_
    rintro t ⟨ready,cur,kept,hm⟩
    exact ⟨ready,hm.trans hz.1.1.2.1,cur,(kept 22 (by decide)).trans hz.1.1.2.2.2⟩
  apply ((first.asTest rfl).seq fun z mz hz => (loop z mz hz).seq inc).mono
  · simp [relayRowCost, Nat.add_assoc]
  · simp
  · exact fun _ hp => hp

omit lengths room in
private theorem actualLengths (row : ℕ → TableRow) (fit : l.RowsFit w row) (hv : v < l.teams)
    (widths : ∀ i < l.teams^2, mem (l.widths+i) = l.pairWidth row l.count i) :
    RelayLengthRuns pub macros l mem v (fun u y => l.partnerLength row u v y) := by
  intro u hu y hy s m h cur
  have hm : readings m = mem := h.2.1
  obtain ⟨es,t,r,cap,ready,val,kept⟩ := scheduledLengthWord_run l row pub macros s m al fit h.1
    hu hv hy h.2.2.1 h.2.2.2 cur (by rwa [hm])
  exact ⟨es,t,m,r,cap,⟨ready,hm,(kept 21 (by decide)).trans h.2.2.1,
    (kept 22 (by decide)).trans h.2.2.2⟩,(kept 23 (by decide)).trans cur,val⟩

omit lengths room in
/-- The whole native relay test accepts exactly the physical comparisons for
all upper-triangular pairs. Its actual word-sized inner length is computed
from the real width array, before inspecting the two legs. -/
theorem checkRelays_test (row : ℕ → TableRow) (s : Bank w) (m : Memory w)
    (fit : l.RowsFit w row) (base : (pub 0).val = l.frame) (fields : l.frameFields (readings m))
    (localTeam : frameField (readings pub) (readings m) 0 = v) (hv : v < l.teams)
    (widths : ∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i)
    (space : RelayRooms w l.teams (fun u y => l.partnerLength row u v y) (readings pub) (readings m) v) :
    let len := fun u y => l.partnerLength row u v y
    TestRun pub macros checkRelays s m (relayCheckCost l.teams len)
      (RelayChecks l.teams len (readings pub) (readings m) v) (RelayState l (readings m) v l.teams) := by
  let len := fun u y => l.partnerLength row u v y
  have length := actualLengths pub macros al row fit hv widths
  let I := RelayState l (readings m) v
  have setup := (run_tableSetup pub macros s m l al base fields).asTest (by decide)
  have frame (t : Bank w) (mt : Memory w) (hp : l.ready (.ofWords t mt) ∧ readings mt = readings m) :
      BoundedRun pub macros (readFrame 22 62 63 0) t mt 4
        (fun z => l.ready z ∧ z.mem = readings m ∧ z.reg 22 = v) := by
    have hs : (readFrame 22 62 63 0).safeReadOnly w (readings pub) (readings mt) (readings t) := by
      have hb := (pub 0).isLt
      simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
        addressOpFits,readings,hb]
    obtain ⟨es,z,r,cap,out⟩ := (readFrame 22 62 63 0).runReadOnly pub macros mt t hs
    refine ⟨es,z,mt,r,cap,fun j hj => (congrFun out j).trans
      (((readFrame 22 62 63 0).evalNat_protected _ _ _ (lo := 13) (by decide) j (by omega)).trans
        (hp.1 j hj)),hp.2,?_⟩
    change readings z 22 = v
    rw [out,readFrameFixed,Function.update_self,hp.2]
    exact localTeam
  have init (t : Bank w) (mt : Memory w)
      (hp : l.ready (.ofWords t mt) ∧ readings mt = readings m ∧ readings t 22 = v) :
      BoundedRun pub macros (.copy 21 0) t mt 1 (I 0) := by
    apply (reset_cursor pub macros 21 (by decide) t mt hp.1).mono le_rfl
    rintro z ⟨ready,cur,kept,mm⟩
    exact ⟨ready,mm.trans hp.2.1,cur,(kept 22 (by decide)).trans hp.2.2⟩
  have loop (t : Bank w) (mt : Memory w) (hp : I 0 (.ofWords t mt)) :=
    test_counted_loop 21 3 rowCheck l.teams (relayRowCost l.teams len)
      (fun u => ∀ y, u < y → y < l.teams → ∀ q < len u y, RelayWordAgrees (readings pub) (readings m) u v y q)
      I (fun _ _ hz => ⟨hz.2.2.1,hz.1 3 (by decide)⟩)
      (fun i hi t mt hz => row_test pub macros al length space hi t mt hz)
      0 (Nat.zero_le _) t mt hp
  apply (setup.seq fun t mt hz => ((frame t mt hz).asTest (by decide)).seq fun z mz hz' =>
    ((init z mz hz').asTest rfl).seq loop).mono
  · simp [relayCheckCost,Nat.add_assoc,len]
    omega
  · simp [RelayChecks,len]
  · exact fun _ hp => hp

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAOffsetPass
section
/-! # Certified native construction of the complete partner-offset table

The body computes the row-major address, stores the current prefix, executes
the scheduled-length quotient, checks the next prefix, and advances the cursor.
The three counted loops then construct the two output tables in cubic time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {l : TableLayout} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

private theorem triple_calc (s : Bank w) (m : Memory w) (h : l.ready (.ofWords s m))
    (al : l.Allocated w) {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams)
    (h21 : readings s 21 = u) (h22 : readings s 22 = v) (h23 : readings s 23 = j) :
    BoundedRun pub macros (tripleAddress 24 21 22 23 3 9) s m (tripleAddress 24 21 22 23 3 9).slots
      (fun z => z.reg 24 = tripleIndex l.offsets l.teams u v j ∧
        (∀ i : Reg, i.val < 24 → z.reg i = readings s i) ∧ z.mem = readings m) := by
  let c := tripleAddress 24 21 22 23 3 9
  have h3 : readings s 3 = l.teams := h 3 (by decide)
  have h9 : readings s 9 = l.offsets := h 9 (by decide)
  have hbound := al.address (offset_contains hu hv hj)
  change (u*l.teams+v)*l.teams+j+l.offsets < 2^w at hbound
  have hsquare : u*l.teams+v < 2^w := (pairKey_bound hu hv).trans al.square
  have safe : c.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [c, tripleAddress, Code.block, Code.evalNat, Code.safeReadOnly,
      addressOpFits, addressOp, h3,h9,h21,h22,h23]
    omega
  obtain ⟨es,t,r,ht,he⟩ := c.runReadOnly pub macros m s safe
  refine ⟨es,t,m,r,ht,?_,fun i hi => (congrFun he i).trans (c.evalNat_protected _ _ _
    (lo := 24) (by decide) i hi),rfl⟩
  change readings t 24 = _
  rw [he]
  simp (config := {decide := true}) [c,tripleAddress,tripleIndex,Code.block,Code.evalNat,addressOp,
    h3,h9,h21,h22,h23]

private def partnerTail : Code := .block [
  .binary .add 29 20 28, .ifLt 29 20 .reject .nop, .copy 20 29, .binary .add 23 23 1]

private theorem partnerTail_run (s : Bank w) (m : Memory w) (h : l.ready (.ofWords s m))
    {u v j pre len : ℕ} (hj : j < l.teams) (al : l.Allocated w)
    (h20 : readings s 20 = pre) (h21 : readings s 21 = u) (h22 : readings s 22 = v)
    (h23 : readings s 23 = j) (h28 : readings s 28 = len) (hfits : pre+len < 2^w) :
    BoundedRun pub macros partnerTail s m partnerTail.slots (fun z =>
      l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v ∧ z.reg 23 = j+1 ∧ z.reg 20 = pre+len ∧
        z.mem = readings m) := by
  have h1 : readings s 1 = 1 := h 1 (by decide)
  have hfitj := lt_of_le_of_lt (show j+1 ≤ l.teams from hj) al.teamsFit
  have safe : partnerTail.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [partnerTail,Code.block,Code.safeReadOnly,Code.evalNat,
      addressOpFits,addressOp,h20,h23,h28,h1,hfits,hfitj]
  obtain ⟨es,t,r,ht,he⟩ := partnerTail.runReadOnly pub macros m s safe
  refine ⟨es,t,m,r,ht,?_,?_,?_,?_,?_,rfl⟩
  · intro i hi
    exact (congrFun he i).trans ((partnerTail.evalNat_protected _ _ _
      (lo := 13) (by decide) i (by omega)).trans (h i hi))
  all_goals change readings t _ = _
  all_goals rw [he]
  all_goals simp (config := {decide := true}) [partnerTail,Code.block,Code.evalNat,addressOp,
    h20,h21,h22,h23,h28,h1]

/-- The exact native triple-address store and prefix update for one partner. -/
theorem tabulatePartner_kernel (row : ℕ → TableRow) (al : l.Allocated w) (fit : l.RowsFit w row) :
    PartnerKernel l row pub macros := by
  intro u v j hu hv hj s m h hw h21 h22 h23 h20
  let off := tripleIndex l.offsets l.teams u v j
  let pre := l.legPrefix row u v j
  let len := l.partnerLength row u v j
  have hn : l.legPrefix row u v (j+1) = pre+len := Finset.sum_range_succ ..
  have hfit : pre+len < 2^w := by
    rw [← hn]
    exact ((l.legPrefix_mono row u v hj).trans (l.legPrefix_le_sum row hu v)).trans_lt fit.widths
  apply (triple_calc pub macros s m h al hu hv hj h21 h22 h23).seq
  rintro t mt ⟨haddr,hkeep,hm⟩
  change readings t 24 = off at haddr
  change readings mt = readings m at hm
  have hr : l.ready (.ofWords t mt) := fun i hi => (hkeep i (by omega)).trans (h i hi)
  have t21 := (hkeep 21 (by decide)).trans h21
  have t22 := (hkeep 22 (by decide)).trans h22
  have t23 := (hkeep 23 (by decide)).trans h23
  have t20 := (hkeep 20 (by decide)).trans h20
  change readings t 20 = pre at t20
  apply ((Code.store 24 20).runFixed pub macros t mt trivial).seq
  intro t' mt' he
  have bank : readings t' = readings t := congrArg NatState.reg he
  have mem : readings mt' = Function.update (readings m) off pre := by
    have hmem := congrArg NatState.mem he
    change readings mt' = Function.update (readings mt) (readings t 24) (readings t 20) at hmem
    exact hmem.trans (by rw [hm,haddr,t20])
  have hw' (i : ℕ) (hi : i < l.teams^2) : readings mt' (l.widths+i) = l.pairWidth row l.count i := by
    have hne : l.widths+i ≠ off := fun eq => al.separate .offsets .widths off (by decide)
      (offset_contains hu hv hj) (eq ▸ l.contains_offset (a := .widths) hi)
    rw [mem, Function.update_of_ne hne, hw i hi]
  have hr' : l.ready (.ofWords t' mt') := fun i hi => (congrFun bank i).trans (hr i hi)
  obtain ⟨es,t'',r,cost,hr'',hlen,keep⟩ := scheduledLengthWord_run l row pub macros t' mt'
    al fit hr' hu hv hj ((congrFun bank 21).trans t21) ((congrFun bank 22).trans t22)
    ((congrFun bank 23).trans t23) hw'
  obtain ⟨fs,z,mz,tail,tc,hrz,rz21,rz22,rz23,rz20,mz'⟩ :=
    partnerTail_run pub macros t'' mt' hr'' hj al
      ((keep 20 (by decide)).trans ((congrFun bank 20).trans t20))
      ((keep 21 (by decide)).trans ((congrFun bank 21).trans t21))
      ((keep 22 (by decide)).trans ((congrFun bank 22).trans t22))
      ((keep 23 (by decide)).trans ((congrFun bank 23).trans t23)) hlen hfit
  refine ⟨_,z,mz,r.seq tail,?_,hrz,rz21,rz22,rz23,rz20.trans hn.symm,mz'.trans mem⟩
  exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost tc)

/-- The native offset pass computes all partner prefixes and oriented totals in
at most `128*(teams+1)^3` ticks, preserving every address outside the two arrays. -/
theorem offsetPass_image (l : TableLayout) (row : ℕ → TableRow) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (fit : l.RowsFit w row) (hr : l.ready (.ofWords s m))
    (hw : ∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i) :
    BoundedRun pub macros offsetPass s m (128*(l.teams+1)^3) (fun z =>
      l.ready z ∧ (∀ u < l.teams, ∀ v < l.teams, ∀ j < l.teams,
        z.mem (tripleIndex l.offsets l.teams u v j) = l.legPrefix row u v j) ∧
      (∀ u < l.teams, ∀ v < l.teams,
        z.mem (pairIndex l.used l.teams u v) = l.legPrefix row u v l.teams) ∧
      ∀ i, ¬l.contains .offsets i → ¬l.contains .used i → z.mem i = readings m i) :=
  offsetPass_of_partnerKernel s m al hr hw (tabulatePartner_kernel pub macros row al fit)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISARelayModel
section
/-!
# Typed meaning and cost of the physical relay checks

The scheduled word loops only visit the increasing half of the endpoint-pair
matrix. They check both copies of every typed hop routed through this team.
The number of occupied iterations is bounded by the exterior demand budget
plus the incomplete rounds for all endpoint pairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- Either orientation of a pair checks the same Boolean agreement. -/
theorem RelayWordAgrees.swap {pub : Arg → ℕ} {mem : ℕ → ℕ} {u v y q : ℕ}
    (h : RelayWordAgrees pub mem u v y q) : RelayWordAgrees pub mem y v u q :=
  ⟨h.1.symm,h.1 ▸ h.2⟩

/-- The scheduler's increasing endpoint traversal checks exactly the two physical
legs for each hop of the unordered demand list. -/
theorem relayChecks_iff_hops (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (v : Fin l.teams) (pub : Arg → ℕ) (mem : ℕ → ℕ) :
    RelayChecks l.teams (fun u j ↦ l.partnerLength row u v j) pub mem v ↔
      ∀ (u : Fin l.teams) (p : Routing.Hop hR (l.widthMatrix row) u v),
        RelayWordAgrees pub mem u v p.1 (p.2.val / (l.teams-2)) := by
  constructor
  · intro checks u p
    have ordered (x : Fin l.teams) (h : Routing.Hop hR (l.widthMatrix row) x v)
        (hx : x < h.1) : RelayWordAgrees pub mem x v h.1 (h.2.val / (l.teams-2)) := by
      apply checks x x.isLt h.1 hx h.1.isLt
      change h.2.val / (l.teams-2) < l.partnerLength row x v h.1
      rw [l.partnerLength_eq row x v h.1, ← Routing.ordinalEquiv_val hR x h.1 v _ h.2]
      exact (Routing.ordinalEquiv hR x h.1 v _ h.2).isLt
    rcases lt_trichotomy u p.1 with hl | he | hg
    · exact ordered u p hl
    · have hp := p.2.property
      simp only [Routing.pairBits, dite_eq_right (not_ne_iff.mpr he), notMem_empty] at hp
    · exact (ordered p.1 (Routing.otherHop hR (l.widthMatrix row) p) hg).swap
  · intro checks x hx y hxy hy q hq
    let u : Fin l.teams := ⟨x,hx⟩
    let j : Fin l.teams := ⟨y,hy⟩
    let e := Routing.ordinalEquiv hR u j v (Routing.demand (l.widthMatrix row) u j)
    let k : Fin (Routing.scheduledLength u j v (Routing.demand (l.widthMatrix row) u j)) :=
      ⟨q,(l.partnerLength_eq row u v j) ▸ hq⟩
    let p := e.symm k
    have eq := Routing.ordinalEquiv_val hR u j v _ p
    change (e (e.symm k)).val = p.val / (l.teams-2) at eq
    rw [e.apply_symm_apply] at eq
    change q = p.val / (l.teams-2) at eq
    rw [eq]
    exact checks u ⟨j,p⟩

/-- At a fixed relay the total number of occupied inner iterations is at most
the exterior budget plus one incomplete round per endpoint pair. -/
theorem relayIterations_le (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (v : Fin l.teams) (X : ℕ)
    (budget : ∀ u, ∑ j, Routing.demand (l.widthMatrix row) u j ≤ X / 64) :
    ∑ u ∈ Ico 0 l.teams, ∑ j ∈ Ico (u+1) l.teams, l.partnerLength row u v j ≤ X+l.teams^2 := by
  have one (u : Fin l.teams) :
      ∑ j ∈ Ico (u.val+1) l.teams, l.partnerLength row u v j ≤ X/(64*(l.teams-2))+l.teams := by
    calc
      _ ≤ ∑ j ∈ range l.teams, l.partnerLength row u v j := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun j hj ↦ mem_range.mpr (mem_Ico.mp hj).2
        · exact fun _ _ _ ↦ Nat.zero_le _
      _ = Routing.legLoad hR (l.widthMatrix row) u v := l.legPrefix_eq_legLoad row hR u v
      _ ≤ X/(64*(l.teams-2))+l.teams := by
        rw [← Nat.div_div_eq_div_mul]
        exact (Routing.legLoad_le hR _ u v).trans (Nat.add_le_add_right
          (Nat.div_le_div_right (budget u)) _)
  have denom : l.teams ≤ 64*(l.teams-2) := by omega
  have prod : l.teams * (X/(64*(l.teams-2))) ≤ X :=
    (Nat.mul_le_mul_right _ denom).trans (Nat.mul_div_le X _)
  calc
    _ = ∑ u : Fin l.teams, ∑ j ∈ Ico (u.val+1) l.teams, l.partnerLength row u v j := by
      rw [Nat.Ico_zero_eq_range]
      exact (Fin.sum_univ_eq_sum_range (fun u ↦ ∑ j ∈ Ico (u+1) l.teams, l.partnerLength row u v j) _).symm
    _ ≤ ∑ _u : Fin l.teams, (X/(64*(l.teams-2))+l.teams) := sum_le_sum fun u _ ↦ one u
    _ = l.teams * (X/(64*(l.teams-2))) + l.teams^2 := by simp [Nat.mul_add,pow_two]
    _ ≤ X+l.teams^2 := Nat.add_le_add_right prod _

/-- A single team's physical relay scan uses O(X+R²) native ticks, including
all zero-length pair scans and all guard ticks. -/
theorem relayCheckCost_le (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (v : Fin l.teams) (X : ℕ)
    (budget : ∀ u, ∑ j, Routing.demand (l.widthMatrix row) u j ≤ X/64) :
    relayCheckCost l.teams (fun u j ↦ l.partnerLength row u v j) ≤
      tableSetup.slots+6+l.teams*4+l.teams^2*(scheduledLengthWord.slots+4)+
        (X+l.teams^2)*(relayBody.slots+1) := by
  let len := fun (u j : ℕ) ↦ l.partnerLength row u v j
  let K := scheduledLengthWord.slots+4
  let B := relayBody.slots+1
  have each (u : ℕ) :
      relayRowCost l.teams len u+1 ≤ 4 + l.teams*K +
        (∑ j ∈ Ico (u+1) l.teams, len u j)*B := by
    have eq (j : ℕ) : relayPairCost (len u j)+1 = K+len u j*B := by
      dsimp [relayPairCost,K,B]; omega
    simp only [relayRowCost,eq,sum_add_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_id,←sum_mul]
    have bound := Nat.mul_le_mul_right K (Nat.sub_le l.teams (u+1))
    omega
  have bound := sum_le_sum (s := Ico 0 l.teams) (fun u _ ↦ each u)
  simp only [sum_add_distrib,sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul,Nat.cast_id,←sum_mul] at bound
  have prod := Nat.mul_le_mul_right B (relayIterations_le l row hR v X budget)
  unfold relayCheckCost
  change tableSetup.slots+4+1+((∑ u ∈ Ico 0 l.teams, (relayRowCost l.teams len u+1))+1) ≤
    tableSetup.slots+6+l.teams*4+l.teams^2*K+(X+l.teams^2)*B
  rw [pow_two, Nat.mul_assoc]
  change _ ≤ tableSetup.slots+6+l.teams*4+l.teams*(l.teams*K)+(X+l.teams*l.teams)*B
  rw [pow_two] at prod
  change (∑ u ∈ Ico 0 l.teams, ∑ j ∈ Ico (u+1) l.teams, len u j)*B ≤
    (X+l.teams*l.teams)*B at prod
  simp only [sum_add_distrib,sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul,Nat.cast_id,mul_one]
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionLegTable
section
/-! # Physical address safety from the actual transmission tables

A descriptor's loaded ordinal plus its local index belongs to its unordered
pair's demand. Every quotient inspected by a relay has an original bit on
each of the two incident legs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- The offset and total directories read after scheduling name two completely
addressable intervals, of cubic and square length respectively. -/
theorem TableLayout.Image.directoryFits {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before mem : ℕ → ℕ} (image : l.Image row before mem) (al : l.Allocated w)
    (pub : Arg → ℕ) (hf : pub 0 = l.frame) (loaded : l.frameFields before) :
    frameField pub mem 17 + l.teams^3 ≤ 2^w ∧ frameField pub mem 18 + l.teams^2 ≤ 2^w := by
  have frame (i : ℕ) (hi : i < 21) : frameField pub mem i = before (l.frame+i) := by
    rw [frameField, hf]
    have inside := l.contains_offset (a := .frame) hi
    exact image.outside _ (al.separate .frame .widths _ (by decide) inside)
      (al.separate .frame .ordinals _ (by decide) inside)
      (al.separate .frame .offsets _ (by decide) inside)
      (al.separate .frame .used _ (by decide) inside)
  rw [frame 17 (by decide), frame 18 (by decide), loaded.2.2.2.2.1, loaded.2.2.2.2.2.1]
  exact ⟨al.fits .offsets, al.fits .used⟩

/-- Every actual quotient of a scheduled pair gives two fitted addresses at its
relay, with the opposite endpoint supplying the second hop. -/
private theorem relayQuotientRooms (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (im : f.At pub mem) (fit : f.Fits w (pub 0)) {width : Fin f.teams → Fin f.teams → ℕ}
    (tab : AddressTables fit.three width pub mem)
    (tripleFit : frameField pub mem 17 + f.teams^3 ≤ 2^w)
    (pairFit : frameField pub mem 18 + f.teams^2 ≤ 2^w)
    (capacity : ∀ u v, f.header + Routing.legLoad fit.three width u v +
      Routing.legLoad fit.three width v u ≤ f.capacity) (u y : Fin f.teams) (hu : u ≠ y)
    (q : ℕ) (hq : q < Routing.scheduledLength u y ⟨f.team,fit.own⟩ (Routing.demand width u y)) :
    LegRoom w pub mem u f.team y q ∧ LegRoom w pub mem y f.team u q := by
  let v : Fin f.teams := ⟨f.team,fit.own⟩
  let e := Routing.ordinalEquiv fit.three u y v (Routing.demand width u y)
  let j := e.symm ⟨q,hq⟩
  let bit : Routing.Hop fit.three width u v := ⟨y,j⟩
  have quotient : j.val / (f.teams-2) = q :=
    (Routing.ordinalEquiv_val fit.three u y v _ j).symm.trans (congrArg Fin.val (e.apply_symm_apply _))
  have path : j.val ∈ Routing.pairBits fit.three u y v (Routing.demand width u y) := j.property
  have hpath : j.val ∈ (Finset.range (Routing.demand width u y)).filter
      (fun k => Routing.relay fit.three hu k = v) := by
    simpa only [Routing.pairBits, dite_eq_left hu] using path
  have routed := (Finset.mem_filter.mp hpath).2
  have ne := Routing.relay_ne_endpoints fit.three hu j.val
  rw [routed] at ne
  rw [← quotient]
  exact ⟨hopLegRoom f im fit tab tripleFit pairFit (Or.inr rfl) ne.1.symm (capacity u v) bit,
    hopLegRoom f im fit tab tripleFit pairFit (Or.inr rfl) ne.2.symm (capacity y v)
      (Routing.otherHop fit.three width bit)⟩

/-- The native triangular loop's two-sided word-space contract follows from
the allocated table image and the physical block capacity of equation (8.2). -/
theorem TableLayout.Image.relayRooms {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before mem : ℕ → ℕ} (image : l.Image row before mem) (al : l.Allocated w)
    (pub : Arg → ℕ) (hf : pub 0 = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (im : f.At pub mem) (fit : f.Fits w (pub 0))
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity) :
    RelayRooms w l.teams (fun u y => l.partnerLength row u f.team y) pub mem f.team := by
  have tab := image.addressTables al pub hf loaded
  obtain ⟨tripleFit,pairFit⟩ := image.directoryFits al pub hf loaded
  rcases f with ⟨team,teams,processors,literal,link,header,dst⟩
  have hR : teams = l.teams := im.2.1.symm.trans tab.teams
  subst teams
  intro u hu y huy hy q hq
  let U : Fin l.teams := ⟨u,hu⟩
  let Y : Fin l.teams := ⟨y,hy⟩
  let V : Fin l.teams := ⟨team,fit.own⟩
  change q < l.partnerLength row U V Y at hq
  rw [l.partnerLength_eq row U V Y] at hq
  exact relayQuotientRooms _ im fit tab tripleFit pairFit capacity U Y
    (fun h => (Nat.ne_of_lt huy) (congrArg Fin.val h)) q hq

/-- A nonlocal descriptor's stored ordinal and local bit index are always below
the demand for its pair, in either endpoint orientation. -/
theorem TableLayout.Image.recordBit_lt_demand {l : TableLayout} {row : ℕ → TableRow}
    {before mem : ℕ → ℕ} (image : l.Image row before mem) {u y : Fin l.teams}
    (hu : u ≠ y) {i k : ℕ} (hi : i < l.count) (hk : k < (row i).width)
    (ends : (row i).first = u.val ∧ (row i).second = y.val ∨
      (row i).first = y.val ∧ (row i).second = u.val) :
    mem (l.ordinals+i)+k < Routing.demand (l.widthMatrix row) u y := by
  rw [image.ordinals i hi, Routing.demand, ite_eq_right hu]
  have ne : u.val ≠ y.val := fun e => hu (Fin.ext e)
  have hrow : (row i).first ≠ (row i).second := by
    rcases ends with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb] <;> first | exact ne | exact ne.symm
  have mono : Monotone (@Fin.val l.teams) := fun _ _ e => e
  have hb := (Nat.add_lt_add_left hk (l.ordinal row i)).trans_le (l.ordinal_add_width_le row hi hrow)
  rcases ends with ⟨ha,hb'⟩ | ⟨ha,hb'⟩
  · simpa only [TableLayout.widthMatrix, TableLayout.pairKey, ha, hb', mono.map_min, mono.map_max] using hb
  · simpa only [TableLayout.widthMatrix, TableLayout.pairKey, ha, hb', mono.map_min, mono.map_max,
      min_comm y.val u.val, max_comm y.val u.val] using hb

/-- At either endpoint of a nonlocal seven-word record, the directory lookup
at the stored ordinal plus any local bit offset has word room at every step. -/
theorem TableLayout.Image.endpointRecordRoom {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before mem : ℕ → ℕ} (image : l.Image row before mem) (al : l.Allocated w)
    (pub : Arg → ℕ) (hf : pub 0 = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (im : f.At pub mem) (fit : f.Fits w (pub 0))
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (peer : Fin l.teams) (hd : f.team ≠ peer.val) {i k : ℕ}
    (hi : i < l.count) (hk : k < (row i).width)
    (ends : (row i).first = f.team ∧ (row i).second = peer.val ∨
      (row i).first = peer.val ∧ (row i).second = f.team) :
    let j := mem (l.ordinals+i)+k
    LegRoom w pub mem (frameField pub mem 0)
      (endpointRelay (frameField pub mem 1) (frameField pub mem 0) peer j)
      peer (j/(frameField pub mem 1-2)) := by
  have tab := image.addressTables al pub hf loaded
  obtain ⟨tripleFit,pairFit⟩ := image.directoryFits al pub hf loaded
  rcases f with ⟨team,teams,processors,literal,link,header,dst⟩
  have hR : teams = l.teams := im.2.1.symm.trans tab.teams
  subst teams
  let u : Fin l.teams := ⟨team,fit.own⟩
  exact endpointLegRoom _ im fit tab tripleFit pairFit (fun v _ => capacity u v) peer hd _
    (image.recordBit_lt_demand (u := u) (fun e => hd (congrArg Fin.val e)) hi hk ends)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePairDirectoryFrame
section
/-! # Loading the native label-pair directory configuration from the real frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Physical frame values for the directory pass. Blocks are loaded indirectly
from the eighth word of the declaration header. -/
structure Layout.Fields (l : Layout) (m : ℕ → ℕ) : Prop where
  alphabet : m (l.frame+56) = l.Z
  symbols : m (l.frame+59) = l.d
  axes : m (l.frame+60) = l.axes
  header : m (l.frame+63) = l.header
  blocks : m (l.header+7) = l.blocks
  table : m (l.frame+91) = l.table

/-- Set the three small constants, load the true public field values, and
compute the squared digit radix and the number of ordered label pairs. -/
def setup : Code := .block [.constant 0 0,.constant 1 1,.constant 2 2,
  readFrame 3 62 63 59, readFrame 4 62 63 60, readFrame 5 62 63 56,
  readFrame 11 62 63 63, .constant 63 7,.binary .add 62 11 63,.load 6 62,
  readFrame 7 62 63 91,.binary .mul 8 5 5,.binary .mul 10 3 3]

set_option maxHeartbeats 2000000 in
/-- The fixed setup returns the exact ABI used by the pair loops and leaves
the shared memory unchanged. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (fit : l.Fits w) (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub mac setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  have hp : readings pub 0 = l.frame := hf
  have fs (dst : Reg) (f : Word 8) (z : NatState) (hh : f.val ≤ 91) :
      (readFrame dst 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe dst f _ z w (by rw [hp]; have := fit.frame; omega)
  have hc : l.Z*l.Z < 2^w := by change l.count < _; have := fit.directory; omega
  have h7 : 7 < 2^w := by have := fit.header; omega
  have h2 : 2 < 2^w := by omega
  have h1 : 1 < 2^w := by omega
  have h0 : 0 < 2^w := Nat.two_pow_pos _
  apply (setup.runFixed pub mac s m ?_).mono le_rfl
  · rintro z rfl
    constructor
    · intro j hj hn
      rcases j with ⟨j, hj'⟩
      change j ≤ 10 at hj
      change j ≠ 9 at hn
      interval_cases j <;> simp_all (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,readFrame_fixedEval,NatState.ofWords,Layout.param,Layout.count,fields.symbols,fields.axes,
        fields.alphabet,fields.header,fields.table,fields.blocks]
    · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,NatState.ofWords]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,readFrame_fixedEval,NatState.ofWords,hp,fields.header,fields.alphabet,fields.symbols,
      fs _ _ _ (by decide : (59 : Word 8).val ≤ 91), fs _ _ _ (by decide : (60 : Word 8).val ≤ 91),
      fs _ _ _ (by decide : (56 : Word 8).val ≤ 91), fs _ _ _ (by decide : (63 : Word 8).val ≤ 91),
      fs _ _ _ (by decide : (91 : Word 8).val ≤ 91),fit.header,fit.radix,hc,h7,h2,h1,h0]

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePairDirectory
section
/-! # Native frame-to-directory computation for ordered label pairs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The three actual memory loads for a particular source and destination label
recover exactly their kind, first packet index and vertex number. -/
theorem Image.lookup {l : Layout} {orig mem : ℕ → ℕ} (h : Image l orig l.count mem)
    (u v : ℕ) (hu : u < l.Z) (hv : v < l.Z) :
    let addr := l.table+3*(u*l.Z+v)
    mem addr = kind l.d u v l.axes ∧ mem (addr+1) = firstPacketIndex l.d u v l.axes l.blocks ∧
      mem (addr+2) = vertexNo l.d u v l.axes := by
  have hq : u*l.Z+v < l.count := by
    have hb := Nat.mul_le_mul_right l.Z hu
    rw [Nat.succ_mul] at hb
    exact (Nat.add_lt_add_left hv _).trans_le hb
  have hz := Nat.zero_lt_of_lt hv
  have hd : (u*l.Z+v)/l.Z = u := by
    rw [Nat.mul_comm u, Nat.mul_add_div hz, Nat.div_eq_of_lt hv,Nat.add_zero]
  have hm : (u*l.Z+v)%l.Z = v := by
    rw [Nat.mul_comm u,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hv]
  exact ⟨by simpa only [Layout.entry,hd,hm,Nat.add_zero] using h.fields _ hq 0 (by decide),
    by simpa only [Layout.entry,hd,hm] using h.fields _ hq 1 (by decide),
    by simpa only [Layout.entry,hd,hm] using h.fields _ hq 2 (by decide)⟩

/-- Load the declaration frame and construct the full public pair directory. -/
def directory : Code := .seq setup pass

/-- Every ordered pair has its three prescribed words in the table at frame
field 91. All memory outside the table agrees with the input memory. -/
theorem run_directory {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (fit : l.Fits w) (hf : (pub 0).val = l.frame)
    (fields : l.Fields (readings m)) :
    BoundedRun pub mac directory s m
      (setup.slots+(2+l.count*(start.slots+l.axes*(body.slots+1)+1+commit.slots+1)))
      (RowState l (readings m) l.count) := by
  apply (run_setup pub mac l s m fit hf fields).seq
  intro t mt h
  have same : readings mt = readings m := h.2
  simpa only [same] using run_pass pub mac l t mt fit h.1

/-- Every terminating execution from the loaded frame produces the same complete
directory. The fixed instruction counts give the explicit native work bound. -/
theorem directory_image_of_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    {s t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)} (fit : l.Fits w) (hf : (pub 0).val = l.frame)
    (fields : l.Fields (readings m)) (run : Runs pub mac directory s m es t mt) :
    traceCost es ≤ 30 + l.count*(24+27*l.axes) ∧ RowState l (readings m) l.count (.ofWords t mt) := by
  obtain ⟨fs,u,mu,good,cap,rows⟩ := run_directory pub mac l s m fit hf fields
  obtain ⟨rfl,rfl,rfl⟩ := good.unique_of_deterministic (by decide) run
  refine ⟨cap.trans_eq ?_,rows⟩
  change 28+(2+l.count*(10+l.axes*(26+1)+1+12+1)) = 30 + l.count*(24+27*l.axes)
  ring

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISABroadcastCompareBit
section
/-! # Comparing one incident prefix word with the copied reference

A failed word comparison rejects in the native instruction table. A successful comparison
changes just the scratch registers and position cursor and never writes shared memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem headerStable_of_low {f : BroadcastFrame} {s t : Bank w}
    (hs : f.Stable (readings s)) (low : ∀ i : Reg, i.val ≤ 9 ∨ i = 14 → t i = s i) :
    f.Stable (readings t) := by
  have h (i : Reg) (hi : i.val ≤ 9 ∨ i = 14) : readings t i = readings s i :=
    congrArg Fin.val (low i hi)
  simp only [BroadcastFrame.Stable, h 0 (by decide), h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide),
    h 8 (by decide), h 9 (by decide), h 14 (by decide)]
  exact hs

private theorem eq_from_return {x y : Reg} {s m es t mt}
    (r : Runs pub macros (requireEq x y) s m es t mt) : s x = s y := by
  obtain ⟨_,_,h⟩ := r.splitEq
  by_contra hn
  rw [ite_eq_right hn] at h
  cases h with | atom ha _ _ => cases ha

/-- One returning comparison checks the actual physical word against the word at the
copied-header address. Conversely, equal words cause a return within the slot bound. -/
theorem compareHeaderBit_paths {m : Memory w} (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    {s : Bank w} (stable : f.Stable (readings s)) (partner : (s 11).val < f.teams)
    (other : (s 11).val ≠ f.team) (more : (s 10).val < f.header) :
    ∃ t, f.Stable (readings t) ∧ t 11 = s 11 ∧ (t 10).val = (s 10).val+1 ∧
      ((m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val)) →
        ∃ es, Runs pub macros compareHeaderBit s m es t m ∧ traceCost es ≤ compareHeaderBit.slots) ∧
      ∀ {es u mu}, Runs pub macros compareHeaderBit s m es u mu → u = t ∧ mu = m ∧
        m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val) := by
  obtain ⟨gs,a,read,cost,low⟩ := readPhysical_run f pub macros s m 11 10 12 (by decide)
    image fit partner other (more.trans_le fit.cap)
  have a12 : a 12 = m (f.addr (s 11).val (s 10).val) := by simpa using low 12 (by decide)
  have keep (i : Reg) (hi : i.val < 30) (hd : i ≠ 12) : a i = s i := by simpa [hd] using low i hi
  let b := Function.update a (13 : Reg) (BinaryOp.add.eval (a 9) (a 10))
  have add : Runs pub macros (.binary .add 13 9 10) a m [tick w] b m := .localStep m rfl rfl
  have dest : (s 9).val = f.dst := stable.2.2.2.2.2.2.2.2.2.1
  have ptr : (b 13).val = f.dst + (s 10).val := by
    simp only [b, Function.update_self, BinaryOp.eval, Fin.val_add, keep 9 (by decide) (by decide),
      keep 10 (by decide) (by decide), dest]
    exact Nat.mod_eq_of_lt (by have := fit.out; omega)
  let c := Function.update b (15 : Reg) (m (b 13).val)
  have load : Runs pub macros (.load 15 13) b m
      [⟨.ordinary (some ((b 13).val, none)),[m (b 13).val],[],.plus⟩] c m :=
    Runs.load pub macros 15 13 b m
  have eqv : c 12 = c 15 ↔ m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val) := by
    rw [show c 12 = a 12 from by simp (config := {decide := true}) [c,b],
      show c 15 = m (b 13).val from Function.update_self .., a12, ptr]
  let t := Function.update c (10 : Reg) (BinaryOp.add.eval (c 10) (c 1))
  have inc : Runs pub macros (.binary .add 10 10 1) c m [tick w] t m := .localStep m rfl rfl
  have lowT (i : Reg) (hi : i.val < 30) (h10 : i ≠ 10) (h12 : i ≠ 12) (h13 : i ≠ 13) (h15 : i ≠ 15) :
      t i = s i := by simp [t,c,b,h10,h13,h15,keep i hi h12]
  have st : f.Stable (readings t) := by
    apply headerStable_of_low stable
    intro i hi
    have bound (x : Reg) (hx : 9 < x.val) (hx' : x ≠ 14) : i ≠ x := by
      rintro rfl
      rcases hi with h | h
      · omega
      · exact hx' h
    have small : i.val < 30 := by rcases hi with h | rfl <;> omega
    exact lowT i small (bound 10 (by decide) (by decide)) (bound 12 (by decide) (by decide))
      (bound 13 (by decide) (by decide)) (bound 15 (by decide) (by decide))
  have one : (s 1).val = 1 := stable.2.1
  have next : (t 10).val = (s 10).val + 1 := by
    simp (config := {decide := true}) only [t,c,b, Function.update_self,
      Function.update_of_ne (by decide : (10:Reg) ≠ 15), Function.update_of_ne (by decide : (10:Reg) ≠ 13),
      Function.update_of_ne (by decide : (1:Reg) ≠ 15), Function.update_of_ne (by decide : (1:Reg) ≠ 13),
      BinaryOp.eval, Fin.val_add, keep 10 (by decide) (by decide), keep 1 (by decide) (by decide), one]
    exact Nat.mod_eq_of_lt (by have := fit.out; omega)
  have forward (ok : m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val)) :
      ∃ es, Runs pub macros compareHeaderBit s m es t m ∧ traceCost es ≤ compareHeaderBit.slots := by
    have nop : Runs pub macros .nop c m [tick w] c m := .localStep m rfl rfl
    have ck : Runs pub macros (requireEq 12 15) c m [tick w,tick w] c m :=
      .ifEq (by simpa only [eqv.mpr ok, ite_true] using nop)
    refine ⟨_,read.seq (add.seq (load.seq (ck.seq inc))),?_⟩
    change traceCost (gs ++ _) ≤ (readPhysical 11 10 12).slots + _
    simp only [traceCost, VPVNP.RAMBuckets.cost_append]
    change traceCost gs + 5 ≤ (readPhysical 11 10 12).slots + 6
    omega
  refine ⟨t,st,lowT 11 (by decide) (by decide) (by decide) (by decide) (by decide),next,forward,?_⟩
  intro es u mu run
  obtain ⟨_,_,_,_,_,r₀,remaining⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := read.unique_of_deterministic (by decide) r₀
  obtain ⟨_,_,_,_,_,r₁,remaining⟩ := Runs.seq_iff.mp remaining
  obtain ⟨_,rfl,rfl⟩ := add.unique_of_deterministic rfl r₁
  obtain ⟨_,_,_,_,_,r₂,remaining⟩ := Runs.seq_iff.mp remaining
  obtain ⟨_,rfl,rfl⟩ := load.unique_of_deterministic rfl r₂
  obtain ⟨_,_,_,_,_,guard,_⟩ := Runs.seq_iff.mp remaining
  have ok := eqv.mp (eq_from_return guard)
  obtain ⟨_,normal,_⟩ := forward ok
  obtain ⟨_,hu,hm⟩ := run.unique_of_deterministic (by decide) normal
  exact ⟨hu,hm,ok⟩

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISABroadcastCompare
section
/-! # Native comparisons of the entire incident broadcast prefix

The inner scan reads every bit of a partner and tests it against the saved reference.
The outer scan skips precisely the caller's own team. Both scans preserve memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}

private theorem mem_eq_of_readings {m' : Memory w} (h : readings m' = readings m) : m' = m :=
  funext fun j => Fin.ext (congrFun h j)

private theorem comparePartner (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) :
    PartnerCheck pub macros m f.teams f.team (2 + f.header*(compareHeaderBit.slots+1))
      (.seq (.copy 10 0) (.whileLt 10 6 compareHeaderBit)) (fun s => f.Stable (readings s))
      (fun i => ∀ j < f.header, m (f.addr i j) = m (f.dst+j)) := by
  suffices all : ∀ i < f.teams, i ≠ f.team → ∀ s : Bank w, f.Stable (readings s) →
      (s 11).val = i →
      TestRun pub macros (.seq (.copy 10 0) (.whileLt 10 6 compareHeaderBit)) s m
        (2 + f.header*(compareHeaderBit.slots+1))
        (∀ j < f.header, m (f.addr i j) = m (f.dst+j))
        (fun z => f.Stable z.reg ∧ z.reg 11 = i ∧ z.mem = readings m) by
    constructor
    · intro i hi other s hs pos good
      obtain ⟨es,t,mt,r,c,st,ti,tm⟩ := (all i hi other s hs pos).complete good
      obtain rfl := mem_eq_of_readings tm
      exact ⟨es,t,r,c,st,Fin.ext (ti.trans pos.symm)⟩
    · intro i hi other s hs pos es t mt run
      obtain ⟨good,st,ti,tm⟩ := (all i hi other s hs pos).sound run
      exact ⟨mem_eq_of_readings tm,st,Fin.ext (ti.trans pos.symm),good⟩
  intro i hi other s hs pos
  let ok (j : ℕ) := m (f.addr i j) = m (f.dst+j)
  let Inv (j : ℕ) (z : NatState) := f.Stable z.reg ∧ z.reg 11 = i ∧ z.reg 10 = j ∧ z.mem = readings m
  have step : ∀ j < f.header, ∀ t mt, Inv j (.ofWords t mt) →
      TestRun pub macros compareHeaderBit t mt compareHeaderBit.slots (ok j) (Inv (j+1)) := by
    rintro j hj t mt ⟨st,hp,hj',hm⟩
    have eqm : mt = m := mem_eq_of_readings hm
    subst mt
    change (t 11).val = i at hp
    change (t 10).val = j at hj'
    obtain ⟨u,stable,part,next,forward,sound⟩ := compareHeaderBit_paths (macros := macros)
      f image fit st (hp ▸ hi) (hp ▸ other) (hj' ▸ hj)
    have post : Inv (j+1) (.ofWords u m) :=
      ⟨stable,(congrArg Fin.val part).trans hp,next.trans (congrArg (· + 1) hj'),rfl⟩
    constructor
    · intro check
      obtain ⟨es,r,c⟩ := forward (by simpa only [hp,hj'] using check)
      exact ⟨es,u,m,r,c,post⟩
    · intro es v mv run
      obtain ⟨rfl,rfl,eq⟩ := sound run
      exact ⟨by simpa only [hp,hj'] using eq,post⟩
  let u := Function.update s 10 (s 0)
  have start : Runs pub macros (.copy 10 0) s m [tick w] u m := .localStep m rfl rfl
  have inv : Inv 0 (.ofWords u m) := by
    refine ⟨?_,?_,?_,rfl⟩
    · simpa (config := {decide := true}) [BroadcastFrame.Stable,NatState.ofWords,readings,u] using hs
    · simpa (config := {decide := true}) [NatState.ofWords,readings,u] using pos
    · simpa [NatState.ofWords,readings,u] using hs.1
  have chk := test_counted_loop 10 6 compareHeaderBit f.header (fun _ => compareHeaderBit.slots)
    ok Inv (fun _ _ h => ⟨h.2.2.1,h.1.2.2.2.2.2.2.1⟩) step 0 (Nat.zero_le _) u m inv
  constructor
  · intro good
    obtain ⟨es,t,mt,r,c,st,hp,_,hm⟩ := chk.complete (fun j _ hj => good j hj)
    refine ⟨_,t,mt,start.seq r,?_,st,hp,hm⟩
    change 1 + traceCost es ≤ _
    have bound : traceCost es ≤ f.header*(compareHeaderBit.slots+1)+1 := by
      simpa [Finset.sum_const] using c
    omega
  · intro es t mt run
    obtain ⟨u',mu,_,_,_,first,loop⟩ := Runs.seq_iff.mp run
    obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic rfl start
    obtain ⟨pass,st,hp,_,hm⟩ := chk.sound loop
    exact ⟨fun j hj => pass j (Nat.zero_le _) hj,st,hp,hm⟩

private theorem stablePartner (f : BroadcastFrame) :
    PartnerRegs f.teams f.team (fun s : Bank w => f.Stable (readings s)) where
  values _ h := ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩
  counter s hs v := by
    simpa (config := {decide := true}) [BroadcastFrame.Stable, readings] using hs

private theorem partnerStart {s : Bank w} (f : BroadcastFrame) (hs : f.Stable (readings s)) :
    ∃ u, Runs pub macros (.copy 11 0) s m [tick w] u m ∧ f.Stable (readings u) ∧ (u 11).val = 0 :=
  ⟨_,Runs.localStep m rfl rfl,(stablePartner f).counter s hs _,by rw [Function.update_self]; exact hs.1⟩

/-- Equal incident prefixes give an actual returning scan bounded linearly in the teams and bits. -/
theorem compareHeaders_run {s : Bank w} (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (stable : f.Stable (readings s))
    (good : ∀ i < f.teams, i ≠ f.team → ∀ j < f.header, m (f.addr i j) = m (f.dst+j)) :
    ∃ es t, Runs pub macros compareHeaders s m es t m ∧
      traceCost es ≤ 2+f.teams*(6+f.header*(compareHeaderBit.slots+1)) ∧
      f.Stable (readings t) ∧ (t 11).val = f.teams := by
  obtain ⟨u,init,stable',zero⟩ := partnerStart (pub := pub) (macros := macros) (m := m) f stable
  obtain ⟨es,t,r,c,st,fin⟩ := partnerLoop_complete (stablePartner f) (comparePartner f image fit)
    good u stable' (zero ▸ Nat.zero_le _)
  refine ⟨_,t,init.seq r,?_,st,fin⟩
  change 1 + traceCost es ≤ _
  rw [zero,Nat.sub_zero,show 2+f.header*(compareHeaderBit.slots+1)+4 =
    6+f.header*(compareHeaderBit.slots+1) by omega] at c
  omega

/-- A returning scan validates every word in every incident prefix against the saved copy. -/
theorem compareHeaders_sound {s : Bank w} (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (stable : f.Stable (readings s)) {es t mt} (run : Runs pub macros compareHeaders s m es t mt) :
    mt = m ∧ f.Stable (readings t) ∧ (t 11).val = f.teams ∧
      ∀ i < f.teams, i ≠ f.team → ∀ j < f.header, m (f.addr i j) = m (f.dst+j) := by
  obtain ⟨u,init,stable',zero⟩ := partnerStart (pub := pub) (macros := macros) (m := m) f stable
  obtain ⟨u',mu,_,_,_,first,loop⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic rfl init
  exact partnerLoop_sound (stablePartner f) (comparePartner f image fit) stable' zero loop

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISABroadcastCopy
section
/-!
# Exact memory image after copying the reference prefix

The evaluator copies one bit at a time from an actual physical block, checks
that its word encoding is zero or one, and uses at most a constant number of
word instructions per copied bit. Every other address retains its previous
contents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The reference block after the first `count` positions have been copied. -/
def BroadcastFrame.copied (f : BroadcastFrame) (m : ℕ → ℕ) (count addr : ℕ) : ℕ :=
  if f.dst ≤ addr ∧ addr-f.dst < count then m (f.addr f.partner (addr-f.dst)) else m addr

private theorem copied_zero (f : BroadcastFrame) (m : ℕ → ℕ) : f.copied m 0 = m := by
  funext a
  simp [BroadcastFrame.copied]

private theorem copied_next (f : BroadcastFrame) (m : ℕ → ℕ) (i : ℕ) :
    Function.update (f.copied m i) (f.dst+i) (m (f.addr f.partner i)) = f.copied m (i+1) := by
  funext a
  by_cases h : a = f.dst+i
  · subst a; simp [BroadcastFrame.copied]
  · rw [Function.update_of_ne h]
    unfold BroadcastFrame.copied
    split_ifs with h₁ h₂ <;> first | rfl | omega

/-- Original physical words and frame fields precede the output copy. -/
theorem BroadcastFrame.copied_before (f : BroadcastFrame) (m : ℕ → ℕ) (count addr : ℕ)
    (h : addr < f.dst) : f.copied m count addr = m addr := by
  simp [copied,not_le.mpr h]

/-- Every copied bit equals the reference physical bit at the same offset. -/
theorem BroadcastFrame.copied_at (f : BroadcastFrame) (m : ℕ → ℕ) {i count : ℕ}
    (hi : i < count) : f.copied m count (f.dst+i) = m (f.addr f.partner i) := by
  simp [copied, hi]

/-- Writing the header copy never changes any of the seven header-control fields. -/
theorem BroadcastFrame.copied_image (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {m : ℕ → ℕ}
    (fit : f.Fits w (pub 0)) (image : f.At pub m) (count : ℕ) : f.At pub (f.copied m count) := by
  have before (j : ℕ) (hj : j ≤ 25) :
      frameField pub (f.copied m count) j = frameField pub m j :=
    f.copied_before m count (pub 0+j) (by have := fit.frame; omega)
  simp only [At, before 0 (by decide), before 1 (by decide), before 2 (by decide), before 3 (by decide), before 4 (by decide), before 5 (by decide), before 25 (by decide)]
  exact image

/-- A team has a valid zero-or-one word at every reference prefix position. -/
def BroadcastFrame.ReferenceBits (f : BroadcastFrame) (m : ℕ → ℕ) : Prop :=
  ∀ i < f.header, m (f.addr f.partner i) < 2

private def CopyAt (f : BroadcastFrame) (original : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop :=
  f.Stable z.reg ∧ z.reg 10 = i ∧ z.mem = f.copied original i

private theorem copyHeaderBit_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (original : ℕ → ℕ) (bits : f.ReferenceBits original)
    (image : f.At (readings pub) original) (fit : f.Fits w (pub 0).val)
    (i : ℕ) (hi : i < f.header) (s : Bank w) (m : Memory w)
    (inv : CopyAt f original i (.ofWords s m)) :
    BoundedRun pub macros copyHeaderBit s m copyHeaderBit.slots (CopyAt f original (i+1)) := by
  obtain ⟨stable, cursor, memEq⟩ := inv
  change f.Stable (readings s) at stable
  change (s 10).val = i at cursor
  change readings m = f.copied original i at memEq
  have fm : f.At (readings pub) (readings m) := memEq ▸ f.copied_image fit image i
  have partner : (s 8).val = f.partner := stable.2.2.2.2.2.2.2.2.1
  obtain ⟨other,good⟩ := f.partner_spec fit.three
  obtain ⟨es,t,read,cost,hr⟩ := readPhysical_run f pub macros s m 8 10 12 (by decide) fm fit
    (partner ▸ good) (partner ▸ other) (cursor ▸ hi.trans_le fit.cap)
  have before : f.addr f.partner i < f.dst :=
    (f.addr_lt_input fit good other (hi.trans_le fit.cap)).trans_le
      (fit.input.trans (by have := fit.frame; omega))
  have h12 : (t 12).val = original (f.addr f.partner i) := by
    have e := congrArg Fin.val (hr 12 (by decide))
    simpa [readings,partner,cursor,← show readings m (f.addr f.partner i) =
      original (f.addr f.partner i) by rw [memEq, f.copied_before original i _ before]] using e
  have low (k : Reg) (hk : k.val < 30) (hne : k ≠ 12) : readings t k = readings s k :=
    congrArg Fin.val (by simpa [hne] using hr k hk)
  have st : f.Stable (readings t) := by
    simp only [BroadcastFrame.Stable, low 0 (by decide) (by decide), low 1 (by decide) (by decide), low 2 (by decide) (by decide), low 3 (by decide) (by decide), low 4 (by decide) (by decide), low 5 (by decide) (by decide), low 6 (by decide) (by decide), low 7 (by decide) (by decide), low 8 (by decide) (by decide), low 9 (by decide) (by decide), low 14 (by decide) (by decide)]
    exact stable
  have t10 : readings t 10 = i := (low 10 (by decide) (by decide)).trans cursor
  have t12 : readings t 12 = original (f.addr f.partner i) := h12
  have ⟨_,one,_,_,_,_,_,_,_,dest,two⟩ := st
  have inRange := bits i hi
  have hsafe : saveHeaderBit.fixedSafe w (readings pub) (.ofWords t m) := by
    simp (config := {decide:=true}) [saveHeaderBit,requireLt,Code.block,Code.fixedSafe,
      Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,NatState.ofWords,
      one,dest,two,t10,t12,inRange]
    have := fit.out; omega
  obtain ⟨fs,u,mu,save,ct,post⟩ := saveHeaderBit.runFixed pub macros t m hsafe
  refine ⟨_,u,mu,read.seq save,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost ct),?_⟩
  rw [post]
  constructor
  · simpa (config := {decide:=true}) [saveHeaderBit, requireLt, Code.block, Code.fixedEval, Code.evalNat,
      addressOp,NatState.ofWords,BroadcastFrame.Stable,two,t12,inRange] using st
  · constructor
    · simp (config := {decide:=true}) [saveHeaderBit,requireLt,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,NatState.ofWords,two,t12,inRange,t10,one]
    · simpa (config := {decide:=true}) [saveHeaderBit,requireLt,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,NatState.ofWords,two,t12,inRange,t10,dest,memEq] using copied_next f original i

/-- The complete prefix copy has the exact memory image and preserves the
stable control registers at a cost linear in its declared width. -/
theorem copyHeader_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings m)) (stable : f.Stable (readings s)) :
    BoundedRun pub macros copyHeader s m (2+f.header*(copyHeaderBit.slots+1))
      (fun z ↦ f.Stable z.reg ∧ z.mem = f.copied (readings m) f.header) := by
  let t := Function.update s 10 (s 0)
  have reset : Runs pub macros (.copy 10 0) s m [tick w] t m := Runs.localStep m rfl rfl
  have start : CopyAt f (readings m) 0 (.ofWords t m) := by
    refine ⟨?_,?_,(copied_zero ..).symm⟩
    · simpa (config := {decide:=true}) [t,NatState.ofWords,readings,BroadcastFrame.Stable,Function.update]
        using stable
    · simpa [t,NatState.ofWords,readings] using stable.1
  obtain ⟨es,u,mu,run,cost,hpost⟩ := run_counted_loop pub macros 10 6 copyHeaderBit
    f.header copyHeaderBit.slots (CopyAt f (readings m))
    (fun _ _ h ↦ ⟨h.2.1,h.1.2.2.2.2.2.2.1⟩)
    (fun i hi s' m' inv ↦ copyHeaderBit_run f pub macros (readings m) bits image fit i hi s' m' inv)
    0 (Nat.zero_le _) t m start
  refine ⟨_,u,mu,reset.seq run,?_,hpost.1,hpost.2.2⟩
  change 1+traceCost es ≤ _
  simp only [Nat.sub_zero] at cost
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISABroadcastProof
section
/-! # Complete native common-broadcast test

The branch is read on a physical incident block. Every other incident
block must carry the same prefix. The returned contiguous scratch words
are exactly the bits on the chosen reference block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- All physical incident prefixes equal the reference prefix. -/
def BroadcastFrame.Agrees (f : BroadcastFrame) (mem : ℕ → ℕ) : Prop :=
  ∀ v < f.teams, v ≠ f.team → ∀ j < f.header, mem (f.addr v j) = mem (f.addr f.partner j)

/-- Allowance for setup, the one reference copy, and all incident comparisons. -/
def BroadcastFrame.readTicks (f : BroadcastFrame) : ℕ :=
  headerSetup.slots + ((2+f.header*(copyHeaderBit.slots+1)) +
    (2+f.teams*(6+f.header*(compareHeaderBit.slots+1))))

private theorem copy_agrees_iff {w : ℕ} (f : BroadcastFrame) {base : ℕ}
    (fit : f.Fits w base) (m : ℕ → ℕ) (mt : Memory w)
    (image : readings mt = f.copied m f.header) :
    (∀ v < f.teams, v ≠ f.team → ∀ j < f.header, mt (f.addr v j) = mt (f.dst+j)) ↔ f.Agrees m := by
  have eq (v : ℕ) (hv : v < f.teams) (hd : v ≠ f.team) (j : ℕ) (hj : j < f.header) :
      mt (f.addr v j) = mt (f.dst+j) ↔ m (f.addr v j) = m (f.addr f.partner j) := by
    have before : f.addr v j < f.dst :=
      (f.addr_lt_input fit hv hd (hj.trans_le fit.cap)).trans_le
        (fit.input.trans (by have := fit.frame; omega))
    rw [←Fin.val_inj]
    change readings mt (f.addr v j) = readings mt (f.dst+j) ↔ _
    rw [image, f.copied_before m f.header _ before, f.copied_at m hj]
  exact ⟨fun h v hv hd j hj ↦ (eq v hv hd j hj).mp (h v hv hd j hj),
    fun h v hv hd j hj ↦ (eq v hv hd j hj).mpr (h v hv hd j hj)⟩

/-- On actual Boolean input words, the native broadcast checker returns exactly
when the physical prefixes agree. Its returned scratch memory contains the
reference prefix and preserves all words outside that interval. -/
theorem readBroadcast_test {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings m)) :
    TestRun pub macros readBroadcast s m f.readTicks (f.Agrees (readings m))
      (fun z ↦ f.Stable z.reg ∧ z.mem = f.copied (readings m) f.header) := by
  obtain ⟨es,t,first,cost,stable⟩ := headerSetup_run f pub macros s m image fit
  have setup : BoundedRun pub macros headerSetup s m headerSetup.slots
      (fun z ↦ f.Stable z.reg ∧ z.mem = readings m) := ⟨es,t,m,first,cost,stable,rfl⟩
  let P (z : NatState) := f.Stable z.reg ∧ z.mem = f.copied (readings m) f.header
  have compare (u : Bank w) (mu : Memory w) (hp : P (.ofWords u mu)) :
      TestRun pub macros compareHeaders u mu (2+f.teams*(6+f.header*(compareHeaderBit.slots+1)))
        (f.Agrees (readings m)) P := by
    obtain ⟨st,hm⟩ := hp
    change readings mu = f.copied (readings m) f.header at hm
    have img : f.At (readings pub) (readings mu) := hm ▸ f.copied_image fit image _
    have same := copy_agrees_iff f fit (readings m) mu hm
    constructor
    · intro h
      obtain ⟨fs,z,run,cap,kept,_⟩ := compareHeaders_run f img fit st (same.mpr h) (macros := macros)
      exact ⟨fs,z,mu,run,cap,kept,hm⟩
    · intro fs z mz run
      obtain ⟨rfl,st',_,agree⟩ := compareHeaders_sound f img fit st run
      exact ⟨same.mp agree,st',hm⟩
  have tail (u : Bank w) (mu : Memory w) (hp : f.Stable (readings u) ∧ readings mu = readings m) :
      TestRun pub macros (.seq copyHeader compareHeaders) u mu
        ((2+f.header*(copyHeaderBit.slots+1))+(2+f.teams*(6+f.header*(compareHeaderBit.slots+1))))
        (True ∧ f.Agrees (readings m)) P := by
    obtain ⟨st,hm⟩ := hp
    have same : mu = m := funext fun j ↦ Fin.ext (congrFun hm j)
    subst mu
    exact ((copyHeader_run f pub macros u m image fit bits st).asTest (by decide)).seq compare
  exact ((setup.asTest (by decide)).seq tail).mono le_rfl (by simp) (fun _ h ↦ h)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATickBudget
section
/-! # Tick allowance for the actual public routing passes

The common-prefix reader scans all incident copies, and the padding reader can
scan to the ends of all physical links. Their charge is bounded by the total
exterior capacity. The relay scan charges only occupied quotients plus the
upper triangle of endpoint pairs, while table construction charges records
and the cubic prefix directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- With the rounded processor link, the total capacity of all incident block
scans is at most the exterior budget, even when the division has a remainder. -/
theorem BroadcastFrame.total_capacity_le (f : BroadcastFrame) (ξ : ℝ) (n : ℕ)
    (link : f.link = TeamScales.link ξ f.teams n) :
    f.teams*f.capacity ≤ TeamScales.exterior ξ f.processors n := by
  let bits := TeamScales.width n (1-ξ)
  change f.link = bits/f.teams at link
  change f.teams*(f.link*f.processors) ≤ f.processors*bits
  rw [link]
  calc
    _ = f.processors*(bits/f.teams*f.teams) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

/-- True budget of the fixed native reference copy and comparison with every
incident physical header, uniformly in the processor count. -/
theorem BroadcastFrame.readTicks_le_exterior (f : BroadcastFrame) {w base : ℕ}
    (fit : f.Fits w base) (ξ : ℝ) (n : ℕ) (link : f.link = TeamScales.link ξ f.teams n) :
    f.readTicks ≤ 90*(TeamScales.exterior ξ f.processors n+f.teams+1) := by
  have total := f.total_capacity_le ξ n link
  have many : f.teams*f.header ≤ TeamScales.exterior ξ f.processors n :=
    (Nat.mul_le_mul_left _ fit.cap).trans total
  have one : f.header ≤ TeamScales.exterior ξ f.processors n :=
    (Nat.le_mul_of_pos_left _ (by have := fit.three; omega)).trans many
  have eq : f.readTicks = 53+42*f.header+6*f.teams+42*(f.teams*f.header) := by
    unfold readTicks
    change 49 + ((2+f.header*(41+1))+(2+f.teams*(6+f.header*(41+1)))) = _
    ring
  rw [eq]
  omega

/-- Sum of the four native time bounds consumed by broadcast, public schedule,
zero padding, and the actual occupied relay comparisons. -/
def routingCheckTicks (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow) : ℕ :=
  f.readTicks + 256*((l.teams+1)^3+l.count+1) +
    f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots +
    relayCheckCost l.teams (fun u j ↦ l.partnerLength row u f.team j)

/-- The compiled physical route validators use O(X₀+R³+#rows) ticks per team,
with the actual double rounding and numerical ISA constants. -/
theorem routingCheckTicks_le (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
    {w base : ℕ} (fit : f.Fits w base) (same : f.teams = l.teams)
    (ξ : ℝ) (n : ℕ) (link : f.link = TeamScales.link ξ f.teams n)
    (budget : ∀ u, ∑ j, Routing.demand (l.widthMatrix row) u j ≤ TeamScales.exterior ξ f.processors n/64) :
    routingCheckTicks f l row ≤ 768*(TeamScales.exterior ξ f.processors n+(l.teams+1)^3+l.count+1) := by
  let X := TeamScales.exterior ξ f.processors n
  have b := f.readTicks_le_exterior fit ξ n link
  have p := f.linkCheckTicks_le_exterior ξ n
    (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots link
  change f.readTicks ≤ 90*(X+f.teams+1) at b
  change f.linkCheckTicks _ _ ≤ 120*(X+f.teams+1) at p
  let v : Fin l.teams := ⟨f.team,fit.own.trans_eq same⟩
  have r := relayCheckCost_le l row (fit.three.trans_eq same) v X budget
  change relayCheckCost l.teams (fun u j ↦ l.partnerLength row u f.team j) ≤
    37+6+l.teams*4+l.teams^2*(29+4)+(X+l.teams^2)*(157+1) at r
  have sq : l.teams^2 ≤ (l.teams+1)^3 := by nlinarith only [Nat.zero_le (l.teams^3)]
  have team : l.teams ≤ (l.teams+1)^3 := by nlinarith only [Nat.zero_le (l.teams^3),Nat.zero_le (l.teams^2)]
  rw [same] at b p
  unfold routingCheckTicks
  change _ ≤ 768*(X+(l.teams+1)^3+l.count+1)
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingBits
section
/-! # Physical verification of a directed bin's unused bits

The verifier uses the identical singleton and packet addressing instructions as
the actual host scatter. It checks both physical endpoint banks without writing
the memory and consumes time proportional to the inspected padding interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM HostScatter



/-- Compute and load the bit at the within-bin ordinal start+cursor. -/
def readBit : Code := .block [.binary .add 30 17 23,.ifEq 18 0 singletonSource packetSource,.load 32 31]

/-- Reject exactly a nonzero loaded bit, and advance to the next slot on success. -/
def bitStep : Code := .seq readBit (.seq (requireEq 32 0) (.binary .add 23 23 1))

/-- Visit the entire cached interval of the actual physical singleton or packet bank. -/
def bits : Code := .seq (.copy 23 0) (.whileLt 23 15 bitStep)

private theorem checkedEq {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (x y : Reg) :
    TestRun pub macros (requireEq x y) s m (requireEq x y).slots (s x = s y) (· = NatState.ofWords s m) := by
  have run (eq : s x = s y) : BoundedRun pub macros (requireEq x y) s m (requireEq x y).slots (· = NatState.ofWords s m) := by
    have safe : (requireEq x y).fixedSafe w (readings pub) (.ofWords s m) := by
      simp [requireEq,Code.fixedSafe,NatState.ofWords,readings,eq,Code.safeReadOnly]
    refine ((requireEq x y).runFixed pub macros s m safe).mono le_rfl ?_
    intro z h
    simpa [requireEq,Code.fixedEval,Code.evalNat,NatState.ofWords,readings,eq] using h
  refine ⟨run,?_⟩
  intro es t mt h
  have eq := requireEq_return h
  exact ⟨eq,((run eq).asTest (by rfl)).sound h |>.2⟩

set_option maxHeartbeats 1200000 in
/-- The arithmetic in both genuine source-address branches fits the physical words
and loads the actual memory bit. Every cache register survives. -/
theorem run_readBit {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (f : BitFields) (fit : f.Fits w) (j : ℕ) (hj : j < f.width) (s : Bank w) (m : Memory w)
    (ready : f.Ready (.ofWords s m)) (index : (s 23).val = j) :
    BoundedRun pub macros readBit s m readBit.slots (fun z =>
      (∀ r : Reg, r.val < 30 → z.reg r = (s r).val) ∧ z.mem = readings m ∧ z.reg 32 = readings m (f.source j)) := by
  let z := NatState.ofWords s m
  change z.reg 23 = j at index
  obtain ⟨r0,r1,r2,fields⟩ := ready
  change z.reg 0 = 0 at r0
  change z.reg 2 = 2 at r2
  obtain ⟨r15,r16,r17,r18,r19,r20,r21,r22,r12,r24,r25,r26,r27,r28⟩ :=
    BitFields.mk.inj (show BitFields.read z.reg = f from fields)
  have src := fit.source j hj
  have ordinal : f.start+j < 2^w := by have := fit.ordinals; omega
  have safe : readBit.fixedSafe w (readings pub) z := by
    by_cases single : f.kind = 0
    · rw [BitFields.source,ite_eq_left single] at src
      have a : f.key*(f.blocks*f.bc) < 2^w := by omega
      have b : f.singletonBase+f.key*(f.blocks*f.bc) < 2^w := by omega
      simp (config := {decide := true}) [readBit,singletonSource,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,index,r0,r12,r16,r17,r18,r25,r26,single,
        ordinal,fit.stride single,a,b,src]
    · rw [BitFields.source,ite_eq_right single] at src
      have bpos := fit.divisor single (Nat.zero_lt_of_lt hj)
      have packet := fit.packet j hj single
      have port := fit.port single (Nat.zero_lt_of_lt hj)
      have a : (f.first+(f.start+j)/f.bc)*f.bankWidth < 2^w := by omega
      have b : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth < 2^w := by omega
      have c : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth+f.selectorWidth < 2^w := by omega
      have v : 2*f.vertex < 2^w := by omega
      have vs : (2*f.vertex+f.side)*f.bc < 2^w := by omega
      have s0 : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth+f.selectorWidth+(2*f.vertex+f.side)*f.bc < 2^w := by omega
      simp (config := {decide := true}) [readBit,packetSource,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,index,r0,r2,r17,r18,r19,r20,r21,r24,r26,r27,r28,
        single,ordinal,bpos,packet,port,a,b,c,v,vs,s0,src]
  refine (readBit.runFixed pub macros s m safe).mono le_rfl ?_
  rintro _ rfl
  refine ⟨fun r hr => readBit.fixedEval_protected (readings pub) z (by decide) r hr,?_⟩
  change (readBit.fixedEval (readings pub) z).mem = z.mem ∧
    (readBit.fixedEval (readings pub) z).reg 32 = z.mem (f.source j)
  by_cases single : f.kind = 0
  · simp (config := {decide := true}) [readBit,BitFields.source,singletonSource,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,index,r0,r12,r16,r17,r18,r25,r26,single]
  · simp (config := {decide := true}) [readBit,BitFields.source,packetSource,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,index,r0,r2,r17,r18,r19,r20,r21,r24,r26,r27,r28,single]

/-- Cost charged for one physical bit and its loop guard. -/
def bitCost := readBit.slots+(requireEq 32 0).slots+2

/-- The native padding scan is an exact test, including the empty interval. It
preserves the complete memory and the public cache and outer pair cursor. -/
theorem run_bits {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (f : BitFields) (fit : f.Fits w) (s : Bank w) (m : Memory w) (ready : f.Ready (.ofWords s m)) :
    TestRun pub macros bits s m (2+f.width*bitCost) (∀ j < f.width, readings m (f.source j)=0)
      (fun z => Kept (readings s) z.reg ∧ z.mem=readings m) := by
  let I (j : ℕ) (z : NatState) := Kept (readings s) z.reg ∧ z.reg 23=j ∧ z.mem=readings m
  have regs (j : ℕ) (z : NatState) (hz : I j z) : z.reg 23=j ∧ z.reg 15=f.width := by
    exact ⟨hz.2.1,congrArg BitFields.width (ready_of_kept ready hz.1).2.2.2⟩
  have step (j : ℕ) (hj : j<f.width) (t : Bank w) (mt : Memory w) (h : I j (.ofWords t mt)) :
      TestRun pub macros bitStep t mt (readBit.slots+((requireEq 32 0).slots+1))
        (readings m (f.source j)=0) (I (j+1)) := by
    have rd := (run_readBit pub macros f fit j hj t mt (ready_of_kept ready h.1) h.2.1).asTest (by decide)
    refine (rd.seq (b := .seq (requireEq 32 0) (.binary .add 23 23 1))
      (ob := readings m (f.source j)=0 ∧ True) (cb := (requireEq 32 0).slots+1) ?_).mono le_rfl (by simp) (fun _ => id)
    intro t₁ m₁ rdout
    obtain ⟨kept,mem,bit⟩ := rdout
    have same (i : Reg) (hi : i.val<30) (hne : i ≠ 23) : (t₁ i).val=(s i).val := (kept i hi).trans (h.1 i hi hne)
    have zr : (t₁ 0).val = 0 := (same 0 (by decide) (by decide)).trans ready.1
    have one : (t₁ 1).val = 1 := (same 1 (by decide) (by decide)).trans ready.2.1
    have cur : (t₁ 23).val=j := (kept _ (by decide)).trans h.2.1
    have tested : t₁ 32=t₁ 0 ↔ readings m (f.source j)=0 := by
      rw [Fin.ext_iff]
      rw [show (t₁ 32).val = readings m (f.source j) from bit.trans (congrFun h.2.2 _),zr]
    have check := (checkedEq pub macros t₁ m₁ 32 0).mono le_rfl tested (fun _ => id)
    apply check.seq
    intro t₂ m₂ eq
    have same₂ := congrArg NatState.reg eq
    have mem₂ := congrArg NatState.mem eq
    have inc : j+1 < 2^w := by
      have cap := (s 15).isLt
      have wd : (s 15).val = f.width := congrArg BitFields.width ready.2.2.2
      omega
    have ix : (t₂ 23).val=j := (congrFun same₂ 23).trans cur
    have un : (t₂ 1).val=1 := (congrFun same₂ 1).trans one
    have safe : (Code.binary .add 23 23 1).fixedSafe w (readings pub) (.ofWords t₂ m₂) := by
      simpa [Code.fixedSafe,Code.safeReadOnly,NatState.ofWords,readings,addressOpFits,ix,un] using inc
    apply ((Code.binary .add 23 23 1).runFixed pub macros t₂ m₂ safe).asTest (by decide) |>.mono le_rfl Iff.rfl
    rintro z rfl
    refine ⟨?_,?_,mem₂.trans (mem.trans h.2.2)⟩
    · intro i hi hne
      change Function.update _ 23 _ i = _
      rw [Function.update_of_ne hne]
      exact (congrFun same₂ i).trans (same i hi hne)
    · simp only [Code.fixedEval,Code.evalNat,addressOp,Function.update_self,NatState.ofWords,readings,ix,un]
  have init := ((Code.copy 23 0).runFixed pub macros s m trivial).asTest (by decide)
  refine (init.seq (b := .whileLt 23 15 bitStep) (cb := (∑ _j ∈ Finset.Ico 0 f.width, bitCost)+1)
    (ob := ∀ j, 0 ≤ j → j < f.width → readings m (f.source j)=0) (Q := I f.width) ?_).mono ?_ (by simp) ?_
  · intro t mt eq
    apply (test_counted_loop 23 15 bitStep f.width (fun _ => readBit.slots+((requireEq 32 0).slots+1))
      (fun j => readings m (f.source j)=0) I regs step 0 (Nat.zero_le _) t mt ?_).mono ?_ Iff.rfl (fun _ => id)
    · rw [eq]; exact ⟨fun r _ h => Function.update_of_ne h ..,ready.1,rfl⟩
    · unfold bitCost
      rw [show readBit.slots+((requireEq 32 0).slots+1)+1 = readBit.slots+(requireEq 32 0).slots+2 by omega]
  · simp [Code.slots,Nat.add_comm]; omega
  · intro z hz; exact ⟨hz.1,hz.2.2⟩

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableIntervalPass
section
/-! # Linear-time native compilation of every transmission interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Clearing just the square table establishes the initial width and ordinal invariant. -/
theorem intervalImage_cleared (l : TableLayout) (row : ℕ → TableRow) (m : ℕ → ℕ) :
    l.IntervalImage row m 0 (zeroPrefix l.widths (l.teams^2) m) := by
  constructor
  · intro k hk
    simp [zeroPrefix, TableLayout.pairWidth, hk]
  · intro i hi
    omega
  · intro x hx _
    change ¬ (l.widths ≤ x ∧ x < l.widths+l.teams^2) at hx
    simp [zeroPrefix, hx]

/-- The fixed interval pass visits one whole seven-word descriptor per iteration.
The terminal square table and every interval ordinal are certified against the mathematical
prefix counts, including records with zero width and co-located endpoints. -/
theorem run_intervalPass {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : TableLayout) (row : ℕ → TableRow) (al : l.Allocated w) (fit : l.RowsFit w row)
    (before : ℕ → ℕ) (initial : l.recordsMatch row before)
    (s : Bank w) (m : Memory w) (ready : l.ready (.ofWords s m))
    (start : l.IntervalImage row before 0 (readings m)) :
    BoundedRun pub macros intervalPass s m (l.count*(tabulateInterval.slots+1)+2)
      (fun z => l.ready z ∧ l.IntervalImage row before l.count z.mem) := by
  let P (i : ℕ) (z : NatState) := l.ready z ∧ z.reg 13 = i ∧ l.IntervalImage row before i z.mem
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 13 = i ∧ z.reg 7 = l.count :=
    ⟨h.2.1, h.1 7 (by decide)⟩
  have step (i : ℕ) (hi : i < l.count) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros tabulateInterval u mu tabulateInterval.slots (P (i+1)) :=
    (run_tabulateInterval pub macros l row al fit before initial i hi u mu h.1 h.2.1 h.2.2).mono le_rfl
      (fun _ hz => ⟨hz.1,hz.2.1,hz.2.2 ▸ h.2.2.store al fit hi⟩)
  have init := (Code.copy 13 0).runFixed pub macros s m trivial
  have run := init.seq (b := .whileLt 13 7 tabulateInterval)
    (t := (l.count-0)*(tabulateInterval.slots+1)+1) (Q := P l.count)
    (fun u mu hu => run_counted_loop pub macros 13 7 tabulateInterval l.count tabulateInterval.slots
      P regs step 0 (Nat.zero_le _) u mu (by
        rw [hu]
        refine ⟨TableLayout.ready_fixed ready (c := .copy 13 0) (by decide) _, ?_, start⟩
        simp [Code.fixedEval,Code.evalNat, show (NatState.ofWords s m).reg 0 = 0 from ready 0 (by decide)]))
  exact run.mono (by change 1+((l.count-0)*(tabulateInterval.slots+1)+1) ≤ _; rw [Nat.sub_zero]; omega)
    fun _ h => ⟨h.1,h.2.2⟩

end RoutingISA

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0251x1
section


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryOccupiedRun
section
/-! # Native publication using the occupied private and live placement words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM


/-- Publish the compact seven-word directory starting from the actual native frame and
occupied placements. Word fit is needed only for meaningful entries. The unused terminal
live slices can read any word at all. -/
theorem occupied_program_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (d : Layout) (base pb lb extent : ℕ) (bound : d.DestinationBounds)
    (teams : 0 < d.teams) (fields : 0 < d.fields) (sites : d.processors ≤ d.sites)
    (originals : d.entries ≤ d.teams*d.sites)
    (shape : frameLayout (readings pub) (readings m) = d)
    (starts : frameField (readings pub) (readings m) 8 = base ∧
      frameField (readings pub) (readings m) 64 = pb ∧ frameField (readings pub) (readings m) 65 = lb)
    (privateRoom : ∀ j < d.entries, (placement (readings m) pb j).2 ≤ extent)
    (liveRoom : ∀ a < d.teams*d.sites, (placement (readings m) lb a).2 ≤ extent)
    (room : wordBound (placementBound d pb lb extent) < 2^w)
    (before : (pub 0).val+70 < base) (arrays : base+7*d.candidates ≤ pb ∧ base+7*d.candidates ≤ lb) :
    let pp := placement (readings m) pb
    let lp := placement (readings m) lb
    let rows := d.directory pp lp
    ∃ es t, Runs pub mac program s m es t (publish m (pub 0).val base rows) ∧
      traceCost es ≤ setup.slots+(candidate.slots+19)*(8*(d.teams*d.sites))+8 := by
  intro pp lp rows
  let B := placementBound d pb lb extent
  have ss := limitedSizes d pb lb extent pp lp privateRoom liveRoom
  have scale : B ≤ wordBound B := by unfold wordBound; nlinarith [Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2)]
  have fits := occupied_candidates_fit pp lp bound fields privateRoom liveRoom
    (fun a => (m (lb+a*2+1)).isLt) room
  have begin := program_runs pub mac s m
  dsimp only at begin
  rw [shape,starts.1,starts.2.1,starts.2.2] at begin
  have slots : d.processors*d.literal ≤ d.sites*d.block :=
    (Nat.mul_le_mul_left _ (by
      change d.literal ≤ d.fields*d.literal+(d.teams-1)*d.link
      exact (Nat.le_mul_of_pos_left _ fields).trans (Nat.le_add_right ..))).trans bound.room
  obtain ⟨es,t,run,ticks⟩ := begin teams bound.processors bound.block before (ss.stride.trans_lt (scale.trans_lt room))
    (arrays.1.trans_lt (ss.bases.1.trans_lt (scale.trans_lt room))) arrays.1 arrays.2 fits
  have nc := d.candidates_le bound.block bound.fields slots sites originals
  exact ⟨es,t,run,ticks.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ nc) _) _)⟩

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedTrace
section
/-! # Bounded positive executions with the exact chronological private bits

A row's physical scatter contributes private choices only in its accepted
callbacks. Counting loops and address calculation contribute ordinary ticks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM DiagonalResidueRAM Finset

/-- Bounded native return with the indicated flattened private choice stream
and positive event signs. -/
def TraceRun {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (c : Code)
    (s : Bank w) (m : Memory w) (bits : List Bool) (budget : ℕ) (post : Bank w → Memory w → Prop) : Prop :=
  ∃ es t mt, Runs pub macros c s m es t mt ∧ TraceOK es bits es.length ∧ traceCost es ≤ budget ∧ post t mt

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
variable {a b c : Code} {s : Bank w} {m : Memory w} {bs cs : List Bool} {l k : ℕ}
variable {P Q : Bank w → Memory w → Prop}

/-- Append two actual executions, retaining all their choice bits. -/
theorem TraceRun.seq (r : TraceRun pub macros a s m bs l P)
    (next : ∀ t mt, P t mt → TraceRun pub macros b t mt cs k Q) :
    TraceRun pub macros (.seq a b) s m (bs++cs) (l+k) Q := by
  obtain ⟨es,t,mt,ra,ta,ca,hp⟩ := r
  obtain ⟨fs,z,mz,rb,tb,cb,hq⟩ := next t mt hp
  exact ⟨_,z,mz,ra.seq rb,by simpa only [List.length_append] using ta.append tb,
    (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add ca cb),hq⟩

/-- Enlarge a tick budget and weaken the output condition. -/
theorem TraceRun.mono {v : ℕ} (r : TraceRun pub macros c s m bs k P) (h : k ≤ v)
    (post : ∀ t mt, P t mt → Q t mt) : TraceRun pub macros c s m bs v Q := by
  obtain ⟨es,t,mt,run,tr,cap,hp⟩ := r
  exact ⟨es,t,mt,run,tr,cap.trans h,post _ _ hp⟩

/-- An actual unsigned bounded execution contributes no private choices. -/
theorem traceRun_unsigned {post : NatState → Prop} (r : BoundedRun pub macros c s m k post)
    (h : c.unsigned = true) :
    TraceRun pub macros c s m [] k (fun t mt => post (.ofWords t mt)) := by
  obtain ⟨es,t,mt,run,cap,hp⟩ := r
  have fields := run.unsigned_events h
  refine ⟨es,t,mt,run,⟨rfl,?_,fun e he => (fields e he).2⟩,cap,hp⟩
  exact List.flatMap_eq_nil_iff.mpr fun e he => (fields e he).1

/-- A counted native loop concatenates exactly the per-iteration private words;
its physical time is the sum of the local bounds and the actual guard ticks. -/
theorem trace_counted (x y : Reg) (body : Code) (N : ℕ) (cost : ℕ → ℕ)
    (choices : ℕ → List Bool) (I : ℕ → Bank w → Memory w → Prop)
    (regs : ∀ i s m, I i s m → readings s x = i ∧ readings s y = N)
    (step : ∀ i < N, ∀ s m, I i s m → TraceRun pub macros body s m (choices i) (cost i) (I (i+1)))
    (i : ℕ) (hi : i ≤ N) (s : Bank w) (m : Memory w) (start : I i s m) :
    TraceRun pub macros (.whileLt x y body) s m ((List.range' i (N-i)).flatMap choices)
      ((∑ j ∈ Ico i N, (cost j+1))+1) (I N) := by
  obtain ⟨hx,hy⟩ := regs i s m start
  change (s x).val = i at hx
  change (s y).val = N at hy
  by_cases eqn : i = N
  · rw [eqn] at start ⊢
    refine ⟨_,s,m,Runs.whileDone (show ¬(s x).val < (s y).val by omega),?_,?_,start⟩
    · simp [TraceOK,tick]
    · simp [traceCost,tick,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]
  · have lt : i < N := by omega
    obtain ⟨es,t,mt,r,tr,cap,hp⟩ := step i lt s m start
    obtain ⟨fs,z,mz,next,tr',cap',done⟩ := trace_counted x y body N cost choices I regs step
      (i+1) lt t mt hp
    refine ⟨_,z,mz,Runs.whileStep (show (s x).val < (s y).val by omega) r next,?_,?_,done⟩
    · rw [show N-i = (N-(i+1))+1 by omega, List.range'_succ]
      simpa only [List.flatMap_cons,List.length_cons,List.length_append] using (tr.append tr').cons_tick
    · change 1+traceCost (es++fs) ≤ _
      rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..,
        sum_eq_sum_Ico_succ_bot lt]
      omega
termination_by N-i

/-- The guard at a chosen or skipped candidate adds one tick and no bit. -/
theorem TraceRun.branch {a b : Code} {x y : Reg}
    (h : TraceRun pub macros (if s x = s y then a else b) s m bs k P) :
    TraceRun pub macros (.ifEq x y a b) s m bs (1+k) P := by
  obtain ⟨es,t,mt,r,tr,cap,hp⟩ := h
  exact ⟨_,t,mt,Runs.ifEq r,tr.cons_tick,show 1+traceCost es ≤ _ from Nat.add_le_add_left cap _,hp⟩

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedTraceScan
section
/-! # Chronological private words of the owned-row scanner

This version records every callback's actual private bits. Rejected digit
candidates fall through without consuming a bit. The native counter, fixed
preparation, and branch guards are included in the tick bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM DiagonalResidueRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Raw physical state after advancing a word-sized cursor using its unit register. -/
def bumpBank (s : Bank w) (cursor : Reg) : Bank w :=
  Function.update s cursor (s cursor + s 1)

private theorem bump_run (cursor : Reg) (s : Bank w) (m : Memory w) :
    TraceRun pub mac (.binary .add cursor cursor 1) s m [] 1 (fun t mt => t = bumpBank s cursor ∧ mt = m) := by
  have r : Runs pub mac (.binary .add cursor cursor 1) s m [tick w] (bumpBank s cursor) m :=
    Runs.localStep m rfl rfl
  exact ⟨_,_,_,r,by simp [TraceOK,tick],le_rfl,rfl,rfl⟩

/-- The chronological concatenation of private bits from the selected row
candidates, as a list indexed by the finite local counter. -/
def rowChoices {N : ℕ} (select : Fin N → Prop) [DecidablePred select] (bs : Fin N → List Bool) :=
  (List.ofFn fun t => if select t then bs t else []).flatten

/-- A full native row for prescribed local private bits. Preparation preserves
the actual word bank invariants needed by the physical scatter callback. -/
theorem traceRow_run {N : ℕ} (candidate body : Code) (prep : ℕ)
    (select : Fin N → Prop) [DecidablePred select] (bs : Fin N → List Bool) (cost : Fin N → ℕ)
    (I : ℕ → Bank w → Memory w → Prop) (P : Fin N → Bank w → Memory w → Prop)
    (regs : ∀ k s m, I k s m → readings s 18 = k ∧ readings s 19 = N)
    (prepare : ∀ (t : Fin N) s m, I t.val s m → TraceRun pub mac candidate s m [] prep (P t))
    (flag : ∀ t s m, P t s m → (s 40 = s 1 ↔ select t))
    (visit : ∀ t, select t → ∀ s m, P t s m → TraceRun pub mac body s m (bs t) (cost t)
      (fun u mu => I (t.val+1) (bumpBank u 18) mu))
    (skip : ∀ t, ¬select t → ∀ s m, P t s m → I (t.val+1) (bumpBank s 18) m)
    (s : Bank w) (m : Memory w) (start : I 0 s m) :
    TraceRun pub mac (rowLoop candidate body) s m (rowChoices select bs)
      ((∑ t : Fin N, (prep+3 + if select t then cost t else 1))+1) (I N) := by
  let b (k : ℕ) := if h : k < N then (if select ⟨k,h⟩ then bs ⟨k,h⟩ else []) else []
  let v (k : ℕ) := if h : k < N then (if select ⟨k,h⟩ then cost ⟨k,h⟩ else 1) else 1
  have step k (hk : k < N) s m (hi : I k s m) :
      TraceRun pub mac (.seq candidate (.seq (.ifEq 40 1 body .nop) (.binary .add 18 18 1))) s m
        (b k) (prep+(1+v k+1)) (I (k+1)) := by
    let t : Fin N := ⟨k,hk⟩
    have selectRun u mu (hu : P t u mu) :
        TraceRun pub mac (.ifEq 40 1 body .nop) u mu (b k) (1+v k)
          (fun a ma => I (k+1) (bumpBank a 18) ma) := by
      apply TraceRun.branch
      by_cases valid : select t
      · have he := (flag t u mu hu).mpr valid
        have ht : select ⟨k,hk⟩ := valid
        simpa [he,b,v,hk,t,ht] using visit t valid u mu hu
      · have he := (flag t u mu hu).not.mpr valid
        have no : Runs pub mac .nop u mu [tick w] u mu := Runs.localStep mu rfl rfl
        have eqn : b k = [] := by simp [b,hk,← show t = ⟨k,hk⟩ from rfl,valid]
        rw [ite_eq_right he,eqn,show v k = 1 by simp [v,hk,← show t = ⟨k,hk⟩ from rfl,valid]]
        exact ⟨_,_,_,no,by simp [TraceOK,tick],le_rfl,skip t valid u mu hu⟩
    have step' := (prepare t s m hi).seq (fun u mu hu =>
      (selectRun u mu hu).seq (fun a ma ha => (bump_run 18 a ma).mono le_rfl
        (fun z mz ⟨hz,hm⟩ => hz ▸ hm ▸ ha)))
    simpa only [List.nil_append,List.append_nil] using step'
  have run := trace_counted 18 19 _ N (fun k => prep+(1+v k+1)) b I regs step 0 (Nat.zero_le _) s m start
  have same : (List.range' 0 (N-0)).flatMap b = rowChoices select bs := by
    simp only [Nat.sub_zero,← List.range_eq_range',rowChoices, List.flatMap_def]
    apply congrArg List.flatten
    apply List.ext_getElem (by simp)
    intro i h _
    have hi : i < N := by simpa using h
    simp [b,hi]
  rw [same] at run
  apply run.mono ?_ (fun _ _ h => h)
  rw [Nat.Ico_zero_eq_range,← Fin.sum_univ_eq_sum_range]
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro t _
  have eqn : v t.val = if select t then cost t else 1 := by
    unfold v; rw [dite_eq_left t.isLt]
  rw [eqn]
  omega

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedSingleFrame
section
/-! # Routed cursors through the singleton address and validity test -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

/-- Even an unsuccessful label trial consumes no private choices and preserves both routed
stream cursors. The validity scan only examines the other-coordinate digits. -/
theorem singleCandidate_frame (n : ℕ) :
    (singleCandidate n).unsigned = true ∧ (singleCandidate n).keeps 36 = true ∧
      (singleCandidate n).keeps 37 = true := by
  induction n with
  | zero => decide
  | succ n ih => exact ih

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0261x6
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableProof
section
/-! # Execution and total cost of the fixed public routing schedule

The word program constructs its entire schedule from descriptor lengths. Every
intermediate addition, multiplication, and division is justified from the input
layout. No step iterates over the represented wire bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The physical straight-line and loop code computes the exact four table images.
Its tick cost is linear in the number of descriptors plus cubic in the number of teams. -/
theorem scheduleTable_image {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : TableLayout) (row : ℕ → TableRow)
    (al : l.Allocated w) (fit : l.RowsFit w row) (frame : (pub 0).val = l.frame)
    (loaded : l.frameFields (readings m)) (records : l.recordsMatch row (readings m)) :
    BoundedRun pub macros scheduleTable s m (256*((l.teams+1)^3+l.count+1))
      (fun z => l.ready z ∧ l.Image row (readings m) z.mem) := by
  let N := l.teams
  let M := readings m
  let P (z : NatState) := l.ready z ∧ l.Image row M z.mem
  let ic := l.count*(tabulateInterval.slots+1)+2
  let oc := 128*(N+1)^3
  have post (u : Bank w) (mu : Memory w) (h : l.ready (.ofWords u mu) ∧ l.IntervalImage row M l.count (readings mu)) :
      BoundedRun pub macros offsetPass u mu oc P := by
    have rr := offsetPass_image pub macros l row u mu al fit h.1 h.2.widths
    apply rr.mono le_rfl
    rintro z ⟨ready,off,used,out⟩
    refine ⟨ready, ⟨?_, ?_, off, used, ?_⟩⟩
    · intro k hk
      have inside := l.contains_offset (a := .widths) hk
      exact (out _ (al.separate .widths .offsets _ (by decide) inside)
        (al.separate .widths .used _ (by decide) inside)).trans (h.2.widths k hk)
    · intro j hj
      have inside := l.contains_offset (a := .ordinals) hj
      exact (out _ (al.separate .ordinals .offsets _ (by decide) inside)
        (al.separate .ordinals .used _ (by decide) inside)).trans (h.2.ordinals j hj)
    · intro x hw ho hf hu
      exact (out x hf hu).trans (h.2.outside x hw ho)
  have middle (u : Bank w) (mu : Memory w)
      (h : l.ready (.ofWords u mu) ∧ readings mu = zeroPrefix l.widths (N^2) M) :
      BoundedRun pub macros (.seq intervalPass offsetPass) u mu (ic+oc) P :=
    (run_intervalPass pub macros l row al fit M records u mu h.1
      (h.2 ▸ intervalImage_cleared l row M)).seq post
  have init := (run_tableSetup pub macros s m l al frame loaded).seq
    (b := .seq clearPairWidths (.seq intervalPass offsetPass)) (Q := P)
    (t := (4*N^2+2)+(ic+oc)) (fun u mu h =>
      (run_clearPairWidths pub macros l al u mu h.1).seq (fun t mt h' =>
        middle t mt ⟨h'.1,h'.2.trans (congrArg (zeroPrefix l.widths (N^2)) h.2)⟩))
  apply init.mono _ (fun _ h => h)
  have hsetup : tableSetup.slots ≤ 128 := by decide
  have hinterval : tabulateInterval.slots+1 ≤ 128 := by decide
  dsimp only [ic,oc,N]
  nlinarith only [hsetup, Nat.mul_le_mul_left l.count hinterval, Nat.zero_le (l.teams^3),
    Nat.zero_le (l.teams^2), Nat.zero_le l.teams, Nat.zero_le l.count]

/-- Running the emitted finite team opcode table from PC zero accepts on its genuine
chronological memory trace. Each step consumes no guess and contributes sign plus.
Every read and overwritten old word is consistent with the original memory. -/
theorem scheduleTable_execute {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : TableLayout) (row : ℕ → TableRow)
    (al : l.Allocated w) (fit : l.RowsFit w row) (frame : (pub 0).val = l.frame)
    (loaded : l.frameFields (readings m)) (records : l.recordsMatch row (readings m)) :
    ∃ es t mt, Runs pub macros scheduleTable s m es t mt ∧
      TeamRAM.execute (scheduleTable.program.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es ∧
      TeamRAM.Correct m es ∧ (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus) ∧
      traceCost es ≤ 256*((l.teams+1)^3+l.count+1) ∧ l.Image row (readings m) (readings mt) ∧
      AddressTables al.teamCount (l.widthMatrix row) (readings pub) (readings mt) := by
  obtain ⟨es,t,mt,run,cost,_,image⟩ := scheduleTable_image pub macros s m l row al fit frame loaded records
  have exec := run.execute
  exact ⟨es,t,mt,run,exec,(TeamRAM.execute_spec exec).2.1,run.unsigned_events scheduleTable_unsigned,
    cost,image,image.addressTables al _ frame loaded⟩

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeSharedRows
section
/-! # Shared routing intervals for distinct symbol groups

Each unordered distinct pair of symbols gets one descriptor, with a separate
ordered address at each endpoint. The two addresses remain distinct when
both groups belong to the same team. Previously emitted data rows stay at
the beginning of the same seven-word buffer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Layout supplied by the public declaration, group-assignment and data passes. -/
structure Layout where
  /-- Common frame address. -/
  frame : ℕ
  /-- Alphabet size at the chosen coordinate. -/
  groups : ℕ
  /-- Number of cube coordinates. -/
  axes : ℕ
  /-- The chosen coordinate. -/
  axis : ℕ
  /-- Header of the declaration block. -/
  header : ℕ
  /-- Address of the declared crossing widths. -/
  lengths : ℕ
  /-- Fixed selector width of each distinct group pair. -/
  selectors : ℕ
  /-- Address of the symbol-to-team array. -/
  owners : ℕ
  /-- Base of the ordered endpoint buffers. -/
  banks : ℕ
  /-- Fixed spacing between successive endpoint buffers. -/
  stride : ℕ
  /-- The seven-word transmission array. -/
  records : ℕ
  /-- Count of data records at the beginning of the array. -/
  dataCount : ℕ

/-- Public, ordered endpoint view of the shared list. -/
def Layout.view (l : Layout) (s t : ℕ) := l.banks + l.stride*(s*l.groups+t)

/-- The crossing width read from the declared row at the chosen coordinate. -/
def Layout.crossWidth (l : Layout) (m : ℕ → ℕ) (s t : ℕ) :=
  m (l.lengths+(s*l.groups+t)*l.axes+l.axis)

/-- All seven words in the actual shared record. Its kind and source-base fields are zero. -/
def Layout.row (l : Layout) (m : ℕ → ℕ) (s t : ℕ) : Fin 7 → ℕ :=
  ![0,m (l.owners+s),m (l.owners+t),l.selectors+l.crossWidth m s t,0,l.view s t,l.view t s]

/-- Count of completed rows before visiting ordered inner index `s` in outer group `t`. -/
def Layout.rowIndex (l : Layout) (s t : ℕ) := l.dataCount + t.choose 2 + s

/-- Base word address of an output record. -/
def Layout.address (l : Layout) (i : ℕ) := l.records+7*i

/-- Seven actual scalar word stores for a descriptor. -/
def writeRow (m : ℕ → ℕ) (a : ℕ) (f : Fin 7 → ℕ) : ℕ → ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update m a (f 0)) (a+1) (f 1)) (a+2) (f 2)) (a+3) (f 3))
    (a+4) (f 4)) (a+5) (f 5)) (a+6) (f 6)

/-- Read back any of the seven words after the native store sequence. -/
theorem writeRow_inside (m : ℕ → ℕ) (a : ℕ) (f : Fin 7 → ℕ) (j : Fin 7) :
    writeRow m a f (a+j.val) = f j := by
  fin_cases j <;> simp [writeRow]

/-- The store sequence changes no memory outside its single output record. -/
theorem writeRow_outside (m : ℕ → ℕ) (a : ℕ) (f : Fin 7 → ℕ) (x : ℕ) (h : x < a ∨ a+7 ≤ x) :
    writeRow m a f x = m x := by
  unfold writeRow
  repeat rw [Function.update_of_ne (by omega)]

/-- Persistent frame registers throughout emission. -/
def Layout.regValue (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 7 | 3 => l.groups | 4 => l.axes | 5 => l.axis | 6 => l.owners
  | 7 => l.lengths | 8 => l.selectors | 9 => l.banks | 10 => l.stride | 11 => l.records
  | 12 => l.dataCount | _ => 0

/-- Public setup fields are resident in registers zero through twelve. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  ∀ j : Reg, j.val ≤ 12 → z.reg j = l.regValue j.val

/-- Scratch-only row operations preserve the loaded frame. -/
theorem Layout.Ready.fixed {l : Layout} {z : NatState} (h : l.Ready z)
    {c : Code} (hc : c.protects 13 = true) (pub : Arg → ℕ) : l.Ready (c.fixedEval pub z) :=
  fun j hj => (c.fixedEval_protected pub z hc j (by omega)).trans (h j hj)

/-- Square addresses and the extent of the compact descriptor array fit the word size.
Input words are outside the output region. The view stride covers every declared list. -/
structure Layout.Fits (l : Layout) (w : ℕ) (before : ℕ → ℕ) : Prop where
  /-- Frame and the secondary declaration header are addressable. -/
  headers : l.frame+86 < 2^w ∧ l.header+6 < 2^w
  /-- Group count fits the outer loop counter. -/
  groupFit : l.groups < 2^w
  /-- The chosen axis is a legal coordinate. -/
  axisFit : l.axis < l.axes
  /-- Numeric pair indices fit. -/
  square : l.groups^2 < 2^w
  /-- The entire declared width matrix is addressable. -/
  lengthsFit : l.lengths+l.groups^2*l.axes ≤ 2^w
  /-- The group-owner map is addressable. -/
  ownersFit : l.owners+l.groups ≤ 2^w
  /-- The width of one shared list fits and does not exceed its reserved stride. -/
  widthFit : ∀ t < l.groups, ∀ s < t, l.selectors + l.crossWidth before s t ≤ l.stride
  /-- Each possible ordered endpoint buffer is addressable. -/
  viewsFit : l.banks+l.stride*l.groups^2 ≤ 2^w
  /-- Output record count and byte extent. -/
  countFit : l.dataCount+l.groups.choose 2 < 2^w
  /-- Seven consecutive words are reserved for every data and shared row. -/
  recordsFit : l.address (l.dataCount+l.groups.choose 2) ≤ 2^w
  /-- All width, owner and frame words needed during emission are outside the output records. -/
  separate : ∀ t < l.groups, ∀ s < t, ∀ x ∈ [l.owners+s,l.owners+t,l.lengths+(s*l.groups+t)*l.axes+l.axis,l.frame+13],
    x < l.address l.dataCount ∨ l.address (l.dataCount+l.groups.choose 2) ≤ x

/-- Every completed output row is correct and addresses outside the completed prefix
retain their original values, including the input data records. -/
structure Layout.Image (l : Layout) (before : ℕ → ℕ) (next : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The seven actual fields of each completed pair. -/
  rows : ∀ t < l.groups, ∀ s < t, l.rowIndex s t < next → ∀ j : Fin 7,
    mem (l.address (l.rowIndex s t)+j.val) = l.row before s t j
  /-- All words outside the completed interval. -/
  outside : ∀ x, x < l.address l.dataCount ∨ l.address next ≤ x → mem x = before x

/-- Triangular numbering reserves precisely the distinct symbol pairs before each outer group. -/
theorem choose_succ_two (t : ℕ) : (t+1).choose 2 = t.choose 2 + t := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

/-- Distinct oriented pairs occupy distinct compact descriptor indices. -/
theorem Layout.rowIndex_inj {l : Layout} {s t s' t' : ℕ} (hs : s < t) (hs' : s' < t')
    (he : l.rowIndex s t = l.rowIndex s' t') : s = s' ∧ t = t' := by
  dsimp [rowIndex] at he
  have ht : t = t' := by
    rcases lt_trichotomy t t' with h | h | h
    · have hh := Nat.choose_le_choose 2 h
      rw [choose_succ_two] at hh
      omega
    · exact h
    · have hh := Nat.choose_le_choose 2 h
      rw [choose_succ_two] at hh
      omega
  subst t'
  exact ⟨by omega,rfl⟩

/-- Completed rows and outside words remain exact after emitting the next pair. -/
theorem Layout.Image.step {l : Layout} {before mem : ℕ → ℕ} {s t : ℕ} (ht : t < l.groups) (hs : s < t)
    (h : l.Image before (l.rowIndex s t) mem) :
    l.Image before (l.rowIndex s t+1) (writeRow mem (l.address (l.rowIndex s t)) (l.row before s t)) := by
  constructor
  · intro t' _ s' hs' hnext j
    by_cases he : l.rowIndex s' t' = l.rowIndex s t
    · obtain ⟨rfl,rfl⟩ := l.rowIndex_inj hs' hs he
      exact writeRow_inside ..
    · rw [writeRow_outside]
      · exact h.rows t' (by assumption) s' hs' (by omega) j
      · left
        dsimp [Layout.address]
        have := j.isLt
        omega
  · intro x hx
    have hge : l.dataCount ≤ l.rowIndex s t := by dsimp [Layout.rowIndex]; omega
    rw [writeRow_outside]
    · apply h.outside
      dsimp [Layout.address] at *
      omega
    · dsimp [Layout.address] at *
      omega

end Cube.SharedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeSharedRowsLoad
section
/-! # Native field calculation for the shared record of two distinct groups -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The rank of a real pair fits in the reserved triangular suffix. -/
theorem Layout.index_lt {l : Layout} {s t : ℕ} (hs : s < t) (ht : t < l.groups) :
    l.rowIndex s t < l.dataCount+l.groups.choose 2 := by
  have h := Nat.choose_le_choose 2 ht
  rw [choose_succ_two] at h
  dsimp [rowIndex]
  omega

theorem square_key {s t d : ℕ} (hs : s < d) (ht : t < d) : s*d+t < d^2 := calc
  _ < (s+1)*d := by rw [Nat.add_mul,one_mul]; omega
  _ ≤ _ := (Nat.mul_le_mul_right _ hs).trans_eq (pow_two _).symm

/-- The fixed instruction block for reading the two owners and the declared width,
and forming the addresses of their two views. The inner symbol is in register 14. -/
def loadFields : Code := .block [
  .binary .mul 16 2 15,.binary .add 16 11 16,
  .binary .add 17 6 14,.load 17 17,.binary .add 18 6 13,.load 18 18,
  .binary .mul 22 14 3,.binary .add 22 22 13,.binary .mul 23 13 3,.binary .add 23 23 14,
  .binary .mul 24 22 4,.binary .add 24 7 24,.binary .add 24 24 5,.load 19 24,.binary .add 19 8 19,
  .binary .mul 20 10 22,.binary .add 20 9 20,.binary .mul 21 10 23,.binary .add 21 9 21]

/-- The buffered row fields, with the original loop indices intact. -/
structure Buffered (l : Layout) (before : ℕ → ℕ) (s t : ℕ) (z : NatState) : Prop where
  /-- Immutable configuration registers. -/
  ready : l.Ready z
  /-- Outer and inner loop counters and output cursor. -/
  counters : z.reg 13 = t ∧ z.reg 14 = s ∧ z.reg 15 = l.rowIndex s t
  /-- Absolute start of this seven-word output. -/
  record : z.reg 16 = l.address (l.rowIndex s t)
  /-- Actual first and second owner, list width and both destination addresses. -/
  fields : z.reg 17 = before (l.owners+s) ∧ z.reg 18 = before (l.owners+t) ∧
    z.reg 19 = l.selectors+l.crossWidth before s t ∧ z.reg 20 = l.view s t ∧ z.reg 21 = l.view t s

set_option maxHeartbeats 2000000 in
/-- Correct natural contents and address safety of the physical group-row read.
The fresh descriptor is computed from the real declaration and owner arrays. -/
theorem run_loadFields {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {s t : ℕ} (hs : s < t) (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (ready : l.Ready (.ofWords bank m))
    (ct : (bank 13).val = t) (cs : (bank 14).val = s) (ci : (bank 15).val = l.rowIndex s t)
    (image : l.Image before (l.rowIndex s t) (readings m)) :
    BoundedRun pub macros loadFields bank m loadFields.slots (fun z =>
      Buffered l before s t z ∧ z.mem = readings m) := by
  let z := NatState.ofWords bank m
  have r2 : z.reg 2 = 7 := ready 2 (by decide)
  have r3 : z.reg 3 = l.groups := ready 3 (by decide)
  have r4 : z.reg 4 = l.axes := ready 4 (by decide)
  have r5 : z.reg 5 = l.axis := ready 5 (by decide)
  have r6 : z.reg 6 = l.owners := ready 6 (by decide)
  have r7 : z.reg 7 = l.lengths := ready 7 (by decide)
  have r8 : z.reg 8 = l.selectors := ready 8 (by decide)
  have r9 : z.reg 9 = l.banks := ready 9 (by decide)
  have r10 : z.reg 10 = l.stride := ready 10 (by decide)
  have r11 : z.reg 11 = l.records := ready 11 (by decide)
  have r13 : z.reg 13 = t := ct
  have r14 : z.reg 14 = s := cs
  have r15 : z.reg 15 = l.rowIndex s t := ci
  have hrow := l.index_lt hs ht
  have hout := fit.recordsFit
  change l.records+7*(l.dataCount+l.groups.choose 2) ≤ 2^w at hout
  have ext (a : ℕ) (ha : a ∈ [l.owners+s,l.owners+t,l.lengths+(s*l.groups+t)*l.axes+l.axis,l.frame+13]) :
      z.mem a = before a := by
    apply image.outside
    have ho := fit.separate t ht s hs a ha
    dsimp [Layout.address] at *
    omega
  have ro := ext (l.owners+s) (by simp)
  have rt := ext (l.owners+t) (by simp)
  have rd : z.mem (l.lengths+(s*l.groups+t)*l.axes+l.axis) = l.crossWidth before s t := ext _ (by simp)
  have ks := square_key (hs.trans ht) ht
  have kt := square_key ht (hs.trans ht)
  have kl (k : ℕ) (hk : k < l.groups^2) : l.lengths+k*l.axes+l.axis < 2^w := by
    have h := Nat.mul_le_mul_right l.axes hk
    rw [Nat.succ_mul] at h
    have := fit.lengthsFit
    have := fit.axisFit
    omega
  have kb (k : ℕ) (hk : k < l.groups^2) : l.banks+l.stride*k < 2^w := by
    have h := Nat.mul_le_mul_left l.stride hk
    rw [Nat.mul_succ] at h
    by_cases hz : l.stride = 0
    · have hb : l.banks < 2^w := r9 ▸ (bank 9).isLt
      simpa [hz] using hb
    · have := fit.viewsFit; omega
  have kvs := kb _ ks
  have kvt := kb _ kt
  have kvl := kl _ ks
  have hstride : l.stride < 2^w := r10 ▸ (bank 10).isLt
  have hlen := (fit.widthFit t ht s hs).trans_lt hstride
  have hsafe : loadFields.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [loadFields,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r13,r14,r15,
      rd,hlen]
    have := fit.square
    have := fit.ownersFit
    omega
  apply (loadFields.runFixed pub macros bank m hsafe).mono le_rfl
  rintro result rfl
  change Buffered l before s t (loadFields.fixedEval (readings pub) z) ∧ (loadFields.fixedEval (readings pub) z).mem = z.mem
  refine ⟨⟨ready.fixed (c := loadFields) (by decide) _,?_,?_,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [loadFields,Code.block,Code.fixedEval,Code.evalNat,
    addressOp,Layout.address,Layout.view,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r13,r14,r15,rd,ro,rt]

end Cube.SharedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeSharedRowsStore
section
/-! # Appending the actual seven-word shared transmission record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Write the complete kind-zero shared interval in the transmission ABI.
The inner symbol and output cursor are then advanced. -/
def storeFields : Code := .block [
  .store 16 0, .binary .add 16 16 1, .store 16 17,
  .binary .add 16 16 1, .store 16 18, .binary .add 16 16 1, .store 16 19,
  .binary .add 16 16 1, .store 16 0, .binary .add 16 16 1, .store 16 20,
  .binary .add 16 16 1, .store 16 21,
  .binary .add 14 14 1, .binary .add 15 15 1]

/-- The full row-emission instruction sequence. -/
def emitPair : Code := .seq loadFields storeFields

/-- Configuration of the nested symbol loops and the contiguous output prefix. -/
structure LoopState (l : Layout) (before : ℕ → ℕ) (s t : ℕ) (z : NatState) : Prop where
  /-- Stable public layout. -/
  ready : l.Ready z
  /-- Outer symbol. -/
  outer : z.reg 13 = t
  /-- Inner symbol. -/
  inner : z.reg 14 = s
  /-- First free output record. -/
  cursor : z.reg 15 = l.rowIndex s t
  /-- The actual seven fields of all completed records. -/
  image : l.Image before (l.rowIndex s t) z.mem

set_option maxHeartbeats 2000000 in
private theorem run_store {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {s t : ℕ} (hs : s < t) (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (buffer : Buffered l before s t (.ofWords bank m))
    (image : l.Image before (l.rowIndex s t) (readings m)) :
    BoundedRun pub macros storeFields bank m storeFields.slots (LoopState l before (s+1) t) := by
  let z := NatState.ofWords bank m
  have r0 : z.reg 0 = 0 := buffer.ready 0 (by decide)
  have r1 : z.reg 1 = 1 := buffer.ready 1 (by decide)
  obtain ⟨r13,r14,r15⟩ := buffer.counters
  change z.reg 13 = t at r13
  change z.reg 14 = s at r14
  change z.reg 15 = l.rowIndex s t at r15
  have r16 : z.reg 16 = l.address (l.rowIndex s t) := buffer.record
  obtain ⟨r17,r18,r19,r20,r21⟩ := buffer.fields
  change z.reg 17 = _ at r17
  change z.reg 18 = _ at r18
  change z.reg 19 = _ at r19
  change z.reg 20 = _ at r20
  change z.reg 21 = _ at r21
  have hrow := l.index_lt hs ht
  have ha : l.address (l.rowIndex s t)+6 < 2^w := by
    have ha := fit.recordsFit
    dsimp [Layout.address] at *
    omega
  have hi : s+1 < 2^w := by have := fit.groupFit; omega
  have hc : l.rowIndex s t+1 < 2^w := by have := fit.countFit; omega
  have hsafe : storeFields.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [storeFields,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r1,r14,r15,r16,hi,hc]
    omega
  apply (storeFields.runFixed pub macros bank m hsafe).mono le_rfl
  rintro out rfl
  change LoopState l before (s+1) t (storeFields.fixedEval (readings pub) z)
  have wrote : (storeFields.fixedEval (readings pub) z).mem =
      writeRow z.mem (l.address (l.rowIndex s t)) (l.row before s t) := by
    simp (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      r0,r1,r16,r17,r18,r19,r20,r21,writeRow,Layout.row]
  refine ⟨buffer.ready.fixed (c := storeFields) (by decide) _,?_,?_,?_,?_⟩
  · simpa (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp] using r13
  · simp (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp,r14,r1]
  · simp (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp,r15,r1,Layout.rowIndex,Nat.add_assoc]
  · rw [wrote]
    exact image.step ht hs

/-- Each genuinely executed symbol-pair step emits its declared interval, keeps the outer symbol
fixed, and advances both the inner symbol and contiguous record cursor by one. -/
theorem run_emitPair {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {s t : ℕ} (hs : s < t) (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (state : LoopState l before s t (.ofWords bank m)) :
    BoundedRun pub macros emitPair bank m (loadFields.slots+storeFields.slots) (LoopState l before (s+1) t) := by
  apply (run_loadFields pub macros l before fit hs ht bank m state.ready state.outer state.inner state.cursor state.image).seq
  intro u mu hu
  apply run_store pub macros l before fit hs ht u mu hu.1
  rw [show readings mu = _ from hu.2]
  exact state.image

end Cube.SharedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeSharedRowsPass
section
/-! # Sparse native enumeration of all and only distinct symbol-pair lists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Emit one triangular row of the public symbol-pair matrix. -/
def outerStep : Code := .seq (.copy 14 0) (.seq (.whileLt 14 13 emitPair) (.binary .add 13 13 1))

/-- The group-pair array is built without a scan of the packet population. -/
def pass : Code := .seq (.block [.copy 13 0,.copy 15 12]) (.whileLt 13 3 outerStep)

/-- The prefix before beginning outer symbol `t`. -/
structure OuterState (l : Layout) (before : ℕ → ℕ) (t : ℕ) (z : NatState) : Prop where
  /-- Public configuration registers. -/
  ready : l.Ready z
  /-- Outer symbol counter. -/
  outer : z.reg 13 = t
  /-- Free descriptor cursor at the beginning of the new triangular row. -/
  cursor : z.reg 15 = l.rowIndex 0 t
  /-- Actual fields of the emitted symbol pairs. -/
  image : l.Image before (l.rowIndex 0 t) z.mem

private theorem outer_next (l : Layout) (t : ℕ) : l.rowIndex t t = l.rowIndex 0 (t+1) := by
  simp [Layout.rowIndex,choose_succ_two,Nat.add_assoc]

private theorem run_outer {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {t : ℕ} (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (st : OuterState l before t (.ofWords bank m)) :
    BoundedRun pub macros outerStep bank m (3 + l.groups*(loadFields.slots+storeFields.slots+1))
      (OuterState l before (t+1)) := by
  have regs (i : ℕ) (z : NatState) (hi : LoopState l before i t z) :
      z.reg 14 = i ∧ z.reg 13 = t := ⟨hi.inner,hi.outer⟩
  have step (i : ℕ) (hi : i < t) (s : Bank w) (mu : Memory w) (hz : LoopState l before i t (.ofWords s mu)) :=
    run_emitPair pub macros l before fit hi ht s mu hz
  have start := (Code.copy 14 0).runFixed pub macros bank m trivial
  have after (u : Bank w) (mu : Memory w) (hu : LoopState l before t t (.ofWords u mu)) :
      BoundedRun pub macros (.binary .add 13 13 1) u mu 1 (OuterState l before (t+1)) := by
    have one : (u 1).val = 1 := hu.ready 1 (by decide)
    have pos : t+1 < 2^w := by have := fit.groupFit; omega
    have ct : (u 13).val = t := hu.outer
    have code := (Code.binary .add 13 13 1).runFixed pub macros u mu
      (by simpa [Code.fixedSafe,Code.safeReadOnly,addressOpFits,NatState.ofWords,readings,ct,one] using pos)
    apply code.mono le_rfl
    rintro z rfl
    refine ⟨hu.ready.fixed (c := .binary .add 13 13 1) (by decide) _,?_,?_,?_⟩
    · simp (config := {decide := true}) [Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,readings,ct,one]
    · simpa (config := {decide := true}) [← outer_next,Code.fixedEval,Code.evalNat] using hu.cursor
    · simpa only [← outer_next,Code.fixedEval] using hu.image
  have result := start.seq (b := .seq (.whileLt 14 13 emitPair) (.binary .add 13 13 1))
    (t := (t-0)*(loadFields.slots+storeFields.slots+1)+1+1) (Q := OuterState l before (t+1))
    (fun u mu hu => (run_counted_loop pub macros 14 13 emitPair t _ (fun i z => LoopState l before i t z)
      regs step 0 (Nat.zero_le _) u mu (by
        rw [hu]
        exact ⟨st.ready.fixed (c := .copy 14 0) (by decide) _, st.outer,st.ready 0 (by decide),st.cursor,st.image⟩)).seq after)
  apply result.mono _ fun _ => id
  change 1+((t-0)*(loadFields.slots+storeFields.slots+1)+1+1) ≤ _
  rw [Nat.sub_zero]
  have := Nat.mul_le_mul_right (loadFields.slots+storeFields.slots+1) ht.le
  omega

/-- Native execution appends one seven-word record per unordered distinct symbol pair.
The cost depends quadratically on the alphabet size, independently of the shared width. -/
theorem run_pass {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (bank : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (ready : l.Ready (.ofWords bank m)) :
    BoundedRun pub macros pass bank m (3 + l.groups*(3+l.groups*(loadFields.slots+storeFields.slots+1)+1))
      (OuterState l (readings m) l.groups) := by
  let setup := Code.block [.copy 13 0,.copy 15 12]
  have init := setup.runFixed pub macros bank m (by trivial)
  have regs (i : ℕ) (z : NatState) (hz : OuterState l (readings m) i z) : z.reg 13 = i ∧ z.reg 3 = l.groups :=
    ⟨hz.outer,hz.ready 3 (by decide)⟩
  have hi : l.Image (readings m) (l.rowIndex 0 0) (readings m) := by
    constructor
    · intro t ht s hs hlt
      simp [Layout.rowIndex] at hlt
      omega
    · exact fun _ _ => rfl
  have run := init.seq (b := .whileLt 13 3 outerStep)
    (t := (l.groups-0)*(3+l.groups*(loadFields.slots+storeFields.slots+1)+1)+1)
    (Q := OuterState l (readings m) l.groups) (fun u mu hu =>
      run_counted_loop pub macros 13 3 outerStep l.groups _ (OuterState l (readings m)) regs
        (fun _ ht s m hz => run_outer pub macros l _ fit ht s m hz) 0 (Nat.zero_le _) u mu (by
          rw [hu]
          refine ⟨ready.fixed (c := setup) (by decide) _,?_,?_,hi⟩
          · exact ready 0 (by decide)
          · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,Layout.rowIndex,Layout.regValue] using ready 12 (by decide)))
  apply run.mono _ fun _ => id
  change 2+((l.groups-0)*_+1) ≤ _
  rw [Nat.sub_zero]
  omega

end Cube.SharedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeSharedRowsSetup
section
/-! # Reading the real group, declaration and bank frames before shared-row emission -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The actual public layout produced by the data, declaration and group-assignment passes. -/
structure Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Record buffer and the number of already written data rows. -/
  records : mem (l.frame+12) = l.records ∧ mem (l.frame+13) = l.dataCount
  /-- Alphabet size and cube dimension. -/
  shape : mem (l.frame+59) = l.groups ∧ mem (l.frame+60) = l.axes
  /-- Declaration header pointer. -/
  declaration : mem (l.frame+63) = l.header
  /-- The public base of the owner map. -/
  owners : mem (l.frame+77) = l.owners
  /-- Ordered pair-bank base and address stride. -/
  views : mem (l.frame+85) = l.banks ∧ mem (l.frame+86) = l.stride
  /-- Crossing-width matrix, chosen coordinate and fixed selector length. -/
  header : mem (l.header+1) = l.lengths ∧ mem (l.header+5) = l.axis ∧ mem (l.header+6) = l.selectors

/-- Indirect lookup inside the declaration header, whose base is in register 27. -/
def indirect (dst : Reg) (field : Word 8) : Code :=
  .block [.constant 63 field,.binary .add 62 27 63,.load dst 62]

theorem indirect_eval (dst : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (indirect dst f).fixedEval pub z =
      ⟨Function.update (Function.update (Function.update z.reg 63 f.val) 62 (z.reg 27+f.val))
        dst (z.mem (z.reg 27+f.val)),z.mem⟩ := by
  simp (config := {decide := true}) [indirect,Code.block,Code.fixedEval,Code.evalNat,addressOp]

/-- Load all twelve physical input registers, reading the variable declaration fields indirectly. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 7,
  readFrame 3 62 63 59,readFrame 4 62 63 60,readFrame 27 62 63 63,
  readFrame 6 62 63 77,readFrame 9 62 63 85,readFrame 10 62 63 86,
  readFrame 11 62 63 12,readFrame 12 62 63 13,indirect 5 5,indirect 7 1,indirect 8 6]

set_option maxHeartbeats 2000000 in
/-- The native setup obtains its actual declarations from RAM. Its cost is fixed and it leaves all memory intact. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (h : l.Fields (readings m)) :
    BoundedRun pub macros setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  have hp : readings pub 0 = l.frame := hf
  have fs (d : Reg) (f : Word 8) (z : NatState) (hh : f.val ≤ 86) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [hp]; have := fit.headers.1; omega)
  have room : 7 < 2^w := by have := fit.headers.1; omega
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,readFrame_fixedEval,NatState.ofWords,hp,h.declaration,room,
      fs _ _ _ (by decide : (59 : Word 8).val ≤ 86),fs _ _ _ (by decide : (60 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (63 : Word 8).val ≤ 86),fs _ _ _ (by decide : (77 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (85 : Word 8).val ≤ 86),fs _ _ _ (by decide : (86 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (12 : Word 8).val ≤ 86),fs _ _ _ (by decide : (13 : Word 8).val ≤ 86),
      indirect, addressOpFits,addressOp]
    have := fit.headers.2
    have hn : w ≠ 0 := by rintro rfl; norm_num at room
    omega
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro z rfl
  constructor
  · intro j hj
    rcases j with ⟨j,hj'⟩
    change j ≤ 12 at hj
    interval_cases j <;> simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
      readFrame_fixedEval,indirect_eval,NatState.ofWords,hp,h.declaration,h.records.1,h.records.2,
      h.owners,h.views.1,h.views.2,h.shape.1,h.shape.2,h.header.1,h.header.2.1,h.header.2.2,Layout.regValue]
  · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,indirect_eval,NatState.ofWords]

end Cube.SharedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRoutedStart
section
/-! # Opening the routed selector and crossing streams of a physical symbol row

The team chooses its ordered endpoint view using the local grouping symbol,
then uses the strict row's fixed selector-prefix length to locate the start
of its crossing bits. Both pointers are computed from the installed frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube.SharedRows

/-- Fetch the two pair-bank parameters and secondary selector width, select
the opposite endpoint, and form the two chronological source cursors. -/
def routedStart : Code := .block [
  readFrame 31 62 63 85, readFrame 32 62 63 86, readFrame 27 62 63 63, indirect 34 6,
  .ifEq 3 14 (.copy 33 15) (.copy 33 14),
  .binary .mul 36 3 10, .binary .add 36 36 33, .binary .mul 36 32 36,
  .binary .add 36 31 36, .binary .add 37 36 34]

private theorem headerRead (dst : Reg) (p : Arg → ℕ) (z : NatState) :
    (indirect dst 6).fixedEval p z =
      ⟨Function.update (Function.update (Function.update z.reg 63 6) 62 (z.reg 27+6))
        dst (z.mem (z.reg 27+6)),z.mem⟩ := by
  simp (config := {decide := true}) [indirect,Code.block,Code.fixedEval,Code.evalNat,addressOp]

/-- A team holding one side of a strict row obtains precisely the view address
in the native shared descriptor and its crossing suffix. The low packet-loop
registers and all shared words survive this preparation. -/
theorem routedStart_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (lo hi : Fin l.groups) (ordered : lo < hi)
    (upper : Bool) (fit : l.Fits w (readings m)) (fields : l.Fields (readings m))
    (frame : readings pub 0 = l.frame) (d : readings s 10 = l.groups)
    (small : readings s 14 = lo.val) (large : readings s 15 = hi.val)
    (own : readings s 3 = (if upper then hi else lo).val)
    (endFit : l.view (if upper then hi else lo).val (if upper then lo else hi).val + l.selectors < 2^w) :
    TraceRun pub mac routedStart s m [] routedStart.slots (fun t mt =>
      let view := l.view (if upper then hi else lo).val (if upper then lo else hi).val
      readings t 36 = view ∧ readings t 37 = view+l.selectors ∧ mt = m ∧
        ∀ j : Reg, j.val < 24 → t j = s j) := by
  let ownIndex := (if upper then hi else lo).val
  let peerIndex := (if upper then lo else hi).val
  have top : ownIndex*l.groups + peerIndex < l.groups*l.groups := by
    have ho : ownIndex < l.groups := Fin.isLt _
    have hp : peerIndex < l.groups := Fin.isLt _
    exact (Nat.add_lt_add_left hp _).trans_le (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right l.groups ho)
  have cmp : ((if upper then hi else lo).val = lo.val) ↔ upper = false := by
    cases upper <;> simp [Fin.ext_iff.symm,ordered.ne']
  have scan (f : Word 8) (dst : Reg) (z : NatState) (hf : f.val ≤ 86) :
      (readFrame dst 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe dst f _ z w (by rw [frame]; have := fit.headers.1; omega)
  have numeric : ownIndex*l.groups < 2^w ∧ ownIndex*l.groups+peerIndex < 2^w ∧
      l.stride*(ownIndex*l.groups+peerIndex) < 2^w ∧ l.view ownIndex peerIndex < 2^w := by
    have sq := fit.square
    change l.view ownIndex peerIndex + l.selectors < 2^w at endFit
    unfold Layout.view at endFit ⊢
    rw [pow_two] at sq
    omega
  have indirectSafe (z : NatState) (hz : z.reg 27 = l.header) :
      (indirect 34 6).fixedSafe w (readings pub) z := by
    have h6 := fit.headers.2
    simp (config := {decide := true}) [indirect,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,hz,h6]
    omega
  let st := NatState.ofWords s m
  have safe : routedStart.fixedSafe w (readings pub) st := by
    cases upper <;>
      simp (config := {decide := true}) [routedStart,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
        Code.evalNat,readFrame_fixedEval,headerRead,addressOpFits,addressOp,st,NatState.ofWords,frame,
        scan _ _ _ (by decide : (85 : Word 8).val ≤ 86),scan _ _ _ (by decide : (86 : Word 8).val ≤ 86),
        scan _ _ _ (by decide : (63 : Word 8).val ≤ 86),indirectSafe,fields.declaration,fields.views.1,
        fields.views.2,fields.header.2.2,d,small,large,own,Fin.ext_iff.symm,ordered.ne'] at * <;>
      simp_all [ownIndex,peerIndex,Layout.view]
  obtain ⟨es,t,mt,r,cap,eqn⟩ := routedStart.runFixed pub mac s m safe
  have ret : mt = m := by
    apply funext; intro addr; apply Fin.ext
    exact congrFun (congrArg NatState.mem eqn) addr |>.trans (by
      by_cases e : (NatState.ofWords s m).reg 3 = (NatState.ofWords s m).reg 14 <;>
        simp [routedStart,Code.block,Code.fixedEval,readFrame_fixedEval,headerRead,e] <;> rfl)
  have stable j (hj : j.val < 24) : t j = s j := by
    apply r.keepsReg
    exact (by decide : ∀ j : Reg, j.val < 24 → routedStart.keeps j = true) j hj
  have post : readings t 36 = l.view ownIndex peerIndex ∧
      readings t 37 = l.view ownIndex peerIndex+l.selectors := by
    change (NatState.ofWords t mt).reg 36 = _ ∧ (NatState.ofWords t mt).reg 37 = _
    rw [eqn]
    cases upper <;> simp (config := {decide := true}) [routedStart,Code.block,Code.fixedEval,Code.evalNat,
      readFrame_fixedEval,headerRead,addressOp,NatState.ofWords,ownIndex,peerIndex,Layout.view,frame,
      fields.declaration,fields.views.1,fields.views.2,fields.header.2.2,d,small,large,own,Fin.ext_iff.symm,ordered.ne']
  have signs := r.unsigned_events (by decide)
  exact ⟨es,t,mt,r,⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (signs e he).1,
    fun e he => (signs e he).2⟩,cap,post.1,post.2,ret,stable⟩

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeSharedRowsEmission
section
/-! # Complete native shared-row emission, including the public record count -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Commit the output cursor to the transmission-count field of the common frame. -/
def commit : Code := .block [.publicWord 62 0,.constant 63 13,.binary .add 62 62 63,.store 62 15]

/-- All native instructions needed after the data records have been written. -/
def program : Code := .seq setup (.seq pass commit)

/-- Clock for setup, quadratic symbol-pair traversal, and the count commit. -/
def budget (groups : ℕ) :=
  setup.slots + (3+groups*(3+groups*(loadFields.slots+storeFields.slots+1)+1) + commit.slots)

/-- The final count, all genuine shared records, and the retained prefix and outside contents. -/
structure Layout.Emitted (l : Layout) (before after : ℕ → ℕ) : Prop where
  /-- Count of data records and of all distinct symbol pairs together. -/
  count : after (l.frame+13) = l.dataCount+l.groups.choose 2
  /-- All seven words as actually consumed by the transmission scheduler. -/
  rows : ∀ t < l.groups, ∀ s < t, ∀ j : Fin 7,
    after (l.address (l.rowIndex s t)+j.val) = l.row before s t j
  /-- Addresses outside the shared suffix retain their values, except the count field itself. -/
  outside : ∀ x, x ≠ l.frame+13 →
    (x < l.address l.dataCount ∨ l.address (l.dataCount+l.groups.choose 2) ≤ x) → after x = before x

private theorem run_commit {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) (hf : (pub 0).val = l.frame)
    (bank : Bank w) (m : Memory w) (out : OuterState l before l.groups (.ofWords bank m)) :
    BoundedRun pub macros commit bank m commit.slots (fun z => l.Emitted before z.mem) := by
  have hp : readings pub 0 = l.frame := hf
  have hc : (bank 15).val = l.dataCount+l.groups.choose 2 := by
    change (NatState.ofWords bank m).reg 15 = _
    simpa only [Layout.rowIndex,Nat.add_zero] using out.cursor
  have addr : l.frame+13 < 2^w := by have := fit.headers.1; omega
  have safe : commit.fixedSafe w (readings pub) (.ofWords bank m) := by
    simp (config := {decide := true}) [commit,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,addressOpFits,hp,addr]
    omega
  apply (commit.runFixed pub macros bank m safe).mono le_rfl
  rintro z rfl
  have written : (commit.fixedEval (readings pub) (.ofWords bank m)).mem =
      Function.update (readings m) (l.frame+13) (l.dataCount+l.groups.choose 2) := by
    simp (config := {decide := true}) [commit,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,readings,hf,hc]
  rw [written]
  refine ⟨Function.update_self ..,?_,?_⟩
  · intro t ht s hs j
    have lo : l.dataCount ≤ l.rowIndex s t := by dsimp [Layout.rowIndex]; omega
    have hi := l.index_lt hs ht
    have hsep := fit.separate t ht s hs (l.frame+13) (by simp)
    have distinct : l.address (l.rowIndex s t)+j.val ≠ l.frame+13 := by
      dsimp [Layout.address] at *
      have := j.isLt
      omega
    rw [Function.update_of_ne distinct]
    exact out.image.rows t ht s hs (by simpa only [Layout.rowIndex,Nat.add_zero] using hi) j
  · intro x hx ho
    rw [Function.update_of_ne hx]
    apply out.image.outside
    simpa only [Layout.rowIndex,Nat.add_zero] using ho

/-- The complete fixed program appends every distinct-symbol pair once and records the new count.
The measured native clock is independent of the number of packets and the number of bits. -/
theorem run_program {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (bank : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub macros program bank m (budget l.groups) (fun z => l.Emitted (readings m) z.mem) := by
  apply (run_setup pub macros l bank m fit hf fields).seq
  intro u mu hu
  have hm : readings mu = readings m := hu.2
  apply (run_pass pub macros l u mu (hm.symm ▸ fit) hu.1).seq
  intro v mv hv
  apply run_commit pub macros l (readings m) fit hf v mv
  rw [← hm]
  exact hv

/-- An absolute square-alphabet budget for this public preparation, including empty and singleton alphabets. -/
theorem budget_le (groups : ℕ) :
    budget groups ≤ (setup.slots+loadFields.slots+storeFields.slots+commit.slots+9)*(groups+1)^2 := by
  dsimp [budget]
  nlinarith [Nat.zero_le (setup.slots*groups),Nat.zero_le (setup.slots*groups^2),
    Nat.zero_le (commit.slots*groups),Nat.zero_le (commit.slots*groups^2),
    Nat.zero_le (loadFields.slots*groups),Nat.zero_le (storeFields.slots*groups)]

end Cube.SharedRows

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Fused.B0248x2
section


-- SOURCE OAI.Computability.BorderVNP.FragmentBucketScatter
section
/-! # Stable native scatter into consecutive per-cell triples -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- An address is outside this half-open allocation. -/
def Outside (a size addr : ℕ) : Prop := addr < a ∨ a+size ≤ addr

theorem outside_of_apart {a n b m i : ℕ} (h : apart a n b m) (hi : i < n) :
    Outside b m (a+i) := by rcases h with h|h <;> unfold Outside <;> omega

/-- All words outside the two scatter destinations retain their initial contents. -/
def Layout.Unchanged (l : Layout) (before after : ℕ → ℕ) : Prop :=
  ∀ addr, Outside l.triples (3*l.rows) addr → Outside l.cursors l.cells addr → after addr = before addr

theorem Layout.Unchanged.input {l : Layout} {tag : Fin l.rows → Fin l.cells} {p : Fin l.rows → Fin 3 → ℕ}
    {before after} {w : ℕ} (h : l.Unchanged before after) (fit : l.Fits w) (input : l.Input tag p before) :
    l.Input tag p after := by
  have eq (i : Fin l.rows) (j : ℕ) (hj : j < 4) :
      after (l.quads+4*i.val+j) = before (l.quads+4*i.val+j) := by
    rw [Nat.add_assoc]
    have lt : 4*i.val+j < 4*l.rows := by have := i.isLt; omega
    exact h _ (outside_of_apart fit.qt lt) (outside_of_apart fit.qc lt)
  refine ⟨fun i => (eq i 0 (by decide)).trans (input.cell i),fun i j => ?_⟩
  rw [Nat.add_assoc,eq i (1+j.val) (by have := j.isLt; omega),← Nat.add_assoc]
  exact input.field i j

private theorem read_other (mem : ℕ → ℕ) (base cursor next addr : ℕ) (p : Fin 3 → ℕ)
    (slot : Outside base 3 addr) (away : addr ≠ cursor) :
    scatterWrites mem base cursor next p addr = mem addr := by
  have h0 : addr ≠ base := by rcases slot with h|h <;> omega
  have h1 : addr ≠ base+1 := by rcases slot with h|h <;> omega
  have h2 : addr ≠ base+2 := by rcases slot with h|h <;> omega
  simp [scatterWrites,Function.update_of_ne,h0,h1,h2,away]

private theorem read_field (mem : ℕ → ℕ) (base cursor next : ℕ) (p : Fin 3 → ℕ)
    (j : Fin 3) (apart : base+j.val ≠ cursor) :
    scatterWrites mem base cursor next p (base+j.val) = p j := by
  fin_cases j <;> simp_all [scatterWrites,Function.update_of_ne]

variable {l : Layout} (tag : Fin l.rows → Fin l.cells) (p : Fin l.rows → Fin 3 → ℕ)

/-- At prefix length i the cell cursor is its exclusive base plus the occurrences
read so far. All earlier physical triples are already at their stable addresses. -/
structure ScatterState (before : ℕ → ℕ) (i : ℕ) (mem : ℕ → ℕ) : Prop where
  cursor : ∀ c : Fin l.cells, mem (l.cursors+c.val) = start tag c.val + prior tag i c
  written : ∀ j : Fin l.rows, j.val < i → ∀ k : Fin 3,
    mem (l.triples+3*(dest tag j).val+k.val) = p j k
  other : l.Unchanged before mem

theorem ScatterState.first {before : ℕ → ℕ} (starts : ∀ c : Fin l.cells, before (l.cursors+c.val) = start tag c.val) :
    ScatterState tag p before 0 before :=
  ⟨fun c => by rw [prior_zero,Nat.add_zero,starts],fun _ h => by omega,fun _ _ _ => rfl⟩

theorem ScatterState.next {w : ℕ} (fit : l.Fits w) (i : Fin l.rows) {before mem : ℕ → ℕ}
    (old : ScatterState tag p before i.val mem) :
    ScatterState tag p before (i.val+1) (scatterWrites mem (l.triples+3*(dest tag i).val) (l.cursors+(tag i).val)
      ((dest tag i).val+1) (p i)) := by
  let dst := (dest tag i).val
  have di : dst < l.rows := (dest tag i).isLt
  have sep (j : Fin l.rows) (k : Fin 3) (c : Fin l.cells) : l.triples+3*j.val+k.val ≠ l.cursors+c.val := by
    rw [Nat.add_assoc]
    exact apart_ne fit.tc (by have := j.isLt; have := k.isLt; omega) c.isLt
  constructor
  · intro c
    rw [prior_step]
    by_cases eq : tag i = c
    · subst c
      simp only [scatterWrites,Function.update_self,ite_true,dest_val]
      omega
    · have neq : l.cursors+c.val ≠ l.cursors+(tag i).val := by
        intro h; exact eq (Fin.ext (Nat.add_left_cancel h).symm)
      have out : Outside (l.triples+3*dst) 3 (l.cursors+c.val) := by
        have h := fit.tc; have hc := c.isLt
        rcases h with h|h <;> unfold Outside <;> omega
      rw [read_other mem _ _ _ _ _ out neq,ite_eq_right eq,Nat.add_zero,old.cursor]
  · intro j hj k
    by_cases eq : j = i
    · subst j; exact read_field mem _ _ _ (p i) k (sep (dest tag i) k (tag i))
    · have ne : (dest tag j).val ≠ dst := by
        intro same; exact eq ((dest tag).injective (Fin.ext same))
      have oldi : j.val < i.val := by have := Fin.val_ne_of_ne eq; omega
      have out : Outside (l.triples+3*dst) 3 (l.triples+3*(dest tag j).val+k.val) := by
        have hk := k.isLt; unfold Outside; omega
      rw [read_other mem _ _ _ _ _ out (sep (dest tag j) k (tag i)),old.written j oldi]
  · intro addr ha hb
    have out : Outside (l.triples+3*dst) 3 addr := by rcases ha with h|h <;> unfold Outside <;> omega
    have away : addr ≠ l.cursors+(tag i).val := by have := (tag i).isLt; rcases hb with h|h <;> omega
    exact (read_other mem _ _ _ _ _ out away).trans (old.other addr ha hb)

/-- Scatter the chronological quadruple directory once, copying only its three
actual words per retained interval and charging one constant per input row. -/
def scatter : Code := forEach 13 3 scatterStep

/-- Native postcondition giving exact stable output, final cursors, the untouched
physical source and every unrelated memory address, including both cell header words. -/
theorem scatter_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (fit : l.Fits w) (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m))
    (input : l.Input tag p (readings m)) (starts : ∀ c : Fin l.cells, readings m (l.cursors+c.val) = start tag c.val) :
    BoundedRun pub macros scatter s m (2+l.rows*(scatterStep.slots+1)) (fun z =>
      l.Ready z ∧ z.reg 0 = (s 0).val ∧ ScatterState tag p (readings m) l.rows z.mem) := by
  let I (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 13 = i ∧ z.reg 0 = (s 0).val ∧
    ScatterState tag p (readings m) i z.mem
  have init : I 0 ((Code.constant 13 0).fixedEval (readings pub) (.ofWords s m)) := by
    simpa (config := {decide := true}) [I,Layout.Ready,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using
      And.intro ready (ScatterState.first tag p starts)
  have step (i : Fin l.rows) (t : Bank w) (mt : Memory w) (h : I i.val (.ofWords t mt)) :
      BoundedRun pub macros scatterStep t mt scatterStep.slots (I (i.val+1)) := by
    obtain ⟨rd,idx,r0,prev⟩ := h
    have cursor := (prev.cursor (tag i)).trans (dest_val tag i).symm
    apply (scatterStep_run pub macros l tag p fit i t mt rd idx (prev.other.input fit input) cursor).mono le_rfl
    rintro z ⟨idx',low,mem⟩
    refine ⟨?_,idx',(low 0 (by decide)).trans r0,mem ▸ prev.next tag p fit i⟩
    rcases rd with ⟨a,b,c,d,e,f⟩
    exact ⟨(low 2 (by decide)).trans a,(low 3 (by decide)).trans b,(low 4 (by decide)).trans c,
      (low 5 (by decide)).trans d,(low 6 (by decide)).trans e,(low 7 (by decide)).trans f⟩
  apply (forEach_run pub macros 13 3 scatterStep l.rows scatterStep.slots I s m init
    (fun _ _ h => ⟨h.2.1,h.1.2.1⟩) step).mono le_rfl
  exact fun _ h => ⟨h.1,h.2.2.1,h.2.2.2⟩

end FragmentBucket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionReadPreservation
section
/-! # Read-only memory across a physical transmission range

Only an endpoint locally selected for writing needs an address-fit or disjointness
bound. A sending team performs no writes, even to its nominal destination addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Registers whose destination intervals a team actually writes in the selected role. -/
def Role.destinations : Role → List Reg
  | .sharedHere => [13,14]
  | .receiveA => [13]
  | .dataHere | .receiveB => [14]
  | .sendData => []

theorem dest_ne_cursor {mode : Role} {d : Reg} (h : d ∈ mode.destinations) : d ≠ 16 := by
  intro he
  subst d
  cases mode <;> revert h <;> decide

/-- A single transmission update preserves every word outside its actual physical writes. -/
theorem Role.output_eq_of_outside (mode : Role) (pub : Arg → Word w) (s : Bank w)
    (m : Memory w) (b : Bool) (a : ℕ)
    (outside : ∀ d ∈ mode.destinations, a ≠ (s d + s 16).val) :
    mode.output pub s m b a = m a := by
  cases mode with
  | sharedHere =>
    rw [Role.output,write,Function.update_of_ne (outside 14 (by decide)),
      write,Function.update_of_ne (outside 13 (by decide))]
  | dataHere | receiveB =>
    exact Function.update_of_ne (outside 14 (by decide)) ..
  | receiveA =>
    exact Function.update_of_ne (outside 13 (by decide)) ..
  | sendData => rfl

/-- A prefix of an addressed range leaves every word outside the selected destination
intervals unchanged. The endpoint sums may equal the word capacity at the exclusive end. -/
theorem rangeMemory_eq_of_outside (mode : Role) (pub : Arg → Word w) (s : Bank w)
    (m : Memory w) (bits : ℕ → Bool) (k a : ℕ)
    (fit : ∀ d ∈ mode.destinations, (s d).val+k ≤ 2^w)
    (outside : ∀ d ∈ mode.destinations, a < (s d).val ∨ (s d).val+k ≤ a) :
    rangeMemory mode pub s m bits k a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rangeMemory,Role.output_eq_of_outside]
    · exact ih (fun d hd ↦ by have := fit d hd; omega)
        (fun d hd ↦ by have := outside d hd; omega)
    · intro d hd
      have hb := fit d hd
      have hk : k < 2^w := by omega
      have hs : (s d).val+k < 2^w := by omega
      rw [Function.update_of_ne (dest_ne_cursor hd),Function.update_self,
        Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hs]
      have := outside d hd
      omega

/-- A protected consecutive array is unchanged after the range. This applies equally
to frame words, prefix tables, offset tables, source literals, and the two pin arrays. -/
theorem rangeMemory_segment (mode : Role) (pub : Arg → Word w) (s : Bank w)
    (m : Memory w) (bits : ℕ → Bool) (k base len : ℕ)
    (fit : ∀ d ∈ mode.destinations, (s d).val+k ≤ 2^w)
    (disjoint : ∀ d ∈ mode.destinations, base+len ≤ (s d).val ∨ (s d).val+k ≤ base) :
    ∀ i < len, rangeMemory mode pub s m bits k (base+i) = m (base+i) := by
  intro i hi
  apply rangeMemory_eq_of_outside _ _ _ _ _ _ _ fit
  intro d hd
  have := disjoint d hd
  omega

end RoutingISA.Transmission

namespace RoutingISA.Pins

open VPVNP.BurstRAM Transmission

variable {w : ℕ} {L : Layout}

/-- All original processor literal, exterior, and pin words survive every partial range
whose local destination intervals lie above the actual initialized header. -/
theorem ProcessorFields.ContainsInput.rangeMemory {r : ProcessorFields L} {m : Memory w}
    (h : r.ContainsInput m) (mode : Role) (pub : Arg → Word w) (s : Bank w) (bits : ℕ → Bool)
    (k : ℕ) (fit : ∀ d ∈ mode.destinations, (s d).val+k ≤ 2^w)
    (above : ∀ d ∈ mode.destinations, r.header.length ≤ (s d).val) :
    r.ContainsInput (Transmission.rangeMemory mode pub s m bits k) := by
  intro a ha
  rw [rangeMemory_eq_of_outside mode pub s m bits k a fit
    (fun d hd ↦ Or.inl (ha.trans_le (above d hd)))]
  exact h a ha

/-- Protecting the 25 consecutive public descriptor words preserves the pin layout read
from the real memory, for every prefix of the selected transmission interval. -/
theorem Frame.rangeMemory {pub : Arg → Word w} {m : Memory w} (h : Frame L (readings pub) (readings m))
    (mode : Role) (s : Bank w) (bits : ℕ → Bool) (k : ℕ)
    (fit : ∀ d ∈ mode.destinations, (s d).val+k ≤ 2^w)
    (disjoint : ∀ d ∈ mode.destinations,
      (pub 0).val+25 ≤ (s d).val ∨ (s d).val+k ≤ (pub 0).val) :
    Frame L (readings pub) (readings (Transmission.rangeMemory mode pub s m bits k)) := by
  have fields (i : ℕ) (hi : i < 25) :
      frameField (readings pub) (readings (Transmission.rangeMemory mode pub s m bits k)) i =
        frameField (readings pub) (readings m) i :=
    congrArg Fin.val (rangeMemory_segment mode pub s m bits k (pub 0).val 25 fit disjoint i hi)
  exact ⟨(fields 0 (by decide)).trans h.team, (fields 1 (by decide)).trans h.teams,
    (fields 2 (by decide)).trans h.processors, (fields 3 (by decide)).trans h.literal,
    (fields 4 (by decide)).trans h.link, (fields 21 (by decide)).trans h.ibase,
    (fields 22 (by decide)).trans h.hbase, (fields 23 (by decide)).trans h.width,
    (fields 24 (by decide)).trans h.starbase⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinsIdentity
section
/-! # Native identity check on all secondary pins of the designated team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Each live and reference bit read by the identity loop has a representable address. -/
structure IdentityFits (L : Layout) (w : ℕ) : Prop where
  /-- The processor layout permits division by the literal width. -/
  literal : 0 < L.literal
  /-- The flattened physical pin address fits. -/
  live : ∀ i < L.width, livePinAddress L.teams L.literal L.link i < 2^w
  /-- The advised reference array address fits. -/
  reference : ∀ i < L.width, L.starbase+i < 2^w

/-- Equality of the physical live and advised reference words at one genuine position. -/
def pinMatch (L : Layout) (m : Memory w) (i : ℕ) : Prop :=
  m (livePinAddress L.teams L.literal L.link i) = m (L.starbase+i)

private theorem identityLoop_runs (L : Layout) (fit : IdentityFits L w) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (k x : ℕ) (s : Bank w)
    (ready : Ready L x s) (remaining : x+k = L.width)
    (matched : ∀ i, x ≤ i → i < L.width → pinMatch L m i) :
    ∃ es t, Runs pub macros (.whileLt 6 8 identityPinStep) s m es t m ∧
      traceCost es ≤ 1+k*(1+identityPinStep.slots) ∧ Ready L L.width t := by
  induction k generalizing x s with
  | zero =>
    have he : x = L.width := by simpa using remaining
    have eq : s 6 = s 8 := Fin.ext (ready.cursor.trans (he.trans ready.width.symm))
    exact ⟨_,s,.whileDone (by simp [eq]),by change 1 ≤ 1+0*(1+identityPinStep.slots); simp, he ▸ ready⟩
  | succ k ih =>
    have hx : x < L.width := by omega
    have guard : s 6 < s 8 := by
      change readings s 6 < readings s 8
      rwa [ready.cursor,ready.width]
    have hw : L.width < 2^w := ready.width ▸ (s 8).isLt
    obtain ⟨es,t,step,cost,post⟩ := identityPinStep_run L x pub macros m s ready fit.literal
      (fit.live x hx) (fit.reference x hx) (by omega) (matched x le_rfl hx)
    obtain ⟨fs,u,loop,time,finish⟩ := ih (x+1) t post (by omega)
      (fun i hi hj ↦ matched i (by omega) hj)
    refine ⟨_,u,.whileStep guard step loop,?_,finish⟩
    change 1 + traceCost (es++fs) ≤ _
    rw [Transmission.cost_append, Nat.succ_mul]
    omega

private theorem identityLoop_sound (L : Layout) (fit : IdentityFits L w) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (k x : ℕ) (s : Bank w)
    (ready : Ready L x s) (remaining : x+k = L.width) {es t mt}
    (r : Runs pub macros (.whileLt 6 8 identityPinStep) s m es t mt) :
    ∀ i, x ≤ i → i < L.width → pinMatch L m i := by
  induction k generalizing x s es with
  | zero => omega
  | succ k ih =>
    have hx : x < L.width := by omega
    have guard : s 6 < s 8 := by
      change readings s 6 < readings s 8
      rwa [ready.cursor,ready.width]
    have hw : L.width < 2^w := ready.width ▸ (s 8).isLt
    cases r with
    | atom h => cases h
    | whileDone h => contradiction
    | whileStep _ step loop =>
      obtain ⟨here, rfl, post, _⟩ := identityPinStep_sound L x pub macros m s ready fit.literal
        (fit.live x hx) (fit.reference x hx) (by omega) step
      intro i hi hj
      rcases eq_or_lt_of_le hi with he | ht
      · exact he ▸ here
      · exact ih (x+1) _ post (by omega) loop i ht hj

/-- The designated team must match its actual pin with the advised pin at every genuine
position. The remaining teams skip this comparison. -/
def IdentityMatches (L : Layout) (m : Memory w) : Prop :=
  L.team = 0 → ∀ i < L.width, pinMatch L m i

/-- Matching inputs return within the fixed setup cost and one bounded native step per bit. -/
theorem checkIdentityPins_run (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (fit : L.team = 0 → IdentityFits L w) (matched : IdentityMatches L m) :
    ∃ es t, Runs pub macros checkIdentityPins s m es t m ∧
      traceCost es ≤ pinSetup.slots + 2 + L.width*(1+identityPinStep.slots) := by
  obtain ⟨fs, a, setup, bound, ready⟩ := pinSetup_run L pub macros m s frame hframe ht hs hc
  have test : a 0 = a 2 ↔ L.team = 0 := by
    rw [Fin.ext_iff]
    exact ready.team ▸ ready.zero ▸ Iff.rfl
  by_cases h0 : L.team = 0
  · obtain ⟨gs,t,loop,cost,_⟩ := identityLoop_runs L (fit h0) pub macros m L.width 0 a ready
      (Nat.zero_add _) (fun i _ hi ↦ matched h0 i hi)
    refine ⟨_,t,.seq setup (.ifEq (by rw [ite_eq_left (test.mpr h0)]; exact loop)), ?_⟩
    rw [Transmission.cost_append]
    change traceCost fs + (1 + traceCost gs) ≤ _
    omega
  · refine ⟨_,a,.seq setup (.ifEq (by rw [ite_eq_right (test.not.mpr h0)]; exact Runs.localStep _ rfl rfl)), ?_⟩
    rw [Transmission.cost_append]
    change traceCost fs + 2 ≤ _
    omega

/-- Exact normal-return condition for the full native pin check, including its frame
initialization and its branch on the team number. -/
theorem checkIdentityPins_iff (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (fit : L.team = 0 → IdentityFits L w) :
    (∃ es t mt, Runs pub macros checkIdentityPins s m es t mt) ↔ IdentityMatches L m := by
  obtain ⟨es, a, setup, _, ready⟩ := pinSetup_run L pub macros m s frame hframe ht hs hc
  have test : a 0 = a 2 ↔ L.team = 0 := by
    rw [Fin.ext_iff]
    exact ready.team ▸ ready.zero ▸ Iff.rfl
  constructor
  · rintro ⟨gs,t,mt,r⟩ ht0
    have eq := test.mpr ht0
    unfold checkIdentityPins at r
    cases r with
    | atom h => cases h
    | seq initRun branch =>
      obtain ⟨_, rfl, rfl⟩ := setup.unique_of_deterministic (by decide) initRun
      cases branch with
      | atom h => cases h
      | ifEq tail =>
        rw [ite_eq_left eq] at tail
        exact fun i hi ↦ identityLoop_sound L (fit ht0) pub macros m L.width 0 a ready
          (Nat.zero_add _) tail i (Nat.zero_le _) hi
  · intro matched
    obtain ⟨fs,u,run,_⟩ := checkIdentityPins_run L pub macros m s frame hframe ht hs hc fit matched
    exact ⟨fs,u,m,run⟩

/-- On every returning native check the original memory is intact, the trace has no
private choices and the charged ticks are linear in the genuine width. -/
theorem checkIdentityPins_effects (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (fit : L.team = 0 → IdentityFits L w) {es t mt}
    (r : Runs pub macros checkIdentityPins s m es t mt) :
    mt = m ∧ es.flatMap TeamRAM.Event.choices = [] ∧
      traceCost es ≤ pinSetup.slots + 2 + L.width*(1+identityPinStep.slots) := by
  have matched := (checkIdentityPins_iff L pub macros m s frame hframe ht hs hc fit).mp ⟨_,_,_,r⟩
  obtain ⟨gs,u,rr,bound⟩ := checkIdentityPins_run L pub macros m s frame hframe ht hs hc fit matched
  obtain ⟨rfl,_,rfl⟩ := rr.unique_of_deterministic (by decide) r
  exact ⟨rfl,noChoices r (by decide),bound⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionSafeTables
section
/-!
# Immutable words of the physical endpoint schedule

The address program reads the frame, the cubic partner-prefix array and the square oriented
totals array. The following lemmas carry their *actual* values through each selected scan,
allowing writable input slots elsewhere in memory to change.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- Words read to locate scheduled physical endpoint bits in a team of `R` peers. -/
def scheduleRead (pub : Arg → ℕ) (m : ℕ → ℕ) (R a : ℕ) : Prop :=
  (∃ i ≤ 25, a = pub 0+i) ∨
    (∃ u v j : Fin R, a = tripleIndex (frameField pub m 17) R u v j) ∨
    ∃ u v : Fin R, a = pairIndex (frameField pub m 18) R u v

/-- Equality of all addressed immutable words required by a physical routing lookup. -/
def KeepsSchedule (pub : Arg → ℕ) (R : ℕ) (m m' : ℕ → ℕ) : Prop :=
  ∀ a, scheduleRead pub m R a → m' a = m a

/-- The stored base address and dimension words survive any writes outside the table. -/
theorem KeepsSchedule.field {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') {i : ℕ} (hi : i ≤ 25) :
    frameField pub m' i = frameField pub m i := keep _ (Or.inl ⟨_,hi,rfl⟩)

/-- A scan with separated destination slots preserves the complete broadcast frame. -/
theorem KeepsSchedule.broadcast {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') {f : BroadcastFrame} (h : f.At pub m) : f.At pub m' := by
  simpa only [BroadcastFrame.At, keep.field (by decide : 0 ≤ 25), keep.field (by decide : 1 ≤ 25),
    keep.field (by decide : 2 ≤ 25), keep.field (by decide : 3 ≤ 25),
    keep.field (by decide : 4 ≤ 25), keep.field (by decide : 5 ≤ 25), keep.field le_rfl] using h

/-- All oriented prefix and load words still agree with the same mathematical hop bijections. -/
theorem KeepsSchedule.addressTables {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') {hR : 2<R} {width : Fin R → Fin R → ℕ}
    (tab : AddressTables hR width pub m) : AddressTables hR width pub m' := by
  refine ⟨(keep.field (by decide)).trans tab.teams, ?_, ?_⟩
  · intro u v j
    rw [keep.field (by decide : 17 ≤ 25)]
    exact (keep _ (.inr (.inl ⟨u,v,j,rfl⟩))).trans (tab.front u v j)
  · intro u v
    rw [keep.field (by decide : 18 ≤ 25)]
    exact (keep _ (.inr (.inr ⟨u,v,rfl⟩))).trans (tab.total u v)

/-- Every prefix of a valid destination range preserves the routing data if its actual
writable intervals fit in memory and are disjoint from the relevant read words. -/
theorem rangeMemory_keepsSchedule {w R : ℕ} (mode : Role) (pub : Arg → Word w) (s : Bank w)
    (m : Memory w) (bits : ℕ → Bool) (k : ℕ) (hk : k ≤ (s 11).val)
    (fit : ∀ d ∈ mode.destinations, (s d).val+(s 11).val ≤ 2^w)
    (apart : ∀ a, scheduleRead (readings pub) (readings m) R a →
      ∀ d ∈ mode.destinations, a < (s d).val ∨ (s d).val+(s 11).val ≤ a) :
    KeepsSchedule (readings pub) R (readings m) (readings (rangeMemory mode pub s m bits k)) := by
  intro a ha
  exact congrArg Fin.val (rangeMemory_eq_of_outside mode pub s m bits k a
    (fun d hd => by have := fit d hd; omega)
    (fun d hd => by have := apart a ha d hd; omega))

/-- The sender does not write to either destination array. Its memory remains the memory
at the beginning of the range at every offset. -/
theorem rangeMemory_send {w : ℕ} (pub : Arg → Word w) (s : Bank w) (m : Memory w) (bits : ℕ → Bool)
    (k : ℕ) : rangeMemory .sendData pub s m bits k = m := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDirectory
section
/-! # Actual public directory reads for the routed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

/-- An interval in the directory. The type tag distinguishes data delivery from a
wire shared by two substituted tables. -/
structure Range (w : ℕ) where
  /-- Zero for a shared wire, one for delivery. -/
  kind : Word w
  /-- Origin or first wire endpoint. -/
  teamA : Word w
  /-- Recipient or second endpoint. -/
  teamB : Word w
  /-- Number of bits in this interval. -/
  width : Word w
  /-- Absolute address of the first source bit. -/
  source : Word w
  /-- Absolute address of the first endpoint slot. -/
  dstA : Word w
  /-- Absolute address of the second endpoint slot. -/
  dstB : Word w
  /-- First ordinal within the physical team pair. -/
  ordinal : Word w

variable {w : ℕ}

/-- Interpret seven successive directory words and the single base-ordinal word. -/
def rangeAt (m : Memory w) (base ord : Word w) : Range w :=
  ⟨m base.val, m (base+1).val, m (base+2).val, m (base+3).val, m (base+4).val,
    m (base+5).val, m (base+6).val, m ord.val⟩

/-- The seven words and their ordinal in the working bank. -/
def rangeBank (s : Bank w) : Range w := ⟨s 8,s 9,s 10,s 11,s 12,s 13,s 14,s 15⟩

/-- Register effect of one actual directory pop. -/
private def afterPop (m : Memory w) (s : Bank w) (d c : Reg) : Bank w :=
  Function.update (Function.update s d (m (s c).val)) c (s c + s 1)

private theorem pop_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (d c : Reg) (hcd : c ≠ d) (h1 : (1 : Reg) ≠ d) :
    ∃ es, Runs pub macros (popWord d c) s m es (afterPop m s d c) m ∧ traceCost es = 2 := by
  have hload := Runs.load pub macros d c s m
  refine ⟨_,.seq hload (Runs.localStep _ rfl ?_),rfl⟩
  simp [Code.atom, BinaryOp.eval, afterPop,hcd,h1]

private theorem afterPop_apply (m : Memory w) (s : Bank w) (d c i : Reg) :
    afterPop m s d c i = if i=c then s c+s 1 else if i=d then m (s c).val else s i := by
  simp [afterPop,Function.update_apply]

/-- Fetching a range performs precisely the prescribed eight reads, leaves memory
unchanged, advances both cursors, and clears the within-range offset. -/
theorem loadRange_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h₁ : s 1 = 1) (h₀ : s 2 = 0) :
    ∃ es t, Runs pub macros loadRange s m es t m ∧ traceCost es = 17 ∧
      rangeBank t = rangeAt m (s 3) (s 6) ∧ t 3 = s 3 + 7 ∧ t 6 = s 6 + 1 ∧ t 16 = 0 ∧
      (∀ i : Reg, i.val ≤ 5 → i ≠ 3 → t i = s i) := by
  let s1 := afterPop m s 8 3
  obtain ⟨e0,r0,h0c⟩ := pop_runs pub macros m s 8 3 (by decide) (by decide)
  let s2 := afterPop m s1 9 3
  obtain ⟨e1,r1,h1c⟩ := pop_runs pub macros m s1 9 3 (by decide) (by decide)
  let s3 := afterPop m s2 10 3
  obtain ⟨e2,r2,h2c⟩ := pop_runs pub macros m s2 10 3 (by decide) (by decide)
  let s4 := afterPop m s3 11 3
  obtain ⟨e3,r3,h3c⟩ := pop_runs pub macros m s3 11 3 (by decide) (by decide)
  let s5 := afterPop m s4 12 3
  obtain ⟨e4,r4,h4c⟩ := pop_runs pub macros m s4 12 3 (by decide) (by decide)
  let s6 := afterPop m s5 13 3
  obtain ⟨e5,r5,h5c⟩ := pop_runs pub macros m s5 13 3 (by decide) (by decide)
  let s7 := afterPop m s6 14 3
  obtain ⟨e6,r6,h6c⟩ := pop_runs pub macros m s6 14 3 (by decide) (by decide)
  let s8 := afterPop m s7 15 6
  obtain ⟨e7,r7,h7c⟩ := pop_runs pub macros m s7 15 6 (by decide) (by decide)
  let t := Function.update s8 16 (s8 2)
  have rc : Runs pub macros (.copy 16 2) s8 m [tick w] t m := Runs.localStep _ rfl rfl
  have addWord (i j : ℕ) : (Fin.ofNat _ i : Word w) + Fin.ofNat _ j = Fin.ofNat _ (i+j) :=
    Fin.ext (Nat.add_mod ..).symm
  have h2 : (1 : Word w) + 1 = 2 := addWord 1 1
  have h3 : (1 : Word w) + 2 = 3 := addWord 1 2
  have h4 : (1 : Word w) + 3 = 4 := addWord 1 3
  have h5 : (1 : Word w) + 4 = 5 := addWord 1 4
  have h6 : (1 : Word w) + 5 = 6 := addWord 1 5
  have h7 : (1 : Word w) + 6 = 7 := addWord 1 6
  refine ⟨_,t,r0.seq (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq rc))))))),?_,?_,?_,?_,?_,?_⟩
  · simp only [cost_append,h0c,h1c,h2c,h3c,h4c,h5c,h6c,h7c]; rfl
  all_goals try
    intro i hi h3
    have above (a : Reg) (h : 5 < a.val) : i ≠ a := by intro e; subst i; omega
    simp (config := { decide := true }) [t,s8,s7,s6,s5,s4,s3,s2,s1,afterPop_apply,above,h3]
  all_goals
    simp (config := { decide := true }) [rangeBank,rangeAt,t,s8,s7,s6,s5,s4,s3,s2,s1,afterPop_apply,h₁,h₀,add_assoc]
  all_goals simp only [h2,h3,h4,h5,h6,h7]
  trivial

/-- The start-of-directory frame in actual initialized shared memory. -/
def directoryFrame (pub : Arg → Word w) (m : Memory w) (i : Word w) := m (pub 0 + i).val

/-- The setup opcode table loads the relevant memory-frame words and sets both
loop constants independently of the incoming register bank. -/
theorem setup_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) :
    ∃ es t, Runs pub macros setup s m es t m ∧ traceCost es ≤ setup.slots ∧
      t 0 = directoryFrame pub m 0 ∧ t 1 = 1 ∧ t 2 = 0 ∧ t 5 = 0 ∧
      t 3 = directoryFrame pub m 12 ∧ t 4 = directoryFrame pub m 13 ∧
      t 6 = directoryFrame pub m 20 := by
  let F (i : Word w) := m (pub 0 + i).val
  have read (d a scratch : Reg) (field : Word 8) (b : Bank w)
      (das : a ≠ scratch) :
      ∃ es u, Runs pub macros (readFrame d a scratch field) b m es u m ∧ traceCost es = 4 ∧
        u = Function.update (Function.update (Function.update b scratch (Fin.ofNat _ field.val))
          a (pub 0 + Fin.ofNat _ field.val)) d (F (Fin.ofNat _ field.val)) := by
    let s₁ := Function.update b a (pub 0)
    let s₂ := Function.update s₁ scratch (Fin.ofNat _ field.val)
    let s₃ := Function.update s₂ a (pub 0 + Fin.ofNat _ field.val)
    have eq : s₂ a = pub 0 := by simp [s₂,s₁,das]
    have eq₂ : s₂ scratch = Fin.ofNat _ field.val := Function.update_self ..
    have h3 : Runs pub macros (.binary .add a a scratch) s₂ m [tick w] s₃ m :=
      Runs.localStep _ rfl (by simp only [Code.atom, BinaryOp.eval, eq, eq₂]; rfl)
    have r₄ := Runs.load pub macros d a s₃ m
    refine ⟨_,_,Runs.seq (Runs.localStep _ rfl rfl) (.seq (Runs.localStep _ rfl rfl) (.seq h3 r₄)), rfl, ?_⟩
    simp [s₃,s₂,s₁,F,Function.update_comm das,Function.update_idem]
  obtain ⟨e0,s0,r0,h0,hs0⟩ := read 0 27 28 0 s (by decide)
  let s1 := Function.update s0 1 (1 : Word w)
  let s2 := Function.update s1 2 (0 : Word w)
  have r1 : Runs pub macros (.constant 1 1) s0 m [tick w] s1 m := Runs.localStep _ rfl rfl
  have r2 : Runs pub macros (.constant 2 0) s1 m [tick w] s2 m := Runs.localStep _ rfl rfl
  obtain ⟨e3,s3,r3,h3,hs3⟩ := read 3 27 28 12 s2 (by decide)
  obtain ⟨e4,s4,r4,h4,hs4⟩ := read 4 27 28 13 s3 (by decide)
  let s5 := Function.update s4 5 (s4 2)
  have r5 : Runs pub macros (.copy 5 2) s4 m [tick w] s5 m := Runs.localStep _ rfl rfl
  obtain ⟨e6,s6,r6,h6,hs6⟩ := read 6 27 28 20 s5 (by decide)
  refine ⟨_,s6,Runs.seq r0 (.seq r1 (.seq r2 (.seq r3 (.seq r4 (.seq r5 r6))))),?_,?_⟩
  · simp only [cost_append,h0,h3,h4,h6]; rfl
  · simp [hs6,s5,hs4,hs3,s2,s1,hs0,F,directoryFrame]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDispatch
section
/-! # Sparse role selection on a physical team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The small decision tree at the entry to a range. An unrelated team skips its payload. -/
inductive Decision where
  | skip | invalid
  | active (mode : Role)
  | test (x y : Reg) (yes no : Decision)

/-- Compile the decisions to physical comparison instructions. -/
def Decision.code : Decision → Code
  | .skip => .nop
  | .invalid => .reject
  | .active m => scan m.bitCode
  | .test x y a b => .ifEq x y a.code b.code

/-- Interpret the same decisions on the current team, tag, and endpoint words.
The outer option rejects malformed tags; the inner option omits nonincident ranges. -/
def Decision.role (s : Bank w) : Decision → Option (Option Role)
  | .skip => some none
  | .invalid => none
  | .active m => some (some m)
  | .test x y a b => if s x = s y then a.role s else b.role s

/-- Maximum number of comparisons before reaching the selected role. -/
def Decision.depth : Decision → ℕ
  | .test _ _ a b => 1+max a.depth b.depth
  | _ => 0

/-- The actual team-side tests for shared and data intervals. -/
def decision : Decision :=
  .test 8 2
    (.test 0 9 (.test 9 10 (.active .sharedHere) (.active .receiveA))
      (.test 0 10 (.active .receiveB) .skip))
    (.test 8 1
      (.test 0 9 (.test 9 10 (.active .dataHere) (.active .sendData))
        (.test 0 10 (.active .receiveB) .skip))
      .invalid)

/-- The emitted decision tree is the one used by the native evaluator. -/
theorem decision_code : decision.code = dispatch := rfl

/-- Memory after skipping or processing this range. -/
def finishedMemory (role : Option Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (bits : ℕ → Bool) : Memory w :=
  role.elim m fun mode => rangeMemory mode pub s m bits (s 11).val

/-- The bit-dependent cost is charged to the selected endpoint only. -/
def payloadCost (role : Option Role) (len : ℕ) : ℕ :=
  role.elim 0 fun mode => len*(mode.bitCode.slots+2)

/-- A range selected at the current team has safe arithmetic and passes all sender checks
in the sequence of true memories. An unselected range needs no payload checks. -/
def Ready (role : Option Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) (bits : ℕ → Bool) : Prop :=
  ∀ mode, role = some mode → ∀ j < (s 11).val, ∀ t, sameRange (Function.update s 16 (Fin.ofNat _ j)) t →
    mode.permits pub t (rangeMemory mode pub s m bits j)

/-- Dispatch executes the chosen scan and preserves every lower register except its offset.
The total bound charges the number of comparisons even for skipped ranges. -/
theorem Decision.run {D : Decision} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bits : ℕ → Bool) {role : Option Role}
    (hrole : D.role s = some role) (h1 : s 1 = 1) (h0 : s 16 = 0)
    (ok : Ready role pub s m bits) :
    ∃ es t, Runs pub macros D.code s m es t (finishedMemory role pub s m bits) ∧
      (∀ i : Reg, i.val < 16 → t i = s i) ∧ traceCost es ≤ D.depth + payloadCost role (s 11).val + 1 := by
  induction D with
  | invalid => cases hrole
  | skip =>
    cases hrole
    exact ⟨_,_,Runs.localStep _ rfl rfl,fun _ _ => rfl,le_rfl⟩
  | active mode =>
    cases hrole
    obtain ⟨es,t,r,hl,hc⟩ := scan_runs mode pub macros s m bits h1 h0 (ok mode rfl)
    refine ⟨es,t,r,fun i hi => ?_,by simpa [Decision.depth,payloadCost] using hc⟩
    exact (hl i hi.le).trans (Function.update_of_ne (fun he => by subst i; omega) ..)
  | test x y a b iha ihb =>
    by_cases eq : s x = s y
    · have hr : a.role s = some role := by simpa [Decision.role,eq] using hrole
      obtain ⟨es,t,r,hl,hc⟩ := iha hr
      refine ⟨_,t,.ifEq (by rw [ite_eq_left eq]; exact r),hl,?_⟩
      change 1 + traceCost es ≤ 1 + max a.depth b.depth + _ + 1
      omega
    · have hr : b.role s = some role := by simpa [Decision.role,eq] using hrole
      obtain ⟨es,t,r,hl,hc⟩ := ihb hr
      refine ⟨_,t,.ifEq (by rw [ite_eq_right eq]; exact r),hl,?_⟩
      change 1 + traceCost es ≤ 1 + max a.depth b.depth + _ + 1
      omega

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionModel
section
/-! # The transmission interval as a physical memory operation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Normalize the scratch and directory registers, retaining just the fields needed for
an interval. The table interpreter need not actually initialize these scratch words. -/
def Range.bank (r : Range w) (self : Word w) : Bank w := fun i =>
  match i.val with
  | 0 => self
  | 1 => 1
  | 8 => r.kind
  | 9 => r.teamA
  | 10 => r.teamB
  | 11 => r.width
  | 12 => r.source
  | 13 => r.dstA
  | 14 => r.dstB
  | 15 => r.ordinal
  | 16 => 0
  | _ => 0

/-- Selecting the team-side role only requires the public descriptor and the team number. -/
def Range.selected (r : Range w) (self : Word w) : Option (Option Role) :=
  decision.role (r.bank self)

/-- The expected addressed memory transformation on the selected team. -/
def Range.apply (r : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w) (bits : ℕ → Bool) : Memory w :=
  (r.selected self).elim m (fun role => finishedMemory role pub (r.bank self) m bits)

/-- The number of payload bits handled by this team. -/
def Range.teamCost (r : Range w) (self : Word w) : ℕ :=
  (r.selected self).elim 0 (fun role => payloadCost role r.width.val)

private theorem fields {r : Range w} {self : Word w} {s : Bank w} (hr : rangeBank s = r)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) :
    ∀ i : Reg, i = 0 ∨ i = 1 ∨ i = 2 ∨ (8 ≤ i.val ∧ i.val ≤ 15) → s i = r.bank self i := by
  intro i hi
  subst r
  rcases hi with rfl | rfl | rfl | h
  · exact hself
  · exact h1
  · exact h0
  · rcases i with ⟨i,hi⟩
    obtain ⟨hlo,hhi⟩ := h
    interval_cases i <;> rfl

/-- Scratch contents cannot change which interval a team selects. -/
theorem Range.role_eq {r : Range w} {s : Bank w} {self : Word w}
    (hr : rangeBank s = r) (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) :
    decision.role s = r.selected self := by
  have h := fields hr hself h1 h0
  simp only [Range.selected,decision,Decision.role,h 0 (by decide),h 1 (by decide),
    h 2 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide)]

/-- The ideal memory after any number of processed bits is independent of scratch values
and the directory cursors. The endpoint address and source are re-read from the real memory
at that bit. -/
theorem Range.memory_eq {r : Range w} {s : Bank w} {self : Word w}
    (hr : rangeBank s = r) (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0)
    (mode : Role) (pub : Arg → Word w) (m : Memory w) (bits : ℕ → Bool) (k : ℕ) :
    rangeMemory mode pub s m bits k = rangeMemory mode pub (r.bank self) m bits k := by
  have h := fields hr hself h1 h0
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rangeMemory, ih]
    cases mode <;>
      simp only [Role.output,write,endpointNat_eq,Function.update_self,Function.update_of_ne (by decide : (1 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (2 : Reg) ≠ 16),Function.update_of_ne (by decide : (9 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (10 : Reg) ≠ 16),Function.update_of_ne (by decide : (12 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (13 : Reg) ≠ 16),Function.update_of_ne (by decide : (14 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (15 : Reg) ≠ 16),
        h 1 (by decide),h 2 (by decide),h 9 (by decide),h 10 (by decide),h 12 (by decide),
        h 13 (by decide),h 14 (by decide),h 15 (by decide)]

/-- The forward dispatch theorem returns the pure addressed memory transformation of its row. -/
theorem Range.finished_eq {r : Range w} {s : Bank w} {self : Word w} {role : Option Role}
    (hr : rangeBank s = r) (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0)
    (sel : r.selected self = some role) (pub : Arg → Word w) (m : Memory w) (bits : ℕ → Bool) :
    finishedMemory role pub s m bits = r.apply self pub m bits := by
  rw [Range.apply,sel]
  cases role with
  | none => rfl
  | some mode =>
    change rangeMemory mode pub s m bits (s 11).val = rangeMemory mode pub (r.bank self) m bits r.width.val
    rw [Range.memory_eq hr hself h1 h0, show s 11 = r.width from congrArg Range.width hr]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P048
section


-- ORIGINAL MODULE OAI.Fused.B0253x1
section


-- SOURCE OAI.Computability.BorderVNP.CubeISALengthScan
section
/-! # Executing the read-only scans at finite word width -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Reflect a fitted read-only guard, using its real execution and exact register image. -/
theorem readTest (c : Code) (s : Bank w) (m : Memory w)
    (ok : Prop) (P : NatState → Prop) (det : c.deterministic = true)
    (fit : c.relaxReject.safeReadOnly w (readings pub) (readings m) (readings s))
    (guard : c.safeReadOnly w (readings pub) (readings m) (readings s) ↔ ok)
    (out : P ⟨c.evalNat (readings pub) (readings m) (readings s), readings m⟩) :
    TestRun pub mac c s m c.slots ok P := by
  have run (good : ok) : BoundedRun pub mac c s m c.slots P := by
    obtain ⟨es,t,r,cap,eq⟩ := c.runReadOnly pub mac m s (guard.mpr good)
    exact ⟨es,t,m,r,cap,show P ⟨readings t,readings m⟩ by rw [eq]; exact out⟩
  refine ⟨run,fun r => ?_⟩
  have pass := guard.mp (r.checked det fit)
  exact ⟨pass,((run pass).asTest det).sound r |>.2⟩

/-- The cursor, exclusive bound, two loop operands, increment and pivot, together with
the caller-visible values retained after each visited position. -/
structure ScanState (regs : Reg → ℕ) (mem : ℕ → ℕ) (N A B V i : ℕ) (z : NatState) : Prop where
  /-- All words and low registers survive. -/
  kept : Kept regs mem z
  /-- Current flat ordinal or coordinate. -/
  cursor : z.reg 56 = i
  /-- The loop's exclusive bound. -/
  limit : z.reg 57 = N
  /-- Computed row or column-total base. -/
  left : z.reg 58 = A
  /-- Declared row base or candidate coordinate. -/
  right : z.reg 59 = B
  /-- Increment operand. -/
  one : z.reg 60 = 1
  /-- Width of the candidate, or zero during row verification. -/
  value : z.reg 61 = V

private theorem frameSafe (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w p m s ↔ p 0+f.val < 2^w := by
  simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

/-- Both address additions of a secondary field read fit the runtime word. -/
theorem fieldSafe (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ)
    (hf : p 0+63 < 2^w) (hh : frameField p m 63+f.val < 2^w) :
    (field d f).safeReadOnly w p m s := by
  simp (config := {decide := true}) [field,Code.block,Code.safeReadOnly,frameSafe,readFrameFixed,
    Code.evalNat,addressOpFits,hf,hh]
  omega

/-- Natural register image of a secondary field read. -/
theorem fieldValue (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (field d f).evalNat p m s =
      Function.update (Function.update (Function.update s 63 f.val) 62 (frameField p m 63 + f.val)) d
        (m (frameField p m 63 + f.val)) := by
  simp (config := {decide := true}) [field,Code.block,Code.evalNat,readFrameFixed,addressOp,
    Function.update_comm (by decide : (63 : Reg) ≠ 62)]

/-- Read-only execution preserves caller-visible state if all destinations are scratch. -/
theorem keptEval {regs : Reg → ℕ} {mem : ℕ → ℕ} {s : Bank w} {m : Memory w}
    (c : Code) (p : Arg → ℕ) (hc : c.protects 56 = true) (hk : Kept regs mem (.ofWords s m)) :
    Kept regs mem ⟨c.evalNat p (readings m) (readings s),readings m⟩ :=
  ⟨hk.1,fun j hj => (c.evalNat_protected _ _ _ hc j hj).trans (hk.2 j hj)⟩

private theorem setup (forRows : Bool) (s : Bank w) (m : Memory w)
    (h : Fits w (readings pub) (readings m)) :
    let l := layout (readings pub) (readings m)
    let c := if forRows then rowSetup else minSetup
    TestRun pub mac c s m c.slots True (ScanState (readings s) (readings m)
      (if forRows then l.entries else l.coordinates)
      (if forRows then l.actual else l.totals) (if forRows then l.claimed else l.chosen) 0 0) := by
  have ok (d : Reg) (f : Word 8) (hf : f.val ≤ 5) (z : Reg → ℕ) :=
    fieldSafe d f (readings pub) (readings m) z h.primary (by have := h.header; omega)
  have hw : 1 < 2^w := by have := h.primary; omega
  have zero : 0 < 2^w := Nat.two_pow_pos _
  have init : Kept (readings s) (readings m) (.ofWords s m) := ⟨rfl, fun _ _ => rfl⟩
  have fits0 := ok 58 0 (by decide)
  have fits1 := ok 59 1 (by decide)
  have fits2 := ok 57 2 (by decide)
  have fits3 := ok 58 3 (by decide)
  have fits4 := ok 57 4 (by decide)
  have fits5 := ok 59 5 (by decide)
  cases forRows <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    apply readTest _ s m True _ (by decide)
  all_goals try first
    | change rowSetup.safeReadOnly w (readings pub) (readings m) (readings s)
    | change minSetup.safeReadOnly w (readings pub) (readings m) (readings s)
  all_goals first
    | solve | simp (config := {decide := true}) [minSetup,rowSetup,Code.block,Code.safeReadOnly,
          fits0,fits1,fits2,fits3,fits4,fits5,hw,zero]
    | refine ⟨keptEval _ _ (by decide) init,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [layout,minSetup,rowSetup,Code.block,Code.evalNat,fieldValue]

private theorem evalReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).evalNat p m s = s := by simp [requireEq,Code.evalNat]

private theorem safeReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).safeReadOnly w p m s ↔ s x = s y := by simp [requireEq,Code.safeReadOnly]

private theorem fitReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).relaxReject.safeReadOnly w p m s := by
  simp [requireEq,Code.relaxReject,Code.safeReadOnly]

/-- Native row-equality scan, starting at the beginning of both arrays. -/
theorem rows_run (s : Bank w) (m : Memory w) (fit : Fits w (readings pub) (readings m)) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac rows s m (rowSetup.slots + l.entries*(rowBody.slots+1)+1)
      (RowsAgree l (readings m)) (Kept (readings s) (readings m)) := by
  let p := readings pub
  let mem := readings m
  let l := layout p mem
  let I := ScanState (readings s) mem l.entries l.actual l.claimed 0
  let good i := mem (l.actual+i) = mem (l.claimed+i)
  have step (i : ℕ) (hi : i < l.entries) (t : Bank w) (mt : Memory w) (hs : I i (.ofWords t mt)) :
      TestRun pub mac rowBody t mt rowBody.slots (good i) (I (i+1)) := by
    have a : l.actual+i < 2^w := by have := fit.actual; change l.actual + l.entries ≤ _ at this; omega
    have b : l.claimed+i < 2^w := by have := fit.claimed; change l.claimed + l.entries ≤ _ at this; omega
    have count : l.entries < 2^w := (m (frameField p mem 63+2)).isLt
    have inc : i+1 < 2^w := by omega
    have h56 : readings t 56 = i := hs.cursor
    have h58 : readings t 58 = l.actual := hs.left
    have h59 : readings t 59 = l.claimed := hs.right
    have h60 : readings t 60 = 1 := hs.one
    have hm : readings mt = mem := hs.kept.1
    apply readTest _ t mt _ _ (by decide)
    · change (Code.block [.binary .add 62 58 56, .load 62 62, .binary .add 63 59 56,
        .load 63 63, (requireEq 62 63).relaxReject, .binary .add 56 56 60]).safeReadOnly _ _ _ _
      simp (config := {decide := true}) [Code.block,Code.safeReadOnly,Code.evalNat_relaxReject,
        evalReqEq,fitReqEq,Code.evalNat,addressOp,addressOpFits,h56,h58,h59,h60,a,b,inc]
    · simp (config := {decide := true}) [rowBody,Code.block,safeReqEq,Code.safeReadOnly,evalReqEq,
        Code.evalNat,addressOp,addressOpFits,h56,h58,h59,h60,hm,a,b,inc,good]
    · refine ⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [rowBody,Code.block,evalReqEq,Code.evalNat,addressOp,
          h56,h58,h59,h60] <;> first | exact hs.limit | exact hs.value
  have init := setup (mac := mac) true s m fit
  apply (init.seq fun t mt hz => test_counted_loop 56 57 rowBody l.entries (fun _ => rowBody.slots)
      good I (fun _ _ hz => ⟨hz.cursor,hz.limit⟩) step 0 (Nat.zero_le _) t mt hz).mono
  · simp [Finset.sum_const,Nat.add_assoc,l,mem,p]
  · simp [RowsAgree,good,l,mem,p]
  · exact fun _ hz => hz.kept

private theorem minGuard_eval (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    minGuard.evalNat p m s = s := by simp [minGuard,requireLt,Code.evalNat]

private theorem minGuard_safe (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    minGuard.safeReadOnly w p m s ↔ if s 56 < s 59 then s 61 < s 62 else s 61 ≤ s 62 := by
  by_cases h : s 56 < s 59 <;> simp [minGuard,requireLt,Code.safeReadOnly,h]

private theorem minGuard_fit (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    minGuard.relaxReject.safeReadOnly w p m s := by
  simp [minGuard,requireLt,Code.relaxReject,Code.safeReadOnly]

private theorem ifLtReject {x y : Reg} {body : Code} {s : Bank w} {m : Memory w}
    {good : Prop} {P : NatState → Prop} {cost : ℕ}
    (next : s x < s y → TestRun pub mac body s m cost good P) :
    TestRun pub mac (.ifLt x y body .reject) s m (cost+1) (s x < s y ∧ good) P := by
  constructor
  · rintro ⟨lt,g⟩
    obtain ⟨es,t,mt,r,cap,post⟩ := (next lt).complete g
    exact ⟨_,t,mt,Runs.ifLt (by simpa [lt] using r),
      show 1+traceCost es ≤ cost+1 by omega,post⟩
  · intro es t mt r
    cases r with
    | atom atomic _ _ => cases atomic
    | ifLt run =>
      by_cases lt : s x < s y
      · rw [ite_eq_left lt] at run
        obtain ⟨ok,post⟩ := (next lt).sound run
        exact ⟨⟨lt,ok⟩,post⟩
      · rw [ite_eq_right lt] at run
        cases run with | atom ha _ _ => cases ha

/-- Range-check the raw coordinate and certify its least-minimizer property against
the actual loaded totals. A bad tie or a surplus coordinate has no returning path. -/
theorem minimum_run (s : Bank w) (m : Memory w) (fit : Fits w (readings pub) (readings m)) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac minimum s m (minSetup.slots+pivot.slots+l.coordinates*(minBody.slots+1)+2)
      (Least l (readings m)) (Kept (readings s) (readings m)) := by
  let mem := readings m
  let p := readings pub
  let l := layout p mem
  let V := mem (l.totals+l.chosen)
  let I := ScanState (readings s) mem l.coordinates l.totals l.chosen V
  let good j := if j < l.chosen then V < mem (l.totals+j) else V ≤ mem (l.totals+j)
  have step (i : ℕ) (hi : i < l.coordinates) (t : Bank w) (mt : Memory w) (hs : I i (.ofWords t mt)) :
      TestRun pub mac minBody t mt minBody.slots (good i) (I (i+1)) := by
    have a : l.totals+i < 2^w := by have := fit.totals; change l.totals+l.coordinates ≤ _ at this; omega
    have count : l.coordinates < 2^w := (m (frameField p mem 63+4)).isLt
    have inc : i+1 < 2^w := by omega
    have h56 : readings t 56 = i := hs.cursor
    have h58 : readings t 58 = l.totals := hs.left
    have h59 : readings t 59 = l.chosen := hs.right
    have h60 : readings t 60 = 1 := hs.one
    have h61 : readings t 61 = V := hs.value
    have hm : readings mt = mem := hs.kept.1
    apply readTest _ t mt _ _ (by decide)
    · change (Code.block [.binary .add 62 58 56, .load 62 62, minGuard.relaxReject,
        .binary .add 56 56 60]).safeReadOnly _ _ _ _
      simp (config := {decide := true}) [Code.block,Code.safeReadOnly,Code.evalNat_relaxReject,
        minGuard_eval,minGuard_fit,Code.evalNat,addressOp,addressOpFits,h56,h58,h60,a,inc]
    · simp (config := {decide := true}) [minBody,Code.block,minGuard_safe,Code.safeReadOnly,minGuard_eval,
        Code.evalNat,addressOp,addressOpFits,h56,h58,h59,h60,h61,hm,a,inc,good]
    · refine ⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [minBody,Code.block,minGuard_eval,Code.evalNat,addressOp,
          h56,h58,h59,h60,h61]
      exact hs.limit
  have init := setup (mac := mac) false s m fit
  have tail (t : Bank w) (mt : Memory w)
      (hs : ScanState (readings s) mem l.coordinates l.totals l.chosen 0 0 (.ofWords t mt)) :
      TestRun pub mac (.ifLt 59 57 (.seq pivot (.whileLt 56 57 minBody)) .reject) t mt
        (pivot.slots+l.coordinates*(minBody.slots+1)+2)
        (Least l mem) (Kept (readings s) mem) := by
    have guard : t 59 < t 57 ↔ l.chosen < l.coordinates := by
      change readings t 59 < readings t 57 ↔ _
      rw [show readings t 59 = l.chosen from hs.right, show readings t 57 = l.coordinates from hs.limit]
    have next (valid : t 59 < t 57) :
        TestRun pub mac (.seq pivot (.whileLt 56 57 minBody)) t mt
          (pivot.slots + (l.coordinates*(minBody.slots+1)+1)) (∀ j < l.coordinates, good j)
          (Kept (readings s) mem) := by
      have range := guard.mp valid
      have a : l.totals+l.chosen < 2^w := by have := fit.totals; change l.totals+l.coordinates ≤ _ at this; omega
      have h58 : readings t 58 = l.totals := hs.left
      have h59 : readings t 59 = l.chosen := hs.right
      have hm : readings mt = mem := hs.kept.1
      have loadPivot : TestRun pub mac pivot t mt pivot.slots True (I 0) := by
        apply readTest _ t mt _ _ (by decide)
        · change pivot.safeReadOnly _ _ _ _
          simp [pivot,Code.block,Code.safeReadOnly,addressOpFits,h58,h59,a]
        · simp [pivot,Code.block,Code.safeReadOnly,addressOpFits,h58,h59,a]
        · refine ⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_,?_,?_⟩ <;>
            simp (config := {decide := true}) [pivot,Code.block,Code.evalNat,addressOp,h58,h59,hm,V] <;>
              first | exact hs.cursor | exact hs.limit | exact hs.one
      apply (loadPivot.seq fun z mz hz => test_counted_loop 56 57 minBody l.coordinates
          (fun _ => minBody.slots) good I (fun _ _ hz => ⟨hz.cursor,hz.limit⟩) step 0 (Nat.zero_le _)
          z mz hz).mono
      · simp
      · simp
      · exact fun _ hz => hz.kept
    exact (ifLtReject next).mono (by omega) (by rw [guard]; rfl) (fun _ hz => hz)
  apply (init.seq tail).mono (by simp [l,p,mem,Nat.add_assoc]) (by simp [l,p,mem]) (fun _ hz => hz)

/-- The fixed code returns exactly on matching row declarations and a correctly
tie-broken minimizing coordinate. Its cost is linear in the two scan lengths. -/
theorem check_run (s : Bank w) (m : Memory w) (fit : Fits w (readings pub) (readings m)) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac check s m
      (rowSetup.slots + l.entries*(rowBody.slots+1)+1 +
       (minSetup.slots+pivot.slots+l.coordinates*(minBody.slots+1)+2))
      (RowsAgree l (readings m) ∧ Least l (readings m)) (Kept (readings s) (readings m)) := by
  have rowsPass := rows_run (mac := mac) s m fit
  apply rowsPass.seq
  intro t mt kept
  have hm : readings mt = readings m := kept.1
  have room : Fits w (readings pub) (readings mt) := hm ▸ fit
  have run := minimum_run (mac := mac) t mt room
  apply run.mono (by simp only [hm]; rfl) (by simp only [hm]) ?_
  intro z hz
  exact ⟨hz.1.trans hm,fun j hj => (hz.2 j hj).trans (kept.2 j hj)⟩

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALengthImage
section
/-! # The row-array and coordinate checks on physical cube declarations

Unordered pairs use their smaller symbol first. A full array has one row
at each square-grid position and a zero row at every unused position below
the diagonal. A single local row can also be checked separately by the same code.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM VPVNP.MotifBase _root_.OAI.Computability.BorderVNP.Cube Cube.Physical

variable {n d : ℕ}

/-- Row-major ordinal, with the coordinate varying fastest. -/
def entryOrder (d a : ℕ) : (Fin d × Fin d) × Fin a ≃ Fin (d*d*a) :=
  (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- Ordinary word offset of the entry in the square symbol-pair table. -/
theorem entryOrder_val (s t : Fin d) (j : Fin (n+1)) :
    (entryOrder d (n+1) ((s,t),j)).val = (s.val*d+t.val)*(n+1)+j.val := by
  change j.val+(n+1)*(t.val+d*s.val) = _
  ac_rfl

/-- Image of an unordered-pair row array, including its zero padding. -/
def StoredRows (mem : ℕ → ℕ) (base : ℕ) (rows : Sym2 (Fin d) → Fin (n+1) → ℕ) : Prop :=
  ∀ (s t : Fin d) (j : Fin (n+1)), mem (base + (entryOrder d (n+1) ((s,t),j)).val) =
    if s ≤ t then rows (Sym2.mk s t) j else 0

/-- A word-by-word scan of the two dense arrays agrees precisely on the finite
unordered-pair declarations, including diagonal pairs and an empty alphabet. -/
theorem rowsAgree_iff (l : Layout) (mem : ℕ → ℕ) {actual claimed : Sym2 (Fin d) → Fin (n+1) → ℕ}
    (count : l.entries = d*d*(n+1)) (left : StoredRows mem l.actual actual)
    (right : StoredRows mem l.claimed claimed) :
    RowsAgree l mem ↔ ∀ r j, claimed r j = actual r j := by
  constructor
  · intro eq r j
    let p := Sym2.sortEquiv r
    let k := entryOrder d (n+1) (p.val,j)
    have hk : k.val < l.entries := by rw [count]; exact k.isLt
    have h := eq k.val hk
    have hr : Sym2.mk p.val.1 p.val.2 = r := Sym2.sortEquiv.symm_apply_apply r
    have a := left p.val.1 p.val.2 j
    have b := right p.val.1 p.val.2 j
    rw [ite_eq_left p.property,hr] at a b
    exact b.symm.trans (h.symm.trans a)
  · intro eq i hi
    have range : i < d*d*(n+1) := count ▸ hi
    obtain ⟨⟨⟨s,t⟩,j⟩,h⟩ := (entryOrder d (n+1)).surjective ⟨i,range⟩
    have e : (entryOrder d (n+1) ((s,t),j)).val = i := congrArg Fin.val h
    rw [← e,left,right,eq]

/-- On a single symbol row the local scan checks exactly its coordinate entries. -/
theorem localRowsAgree_iff (l : Layout) (mem : ℕ → ℕ) (actual claimed : Fin (n+1) → ℕ)
    (count : l.entries = n+1) (left : ∀ j : Fin (n+1), mem (l.actual+j.val) = actual j)
    (right : ∀ j : Fin (n+1), mem (l.claimed+j.val) = claimed j) :
    RowsAgree l mem ↔ ∀ j, claimed j = actual j := by
  constructor
  · intro h j
    simpa [left,right] using (h j.val (by rw [count]; exact j.isLt)).symm
  · intro h j hj
    let k : Fin (n+1) := ⟨j,count ▸ hj⟩
    exact (left k).trans ((h k).symm.trans (right k).symm)

variable {blocks K h : ℕ}

/-- The physical table stores the actual selector subtotals, the claimed rows and
the crossing counts of the selected packets and singleton wires. -/
structure PhysicalImage (l : Layout) (mem : ℕ → ℕ) (b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (D : LengthDeclaration n d) : Prop where
  /-- Number of entries in the full padded array. -/
  count : l.entries = d*d*(n+1)
  /-- Number of coordinates. -/
  dimension : l.coordinates = n+1
  /-- Coordinate word carried by the public declaration. -/
  coordinate : l.chosen = D.1.val
  /-- Row values recomputed from the actual packet and singleton contributions. -/
  actual : StoredRows mem l.actual (Cube.subtotals itemRow (crossCount b s select) D.1)
  /-- Advertised pair rows as addressed by the scan. -/
  claimed : StoredRows mem l.claimed D.2
  /-- Actual directional crossing counts. -/
  totals : ∀ j : Fin (n+1), mem (l.totals+j.val) = cutWidth b s select j

/-- The native equality and minimum tests are precisely the paper's passing
declaration predicate on its concrete physical table. -/
theorem PhysicalImage.passes {l : Layout} {mem : ℕ → ℕ} {b s : ℕ}
    {select : Packet n d blocks → Selector n K h} {D : LengthDeclaration n d}
    (image : PhysicalImage l mem b s select D) :
    RowsAgree l mem ∧ Least l mem ↔ passesLengths b s select D := by
  rw [rowsAgree_iff l mem image.count image.actual image.claimed,least_iff_first l mem image.dimension,
    image.coordinate, show (fun i : Fin (n+1) => mem (l.totals+i.val)) = cutWidth b s select from
      funext image.totals, Fin.val_inj]
  change _ ↔ (∀ r j, D.2 r j = Cube.subtotals itemRow (crossCount b s select) D.1 r j) ∧ _
  constructor <;> rintro ⟨row,minimal⟩ <;> refine ⟨row,?_⟩
  · simpa only [row,sum_pair_lengths] using minimal
  · simpa only [row,sum_pair_lengths] using minimal

/-- Full native verification of the physical declaration, with measured word
ticks, preservation of memory, and rejection of every incorrect declaration. -/
theorem physical_check_run {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (regs : Bank w) (m : Memory w) (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (fit : Fits w (readings pub) (readings m))
    (image : PhysicalImage (layout (readings pub) (readings m)) (readings m) b s select D) :
    TestRun pub mac check regs m
      (rowSetup.slots + (d*d*(n+1))*(rowBody.slots+1)+1 +
       (minSetup.slots+pivot.slots+(n+1)*(minBody.slots+1)+2))
      (passesLengths b s select D) (Kept (readings regs) (readings m)) :=
  (check_run regs m fit).mono (by rw [image.count,image.dimension]) image.passes (fun _ hp => hp)

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALengthColumns
section
/-! # Reading every public column sum without modular overflow

A checked column starts with the supplied total as its residual. Each row
deducts its actual declared word, rejecting an underflow before subtraction.
At the end the residual must be zero. This checks even adversarial declarations
whose mathematical column sums exceed the representable word range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM Finset

/-- Load the declared-row base and derive the number of rows from the table shape. -/
def columnSetup : Code := .block [field 58 1, field 59 2, field 57 4,
  .binary .div 59 59 57, .constant 56 0]

/-- Initialize the current row and read the claimed total for this column. -/
def columnStart : Code := .block [field 62 3, .binary .add 62 62 56, .load 61 62,
  .constant 60 0, .constant 63 1]

/-- Deduct a row word from the residual only after checking underflow. -/
def debit : Code := .ifLt 61 62 (.seq (.constant 61 0) .reject) (.binary .sub 61 61 62)

/-- Load a row-major entry and decrement the residual. -/
def columnEntry : Code := .block [.binary .mul 62 60 57, .binary .add 62 62 56,
  .binary .add 62 58 62, .load 62 62, debit, .binary .add 60 60 63]

/-- Require the final residual to vanish, then proceed to the next column. -/
def columnEnd : Code := .block [.constant 62 0, requireEq 61 62, .binary .add 56 56 63]

/-- Check one column from the public declaration. -/
def columnBody : Code := .seq columnStart (.seq (.whileLt 60 59 columnEntry) columnEnd)

/-- Check the public totals against all the declared row entries. -/
def columns : Code := .seq columnSetup (.whileLt 56 57 columnBody)

/-- Sum of the first rows in one column of a physical row-major array. -/
def columnPrefix (l : Layout) (mem : ℕ → ℕ) (j k : ℕ) : ℕ :=
  ∑ r ∈ range k, mem (l.claimed + (r*l.coordinates+j))

/-- Each supplied total is the ordinary natural sum of the declared column. -/
def ColumnsAgree (l : Layout) (mem : ℕ → ℕ) (R : ℕ) : Prop :=
  ∀ j < l.coordinates, mem (l.totals+j) = columnPrefix l mem j R

/-- Register values retained while checking successive columns. -/
structure ColumnState (regs : Reg → ℕ) (mem : ℕ → ℕ) (l : Layout) (R j : ℕ) (z : NatState) : Prop where
  /-- Input memory and caller registers survive. -/
  kept : Kept regs mem z
  /-- Column counter. -/
  column : z.reg 56 = j
  /-- Number of columns. -/
  dim : z.reg 57 = l.coordinates
  /-- Beginning of the declared row array. -/
  base : z.reg 58 = l.claimed
  /-- Number of rows. -/
  rows : z.reg 59 = R

private structure Residual (regs : Reg → ℕ) (mem : ℕ → ℕ) (l : Layout) (R j k : ℕ) (z : NatState) : Prop where
  state : ColumnState regs mem l R j z
  row : z.reg 60 = k
  remaining : z.reg 61 = mem (l.totals+j) - columnPrefix l mem j k
  one : z.reg 63 = 1

private theorem debit_eval (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ) :
    debit.evalNat p mem reg = Function.update reg 61 (reg 61-reg 62) := by
  by_cases h : reg 61 < reg 62
  · simp [debit,Code.evalNat,h,Nat.sub_eq_zero_of_le h.le]
  · simp [debit,Code.evalNat,addressOp,h]

private theorem debit_safe {w : ℕ} (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ) :
    debit.safeReadOnly w p mem reg ↔ reg 62 ≤ reg 61 := by
  by_cases h : reg 61 < reg 62 <;> simp [debit,Code.safeReadOnly,addressOpFits,h]

private theorem debit_fit {w : ℕ} (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ) :
    debit.relaxReject.safeReadOnly w p mem reg := by
  by_cases h : reg 61 < reg 62 <;> simp [debit,Code.relaxReject,Code.safeReadOnly,addressOpFits,h]
  omega

private theorem columnPrefix_succ (l : Layout) (mem : ℕ → ℕ) (j k : ℕ) :
    columnPrefix l mem j (k+1) = columnPrefix l mem j k + mem (l.claimed+(k*l.coordinates+j)) :=
  sum_range_succ ..

private theorem residual_exact (l : Layout) (mem : ℕ → ℕ) (j R : ℕ) :
    ((∀ k < R, mem (l.claimed+(k*l.coordinates+j)) ≤ mem (l.totals+j)-columnPrefix l mem j k) ∧
     mem (l.totals+j)-columnPrefix l mem j R = 0) ↔
    mem (l.totals+j) = columnPrefix l mem j R := by
  have mono {k r : ℕ} (h : k ≤ r) : columnPrefix l mem j k ≤ columnPrefix l mem j r :=
    Finset.sum_le_sum_of_subset (range_mono h)
  constructor
  · rintro ⟨ok,zero⟩
    have bound (k : ℕ) (hk : k ≤ R) : columnPrefix l mem j k ≤ mem (l.totals+j) := by
      induction k with
      | zero => simp [columnPrefix]
      | succ k ih =>
        have b := ih (by omega)
        have e := ok k (by omega)
        rw [columnPrefix_succ]
        omega
    have := bound R le_rfl
    omega
  · intro eq
    refine ⟨fun k hk => ?_, by omega⟩
    have b := mono (show k+1 ≤ R from hk)
    rw [columnPrefix_succ] at b
    omega

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem column_entry_test (regs : Reg → ℕ) (mem : ℕ → ℕ) (l : Layout) (R j k : ℕ)
    (t : Bank w) (mt : Memory w) (hs : Residual regs mem l R j k (.ofWords t mt))
    (hj : j < l.coordinates) (hk : k < R) (area : l.claimed+R*l.coordinates ≤ 2^w) :
    TestRun pub mac columnEntry t mt columnEntry.slots
      (mem (l.claimed+(k*l.coordinates+j)) ≤ mem (l.totals+j)-columnPrefix l mem j k)
      (Residual regs mem l R j (k+1)) := by
  have indexLt : k*l.coordinates+j < R*l.coordinates := by
    calc _ < (k+1)*l.coordinates := by rw [Nat.add_mul]; omega
         _ ≤ _ := Nat.mul_le_mul_right _ hk
  have ptr : l.claimed+(k*l.coordinates+j) < 2^w := by omega
  have key : k*l.coordinates+j < 2^w := by omega
  have mul : k*l.coordinates < 2^w := by omega
  have h56 : readings t 56 = j := hs.state.column
  have h57 : readings t 57 = l.coordinates := hs.state.dim
  have h58 : readings t 58 = l.claimed := hs.state.base
  have h59 : readings t 59 = R := hs.state.rows
  have h60 : readings t 60 = k := hs.row
  have h61 : readings t 61 = mem (l.totals+j)-columnPrefix l mem j k := hs.remaining
  have h63 : readings t 63 = 1 := hs.one
  have hm : readings mt = mem := hs.state.kept.1
  have inc : k+1 < 2^w := lt_of_le_of_lt hk (by rw [← h59]; exact (t 59).isLt)
  apply readTest _ t mt _ _ (by decide)
  · change (Code.block [.binary .mul 62 60 57, .binary .add 62 62 56, .binary .add 62 58 62,
      .load 62 62, debit.relaxReject, .binary .add 60 60 63]).safeReadOnly _ _ _ _
    simp (config := {decide := true}) [Code.block,Code.safeReadOnly,Code.evalNat_relaxReject,debit_fit,
      debit_eval,Code.evalNat,addressOp,addressOpFits,h56,h57,h58,h60,h63,ptr,key,mul,inc]
  · simp (config := {decide := true}) [columnEntry,Code.block,Code.safeReadOnly,debit_safe,debit_eval,
      Code.evalNat,addressOp,addressOpFits,h56,h57,h58,h60,h61,h63,hm,ptr,key,mul,inc]
  · refine ⟨⟨keptEval _ _ (by decide) hs.state.kept,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
      simp (config := {decide := true}) [columnEntry,Code.block,debit_eval,Code.evalNat,addressOp,
        h56,h57,h58,h59,h60,h61,h63,hm,columnPrefix_succ,Nat.sub_sub]

/-- Physical ticks allowed for the setup, entry loop and final comparison of one column. -/
def columnCost (R : ℕ) := columnStart.slots + (R*(columnEntry.slots+1)+1) + columnEnd.slots

private theorem column_test (regs : Reg → ℕ) (mem : ℕ → ℕ) (l : Layout) (R j : ℕ)
    (t : Bank w) (mt : Memory w) (hs : ColumnState regs mem l R j (.ofWords t mt))
    (hf : Fits w (readings pub) mem) (layoutEq : l = layout (readings pub) mem)
    (shape : l.entries = R*l.coordinates) (hj : j < l.coordinates) :
    TestRun pub mac columnBody t mt (columnCost R)
      (mem (l.totals+j) = columnPrefix l mem j R) (ColumnState regs mem l R (j+1)) := by
  let I := Residual regs mem l R j
  let good k := mem (l.claimed+(k*l.coordinates+j)) ≤ mem (l.totals+j)-columnPrefix l mem j k
  have hm : readings mt = mem := hs.kept.1
  have h56 : readings t 56 = j := hs.column
  have h57 : readings t 57 = l.coordinates := hs.dim
  have h58 : readings t 58 = l.claimed := hs.base
  have h59 : readings t 59 = R := hs.rows
  have fw := hf.primary
  have hw : 1 < 2^w := by omega
  have fitTotal := hf.totals
  rw [← layoutEq] at fitTotal
  have addr : l.totals+j < 2^w := by omega
  have ptr : mem (frameField (readings pub) mem 63+3) = l.totals := by rw [layoutEq]; rfl
  have read (z : Reg → ℕ) := fieldSafe 62 (3 : Word 8) (readings pub) mem z hf.primary
    (by change frameField (readings pub) mem 63+3 < 2^w; have := hf.header; omega)
  have start : TestRun pub mac columnStart t mt columnStart.slots True (I 0) := by
    apply readTest _ t mt _ _ (by decide)
    · change columnStart.safeReadOnly _ _ _ _
      simp (config := {decide := true}) [columnStart,Code.block,Code.safeReadOnly,fieldValue,
        hm,read,addressOpFits,ptr,h56,addr,hw]
    · simp (config := {decide := true}) [columnStart,Code.block,Code.safeReadOnly,fieldValue,
        hm,read,addressOpFits,ptr,h56,addr,hw]
    · refine ⟨⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [columnStart,Code.block,Code.evalNat,fieldValue,hm,ptr,addressOp,
          h56,h57,h58,h59,columnPrefix]
  have area := hf.claimed
  rw [← layoutEq,shape] at area
  have loop (u : Bank w) (mu : Memory w) (hi : I 0 (.ofWords u mu)) :
      TestRun pub mac (.whileLt 60 59 columnEntry) u mu (R*(columnEntry.slots+1)+1)
        (∀ k < R, good k) (I R) := by
    apply (test_counted_loop 60 59 columnEntry R (fun _ => columnEntry.slots) good I
      (fun _ _ hz => ⟨hz.row,hz.state.rows⟩)
      (fun k hk u mu h => column_entry_test regs mem l R j k u mu h hj hk area) 0 (Nat.zero_le _)
      u mu hi).mono (by simp) (by simp) (fun _ hz => hz)
  have finish (u : Bank w) (mu : Memory w) (hi : I R (.ofWords u mu)) :
      TestRun pub mac columnEnd u mu columnEnd.slots (mem (l.totals+j)-columnPrefix l mem j R = 0)
        (ColumnState regs mem l R (j+1)) := by
    have q56 : readings u 56 = j := hi.state.column
    have q61 : readings u 61 = mem (l.totals+j)-columnPrefix l mem j R := hi.remaining
    have q63 : readings u 63 = 1 := hi.one
    have inc : j+1 < 2^w := lt_of_le_of_lt hj (by rw [← h57]; exact (t 57).isLt)
    have ev (z : Reg → ℕ) : (requireEq 61 62).evalNat (readings pub) (readings mu) z = z := by
      simp [requireEq,Code.evalNat]
    have req (z : Reg → ℕ) :
        (requireEq 61 62).safeReadOnly w (readings pub) (readings mu) z ↔ z 61 = z 62 := by
      simp [requireEq,Code.safeReadOnly]
    have relax (z : Reg → ℕ) : (requireEq 61 62).relaxReject.safeReadOnly w (readings pub) (readings mu) z := by
      simp [requireEq,Code.relaxReject,Code.safeReadOnly]
    apply readTest _ u mu _ _ (by decide)
    · change (Code.block [.constant 62 0, (requireEq 61 62).relaxReject, .binary .add 56 56 63]).safeReadOnly _ _ _ _
      simp (config := {decide := true}) [Code.block,Code.safeReadOnly,relax,Code.evalNat_relaxReject,ev,
        Code.evalNat,addressOpFits,q56,q63,inc]
    · simp (config := {decide := true}) [columnEnd,Code.block,Code.safeReadOnly,req,ev,Code.evalNat,
        addressOpFits,q56,q61,q63,inc]
    · refine ⟨keptEval _ _ (by decide) hi.state.kept,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [columnEnd,Code.block,ev,Code.evalNat,addressOp,q56,q63] <;>
          first | exact hi.state.dim | exact hi.state.base | exact hi.state.rows
  apply (start.seq fun u mu hi => (loop u mu hi).seq finish).mono
  · simp [columnCost,Nat.add_assoc]
  · simpa only [true_and] using residual_exact l mem j R
  · exact fun _ hp => hp

/-- The actual nested native loop recomputes and verifies every declared column
total. The address and shape hypotheses concern public lengths only. No fit bound
is assumed on the natural sum of adversarial row words. -/
theorem columns_run (s : Bank w) (m : Memory w) (fit : Fits w (readings pub) (readings m)) (R : ℕ)
    (shape : (layout (readings pub) (readings m)).entries = R*(layout (readings pub) (readings m)).coordinates)
    (positive : 0 < (layout (readings pub) (readings m)).coordinates) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac columns s m (columnSetup.slots+l.coordinates*(columnCost R+1)+1)
      (ColumnsAgree l (readings m) R) (Kept (readings s) (readings m)) := by
  let p := readings pub
  let mem := readings m
  let l := layout p mem
  let I := ColumnState (readings s) mem l R
  let ok j := mem (l.totals+j) = columnPrefix l mem j R
  have fieldOk (d : Reg) (f : Word 8) (hf : f.val ≤ 5) (z : Reg → ℕ) :=
    fieldSafe d f p mem z fit.primary (by have := fit.header; change frameField p mem 63+5 < _ at this; omega)
  have f1 := fieldOk 58 1 (by decide)
  have f2 := fieldOk 59 2 (by decide)
  have f4 := fieldOk 57 4 (by decide)
  have p1 : mem (frameField p mem 63+1) = l.claimed := rfl
  have p2 : mem (frameField p mem 63+2) = l.entries := rfl
  have p4 : mem (frameField p mem 63+4) = l.coordinates := rfl
  have pos : 0 < l.coordinates := positive
  have div : l.entries/l.coordinates = R := by rw [shape]; exact Nat.mul_div_left _ pos
  have keep : Kept (readings s) mem (.ofWords s m) := ⟨rfl,fun _ _ => rfl⟩
  have setup : TestRun pub mac columnSetup s m columnSetup.slots True (I 0) := by
    apply readTest _ s m _ _ (by decide)
    · change columnSetup.safeReadOnly w p mem (readings s)
      simp (config := {decide := true}) [columnSetup,Code.block,Code.safeReadOnly,f1,f2,f4,fieldValue,p4,
        addressOpFits,pos]
    · change columnSetup.safeReadOnly w p mem (readings s) ↔ True
      simp (config := {decide := true}) [columnSetup,Code.block,Code.safeReadOnly,f1,f2,f4,fieldValue,p4,
        addressOpFits,pos]
    · change I 0 ⟨columnSetup.evalNat p mem (readings s), mem⟩
      refine ⟨keptEval _ _ (by decide) keep,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [columnSetup,Code.block,Code.evalNat,fieldValue,p1,p2,p4,addressOp,div]
  apply (setup.seq fun t mt hi => test_counted_loop 56 57 columnBody l.coordinates (fun _ => columnCost R)
    ok I (fun _ _ h => ⟨h.column,h.dim⟩)
    (fun j hj t mt h => column_test (readings s) mem l R j t mt h fit rfl shape hj)
    0 (Nat.zero_le _) t mt hi).mono
  · simp [l,p,mem,Nat.add_assoc]
  · simp [ColumnsAgree,l,p,mem,ok]
  · exact fun _ hz => hz.kept

/-- Public global checks used independently of a team's local row comparisons. -/
def publicMinimum : Code := .seq columns minimum

/-- Both loops run on arbitrary declaration words, checking exact natural totals
and the least minimizing coordinate without trusting any supplied total. -/
theorem publicMinimum_run (s : Bank w) (m : Memory w) (fit : Fits w (readings pub) (readings m)) (R : ℕ)
    (shape : (layout (readings pub) (readings m)).entries = R*(layout (readings pub) (readings m)).coordinates)
    (positive : 0 < (layout (readings pub) (readings m)).coordinates) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac publicMinimum s m
      (columnSetup.slots+l.coordinates*(columnCost R+1)+1 +
       (minSetup.slots+pivot.slots+l.coordinates*(minBody.slots+1)+2))
      (ColumnsAgree l (readings m) R ∧ Least l (readings m)) (Kept (readings s) (readings m)) := by
  apply (columns_run s m fit R shape positive).seq
  intro t mt kept
  have hm : readings mt = readings m := kept.1
  apply (minimum_run (mac := mac) t mt (hm ▸ fit)).mono (by rw [hm]) (by rw [hm]) ?_
  intro z hz
  exact ⟨hz.1.trans hm,fun j hj => (hz.2 j hj).trans (kept.2 j hj)⟩

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALengthVerified
section
/-! # Distributed declaration checks with untrusted public totals

Each pair can verify its own row. The common public scan checks the natural
column sums of all advertised rows, including padding, before it checks the
minimum. Therefore any tuple of passing local checks and any passing public
check force the unique physical declaration and every auxiliary total word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM VPVNP.MotifBase _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Finset

variable {n d blocks K h : ℕ}

/-- The physical row-major column sum counts each unordered row exactly once. -/
theorem StoredRows.column_sum {l : Layout} {mem : ℕ → ℕ} {rows : Sym2 (Fin d) → Fin (n+1) → ℕ}
    (image : StoredRows mem l.claimed rows) (dim : l.coordinates = n+1) (j : Fin (n+1)) :
    columnPrefix l mem j.val (d*d) = ∑ r, rows r j := by
  classical
  let sorted (p : Fin d × Fin d) := p.1 ≤ p.2
  let value (p : Fin d × Fin d) := rows (Sym2.mk p.1 p.2) j
  let rowValue (k : Fin (d*d)) := mem (l.claimed+(k.val*l.coordinates+j.val))
  have hit (p : Fin d × Fin d) : rowValue (finProdFinEquiv p) =
      if sorted p then value p else 0 := by
    have offset : (entryOrder d (n+1) (p,j)).val = (finProdFinEquiv p).val*l.coordinates+j.val := by
      rw [dim]
      change j.val + (n+1)*(finProdFinEquiv p).val = (finProdFinEquiv p).val*(n+1)+j.val
      ac_rfl
    simpa only [rowValue,← offset] using image p.1 p.2 j
  calc
    columnPrefix l mem j.val (d*d) = ∑ k, rowValue k :=
      (Fin.sum_univ_eq_sum_range (fun k => mem (l.claimed+(k*l.coordinates+j.val))) (d*d)).symm
    _ = ∑ p, rowValue (finProdFinEquiv p) := (Equiv.sum_comp finProdFinEquiv rowValue).symm
    _ = ∑ p, if sorted p then value p else 0 := sum_congr rfl (fun p _ => hit p)
    _ = ∑ p : {p // sorted p}, value p.val := by
      rw [← sum_filter, sum_subtype (p := sorted) (univ.filter sorted) (fun _ => by simp) value]
    _ = ∑ r, rows r j := Fintype.sum_equiv Sym2.sortEquiv.symm _ _ fun _ => rfl

/-- Public acceptance pins every auxiliary total word to the actual declared
column sum, and selects the exact first minimum of these mathematical sums. -/
theorem public_iff {l : Layout} {mem : ℕ → ℕ} {D : LengthDeclaration n d}
    (stored : StoredRows mem l.claimed D.2) (dim : l.coordinates = n+1) (index : l.chosen = D.1.val) :
    ColumnsAgree l mem (d*d) ∧ Least l mem ↔
      (∀ j : Fin (n+1), mem (l.totals+j.val) = ∑ r, D.2 r j) ∧
      D.1 = firstMinimum (fun j => ∑ r, D.2 r j) := by
  have col : ColumnsAgree l mem (d*d) ↔ ∀ j : Fin (n+1), mem (l.totals+j.val) = ∑ r, D.2 r j := by
    constructor
    · intro ok j
      exact (ok j.val (by rw [dim]; exact j.isLt)).trans (stored.column_sum dim j)
    · intro ok j hj
      let k : Fin (n+1) := ⟨j,dim ▸ hj⟩
      exact (ok k).trans (stored.column_sum dim k).symm
  rw [col,least_iff_first l mem dim,index,Fin.val_inj]
  constructor <;> rintro ⟨table,i⟩ <;> refine ⟨table,?_⟩ <;>
    simpa only [table] using i

/-- Check the columns and minimum on the common declaration, and the actual
pair rows on the recomputed selector data. -/
def verified : RoutingISA.Code := .seq rows publicMinimum

/-- All local rows and the global declaration pass precisely when the paper's
predicate passes and the auxiliary totals equal its forced column sums. This
statement imposes no assumption on the values of the supplied total words. -/
theorem verified_run {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (regs : Bank w) (m : Memory w) (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (fit : Fits w (readings pub) (readings m))
    (shape : (layout (readings pub) (readings m)).entries = d*d*(n+1))
    (dim : (layout (readings pub) (readings m)).coordinates = n+1)
    (index : (layout (readings pub) (readings m)).chosen = D.1.val)
    (actual : StoredRows (readings m) (layout (readings pub) (readings m)).actual
      (Cube.subtotals itemRow (crossCount b s select) D.1))
    (declared : StoredRows (readings m) (layout (readings pub) (readings m)).claimed D.2) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac verified regs m
      (rowSetup.slots + d*d*(n+1)*(rowBody.slots+1)+1 +
        (columnSetup.slots+(n+1)*(columnCost (d*d)+1)+1 +
          (minSetup.slots+pivot.slots+(n+1)*(minBody.slots+1)+2)))
      (passesLengths b s select D ∧ ∀ j : Fin (n+1), readings m (l.totals+j.val) = ∑ r, D.2 r j)
      (Kept (readings regs) (readings m)) := by
  let l := layout (readings pub) (readings m)
  have row : RowsAgree l (readings m) ↔ ∀ r j, D.2 r j = Cube.subtotals itemRow (crossCount b s select) D.1 r j :=
    rowsAgree_iff l (readings m) shape actual declared
  have stage (t : Bank w) (mt : Memory w) (kept : Kept (readings regs) (readings m) (.ofWords t mt)) := by
    have hm : readings mt = readings m := kept.1
    have shape' : (layout (readings pub) (readings mt)).entries =
        d*d*(layout (readings pub) (readings mt)).coordinates := by rw [hm,shape,dim]
    have pos : 0 < (layout (readings pub) (readings mt)).coordinates := by rw [hm,dim]; omega
    have run := publicMinimum_run (mac := mac) t mt (hm ▸ fit) (d*d) shape' pos
    refine run.mono (ok' := ColumnsAgree l (readings m) (d*d) ∧ Least l (readings m))
      (Q := Kept (readings regs) (readings m))
      (cost' := columnSetup.slots+(n+1)*(columnCost (d*d)+1)+1 +
          (minSetup.slots+pivot.slots+(n+1)*(minBody.slots+1)+2))
      (by rw [hm,dim]) (by rw [hm]) ?_
    intro z hz
    exact ⟨hz.1.trans hm,fun j hj => (hz.2 j hj).trans (kept.2 j hj)⟩
  apply ((rows_run regs m fit).seq stage).mono (by rw [shape]) ?_ (fun _ hp => hp)
  rw [row,public_iff declared dim index]
  change (_ ∧ (_ ∧ _)) ↔ (_ ∧ _) ∧ _
  tauto

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderOffsets
section
/-! # Compact offsets of the cube declaration in the common header

The coordinate word comes first. The remaining words visit sorted symbol
pairs in row-major order with candidate cuts varying fastest. The native
dense row table includes a zero lower triangle, but this triangle consumes
no input bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open RoutingISA.CubeLengths

/-- Whether dense row-major field `k` belongs to the unordered-pair triangle. -/
def upper (d a k : ℕ) : Prop := k/a/d ≤ k/a%d

instance (d a k : ℕ) : Decidable (upper d a k) := inferInstanceAs (Decidable (_ ≤ _ : Prop))

/-- The number of actual declaration fields preceding the dense table cursor. -/
def fieldsBefore (d a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => fieldsBefore d a k + (decide (upper d a k)).toNat

/-- Address of the next actual field at this dense cursor. -/
def fieldStart (source d a cw rw k : ℕ) : ℕ := source+cw+fieldsBefore d a k*rw

/-- Division and remainder in the native loop test exactly the ordered pair
used by the square table's finite enumeration. -/
theorem upper_iff {d a : ℕ} (k : Fin (d*d*a)) :
    upper d a k.val ↔ ((entryOrder d a).symm k).1.1 ≤ ((entryOrder d a).symm k).1.2 := Iff.rfl

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamPublicMinimumReturn
section
/-! # Recovering the advertised minimum and every total from a public return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CubeLengths Cube.Physical VPVNP.BurstRAM

/-- A returned public verifier forces the advertised first minimum and the exact sum
in each physical totals cell, including when the incoming totals were untrusted. -/
theorem publicMinimum_return {w n d : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r : Bank w} {m : Memory w} {es t mt} (decl : LengthDeclaration n d)
    (run : Runs pub mac publicMinimum r m es t mt) (fit : Fits w (readings pub) (readings m))
    (shape : (layout (readings pub) (readings m)).entries = d*d*(n+1))
    (dim : (layout (readings pub) (readings m)).coordinates = n+1)
    (index : (layout (readings pub) (readings m)).chosen = decl.1.val)
    (table : StoredRows (readings m) (layout (readings pub) (readings m)).claimed decl.2) :
    decl.1 = firstMinimum (fun j => ∑ row, decl.2 row j) ∧
      ∀ j : Fin (n+1), readings m ((layout (readings pub) (readings m)).totals+j.val) = ∑ row, decl.2 row j := by
  have checked := ((publicMinimum_run (mac := mac) r m fit (d*d) (by rw [dim,shape])
    (by rw [dim]; omega)).sound run).1
  exact ((public_iff table dim index).mp checked).symm

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamNativeFrame
section
/-! # Native frame loading and team-total initialization -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Read the group count and its three arrays from fields 74–77.
Field 1 is the common physical team count. -/
def loadTeamLayout : Code := .block [
  .constant 0 0, .constant 1 1, readFrame 3 62 63 1, readFrame 4 62 63 74,
  readFrame 5 62 63 75, readFrame 6 62 63 76, readFrame 7 62 63 77]

/-- Numeric contents of the group-assignment frame. -/
structure Layout.Frame (l : Layout) (frame : ℕ) (mem : ℕ → ℕ) : Prop where
  teamCount : mem (frame+1) = l.r+1
  groupCount : mem (frame+74) = l.groups
  weightBase : mem (frame+75) = l.weights
  totalBase : mem (frame+76) = l.totals
  ownerBase : mem (frame+77) = l.owners

/-- Every parameter used by the scheduler is read from its physical frame. -/
theorem run_loadTeamLayout {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout)
    (fit : readings pub 0+77 < 2^w) (h : l.Frame (readings pub 0) (readings m)) :
    BoundedRun pub macros loadTeamLayout s m loadTeamLayout.slots
      (fun z => l.Ready z ∧ z.mem = readings m) := by
  have safe (d : Reg) (f : Word 8) (z : NatState) (hf : f.val ≤ 77) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by omega)
  apply (loadTeamLayout.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
      simp (config := {decide := true}) [loadTeamLayout,Code.block,Code.fixedEval,
        readFrame_fixedEval,Code.evalNat,NatState.ofWords,h.teamCount,h.groupCount,
        h.weightBase,h.totalBase,h.ownerBase]
  · simp (config := {decide := true}) [loadTeamLayout,Code.block,Code.fixedSafe,Code.safeReadOnly,
      safe _ _ _ (by decide : (1 : Word 8).val ≤ 77), safe _ _ _ (by decide : (74 : Word 8).val ≤ 77),
      safe _ _ _ (by decide : (75 : Word 8).val ≤ 77), safe _ _ _ (by decide : (76 : Word 8).val ≤ 77),
      safe _ _ _ (by decide : (77 : Word 8).val ≤ 77)]
    by_contra he; subst w; simp at fit

/-- Initialize all team totals before the public traversal of the group table. -/
def clearTotals : Code := .seq (.copy 9 0) (.whileLt 9 3 (.block [
  .binary .add 12 6 9, .store 12 0, .binary .add 9 9 1]))

/-- Initialization produces precisely the empty group prefix, preserving all
addresses outside the team-total array. -/
theorem run_clearTotals {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws : ℕ → ℕ) (al : l.Allocated w)
    (ready : l.Ready (.ofWords s m)) :
    BoundedRun pub macros clearTotals s m (4*(l.r+1)+2)
      (fun z => l.Ready z ∧ Tables l ws (readings m) 0 z.mem) := by
  let b := Code.block [.binary .add 12 6 9, .store 12 0, .binary .add 9 9 1]
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 9 = i ∧
    z.mem = zeroPrefix l.totals i (readings m)
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 9 = i ∧ z.reg 3 = l.r+1 :=
    ⟨h.2.1,h.1.teamCount⟩
  have step (i : ℕ) (hi : i < l.r+1) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros b u mu 3 (P (i+1)) := by
    let z := NatState.ofWords u mu
    have h0 : z.reg 0 = 0 := h.1.zeroReg
    have h1 : z.reg 1 = 1 := h.1.oneReg
    have h6 : z.reg 6 = l.totals := h.1.totalBase
    have h9 : z.reg 9 = i := h.2.1
    have hf : l.totals+i < 2^w := al.totalsFit ⟨i,hi⟩
    have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi (h.1.teamCount ▸ (u 3).isLt)
    have safe : b.fixedSafe w (readings pub) z := by
      simp (config := {decide := true}) [b,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
        Code.safeReadOnly,addressOpFits,h6,h9,h1,hf,inc]
    apply (b.runFixed pub macros u mu safe).mono (by decide)
    rintro y rfl
    refine ⟨h.1.congr (fun j hj => b.fixedEval_protected _ _ (by decide) j hj),?_,?_⟩
    · change (b.fixedEval _ z).reg 9 = i+1
      simp (config := {decide := true}) [b,Code.block,Code.fixedEval,Code.evalNat,addressOp,h9,h1]
    · change (b.fixedEval _ z).mem = _
      simp (config := {decide := true}) [b,Code.block,Code.fixedEval,Code.evalNat,addressOp,h6,h9,h0]
      rw [show z.mem = _ from h.2.2,extend_zeroPrefix]
  have run := ((Code.copy 9 0).runFixed pub macros s m trivial).seq (b := .whileLt 9 3 b)
    (t := (l.r+1-0)*(3+1)+1) (Q := P (l.r+1)) (fun u mu hu =>
    run_counted_loop pub macros 9 3 b (l.r+1) 3 P regs step 0 (by omega) u mu (by
      rw [hu]
      refine ⟨ready.congr (fun j hj => Code.fixedEval_protected _ _ _ (by decide) j hj),?_,?_⟩
      · simpa [Code.fixedEval,Code.evalNat] using ready.zeroReg
      · funext a
        simp [RoutingISA.zeroPrefix,Code.fixedEval,NatState.ofWords]))
  apply run.mono (by change 1+(l.r+1-0)*(3+1)+1 ≤ 4*(l.r+1)+2; omega)
  rintro z ⟨hz,_,hm⟩
  rw [hm]
  refine ⟨hz,⟨?_,fun i hi => False.elim (Nat.not_lt_zero i hi),?_⟩⟩
  · intro j
    simp [RoutingISA.zeroPrefix,loads,j.isLt]
  · intro a ht _
    have hn : ¬ (l.totals ≤ a ∧ a < l.totals+(l.r+1)) := by
      rintro ⟨hlo,hhi⟩
      exact ht ⟨a-l.totals,by omega⟩ (by dsimp; omega)
    simp [RoutingISA.zeroPrefix,hn]

end Cube.TeamNative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderInstallWriter
section
/-! # Writing the thirteen static fields into physical memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM Packing.Directory.ISA

/-- Registers in the order used by the decoder of the secondary header. -/
def columns : List Reg := [21,22,23,24,25,26,27,28,29,30,31,32,33]

/-- All thirteen stores give exactly the specified secondary memory image. -/
theorem write_run {w n bits : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Inputs) (fit : l.Fits w n bits (readings pub 0))
    (st : Static l (readings s)) (vol : readings s 27 = l.volume n bits)
    (cw : readings s 31 = Nat.clog 2 l.a) (rw : readings s 32 = Nat.clog 2 (l.cap+1)) :
    BoundedRun pub mac (pushWords columns) s m 27 (fun z => z.mem = l.image n bits (readings m)) := by
  have room : l.header+13 < 2^w := by have h := fit.bank; unfold Inputs.packetBase at h; omega
  have h20 : s 20 = DiagonalResidueRAM.word w l.header := Fin.ext <| st.header.trans
    (DiagonalResidueRAM.word_val _ _ (by omega)).symm
  have hw : 1 < 2^w := by omega
  have h1 : s 1 = 1 := Fin.ext <| st.one.trans (by simp [Nat.mod_eq_of_lt hw])
  obtain ⟨es,run,cost⟩ := pushWords_runs pub mac columns s m l.header h20 h1 room (by decide)
  refine ⟨es,_,_,run,cost.le,?_⟩
  change readings (putWords m l.header (columns.map s)) = _
  funext addr
  by_cases h : l.header ≤ addr ∧ addr < l.header+13
  · simp only [Inputs.image, h]
    let i : Fin (columns.map s).length := ⟨addr-l.header,by change _ < 13; omega⟩
    have hi : l.header+i.val = addr := by dsimp [i]; omega
    have read := putWords_read m l.header (columns.map s) i
    rw [hi] at read
    change (putWords m l.header (columns.map s) addr).val = _
    rw [read]
    change ((columns.map s)[i.val]).val = l.value n bits i.val
    generalize i = k
    obtain ⟨k,hk⟩ := k
    change k < 13 at hk
    rcases st with ⟨_,_,h21,h22,h23,h24,h25,h26,h28,h29,h30,h33⟩
    change (s _).val = _ at h21 h22 h23 h24 h25 h26 h28 h29 h30 h33 vol cw rw
    interval_cases k <;> simp [columns,Inputs.value, *]
  · simp only [Inputs.image, h, ite_false,readings]
    rw [putWords_outside _ _ _ _ (by change addr < l.header ∨ l.header+13 ≤ addr; omega)]

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0269x0
section


-- SOURCE OAI.Computability.BorderVNP.TransmissionInverseBit
section
/-! # Inverting the physical transmission bit handlers

Arithmetic address safety alone is assumed. For a sending team, a successful native
return itself establishes equality of the actual source and link words. The only
handler consuming a private bit is the locally shared case.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Whether a fragment has neither stores nor private burst writes. -/
def Code.storeFree : Code → Bool
  | .store .. | .call .. => false
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => a.storeFree && b.storeFree
  | .whileLt _ _ a => a.storeFree
  | _ => true

/-- A store-free returning fragment leaves the entire actual memory unchanged. -/
theorem Runs.memory_eq_of_storeFree {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c s m es t mt} (r : Runs pub macros c s m es t mt) (h : c.storeFree = true) : mt = m := by
  induction r with
  | @atom c s m a t z bits atomic ha hb =>
    cases c <;> simp only [Code.isAtom, Code.storeFree] at atomic h <;> try contradiction
    case binary op d i j =>
      simp only [Code.atom] at ha
      split at ha <;> simp [TeamRAM.Instr.action] at ha
      subst a; rfl
    all_goals simp [Code.atom, TeamRAM.Instr.action] at ha
    all_goals subst a; rfl
  | seq _ _ ih jh =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    exact (jh hr).trans (ih hl)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    exact ih (by split <;> assumption)
  | whileDone => rfl
  | whileStep _ _ _ ih jh => exact (jh h).trans (ih h)

namespace Transmission

variable {w : ℕ}

/-- Address arithmetic hypotheses for a bit handler. A sender's data check is a
separate assertion that is forced by successful native execution. -/
def Role.addressSafe (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) : Prop :=
  match mode with
  | .sharedHere | .dataHere => True
  | .sendData | .receiveA => (endpoint 10).safeReadOnly w (readings pub) (readings m) (readings s)
  | .receiveB => (endpoint 9).safeReadOnly w (readings pub) (readings m) (readings s)

/-- Choices of one bit interval, empty at every transmitting or receiving endpoint. -/
def Role.bits (mode : Role) (b : Bool) : List Bool := if mode = .sharedHere then [b] else []

/-- A canonical step has precisely the specified choices and physical effects. -/
theorem role_runs_bits (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) (ok : mode.permits pub s m) :
    ∃ es t, Runs pub macros mode.bitCode s m es t (mode.output pub s m b) ∧
      es.flatMap TeamRAM.Event.choices = mode.bits b ∧ sameRange s t ∧ traceCost es ≤ mode.bitCode.slots := by
  by_cases hs : mode = .sharedHere
  · subst mode
    obtain ⟨es,t,r,_,hb,hl⟩ := localShared_runs pub macros s m b
    exact ⟨es,t,r,by simpa [Role.bits] using hb,hl,r.cost_le_slots (by decide)⟩
  · obtain ⟨es,t,r,hc,hl⟩ := role_runs mode pub macros s m b ok
    have hd : mode.bitCode.deterministic = true := by cases mode <;> first | decide | contradiction
    exact ⟨es,t,r, by simpa [Role.bits, hs] using Pins.noChoices r hd, hl, hc⟩

/-- A successful bit-handler return determines its permittedness, its exact memory
update, and its choice string. Sender agreement is inferred from the physical comparison. -/
theorem role_sound (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (safe : mode.addressSafe pub s m) {es t mt}
    (r : Runs pub macros mode.bitCode s m es t mt) :
    let b := (es.flatMap TeamRAM.Event.choices).headD false
    mode.permits pub s m ∧ mt = mode.output pub s m b ∧
      es.flatMap TeamRAM.Event.choices = mode.bits b ∧ sameRange s t ∧ traceCost es ≤ mode.bitCode.slots := by
  let b := (es.flatMap TeamRAM.Event.choices).headD false
  have hp : mode.permits pub s m := by
    cases mode with
    | sendData =>
      have hm := r.memory_eq_of_storeFree (by decide)
      exact ⟨safe, (send_runs_iff pub macros s m safe).mp ⟨es,t, hm ▸ r⟩⟩
    | sharedHere | dataHere | receiveA | receiveB => exact safe
  obtain ⟨fs,u,rr,hbits,hu,hcost⟩ := role_runs_bits mode pub macros s m b hp
  have compat : ∃ tail tail' : List Bool, fs.flatMap TeamRAM.Event.choices ++ tail =
      es.flatMap TeamRAM.Event.choices ++ tail' := by
    rw [hbits, Role.bits]
    by_cases h : mode = .sharedHere
    · simp only [h, ite_true]
      cases he : es.flatMap TeamRAM.Event.choices with
      | nil => exact ⟨[], [b], by simp⟩
      | cons v vs => exact ⟨vs, [], by simp [b, he]⟩
    · exact ⟨es.flatMap TeamRAM.Event.choices, [], by simp [h]⟩
  obtain ⟨u',v',he⟩ := compat
  obtain ⟨etr, eb, em⟩ := DiagonalResidueRAM.unique_returns (by cases mode <;> decide) rr r he
  exact ⟨hp, em.symm, (congrArg (List.flatMap TeamRAM.Event.choices) etr.symm).trans hbits, eb ▸ hu, etr ▸ hcost⟩

end Transmission
end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionInverseScan
section
/-! # Recovering the actual local choices and sender checks of a full bit scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A loop invariant carrying the chronological binary choice stream. -/
theorem Runs.while_choices_invariant {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt)
    (cursor bound : Reg) (body : Code) (Inv : List Bool → Bank w → Memory w → Prop)
    (step : ∀ {bs s m es t mt}, Inv bs s m → s cursor < s bound →
      Runs pub macros body s m es t mt → Inv (bs ++ es.flatMap TeamRAM.Event.choices) t mt)
    (same : c = .whileLt cursor bound body) (bs : List Bool) (init : Inv bs s m) :
    Inv (bs ++ es.flatMap TeamRAM.Event.choices) t mt ∧ ¬t cursor < t bound := by
  induction run generalizing bs with
  | atom ha _ _ => subst same; cases ha
  | seq | ifEq | ifLt | choose => contradiction
  | whileDone hg => cases same; exact ⟨by simpa [tick] using init, hg⟩
  | whileStep hg r _ _ ih =>
    cases same
    simpa [tick, List.append_assoc] using ih rfl _ (step init hg r)

namespace Transmission



variable {w : ℕ}

/-- The trace word for the first `k` positions of a role, empty at nonlocal roles. -/
def Role.prefixBits (mode : Role) (k : ℕ) (bits : ℕ → Bool) : List Bool :=
  if mode = .sharedHere then List.ofFn (fun i : Fin k => bits i.val) else []

/-- Choices beyond a prefix do not affect that prefix's actual memory. -/
theorem rangeMemory_congr (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    {a b : ℕ → Bool} {k : ℕ} (h : ∀ i < k, a i = b i) :
    rangeMemory mode pub s m a k = rangeMemory mode pub s m b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rangeMemory, h k (by omega), ih (fun i hi => h i (by omega))]

private theorem prefixBits_update (mode : Role) (k : ℕ) (a : ℕ → Bool) (v : Bool) :
    mode.prefixBits k a ++ mode.bits v = mode.prefixBits (k+1) (Function.update a k v) := by
  by_cases h : mode = .sharedHere
  · simp only [Role.prefixBits, Role.bits, h, ite_true, List.ofFn_succ', List.concat_eq_append,
      Fin.val_last, Fin.val_castSucc, Function.update_self]
    congr 2
    funext i
    exact (Function.update_of_ne (Nat.ne_of_lt i.isLt) ..).symm
  · simp [Role.prefixBits, Role.bits, h]

private theorem permits_congr (mode : Role) (pub : Arg → Word w) {s t : Bank w} {m : Memory w}
    (h : sameRange s t) (safe : mode.addressSafe pub t m) (ok : mode.permits pub s m) :
    mode.permits pub t m := by
  cases mode with
  | sendData =>
    refine ⟨safe, ?_⟩
    have eq := ok.2
    simpa only [endpointNat_eq, h 10 (by decide), h 12 (by decide), h 15 (by decide), h 16 (by decide)]
      using eq
  | sharedHere | dataHere | receiveA | receiveB => exact safe

/-- All endpoint arithmetic stays in range on each possible guessed prefix. This
assumption does not require any source/link equality. -/
def SafeScan (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) : Prop :=
  ∀ bits : ℕ → Bool, ∀ j < (s 11).val, ∀ t,
    sameRange (Function.update s 16 (Fin.ofNat _ j)) t →
    mode.addressSafe pub t (rangeMemory mode pub s m bits j)

/-- Every returning scan has the precise memory and guess effects of a permitted
role assignment. The guard's exit also fixes the final offset exactly. -/
theorem scan_sound (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h1 : s 1 = 1) (h0 : s 16 = 0) (safe : SafeScan mode pub s m)
    {es t mt} (r : Runs pub macros (scan mode.bitCode) s m es t mt) :
    ∃ bits : ℕ → Bool, es.flatMap TeamRAM.Event.choices = mode.prefixBits (s 11).val bits ∧
      mt = rangeMemory mode pub s m bits (s 11).val ∧ sameRange (Function.update s 16 (s 11)) t ∧
      Ready (some mode) pub s m bits := by
  let N := (s 11).val
  let bank (i : ℕ) := Function.update s 16 (Fin.ofNat _ i)
  let mem (bits : ℕ → Bool) (i : ℕ) := rangeMemory mode pub s m bits i
  let Inv (bs : List Bool) (t : Bank w) (mt : Memory w) :=
    ∃ i ≤ N, ∃ bits : ℕ → Bool, bs = mode.prefixBits i bits ∧
      sameRange (bank i) t ∧ mt = mem bits i ∧
      ∀ j < i, ∀ v, sameRange (bank j) v → mode.permits pub v (mem bits j)
  have cursor {i : ℕ} {v : Bank w} (hi : i ≤ N) (hv : sameRange (bank i) v) :
      (v 16).val = i ∧ (v 11).val = N := by
    have hfit := hi.trans_lt (s 11).isLt
    simp only [hv 16 (by decide), hv 11 (by decide), bank, N, Function.update_self,
      Function.update_of_ne (by decide : (11 : Reg) ≠ 16), Fin.val_ofNat, Nat.mod_eq_of_lt hfit, and_self]
  have step {bs v mv fs z mz} (init : Inv bs v mv) (guard : v 16 < v 11)
      (hr : Runs pub macros (.seq mode.bitCode (.binary .add 16 16 1)) v mv fs z mz) :
      Inv (bs ++ fs.flatMap TeamRAM.Event.choices) z mz := by
    obtain ⟨i, hi, bits, rfl, hv, rfl, hprev⟩ := init
    have hlt : i < N := by
      change (v 16).val < (v 11).val at guard
      simpa [(cursor hi hv).1,(cursor hi hv).2] using guard
    cases hr with
    | atom ha => cases ha
    | @seq _ _ _ _ gs u mu hs _ _ rbit rinc =>
      let b := (gs.flatMap TeamRAM.Event.choices).headD false
      let bits' := Function.update bits i b
      obtain ⟨hperm, hmem, hbits, hu, _⟩ := role_sound mode pub macros v _ (safe bits i hlt v hv) rbit
      change gs.flatMap TeamRAM.Event.choices = mode.bits b at hbits
      have inc : Runs pub macros (.binary .add 16 16 1) u mu [tick w]
          (Function.update u 16 (u 16 + u 1)) mu := Runs.localStep _ rfl rfl
      obtain ⟨einc, ebank, emem⟩ := inc.unique_of_deterministic (by decide) rinc
      subst hs; subst z; subst mz
      have earlier {j : ℕ} (hj : j ≤ i) : mem bits' j = mem bits j :=
        rangeMemory_congr mode pub s m (fun k hk => Function.update_of_ne (by omega : k ≠ i) ..)
      refine ⟨i+1, hlt, bits', ?_, ?_, ?_, ?_⟩
      · simp only [List.flatMap_append, tick, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, hbits]
        exact prefixBits_update mode i bits b
      · intro j hj
        by_cases he : j = 16
        · subst j
          simp only [Function.update_self, hu 16 (by decide), hu 1 (by decide), hv 1 (by decide),
            hv 16 (by decide), bank, Function.update_self, Function.update_of_ne (by decide : (1 : Reg) ≠ 16), h1]
          exact Fin.ext (Nat.add_mod ..).symm
        · simp only [bank, Function.update_of_ne he, hu j hj, hv j hj]
      · change mu = mode.output pub (bank i) (mem bits' i) (bits' i)
        rw [earlier le_rfl, show bits' i = b from Function.update_self .., hmem]
        exact output_sameRange _ _ _ _ hv
      · intro j hj v' hv'
        have hji : j ≤ i := by omega
        rw [earlier hji]
        by_cases hji' : j = i
        · subst j
          apply permits_congr mode pub (fun k hk => (hv' k hk).trans (hv k hk).symm)
            (safe bits i hlt v' hv') hperm
        · exact hprev j (by omega) v' hv'
  have init : Inv [] s m := by
    refine ⟨0, Nat.zero_le _, fun _ => false, ?_, ?_, rfl, by simp⟩
    · simp [Role.prefixBits]
    · intro j _
      by_cases he : j=16 <;> simp [bank, he, h0]
  obtain ⟨⟨i,hi,bits,hbits,ht,rfl,perm⟩,exit⟩ :=
    r.while_choices_invariant 16 11 _ Inv step rfl [] init
  have hit : i = N := by
    change ¬(t 16).val < (t 11).val at exit
    rw [(cursor hi ht).1, (cursor hi ht).2] at exit
    omega
  subst i
  refine ⟨bits, by simpa using hbits, rfl, ?_, ?_⟩
  · simpa only [bank,N,Fin.ofNat_val_eq_self] using ht
  · intro other he
    cases he
    exact perm

end Transmission
end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionChoiceScan
section
/-! # Prescribed chronological choices in a returning native transmission scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM


variable {w : ℕ}

/-- One more bit appends precisely its possible private choice to the role's stream. -/
theorem Role.prefixBits_succ (mode : Role) (k : ℕ) (bits : ℕ → Bool) :
    mode.prefixBits (k+1) bits = mode.prefixBits k bits ++ mode.bits (bits k) := by
  by_cases h : mode = .sharedHere
  · simp only [Role.prefixBits, Role.bits, h, ite_true, List.ofFn_succ', List.concat_eq_append,
      Fin.val_last, Fin.val_castSucc]
  · simp [Role.prefixBits, Role.bits, h]

/-- For each permitted assignment, there is an actual returning scan with precisely
the assigned chronological choices, final memory, and endpoint cursor. -/
theorem scan_runs_bits (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bits : ℕ → Bool) (h1 : s 1 = 1) (h0 : s 16 = 0)
    (ok : Ready (some mode) pub s m bits) :
    ∃ es t, Runs pub macros (scan mode.bitCode) s m es t (rangeMemory mode pub s m bits (s 11).val) ∧
      es.flatMap TeamRAM.Event.choices = mode.prefixBits (s 11).val bits ∧
      sameRange (Function.update s 16 (s 11)) t ∧
      traceCost es ≤ (s 11).val*(mode.bitCode.slots+2)+1 := by
  let N := (s 11).val
  let bank (i : ℕ) := Function.update s 16 (Fin.ofNat _ i)
  let M := rangeMemory mode pub s m bits
  have go (k i : ℕ) (hi : i+k=N) (v : Bank w) (hv : sameRange (bank i) v) :
      ∃ es t, Runs pub macros (scan mode.bitCode) v (M i) es t (M N) ∧
        mode.prefixBits i bits ++ es.flatMap TeamRAM.Event.choices = mode.prefixBits N bits ∧
        sameRange (bank N) t ∧ traceCost es ≤ k*(mode.bitCode.slots+2)+1 := by
    induction k generalizing i v with
    | zero =>
      have e : i = N := by omega
      subst i
      have guard : ¬v 16 < v 11 := by
        change ¬(v 16).val < (v 11).val
        simp [hv 16 (by decide), hv 11 (by decide), bank, N]
      exact ⟨_,v,.whileDone guard,by simp [tick],hv,by simp only [Nat.zero_mul, Nat.zero_add]; exact le_rfl⟩
    | succ k ih =>
      have hlt : i<N := by omega
      have guard : v 16 < v 11 := by
        change (v 16).val < (v 11).val
        simpa only [hv 16 (by decide), hv 11 (by decide), bank, Function.update_self,
          Function.update_of_ne (by decide : (11 : Reg) ≠ 16), Fin.val_ofNat,
          Nat.mod_eq_of_lt (hlt.trans (s 11).isLt)] using hlt
      obtain ⟨es,u,r,bs,hu,ct⟩ := role_runs_bits mode pub macros v (M i) (bits i)
        (ok mode rfl i hlt v hv)
      let z := Function.update u 16 (u 16 + u 1)
      have hm : mode.output pub v (M i) (bits i) = M (i+1) := output_sameRange _ _ _ _ hv
      rw [hm] at r
      have inc : Runs pub macros (.binary .add 16 16 1) u (M (i+1)) [tick w] z (M (i+1)) :=
        Runs.localStep _ rfl rfl
      have hz : sameRange (bank (i+1)) z := by
        intro j hj
        by_cases he : j=16
        · subst j
          simp only [z, bank, Function.update_self, hu 16 (by decide), hu 1 (by decide),
            hv 16 (by decide), hv 1 (by decide), Function.update_of_ne (by decide : (1 : Reg) ≠ 16), h1]
          exact Fin.ext (Nat.add_mod ..).symm
        · simp only [z, bank, Function.update_of_ne he, hu j hj, hv j hj]
      obtain ⟨fs,t,rr,bf,ht,cf⟩ := ih (i+1) (by omega) z hz
      refine ⟨_, t, Runs.whileStep guard (r.seq inc) rr, ?_, ht, ?_⟩
      · simpa only [tick, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.nil_append,
          List.append_nil, bs, Role.prefixBits_succ, List.append_assoc] using bf
      · change 1+traceCost ((es++[tick w])++fs) ≤ _
        rw [cost_append, cost_append, Nat.succ_mul]
        change 1+(traceCost es+1+traceCost fs) ≤ _
        omega
  have init : sameRange (bank 0) s := fun j _ => by by_cases he : j=16 <;> simp [bank, he, h0]
  obtain ⟨es,t,rr,bs,ht,ct⟩ := go N 0 (by omega) s init
  refine ⟨es,t,rr, ?_, ?_,ct⟩
  · have e : mode.prefixBits 0 bits = [] := by simp [Role.prefixBits]
    simpa only [e, List.nil_append] using bs
  · simpa only [bank,N,Fin.ofNat_val_eq_self] using ht

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionInverseDispatch
section
/-! # Exact effects and chronological choices of a sparse transmission dispatch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- A skipped payload emits no guesses. An active payload emits its role's choice word. -/
def optionBits (role : Option Role) (k : ℕ) (bits : ℕ → Bool) : List Bool :=
  role.elim [] fun mode => mode.prefixBits k bits

/-- Exact choices in the forward dispatch of a permitted role. -/
theorem Decision.run_bits {D : Decision} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bits : ℕ → Bool) {role : Option Role}
    (hrole : D.role s = some role) (h1 : s 1 = 1) (h0 : s 16 = 0)
    (ok : Ready role pub s m bits) :
    ∃ es t, Runs pub macros D.code s m es t (finishedMemory role pub s m bits) ∧
      es.flatMap TeamRAM.Event.choices = optionBits role (s 11).val bits ∧
      (∀ i : Reg, i.val < 16 → t i = s i) ∧ traceCost es ≤ D.depth + payloadCost role (s 11).val + 1 := by
  induction D with
  | invalid => cases hrole
  | skip => cases hrole; exact ⟨_,_,Runs.localStep _ rfl rfl,rfl,fun _ _ => rfl,le_rfl⟩
  | active mode =>
    cases hrole
    obtain ⟨es,t,r,hb,hl,hc⟩ := scan_runs_bits mode pub macros s m bits h1 h0 ok
    exact ⟨es,t,r,hb,fun i hi => (hl i hi.le).trans
      (Function.update_of_ne (fun he => by subst i; omega) ..),by simpa [Decision.depth,payloadCost] using hc⟩
  | test x y a b iha ihb =>
    by_cases eq : s x = s y
    · obtain ⟨es,t,r,bs,hl,hc⟩ := iha (by simpa [Decision.role,eq] using hrole)
      refine ⟨_,t,.ifEq (by rw [ite_eq_left eq]; exact r), by simpa [tick] using bs, hl, ?_⟩
      change 1 + traceCost es ≤ 1 + max a.depth b.depth + _ + 1
      omega
    · obtain ⟨es,t,r,bs,hl,hc⟩ := ihb (by simpa [Decision.role,eq] using hrole)
      refine ⟨_,t,.ifEq (by rw [ite_eq_right eq]; exact r), by simpa [tick] using bs, hl, ?_⟩
      change 1 + traceCost es ≤ 1 + max a.depth b.depth + _ + 1
      omega

/-- Every returning dispatch selected a valid role. Its chronological choice word gives
the local assignment, and each source comparison in its actual scan succeeded. -/
theorem Decision.sound (D : Decision) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h1 : s 1 = 1) (h0 : s 16 = 0)
    (safe : ∀ mode, D.role s = some (some mode) → SafeScan mode pub s m)
    {es t mt} (r : Runs pub macros D.code s m es t mt) :
    ∃ role : Option Role, ∃ bits : ℕ → Bool, D.role s = some role ∧
      Ready role pub s m bits ∧ mt = finishedMemory role pub s m bits ∧
      es.flatMap TeamRAM.Event.choices = optionBits role (s 11).val bits ∧
      (∀ i : Reg, i.val < 16 → t i = s i) ∧ traceCost es ≤ D.depth + payloadCost role (s 11).val + 1 := by
  induction D generalizing es t mt with
  | invalid => cases r with | atom ha => cases ha
  | skip =>
    have canon : Runs pub macros .nop s m [tick w] s m := Runs.localStep _ rfl rfl
    obtain ⟨rfl,rfl,rfl⟩ := canon.unique_of_deterministic (by decide) r
    exact ⟨none,fun _ => false,rfl,(fun _ h => by cases h),rfl,rfl,fun _ _ => rfl,le_rfl⟩
  | active mode =>
    obtain ⟨bits,hb,hm,hl,ok⟩ := scan_sound mode pub macros s m h1 h0 (safe mode rfl) r
    obtain ⟨fs,u,forward,fb,_,ct⟩ := scan_runs_bits mode pub macros s m bits h1 h0 ok
    have hb' : fs.flatMap TeamRAM.Event.choices ++ [] = es.flatMap TeamRAM.Event.choices ++ [] := by rw [hb,fb]
    have tag : ∀ i, (scan mode.bitCode).program.tag i = .native := by cases mode <;> decide
    have eq := (DiagonalResidueRAM.unique_returns tag forward r hb').1
    refine ⟨some mode,bits,rfl,ok,hm,hb,fun i hi => ?_,by simpa [Decision.depth,payloadCost,← eq] using ct⟩
    exact (hl i hi.le).trans (Function.update_of_ne (fun he => by subst i; omega) ..)
  | test x y a b iha ihb =>
    change Runs _ _ (.ifEq x y a.code b.code) _ _ _ _ _ at r
    cases r with
    | atom ha => cases ha
    | @ifEq _ _ _ _ _ _ fs _ _ hr =>
      by_cases he : s x = s y
      · rw [ite_eq_left he] at hr
        obtain ⟨role,bits,sel,ok,hm,bs,hl,ct⟩ := iha
          (fun mode h => safe mode (by simpa [Decision.role,he] using h)) hr
        refine ⟨role,bits,by simpa [Decision.role,he] using sel,ok,hm,by simpa [tick] using bs,hl,?_⟩
        change 1+traceCost fs ≤ 1+max a.depth b.depth+_+1
        omega
      · rw [ite_eq_right he] at hr
        obtain ⟨role,bits,sel,ok,hm,bs,hl,ct⟩ := ihb
          (fun mode h => safe mode (by simpa [Decision.role,he] using h)) hr
        refine ⟨role,bits,by simpa [Decision.role,he] using sel,ok,hm,by simpa [tick] using bs,hl,?_⟩
        change 1+traceCost fs ≤ 1+max a.depth b.depth+_+1
        omega

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionProgram
section
/-! # Execution of the complete physical transmission directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Memory obtained by processing the first rows in order. Guesses are indexed by
row and bit offset; an unrelated team's row has no memory effect. -/
def tableMemory (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → ℕ → Bool) : ℕ → Memory w
  | 0 => m
  | i+1 => (rows i).apply self pub (tableMemory rows self pub m bits i) (bits i)

/-- Public directory address after consuming `i` rows with the indicated stride. -/
def cursorAt (base stride : Word w) (i : ℕ) : Word w :=
  base + i • stride

/-- Numeric conditions for executing a selected row. The sender's comparison and
all read-only arithmetic are checked against the memory after the preceding bits. -/
def Range.allowed (row : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w)
    (bits : ℕ → Bool) : Prop :=
  ∃ role, row.selected self = some role ∧
    ∀ mode, role = some mode → ∀ j < row.width.val, ∀ t : Bank w,
      rangeBank t = row → t 0 = self → t 1 = 1 → t 2 = 0 → t 16 = Fin.ofNat _ j →
      mode.permits pub t (rangeMemory mode pub (row.bank self) m bits j)

theorem ready_of_allowed {row : Range w} {self : Word w} {pub : Arg → Word w}
    {m : Memory w} {bits : ℕ → Bool} {s : Bank w}
    (ok : row.allowed self pub m bits) (hr : rangeBank s = row)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) :
    ∃ role, row.selected self = some role ∧ Ready role pub s m bits := by
  obtain ⟨role, sel, allow⟩ := ok
  refine ⟨role, sel, ?_⟩
  intro mode hmode j hj t ht
  have eq (i : Reg) (hi : i.val < 16) : t i = s i := by
    rw [ht i hi.le, Function.update_of_ne (by intro e; subst i; omega)]
  have tr : rangeBank t = row := by
    rw [← hr]
    simp only [rangeBank, eq 8 (by decide), eq 9 (by decide), eq 10 (by decide), eq 11 (by decide),
      eq 12 (by decide), eq 13 (by decide), eq 14 (by decide), eq 15 (by decide)]
  rw [Range.memory_eq hr hself h1 h0]
  exact allow mode hmode j ((congrArg Range.width hr) ▸ hj) t tr
    ((eq 0 (by decide)).trans hself) ((eq 1 (by decide)).trans h1) ((eq 2 (by decide)).trans h0)
    ((ht 16 (by decide)).trans (Function.update_self ..))

/-- Register contents on arrival at row `i`, including the two independent directory cursors. -/
structure AtRow (teamId base count ord : Word w) (i : ℕ) (s : Bank w) : Prop where
  /-- The executing team. -/
  team : s 0 = teamId
  /-- Unit increment word. -/
  one : s 1 = 1
  /-- Word used for zero tag and offset. -/
  zero : s 2 = 0
  /-- Address of the next seven-word descriptor. -/
  baseAddr : s 3 = cursorAt base 7 i
  /-- Total number of rows loaded at startup. -/
  bound : s 4 = count
  /-- Number of completed descriptors. -/
  index : (s 5).val = i
  /-- Address of the next ordinal word. -/
  ordinal : s 6 = cursorAt ord 1 i

private theorem directory_step {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {self base count ord : Word w} {i : ℕ} {r : Range w}
    (hs : AtRow self base count ord i s) (hi : i < count.val)
    (table : rangeAt m (cursorAt base 7 i) (cursorAt ord 1 i) = r)
    (bits : ℕ → Bool) (ok : r.allowed self pub m bits) :
    ∃ es t, Runs pub macros step s m es t (r.apply self pub m bits) ∧
      AtRow self base count ord (i+1) t ∧ traceCost es ≤ 19 + decision.depth + r.teamCost self := by
  obtain ⟨es,a,load,hc,ha,ha3,ha6,hoff,hkeep⟩ := loadRange_runs pub macros s m hs.one hs.zero
  have hr : rangeBank a = r := by rwa [hs.baseAddr, hs.ordinal, table] at ha
  have ateam := (hkeep 0 (by decide) (by decide)).trans hs.team
  have aone := (hkeep 1 (by decide) (by decide)).trans hs.one
  have azero := (hkeep 2 (by decide) (by decide)).trans hs.zero
  obtain ⟨role,sel,hready⟩ := ready_of_allowed ok hr ateam aone azero
  obtain ⟨fs,b,dispatch,low,hf⟩ := Decision.run pub macros a m bits
    ((Range.role_eq hr ateam aone azero).trans sel) aone hoff hready
  rw [decision_code, Range.finished_eq hr ateam aone azero sel] at dispatch
  let t := Function.update b 5 (b 5 + b 1)
  have inc : Runs pub macros (.binary .add 5 5 1) b (r.apply self pub m bits) [tick w] t
      (r.apply self pub m bits) := Runs.localStep _ rfl rfl
  refine ⟨_,t,load.seq (dispatch.seq inc),?_,?_⟩
  · have same (j : Reg) (hj : j.val < 16) (h5 : j ≠ 5) : t j = a j :=
      (Function.update_of_ne h5 ..).trans (low j hj)
    refine ⟨(same 0 (by decide) (by decide)).trans ateam, (same 1 (by decide) (by decide)).trans aone,
      (same 2 (by decide) (by decide)).trans azero, ?_, ?_, ?_, ?_⟩
    · rw [same 3 (by decide) (by decide), ha3, hs.baseAddr]
      simp only [cursorAt, add_nsmul, one_nsmul, add_assoc]
    · exact (same 4 (by decide) (by decide)).trans ((hkeep 4 (by decide) (by decide)).trans hs.bound)
    · have h5 := hkeep 5 (by decide) (by decide)
      have hfit : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt count.isLt
      simp only [t,Function.update_self,low 5 (by decide),low 1 (by decide),aone,h5,
        Fin.val_add, hs.index]
      have hw : 1 < 2^w := by omega
      simp [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hfit]
    · rw [same 6 (by decide) (by decide), ha6, hs.ordinal]
      simp only [cursorAt, add_nsmul, one_nsmul, add_assoc]
  · have hp : r.teamCost self = payloadCost role (a 11).val := by
      rw [Range.teamCost, sel, ← congrArg Range.width hr]
      rfl
    rw [cost_append,cost_append,hc,hp]
    change 17 + (traceCost fs + 1) ≤ _
    omega

/-- The fixed program reads its two public directory cursors, executes each incident
range on the current team, and produces the ordered memory fold. Its charge is linear
in the number of rows plus payload work on this team alone. -/
theorem table_runs (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (bits : ℕ → ℕ → Bool)
    (table : ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i)
    (allowed : ∀ i < (directoryFrame pub m 13).val,
      (rows i).allowed (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i)) :
    ∃ es t, Runs pub macros transmitRanges s m es t
        (tableMemory rows (directoryFrame pub m 0) pub m bits (directoryFrame pub m 13).val) ∧
      traceCost es ≤ setup.slots + (20 + decision.depth) * (directoryFrame pub m 13).val +
        (∑ i ∈ Finset.range (directoryFrame pub m 13).val, (rows i).teamCost (directoryFrame pub m 0)) + 1 := by
  let self := directoryFrame pub m 0
  let base := directoryFrame pub m 12
  let count := directoryFrame pub m 13
  let ord := directoryFrame pub m 20
  let M := tableMemory rows self pub m bits
  let Inv := fun i t mt => AtRow self base count ord i t ∧ mt = M i
  let cost := fun i => 19 + decision.depth + (rows i).teamCost self
  obtain ⟨es,a,rs,hc,hself,h1,h0,h5,h3,h4,h6⟩ := setup_runs pub macros s m
  have init : Inv 0 a m :=
    ⟨⟨hself,h1,h0,by simpa [cursorAt,base] using h3,h4,by simp [h5],by simpa [cursorAt,ord] using h6⟩,rfl⟩
  have oneStep i (hi : i < count.val) t mt (h : Inv i t mt) :
      ∃ es z mz, Runs pub macros step t mt es z mz ∧ Inv (i+1) z mz ∧ traceCost es ≤ cost i := by
    rcases h with ⟨h, rfl⟩
    obtain ⟨fs,z,r,hz,hf⟩ := directory_step (macros := macros) h hi (table i hi) (bits i) (allowed i hi)
    exact ⟨fs,z,_,r,⟨hz,rfl⟩,hf⟩
  obtain ⟨fs,z,mz,r,hz,hf⟩ := loop_runs 5 4 step count.val cost Inv
    (fun _ _ _ h => ⟨h.1.index, congrArg Fin.val h.1.bound⟩) oneStep 0 (Nat.zero_le _) a m init
  refine ⟨_,z,rs.seq (hz.2 ▸ r),?_⟩
  rw [cost_append]
  have he : (∑ i ∈ Finset.Ico 0 count.val, (cost i + 1)) =
      (20 + decision.depth) * count.val + ∑ i ∈ Finset.range count.val, (rows i).teamCost self := by
    rw [Nat.Ico_zero_eq_range]
    have eq (i : ℕ) : cost i + 1 = (20 + decision.depth) + (rows i).teamCost self := by
      dsimp [cost]; omega
    simp only [eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]
    ring
  rw [he] at hf
  exact (Nat.add_le_add hc hf).trans (by dsimp [count,self]; omega)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionSafe
section
/-!
# Address safety for the transmitted bits of a range

The peer and the ordinal are the ones loaded from the directory. The actual address
program reads the frame and offset arrays in the current memory. Destination separation
preserves these arrays throughout the scan. A data sender still performs its explicit
bit comparison on the real source and the computed physical endpoint.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The initial physical routing arrays and their publicly allocated address bounds. -/
structure Schedule (f : BroadcastFrame) (width : Fin f.teams → Fin f.teams → ℕ)
    (pub : Arg → Word w) (m : Memory w) : Prop where
  /-- Values at the actual addresses of the seven frame fields. -/
  frame : f.At (readings pub) (readings m)
  /-- Physical input, frame and header-copy allocations fit the word width. -/
  fit : f.Fits w (readings pub 0)
  /-- The ordered prefix and oriented load tables encode the round-robin schedule. -/
  table : AddressTables fit.three width (readings pub) (readings m)
  /-- Allocated end of the cubic prefix array. -/
  triple : frameField (readings pub) (readings m) 17 + f.teams^3 ≤ 2^w
  /-- Allocated end of the square oriented-load array. -/
  pair : frameField (readings pub) (readings m) 18 + f.teams^2 ≤ 2^w
  /-- Both oriented lists and the broadcast fit into each incident physical block. -/
  capacity : ∀ v : Fin f.teams, v.val ≠ f.team → f.usedPrefix fit width v ≤ f.capacity

/-- Retaining the addressed routing cells preserves every numerical and table fact. -/
theorem Schedule.of_keeps {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m m' : Memory w} (a : Schedule f width pub m)
    (keep : KeepsSchedule (readings pub) f.teams (readings m) (readings m')) :
    Schedule f width pub m' :=
  ⟨keep.broadcast a.frame, a.fit, keep.addressTables a.table,
    (keep.field (by decide : 17 ≤ 25)) ▸ a.triple, (keep.field (by decide : 18 ≤ 25)) ▸ a.pair, a.capacity⟩

/-- The finite directory range occupies consecutive in-range ordinals in the appropriate
unordered demand list. -/
structure ScheduledRange (f : BroadcastFrame) (width : Fin f.teams → Fin f.teams → ℕ)
    (r : Range w) : Prop where
  /-- First team is within the physical cluster. -/
  first : r.teamA.val < f.teams
  /-- Second team is within the physical cluster. -/
  second : r.teamB.val < f.teams
  /-- Nonlocal ordinals fit in the endpoint pair's whole demand list. -/
  demand : r.teamA ≠ r.teamB → r.ordinal.val+r.width.val ≤
    Routing.demand width ⟨r.teamA.val, first⟩ ⟨r.teamB.val, second⟩
  /-- Forming an ordinal for any transmitted bit fits in its native word. -/
  word : r.teamA ≠ r.teamB → r.ordinal.val+r.width.val ≤ 2^w

/-- Forming the peer and ordinal registers and then running the complete endpoint-address
routine is safe for any actual bit in the mathematical demand list. -/
theorem endpoint_safe_of_schedule {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} (a : Schedule f width pub m) (s : Bank w)
    (peer : Reg) (v : Fin f.teams) (hv : (s peer).val = v.val)
    (hd : f.team ≠ v.val) (hword : (s 15).val+(s 16).val < 2^w)
    (hj : (s 15).val+(s 16).val < Routing.demand width ⟨f.team,a.fit.own⟩ v) :
    (endpoint peer).safeReadOnly w (readings pub) (readings m) (readings s) := by
  let state := Function.update (Function.update (readings s) (30 : Reg) (readings s peer))
    (31 : Reg) (readings s 15+readings s 16)
  have hs30 : state 30 = v.val := by simpa only [state, Function.update_of_ne (by decide : (30 : Reg) ≠ 31),
    Function.update_self] using (show readings s peer = v.val from hv)
  have hs31 : state 31 = (s 15).val+(s 16).val := Function.update_self ..
  have room := endpointLegRoom f a.frame a.fit a.table a.triple a.pair a.capacity v hd _ hj
  have teams := a.frame.2.1
  have endSafe := endpointAddress_safe (readings pub) (readings m) state
    (teams ▸ a.fit.three) ((m ((pub 0).val+1)).isLt) (by rw [hs30,hs31]; exact room)
  change True ∧ addressOpFits w .add (readings s 15) (readings s 16) ∧ _
  exact ⟨trivial, hword, endSafe⟩

def remote : Role → Prop
  | .sendData | .receiveA | .receiveB => True
  | _ => False

private def peerReg : Role → Reg
  | .receiveB => 9
  | _ => 10

def peerWord (r : Range w) : Role → Word w
  | .receiveB => r.teamA
  | _ => r.teamB

/-- The real decision tree chooses the opposite endpoint whenever it dispatches a
nonlocal role, including on the data sender and on both orientations of a shared bit. -/
theorem selected_remote {r : Range w} {self : Word w} {mode : Role}
    (sel : r.selected self = some (some mode)) (hr : remote mode) :
    r.teamA ≠ r.teamB ∧
      ((self = r.teamA ∧ peerWord r mode = r.teamB) ∨ (self = r.teamB ∧ peerWord r mode = r.teamA)) := by
  change (if r.kind = 0 then
    (if self = r.teamA then (if r.teamA = r.teamB then some (some .sharedHere) else some (some .receiveA))
     else (if self = r.teamB then some (some .receiveB) else some none))
    else if r.kind = 1 then
      (if self = r.teamA then (if r.teamA = r.teamB then some (some .dataHere) else some (some .sendData))
       else (if self = r.teamB then some (some .receiveB) else some none))
    else none) = some (some mode) at sel
  split_ifs at sel <;> simp_all [peerWord, remote]
  all_goals (subst mode; simp_all)
  all_goals exact Ne.symm (by assumption)

private theorem peerReg_eq (r : Range w) (mode : Role) (t : Bank w) (hr : rangeBank t = r) :
    t (peerReg mode) = peerWord r mode := by
  cases mode <;> first | exact congrArg Range.teamA hr | exact congrArg Range.teamB hr

/-- Address safety for the bit in register 16 after loading a well-formed descriptor.
No arithmetic or endpoint acceptance premise appears here. -/
theorem Role.addressSafe_of_schedule {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} (a : Schedule f width pub m) {r : Range w}
    (span : ScheduledRange f width r) (self : Word w) (hs : self.val = f.team) (mode : Role)
    (sel : r.selected self = some (some mode)) (t : Bank w) (hrow : rangeBank t = r)
    (hj : (t 16).val < r.width.val) : mode.addressSafe pub t m := by
  by_cases rem : remote mode
  · obtain ⟨hne, hends⟩ := selected_remote sel rem
    have hp := peerReg_eq r mode t hrow
    have ho : (t 15).val = r.ordinal.val := congrArg (fun (q : Range w) => q.ordinal.val) hrow
    have hw : (t 15).val+(t 16).val < 2^w := by have := span.word hne; omega
    have sd := span.demand hne
    have ep : (endpoint (peerReg mode)).safeReadOnly w (readings pub) (readings m) (readings t) := by
      rcases hends with ⟨rfl,e⟩ | ⟨rfl,e⟩
      · have hf : (⟨f.team, a.fit.own⟩ : Fin f.teams) = ⟨r.teamA.val, span.first⟩ := Fin.ext hs.symm
        apply endpoint_safe_of_schedule a t (peerReg mode) ⟨r.teamB.val, span.second⟩
          (congrArg Fin.val (hp.trans e)) (hs ▸ Fin.val_ne_of_ne hne) hw
        rw [hf, ho]
        omega
      · have hf : (⟨f.team, a.fit.own⟩ : Fin f.teams) = ⟨r.teamB.val, span.second⟩ := Fin.ext hs.symm
        apply endpoint_safe_of_schedule a t (peerReg mode) ⟨r.teamA.val, span.first⟩
          (congrArg Fin.val (hp.trans e)) (hs ▸ Fin.val_ne_of_ne hne.symm) hw
        rw [hf, ho]
        have symm (u v : Fin f.teams) : Routing.demand width u v = Routing.demand width v u := by
          by_cases he : u = v
          · subst v; rfl
          · simp [Routing.demand, he, Ne.symm he, min_comm u v, max_comm u v]
        rw [symm]
        omega
    cases mode <;> first | exact ep | trivial
  · cases mode <;> simp_all [remote,Role.addressSafe]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionRowSafety
section
/-! # Endpoint arithmetic and physical sender agreement at a directory row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Address safety for each potentially selected role on every actual prefix memory.
A malformed row need not select a role, and sender equality is established by the
returning comparison. -/
def Range.arithmeticSafe (row : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w) : Prop :=
  ∀ mode, row.selected self = some (some mode) → ∀ bits : ℕ → Bool, ∀ j < row.width.val,
    ∀ t : Bank w, rangeBank t = row → t 0 = self → t 1 = 1 → t 2 = 0 → t 16 = Fin.ofNat _ j →
      mode.addressSafe pub t (rangeMemory mode pub (row.bank self) m bits j)

private theorem bank_atCursor (s : Bank w) (j : ℕ) (t : Bank w)
    (ht : sameRange (Function.update s 16 (Fin.ofNat _ j)) t) :
    rangeBank t = rangeBank s ∧ t 0 = s 0 ∧ t 1 = s 1 ∧ t 2 = s 2 ∧ t 16 = Fin.ofNat _ j := by
  have h (i : Reg) (hi : i.val < 16) : t i = s i :=
    (ht i hi.le).trans (Function.update_of_ne (fun he => by subst i; omega) ..)
  refine ⟨?_, h 0 (by decide), h 1 (by decide), h 2 (by decide), (ht 16 (by decide)).trans (Function.update_self ..)⟩
  simp only [rangeBank, h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide),
    h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide)]

/-- The frame-level bound supplies the address-safety contract used to invert a scan. -/
theorem Range.safeScan {row : Range w} {self : Word w} {pub : Arg → Word w} {m : Memory w} {s : Bank w}
    (safe : row.arithmeticSafe self pub m) (hr : rangeBank s = row)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) (mode : Role)
    (sel : decision.role s = some (some mode)) : SafeScan mode pub s m := by
  intro bits j hj t ht
  obtain ⟨hb,ha,hone,hzero,hcursor⟩ := bank_atCursor s j t ht
  have width : s 11 = row.width := congrArg Range.width hr
  rw [Range.memory_eq hr hself h1 h0]
  exact safe mode ((Range.role_eq hr hself h1 h0).symm.trans sel) bits j (width ▸ hj) t
    (hb.trans hr) (ha.trans hself) (hone.trans h1) (hzero.trans h0) hcursor

/-- A returned scan verifies the sender's equality for the descriptor, independently of
the scratch registers chosen to read that descriptor. -/
theorem Range.allowed_of_ready {row : Range w} {self : Word w} {pub : Arg → Word w} {m : Memory w}
    {s : Bank w} {bits : ℕ → Bool} {role : Option Role}
    (safe : row.arithmeticSafe self pub m) (hr : rangeBank s = row)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0)
    (sel : row.selected self = some role) (ok : Ready role pub s m bits) :
    row.allowed self pub m bits := by
  refine ⟨role,sel, ?_⟩
  intro mode he j hj t ht hteam hone hzero hoff
  subst role
  have hs := safe mode sel bits j hj t ht hteam hone hzero hoff
  cases mode with
  | sharedHere | dataHere | receiveA | receiveB => exact hs
  | sendData =>
    refine ⟨hs, ?_⟩
    let v := Function.update s 16 (Fin.ofNat _ j)
    have width : s 11 = row.width := congrArg Range.width hr
    have hcheck := (ok .sendData rfl j (width ▸ hj) v (fun _ _ => rfl)).2
    have hv : rangeBank v = row := (bank_atCursor s j v (fun _ _ => rfl)).1.trans hr
    have heq := ht.trans hv.symm
    have h10 : t 10 = v 10 := congrArg Range.teamB heq
    have h12 : t 12 = v 12 := congrArg Range.source heq
    have h15 : t 15 = v 15 := congrArg Range.ordinal heq
    have h16 : t 16 = v 16 := by simpa [v] using hoff
    rw [Range.memory_eq hr hself h1 h0] at hcheck
    simpa only [endpointNat_eq, h10, h12, h15, h16] using hcheck

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionTableChoices
section
/-! # Chronological guesses in a public transmission directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- A local shared wire contributes one free bit per slot. A remote wire or a
data-delivery interval contributes no guesses. -/
def Range.choiceBits (row : Range w) (self : Word w) (bits : ℕ → Bool) : List Bool :=
  if row.selected self = some (some .sharedHere) then List.ofFn (fun j : Fin row.width.val => bits j.val) else []

/-- Chronological list of the free shared-wire guesses in a directory prefix. -/
def tableChoiceBits (rows : ℕ → Range w) (self : Word w) (bits : ℕ → ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | i+1 => tableChoiceBits rows self bits i ++ (rows i).choiceBits self (bits i)

/-- Future row assignments do not change a completed memory prefix. -/
theorem tableMemory_congr (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) {a b : ℕ → ℕ → Bool} {i : ℕ} (h : ∀ j < i, a j = b j) :
    tableMemory rows self pub m a i = tableMemory rows self pub m b i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [tableMemory, tableMemory, h i (by omega), ih (fun j hj => h j (by omega))]

/-- Future row assignments do not change a completed choice prefix. -/
theorem tableChoiceBits_congr (rows : ℕ → Range w) (self : Word w) {a b : ℕ → ℕ → Bool}
    {i : ℕ} (h : ∀ j < i, a j = b j) :
    tableChoiceBits rows self a i = tableChoiceBits rows self b i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [tableChoiceBits, tableChoiceBits, h i (by omega), ih (fun j hj => h j (by omega))]

/-- The size of the private choice stream is the sum of precisely the locally shared widths. -/
theorem tableChoiceBits_length (rows : ℕ → Range w) (self : Word w) (bits : ℕ → ℕ → Bool) (k : ℕ) :
    (tableChoiceBits rows self bits k).length = ∑ i ∈ Finset.range k,
      if (rows i).selected self = some (some .sharedHere) then (rows i).width.val else 0 := by
  induction k with
  | zero => simp [tableChoiceBits]
  | succ k ih =>
    by_cases h : (rows k).selected self = some (some .sharedHere) <;>
      simp [tableChoiceBits, ih, Finset.sum_range_succ, Range.choiceBits, h]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0269x1
section


-- SOURCE OAI.Computability.BorderVNP.TransmissionInverseRow
section
/-! # Physical choice multiplicities and acceptance tests for one directory row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM


variable {w : ℕ}

private theorem choiceBits_eq {row : Range w} {s : Bank w} {self : Word w} {role : Option Role}
    {bits : ℕ → Bool} (hr : rangeBank s = row) (sel : row.selected self = some role) :
    row.choiceBits self bits = optionBits role (s 11).val bits := by
  have hw : row.width = s 11 := (congrArg Range.width hr).symm
  cases role with
  | none => simp [Range.choiceBits, sel, optionBits]
  | some mode => simp [Range.choiceBits, sel, optionBits, Role.prefixBits, hw]

/-- A prescribed permitted row assignment executes with exactly its ordered choice list. -/
theorem directory_step_bits {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {self base count ord : Word w} {i : ℕ} {r : Range w}
    (hs : AtRow self base count ord i s) (hi : i < count.val)
    (table : rangeAt m (cursorAt base 7 i) (cursorAt ord 1 i) = r)
    (bits : ℕ → Bool) (ok : r.allowed self pub m bits) :
    ∃ es t, Runs pub macros step s m es t (r.apply self pub m bits) ∧
      es.flatMap TeamRAM.Event.choices = r.choiceBits self bits ∧
      AtRow self base count ord (i+1) t ∧ traceCost es ≤ 19 + decision.depth + r.teamCost self := by
  obtain ⟨es,a,load,hc,ha,ha3,ha6,hoff,hkeep⟩ := loadRange_runs pub macros s m hs.one hs.zero
  have hr : rangeBank a = r := by rwa [hs.baseAddr, hs.ordinal, table] at ha
  have ateam := (hkeep 0 (by decide) (by decide)).trans hs.team
  have aone := (hkeep 1 (by decide) (by decide)).trans hs.one
  have azero := (hkeep 2 (by decide) (by decide)).trans hs.zero
  obtain ⟨role,sel,hready⟩ := ready_of_allowed ok hr ateam aone azero
  obtain ⟨fs,b,dispatch,bs,low,hf⟩ := Decision.run_bits pub macros a m bits
    ((Range.role_eq hr ateam aone azero).trans sel) aone hoff hready
  rw [decision_code, Range.finished_eq hr ateam aone azero sel] at dispatch
  let t := Function.update b 5 (b 5 + b 1)
  have inc : Runs pub macros (.binary .add 5 5 1) b (r.apply self pub m bits) [tick w] t
      (r.apply self pub m bits) := Runs.localStep _ rfl rfl
  refine ⟨_,t,load.seq (dispatch.seq inc),?_,?_,?_⟩
  · have hb := Pins.noChoices load (by decide)
    simp only [List.flatMap_append, hb, bs, tick, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil]
    exact (choiceBits_eq hr sel).symm
  · have same (j : Reg) (hj : j.val < 16) (h5 : j ≠ 5) : t j = a j :=
      (Function.update_of_ne h5 ..).trans (low j hj)
    refine ⟨(same 0 (by decide) (by decide)).trans ateam, (same 1 (by decide) (by decide)).trans aone,
      (same 2 (by decide) (by decide)).trans azero, ?_, ?_, ?_, ?_⟩
    · rw [same 3 (by decide) (by decide), ha3, hs.baseAddr]
      simp only [cursorAt, add_nsmul, one_nsmul, add_assoc]
    · exact (same 4 (by decide) (by decide)).trans ((hkeep 4 (by decide) (by decide)).trans hs.bound)
    · have h5 := hkeep 5 (by decide) (by decide)
      have hfit : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt count.isLt
      simp only [t,Function.update_self,low 5 (by decide),low 1 (by decide),aone,h5,
        Fin.val_add, hs.index]
      have hw : 1 < 2^w := by omega
      simp [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hfit]
    · rw [same 6 (by decide) (by decide), ha6, hs.ordinal]
      simp only [cursorAt, add_nsmul, one_nsmul, add_assoc]
  · have hp : r.teamCost self = payloadCost role (a 11).val := by
      rw [Range.teamCost, sel, ← congrArg Range.width hr]
      rfl
    rw [cost_append,cost_append,hc,hp]
    change 17 + (traceCost fs + 1) ≤ _
    omega

private theorem row_assignment {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {self base count ord : Word w} {i : ℕ} {row : Range w}
    (hs : AtRow self base count ord i s)
    (table : rangeAt m (cursorAt base 7 i) (cursorAt ord 1 i) = row)
    (safe : row.arithmeticSafe self pub m) {es t mt} (r : Runs pub macros step s m es t mt) :
    ∃ bits : ℕ → Bool, row.allowed self pub m bits ∧
      es.flatMap TeamRAM.Event.choices = row.choiceBits self bits := by
  change Runs _ _ (.seq loadRange (.seq dispatch (.binary .add 5 5 1))) _ _ _ _ _ at r
  cases r with
  | atom ha => cases ha
  | @seq _ _ _ _ ls a ma rs _ _ load tail =>
    obtain ⟨fs,u,ref,_,hr,_,_,hoff,hlow⟩ := loadRange_runs pub macros s m hs.one hs.zero
    obtain ⟨etr,eb,em⟩ := ref.unique_of_deterministic (by decide) load
    subst a; subst ma
    have hrow : rangeBank u = row := by rwa [hs.baseAddr,hs.ordinal,table] at hr
    have hteam := (hlow 0 (by decide) (by decide)).trans hs.team
    have h1 := (hlow 1 (by decide) (by decide)).trans hs.one
    have h0 := (hlow 2 (by decide) (by decide)).trans hs.zero
    cases tail with
    | atom ha => cases ha
    | @seq _ _ _ _ gs v mv is _ _ dispatchRun inc =>
      rw [← decision_code] at dispatchRun
      obtain ⟨role,bits,sel,ok,_,bs,_,_⟩ := Decision.sound decision pub macros u m h1 hoff
        (Range.safeScan safe hrow hteam h1 h0) dispatchRun
      have selected := (Range.role_eq hrow hteam h1 h0).symm.trans sel
      refine ⟨bits,Range.allowed_of_ready safe hrow hteam h1 h0 selected ok,?_⟩
      rw [choiceBits_eq hrow selected]
      simp only [List.flatMap_append, Pins.noChoices load (by decide), Pins.noChoices inc (by decide),
        List.nil_append, List.append_nil,bs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The entire transmission row uses the native instruction table. -/
theorem directory_step_native : ∀ pc, step.program.tag pc = .native := by decide

/-- Every returned directory row decodes a permitted assignment, including the actual
sender comparison. Its trace, register advance, memory and cost agree with replay of
that assignment. -/
theorem directory_step_sound {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {self base count ord : Word w} {i : ℕ} {row : Range w}
    (hs : AtRow self base count ord i s) (hi : i < count.val)
    (table : rangeAt m (cursorAt base 7 i) (cursorAt ord 1 i) = row)
    (safe : row.arithmeticSafe self pub m) {es t mt} (r : Runs pub macros step s m es t mt) :
    ∃ bits : ℕ → Bool, row.allowed self pub m bits ∧ mt = row.apply self pub m bits ∧
      es.flatMap TeamRAM.Event.choices = row.choiceBits self bits ∧
      AtRow self base count ord (i+1) t ∧ traceCost es ≤ 19 + decision.depth + row.teamCost self := by
  obtain ⟨bits,ok,bs⟩ := row_assignment hs table safe r
  obtain ⟨fs,u,rr,bf,hr,hc⟩ := directory_step_bits (macros := macros) hs hi table bits ok
  have he : fs.flatMap TeamRAM.Event.choices ++ [] = es.flatMap TeamRAM.Event.choices ++ [] := by rw [bf,bs]
  obtain ⟨et,eb,em⟩ := DiagonalResidueRAM.unique_returns directory_step_native rr r he
  exact ⟨bits,ok,em.symm,bs,eb ▸ hr,et ▸ hc⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionReady
section
/-!
# Actual bit acceptance on a scheduled native range

The only physical data test beyond the address and allocation conditions is the
sender's equality between the prepared source word and its exterior-link bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The destinations written in each active role fit and do not overlap the routing
frame, prefix table, or oriented-load table. Other regions need no allocation here. -/
def Range.scheduleSeparated (r : Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (teams : ℕ) : Prop :=
  ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
    (r.bank self d).val+r.width.val ≤ 2^w ∧
      ∀ a, scheduleRead (readings pub) (readings m) teams a →
        a < (r.bank self d).val ∨ (r.bank self d).val+r.width.val ≤ a

/-- Every selected role and every genuine in-range offset has safe endpoint arithmetic.
This includes intermediate memory after all earlier updates in this range. -/
theorem Range.arithmeticSafe_of_tables {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} {r : Range w} (a : Schedule f width pub m)
    (span : ScheduledRange f width r) (self : Word w) (hs : self.val = f.team)
    (sep : r.scheduleSeparated self pub m f.teams) : r.arithmeticSafe self pub m := by
  intro mode sel bits j hj t row _ _ _ hjreg
  have h11 : r.bank self 11 = r.width := rfl
  have hk : j ≤ (r.bank self 11).val := h11 ▸ hj.le
  have keep := rangeMemory_keepsSchedule (R := f.teams) mode pub (r.bank self) m bits j hk
    (fun d hd => h11 ▸ (sep mode sel d hd).1)
    (fun addr haddr d hd => h11 ▸ (sep mode sel d hd).2 addr haddr)
  have hjw : j < 2^w := hj.trans r.width.isLt
  apply Role.addressSafe_of_schedule (a.of_keeps keep) span self hs mode sel t row
  simpa only [hjreg, Fin.val_ofNat, Nat.mod_eq_of_lt hjw] using hj

/-- Address of the physical relay bit against which a data sender compares its origin,
computed from the ordinal and the real immutable offset tables. -/
def Range.senderAddress (r : Range w) (pub : Arg → Word w) (m : Memory w) (j : ℕ) : ℕ :=
  let p := readings pub
  let a := readings m
  let me := frameField p a 0
  let R := frameField p a 1
  let ordinal := r.ordinal.val+j
  routedAddress p a me (endpointRelay R me r.teamB.val ordinal) r.teamB.val (ordinal/(R-2))

/-- A sending data row must agree at every bit with the exterior endpoint words chosen
for this contraction. These are the actual fields tested by the native sender. -/
def Range.senderMatches (r : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w) : Prop :=
  r.selected self = some (some .sendData) → ∀ j < r.width.val,
    m (r.source.val+j) = m (r.senderAddress pub m j)

/-- A descriptor with either allowed kind always selects a well-defined action, including
a skipped action when the caller is neither of the two endpoints. -/
theorem Range.selected_of_kind (r : Range w) (self : Word w) (hk : r.kind = 0 ∨ r.kind = 1) :
    ∃ role, r.selected self = some role := by
  change ∃ role : Option Role, (if r.kind = 0 then
    (if self = r.teamA then (if r.teamA = r.teamB then some (some .sharedHere) else some (some .receiveA))
     else (if self = r.teamB then some (some .receiveB) else some none))
    else if r.kind = 1 then
      (if self = r.teamA then (if r.teamA = r.teamB then some (some .dataHere) else some (some .sendData))
       else (if self = r.teamB then some (some .receiveB) else some none))
    else none) = some role
  split_ifs <;> simp_all

private theorem sender_check {pub : Arg → Word w} {m : Memory w} {r : Range w}
    {self : Word w} {t : Bank w} {j : ℕ} (row : rangeBank t = r)
    (hj : j < r.width.val) (h16 : t 16 = Fin.ofNat _ j)
    (fit : r.source.val+r.width.val ≤ 2^w)
    (sel : r.selected self = some (some .sendData)) (hmatch : r.senderMatches self pub m) :
    m (t 12+t 16).val = m (endpointNat 10 pub t m) := by
  have src : (t 12).val = r.source.val := congrArg (fun (s : Range w) => s.source.val) row
  have peer : (t 10).val = r.teamB.val := congrArg (fun (s : Range w) => s.teamB.val) row
  have ord : (t 15).val = r.ordinal.val := congrArg (fun (s : Range w) => s.ordinal.val) row
  have cursor : (t 16).val = j := by rw [h16, Fin.val_ofNat, Nat.mod_eq_of_lt (hj.trans r.width.isLt)]
  rw [Fin.val_add, src, cursor, Nat.mod_eq_of_lt (by omega), endpointNat_eq]
  simpa only [ord, cursor, peer, Range.senderAddress] using hmatch sel j hj

/-- Concrete table bounds and disjoint destinations imply the exact row acceptance
hypothesis of the native forward interpreter, whenever the prescribed sender check holds. -/
theorem Range.allowed_of_tables {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} {r : Range w} (a : Schedule f width pub m)
    (span : ScheduledRange f width r) (self : Word w) (hs : self.val = f.team)
    (kind : r.kind = 0 ∨ r.kind = 1) (sep : r.scheduleSeparated self pub m f.teams)
    (sourceFit : r.selected self = some (some .sendData) → r.source.val+r.width.val ≤ 2^w)
    (hmatch : r.senderMatches self pub m) (bits : ℕ → Bool) : r.allowed self pub m bits := by
  have safe := r.arithmeticSafe_of_tables a span self hs sep
  obtain ⟨role,select⟩ := r.selected_of_kind self kind
  refine ⟨role,select,?_⟩
  rintro mode rfl j hj t row team one zero cursor
  have harith := safe mode select bits j hj t row team one zero cursor
  cases mode with
  | sendData =>
    rw [rangeMemory_send] at harith ⊢
    exact ⟨harith, sender_check row hj cursor (sourceFit select) select hmatch⟩
  | receiveA | receiveB | dataHere | sharedHere => exact harith

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionChoiceMemory
section
/-! # Dependence of physical transmission memory on the chronological choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Only locally shared rows read the private assignment, exactly at their listed offsets. -/
theorem Range.choiceBits_eq_iff (row : Range w) (self : Word w) (a b : ℕ → Bool) :
    row.choiceBits self a = row.choiceBits self b ↔
      (row.selected self = some (some .sharedHere) → ∀ j < row.width.val, a j = b j) := by
  by_cases sel : row.selected self = some (some .sharedHere)
  · simp only [Range.choiceBits, sel, ite_true, true_implies, List.ofFn_inj]
    exact ⟨fun h j hj => congrFun h ⟨j,hj⟩, fun h => funext fun j => h j j.isLt⟩
  · simp [Range.choiceBits, sel]

/-- Equal chronological choices imply identical partial memory scans of the selected
role. The ignored choice tape of a data row can be arbitrary. -/
theorem Range.rangeMemory_congr_choices {row : Range w} {self : Word w} {mode : Role}
    (sel : row.selected self = some (some mode)) (pub : Arg → Word w) (m : Memory w)
    {a b : ℕ → Bool} (h : row.choiceBits self a = row.choiceBits self b) (k : ℕ)
    (hk : k ≤ row.width.val) :
    rangeMemory mode pub (row.bank self) m a k = rangeMemory mode pub (row.bank self) m b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rangeMemory, ih (Nat.le_of_succ_le hk)]
    cases mode with
    | sharedHere => rw [(row.choiceBits_eq_iff self a b).mp h sel k hk]
    | dataHere | sendData | receiveA | receiveB => rfl

/-- The row memory transformation factors through its finite list of actual choices. -/
theorem Range.apply_congr_choices (row : Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) {a b : ℕ → Bool} (h : row.choiceBits self a = row.choiceBits self b) :
    row.apply self pub m a = row.apply self pub m b := by
  unfold Range.apply
  cases sel : row.selected self with
  | none => rfl
  | some role =>
    cases role with
    | none => rfl
    | some mode => exact row.rangeMemory_congr_choices sel pub m h _ le_rfl

/-- The address and data-delivery checks also factor through the finite choice list. -/
theorem Range.allowed_congr_choices (row : Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) {a b : ℕ → Bool} (h : row.choiceBits self a = row.choiceBits self b) :
    row.allowed self pub m a ↔ row.allowed self pub m b := by
  suffices forward : ∀ x y : ℕ → Bool, row.choiceBits self x = row.choiceBits self y →
      row.allowed self pub m x → row.allowed self pub m y from ⟨forward a b h, forward b a h.symm⟩
  rintro x y eq ⟨role,sel,ok⟩
  refine ⟨role,sel,?_⟩
  intro mode hm j hj t hr ht h1 h0 hj'
  rw [← row.rangeMemory_congr_choices (hm ▸ sel) pub m eq j hj.le]
  exact ok mode hm j hj t hr ht h1 h0 hj'

/-- The fixed row lengths permit the chronological stream to be split uniquely, even
when it contains adjacent rows of length zero. -/
theorem tableChoiceBits_eq_iff (rows : ℕ → Range w) (self : Word w) (a b : ℕ → ℕ → Bool) (k : ℕ) :
    tableChoiceBits rows self a k = tableChoiceBits rows self b k ↔
      ∀ i < k, (rows i).choiceBits self (a i) = (rows i).choiceBits self (b i) := by
  induction k with
  | zero => simp [tableChoiceBits]
  | succ k ih =>
    have len : (tableChoiceBits rows self a k).length = (tableChoiceBits rows self b k).length := by
      rw [tableChoiceBits_length,tableChoiceBits_length]
    constructor
    · intro h i hi
      obtain ⟨earlier,last⟩ := List.append_inj (show
        tableChoiceBits rows self a k ++ (rows k).choiceBits self (a k) =
        tableChoiceBits rows self b k ++ (rows k).choiceBits self (b k) from h) len
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih.mp earlier i hi
      · exact last
    · intro h
      rw [tableChoiceBits, tableChoiceBits, ih.mpr (fun i hi => h i (hi.trans k.lt_succ_self)),
        h k k.lt_succ_self]

/-- Equal chronological streams of the entire directory determine every earlier memory
state, with no hypothesis on unused offsets in the two assignments. -/
theorem tableMemory_eq_of_choices (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) {a b : ℕ → ℕ → Bool} {k : ℕ}
    (h : tableChoiceBits rows self a k = tableChoiceBits rows self b k) (i : ℕ) (hi : i ≤ k) :
    tableMemory rows self pub m a i = tableMemory rows self pub m b i := by
  have agree := (tableChoiceBits_eq_iff rows self a b k).mp h
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [tableMemory,tableMemory,ih (Nat.le_of_succ_le hi)]
    exact (rows i).apply_congr_choices self pub _ (agree i hi)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionScheduled
section
/-! # The scheduled transmission ranges read from the native table image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- The stored pair widths, indexed by team numbers in the physical frame. -/
def tableWidth (l : TableLayout) (row : ℕ → TableRow) {R : ℕ} (teams : R = l.teams)
    (u v : Fin R) : ℕ :=
  l.widthMatrix row (u.cast teams) (v.cast teams)

/-- The actual row popped at the two word cursors, before any payload writes. -/
def tableRange {w : ℕ} (l : TableLayout) (m : Memory w) (i : ℕ) : Range w :=
  rangeAt m (cursorAt (Fin.ofNat _ l.records) 7 i) (cursorAt (Fin.ofNat _ l.ordinals) 1 i)

/-- The checked offset table, physical frame and the two-direction capacity of
each block supply the complete native transmission schedule. -/
theorem Schedule.of_table {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity) :
    Schedule f (tableWidth l row teams) pub m := by
  obtain ⟨tripleFit,pairFit⟩ := image.directoryFits al (readings pub) hf loaded
  rcases f with ⟨team,R,processors,literal,link,header,dst⟩
  change R = l.teams at teams
  subst R
  exact ⟨im,fit,image.addressTables al (readings pub) hf loaded,tripleFit,pairFit,
    fun v _ => capacity ⟨team,fit.own⟩ v⟩

theorem addFieldVal {w : ℕ} (base : Word w) (k : ℕ) (h : base.val+k < 2^w) :
    (base + Fin.ofNat _ k).val = base.val+k := by
  rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^w), Nat.mod_eq_of_lt h]

theorem cursorVal {w : ℕ} (base stride i : ℕ) (h : base + i*stride < 2^w) :
    (cursorAt (Fin.ofNat _ base : Word w) (Fin.ofNat _ stride) i).val = base + i*stride := by
  induction i with
  | zero =>
    simp only [cursorAt, zero_nsmul, add_zero, Nat.zero_mul] at h ⊢
    exact Nat.mod_eq_of_lt (by omega)
  | succ i ih =>
    rw [Nat.succ_mul] at h ⊢
    have prior := ih (by omega)
    rw [cursorAt, succ_nsmul, ← add_assoc]
    change (cursorAt (Fin.ofNat _ base : Word w) (Fin.ofNat _ stride) i + Fin.ofNat _ stride).val = _
    rw [addFieldVal _ _ (by omega), prior, Nat.add_assoc]

/-- After scheduling, the actual two-cursor load returns the kind, original
endpoint numbers, recorded bit length, and the newly computed ordinal for this row. -/
theorem tableRange_fields {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (initial : l.recordsMatch row before) {i : ℕ} (hi : i < l.count) :
    let r := tableRange l m i
    r.kind.val = (row i).kind ∧ r.teamA.val = (row i).first ∧ r.teamB.val = (row i).second ∧
      r.width.val = (row i).width ∧ r.ordinal.val = l.ordinal row i := by
  let base : Word w := cursorAt (Fin.ofNat _ l.records) 7 i
  let ord : Word w := cursorAt (Fin.ofNat _ l.ordinals) 1 i
  have hf : 7*i+l.records+3 < 2^w := al.address (l.contains_record hi (by decide : 3 < 7))
  have hb : base.val = 7*i+l.records := by
    have hfit : l.records + i*7 < 2^w := by omega
    calc
      base.val = l.records+i*7 := cursorVal l.records 7 i hfit
      _ = 7*i+l.records := by omega
  have ho : ord.val = l.ordinals+i := by
    have hfit : l.ordinals + i < 2^w := al.address (l.contains_offset (a := .ordinals) hi)
    calc
      ord.val = l.ordinals+i*1 := cursorVal l.ordinals 1 i (by simpa only [Nat.mul_one] using hfit)
      _ = l.ordinals+i := by rw [Nat.mul_one]
  have addr (k : ℕ) (hk : k ≤ 3) : (base + Fin.ofNat _ k).val = 7*i+l.records+k :=
    (addFieldVal base k (by omega)).trans (congrArg (· + k) hb)
  have record (k : ℕ) (hk : k ≤ 3) : readings m (7*i+l.records+k) = before (7*i+l.records+k) := by
    have h := l.contains_record hi (by omega : k < 7)
    exact image.outside _ (al.separate .records .widths _ (by decide) h)
      (al.separate .records .ordinals _ (by decide) h) (al.separate .records .offsets _ (by decide) h)
      (al.separate .records .used _ (by decide) h)
  change readings m base.val = _ ∧ readings m (base+Fin.ofNat _ 1).val = _ ∧ readings m (base+Fin.ofNat _ 2).val = _ ∧
    readings m (base+Fin.ofNat _ 3).val = _ ∧ readings m ord.val = _
  rw [addr 1 (by decide), addr 2 (by decide), addr 3 (by decide), ho,
    record 1 (by decide), record 2 (by decide), record 3 (by decide), image.ordinals i hi, hb]
  have keep := record 0 (by decide)
  simp only [Nat.add_zero] at keep
  exact ⟨keep.trans (initial i hi).1,(initial i hi).2.1,(initial i hi).2.2.1,(initial i hi).2.2.2,rfl⟩

/-- The kind actually loaded by the evaluator is one of the two legal word tags. -/
theorem tableRange_valid_kind {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before) {i : ℕ} (hi : i < l.count) :
    (tableRange l m i).kind = 0 ∨ (tableRange l m i).kind = 1 := by
  have kind := (tableRange_fields image al initial hi).1
  have bound := (rowsFit.labels i hi).1
  have oneFits : 1 < 2^w := by have := al.teamCount; have := al.teamsFit; omega
  rcases Nat.lt_or_ge (row i).kind 1 with h | h
  · exact Or.inl (Fin.ext (kind.trans (by omega : (row i).kind = 0)))
  · apply Or.inr
    apply Fin.ext
    rw [kind, Fin.val_one', Nat.mod_eq_of_lt oneFits]
    omega

/-- Each concrete two-cursor range in the physical scheduler output satisfies the
pair demand and word-space bounds used by every bit of the transmission scan. -/
theorem ScheduledRange.of_table {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before)
    (f : BroadcastFrame) (teams : f.teams = l.teams) {i : ℕ} (hi : i < l.count) :
    ScheduledRange f (tableWidth l row teams) (tableRange l m i) := by
  rcases f with ⟨team,R,processors,literal,link,header,dst⟩
  change R = l.teams at teams
  subst R
  let r := tableRange l m i
  obtain ⟨_,ha,hb,hw,ho⟩ := tableRange_fields image al initial hi
  have first : r.teamA.val < l.teams := ha ▸ (rowsFit.labels i hi).2.1
  have second : r.teamB.val < l.teams := hb ▸ (rowsFit.labels i hi).2.2
  let u : Fin l.teams := ⟨r.teamA.val,first⟩
  let v : Fin l.teams := ⟨r.teamB.val,second⟩
  have ne (h : r.teamA ≠ r.teamB) : (row i).first ≠ (row i).second :=
    fun e => h (Fin.ext (ha.trans (e.trans hb.symm)))
  have bound (h : r.teamA ≠ r.teamB) : r.ordinal.val + r.width.val ≤
      l.pairWidth row l.count (l.pairKey (row i).first (row i).second) := by
    rw [show r.ordinal.val = _ from ho, show r.width.val = _ from hw]
    exact l.ordinal_add_width_le row hi (ne h)
  refine ⟨first,second,?_,fun h => (bound h).trans
    ((l.pairWidth_le_sum row le_rfl _).trans rowsFit.widths.le)⟩
  intro h
  have huv : u ≠ v := fun e => h (Fin.ext (show u.val = v.val from congrArg Fin.val e))
  change _ ≤ Routing.demand (l.widthMatrix row) u v
  rw [Routing.demand, ite_eq_right huv]
  have mono : Monotone (@Fin.val l.teams) := fun _ _ e => e
  simpa only [TableLayout.widthMatrix, TableLayout.pairKey, mono.map_min, mono.map_max,
    show u.val = (row i).first from ha, show v.val = (row i).second from hb] using bound h

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionAcross
section
/-! # Cross-team consistency of native endpoint reads

The sender, relay and recipient may have different scratch states. The processor input
images share the same exterior variables, and the built scheduling tables assign both
ends of each physical block the same position.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission

variable {R r t d link inner n w header : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {width : Fin (R+1) → Fin (R+1) → ℕ}

/-- The actual routing frame for one team in the common physical wiring. -/
def Wiring.transferFrame (G : Wiring R r t d link inner n Edge) (team : Fin (R+1))
    (header dst : ℕ) : BroadcastFrame :=
  ⟨team, R+1, r, G.program.length+t, link, header, dst⟩

/-- A team memory at a read of a transmission or relay bit. Only the processor input,
the routing tables, and the fields naming these allocations need to survive. -/
structure TransferBank (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (width : Fin (R+1) → Fin (R+1) → ℕ)
    (w header : ℕ) (team : Fin (R+1)) where
  /-- Native public arguments. -/
  pub : Arg → Word w
  /-- The team's current native memory. -/
  mem : Memory w
  /-- Scratch base for the substituted row pin. -/
  ibase : ℕ
  /-- Scratch base for the original pin. -/
  hbase : ℕ
  /-- Advice pin base. -/
  starbase : ℕ
  /-- Scratch destination of the common prefix. -/
  dst : ℕ
  /-- The inputs at their actual processor addresses. -/
  physical : (G.processorFields team pin ext ibase hbase starbase).ContainsInput mem
  /-- The populated schedule and its capacity in the allocated physical link. -/
  schedule : Schedule (G.transferFrame team header dst) width pub mem

theorem hop_relay {N : ℕ} {h : 2 < N} {a : Fin N → Fin N → ℕ} {u v : Fin N}
    (p : Routing.Hop h a u v) :
    ∃ hd : u ≠ p.1, Routing.relay h hd p.2.val = v := by
  have hp := p.2.property
  by_cases hd : u ≠ p.1
  · simp only [Routing.pairBits, dite_eq_left hd] at hp
    exact ⟨hd, (Finset.mem_filter.mp hp).2⟩
  · simp only [Routing.pairBits, dite_eq_right hd, Finset.notMem_empty] at hp

/-- Reading the scheduled position at the logical endpoint and at the intermediate
team yields the same word of the shared physical exterior assignment. -/
theorem TransferBank.leg_read_swap {u v : Fin (R+1)}
    (A : TransferBank G pin ext width w header u) (B : TransferBank G pin ext width w header v)
    {h : 2 < R+1} (bit : Routing.Hop h width u v) :
    A.mem (routedAddress (readings A.pub) (readings A.mem) u v bit.1 (bit.2.val / (R+1-2))) =
      B.mem (routedAddress (readings B.pub) (readings B.mem) u v bit.1 (bit.2.val / (R+1-2))) := by
  obtain ⟨hd, eq⟩ := hop_relay bit
  have hvu : v ≠ u := eq ▸ (Routing.relay_ne_endpoints h hd bit.2.val).1
  have hval : v.val ≠ u.val := fun e => hvu (Fin.ext e)
  let pos := (Routing.legEquiv h width u v bit).val + header +
    (if v < u then Routing.legLoad h width v u else 0)
  have hc := A.schedule.capacity v hval
  change header + Routing.legLoad h width u v + Routing.legLoad h width v u ≤ link*r at hc
  have hp : pos < r*link := by
    have hl := (Routing.legEquiv h width u v bit).isLt
    dsimp only [pos]
    rw [Nat.mul_comm r link]
    split <;> omega
  obtain ⟨a0, a1, _, a3, a4, a5, _⟩ := A.schedule.frame
  obtain ⟨b0, b1, _, b3, b4, b5, _⟩ := B.schedule.frame
  have pa : legPosition (readings A.pub) (readings A.mem) u v bit.1 (bit.2.val/(R+1-2)) = pos :=
    (A.schedule.table.legPosition_eq bit).trans (by rw [a5]; rfl)
  have pb : legPosition (readings B.pub) (readings B.mem) u v bit.1 (bit.2.val/(R+1-2)) = pos :=
    (B.schedule.table.legPosition_eq bit).trans (by rw [b5]; rfl)
  simp only [routedAddress, a0, a1, a3, a4, b0, b1, b3, b4, pa, pb,
    Wiring.transferFrame, ite_true, ite_eq_right hval]
  exact G.read_exterior_swap u v hvu.symm pin ext A.ibase A.hbase A.starbase
    B.ibase B.hbase B.starbase A.mem B.mem A.physical B.physical ⟨pos,hp⟩

/-- A relay that passes its equality test transmits the same word to the two
logical endpoints at their separately computed local addresses. -/
theorem TransferBank.hop_read_eq {u v : Fin (R+1)} {h : 2 < R+1} (bit : Routing.Hop h width u v)
    (A : TransferBank G pin ext width w header u) (V : TransferBank G pin ext width w header v)
    (B : TransferBank G pin ext width w header bit.1)
    (checked : RelayWordAgrees (readings V.pub) (readings V.mem) u v bit.1 (bit.2.val / (R+1-2))) :
    A.mem (routedAddress (readings A.pub) (readings A.mem) u v bit.1 (bit.2.val / (R+1-2))) =
      B.mem (routedAddress (readings B.pub) (readings B.mem) bit.1 v u (bit.2.val / (R+1-2))) :=
  (A.leg_read_swap V bit).trans <| (Fin.ext checked.1).trans
    (B.leg_read_swap V (Routing.otherHop h width bit)).symm

/-- The word read by the actual endpoint register program on a descriptor bit. -/
theorem TransferBank.endpoint_eq {u z : Fin (R+1)} (hd : u ≠ z)
    (A : TransferBank G pin ext width w header u) (B : TransferBank G pin ext width w header z)
    {h : 2 < R+1} {j : ℕ} (bound : j < Routing.demand width u z)
    (V : TransferBank G pin ext width w header (Routing.relay h hd j))
    (checked : RelayWordAgrees (readings V.pub) (readings V.mem) u (Routing.relay h hd j) z (j / (R+1-2)))
    (pA pB : Reg) (sA sB : Bank w) (ha : (sA pA).val = z.val) (hb : (sB pB).val = u.val)
    (oa : (sA 15).val + (sA 16).val = j) (ob : (sB 15).val + (sB 16).val = j) :
    A.mem (endpointNat pA A.pub sA A.mem) = B.mem (endpointNat pB B.pub sB B.mem) := by
  let bit : Routing.Hop h width u (Routing.relay h hd j) :=
    ⟨z, ⟨j, by simp [Routing.pairBits, hd, bound]⟩⟩
  have eq := TransferBank.hop_read_eq bit A V B checked
  obtain ⟨a0, a1, _⟩ := A.schedule.frame
  obtain ⟨b0, b1, _⟩ := B.schedule.frame
  simp only [endpointNat_eq, a0, a1, b0, b1, Wiring.transferFrame, ha, hb, oa, ob,
    endpointRelay_eq h hd, endpointRelay_eq h hd.symm, ← Routing.relay_swap h hd j]
  exact eq

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionTableInverse
section
/-! # Recovering the permitted bit assignment from a returning transmission program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Every returning physical traversal determines a permitted assignment to its
locally shared wires. Arithmetic safety and the directory contents are input conditions;
the comparison with each remote sender's source word follows from the return. -/
theorem table_sound (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w)
    (table : ∀ bits : ℕ → ℕ → Bool, ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i)
    (safe : ∀ bits : ℕ → ℕ → Bool, ∀ i < (directoryFrame pub m 13).val,
      (rows i).arithmeticSafe (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i))
    {es t mt} (run : Runs pub macros transmitRanges s m es t mt) :
    ∃ bits : ℕ → ℕ → Bool,
      (∀ i < (directoryFrame pub m 13).val, (rows i).allowed (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i)) ∧
      mt = tableMemory rows (directoryFrame pub m 0) pub m bits (directoryFrame pub m 13).val ∧
      es.flatMap TeamRAM.Event.choices = tableChoiceBits rows (directoryFrame pub m 0) bits
        (directoryFrame pub m 13).val := by
  let self := directoryFrame pub m 0
  let base := directoryFrame pub m 12
  let count := directoryFrame pub m 13
  let ord := directoryFrame pub m 20
  let M := tableMemory rows self pub m
  let choices := tableChoiceBits rows self
  let Inv (bs : List Bool) (t : Bank w) (mt : Memory w) :=
    ∃ i ≤ count.val, ∃ bits : ℕ → ℕ → Bool, AtRow self base count ord i t ∧
      mt = M bits i ∧ bs = choices bits i ∧ ∀ j < i, (rows j).allowed self pub (M bits j) (bits j)
  have next {bs a ma fs b mb} (h : Inv bs a ma) (guard : a 5 < a 4)
      (r : Runs pub macros step a ma fs b mb) : Inv (bs ++ fs.flatMap TeamRAM.Event.choices) b mb := by
    obtain ⟨i, _, bits, frame, rfl, rfl, before⟩ := h
    have hi : i < count.val := by
      change (a 5).val < (a 4).val at guard
      rwa [frame.index, frame.bound] at guard
    obtain ⟨rowBits, ok, hm, hb, frame', _⟩ := directory_step_sound frame hi (table bits i hi) (safe bits i hi) r
    let bits' := Function.update bits i rowBits
    have previous {j : ℕ} (hj : j ≤ i) : M bits' j = M bits j :=
      tableMemory_congr rows self pub m (fun k hk => Function.update_of_ne (by omega : k ≠ i) ..)
    have stream : choices bits' i = choices bits i :=
      tableChoiceBits_congr rows self (fun k hk => Function.update_of_ne (Nat.ne_of_lt hk) ..)
    have current : bits' i = rowBits := Function.update_self ..
    refine ⟨i+1, hi, bits', frame', ?_, ?_, ?_⟩
    · change mb = (rows i).apply self pub (M bits' i) (bits' i)
      rw [previous le_rfl, current, hm]
    · change choices bits i ++ fs.flatMap TeamRAM.Event.choices =
        choices bits' i ++ (rows i).choiceBits self (bits' i)
      rw [stream, current, hb]
    · intro j hj
      rw [previous (by omega)]
      by_cases he : j = i
      · subst j; rwa [current]
      · rw [show bits' j = bits j from Function.update_of_ne he ..]
        exact before j (by omega)
  change Runs _ _ (.seq setup (.whileLt 5 4 step)) _ _ _ _ _ at run
  cases run with
  | atom ha => cases ha
  | @seq _ _ _ _ fs a ma gs _ _ rs loop =>
    obtain ⟨es,u,rs',_,hself,h1,h0,h5,h3,h4,h6⟩ := setup_runs pub macros s m
    obtain ⟨_,ha,hm⟩ := rs'.unique_of_deterministic (by decide) rs
    subst a; subst ma
    have frame : AtRow self base count ord 0 u :=
      ⟨hself,h1,h0,by simpa [cursorAt,base] using h3,h4,by simp [h5],by simpa [cursorAt,ord] using h6⟩
    have init : Inv [] u m := ⟨0, Nat.zero_le _, fun _ _ => false, frame, rfl, rfl, by simp⟩
    obtain ⟨⟨i, hle, bits, frame', hmt, hstream, permitted⟩, hexit⟩ :=
      loop.while_choices_invariant 5 4 step Inv next rfl [] init
    have heq : i = count.val := by
      change ¬(t 5).val < (t 4).val at hexit
      rw [frame'.index, frame'.bound] at hexit
      omega
    subst i
    refine ⟨bits, permitted, hmt, ?_⟩
    rw [List.flatMap_append, Pins.noChoices rs (by decide)]
    exact hstream

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionProgramBits
section
/-! # A physical transmission run with its exact chronological choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The transmission program realizes each allowed row assignment. Its only binary
choices are the local shared-wire bits, in row and slot order. The cost charges payload
work to the executing team. -/
theorem table_runs_bits (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (bits : ℕ → ℕ → Bool)
    (table : ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i)
    (allowed : ∀ i < (directoryFrame pub m 13).val,
      (rows i).allowed (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i)) :
    ∃ es t, Runs pub macros transmitRanges s m es t
        (tableMemory rows (directoryFrame pub m 0) pub m bits (directoryFrame pub m 13).val) ∧
      es.flatMap TeamRAM.Event.choices =
        tableChoiceBits rows (directoryFrame pub m 0) bits (directoryFrame pub m 13).val ∧
      traceCost es ≤ setup.slots + (20 + decision.depth) * (directoryFrame pub m 13).val +
        (∑ i ∈ Finset.range (directoryFrame pub m 13).val, (rows i).teamCost (directoryFrame pub m 0)) + 1 := by
  let team := directoryFrame pub m 0
  let base := directoryFrame pub m 12
  let count := directoryFrame pub m 13
  let ord := directoryFrame pub m 20
  let M := tableMemory rows team pub m bits
  let B := tableChoiceBits rows team bits
  let cost (i : ℕ) := 20 + decision.depth + (rows i).teamCost team
  have loop (k i : ℕ) (remains : i+k=count.val) (u : Bank w) (hu : AtRow team base count ord i u) :
      ∃ es t, Runs pub macros (.whileLt 5 4 step) u (M i) es t (M count.val) ∧
        B i ++ es.flatMap TeamRAM.Event.choices = B count.val ∧
        traceCost es ≤ (∑ j ∈ Finset.Ico i count.val, cost j) + 1 := by
    induction k generalizing i u with
    | zero =>
      have h : i = count.val := by omega
      subst i
      have guard : ¬u 5 < u 4 := by
        change ¬(u 5).val < (u 4).val
        simp only [hu.index, hu.bound, lt_self_iff_false, not_false_eq_true]
      exact ⟨_,u,Runs.whileDone guard,by simp [tick],by simp; exact le_rfl⟩
    | succ k ih =>
      have hi : i < count.val := by omega
      have guard : u 5 < u 4 := by
        change (u 5).val < (u 4).val
        simpa only [hu.index, hu.bound] using hi
      obtain ⟨es,t,r,hb,ht,hc⟩ := directory_step_bits (macros := macros) hu hi
        (table i hi) (bits i) (allowed i hi)
      obtain ⟨fs,v,rr,hb',hc'⟩ := ih (i+1) (by omega) t ht
      refine ⟨_,v,Runs.whileStep guard r rr,?_,?_⟩
      · simp only [tick,List.flatMap_cons,List.nil_append,List.flatMap_append,hb]
        simpa only [B,tableChoiceBits,List.append_assoc] using hb'
      · change 1 + traceCost (es ++ fs) ≤ _
        rw [cost_append, Finset.sum_eq_sum_Ico_succ_bot hi]
        dsimp only [cost] at *
        omega
  obtain ⟨es,u,setupRun,hs,hteam,h1,h0,h5,hbase,hcount,hord⟩ := setup_runs pub macros s m
  have start : AtRow team base count ord 0 u :=
    ⟨hteam,h1,h0,by simpa [cursorAt,base] using hbase,hcount,by simp [h5],by simpa [cursorAt,ord] using hord⟩
  obtain ⟨fs,t,r,hb,hc⟩ := loop count.val 0 (Nat.zero_add _) u start
  refine ⟨_,t,setupRun.seq r,?_,?_⟩
  · rw [List.flatMap_append, Pins.noChoices setupRun (by decide), List.nil_append]
    exact hb
  · rw [cost_append]
    rw [Nat.Ico_zero_eq_range] at hc
    simp only [cost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id] at hc
    exact (Nat.add_le_add hs hc).trans_eq (by dsimp [team,count]; ring)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionChoiceDecoder
section
/-! # Decoding finite words into locally shared transmission bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Number of actual private choices made by rows strictly before row `k`. -/
def choiceOffset (rows : ℕ → Range w) (self : Word w) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if (rows i).selected self = some (some .sharedHere) then (rows i).width.val else 0

/-- Read row `i`, slot `j` from the chronological stream at its absolute bit offset.
Out-of-range accesses have a fixed default and never contribute to the encoded stream
when its length matches the directory. -/
def decodeChoices (rows : ℕ → Range w) (self : Word w) (bs : List Bool) (i j : ℕ) : Bool :=
  (bs[choiceOffset rows self i + j]?).getD false

private theorem decode_prefix (rows : ℕ → Range w) (self : Word w) (bs : List Bool) (k : ℕ) :
    tableChoiceBits rows self (decodeChoices rows self bs) k =
      List.ofFn (fun i : Fin (choiceOffset rows self k) => (bs[i.val]?).getD false) := by
  induction k with
  | zero => simp [tableChoiceBits, choiceOffset]
  | succ k ih =>
    rw [tableChoiceBits, ih]
    have next : choiceOffset rows self (k+1) = choiceOffset rows self k +
        if (rows k).selected self = some (some .sharedHere) then (rows k).width.val else 0 :=
      Finset.sum_range_succ ..
    by_cases h : (rows k).selected self = some (some .sharedHere)
    · simp only [Range.choiceBits,h,ite_true] at next ⊢
      rw [next,List.ofFn_add]
      rfl
    · simp only [h,ite_false,Nat.add_zero] at next
      simp only [Range.choiceBits,h,ite_false,List.append_nil,next,Fin.val_cast]

/-- Every bit string of the physical directory's exact length round-trips through the
canonical offset decoder. This gives one representative assignment per finite word. -/
theorem tableChoiceBits_decodeChoices (rows : ℕ → Range w) (self : Word w) (bs : List Bool)
    {k : ℕ} (h : bs.length = choiceOffset rows self k) :
    tableChoiceBits rows self (decodeChoices rows self bs) k = bs := by
  rw [decode_prefix, ← h]
  calc
    _ = List.ofFn (fun i : Fin bs.length => bs[i.val]) := by
      apply congrArg List.ofFn
      funext i
      rw [List.getElem?_eq_getElem i.isLt]
      rfl
    _ = bs := List.ofFn_getElem

/-- Replacing a raw assignment by the canonical decoding of its chronological stream
preserves each row's address and data checks at the actual intermediate memory. -/
theorem decodeChoices_allowed (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (a : ℕ → ℕ → Bool) (k i : ℕ) (hi : i < k) :
    let decoded := decodeChoices rows self (tableChoiceBits rows self a k)
    (rows i).allowed self pub (tableMemory rows self pub m decoded i) (decoded i) ↔
      (rows i).allowed self pub (tableMemory rows self pub m a i) (a i) := by
  dsimp only
  have round := tableChoiceBits_decodeChoices rows self _ (tableChoiceBits_length rows self a k)
  rw [tableMemory_eq_of_choices rows self pub m round i hi.le]
  exact (rows i).allowed_congr_choices self pub _ ((tableChoiceBits_eq_iff rows self _ a k).mp round i hi)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0284x0
section


-- SOURCE OAI.Computability.BorderVNP.TransmissionSafeAllocation
section
/-! # Read-only schedule allocation and the exact sender acceptance condition -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Exclusive upper bound on the routing frame, cubic offsets and oriented totals. -/
def scheduleCeiling (pub : Arg → ℕ) (mem : ℕ → ℕ) (R : ℕ) : ℕ :=
  max (pub 0+26) (max (frameField pub mem 17+R^3) (frameField pub mem 18+R^2))

private theorem two_digits_lt {a b R : ℕ} (ha : a < R) (hb : b < R) : a*R+b < R^2 :=
  calc a*R+b < a*R+R := Nat.add_lt_add_left hb _
       _ = (a+1)*R := (Nat.succ_mul ..).symm
       _ ≤ R^2 := by simpa only [pow_two] using Nat.mul_le_mul_right R ha

/-- All actually addressed schedule words lie below the aggregate allocation bound. -/
theorem scheduleRead_lt_ceiling {pub : Arg → ℕ} {mem : ℕ → ℕ} {R a : ℕ}
    (hr : scheduleRead pub mem R a) : a < scheduleCeiling pub mem R := by
  rcases hr with ⟨i,hi,rfl⟩ | ⟨u,v,j,rfl⟩ | ⟨u,v,rfl⟩
  · unfold scheduleCeiling
    omega
  · have uv := two_digits_lt u.isLt v.isLt
    have span : (u.val*R+v.val)*R+j.val < R^3 :=
      calc (u.val*R+v.val)*R+j.val < (u.val*R+v.val)*R+R := Nat.add_lt_add_left j.isLt _
           _ = (u.val*R+v.val+1)*R := (Nat.succ_mul ..).symm
           _ ≤ R^3 := by simpa only [pow_succ R 2] using Nat.mul_le_mul_right R uv
    unfold tripleIndex scheduleCeiling
    omega
  · have uv := two_digits_lt u.isLt v.isLt
    unfold pairIndex scheduleCeiling
    omega

/-- Placing the written cell-input ranges after the routing tables establishes
disjointness for every intermediate lookup without any hypothesis about its execution. -/
theorem Range.scheduleSeparated_of_above (r : Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (teams : ℕ)
    (bounds : ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      scheduleCeiling (readings pub) (readings m) teams ≤ (r.bank self d).val ∧
        (r.bank self d).val+r.width.val ≤ 2^w) : r.scheduleSeparated self pub m teams := by
  intro mode sel d hd
  obtain ⟨lo, fit⟩ := bounds mode sel d hd
  exact ⟨fit, fun _ h => Or.inl ((scheduleRead_lt_ceiling h).trans_le lo)⟩

/-- Any accepted row forces the explicit physical sender checks, bit for bit. -/
theorem Range.senderMatches_of_allowed {r : Range w} {self : Word w} {pub : Arg → Word w}
    {m : Memory w} {bits : ℕ → Bool} (ok : r.allowed self pub m bits)
    (fit : r.selected self = some (some .sendData) → r.source.val+r.width.val ≤ 2^w) :
    r.senderMatches self pub m := by
  intro hs j hj
  obtain ⟨role, sel, permits⟩ := ok
  have hr : role = some .sendData := Option.some.inj (sel.symm.trans hs)
  let t := Function.update (r.bank self) (16 : Reg) (Fin.ofNat _ j)
  have row : rangeBank t = r := by cases r; rfl
  have permit := permits .sendData hr j hj t row rfl rfl rfl (Function.update_self ..)
  rw [rangeMemory_send] at permit
  have matchBit := permit.2
  have ht : (t 16).val = j := by rw [show t 16 = Fin.ofNat _ j from Function.update_self ..,
    Fin.val_ofNat, Nat.mod_eq_of_lt (hj.trans r.width.isLt)]
  have h12 : (t 12).val = r.source.val := rfl
  have h10 : (t 10).val = r.teamB.val := rfl
  have h15 : (t 15).val = r.ordinal.val := rfl
  rw [Fin.val_add, h12, ht, Nat.mod_eq_of_lt (by have := fit hs; omega), endpointNat_eq] at matchBit
  simpa only [Range.senderAddress, h10, h15, ht] using matchBit

/-- Under the checked schedule and numeric allocations, the sole remaining acceptance
condition is comparison with the prescribed source bits on a transmitting team. -/
theorem Range.allowed_iff_senderMatches {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} {r : Range w} (a : Schedule f width pub m)
    (span : ScheduledRange f width r) (self : Word w) (hs : self.val = f.team)
    (kind : r.kind = 0 ∨ r.kind = 1) (sep : r.scheduleSeparated self pub m f.teams)
    (sourceFit : r.selected self = some (some .sendData) → r.source.val+r.width.val ≤ 2^w)
    (bits : ℕ → Bool) : r.allowed self pub m bits ↔ r.senderMatches self pub m :=
  ⟨fun h => Range.senderMatches_of_allowed h sourceFit, fun h =>
    r.allowed_of_tables a span self hs kind sep sourceFit h bits⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionTableSafety
section
/-! # Endpoint address safety throughout the actual sequence of memory updates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The routing read addresses themselves remain fixed if the frame fields are preserved. -/
theorem KeepsSchedule.sameReads {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') (a : ℕ) : scheduleRead pub m' R a ↔ scheduleRead pub m R a := by
  simp only [scheduleRead, keep.field (by decide : 17 ≤ 25), keep.field (by decide : 18 ≤ 25)]

/-- Immutability of the concrete schedule composes across successive ranges. -/
theorem KeepsSchedule.trans {pub : Arg → ℕ} {R : ℕ} {m m' m'' : ℕ → ℕ}
    (k : KeepsSchedule pub R m m') (k' : KeepsSchedule pub R m' m'') : KeepsSchedule pub R m m'' :=
  fun a ha => (k' a ((k.sameReads a).mpr ha)).trans (k a ha)

/-- The destination-separation certificate established at the beginning of the directory
still applies at any later memory with the same routing table. -/
theorem Range.scheduleSeparated_of_keeps {r : Range w} {self : Word w} {pub : Arg → Word w}
    {m m' : Memory w} {R : ℕ} (keep : KeepsSchedule (readings pub) R (readings m) (readings m'))
    (sep : r.scheduleSeparated self pub m R) : r.scheduleSeparated self pub m' R := by
  intro mode sel d hd
  obtain ⟨fit, away⟩ := sep mode sel d hd
  exact ⟨fit, fun a ha => away a ((keep.sameReads a).mp ha)⟩

private theorem keeps_after_range {r : Range w} {self : Word w} {pub : Arg → Word w}
    {m : Memory w} {R : ℕ} (sep : r.scheduleSeparated self pub m R) (bits : ℕ → Bool) :
    KeepsSchedule (readings pub) R (readings m) (readings (r.apply self pub m bits)) := by
  cases sel : r.selected self with
  | none => simp only [Range.apply, sel]; exact fun _ _ => rfl
  | some role =>
    cases role with
    | none => simp only [Range.apply, sel, finishedMemory]; exact fun _ _ => rfl
    | some mode =>
      change KeepsSchedule _ R _ (readings ((r.selected self).elim m (fun role =>
        finishedMemory role pub (r.bank self) m bits)))
      rw [sel]
      exact rangeMemory_keepsSchedule mode pub (r.bank self) m bits r.width.val le_rfl
        (fun d hd => (sep mode sel d hd).1) (fun a ha d hd => (sep mode sel d hd).2 a ha)

/-- The actual frame, offsets, and oriented load entries survive all earlier ranges,
including ranges that overwrite destinations many times. Only the written intervals
of a team that actually handles a range are required to avoid those arrays. -/
theorem tableMemory_keepsSchedule (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → ℕ → Bool) (R k : ℕ)
    (sep : ∀ i < k, (rows i).scheduleSeparated self pub m R) :
    KeepsSchedule (readings pub) R (readings m) (readings (tableMemory rows self pub m bits k)) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    have prev := ih (fun i hi => sep i (by omega))
    exact prev.trans (keeps_after_range (Range.scheduleSeparated_of_keeps prev (sep k (by omega))) _)

/-- A numerical certificate for the entire sparse directory. Each row's addresses are
checked in the actual prefix memory. The schedule bounds need to be established just
once, before the first destination write. -/
theorem allTableArithmetic {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    (rows : ℕ → Range w) (self : Word w) {pub : Arg → Word w} {m : Memory w}
    (a : Schedule f width pub m) (hs : self.val = f.team) (count : ℕ)
    (spans : ∀ i < count, ScheduledRange f width (rows i))
    (sep : ∀ i < count, (rows i).scheduleSeparated self pub m f.teams) :
    ∀ bits : ℕ → ℕ → Bool, ∀ i < count,
      (rows i).arithmeticSafe self pub (tableMemory rows self pub m bits i) := by
  intro bits i hi
  have keep := tableMemory_keepsSchedule rows self pub m bits f.teams i
    (fun j hj => sep j (hj.trans hi))
  exact Range.arithmeticSafe_of_tables (a.of_keeps keep) (spans i hi) self hs
    (Range.scheduleSeparated_of_keeps keep (sep i hi))

/-- In the actual memory at the beginning of any directory row, the predicate consumed
by the native forward proof equals just its physical sender comparison. -/
theorem table_allowed_iff_senderMatches {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    (rows : ℕ → Range w) (self : Word w) {pub : Arg → Word w} {m : Memory w}
    (a : Schedule f width pub m) (hs : self.val = f.team) (count : ℕ)
    (spans : ∀ i < count, ScheduledRange f width (rows i))
    (kind : ∀ i < count, (rows i).kind = 0 ∨ (rows i).kind = 1)
    (sep : ∀ i < count, (rows i).scheduleSeparated self pub m f.teams)
    (sourceFit : ∀ i < count, (rows i).selected self = some (some .sendData) →
      (rows i).source.val+(rows i).width.val ≤ 2^w) (bits : ℕ → ℕ → Bool) {i : ℕ} (hi : i<count) :
    (rows i).allowed self pub (tableMemory rows self pub m bits i) (bits i) ↔
      (rows i).senderMatches self pub (tableMemory rows self pub m bits i) := by
  have keep := tableMemory_keepsSchedule rows self pub m bits f.teams i (fun j hj => sep j (hj.trans hi))
  exact Range.allowed_iff_senderMatches (a.of_keeps keep) (spans i hi) self hs (kind i hi)
    (Range.scheduleSeparated_of_keeps keep (sep i hi)) (sourceFit i hi) (bits i)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionSenderStable
section
/-!
# Sender acceptance is independent of preceding local choices

The sender reads an origin and an exterior input selected by an immutable routing table.
Only destination slots are writable during the sparse directory scan. Protecting those two
input regions fixes the acceptance of a sender row before any locally shared bits are guessed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM


variable {w : ℕ}

/-- For a data sender, the local team is the first endpoint and the second endpoint differs. -/
theorem Range.sender_endpoints {r : Range w} {self : Word w}
    (sel : r.selected self = some (some .sendData)) : self = r.teamA ∧ r.teamA ≠ r.teamB := by
  obtain ⟨hne, ha | hb⟩ := selected_remote sel (by trivial)
  · exact ⟨ha.1,hne⟩
  · exact (hne (show r.teamB = r.teamA from hb.2).symm).elim

/-- An immutable schedule gives the same physical address for an arbitrary fitted relay leg. -/
theorem KeepsSchedule.routedAddress {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') (teams : frameField pub m 1 = R)
    (u v y : Fin R) (q : ℕ) :
    routedAddress pub m' u v y q = routedAddress pub m u v y q := by
  have hfront : m' (tripleIndex (frameField pub m 17) R u v y) = m _ :=
    keep _ (.inr (.inl ⟨u,v,y,rfl⟩))
  have htotal : m' (pairIndex (frameField pub m 18) R v u) = m _ :=
    keep _ (.inr (.inr ⟨v,u,rfl⟩))
  simp only [BorderVNP.RoutingISA.routedAddress, legPosition, keep.field (by decide : 0 ≤ 25),
    keep.field (by decide : 1 ≤ 25), keep.field (by decide : 3 ≤ 25), keep.field (by decide : 4 ≤ 25),
    keep.field (by decide : 5 ≤ 25), keep.field (by decide : 17 ≤ 25),
    keep.field (by decide : 18 ≤ 25), teams, hfront, htotal]

/-- Any earlier writes outside the routing schedule leave the actual endpoint selected for
a sender at the same address, including the ordinal division and the cyclic relay choice. -/
theorem Range.senderAddress_of_keeps {r : Range w} {pub : Arg → Word w} {m m' : Memory w}
    {f : BroadcastFrame} (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (keep : KeepsSchedule (readings pub) f.teams (readings m) (readings m'))
    (self : Word w) (hs : self.val = f.team) (sel : r.selected self = some (some .sendData))
    (hB : r.teamB.val < f.teams) (j : ℕ) :
    r.senderAddress pub m' j = r.senderAddress pub m j := by
  obtain ⟨rfl, hd⟩ := r.sender_endpoints sel
  let u : Fin f.teams := ⟨f.team,fit.own⟩
  let v : Fin f.teams := ⟨r.teamB.val,hB⟩
  have huv : u ≠ v := fun e => hd (Fin.ext (hs.trans (congrArg Fin.val e)))
  let z := Routing.relay fit.three huv (r.ordinal.val+j)
  have hrelay : endpointRelay f.teams f.team r.teamB.val (r.ordinal.val+j) = z.val :=
    endpointRelay_eq fit.three huv _
  have eq := keep.routedAddress im.2.1 u z v ((r.ordinal.val+j)/(f.teams-2))
  simpa only [Range.senderAddress, keep.field (by decide : 0 ≤ 25),
    keep.field (by decide : 1 ≤ 25), im.1, im.2.1, hrelay] using eq

/-- A protected address lies outside every destination interval actually written for
this descriptor and team. Unused destination fields are immaterial. -/
def Range.protectsCell (r : Range w) (self : Word w) (a : ℕ) : Prop :=
  ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
    (r.bank self d).val+r.width.val ≤ 2^w ∧
      (a < (r.bank self d).val ∨ (r.bank self d).val+r.width.val ≤ a)

private theorem Range.apply_protected {r : Range w} {self : Word w} {a : ℕ}
    (protect : r.protectsCell self a) (pub : Arg → Word w) (m : Memory w) (bits : ℕ → Bool) :
    r.apply self pub m bits a = m a := by
  cases sel : r.selected self with
  | none => simp [Range.apply,sel]
  | some role =>
    cases role with
    | none => simp [Range.apply,sel,finishedMemory]
    | some mode =>
      simp only [Range.apply, sel, Option.elim_some, finishedMemory]
      exact rangeMemory_eq_of_outside mode pub (r.bank self) m bits r.width.val a
        (fun d hd => (protect mode sel d hd).1) (fun d hd => (protect mode sel d hd).2)

/-- A directory prefix preserves a protected source or exterior bit through the true
memory changes of every earlier incident row. -/
theorem tableMemory_protected (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → ℕ → Bool) (k a : ℕ)
    (protect : ∀ i < k, (rows i).protectsCell self a) : tableMemory rows self pub m bits k a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (Range.apply_protected (protect k (by omega)) pub _ _).trans (ih fun i hi => protect i (by omega))

/-- The sender constraints in the prefix memory equal the constraints on the original
literal/substitution and physical wire words when their two read addresses are protected. -/
theorem table_senderMatches_stable {f : BroadcastFrame} (rows : ℕ → Range w) (self : Word w)
    (pub : Arg → Word w) (m : Memory w) (bits : ℕ → ℕ → Bool) (k : ℕ)
    (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) (hs : self.val = f.team)
    (sep : ∀ i < k, (rows i).scheduleSeparated self pub m f.teams)
    (peer : (rows k).teamB.val < f.teams)
    (protect : (rows k).selected self = some (some .sendData) → ∀ j < (rows k).width.val,
      ∀ i < k, (rows i).protectsCell self ((rows k).source.val+j) ∧
        (rows i).protectsCell self ((rows k).senderAddress pub m j)) :
    (rows k).senderMatches self pub (tableMemory rows self pub m bits k) ↔
      (rows k).senderMatches self pub m := by
  have keep := tableMemory_keepsSchedule rows self pub m bits f.teams k sep
  apply forall_congr'
  intro sel
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [Range.senderAddress_of_keeps im fit keep self hs sel peer j,
    tableMemory_protected rows self pub m bits k ((rows k).source.val+j) (fun i hi => (protect sel j hj i hi).1),
    tableMemory_protected rows self pub m bits k ((rows k).senderAddress pub m j) (fun i hi => (protect sel j hj i hi).2)]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end
end
end
